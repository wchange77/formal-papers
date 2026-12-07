module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Murari, Takashi Furuya,
   Carola-Bibiane Schönlieb, "Approximation theory for 1-Lipschitz ResNets", arXiv:2505.12003
   (v1), https://arxiv.org/abs/2505.12003. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12003.FixedWidthApprox

/-!
# The GroupSort Activation and Residual Layer Factorizations

Formalizes the $\mathrm{GroupSort}(\cdot; g)$ activation function and its properties in Appendix
D of Murari, Furuya, and Schönlieb, *Approximation theory for
1-Lipschitz ResNets* (`arXiv:2505.12003v1`): descending blockwise sorting on $\mathbb{R}^k$, its
1-Lipschitz continuity in both $\ell^2$ and $\ell^\infty$ norms, the identification of
$\mathrm{GroupSort}(x_{1:3}; 2)$ with $(\max\{x_1, x_2\}, \min\{x_1, x_2\}, x_3)^\top$
(Equation (D.2)), and the 3-layer residual factorization of $\mathrm{GroupSort}(\cdot; 3)$ inside
$\mathcal{E}_{3,\mathrm{ReLU}}$ (Equation (D.5)).

## Main declarations

- `insertDesc`, `sortDescList`, `sortDescVec`, `lipschitzWith_sortDescVec`: descending sorting of
  a real vector and its $\ell^2$ non-expansiveness, permutation, and sortedness properties.
- `groupSort`, `lipschitzWith_groupSort`, `abs_sub_groupSort_le_of_coord_le`: blockwise
  $\mathrm{GroupSort}(\cdot; g)$ activation and its 1-Lipschitz bounds in $\ell^2$ and
  $\ell^\infty$.
- `groupSort2_three_eq`, `groupSort3_eq_comp_gradFlowStep`: Appendix D Equations (D.2) and (D.5).

## Source correspondence

- `mainArxiv.tex` (Appendix D `\label{app:extensionE}`,
  `arXiv:2505.12003v1`):
  - GroupSort definition & 1-Lipschitz bound: `groupSort`, `lipschitzWith_groupSort`.
  - Equation (D.2): `groupSort2_three_eq`.
  - Equation (D.5): `groupSort3_eq_comp_gradFlowStep`.

## Formalization Notes

None.
-/

public section

open Filter Function Matrix Set TopologicalSpace Topology WithLp
open scoped Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2505_12003

/-! ### Descending Sort and $\mathrm{GroupSort}(\cdot; g)$ Activation -/

section GroupSortActivation

/-- Insert a real scalar into a list while keeping descending order via pairwise `(max, min)`. -/
def insertDesc (a : ℝ) : List ℝ → List ℝ
  | [] => [a]
  | y :: ys => max a y :: insertDesc (min a y) ys

/-- Sort a list of real numbers in descending order using `insertDesc`. -/
def sortDescList : List ℝ → List ℝ
  | [] => []
  | x :: xs => insertDesc x (sortDescList xs)

private lemma insertDesc_length (a : ℝ) (xs : List ℝ) :
    (insertDesc a xs).length = xs.length + 1 := by
  induction xs generalizing a with
  | nil => rfl
  | cons y ys ih => simp [insertDesc, ih]

private lemma sortDescList_length (xs : List ℝ) : (sortDescList xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortDescList, insertDesc_length, ih]

private lemma insertDesc_perm (a : ℝ) (xs : List ℝ) : (insertDesc a xs).Perm (a :: xs) := by
  induction xs generalizing a with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    simp only [insertDesc]
    have hperm := (ih (min a y)).cons (max a y)
    rcases le_total a y with hay | hya
    · rw [max_eq_right hay, min_eq_left hay] at hperm ⊢
      exact hperm.trans (List.Perm.swap a y ys)
    · rw [max_eq_left hya, min_eq_right hya] at hperm ⊢
      exact hperm

/-- `sortDescList xs` is a permutation of `xs`. -/
lemma sortDescList_perm (xs : List ℝ) : (sortDescList xs).Perm xs := by
  induction xs with
  | nil => simp [sortDescList]
  | cons x xs ih =>
    simp only [sortDescList]
    exact (insertDesc_perm x (sortDescList xs)).trans (ih.cons x)

private lemma insertDesc_pairwise (a : ℝ) {xs : List ℝ} (hxs : xs.Pairwise (· ≥ ·)) :
    (insertDesc a xs).Pairwise (· ≥ ·) := by
  induction xs generalizing a with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    simp only [insertDesc, List.pairwise_cons] at hxs ⊢
    refine ⟨fun z hz ↦ ?_, ih (min a y) hxs.2⟩
    have hmem : z ∈ min a y :: ys := (insertDesc_perm (min a y) ys).mem_iff.mp hz
    rcases List.mem_cons.mp hmem with rfl | hzys
    · exact le_trans (min_le_left _ _) (le_max_left _ _)
    · exact le_trans (hxs.1 z hzys) (le_max_right _ _)

/-- `sortDescList xs` is sorted in descending order (`List.Pairwise (· ≥ ·)`). -/
lemma sortDescList_pairwise (xs : List ℝ) : (sortDescList xs).Pairwise (· ≥ ·) := by
  induction xs with
  | nil => simp [sortDescList]
  | cons x xs ih =>
    simp only [sortDescList]
    exact insertDesc_pairwise x ih

private def listSqDist : List ℝ → List ℝ → ℝ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => (x - y) ^ 2 + listSqDist xs ys

private lemma max_min_sq_dist_le (a₁ a₂ b₁ b₂ : ℝ) :
    (max a₁ a₂ - max b₁ b₂) ^ 2 + (min a₁ a₂ - min b₁ b₂) ^ 2 ≤
      (a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2 := by
  rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb
  · rw [max_eq_right ha, min_eq_left ha, max_eq_right hb, min_eq_left hb]
    linarith
  · rw [max_eq_right ha, min_eq_left ha, max_eq_left hb, min_eq_right hb]
    nlinarith
  · rw [max_eq_left ha, min_eq_right ha, max_eq_right hb, min_eq_left hb]
    nlinarith
  · rw [max_eq_left ha, min_eq_right ha, max_eq_left hb, min_eq_right hb]

private lemma insertDesc_sq_dist_le (a b : ℝ) (xs ys : List ℝ) (hlen : xs.length = ys.length) :
    listSqDist (insertDesc a xs) (insertDesc b ys) ≤ (a - b) ^ 2 + listSqDist xs ys := by
  induction xs generalizing a b ys with
  | nil =>
    cases ys with
    | nil => simp [insertDesc, listSqDist]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [insertDesc, listSqDist]
      have h1 := ih (min a x) (min b y) ys hlen
      have h2 := max_min_sq_dist_le a x b y
      linarith

private lemma sortDescList_sq_dist_le (xs ys : List ℝ) (hlen : xs.length = ys.length) :
    listSqDist (sortDescList xs) (sortDescList ys) ≤ listSqDist xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [sortDescList, listSqDist]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [sortDescList, listSqDist]
      have h1 := insertDesc_sq_dist_le x y (sortDescList xs) (sortDescList ys)
        (by simp [sortDescList_length, hlen])
      have h2 := ih ys hlen
      linarith

private lemma listSqDist_ofFn {m : ℕ} (u v : Fin m → ℝ) :
    listSqDist (List.ofFn u) (List.ofFn v) = ∑ i : Fin m, (u i - v i) ^ 2 := by
  induction m with
  | zero => simp [listSqDist]
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, listSqDist, Fin.sum_univ_succ, ih]

private lemma listSqDist_getD {m : ℕ} (xs ys : List ℝ) (hx : xs.length = m) (hy : ys.length = m) :
    listSqDist xs ys = ∑ i : Fin m, (xs.getD i.1 0 - ys.getD i.1 0) ^ 2 := by
  induction m generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp_all [listSqDist]
  | succ m ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hx hy
        rw [listSqDist, Fin.sum_univ_succ, ih xs ys hx hy]
        simp

/-- Sort the entries of a Euclidean vector in descending order. -/
@[expose] noncomputable def sortDescVec {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  toLp 2 fun i : Fin m ↦ (sortDescList (List.ofFn u.ofLp)).getD i.1 0

@[simp, grind =]
lemma sortDescVec_apply {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (sortDescVec u).ofLp i = (sortDescList (List.ofFn u.ofLp)).getD i.1 0 := rfl

/-- `sortDescVec` is 1-Lipschitz in the Euclidean norm. -/
theorem lipschitzWith_sortDescVec (m : ℕ) :
    LipschitzWith 1 (sortDescVec (m := m)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, sortDescVec_apply]
  have hlen_u : (sortDescList (List.ofFn u.ofLp)).length = m := by
    simp [sortDescList_length]
  have hlen_v : (sortDescList (List.ofFn v.ofLp)).length = m := by
    simp [sortDescList_length]
  rw [← listSqDist_getD _ _ hlen_u hlen_v, ← listSqDist_ofFn]
  exact sortDescList_sq_dist_le _ _ (by simp)

/-- GroupSort activation $\mathrm{GroupSort}(\cdot; g) : \mathbb{R}^k \to \mathbb{R}^k$
(Anil et al., 2019; Appendix D): partitions coordinates into contiguous blocks of size $g$
(with a trailing block of size $\min(g, k - g \lfloor r/g \rfloor)$) and sorts each block in
descending order. Returns the identity when `g = 0`. -/
noncomputable def groupSort (g : ℕ) {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  if hg : g = 0 then x
  else toLp 2 fun r : Fin k ↦
    let blk := r.1 / g
    let len := min g (k - g * blk)
    let sub : EuclideanSpace ℝ (Fin len) := toLp 2 fun j : Fin len ↦
      x.ofLp ⟨g * blk + j.1, by
        have h1 : j.1 < len := j.isLt
        omega⟩
    (sortDescVec sub).ofLp ⟨r.1 % g, by
      have hmod : r.1 % g < g := Nat.mod_lt r.1 (Nat.pos_of_ne_zero hg)
      have hdiv : g * blk + r.1 % g = r.1 := Nat.div_add_mod r.1 g
      have hrk : r.1 < k := r.isLt
      omega⟩

lemma groupSort_zero {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    groupSort 0 x = x := by
  simp [groupSort]

lemma groupSort_apply_of_pos {g k : ℕ} (hg : g ≠ 0) (x : EuclideanSpace ℝ (Fin k)) (r : Fin k) :
    (groupSort g x).ofLp r =
      (sortDescVec (toLp 2 fun j : Fin (min g (k - g * (r.1 / g))) ↦
        x.ofLp ⟨g * (r.1 / g) + j.1, by have h1 := j.isLt; omega⟩)).ofLp
        ⟨r.1 % g, by
          have hmod : r.1 % g < g := Nat.mod_lt r.1 (Nat.pos_of_ne_zero hg)
          have hdiv : g * (r.1 / g) + r.1 % g = r.1 := Nat.div_add_mod r.1 g
          have _hrk : r.1 < k := r.isLt
          omega⟩ := by
  simp [groupSort, hg]

/-- **Appendix D**: $\mathrm{GroupSort}(\cdot; g)$ is 1-Lipschitz on $\mathbb{R}^k$ for all
$g, k \in \mathbb{N}$. -/
theorem lipschitzWith_groupSort (g k : ℕ) :
    LipschitzWith 1 (groupSort g (k := k)) := by
  by_cases hg : g = 0
  · have hfun : groupSort 0 (k := k) = id := by ext z; simp [groupSort_zero]
    rw [hg, hfun]
    exact LipschitzWith.id
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have hg_pos : 0 < g := Nat.pos_of_ne_zero hg
    let numBlks := (k + g - 1) / g
    let blkLen : Fin numBlks → ℕ := fun b ↦ min g (k - g * b.1)
    let eBlk : (Σ b : Fin numBlks, Fin (blkLen b)) ≃ Fin k :=
      { toFun := fun p ↦ ⟨g * p.1.1 + p.2.1, by
          have h1 : p.2.1 < blkLen p.1 := p.2.isLt
          dsimp [blkLen] at h1
          omega⟩
        invFun := fun r ↦
          ⟨⟨r.1 / g, by
            have hrk : r.1 < k := r.isLt
            dsimp [numBlks]
            rw [Nat.div_lt_iff_lt_mul hg_pos]
            have hlt_mul := Nat.lt_mul_div_succ (k + g - 1) hg_pos
            have hmul_comm : ((k + g - 1) / g) * g + g = g * ((k + g - 1) / g + 1) := by ring
            have hk_lt : k ≤ (k + g - 1) / g * g := by
              have h1 : k + g ≤ g * ((k + g - 1) / g + 1) := by omega
              rw [← hmul_comm] at h1
              omega
            exact lt_of_lt_of_le hrk hk_lt⟩,
           ⟨r.1 % g, by
            have hmod : r.1 % g < g := Nat.mod_lt r.1 hg_pos
            have hdiv : g * (r.1 / g) + r.1 % g = r.1 := Nat.div_add_mod r.1 g
            have hrk : r.1 < k := r.isLt
            dsimp [blkLen]
            omega⟩⟩
        left_inv := by
          rintro ⟨⟨b, hb⟩, ⟨j, hj⟩⟩
          dsimp [blkLen] at hj
          have hj_lt : j < g := lt_of_lt_of_le hj (Nat.min_le_left _ _)
          have hdiv : (g * b + j) / g = b := by
            rw [Nat.mul_add_div hg_pos, Nat.div_eq_of_lt hj_lt, add_zero]
          have hmod : (g * b + j) % g = j := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
          refine Sigma.ext (Fin.ext hdiv) ?_
          refine (Fin.heq_ext_iff ?_).mpr hmod
          dsimp [blkLen]
          rw [hdiv]
        right_inv := by
          rintro ⟨r, hr⟩
          ext
          exact Nat.div_add_mod r g }
    have hsplit : ∀ z : EuclideanSpace ℝ (Fin k),
        ‖z‖ ^ 2 = ∑ b : Fin numBlks,
          ‖toLp 2 (fun j : Fin (blkLen b) ↦ z.ofLp (eBlk ⟨b, j⟩))‖ ^ 2 := by
      intro z
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      have hcomp := Equiv.sum_comp eBlk (fun r : Fin k ↦ z.ofLp r ^ 2)
      rw [← hcomp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsplit (groupSort g x - groupSort g y), hsplit (x - y)]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    let xb : EuclideanSpace ℝ (Fin (blkLen b)) :=
      toLp 2 fun j : Fin (blkLen b) ↦ x.ofLp (eBlk ⟨b, j⟩)
    let yb : EuclideanSpace ℝ (Fin (blkLen b)) :=
      toLp 2 fun j : Fin (blkLen b) ↦ y.ofLp (eBlk ⟨b, j⟩)
    have hblk_eq : (toLp 2 fun j : Fin (blkLen b) ↦
        (groupSort g x - groupSort g y).ofLp (eBlk ⟨b, j⟩)) =
        sortDescVec xb - sortDescVec yb := by
      have hcoord : ∀ (z : EuclideanSpace ℝ (Fin k)) (j : Fin (blkLen b)),
          (groupSort g z).ofLp (eBlk ⟨b, j⟩) =
          (sortDescVec (toLp 2 fun r : Fin (blkLen b) ↦ z.ofLp (eBlk ⟨b, r⟩))).ofLp j := by
        intro z j
        have hj_lt : j.1 < g := lt_of_lt_of_le j.isLt (Nat.min_le_left _ _)
        have hdiv : (g * b.1 + j.1) / g = b.1 := by
          rw [Nat.mul_add_div hg_pos, Nat.div_eq_of_lt hj_lt, add_zero]
        have hmod : (g * b.1 + j.1) % g = j.1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
        rw [groupSort_apply_of_pos hg, sortDescVec_apply, sortDescVec_apply]
        have hlen : min g (k - g * ((eBlk ⟨b, j⟩).1 / g)) = blkLen b := by
          simp [eBlk, hdiv, blkLen]
        have hlist :
            (List.ofFn fun i : Fin (min g (k - g * ((eBlk ⟨b, j⟩).1 / g))) ↦
              (toLp 2 fun j_1 : Fin (min g (k - g * ((eBlk ⟨b, j⟩).1 / g))) ↦
                z.ofLp ⟨g * ((eBlk ⟨b, j⟩).1 / g) + j_1.1, by omega⟩).ofLp i) =
            (List.ofFn fun r : Fin (blkLen b) ↦
              (toLp 2 fun r_1 : Fin (blkLen b) ↦ z.ofLp (eBlk ⟨b, r_1⟩)).ofLp r) := by
          refine List.ext_getElem (by simp [hlen]) fun m hm₁ hm₂ ↦ ?_
          simp only [List.getElem_ofFn, eBlk, Equiv.coe_fn_mk, hdiv]
          rfl
        rw [hlist]
        simp [eBlk, hmod]
      ext j
      simp only [PiLp.sub_apply]
      rw [hcoord x j, hcoord y j]
    have hxy_eq : (toLp 2 fun j : Fin (blkLen b) ↦
        (x - y).ofLp (eBlk ⟨b, j⟩)) = xb - yb := by
      ext j; simp [xb, yb]
    rw [hblk_eq, hxy_eq]
    have hlip := (lipschitzWith_sortDescVec (blkLen b)).dist_le_mul xb yb
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hlip
    exact pow_le_pow_left₀ (norm_nonneg _) hlip 2

private lemma abs_max_sub_max_le {a₁ a₂ b₁ b₂ c : ℝ}
    (h1 : |a₁ - b₁| ≤ c) (h2 : |a₂ - b₂| ≤ c) :
    |max a₁ a₂ - max b₁ b₂| ≤ c := by
  rw [abs_le] at h1 h2 ⊢
  rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]; exact h2
  · rw [max_eq_right ha, max_eq_left hb]; constructor <;> linarith
  · rw [max_eq_left ha, max_eq_right hb]; constructor <;> linarith
  · rw [max_eq_left ha, max_eq_left hb]; exact h1

private lemma abs_min_sub_min_le {a₁ a₂ b₁ b₂ c : ℝ}
    (h1 : |a₁ - b₁| ≤ c) (h2 : |a₂ - b₂| ≤ c) :
    |min a₁ a₂ - min b₁ b₂| ≤ c := by
  rw [abs_le] at h1 h2 ⊢
  rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]; exact h1
  · rw [min_eq_left ha, min_eq_right hb]; constructor <;> linarith
  · rw [min_eq_right ha, min_eq_left hb]; constructor <;> linarith
  · rw [min_eq_right ha, min_eq_right hb]; exact h2

private lemma insertDesc_getD_sub_le {a b c : ℝ} {xs ys : List ℝ}
    (hlen : xs.length = ys.length) (hab : |a - b| ≤ c)
    (hxs : ∀ j < xs.length, |xs.getD j 0 - ys.getD j 0| ≤ c) :
    ∀ j < (insertDesc a xs).length,
      |(insertDesc a xs).getD j 0 - (insertDesc b ys).getD j 0| ≤ c := by
  induction xs generalizing a b ys with
  | nil =>
    cases ys with
    | nil =>
      intro j hj
      simp [insertDesc] at hj
      rcases j with _ | j
      · simpa [insertDesc] using hab
      · omega
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      intro j hj
      rcases j with _ | j
      · simpa [insertDesc] using abs_max_sub_max_le hab (hxs 0 (by simp))
      · simp only [insertDesc, List.length_cons, Nat.succ_lt_succ_iff] at hj ⊢
        exact ih hlen (abs_min_sub_min_le hab (hxs 0 (by simp)))
          (fun i hi ↦ by simpa using hxs (i + 1) (Nat.succ_lt_succ hi)) j hj

private lemma sortDescList_getD_sub_le {c : ℝ} {xs ys : List ℝ}
    (hlen : xs.length = ys.length)
    (hxs : ∀ j < xs.length, |xs.getD j 0 - ys.getD j 0| ≤ c) :
    ∀ j < (sortDescList xs).length,
      |(sortDescList xs).getD j 0 - (sortDescList ys).getD j 0| ≤ c := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => intro j hj; simp [sortDescList] at hj
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      intro j hj
      simp only [sortDescList] at hj ⊢
      exact insertDesc_getD_sub_le
        (by simp [sortDescList_length, hlen])
        (by simpa using hxs 0 (by simp))
        (ih hlen fun i hi ↦ by simpa using hxs (i + 1) (Nat.succ_lt_succ hi)) j hj

/-- Coordinatewise $\ell^\infty$ non-expansiveness of `groupSort g`: if `|u_j - w_j| ≤ c` for
every coordinate `j`, then `|(groupSort g u)_r - (groupSort g w)_r| ≤ c` for every `r`. -/
theorem abs_sub_groupSort_le_of_coord_le (g k : ℕ)
    (u w : EuclideanSpace ℝ (Fin k)) (c : ℝ)
    (huw : ∀ j : Fin k, |u.ofLp j - w.ofLp j| ≤ c) (r : Fin k) :
    |(groupSort g u).ofLp r - (groupSort g w).ofLp r| ≤ c := by
  by_cases hg : g = 0
  · simp [hg, groupSort_zero, huw r]
  · simp only [groupSort_apply_of_pos hg, sortDescVec_apply]
    set blk := r.1 / g
    set len := min g (k - g * blk)
    have hmod_lt_g : r.1 % g < g := Nat.mod_lt r.1 (Nat.pos_of_ne_zero hg)
    have hmod_lt_rem : r.1 % g < k - g * blk := by
      have hd : g * blk + r.1 % g = r.1 := Nat.div_add_mod r.1 g
      have hrk : r.1 < k := r.isLt
      omega
    have hmod : r.1 % g < len := lt_min hmod_lt_g hmod_lt_rem
    refine sortDescList_getD_sub_le (by simp) (fun j hj ↦ ?_) (r.1 % g)
      (by simp only [sortDescList_length, List.length_ofFn]; exact hmod)
    simp only [List.length_ofFn] at hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, ↓reduceDIte, Option.getD_some]
    exact huw _

/-- **Equation (D.2)**: on $\mathbb{R}^3$, $\mathrm{GroupSort}(x_{1:3}; 2) =
(\max\{x_1, x_2\}, \min\{x_1, x_2\}, x_3)^\top$. -/
theorem groupSort2_three_eq (x : EuclideanSpace ℝ (Fin 3)) :
    groupSort 2 x =
      toLp 2 ![max (x.ofLp 0) (x.ofLp 1), min (x.ofLp 0) (x.ofLp 1), x.ofLp 2] := by
  ext r
  fin_cases r <;>
    simp [groupSort_apply_of_pos (by decide : (2 : ℕ) ≠ 0), sortDescVec_apply,
      sortDescList, insertDesc, List.ofFn_succ, List.ofFn_zero]

private noncomputable def pairMaxMinLayer {h : ℕ} (i j : Fin h) (hij : i ≠ j) :
    {Φ : EuclideanSpace ℝ (Fin h) → EuclideanSpace ℝ (Fin h) //
      Φ ∈ gradFlowLayerSet h Real.relu ∧
      ∀ x : EuclideanSpace ℝ (Fin h),
        (Φ x).ofLp i = max (x.ofLp i) (x.ofLp j) ∧
        (Φ x).ofLp j = min (x.ofLp i) (x.ofLp j) ∧
        ∀ r : Fin h, r ≠ i → r ≠ j → (Φ x).ofLp r = x.ofLp r} := by
  let c : ℝ := 1 / Real.sqrt 2
  have hc_nonneg : 0 ≤ c := by positivity
  have hc_sq : c ^ 2 = 1 / 2 := by
    rw [show c ^ 2 = (1 / Real.sqrt 2) ^ 2 from rfl, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let W : Matrix (Fin 1) (Fin h) ℝ :=
    Matrix.of fun _ l ↦ if l = i then -c else if l = j then c else 0
  have hsum_pair : ∀ (f : Fin h → ℝ),
      (∑ l : Fin h, (if l = i then -c else if l = j then c else 0) * f l) = c * (f j - f i) := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ l ∈ (Finset.univ.erase i).erase j,
        (if l = i then -c else if l = j then c else 0) * f l = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp [hli, hlj]
    rw [hrest]
    simp [hij.symm]
    ring
  have hW_norm : ‖W‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have hrow : (W *ᵥ u.ofLp) 0 = c * (u.ofLp j - u.ofLp i) := by
      simpa only [W, Matrix.of_apply, Matrix.mulVec, dotProduct] using hsum_pair u.ofLp
    have hW0 : ‖toLp 2 (W *ᵥ u.ofLp)‖ ^ 2 = ((W *ᵥ u.ofLp) 0) ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq]
    have hu_sq : u.ofLp i ^ 2 + u.ofLp j ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      have hsub : ({i, j} : Finset (Fin h)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun r _ _ ↦ sq_nonneg (u.ofLp r))
      rwa [Finset.sum_pair hij] at hsum2
    refine hW0.le.trans ?_
    rw [hrow, mul_pow, hc_sq]
    nlinarith [sq_nonneg (u.ofLp j + u.ofLp i)]
  let Φ : EuclideanSpace ℝ (Fin h) → EuclideanSpace ℝ (Fin h) :=
    gradFlowStep Real.relu W 0 2
  refine ⟨Φ, ⟨1, W, 0, 2, zero_le_two, le_rfl, hW_norm, rfl⟩, fun x ↦ ?_⟩
  have hlin : (∑ l : Fin h, W 0 l * x.ofLp l) = c * (x.ofLp j - x.ofLp i) := by
    simpa only [W, Matrix.of_apply] using hsum_pair x.ofLp
  have hrelu : Real.relu (c * (x.ofLp j - x.ofLp i)) = c * Real.relu (x.ofLp j - x.ofLp i) := by
    simpa [smul_eq_mul] using Real.relu_smul_of_nonneg hc_nonneg (x.ofLp j - x.ofLp i)
  refine ⟨?_, ?_, ?_⟩
  · simp only [Φ, gradFlowStep_apply, Fin.sum_univ_one, PiLp.zero_apply, add_zero, hlin, hrelu]
    simp only [W, Matrix.of_apply, ↓reduceIte]
    have hmax : x.ofLp i + Real.relu (x.ofLp j - x.ofLp i) = max (x.ofLp i) (x.ofLp j) := by
      rw [Real.relu_def]
      rcases le_total (x.ofLp i) (x.ofLp j) with h | h
      · simp [max_eq_right (sub_nonneg.mpr h), max_eq_right h]
      · simp [max_eq_left (sub_nonpos.mpr h), max_eq_left h]
    calc
      x.ofLp i - 2 * (-c * (c * Real.relu (x.ofLp j - x.ofLp i))) =
          x.ofLp i + 2 * c ^ 2 * Real.relu (x.ofLp j - x.ofLp i) := by ring
      _ = max (x.ofLp i) (x.ofLp j) := by rw [hc_sq]; linarith
  · simp only [Φ, gradFlowStep_apply, Fin.sum_univ_one, PiLp.zero_apply, add_zero, hlin, hrelu]
    simp only [W, Matrix.of_apply, ↓reduceIte, hij.symm]
    have hmin : x.ofLp j - Real.relu (x.ofLp j - x.ofLp i) = min (x.ofLp i) (x.ofLp j) := by
      rw [Real.relu_def]
      rcases le_total (x.ofLp i) (x.ofLp j) with h | h
      · simp [max_eq_right (sub_nonneg.mpr h), min_eq_left h]
      · simp [max_eq_left (sub_nonpos.mpr h), min_eq_right h]
    calc
      x.ofLp j - 2 * (c * (c * Real.relu (x.ofLp j - x.ofLp i))) =
          x.ofLp j - 2 * c ^ 2 * Real.relu (x.ofLp j - x.ofLp i) := by ring
      _ = min (x.ofLp i) (x.ofLp j) := by rw [hc_sq]; linarith
  · intro r hri hrj
    simp [Φ, gradFlowStep_apply, W, hri, hrj]

/-- **Equation (D.5)**: $\mathrm{GroupSort}(\cdot; 3) : \mathbb{R}^3 \to \mathbb{R}^3$ is the
composition $\Phi_3 \circ \Phi_2 \circ \Phi_1$ of three residual layers in
$\mathcal{E}_{3,\mathrm{ReLU}}$. -/
theorem groupSort3_eq_comp_gradFlowStep :
    ∃ Φ₁ Φ₂ Φ₃ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      Φ₁ ∈ gradFlowLayerSet 3 Real.relu ∧
      Φ₂ ∈ gradFlowLayerSet 3 Real.relu ∧
      Φ₃ ∈ gradFlowLayerSet 3 Real.relu ∧
      groupSort 3 (k := 3) = Φ₃ ∘ Φ₂ ∘ Φ₁ := by
  obtain ⟨Φ₁, hΦ₁, hact₁⟩ := pairMaxMinLayer (0 : Fin 3) 1 (by decide)
  obtain ⟨Φ₂, hΦ₂, hact₂⟩ := pairMaxMinLayer (0 : Fin 3) 2 (by decide)
  obtain ⟨Φ₃, hΦ₃, hact₃⟩ := pairMaxMinLayer (1 : Fin 3) 2 (by decide)
  refine ⟨Φ₁, Φ₂, Φ₃, hΦ₁, hΦ₂, hΦ₃, ?_⟩
  ext x r
  obtain ⟨h10, h11, h1_other⟩ := hact₁ x
  obtain ⟨h20, h22, h2_other⟩ := hact₂ (Φ₁ x)
  obtain ⟨h31, h32, h3_other⟩ := hact₃ (Φ₂ (Φ₁ x))
  have h12 : (Φ₁ x).ofLp 2 = x.ofLp 2 := h1_other 2 (by decide) (by decide)
  have h21 : (Φ₂ (Φ₁ x)).ofLp 1 = (Φ₁ x).ofLp 1 := h2_other 1 (by decide) (by decide)
  have h30 : (Φ₃ (Φ₂ (Φ₁ x))).ofLp 0 = (Φ₂ (Φ₁ x)).ofLp 0 := h3_other 0 (by decide) (by decide)
  have hgs_eval : ∀ r' : Fin 3, (groupSort 3 (k := 3) x).ofLp r' =
      (sortDescList [x.ofLp 0, x.ofLp 1, x.ofLp 2]).getD r'.1 0 := by
    intro r'
    have hdiv : r'.1 / 3 = 0 := Nat.div_eq_of_lt r'.isLt
    have hmod : r'.1 % 3 = r'.1 := Nat.mod_eq_of_lt r'.isLt
    simp only [groupSort_apply_of_pos (by decide : (3 : ℕ) ≠ 0), sortDescVec_apply,
      hdiv, Nat.mul_zero, Nat.sub_zero, Nat.min_self, hmod]
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    rfl
  simp only [Function.comp_apply]
  rw [hgs_eval r]
  rcases r with ⟨_ | _ | _ | _, hr⟩
  · have hr0 : (⟨0, hr⟩ : Fin 3) = 0 := rfl
    rw [hr0, h30, h20, h10, h12]
    simp only [Fin.val_zero, sortDescList, insertDesc, List.getD_cons_zero]
    rcases le_total (x.ofLp 0) (x.ofLp 1) with h01 | h01 <;>
      rcases le_total (x.ofLp 1) (x.ofLp 2) with h12' | h12' <;>
      rcases le_total (x.ofLp 0) (x.ofLp 2) with h02 | h02 <;>
      simp [h01, h12', h02] <;> linarith
  · have hr1 : (⟨1, hr⟩ : Fin 3) = 1 := rfl
    rw [hr1, h31, h21, h22, h10, h11, h12]
    simp only [Fin.val_one, sortDescList, insertDesc, List.getD_cons_succ, List.getD_cons_zero]
    rcases le_total (x.ofLp 0) (x.ofLp 1) with h01 | h01 <;>
      rcases le_total (x.ofLp 1) (x.ofLp 2) with h12' | h12' <;>
      rcases le_total (x.ofLp 0) (x.ofLp 2) with h02 | h02 <;>
      simp [h01, h12', h02] <;> linarith
  · have hr2 : (⟨2, hr⟩ : Fin 3) = 2 := rfl
    rw [hr2, h32, h21, h22, h10, h11, h12]
    simp only [Fin.val_two, sortDescList, insertDesc, List.getD_cons_succ, List.getD_cons_zero]
    rcases le_total (x.ofLp 0) (x.ofLp 1) with h01 | h01 <;>
      rcases le_total (x.ofLp 1) (x.ofLp 2) with h12' | h12' <;>
      rcases le_total (x.ofLp 0) (x.ofLp 2) with h02 | h02 <;>
      simp [h01, h12', h02] <;> linarith
  · omega

end GroupSortActivation

end Papers.arxiv_2505_12003
