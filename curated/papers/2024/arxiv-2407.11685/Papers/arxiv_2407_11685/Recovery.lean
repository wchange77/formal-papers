module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Felzenszwalb, "Deconvolution with a
   Box", arXiv:2407.11685, https://arxiv.org/abs/2407.11685. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11685.Kernel

/-!
# Nullspace Property and Exact $\ell_1$ Sparse Recovery

Formalizes the nullspace property for box convolution kernels and Theorem 1 of Felzenszwalb
(2024): any discrete signal $x \in \mathbb{R}^n$ with $|\mathrm{supp}(x)| < \lfloor n/k \rfloor$
is the unique $\ell_1$-norm minimizer among all solutions to $Ax = y$ (regular box convolution)
and among all solutions to $Bx = y$ (circular box convolution).

## Main declarations

- `Papers.arxiv_2407_11685.nullspace_property_regularBoxMatrix`: strict nullspace inequality
  $\|z_S\|_1 < \|z_{\bar{S}}\|_1$ for nonzero $z \in \ker(A)$ and $|S| < \lfloor n/k \rfloor$.
- `Papers.arxiv_2407_11685.nullspace_property_circularBoxMatrix`: strict nullspace inequality
  for nonzero $z \in \ker(B)$ and $|S| < \lfloor n/k \rfloor$.
- `Papers.arxiv_2407_11685.unique_l1_minimizer_regular`: Theorem 1 for regular box
  convolution $Ax = y$.
- `Papers.arxiv_2407_11685.unique_l1_minimizer_circular`: Theorem 1 for circular box
  convolution $Bx = y$.

## Source correspondence

- `box2.tex` (`arXiv:2407.11685`), lines 151–194: Theorem 1 (`thm`
  at line 151) and its proof (`proof` at lines 156–194), including the nullspace property lemma
  (lines 161–180).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_11685

open scoped BigOperators Matrix

/-- **Nullspace Property for Regular Box Convolution**: For $1 \le k \le n$, if
$S \subseteq \mathrm{Fin}\,n$ satisfies $|S| < \lfloor n/k \rfloor$ and $z \in \ker(A)$ is nonzero,
then $\|z_S\|_1 < \|z_{\bar{S}}\|_1$. -/
theorem nullspace_property_regularBoxMatrix {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Finset (Fin n)} (hS : S.card < n / k)
    {z : Fin n → ℝ} (hz : z ∈ LinearMap.ker (regularBoxMatrix n k).mulVecLin) (hz0 : z ≠ 0) :
    l1Norm (restrictToSet (S : Set (Fin n)) z) < l1Norm (restrictToSet (S : Set (Fin n))ᶜ z) := by
  obtain ⟨hper, hsum⟩ := (mem_ker_regularBoxMatrix_iff hk1 hkn z).mp hz
  let u : Fin k → ℝ := fun r ↦ z ⟨r.val, Nat.lt_of_lt_of_le r.isLt hkn⟩
  have husum : ∑ r : Fin k, u r = 0 := hsum
  have hkpos : 0 < k := by omega
  have hfin_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩
  obtain ⟨rStar, _, hrStar_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin k)) (fun r ↦ |u r|) hfin_ne
  have hu_pos : 0 < ∑ r : Fin k, |u r| := by
    by_contra hle
    have hzero : ∑ r : Fin k, |u r| = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hzero
    apply hz0
    ext j
    rw [hper j]
    have hmod := hzero ⟨j.val % k, Nat.mod_lt j.val hkpos⟩ (Finset.mem_univ _)
    exact abs_eq_zero.mp hmod
  have hmax_le_rest : |u rStar| ≤ ∑ r ∈ Finset.univ.erase rStar, |u r| := by
    have herase := Finset.add_sum_erase Finset.univ u (Finset.mem_univ rStar)
    rw [husum] at herase
    have hneg : -u rStar = ∑ r ∈ Finset.univ.erase rStar, u r := by linarith
    calc
      |u rStar| = |-u rStar| := (abs_neg _).symm
      _ = |∑ r ∈ Finset.univ.erase rStar, u r| := by rw [hneg]
      _ ≤ ∑ r ∈ Finset.univ.erase rStar, |u r| := Finset.abs_sum_le_sum_abs _ _
  have h2max : 2 * |u rStar| ≤ ∑ r : Fin k, |u r| := by
    have herase := Finset.add_sum_erase Finset.univ (fun r ↦ |u r|) (Finset.mem_univ rStar)
    linarith
  have hS_bound : l1Norm (restrictToSet (S : Set (Fin n)) z) ≤ (S.card : ℝ) * |u rStar| := by
    rw [restrictToSet_coe_finset, l1Norm_restrictToFinset]
    calc
      ∑ j ∈ S, |z j| =
          ∑ j ∈ S, |u ⟨j.val % k, Nat.mod_lt j.val hkpos⟩| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hper j]
      _ ≤ ∑ _j ∈ S, |u rStar| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact hrStar_max ⟨j.val % k, Nat.mod_lt j.val hkpos⟩ (Finset.mem_univ _)
      _ = (S.card : ℝ) * |u rStar| := by
        simp [Finset.sum_const, nsmul_eq_mul]
  let m : ℕ := n / k
  have hmk : m * k ≤ n := Nat.div_mul_le_self n k
  let embed : Fin m × Fin k → Fin n := fun p ↦
    ⟨p.1.val * k + p.2.val, by
      have hq : p.1.val + 1 ≤ m := p.1.isLt
      have hmul : p.1.val * k + k ≤ m * k := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right k hq
      have hr : p.2.val < k := p.2.isLt
      omega⟩
  have hembed_inj : Function.Injective embed := by
    intro p₁ p₂ hEq
    have hval := congrArg Fin.val hEq
    dsimp only [embed] at hval
    have hr₁ : p₁.2.val < k := p₁.2.isLt
    have hr₂ : p₂.2.val < k := p₂.2.isLt
    have hqeq : p₁.1.val = p₂.1.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : p₁.1.val * k + k ≤ p₂.1.val * k := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right k hlt
        omega
      · have hmul : p₂.1.val * k + k ≤ p₁.1.val * k := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right k hgt
        omega
    have hreq : p₁.2.val = p₂.2.val := by
      rw [hqeq] at hval
      omega
    exact Prod.ext (Fin.ext hqeq) (Fin.ext hreq)
  have htotal_lower : ((m : ℕ) : ℝ) * ∑ r : Fin k, |u r| ≤ l1Norm z := by
    have himg_le :
        ∑ j ∈ (Finset.univ : Finset (Fin m × Fin k)).image embed, |z j| ≤
          ∑ j : Fin n, |z j| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hembed_inj h), Fintype.sum_prod_type] at himg_le
    have hinner :
        (∑ q : Fin m, ∑ r : Fin k, |z (embed (q, r))|) =
          ((m : ℕ) : ℝ) * ∑ r : Fin k, |u r| := by
      have hq_eq : ∀ q : Fin m, (∑ r : Fin k, |z (embed (q, r))|) = ∑ r : Fin k, |u r| := by
        intro q
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hper (embed (q, r))]
        have hmod : (q.val * k + r.val) % k = r.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        congr 2
        exact Fin.ext hmod
      simp [hq_eq, Finset.sum_const, nsmul_eq_mul]
    rw [l1Norm_def]
    rw [hinner] at himg_le
    exact himg_le
  have hSm : ((S.card + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hS
  have hdecomp := l1Norm_eq_add_compl S z
  have hstep1 :
      ((S.card : ℝ) + 1) * ∑ r : Fin k, |u r| ≤
        (m : ℝ) * ∑ r : Fin k, |u r| := by
    have hcast : ((S.card + 1 : ℕ) : ℝ) = (S.card : ℝ) + 1 := by push_cast; rfl
    rw [← hcast]
    exact mul_le_mul_of_nonneg_right hSm (le_of_lt hu_pos)
  have hstep2 :
      (S.card : ℝ) * (2 * |u rStar|) + ∑ r : Fin k, |u r| ≤
        ((S.card : ℝ) + 1) * ∑ r : Fin k, |u r| := by
    have hS_nonneg : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith

/-- **Nullspace Property for Circular Box Convolution**: For $1 \le k \le n$, if
$S \subseteq \mathrm{Fin}\,n$ satisfies $|S| < \lfloor n/k \rfloor$ and $z \in \ker(B)$ is nonzero,
then $\|z_S\|_1 < \|z_{\bar{S}}\|_1$. -/
theorem nullspace_property_circularBoxMatrix {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Finset (Fin n)} (hS : S.card < n / k)
    {z : Fin n → ℝ} (hz : z ∈ LinearMap.ker (circularBoxMatrix n k).mulVecLin) (hz0 : z ≠ 0) :
    l1Norm (restrictToSet (S : Set (Fin n)) z) < l1Norm (restrictToSet (S : Set (Fin n))ᶜ z) :=
  nullspace_property_regularBoxMatrix hk1 hkn hS
    (ker_circularBoxMatrix_le_regularBoxMatrix hk1 hkn hz) hz0

/-- **Theorem 1 (Regular Box Convolution)**: For $1 \le k \le n$, if $Ax = y$ and
$|\mathrm{supp}(x)| < \lfloor n/k \rfloor$, then $x$ is the unique $\ell_1$-norm minimizer among
all solutions to $Ax' = y$. -/
theorem unique_l1_minimizer_regular {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {x : Fin n → ℝ} {y : Fin (n - k + 1) → ℝ}
    (hx : regularBoxMatrix n k *ᵥ x = y) (hsupp : l0Norm x < n / k)
    {x' : Fin n → ℝ} (hx' : regularBoxMatrix n k *ᵥ x' = y) :
    l1Norm x ≤ l1Norm x' ∧ (x' ≠ x → l1Norm x < l1Norm x') := by
  by_cases hEq : x' = x
  · subst hEq
    exact ⟨le_rfl, fun h ↦ absurd rfl h⟩
  · suffices hlt : l1Norm x < l1Norm x' from ⟨le_of_lt hlt, fun _ ↦ hlt⟩
    classical
    let z : Fin n → ℝ := x' - x
    have hz0 : z ≠ 0 := sub_ne_zero.mpr hEq
    have hz_ker : z ∈ LinearMap.ker (regularBoxMatrix n k).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      dsimp [z]
      rw [Matrix.mulVec_sub, hx', hx, sub_self]
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
    have hScard : S.card < n / k := by
      rw [← l0Norm_eq_card_filter]
      exact hsupp
    have hnsp := nullspace_property_regularBoxMatrix hk1 hkn hScard hz_ker hz0
    have hx'_eq : x' = x + z := by
      ext i
      simp [z]
    have hdecomp := l1Norm_eq_add_compl S (x + z)
    have h_on_S :
        restrictToSet (S : Set (Fin n)) (x + z) = x + restrictToSet (S : Set (Fin n)) z := by
      ext i
      by_cases hi : i ∈ S
      · have hi' : i ∈ (S : Set (Fin n)) := hi
        simp [hi', hi]
      · have hi' : i ∉ (S : Set (Fin n)) := hi
        have hxi : x i = 0 := by
          simpa [S] using hi
        simp [hi', hi, hxi]
    have h_on_compl :
        restrictToSet (S : Set (Fin n))ᶜ (x + z) = restrictToSet (S : Set (Fin n))ᶜ z := by
      ext i
      by_cases hi : i ∈ S
      · have hi' : i ∉ (S : Set (Fin n))ᶜ := by simpa using hi
        simp [hi']
      · have hi' : i ∈ (S : Set (Fin n))ᶜ := by simpa using hi
        have hxi : x i = 0 := by
          simpa [S] using hi
        simp [hi', hxi]
    have hS_lower :
        l1Norm x - l1Norm (restrictToSet (S : Set (Fin n)) z) ≤
          l1Norm (restrictToSet (S : Set (Fin n)) (x + z)) := by
      rw [h_on_S]
      exact l1Norm_add_ge_sub x (restrictToSet (S : Set (Fin n)) z)
    rw [hx'_eq, hdecomp, h_on_compl]
    linarith

/-- **Theorem 1 (Circular Box Convolution)**: For $1 \le k \le n$, if $Bx = y$ and
$|\mathrm{supp}(x)| < \lfloor n/k \rfloor$, then $x$ is the unique $\ell_1$-norm minimizer among
all solutions to $Bx' = y$. -/
theorem unique_l1_minimizer_circular {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {x y : Fin n → ℝ} (hx : circularBoxMatrix n k *ᵥ x = y) (hsupp : l0Norm x < n / k)
    {x' : Fin n → ℝ} (hx' : circularBoxMatrix n k *ᵥ x' = y) :
    l1Norm x ≤ l1Norm x' ∧ (x' ≠ x → l1Norm x < l1Norm x') := by
  have hz_ker : (x' - x) ∈ LinearMap.ker (circularBoxMatrix n k).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hx', hx, sub_self]
  have hz_reg := ker_circularBoxMatrix_le_regularBoxMatrix hk1 hkn hz_ker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero] at hz_reg
  exact unique_l1_minimizer_regular hk1 hkn rfl hsupp hz_reg

end Papers.arxiv_2407_11685
