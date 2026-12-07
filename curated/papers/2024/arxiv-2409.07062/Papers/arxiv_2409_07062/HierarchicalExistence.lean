module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janet D. Godolphin, James D. E. Grant,
   "Identifiability of Polynomial Models from First Principles and via a Gr\"obner Basis
   Approach", arXiv:2409.07062, https://arxiv.org/abs/2409.07062. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Papers.arxiv_2409_07062.Defs

import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Existence of Hierarchical Identifiable Saturated (`HIS`) Models

Formalization of Section 3 of Godolphin and Grant (`arXiv:2409.07062`):
- Vandermonde degree basis: every design `𝒟` admits monomials `α_1, ..., α_{n-1}`
  with `d(α_q) = q` such that `{1, x^{α_1}, ..., x^{α_{n-1}}}` is a basis of `ℝ^n`.
- High-degree reduction: every monomial vector `x^α` (in particular with
  `d(α) ≥ n`) is a linear combination of monomial vectors of total degree strictly less than `n`.
- Constructive greedy degree-by-degree procedure (`greedyStep`) and existence of a hierarchical
  identifiable saturated (`HIS`) model.

## Main declarations

- `Design.exists_linearCombination_injective`: existence of a linear combination `z = ∑ c_j x_j`
  with `n` distinct entries.
- `Design.exists_monomial_basis`: Proposition 3.1, existence of a basis of `ℝ^n`
  consisting of `1` and monomial vectors `x^{α_q}` of total degree `q = 1, ..., n - 1`.
- `Design.monomialVec_mem_span_degree_lt`: Corollary 3.2, expressing any monomial
  vector `x^α` in terms of monomial vectors of total degree `< n`.
- `Design.greedyStep`, `Design.subset_greedyStep`, `Design.monomialVec_mem_span_greedyStep`,
  `Design.greedyStep_linearIndepOn`, `Design.greedyStep_isHierarchical`: the practitioner
  degree-by-degree model construction procedure.
- `Design.exists_isHIS`: Theorem 3.3, every design supports at least one `HIS`
  model.

## Source correspondence

Corresponds to `main.tex`, Section 3:
- Proposition 3.1 (`\label{van}`, lines 278–308) → `Design.exists_monomial_basis`.
- Corollary 3.2 (`\label{cor1}`, lines 311–314) → `Design.monomialVec_mem_span_degree_lt`.
- Theorem 3.3 (`\label{hier}`, lines 325–357) → `Design.greedyStep`, `Design.exists_isHIS`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_07062

/-! ### 1. Separating linear combinations and Vandermonde degree basis -/

/-- Given finitely many points in `ℝ^r`, there exists a linear functional `c : Fin r → ℝ`
separating all distinct points. -/
private lemma exists_linearCombination_separating {ι : Type*} [Finite ι] :
    ∀ {r : ℕ} (x : ι → (Fin r → ℝ)), ∃ c : Fin r → ℝ,
      ∀ i₁ i₂ : ι, (∑ j : Fin r, c j * x i₁ j) = (∑ j : Fin r, c j * x i₂ j) → x i₁ = x i₂
  | 0, x => ⟨0, fun _ _ _ ↦ funext fun j ↦ j.elim0⟩
  | r + 1, x => by
    classical
    have := Fintype.ofFinite ι
    obtain ⟨c', hc'⟩ := exists_linearCombination_separating (fun i ↦ Fin.init (x i))
    let f : ι → ℝ := fun i ↦ ∑ j : Fin r, c' j * Fin.init (x i) j
    let g : ι → ℝ := fun i ↦ x i (Fin.last r)
    let bad : Finset ℝ :=
      Finset.univ.image (fun p : ι × ι ↦ (f p.1 - f p.2) / (g p.2 - g p.1))
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨Fin.snoc c' t, fun i₁ i₂ h ↦ ?_⟩
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at h
    change f i₁ + t * g i₁ = f i₂ + t * g i₂ at h
    by_cases hg : g i₁ = g i₂
    · rw [hg] at h
      have hf : f i₁ = f i₂ := add_right_cancel h
      have hinit : Fin.init (x i₁) = Fin.init (x i₂) := hc' i₁ i₂ hf
      ext j
      refine Fin.lastCases ?_ (fun k ↦ congrFun hinit k) j
      exact hg
    · exfalso
      apply ht
      refine Finset.mem_image.mpr ⟨(i₁, i₂), Finset.mem_univ _, ?_⟩
      have hsub : g i₂ - g i₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
      rw [div_eq_iff hsub]
      linarith

namespace Design

variable {n r : ℕ} (D : Design n r)

/-- There exists `c : Fin r → ℝ` such that `z_i = ∑_j c_j x_{ij}` has `n` distinct entries. -/
theorem exists_linearCombination_injective :
    ∃ c : Fin r → ℝ, Function.Injective (fun i : Fin n ↦ ∑ j : Fin r, c j * D.matrix i j) := by
  obtain ⟨c, hc⟩ := exists_linearCombination_separating D.matrix
  exact ⟨c, fun i₁ i₂ h ↦ D.distinct_points (hc i₁ i₂ h)⟩

private lemma degree_add_single_one (α : Fin r →₀ ℕ) (j : Fin r) :
    (α + Finsupp.single j 1).degree = α.degree + 1 := by
  simp [map_add, Finsupp.degree_single]

private lemma degree_lt_of_lt {α β : Fin r →₀ ℕ} (h : α < β) : α.degree < β.degree := by
  rw [Finsupp.lt_def] at h
  have hsum_eq : ∀ γ : Fin r →₀ ℕ, γ.degree = ∑ j : Fin r, γ j := fun γ ↦ by
    rw [Finsupp.degree]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ Finsupp.notMem_support_iff.mp hj
  rw [hsum_eq α, hsum_eq β]
  exact Finset.sum_lt_sum (fun j _ ↦ h.1 j)
    ⟨h.2.choose, Finset.mem_univ _, h.2.choose_spec⟩

/-- Any power `(∑_j c_j x_j)^q` of a linear combination of the columns of `X_𝒟` lies in the
linear span of monomial vectors of total degree `q`. -/
private lemma linearCombination_pow_mem_span (D : Design n r) (c : Fin r → ℝ) :
    ∀ q : ℕ, (fun i : Fin n ↦ (∑ j : Fin r, c j * D.matrix i j) ^ q) ∈
      Submodule.span ℝ {v : Fin n → ℝ | ∃ α : Fin r →₀ ℕ, α.degree = q ∧ D.monomialVec α = v}
  | 0 => by
    simp only [pow_zero]
    exact Submodule.subset_span ⟨0, by simp [Finsupp.degree], D.monomialVec_zero⟩
  | q + 1 => by
    have hpow : (fun i : Fin n ↦ (∑ j : Fin r, c j * D.matrix i j) ^ (q + 1)) =
        ∑ j : Fin r, c j • (fun i : Fin n ↦
          D.matrix i j * (∑ k : Fin r, c k * D.matrix i k) ^ q) := by
      ext i
      simp [pow_succ', Finset.sum_mul, mul_assoc]
    rw [hpow]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    have ih := linearCombination_pow_mem_span D c q
    refine Submodule.span_induction
      (p := fun u _ ↦ (fun i : Fin n ↦ D.matrix i j * u i) ∈
        Submodule.span ℝ {v : Fin n → ℝ | ∃ α : Fin r →₀ ℕ, α.degree = q + 1 ∧ D.monomialVec α = v})
      ?_ ?_ ?_ ?_ ih
    · rintro _ ⟨α, hα, rfl⟩
      have hmul : (fun i : Fin n ↦ D.matrix i j * D.monomialVec α i) =
          D.monomialVec (α + Finsupp.single j 1) := by
        ext i
        rw [D.monomialVec_add, Pi.mul_apply, D.monomialVec_single]
        dsimp only
        rw [pow_one, mul_comm]
      rw [hmul]
      exact Submodule.subset_span ⟨α + Finsupp.single j 1, by rw [degree_add_single_one, hα], rfl⟩
    · have : (fun i : Fin n ↦ D.matrix i j * (0 : Fin n → ℝ) i) = 0 := by ext i; simp
      rw [this]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      have : (fun i : Fin n ↦ D.matrix i j * (a + b) i) =
          (fun i ↦ D.matrix i j * a i) + (fun i ↦ D.matrix i j * b i) := by
        ext i; simp [mul_add]
      rw [this]
      exact Submodule.add_mem _ ha hb
    · intro a b _ hb
      have : (fun i : Fin n ↦ D.matrix i j * (a • b) i) =
          a • (fun i : Fin n ↦ D.matrix i j * b i) := by
        ext i; simp [mul_left_comm]
      rw [this]
      exact Submodule.smul_mem _ _ hb

/-- Steinitz exchange step: if `B` is a linearly independent family indexed by `Fin n` and
`B q ∈ span S`, then `B q` can be replaced by some `w ∈ S` preserving linear independence. -/
private lemma exists_replace_of_mem_span {B : Fin n → (Fin n → ℝ)}
    (hB : LinearIndependent ℝ B) (q : Fin n) {S : Set (Fin n → ℝ)}
    (hq : B q ∈ Submodule.span ℝ S) :
    ∃ w ∈ S, LinearIndependent ℝ (Function.update B q w) := by
  by_contra hall
  push Not at hall
  have hsub : S ⊆ Submodule.span ℝ (B '' {k : Fin n | k ≠ q}) := by
    intro w hw
    by_contra hnot
    have hli_rest : LinearIndepOn ℝ B {k : Fin n | k ≠ q} :=
      hB.comp (fun x : {k : Fin n | k ≠ q} ↦ x.1) Subtype.val_injective
    have hq_not : q ∉ ({k : Fin n | k ≠ q} : Set (Fin n)) := by simp
    have hli_ins : LinearIndepOn ℝ (Function.update B q w) (insert q {k : Fin n | k ≠ q}) := by
      rw [linearIndepOn_insert hq_not]
      have hupd_eq : Set.EqOn (Function.update B q w) B {k : Fin n | k ≠ q} :=
        fun k hk ↦ Function.update_of_ne hk _ _
      refine ⟨hli_rest.congr hupd_eq.symm, ?_⟩
      rw [Function.update_self, Set.image_congr hupd_eq]
      exact hnot
    have huniv : insert q {k : Fin n | k ≠ q} = (Set.univ : Set (Fin n)) := by
      ext k
      simp [em]
    rw [huniv] at hli_ins
    have hli_full : LinearIndependent ℝ (Function.update B q w) :=
      hli_ins.comp (fun k : Fin n ↦ (⟨k, Set.mem_univ k⟩ : (Set.univ : Set (Fin n))))
        (fun a b h ↦ Subtype.mk.inj h)
    exact hall w hw hli_full
  have hq_span : B q ∈ Submodule.span ℝ (B '' {k : Fin n | k ≠ q}) :=
    Submodule.span_le.mpr hsub hq
  exact hB.notMem_span_image (by simp : q ∉ ({k : Fin n | k ≠ q} : Set (Fin n))) hq_span

/-- **Proposition 3.1**: For any design `𝒟`, there exist monomials
`α_1, ..., α_{n-1}` with `d(α_j) = j` such that the monomial vectors `1, x^{α_1}, ..., x^{α_{n-1}}`
are linearly independent and form a basis for `ℝ^n`. -/
theorem exists_monomial_basis :
    ∃ α : Fin (n - 1) → (Fin r →₀ ℕ),
      (∀ k : Fin (n - 1), (α k).degree = k.1 + 1) ∧
      LinearIndependent ℝ (Fin.cons (D.monomialVec 0)
        (fun k : Fin (n - 1) ↦ D.monomialVec (α k))) := by
  obtain ⟨c, hc⟩ := D.exists_linearCombination_injective
  let z : Fin n → ℝ := fun i ↦ ∑ j : Fin r, c j * D.matrix i j
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.vandermonde z
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (hc.ne hj.ne')
  have hV_li : LinearIndependent ℝ (fun q : Fin n ↦ fun i : Fin n ↦ z i ^ q.1) := by
    have hunit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hdet)
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hmul : Matrix.mulVec V g = 0 := by
      ext row
      simpa [V, Matrix.mulVec, dotProduct, mul_comm] using congrFun hg row
    exact congrFun
      (Matrix.mulVec_injective_of_isUnit hunit (hmul.trans (Matrix.mulVec_zero V).symm)) i
  let candFamily (m : ℕ) (α : Fin m → (Fin r →₀ ℕ)) (q : Fin n) : Fin n → ℝ :=
    if hq0 : q.1 = 0 then D.monomialVec 0
    else if hqm : q.1 ≤ m then D.monomialVec (α ⟨q.1 - 1, by omega⟩)
    else fun i : Fin n ↦ z i ^ q.1
  have hstep : ∀ m : ℕ, m ≤ n - 1 →
      ∃ α : Fin m → (Fin r →₀ ℕ),
        (∀ k : Fin m, (α k).degree = k.1 + 1) ∧
        LinearIndependent ℝ (candFamily m α) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun k ↦ k.elim0, ?_⟩
      convert hV_li using 1
      ext q i
      simp only [candFamily]
      split_ifs with hq0 hqm
      · simp [hq0]
      · omega
      · rfl
    | succ m ih =>
      intro hm
      obtain ⟨α, hdeg, hli⟩ := ih (Nat.le_of_succ_le hm)
      have hmn : m + 1 < n := by omega
      let q₀ : Fin n := ⟨m + 1, hmn⟩
      have hBq₀ : candFamily m α q₀ = fun i : Fin n ↦ z i ^ (m + 1) := by
        simp [candFamily, q₀]
      have hspan : candFamily m α q₀ ∈ Submodule.span ℝ
          {v : Fin n → ℝ | ∃ β : Fin r →₀ ℕ, β.degree = m + 1 ∧ D.monomialVec β = v} := by
        rw [hBq₀]
        exact linearCombination_pow_mem_span D c (m + 1)
      obtain ⟨w, hw, hli'⟩ := exists_replace_of_mem_span hli q₀ hspan
      obtain ⟨β, hβdeg, rfl⟩ := hw
      let α' : Fin (m + 1) → (Fin r →₀ ℕ) := Fin.snoc α β
      refine ⟨α', ?_, ?_⟩
      · intro k
        refine Fin.lastCases ?_ (fun k' ↦ ?_) k
        · simp [α', hβdeg]
        · simp [α', hdeg k']
      · convert hli' using 1
        ext q i
        by_cases hq : q = q₀
        · subst hq
          simp only [candFamily, q₀, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            le_refl, Nat.add_sub_cancel, Function.update_self, α']
          have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
          rw [hlast, Fin.snoc_last]
        · have hqne : q.1 ≠ m + 1 := fun h ↦ hq (Fin.ext h)
          rw [Function.update_of_ne hq]
          simp only [candFamily]
          split_ifs with hq0 hqm1 hqm
          · rfl
          · simp only [α']
            have hidx : (⟨q.1 - 1, by omega⟩ : Fin (m + 1)) =
                (⟨q.1 - 1, by omega⟩ : Fin m).castSucc := rfl
            rw [hidx, Fin.snoc_castSucc]
          · omega
          · omega
          · rfl
  obtain ⟨α, hdeg, hli⟩ := hstep (n - 1) le_rfl
  refine ⟨α, hdeg, ?_⟩
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.one_le_of_lt D.one_lt_points)
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr hn_eq
  have hli' : LinearIndependent ℝ (candFamily (n - 1) α ∘ e) := hli.comp e e.injective
  convert hli' using 1
  ext q i
  rcases q with ⟨_ | q', hq'⟩
  · simp [candFamily, e]
  · have hle : q' + 1 ≤ n - 1 := by omega
    simp only [Function.comp_apply, candFamily, e, finCongr_apply, Fin.val_cast,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hle, Nat.add_sub_cancel]
    rfl

/-- **Corollary 3.2**: For any design `𝒟` and any monomial `α` (in particular
with `d(α) ≥ n`), the monomial vector `x^α` is a linear combination of monomial vectors of total
degree strictly less than `n`. -/
theorem monomialVec_mem_span_degree_lt (α : Fin r →₀ ℕ) :
    D.monomialVec α ∈ Submodule.span ℝ
      {v : Fin n → ℝ | ∃ β : Fin r →₀ ℕ, β.degree < n ∧ D.monomialVec β = v} := by
  obtain ⟨γ, hdeg, hli⟩ := D.exists_monomial_basis
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.one_le_of_lt D.one_lt_points)
  let B : Fin ((n - 1) + 1) → (Fin n → ℝ) :=
    Fin.cons (D.monomialVec 0) (fun k : Fin (n - 1) ↦ D.monomialVec (γ k))
  have hcard : Fintype.card (Fin ((n - 1) + 1)) = Module.finrank ℝ (Fin n → ℝ) := by
    simp [hn_eq]
  have htop : Submodule.span ℝ (Set.range B) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank hcard
  have hmem : D.monomialVec α ∈ Submodule.span ℝ (Set.range B) := by
    rw [htop]
    exact Submodule.mem_top
  refine Submodule.span_le.mpr ?_ hmem
  rintro _ ⟨q, rfl⟩
  refine Fin.cases ?_ (fun k ↦ ?_) q
  · exact Submodule.subset_span
      ⟨0, by simp [Finsupp.degree, Nat.zero_lt_of_lt D.one_lt_points], rfl⟩
  · refine Submodule.subset_span ⟨γ k, ?_, rfl⟩
    rw [hdeg k]
    omega

/-! ### 2. Constructive greedy procedure and existence of `HIS` models -/

/-- Recursive step of the greedy basis-selection algorithm. -/
noncomputable def greedyStep (D : Design n r) :
    Finset (Fin r →₀ ℕ) → List (Fin r →₀ ℕ) → Finset (Fin r →₀ ℕ)
  | S, [] => S
  | S, α :: L =>
    by
      classical
      exact if D.monomialVec α ∈ Submodule.span ℝ (D.monomialVec '' (S : Set (Fin r →₀ ℕ))) then
        greedyStep D S L
      else
        greedyStep D (insert α S) L

private lemma greedyStep_nil (S : Finset (Fin r →₀ ℕ)) :
    D.greedyStep S [] = S := rfl

private lemma greedyStep_cons_of_mem {S : Finset (Fin r →₀ ℕ)} {α : Fin r →₀ ℕ}
    {L : List (Fin r →₀ ℕ)}
    (hmem : D.monomialVec α ∈ Submodule.span ℝ (D.monomialVec '' (S : Set (Fin r →₀ ℕ)))) :
    D.greedyStep S (α :: L) = D.greedyStep S L := by
  simp [greedyStep, hmem]

private lemma greedyStep_cons_of_notMem {S : Finset (Fin r →₀ ℕ)} {α : Fin r →₀ ℕ}
    {L : List (Fin r →₀ ℕ)}
    (hnot : D.monomialVec α ∉ Submodule.span ℝ (D.monomialVec '' (S : Set (Fin r →₀ ℕ)))) :
    D.greedyStep S (α :: L) = D.greedyStep (insert α S) L := by
  simp [greedyStep, hnot]

theorem subset_greedyStep (S : Finset (Fin r →₀ ℕ)) (L : List (Fin r →₀ ℕ)) :
    S ⊆ D.greedyStep S L := by
  induction L generalizing S with
  | nil => rw [greedyStep_nil]
  | cons α L ih =>
    by_cases hmem : D.monomialVec α ∈ Submodule.span ℝ (D.monomialVec '' (S : Set (Fin r →₀ ℕ)))
    · rw [greedyStep_cons_of_mem D hmem]
      exact ih S
    · rw [greedyStep_cons_of_notMem D hmem]
      exact (Finset.subset_insert α S).trans (ih (insert α S))

theorem monomialVec_mem_span_greedyStep {S : Finset (Fin r →₀ ℕ)} {L : List (Fin r →₀ ℕ)}
    {α : Fin r →₀ ℕ} (hα : α ∈ L) :
    D.monomialVec α ∈
      Submodule.span ℝ (D.monomialVec '' (D.greedyStep S L : Set (Fin r →₀ ℕ))) := by
  induction L generalizing S with
  | nil => simp at hα
  | cons β L ih =>
    by_cases hmem : D.monomialVec β ∈ Submodule.span ℝ (D.monomialVec '' (S : Set (Fin r →₀ ℕ)))
    · rw [greedyStep_cons_of_mem D hmem]
      rcases List.mem_cons.mp hα with rfl | hαL
      · exact Submodule.span_mono
          (Set.image_mono (Finset.coe_subset.mpr (D.subset_greedyStep S L))) hmem
      · exact ih hαL
    · rw [greedyStep_cons_of_notMem D hmem]
      rcases List.mem_cons.mp hα with rfl | hαL
      · exact Submodule.subset_span
          ⟨α, D.subset_greedyStep (insert α S) L (Finset.mem_insert_self α S), rfl⟩
      · exact ih hαL

theorem greedyStep_linearIndepOn {S : Finset (Fin r →₀ ℕ)} (L : List (Fin r →₀ ℕ))
    (hS : LinearIndepOn ℝ D.monomialVec (S : Set (Fin r →₀ ℕ))) :
    LinearIndepOn ℝ D.monomialVec (D.greedyStep S L : Set (Fin r →₀ ℕ)) := by
  induction L generalizing S with
  | nil => rwa [greedyStep_nil]
  | cons α L ih =>
    by_cases hmem : D.monomialVec α ∈ Submodule.span ℝ (D.monomialVec '' (S : Set (Fin r →₀ ℕ)))
    · rw [greedyStep_cons_of_mem D hmem]
      exact ih hS
    · rw [greedyStep_cons_of_notMem D hmem]
      refine ih ?_
      rw [Finset.coe_insert]
      exact hS.insert hmem

theorem greedyStep_isHierarchical {S : Finset (Fin r →₀ ℕ)} {L : List (Fin r →₀ ℕ)}
    (hH : IsHierarchical S)
    (hcand : ∀ α ∈ L, ∀ β : Fin r →₀ ℕ, β < α → β ∈ S) :
    IsHierarchical (D.greedyStep S L) := by
  induction L generalizing S with
  | nil => rwa [greedyStep_nil]
  | cons α L ih =>
    have hcandL : ∀ γ ∈ L, ∀ β : Fin r →₀ ℕ, β < γ → β ∈ S :=
      fun γ hγ ↦ hcand γ (List.mem_cons_of_mem α hγ)
    by_cases hmem : D.monomialVec α ∈ Submodule.span ℝ (D.monomialVec '' (S : Set (Fin r →₀ ℕ)))
    · rw [greedyStep_cons_of_mem D hmem]
      exact ih hH hcandL
    · rw [greedyStep_cons_of_notMem D hmem]
      refine ih ?_ (fun γ hγ β hβ ↦ Finset.mem_insert_of_mem (hcandL γ hγ β hβ))
      intro x y hx hyx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · rcases eq_or_lt_of_le hyx with rfl | hlt
        · exact Finset.mem_insert_self y S
        · exact Finset.mem_insert_of_mem (hcand _ List.mem_cons_self y hlt)
      · exact Finset.mem_insert_of_mem (hH hxS hyx)

private lemma greedyStep_mem_span_lt_of_notMem {S : Finset (Fin r →₀ ℕ)} {L : List (Fin r →₀ ℕ)}
    (hsorted : L.Pairwise (fun a b ↦ toDegLex a < toDegLex b))
    (hS_lt : ∀ δ ∈ S, ∀ γ ∈ L, toDegLex δ < toDegLex γ)
    {α : Fin r →₀ ℕ} (hαL : α ∈ L) (hαnot : α ∉ D.greedyStep S L) :
    D.monomialVec α ∈ Submodule.span ℝ
      (D.monomialVec '' {δ ∈ D.greedyStep S L | toDegLex δ < toDegLex α}) := by
  induction L generalizing S with
  | nil => simp at hαL
  | cons β L ih =>
    rw [List.pairwise_cons] at hsorted
    by_cases hmem : D.monomialVec β ∈ Submodule.span ℝ (D.monomialVec '' (S : Set (Fin r →₀ ℕ)))
    · rw [greedyStep_cons_of_mem D hmem] at hαnot ⊢
      rcases List.mem_cons.mp hαL with h_eq | hαL'
      · cases h_eq
        refine Submodule.span_mono (Set.image_mono ?_) hmem
        intro δ hδ
        simp only [Set.mem_ofPred_eq]
        exact ⟨D.subset_greedyStep S L hδ, hS_lt δ hδ α List.mem_cons_self⟩
      · exact ih hsorted.2 (fun δ hδ γ hγ ↦ hS_lt δ hδ γ (List.mem_cons_of_mem β hγ)) hαL' hαnot
    · rw [greedyStep_cons_of_notMem D hmem] at hαnot ⊢
      rcases List.mem_cons.mp hαL with h_eq | hαL'
      · cases h_eq
        exact absurd (D.subset_greedyStep (insert α S) L (Finset.mem_insert_self α S)) hαnot
      · refine ih hsorted.2 (fun δ hδ γ hγ ↦ ?_) hαL' hαnot
        rcases Finset.mem_insert.mp hδ with rfl | hδS
        · exact hsorted.1 γ hγ
        · exact hS_lt δ hδS γ (List.mem_cons_of_mem β hγ)

private lemma greedyStep_subset_union (S : Finset (Fin r →₀ ℕ)) (L : List (Fin r →₀ ℕ)) :
    D.greedyStep S L ⊆ S ∪ L.toFinset := by
  induction L generalizing S with
  | nil => simp [greedyStep_nil]
  | cons a L ih =>
    rw [List.toFinset_cons]
    by_cases hmem : D.monomialVec a ∈ Submodule.span ℝ (D.monomialVec '' (S : Set (Fin r →₀ ℕ)))
    · rw [greedyStep_cons_of_mem D hmem]
      exact (ih S).trans (Finset.union_subset_union_right (Finset.subset_insert a _))
    · rw [greedyStep_cons_of_notMem D hmem]
      refine (ih (insert a S)).trans ?_
      intro x hx
      simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
      tauto

/-- The finite set of all monomials of total degree `q` in `r` indeterminates. -/
noncomputable def monomialsOfDegree (r q : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : Fin r ↦ q)).filter fun α ↦ α.degree = q

theorem mem_monomialsOfDegree {r q : ℕ} {α : Fin r →₀ ℕ} :
    α ∈ monomialsOfDegree r q ↔ α.degree = q := by
  simp only [monomialsOfDegree, Finset.mem_filter, Finset.mem_Iic]
  refine ⟨fun h ↦ h.2, fun hdeg ↦ ⟨fun j ↦ ?_, hdeg⟩⟩
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  have hle : α j ≤ α.degree := by
    rw [Finsupp.degree]
    by_cases hj : j ∈ α.support
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
    · simp [Finsupp.notMem_support_iff.mp hj]
  omega

/-- Candidate monomials of total degree `q` whose strict constituents all lie in `S`. -/
noncomputable def hierarchicalCandidates (S : Finset (Fin r →₀ ℕ)) (q : ℕ) :
    Finset (Fin r →₀ ℕ) :=
  (monomialsOfDegree r q).filter fun α ↦ ∀ β ∈ Finset.Iio α, β ∈ S

private def degLexRel (r : ℕ) (a b : Fin r →₀ ℕ) : Prop :=
  toDegLex a ≤ toDegLex b

private instance instIsTransDegLexRel (r : ℕ) : IsTrans (Fin r →₀ ℕ) (degLexRel r) :=
  ⟨fun _ _ _ h1 h2 ↦ le_trans h1 h2⟩

private instance instAntisymmDegLexRel (r : ℕ) : Std.Antisymm (degLexRel r) :=
  ⟨fun _ _ h1 h2 ↦ toDegLex.injective (le_antisymm h1 h2)⟩

private instance instTotalDegLexRel (r : ℕ) : Std.Total (degLexRel r) :=
  ⟨fun a b ↦ le_total (toDegLex a) (toDegLex b)⟩

private noncomputable def degLexStep (D : Design n r) : ℕ → Finset (Fin r →₀ ℕ)
  | 0 => {0}
  | q + 1 => by
    classical
    exact D.greedyStep (degLexStep D q)
      ((hierarchicalCandidates (degLexStep D q) (q + 1)).sort (degLexRel r))

private lemma degLexStep_zero (D : Design n r) : degLexStep D 0 = {0} := rfl

private lemma degLexStep_succ (D : Design n r) (q : ℕ) :
    degLexStep D (q + 1) = by
      classical
      exact D.greedyStep (degLexStep D q)
        ((hierarchicalCandidates (degLexStep D q) (q + 1)).sort (degLexRel r)) := by
  simp only [degLexStep]

private lemma degLexStep_isHierarchical (D : Design n r) :
    ∀ q : ℕ, IsHierarchical (degLexStep D q)
  | 0 => by
    intro α β hα hβα
    rw [degLexStep_zero, Finset.mem_singleton] at hα ⊢
    subst hα
    exact le_bot_iff.mp hβα
  | q + 1 => by
    classical
    rw [degLexStep_succ]
    refine D.greedyStep_isHierarchical (degLexStep_isHierarchical D q) ?_
    intro α hα β hβ
    rw [Finset.mem_sort, hierarchicalCandidates, Finset.mem_filter] at hα
    exact hα.2 β (Finset.mem_Iio.mpr hβ)

private lemma degLexStep_linearIndepOn (D : Design n r) :
    ∀ q : ℕ, LinearIndepOn ℝ D.monomialVec (degLexStep D q : Set (Fin r →₀ ℕ))
  | 0 => by
    rw [degLexStep_zero, Finset.coe_singleton, linearIndepOn_singleton_iff]
    intro h0
    have hn0 : 0 < n := Nat.zero_lt_of_lt D.one_lt_points
    simpa using congrFun h0 ⟨0, hn0⟩
  | q + 1 => by
    classical
    rw [degLexStep_succ]
    exact D.greedyStep_linearIndepOn _ (degLexStep_linearIndepOn D q)

private lemma degLexStep_mono (D : Design n r) {q₁ q₂ : ℕ} (hle : q₁ ≤ q₂) :
    degLexStep D q₁ ⊆ degLexStep D q₂ := by
  classical
  induction hle with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
    rw [degLexStep_succ]
    exact ih.trans (D.subset_greedyStep (degLexStep D m) _)

private lemma degLexStep_degree_le (D : Design n r) :
    ∀ q : ℕ, ∀ δ ∈ degLexStep D q, δ.degree ≤ q
  | 0, δ, hδ => by
    rw [degLexStep_zero, Finset.mem_singleton] at hδ
    subst hδ
    simp [Finsupp.degree]
  | q + 1, δ, hδ => by
    classical
    rw [degLexStep_succ] at hδ
    rcases Finset.mem_union.mp (D.greedyStep_subset_union _ _ hδ) with hδq | hδc
    · exact (degLexStep_degree_le D q δ hδq).trans (Nat.le_succ q)
    · rw [List.mem_toFinset, Finset.mem_sort, hierarchicalCandidates, Finset.mem_filter,
        mem_monomialsOfDegree] at hδc
      exact hδc.1.le

private lemma degLexStep_trunc (D : Design n r) {m : ℕ} :
    ∀ (k : ℕ) (x : Fin r →₀ ℕ), x ∈ degLexStep D k → x.degree ≤ m → x ∈ degLexStep D m
  | 0, x, hx, _ => degLexStep_mono D (Nat.zero_le m) hx
  | k + 1, x, hx, hxm => by
    classical
    by_cases hkm : k + 1 ≤ m
    · exact degLexStep_mono D hkm hx
    · have hx' := hx
      rw [degLexStep_succ] at hx'
      rcases Finset.mem_union.mp (D.greedyStep_subset_union _ _ hx') with hxk | hxc
      · exact degLexStep_trunc D k x hxk hxm
      · rw [List.mem_toFinset, Finset.mem_sort, hierarchicalCandidates, Finset.mem_filter,
          mem_monomialsOfDegree] at hxc
        omega

private lemma degLexStep_span (D : Design n r) :
    ∀ q : ℕ, ∀ α : Fin r →₀ ℕ, α.degree ≤ q →
      D.monomialVec α ∈ Submodule.span ℝ (D.monomialVec '' (degLexStep D q : Set (Fin r →₀ ℕ)))
  | 0, α, hα => by
    have h0 : α = 0 := by
      ext j
      by_contra hj
      have hpos : 0 < α.degree := by
        rw [Finsupp.degree]
        exact Finset.sum_pos (fun k hk ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
          ⟨j, Finsupp.mem_support_iff.mpr hj⟩
      omega
    subst h0
    exact Submodule.subset_span ⟨0, by simp [degLexStep_zero], rfl⟩
  | q + 1, α, hα => by
    classical
    rcases Nat.lt_or_eq_of_le hα with hlt | heq
    · exact Submodule.span_mono
        (Set.image_mono (Finset.coe_subset.mpr (degLexStep_mono D (Nat.le_succ q))))
        (degLexStep_span D q α (Nat.lt_succ_iff.mp hlt))
    · revert heq
      refine WellFounded.induction (wellFounded_lt (α := DegLex (Fin r →₀ ℕ)))
        (C := fun d ↦ (ofDegLex d).degree = q + 1 →
          D.monomialVec (ofDegLex d) ∈
            Submodule.span ℝ (D.monomialVec '' (degLexStep D (q + 1) : Set (Fin r →₀ ℕ))))
        (toDegLex α) (fun d ihd hdeg ↦ ?_)
      let γ : Fin r →₀ ℕ := ofDegLex d
      have hγdeg : γ.degree = q + 1 := hdeg
      by_cases hcand : γ ∈ hierarchicalCandidates (degLexStep D q) (q + 1)
      · rw [degLexStep_succ]
        exact D.monomialVec_mem_span_greedyStep ((Finset.mem_sort (degLexRel r)).mpr hcand)
      · simp only [hierarchicalCandidates, Finset.mem_filter, mem_monomialsOfDegree,
          hγdeg, true_and, not_forall, Finset.mem_Iio] at hcand
        let missing := (Finset.Iio γ).filter (fun η ↦ η ∉ degLexStep D q)
        have hmissing_ne : missing.Nonempty := by
          obtain ⟨β₀, hβ₀γ, hβ₀not⟩ := hcand
          exact ⟨β₀, Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hβ₀γ, hβ₀not⟩⟩
        let missingDegLex := missing.image toDegLex
        have hmd_ne : missingDegLex.Nonempty := hmissing_ne.image _
        let bMin := missingDegLex.min' hmd_ne
        have hbMin_mem : bMin ∈ missingDegLex := Finset.min'_mem _ _
        obtain ⟨β, hβ_miss, hβ_eq⟩ := Finset.mem_image.mp hbMin_mem
        rw [Finset.mem_filter, Finset.mem_Iio] at hβ_miss
        obtain ⟨hβγ, hβnot⟩ := hβ_miss
        have hβdeg : β.degree ≤ q := by
          have hlt : β.degree < γ.degree := degree_lt_of_lt hβγ
          omega
        have hβ_pos : 1 ≤ β.degree := by
          by_contra h0
          have hβ0 : β = 0 := by
            ext j
            by_contra hj
            have hpos : 0 < β.degree := by
              rw [Finsupp.degree]
              exact Finset.sum_pos (fun k hk ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
                ⟨j, Finsupp.mem_support_iff.mpr hj⟩
            omega
          subst hβ0
          exact hβnot (degLexStep_mono D (Nat.zero_le q) (by simp [degLexStep_zero]))
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : β.degree ≠ 0)
        have hβ_cand : β ∈ hierarchicalCandidates (degLexStep D m) (m + 1) := by
          rw [hierarchicalCandidates, Finset.mem_filter, mem_monomialsOfDegree]
          refine ⟨hm, fun η hη ↦ ?_⟩
          rw [Finset.mem_Iio] at hη
          have hη_in_q : η ∈ degLexStep D q := by
            by_contra hηnot
            have hη_miss : toDegLex η ∈ missingDegLex :=
              Finset.mem_image.mpr ⟨η, Finset.mem_filter.mpr
                ⟨Finset.mem_Iio.mpr (hη.trans hβγ), hηnot⟩, rfl⟩
            have hle_min : bMin ≤ toDegLex η := Finset.min'_le _ _ hη_miss
            have hlt_deg : toDegLex η < toDegLex β := by
              rw [Finsupp.DegLex.lt_iff]
              left
              exact degree_lt_of_lt hη
            rw [← hβ_eq] at hle_min
            exact not_lt_of_ge hle_min hlt_deg
          have hη_deg_m : η.degree ≤ m := by
            have := degree_lt_of_lt hη
            omega
          exact degLexStep_trunc D q η hη_in_q hη_deg_m
        have hβ_not_m1 : β ∉ degLexStep D (m + 1) :=
          fun h ↦ hβnot (degLexStep_mono D (by omega) h)
        have hβspan : D.monomialVec β ∈ Submodule.span ℝ
            (D.monomialVec '' {δ ∈ degLexStep D (m + 1) | toDegLex δ < toDegLex β}) := by
          rw [degLexStep_succ] at hβ_not_m1 ⊢
          refine D.greedyStep_mem_span_lt_of_notMem ?_ ?_
            ((Finset.mem_sort (degLexRel r)).mpr hβ_cand) hβ_not_m1
          · have hpw := Finset.pairwise_sort
              (hierarchicalCandidates (degLexStep D m) (m + 1)) (degLexRel r)
            have hnd := Finset.sort_nodup
              (hierarchicalCandidates (degLexStep D m) (m + 1)) (degLexRel r)
            exact (hpw.and hnd).imp fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne
          · intro δ hδ η hη
            rw [Finset.mem_sort, hierarchicalCandidates, Finset.mem_filter, mem_monomialsOfDegree]
              at hη
            rw [Finsupp.DegLex.lt_iff]
            simp only [ofDegLex_toDegLex]
            left
            have := degLexStep_degree_le D m δ hδ
            omega
        have hmul : D.monomialVec γ = D.monomialVec β * D.monomialVec (γ - β) := by
          rw [← D.monomialVec_add, add_tsub_cancel_of_le hβγ.le]
        change D.monomialVec γ ∈ _
        rw [hmul]
        refine Submodule.span_induction
          (p := fun v _ ↦ v * D.monomialVec (γ - β) ∈
            Submodule.span ℝ (D.monomialVec '' (degLexStep D (q + 1) : Set (Fin r →₀ ℕ))))
          ?_ ?_ ?_ ?_ hβspan
        · rintro _ ⟨δ, ⟨_, hδlt⟩, rfl⟩
          have hδ_le_β : δ.degree ≤ β.degree := by
            rw [Finsupp.DegLex.lt_iff] at hδlt
            simp only [ofDegLex_toDegLex] at hδlt
            rcases hδlt with hlt | ⟨heq', _⟩
            · exact hlt.le
            · exact heq'.le
          have hsum_deg : (δ + (γ - β)).degree ≤ q + 1 := by
            rw [map_add]
            have hsub_deg : (γ - β).degree + β.degree = γ.degree := by
              rw [← map_add, tsub_add_cancel_of_le hβγ.le]
            omega
          have hprod : D.monomialVec δ * D.monomialVec (γ - β) = D.monomialVec (δ + (γ - β)) :=
            (D.monomialVec_add δ (γ - β)).symm
          rw [hprod]
          rcases Nat.lt_or_eq_of_le hsum_deg with hlt' | heq'
          · exact Submodule.span_mono
              (Set.image_mono (Finset.coe_subset.mpr (degLexStep_mono D (Nat.le_succ q))))
              (degLexStep_span D q _ (Nat.lt_succ_iff.mp hlt'))
          · have hdlt : toDegLex (δ + (γ - β)) < d := by
              have hadd : toDegLex (δ + (γ - β)) < toDegLex (β + (γ - β)) := by
                rw [toDegLex_add, toDegLex_add]
                exact add_lt_add_left hδlt (toDegLex (γ - β))
              have hγeq : β + (γ - β) = γ := add_tsub_cancel_of_le hβγ.le
              simpa [γ, hγeq] using hadd
            exact ihd (toDegLex (δ + (γ - β))) hdlt heq'
        · rw [zero_mul]
          exact Submodule.zero_mem _
        · intro a b _ _ ha hb
          rw [add_mul]
          exact Submodule.add_mem _ ha hb
        · intro a b _ hb
          rw [smul_mul_assoc]
          exact Submodule.smul_mem _ _ hb

/-- **Theorem 3.3**: Every design `𝒟` supports at least one hierarchical
identifiable saturated (`HIS`) model. -/
theorem exists_isHIS : ∃ M : Finset (Fin r →₀ ℕ), D.IsHIS M := by
  let M := degLexStep D (n - 1)
  have hM_li : LinearIndependent ℝ (fun α : M ↦ D.monomialVec α.1) :=
    degLexStep_linearIndepOn D (n - 1)
  have hM_id : D.IsIdentifiable M :=
    (D.isIdentifiable_iff_linearIndependent M).mpr hM_li
  have hM_span : Submodule.span ℝ (D.monomialVec '' (M : Set (Fin r →₀ ℕ))) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨γ, hγdeg, hγli⟩ := D.exists_monomial_basis
    have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.one_le_of_lt D.one_lt_points)
    let B : Fin ((n - 1) + 1) → (Fin n → ℝ) :=
      Fin.cons (D.monomialVec 0) (fun k : Fin (n - 1) ↦ D.monomialVec (γ k))
    have hBtop : Submodule.span ℝ (Set.range B) = ⊤ :=
      hγli.span_eq_top_of_card_eq_finrank (by simp [hn_eq])
    have hvB : v ∈ Submodule.span ℝ (Set.range B) := by rw [hBtop]; exact Submodule.mem_top
    refine Submodule.span_le.mpr ?_ hvB
    rintro _ ⟨q, rfl⟩
    refine Fin.cases ?_ (fun k ↦ ?_) q
    · exact degLexStep_span D (n - 1) 0 (by simp [Finsupp.degree])
    · refine degLexStep_span D (n - 1) (γ k) ?_
      rw [hγdeg k]
      omega
  have hM_card : M.card = n := by
    have hrange : Set.range (fun α : M ↦ D.monomialVec α.1) =
        D.monomialVec '' (M : Set (Fin r →₀ ℕ)) := by
      ext x; simp
    have hfin := finrank_span_eq_card hM_li
    rw [hrange, hM_span, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_coe] at hfin
    exact hfin.symm
  exact ⟨M, degLexStep_isHierarchical D (n - 1), hM_id, hM_card⟩

end Design

end Papers.arxiv_2409_07062
