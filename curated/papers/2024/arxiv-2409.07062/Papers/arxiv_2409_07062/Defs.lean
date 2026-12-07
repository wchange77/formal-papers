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

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Designs, Monomials, and Hierarchical Identifiable Models

Core definitions and first-principles necessary conditions from Section 2 of
Godolphin and Grant (`arXiv:2409.07062`).

## Main declarations

- `Design`: an experimental design of `n > 1` distinct points in `ℝ^r` whose `j`-th indeterminate
  takes `n_j > 1` distinct values for each `j : Fin r`.
- `Design.levelCount`: the number `n_j` of distinct levels taken by indeterminate `x_j`.
- `Design.monomialVec`: the evaluation column vector `x^α ∈ ℝ^n` of a multi-index `α : Fin r →₀ ℕ`.
- `Design.modelMatrix`: the `n × |M|` model matrix `W_{𝒟ℳ}` for a finite monomial set `M`.
- `Design.IsIdentifiable`, `Design.IsSaturated`: estimability (`rank W_{𝒟ℳ} = |M|`) and saturation
  (`|M| = n`).
- `IsConstituent`, `IsHierarchical`, `Design.IsHI`, `Design.IsHIS`, `Design.statisticalFan`:
  downward-closed polynomial models (`HI` and `HIS` models) and the statistical fan of `𝒟`.
- `prod_succ_le_of_mem_isHI`: necessary condition `∏ j, (α_j + 1) ≤ n` for `α` to belong to an
  `HI` model (Theorem 2.9).

## Source correspondence

Corresponds to Section 2 of `arXiv:2409.07062`:
- Design and design matrix (Eq. (2.1)) → `Design`, `Design.levelCount`.
- Monomials, total degree, and constituent monomials (Definition 2.2) → `Fin r →₀ ℕ`,
  `Finsupp.degree`, `IsConstituent`, `constituents`, `card_constituents`.
- Model matrix (Eq. (2.3), Definition 2.5) → `Design.monomialVec`, `Design.modelMatrix`.
- Identifiable and saturated models (Definition 2.6) → `Design.IsIdentifiable`,
  `Design.IsSaturated`.
- Hierarchical models (Definition 2.8) → `IsHierarchical`, `Design.IsHI`,
  `Design.IsHIS`, `Design.statisticalFan`.
- Necessary condition on constituent count (Theorem 2.9) →
  `prod_succ_le_of_mem_isHI`.
-/

@[expose] public section

namespace Papers.arxiv_2409_07062

/-! ### 1. Experimental designs and design matrices -/

/-- An experimental design `𝒟` consisting of `n > 1` distinct points in `ℝ^r` (rows of the
`n × r` design matrix `X_𝒟`), where each indeterminate `x_j` takes `n_j > 1` distinct values. -/
@[ext]
structure Design (n r : ℕ) where
  /-- The `n × r` design matrix `X_𝒟`, whose `i`-th row is the `i`-th design point. -/
  matrix : Matrix (Fin n) (Fin r) ℝ
  /-- The `n` design points (rows of `X_𝒟`) are pairwise distinct. -/
  distinct_points : Function.Injective matrix
  /-- A design has `n > 1` distinct points. -/
  one_lt_points : 1 < n
  /-- Each indeterminate `x_j` takes `n_j > 1` distinct values across the design points. -/
  one_lt_levels : ∀ j : Fin r, 1 < (Finset.univ.image (fun i : Fin n ↦ matrix i j)).card

namespace Design

/-- A design with `n > 1` distinct points must have at least one indeterminate (`0 < r`). -/
theorem pos_vars {n r : ℕ} (D : Design n r) : 0 < r := by
  rcases r with _ | r
  · have h01 : (⟨0, Nat.zero_lt_of_lt D.one_lt_points⟩ : Fin n) = ⟨1, D.one_lt_points⟩ :=
      D.distinct_points (funext fun j ↦ j.elim0)
    exact absurd (congrArg Fin.val h01) Nat.zero_ne_one
  · exact Nat.succ_pos r

variable {n r : ℕ} (D : Design n r)

/-- The set of distinct values taken by the `j`-th indeterminate `x_j` in `𝒟`. -/
noncomputable def levelSet (j : Fin r) : Finset ℝ :=
  Finset.univ.image (fun i : Fin n ↦ D.matrix i j)

theorem levelSet_def (j : Fin r) :
    D.levelSet j = Finset.univ.image (fun i : Fin n ↦ D.matrix i j) := rfl

/-- The number `n_j` of distinct values taken by the `j`-th indeterminate `x_j` in `𝒟`. -/
noncomputable def levelCount (j : Fin r) : ℕ :=
  (D.levelSet j).card

theorem levelCount_def (j : Fin r) : D.levelCount j = (D.levelSet j).card := rfl

/-- Each indeterminate takes `n_j > 1` distinct values (`1 < D.levelCount j`). -/
theorem one_lt_levelCount (j : Fin r) : 1 < D.levelCount j :=
  D.one_lt_levels j

/-- Every `levelCount j` is at most `n`. -/
theorem levelCount_le (j : Fin r) : D.levelCount j ≤ n := by
  rw [levelCount_def, levelSet_def]
  exact Finset.card_image_le.trans (by simp)

/-! ### 2. Monomial vectors and model matrices -/

/-- The `n × 1` monomial vector `x^α` for a multi-index `α : Fin r →₀ ℕ`, whose `i`-th entry is
`∏ j, x_{ij}^{α_j}`. -/
def monomialVec (α : Fin r →₀ ℕ) : Fin n → ℝ :=
  fun i ↦ ∏ j : Fin r, D.matrix i j ^ α j

theorem monomialVec_def (α : Fin r →₀ ℕ) :
    D.monomialVec α = fun i ↦ ∏ j : Fin r, D.matrix i j ^ α j := rfl

@[simp]
theorem monomialVec_apply (α : Fin r →₀ ℕ) (i : Fin n) :
    D.monomialVec α i = ∏ j : Fin r, D.matrix i j ^ α j := rfl

@[simp]
theorem monomialVec_zero : D.monomialVec 0 = 1 := by
  ext i
  simp

@[simp]
theorem monomialVec_single (j : Fin r) (k : ℕ) :
    D.monomialVec (Finsupp.single j k) = fun i ↦ D.matrix i j ^ k := by
  ext i
  simp [Finsupp.single_apply]

theorem monomialVec_add (α β : Fin r →₀ ℕ) :
    D.monomialVec (α + β) = D.monomialVec α * D.monomialVec β := by
  ext i
  simp [pow_add, Finset.prod_mul_distrib]

theorem monomialVec_eq_eval_monomial (α : Fin r →₀ ℕ) (i : Fin n) :
    D.monomialVec α i = MvPolynomial.eval (D.matrix i) (MvPolynomial.monomial α (1 : ℝ)) := by
  rw [monomialVec_apply, MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
  exact (Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ by
    rw [Finsupp.notMem_support_iff.mp hj, pow_zero]).symm

/-- The `n × |M|` model matrix `W_{𝒟ℳ}` whose columns are the monomial vectors `x^α` for
`α ∈ M`. -/
def modelMatrix (M : Finset (Fin r →₀ ℕ)) : Matrix (Fin n) M ℝ :=
  Matrix.of fun i α ↦ D.monomialVec α.1 i

theorem modelMatrix_def (M : Finset (Fin r →₀ ℕ)) :
    D.modelMatrix M = Matrix.of fun i α ↦ D.monomialVec α.1 i := rfl

@[simp]
theorem modelMatrix_apply (M : Finset (Fin r →₀ ℕ)) (i : Fin n) (α : M) :
    D.modelMatrix M i α = D.monomialVec α.1 i := rfl

/-! ### 3. Identifiability, saturation, and hierarchy -/

/-- A polynomial model `M` is *identifiable* from `𝒟` if `rank(W_{𝒟ℳ}) = |M|`. -/
noncomputable def IsIdentifiable (M : Finset (Fin r →₀ ℕ)) : Prop :=
  (D.modelMatrix M).rank = M.card

theorem isIdentifiable_def (M : Finset (Fin r →₀ ℕ)) :
    D.IsIdentifiable M ↔ (D.modelMatrix M).rank = M.card := Iff.rfl

/-- Identifiability of `M` is equivalent to linear independence of its monomial vectors
`{x^α | α ∈ M}` in `ℝ^n`. -/
theorem isIdentifiable_iff_linearIndependent (M : Finset (Fin r →₀ ℕ)) :
    D.IsIdentifiable M ↔ LinearIndependent ℝ (fun α : M ↦ D.monomialVec α.1) := by
  rw [isIdentifiable_def, Matrix.rank, ← Fintype.card_coe M]
  have hrange : LinearMap.range (D.modelMatrix M).mulVecLin =
      Submodule.span ℝ (Set.range (fun α : M ↦ D.monomialVec α.1)) :=
    Matrix.range_mulVecLin (D.modelMatrix M)
  rw [hrange]
  refine ⟨fun h ↦ ?_, fun h ↦ finrank_span_eq_card h⟩
  let v : M → Submodule.span ℝ (Set.range (fun α : M ↦ D.monomialVec α.1)) :=
    fun α ↦ ⟨D.monomialVec α.1, Submodule.subset_span ⟨α, rfl⟩⟩
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rintro ⟨x, hx⟩ _
    rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
    obtain ⟨c, rfl⟩ := hx
    exact ⟨c, Subtype.ext (by simp [v])⟩
  have hli : LinearIndependent ℝ v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop h.symm
  exact hli.map' (Submodule.subtype _) (Submodule.ker_subtype _)

/-- Any identifiable model has at most `n` monomials. -/
theorem card_le_of_isIdentifiable {M : Finset (Fin r →₀ ℕ)} (hM : D.IsIdentifiable M) :
    M.card ≤ n := by
  rw [← hM]
  exact (D.modelMatrix M).rank_le_card_height.trans (Fintype.card_fin n).le

/-- Every subset of an identifiable model is identifiable. -/
theorem isIdentifiable_subset {M₁ M₂ : Finset (Fin r →₀ ℕ)} (hsub : M₁ ⊆ M₂)
    (hM₂ : D.IsIdentifiable M₂) : D.IsIdentifiable M₁ := by
  rw [isIdentifiable_iff_linearIndependent] at hM₂ ⊢
  let incl : M₁ → M₂ := fun α ↦ ⟨α.1, hsub α.2⟩
  have hinj : Function.Injective incl := fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
  exact hM₂.comp incl hinj

/-- A model `M` is *saturated* for `𝒟` if it is identifiable from `𝒟` and has `|M| = n`. -/
noncomputable def IsSaturated (M : Finset (Fin r →₀ ℕ)) : Prop :=
  D.IsIdentifiable M ∧ M.card = n

theorem isSaturated_def (M : Finset (Fin r →₀ ℕ)) :
    D.IsSaturated M ↔ D.IsIdentifiable M ∧ M.card = n := Iff.rfl

end Design

/-! ### 4. Constituent monomials and hierarchical models -/

/-- A monomial `β` is a *constituent* monomial of `α` if `β_j ≤ α_j` for all `j` (`β ≤ α`). -/
def IsConstituent {r : ℕ} (β α : Fin r →₀ ℕ) : Prop :=
  β ≤ α

theorem isConstituent_def {r : ℕ} (β α : Fin r →₀ ℕ) :
    IsConstituent β α ↔ β ≤ α := Iff.rfl

/-- The finite set of all constituent monomials of `α`. -/
noncomputable def constituents {r : ℕ} (α : Fin r →₀ ℕ) : Finset (Fin r →₀ ℕ) :=
  Finset.Iic α

theorem constituents_def {r : ℕ} (α : Fin r →₀ ℕ) :
    constituents α = Finset.Iic α := rfl

@[simp]
theorem mem_constituents_iff {r : ℕ} {β α : Fin r →₀ ℕ} :
    β ∈ constituents α ↔ β ≤ α :=
  Finset.mem_Iic

/-- The number of constituent monomials of `α` is `∏_{j=1}^r (α_j + 1)`. -/
theorem card_constituents {r : ℕ} (α : Fin r →₀ ℕ) :
    (constituents α).card = ∏ j : Fin r, (α j + 1) := by
  rw [constituents_def, Finsupp.card_Iic]
  have hsub : α.support ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Nat.card_Iic]
  · intro j _ hj
    simp [Finsupp.notMem_support_iff.mp hj]

/-- A polynomial model `M` is *hierarchical* (`HI` structure) if whenever `α ∈ M`, every
constituent monomial `β ≤ α` also belongs to `M`. -/
def IsHierarchical {r : ℕ} (M : Finset (Fin r →₀ ℕ)) : Prop :=
  ∀ ⦃α β : Fin r →₀ ℕ⦄, α ∈ M → β ≤ α → β ∈ M

theorem isHierarchical_def {r : ℕ} (M : Finset (Fin r →₀ ℕ)) :
    IsHierarchical M ↔ ∀ ⦃α β : Fin r →₀ ℕ⦄, α ∈ M → β ≤ α → β ∈ M := Iff.rfl

/-- Every nonempty hierarchical model contains the constant monomial `0` (representing `1`). -/
theorem zero_mem_of_isHierarchical {r : ℕ} {M : Finset (Fin r →₀ ℕ)}
    (hH : IsHierarchical M) (hne : M.Nonempty) : (0 : Fin r →₀ ℕ) ∈ M := by
  obtain ⟨α, hα⟩ := hne
  exact hH hα zero_le

/-- If `α ∈ M` and `M` is hierarchical, then `constituents α ⊆ M`. -/
theorem constituents_subset_of_isHierarchical {r : ℕ} {M : Finset (Fin r →₀ ℕ)}
    (hH : IsHierarchical M) {α : Fin r →₀ ℕ} (hα : α ∈ M) :
    constituents α ⊆ M := fun _ hβ ↦ hH hα (mem_constituents_iff.mp hβ)

namespace Design

variable {n r : ℕ} (D : Design n r)

/-- A model `M` is *hierarchical identifiable* (`HI`) under `𝒟` if it is both hierarchical and
identifiable from `𝒟`. -/
noncomputable def IsHI (M : Finset (Fin r →₀ ℕ)) : Prop :=
  IsHierarchical M ∧ D.IsIdentifiable M

theorem isHI_def (M : Finset (Fin r →₀ ℕ)) :
    D.IsHI M ↔ IsHierarchical M ∧ D.IsIdentifiable M := Iff.rfl

/-- A model `M` is *hierarchical identifiable saturated* (`HIS`) under `𝒟` if it is hierarchical,
identifiable from `𝒟`, and saturated (`|M| = n`). -/
noncomputable def IsHIS (M : Finset (Fin r →₀ ℕ)) : Prop :=
  IsHierarchical M ∧ D.IsSaturated M

theorem isHIS_def (M : Finset (Fin r →₀ ℕ)) :
    D.IsHIS M ↔ IsHierarchical M ∧ D.IsSaturated M := Iff.rfl

theorem IsHIS.isHI {M : Finset (Fin r →₀ ℕ)} (h : D.IsHIS M) : D.IsHI M :=
  ⟨h.1, h.2.1⟩

/-- The *statistical fan* of `𝒟` is the set of all `HIS` models supported by `𝒟`. -/
noncomputable def statisticalFan : Set (Finset (Fin r →₀ ℕ)) :=
  {M | D.IsHIS M}

theorem mem_statisticalFan_iff {M : Finset (Fin r →₀ ℕ)} :
    M ∈ D.statisticalFan ↔ D.IsHIS M := Iff.rfl

/-- **Theorem 2.9**: A necessary condition for the monomial `α = (α_1, ..., α_r)`
to be included in a hierarchical identifiable (`HI`) model under `𝒟` is that
`∏_{j=1}^r (α_j + 1) ≤ n`. -/
theorem prod_succ_le_of_mem_isHI {M : Finset (Fin r →₀ ℕ)} (hM : D.IsHI M)
    {α : Fin r →₀ ℕ} (hα : α ∈ M) :
    ∏ j : Fin r, (α j + 1) ≤ n := by
  calc
    ∏ j : Fin r, (α j + 1) = (constituents α).card := (card_constituents α).symm
    _ ≤ M.card := Finset.card_le_card (constituents_subset_of_isHierarchical hM.1 hα)
    _ ≤ n := D.card_le_of_isIdentifiable hM.2

end Design

end Papers.arxiv_2409_07062
