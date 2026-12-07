module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xing Qiu, Tao Xu, Babak Soltanalizadeh,
   Hulin Wu, "Identifiability Analysis of Linear Ordinary Differential Equation Systems with a
   Single Trajectory", arXiv:2103.05660v1, https://arxiv.org/abs/2103.05660v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05660.UnidentifiableStructure
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Prior Information and Identifiability of Linear ODE Systems

Formalizes Supplementary Section S6 (Definitions S1–S2, Example S4, Theorem S1, Equation (S.24))
of Qiu, Xu, Soltanalizadeh, and Wu, *Identifiability Analysis of Linear Ordinary Differential
Equation Systems with a Single Trajectory* (`arXiv:2103.05660v1`):

1. **Subset, linear, and affine prior information**: `affinePriorSet`, `linearPriorSet`,
   `IsCompatiblePriorInfo`, `IsProperPriorInfo`, and compatibility of true priors.
2. **Example S4 (Section S6)**: on the one-parameter diagonal-block
   slice of Example 1, the single linear constraint `B 0 2 = 0` (`A₁₃ = 0`) uniquely selects
   `example1Atilde` (`b = 3`), whereas the joint constraint `B 0 0 = 0 ∧ B 0 2 = 0` has empty
   intersection with the slice (`b = -1` vs `b = 3`).
3. **Roth's lemma, Rouché–Capelli, counterexample, and sharp rank criteria**:
   - `priorCoeffSlice` ($\tilde{S} = S ((I_0 Q^{-1})^{\top} \otimes (Q I_0))$),
     `priorCoeffFull` ($\tilde{S}_{\mathrm{full}} = S ((I_0 Q^{-1})^{\top} \otimes Q)$),
     `priorRhs` ($\mathbf{b} = S\,\mathrm{vec}(A_0 - A)$), and `augmentCol` ($(\cdot \mid b)$).
   - Roth's vectorization identities reducing affine constraints on the full class and on the
     `I₀ M I₀` slice to linear systems in `M.vec`.
   - Rouché–Capelli theorem: `(∃ v, M *ᵥ v = b) ↔ (augmentCol M b).rank = M.rank`.
   - Counterexample (`counterexample_thm_proper_prior_info`) showing `rank(S̃ | b) = rank(S̃)`
     alone does not guarantee uniqueness (via the nontrivial `S ≠ 0` constraint
     `B 0 0 - B 0 2 = 1` on Example 1).
   - Sharp rank criteria for compatibility (`rank(P | b) = rank(P)`) and properness
     (`rank(P | b) = rank(P)` together with full rank on the active perturbation space:
     `rank(priorCoeffFull) = d * d₀` for `[A]_{x₀}` and `rank(priorCoeffSlice) = d₀²` for the
     `I₀ M I₀` slice).

## Main declarations

- `affinePriorSet`, `linearPriorSet`, `IsCompatiblePriorInfo`, `IsProperPriorInfo`,
  `isCompatiblePriorInfo_of_mem`, `isCompatiblePriorInfo_of_isProperPriorInfo`.
- `example1Slice_apply_zero_zero`, `example1Slice_apply_zero_two`,
  `example1_prior_a13_inter_slice`, `example1_prior_a13_existsUnique_slice`,
  `example1_prior_a11_a13_inter_slice_empty`.
- `priorCoeffSlice`, `priorCoeffFull`, `priorRhs`, `augmentCol`,
  `priorCoeffSlice_mulVec_vec`, `priorCoeffFull_mulVec_vec`,
  `mem_affinePriorSet_add_diagSlice_iff`, `mem_affinePriorSet_add_fullUnident_iff`,
  `exists_mulVec_eq_iff_rank_augmentCol_eq`.
- `isCompatiblePriorInfo_affinePriorSet_iff`, `isProperPriorInfo_affinePriorSet_iff`,
  `exists_mem_affinePriorSet_inter_diagSlice_iff`,
  `existsUnique_mem_affinePriorSet_inter_diagSlice_iff`,
  `counterexample_thm_proper_prior_info`.

## Source correspondence

Formalizes `arXiv:2103.05660v1`, Supplementary Text Section S6:
- Definitions S1–S2: `affinePriorSet` through `isCompatiblePriorInfo_of_isProperPriorInfo`.
- Example S4: `example1Slice_apply_zero_zero` through
  `example1_prior_a11_a13_inter_slice_empty`.
- Theorem S1 (Eq. (S.24)): `priorCoeffSlice` through `counterexample_thm_proper_prior_info`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_05660

open Matrix
open scoped Matrix Kronecker

/-! ### 1. Subset, Linear, and Affine Prior Information -/

section PriorDefinitions

variable {d L : ℕ}

/-- Affine prior information $\mathcal{S} = \{B \in M_{d \times d}(\mathbb{R}) :
S\,\mathrm{vec}(B - A_0) = 0\}$. -/
def affinePriorSet (S : Matrix (Fin L) (Fin d × Fin d) ℝ) (A₀ : Matrix (Fin d) (Fin d) ℝ) :
    Set (Matrix (Fin d) (Fin d) ℝ) :=
  {B | S *ᵥ (B - A₀).vec = 0}

theorem affinePriorSet_def (S : Matrix (Fin L) (Fin d × Fin d) ℝ)
    (A₀ : Matrix (Fin d) (Fin d) ℝ) :
    affinePriorSet S A₀ = {B | S *ᵥ (B - A₀).vec = 0} := by rfl

@[simp, grind =]
theorem mem_affinePriorSet_iff {S : Matrix (Fin L) (Fin d × Fin d) ℝ}
    {A₀ B : Matrix (Fin d) (Fin d) ℝ} :
    B ∈ affinePriorSet S A₀ ↔ S *ᵥ (B - A₀).vec = 0 := by rfl

/-- Linear prior information $\mathcal{S} = \{B \in M_{d \times d}(\mathbb{R}) :
S\,\mathrm{vec}(B) = 0\}$, the homogeneous special case $A_0 = 0$ of `affinePriorSet`. -/
def linearPriorSet (S : Matrix (Fin L) (Fin d × Fin d) ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  affinePriorSet S 0

theorem linearPriorSet_def (S : Matrix (Fin L) (Fin d × Fin d) ℝ) :
    linearPriorSet S = affinePriorSet S 0 := by rfl

@[simp, grind =]
theorem mem_linearPriorSet_iff {S : Matrix (Fin L) (Fin d × Fin d) ℝ}
    {B : Matrix (Fin d) (Fin d) ℝ} :
    B ∈ linearPriorSet S ↔ S *ᵥ B.vec = 0 := by
  simp [linearPriorSet]

/-- Compatibility of subset prior information $\mathcal{S}$ with $(A, \mathbf{x}_0)$ over
$[0, T]$: $\mathcal{S} \cap [A]_{\mathbf{x}_0}$ is nonempty. -/
def IsCompatiblePriorInfo (𝒮 : Set (Matrix (Fin d) (Fin d) ℝ)) (A : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) (T : ℝ) : Prop :=
  (𝒮 ∩ unidentifiableClass A x₀ T).Nonempty

theorem isCompatiblePriorInfo_def (𝒮 : Set (Matrix (Fin d) (Fin d) ℝ))
    (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (T : ℝ) :
    IsCompatiblePriorInfo 𝒮 A x₀ T = (𝒮 ∩ unidentifiableClass A x₀ T).Nonempty := by rfl

@[simp, grind =]
theorem isCompatiblePriorInfo_iff {𝒮 : Set (Matrix (Fin d) (Fin d) ℝ)}
    {A : Matrix (Fin d) (Fin d) ℝ} {x₀ : Fin d → ℝ} {T : ℝ} :
    IsCompatiblePriorInfo 𝒮 A x₀ T ↔ (𝒮 ∩ unidentifiableClass A x₀ T).Nonempty := by rfl

/-- Properness of subset prior information $\mathcal{S}$ for $(A, \mathbf{x}_0)$ over $[0, T]$:
$\mathcal{S} \cap [A]_{\mathbf{x}_0}$ contains a unique matrix. -/
def IsProperPriorInfo (𝒮 : Set (Matrix (Fin d) (Fin d) ℝ)) (A : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) (T : ℝ) : Prop :=
  ∃! B, B ∈ 𝒮 ∩ unidentifiableClass A x₀ T

theorem isProperPriorInfo_def (𝒮 : Set (Matrix (Fin d) (Fin d) ℝ))
    (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) (T : ℝ) :
    IsProperPriorInfo 𝒮 A x₀ T = (∃! B, B ∈ 𝒮 ∩ unidentifiableClass A x₀ T) := by rfl

@[simp, grind =]
theorem isProperPriorInfo_iff {𝒮 : Set (Matrix (Fin d) (Fin d) ℝ)}
    {A : Matrix (Fin d) (Fin d) ℝ} {x₀ : Fin d → ℝ} {T : ℝ} :
    IsProperPriorInfo 𝒮 A x₀ T ↔ ∃! B, B ∈ 𝒮 ∩ unidentifiableClass A x₀ T := by rfl

/-- Correct prior information ($A \in \mathcal{S}$) is automatically compatible with
$(A, \mathbf{x}_0)$. -/
theorem isCompatiblePriorInfo_of_mem {𝒮 : Set (Matrix (Fin d) (Fin d) ℝ)}
    {A : Matrix (Fin d) (Fin d) ℝ} {x₀ : Fin d → ℝ} {T : ℝ} (hA : A ∈ 𝒮) :
    IsCompatiblePriorInfo 𝒮 A x₀ T :=
  ⟨A, hA, self_mem_unidentifiableClass A x₀ T⟩

/-- Every proper prior is compatible. -/
theorem isCompatiblePriorInfo_of_isProperPriorInfo {𝒮 : Set (Matrix (Fin d) (Fin d) ℝ)}
    {A : Matrix (Fin d) (Fin d) ℝ} {x₀ : Fin d → ℝ} {T : ℝ}
    (h : IsProperPriorInfo 𝒮 A x₀ T) :
    IsCompatiblePriorInfo 𝒮 A x₀ T :=
  h.exists

end PriorDefinitions

/-! ### 2. Worked 3D Prior-Information Example -/

section ExamplePrior

/-- Entry `(0, 0)` of the one-parameter 3D diagonal-block slice is `(1 + b) / 4`. -/
theorem example1Slice_apply_zero_zero (b : ℝ) : example1Slice b 0 0 = (1 + b) / 4 := by
  rw [example1Slice_def]; simp; ring

/-- Entry `(0, 2)` of the one-parameter 3D diagonal-block slice is `(-3 + b) / 4`. -/
theorem example1Slice_apply_zero_two (b : ℝ) : example1Slice b 0 2 = (-3 + b) / 4 := by
  rw [example1Slice_def]; simp; ring

/-- Imposing the linear constraint $B_{1,3} = 0$ on the one-parameter slice of the 3D example
uniquely selects `example1Atilde` ($b = 3$). -/
theorem example1_prior_a13_inter_slice :
    {B : Matrix (Fin 3) (Fin 3) ℝ | B 0 2 = 0} ∩ Set.range example1Slice = {example1Atilde} := by
  ext B
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h02, b, rfl⟩
    rw [example1Slice_apply_zero_two] at h02
    have hb : b = 3 := by linarith
    rw [hb, example1Slice_three]
  · rintro rfl
    refine ⟨?_, 3, example1Slice_three⟩
    rw [example1Atilde_def]; simp

/-- Uniqueness form: there is a unique matrix in the 3D diagonal-block slice satisfying
$B_{1,3} = 0$. -/
theorem example1_prior_a13_existsUnique_slice :
    ∃! B : Matrix (Fin 3) (Fin 3) ℝ,
      B ∈ {M : Matrix (Fin 3) (Fin 3) ℝ | M 0 2 = 0} ∩ Set.range example1Slice := by
  rw [example1_prior_a13_inter_slice]
  exact ⟨example1Atilde, Set.mem_singleton _, fun _ h ↦ Set.mem_singleton_iff.mp h⟩

/-- Imposing $B_{1,1} = 0$ and $B_{1,3} = 0$ simultaneously yields an empty intersection with the
one-parameter 3D slice (`b = -1` conflicts with `b = 3`). -/
theorem example1_prior_a11_a13_inter_slice_empty :
    {B : Matrix (Fin 3) (Fin 3) ℝ | B 0 0 = 0 ∧ B 0 2 = 0} ∩ Set.range example1Slice = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro B ⟨⟨h00, h02⟩, b, rfl⟩
  rw [example1Slice_apply_zero_zero] at h00
  rw [example1Slice_apply_zero_two] at h02
  linarith

end ExamplePrior

/-! ### 3. Roth's Identities, Rouché–Capelli, and Sharp Rank Criteria -/

section RankCriteria

/-- Reduced constraint matrix $\tilde{S} = S ((I_0 Q^{-1})^{\top} \otimes (Q I_0))$ for affine
prior constraints restricted to the diagonal-block slice $A + Q (I_0 M I_0) Q^{-1}$. -/
def priorCoeffSlice {d L : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (D : RealJordanDecomp A)
    (x₀ : Fin d → ℝ) (S : Matrix (Fin L) (Fin d × Fin d) ℝ) :
    Matrix (Fin L) (Fin d × Fin d) ℝ :=
  S * ((zeroProjMatrix D x₀ * D.Q⁻¹)ᵀ ⊗ₖ (D.Q * zeroProjMatrix D x₀))

theorem priorCoeffSlice_def {d L : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (D : RealJordanDecomp A)
    (x₀ : Fin d → ℝ) (S : Matrix (Fin L) (Fin d × Fin d) ℝ) :
    priorCoeffSlice D x₀ S =
      S * ((zeroProjMatrix D x₀ * D.Q⁻¹)ᵀ ⊗ₖ (D.Q * zeroProjMatrix D x₀)) := by rfl

/-- Reduced constraint matrix $\tilde{S}_{\mathrm{full}} = S ((I_0 Q^{-1})^{\top} \otimes Q)$ for
affine prior constraints on the full unidentifiable class $A + Q (M I_0) Q^{-1}$. -/
def priorCoeffFull {d L : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (D : RealJordanDecomp A)
    (x₀ : Fin d → ℝ) (S : Matrix (Fin L) (Fin d × Fin d) ℝ) :
    Matrix (Fin L) (Fin d × Fin d) ℝ :=
  S * ((zeroProjMatrix D x₀ * D.Q⁻¹)ᵀ ⊗ₖ D.Q)

theorem priorCoeffFull_def {d L : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (D : RealJordanDecomp A)
    (x₀ : Fin d → ℝ) (S : Matrix (Fin L) (Fin d × Fin d) ℝ) :
    priorCoeffFull D x₀ S = S * ((zeroProjMatrix D x₀ * D.Q⁻¹)ᵀ ⊗ₖ D.Q) := by rfl

/-- Right-hand side vector $\mathbf{b} = S\,\mathrm{vec}(A_0 - A)$ of the reduced affine prior
linear system. -/
def priorRhs {d L : ℕ} (S : Matrix (Fin L) (Fin d × Fin d) ℝ)
    (A A₀ : Matrix (Fin d) (Fin d) ℝ) : Fin L → ℝ :=
  S *ᵥ (A₀ - A).vec

theorem priorRhs_def {d L : ℕ} (S : Matrix (Fin L) (Fin d × Fin d) ℝ)
    (A A₀ : Matrix (Fin d) (Fin d) ℝ) :
    priorRhs S A A₀ = S *ᵥ (A₀ - A).vec := by rfl

/-- Column-augmented matrix $(M \mid b)$ appending a single right-hand-side column `b` to `M`. -/
def augmentCol {L : ℕ} {α : Type*} (M : Matrix (Fin L) α ℝ) (b : Fin L → ℝ) :
    Matrix (Fin L) (α ⊕ Unit) ℝ :=
  Matrix.of fun i j ↦
    match j with
    | Sum.inl a => M i a
    | Sum.inr () => b i

theorem augmentCol_def {L : ℕ} {α : Type*} (M : Matrix (Fin L) α ℝ) (b : Fin L → ℝ) :
    augmentCol M b = Matrix.of fun i j ↦
      match j with
      | Sum.inl a => M i a
      | Sum.inr () => b i := by rfl

@[simp, grind =]
theorem augmentCol_apply_inl {L : ℕ} {α : Type*} (M : Matrix (Fin L) α ℝ) (b : Fin L → ℝ)
    (i : Fin L) (a : α) :
    augmentCol M b i (Sum.inl a) = M i a := by rfl

@[simp, grind =]
theorem augmentCol_apply_inr {L : ℕ} {α : Type*} (M : Matrix (Fin L) α ℝ) (b : Fin L → ℝ)
    (i : Fin L) :
    augmentCol M b i (Sum.inr ()) = b i := by rfl

/-- Roth's vectorization identity on the diagonal-block slice:
$\tilde{S}\,\mathrm{vec}(M) = S\,\mathrm{vec}(Q (I_0 M I_0) Q^{-1})$. -/
theorem priorCoeffSlice_mulVec_vec {d L : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) (S : Matrix (Fin L) (Fin d × Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    priorCoeffSlice D x₀ S *ᵥ M.vec =
      S *ᵥ (D.Q * (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) * D.Q⁻¹).vec := by
  rw [priorCoeffSlice_def, ← mulVec_mulVec, Matrix.kronecker_mulVec_vec, transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Roth's vectorization identity on the full unidentifiable tangent space:
$\tilde{S}_{\mathrm{full}}\,\mathrm{vec}(M) = S\,\mathrm{vec}(Q (M I_0) Q^{-1})$. -/
theorem priorCoeffFull_mulVec_vec {d L : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) (S : Matrix (Fin L) (Fin d × Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    priorCoeffFull D x₀ S *ᵥ M.vec =
      S *ᵥ (D.Q * (M * zeroProjMatrix D x₀) * D.Q⁻¹).vec := by
  rw [priorCoeffFull_def, ← mulVec_mulVec, Matrix.kronecker_mulVec_vec, transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Equivalence of the affine prior constraint on the `I₀ M I₀` slice with the linear system
$\tilde{S}\,\mathrm{vec}(M) = \mathbf{b}$. -/
theorem mem_affinePriorSet_add_diagSlice_iff {d L : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) (S : Matrix (Fin L) (Fin d × Fin d) ℝ)
    (A₀ M : Matrix (Fin d) (Fin d) ℝ) :
    S *ᵥ (A + D.Q * (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) * D.Q⁻¹ - A₀).vec = 0 ↔
      priorCoeffSlice D x₀ S *ᵥ M.vec = priorRhs S A A₀ := by
  have hsub : A + D.Q * (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) * D.Q⁻¹ - A₀ =
      D.Q * (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) * D.Q⁻¹ - (A₀ - A) := by abel
  rw [hsub, Matrix.vec_sub, mulVec_sub, sub_eq_zero, priorCoeffSlice_mulVec_vec, priorRhs_def]

/-- Equivalence of the affine prior constraint on the full unidentifiable class with the linear
system $\tilde{S}_{\mathrm{full}}\,\mathrm{vec}(M) = \mathbf{b}$. -/
theorem mem_affinePriorSet_add_fullUnident_iff {d L : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) (S : Matrix (Fin L) (Fin d × Fin d) ℝ)
    (A₀ M : Matrix (Fin d) (Fin d) ℝ) :
    S *ᵥ (A + D.Q * (M * zeroProjMatrix D x₀) * D.Q⁻¹ - A₀).vec = 0 ↔
      priorCoeffFull D x₀ S *ᵥ M.vec = priorRhs S A A₀ := by
  have hsub : A + D.Q * (M * zeroProjMatrix D x₀) * D.Q⁻¹ - A₀ =
      D.Q * (M * zeroProjMatrix D x₀) * D.Q⁻¹ - (A₀ - A) := by abel
  rw [hsub, Matrix.vec_sub, mulVec_sub, sub_eq_zero, priorCoeffFull_mulVec_vec, priorRhs_def]

/-- The column space of `(M | b)` is the join of the column space of `M` and `span {b}`. -/
theorem range_augmentCol_mulVecLin {L : ℕ} {α : Type*} [Fintype α]
    (M : Matrix (Fin L) α ℝ) (b : Fin L → ℝ) :
    LinearMap.range (augmentCol M b).mulVecLin =
      LinearMap.range M.mulVecLin ⊔ Submodule.span ℝ {b} := by
  have hmul : ∀ v : α ⊕ Unit → ℝ,
      augmentCol M b *ᵥ v = M *ᵥ (v ∘ Sum.inl) + v (Sum.inr ()) • b := by
    intro v; ext i
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      PUnit.default_eq_unit, augmentCol_apply_inl, augmentCol_apply_inr, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    ring
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    rw [mulVecLin_apply, hmul v]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v ∘ Sum.inl, rfl⟩)
      (Submodule.mem_sup_right
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
  · rintro _ ⟨u, rfl⟩
    refine ⟨Sum.elim u fun _ ↦ 0, ?_⟩
    rw [mulVecLin_apply, hmul]
    simp [Function.comp_def]
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨Sum.elim (fun _ ↦ 0) (fun _ ↦ 1), ?_⟩
    rw [mulVecLin_apply, hmul]
    simp [Function.comp_def, show (fun _ : α ↦ (0 : ℝ)) = 0 from rfl]

/-- Rouché–Capelli theorem: the linear system $M v = b$ has a solution if and only if
$\mathrm{rank}(M \mid b) = \mathrm{rank}(M)$. -/
theorem exists_mulVec_eq_iff_rank_augmentCol_eq {L : ℕ} {α : Type*} [Fintype α]
    (M : Matrix (Fin L) α ℝ) (b : Fin L → ℝ) :
    (∃ v : α → ℝ, M *ᵥ v = b) ↔ (augmentCol M b).rank = M.rank := by
  rw [Matrix.rank, Matrix.rank, range_augmentCol_mulVecLin]
  constructor
  · rintro ⟨v, hv⟩
    have hb : b ∈ LinearMap.range M.mulVecLin := ⟨v, hv⟩
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem b _).mpr hb)]
  · intro hfin
    have hEq : LinearMap.range M.mulVecLin =
        LinearMap.range M.mulVecLin ⊔ Submodule.span ℝ {b} :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left hfin.symm
    have hb : b ∈ LinearMap.range M.mulVecLin := by
      rw [hEq]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    exact hb

private lemma exists_mem_affinePriorSet_inter_range_iff {d L : ℕ}
    (S : Matrix (Fin L) (Fin d × Fin d) ℝ) (A A₀ : Matrix (Fin d) (Fin d) ℝ)
    (f : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (P : Matrix (Fin L) (Fin d × Fin d) ℝ)
    (hP : ∀ M, P *ᵥ M.vec = S *ᵥ (f M).vec) :
    (affinePriorSet S A₀ ∩ {B | ∃ M, B = A + f M}).Nonempty ↔
      (augmentCol P (priorRhs S A A₀)).rank = P.rank := by
  rw [← exists_mulVec_eq_iff_rank_augmentCol_eq]
  constructor
  · rintro ⟨B, hB_aff, M, rfl⟩
    refine ⟨M.vec, ?_⟩
    rw [hP M, priorRhs_def]
    have hsub : A + f M - A₀ = f M - (A₀ - A) := by abel
    rw [mem_affinePriorSet_iff, hsub, Matrix.vec_sub, mulVec_sub, sub_eq_zero] at hB_aff
    exact hB_aff
  · rintro ⟨v, hv⟩
    obtain ⟨M, rfl⟩ := Matrix.vec_bijective.surjective v
    refine ⟨A + f M, ?_, M, rfl⟩
    have hsub : A + f M - A₀ = f M - (A₀ - A) := by abel
    rw [mem_affinePriorSet_iff, hsub, Matrix.vec_sub, mulVec_sub, sub_eq_zero, ← hP M,
      ← priorRhs_def]
    exact hv

private lemma existsUnique_mem_affinePriorSet_inter_range_iff {d L : ℕ}
    (S : Matrix (Fin L) (Fin d × Fin d) ℝ) (A A₀ : Matrix (Fin d) (Fin d) ℝ)
    (f : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (P : Matrix (Fin L) (Fin d × Fin d) ℝ)
    (hP : ∀ M, P *ᵥ M.vec = S *ᵥ (f M).vec) :
    (∃! B, B ∈ affinePriorSet S A₀ ∩ {B | ∃ M, B = A + f M}) ↔
      (augmentCol P (priorRhs S A A₀)).rank = P.rank ∧
        P.rank = Module.finrank ℝ (LinearMap.range f) := by
  let φ : LinearMap.range f →ₗ[ℝ] (Fin L → ℝ) :=
    { toFun := fun Δ ↦ S *ᵥ Δ.1.vec
      map_add' := fun Δ₁ Δ₂ ↦ by simp [Matrix.vec_add, mulVec_add]
      map_smul' := fun c Δ ↦ by simp [Matrix.vec_smul, mulVec_smul] }
  have hrange : LinearMap.range P.mulVecLin = LinearMap.range φ := by
    ext y; simp only [LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨M, rfl⟩ := Matrix.vec_bijective.surjective v
      exact ⟨⟨f M, M, rfl⟩, (hP M).symm⟩
    · rintro ⟨⟨Δ, M, rfl⟩, rfl⟩
      exact ⟨M.vec, hP M⟩
  have hrank : P.rank = Module.finrank ℝ (LinearMap.range φ) := by rw [Matrix.rank, hrange]
  have hinj_iff : Function.Injective φ ↔ P.rank = Module.finrank ℝ (LinearMap.range f) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [← hrank] at hrn
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    omega
  constructor
  · rintro ⟨B₁, ⟨hB₁_aff, M₁, rfl⟩, huniq⟩
    have hex : (augmentCol P (priorRhs S A A₀)).rank = P.rank :=
      (exists_mem_affinePriorSet_inter_range_iff S A A₀ f P hP).mp
        ⟨A + f M₁, hB₁_aff, M₁, rfl⟩
    refine ⟨hex, hinj_iff.mp ?_⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨Δ, M, rfl⟩ hker
    have hΔ0 : S *ᵥ (f M).vec = 0 := hker
    have hB₂_aff : A + f (M₁ + M) ∈ affinePriorSet S A₀ := by
      have hsub : A + f (M₁ + M) - A₀ = (A + f M₁ - A₀) + f M := by rw [map_add]; abel
      rw [mem_affinePriorSet_iff, hsub, Matrix.vec_add, mulVec_add,
        mem_affinePriorSet_iff.mp hB₁_aff, hΔ0, add_zero]
    have hEq := huniq (A + f (M₁ + M)) ⟨hB₂_aff, M₁ + M, rfl⟩
    have hf0 : f M = 0 := by
      have h1 : f (M₁ + M) = f M₁ := add_left_cancel hEq
      rw [map_add] at h1
      exact add_eq_left.mp h1
    exact Subtype.ext hf0
  · rintro ⟨hex, hfull⟩
    obtain ⟨B₁, hB₁⟩ := (exists_mem_affinePriorSet_inter_range_iff S A A₀ f P hP).mpr hex
    have hinj : Function.Injective φ := hinj_iff.mpr hfull
    refine ⟨B₁, hB₁, fun B₂ hB₂ ↦ ?_⟩
    rcases hB₁ with ⟨hB₁_aff, M₁, rfl⟩
    rcases hB₂ with ⟨hB₂_aff, M₂, rfl⟩
    have h1 : φ ⟨f M₁, M₁, rfl⟩ = priorRhs S A A₀ := by
      change S *ᵥ (f M₁).vec = S *ᵥ (A₀ - A).vec
      have hsub : A + f M₁ - A₀ = f M₁ - (A₀ - A) := by abel
      rw [mem_affinePriorSet_iff, hsub, Matrix.vec_sub, mulVec_sub, sub_eq_zero] at hB₁_aff
      exact hB₁_aff
    have h2 : φ ⟨f M₂, M₂, rfl⟩ = priorRhs S A A₀ := by
      change S *ᵥ (f M₂).vec = S *ᵥ (A₀ - A).vec
      have hsub : A + f M₂ - A₀ = f M₂ - (A₀ - A) := by abel
      rw [mem_affinePriorSet_iff, hsub, Matrix.vec_sub, mulVec_sub, sub_eq_zero] at hB₂_aff
      exact hB₂_aff
    have hEq := congrArg Subtype.val (hinj (h2.trans h1.symm))
    exact congrArg (A + ·) hEq

/-- Sharp compatibility rank criterion for affine prior information on the full unidentifiable
class `[A]_{x₀}` when `A` has distinct eigenvalues and `0 < T`. -/
theorem isCompatiblePriorInfo_affinePriorSet_iff {d L : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (D : RealJordanDecomp A) (hdist : D.HasDistinctEigenvalues) (x₀ : Fin d → ℝ)
    {T : ℝ} (hT : 0 < T) (S : Matrix (Fin L) (Fin d × Fin d) ℝ)
    (A₀ : Matrix (Fin d) (Fin d) ℝ) :
    IsCompatiblePriorInfo (affinePriorSet S A₀) A x₀ T ↔
      (augmentCol (priorCoeffFull D x₀ S) (priorRhs S A A₀)).rank =
        (priorCoeffFull D x₀ S).rank := by
  have hclass : unidentifiableClass A x₀ T = {B | ∃ M, B = A + fullUnidentMap D x₀ M} := by
    ext B
    simp only [Set.mem_ofPred_eq, fullUnidentMap_apply]
    exact mem_unidentifiableClass_iff_exists_mul_zeroProjMatrix D hdist x₀ hT B
  rw [isCompatiblePriorInfo_iff, hclass]
  exact exists_mem_affinePriorSet_inter_range_iff S A A₀ (fullUnidentMap D x₀)
    (priorCoeffFull D x₀ S) fun M ↦ by
      rw [fullUnidentMap_apply]; exact priorCoeffFull_mulVec_vec D x₀ S M

/-- Sharp properness rank criterion for affine prior information on the full unidentifiable
class `[A]_{x₀}` when `A` has distinct eigenvalues and `0 < T`: compatibility
`rank(S̃_full | b) = rank(S̃_full)` together with full rank `rank(S̃_full) = d * d₀`. -/
theorem isProperPriorInfo_affinePriorSet_iff {d L : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (D : RealJordanDecomp A) (hdist : D.HasDistinctEigenvalues) (x₀ : Fin d → ℝ)
    {T : ℝ} (hT : 0 < T) (S : Matrix (Fin L) (Fin d × Fin d) ℝ)
    (A₀ : Matrix (Fin d) (Fin d) ℝ) :
    IsProperPriorInfo (affinePriorSet S A₀) A x₀ T ↔
      (augmentCol (priorCoeffFull D x₀ S) (priorRhs S A A₀)).rank =
          (priorCoeffFull D x₀ S).rank ∧
        (priorCoeffFull D x₀ S).rank = d * zeroDimCount D x₀ := by
  have hclass : unidentifiableClass A x₀ T = {B | ∃ M, B = A + fullUnidentMap D x₀ M} := by
    ext B
    simp only [Set.mem_ofPred_eq, fullUnidentMap_apply]
    exact mem_unidentifiableClass_iff_exists_mul_zeroProjMatrix D hdist x₀ hT B
  rw [isProperPriorInfo_iff, hclass, ← finrank_fullUnidentTangent D x₀, fullUnidentTangent_def]
  exact existsUnique_mem_affinePriorSet_inter_range_iff S A A₀ (fullUnidentMap D x₀)
    (priorCoeffFull D x₀ S) fun M ↦ by
      rw [fullUnidentMap_apply]; exact priorCoeffFull_mulVec_vec D x₀ S M

/-- Sharp compatibility rank criterion for affine prior information intersected with the
diagonal-block slice `{A + Q (I₀ M I₀) Q⁻¹ | M}`. -/
theorem exists_mem_affinePriorSet_inter_diagSlice_iff {d L : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (D : RealJordanDecomp A) (x₀ : Fin d → ℝ) (S : Matrix (Fin L) (Fin d × Fin d) ℝ)
    (A₀ : Matrix (Fin d) (Fin d) ℝ) :
    (affinePriorSet S A₀ ∩ {B | ∃ M : Matrix (Fin d) (Fin d) ℝ,
        B = A + D.Q * (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) * D.Q⁻¹}).Nonempty ↔
      (augmentCol (priorCoeffSlice D x₀ S) (priorRhs S A A₀)).rank =
        (priorCoeffSlice D x₀ S).rank := by
  have hslice : {B | ∃ M : Matrix (Fin d) (Fin d) ℝ,
      B = A + D.Q * (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) * D.Q⁻¹} =
      {B | ∃ M, B = A + diagSliceUnidentMap D x₀ M} := by
    ext B; simp only [Set.mem_ofPred_eq, diagSliceUnidentMap_apply]
  rw [hslice]
  exact exists_mem_affinePriorSet_inter_range_iff S A A₀ (diagSliceUnidentMap D x₀)
    (priorCoeffSlice D x₀ S) fun M ↦ by
      rw [diagSliceUnidentMap_apply]; exact priorCoeffSlice_mulVec_vec D x₀ S M

/-- Sharp uniqueness rank criterion for affine prior information intersected with the
diagonal-block slice `{A + Q (I₀ M I₀) Q⁻¹ | M}`: compatibility `rank(S̃ | b) = rank(S̃)`
together with `rank(S̃) = d₀²`. -/
theorem existsUnique_mem_affinePriorSet_inter_diagSlice_iff {d L : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (D : RealJordanDecomp A) (x₀ : Fin d → ℝ)
    (S : Matrix (Fin L) (Fin d × Fin d) ℝ) (A₀ : Matrix (Fin d) (Fin d) ℝ) :
    (∃! B, B ∈ affinePriorSet S A₀ ∩ {B | ∃ M : Matrix (Fin d) (Fin d) ℝ,
        B = A + D.Q * (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) * D.Q⁻¹}) ↔
      (augmentCol (priorCoeffSlice D x₀ S) (priorRhs S A A₀)).rank =
          (priorCoeffSlice D x₀ S).rank ∧
        (priorCoeffSlice D x₀ S).rank = (zeroDimCount D x₀) ^ 2 := by
  have hslice : {B | ∃ M : Matrix (Fin d) (Fin d) ℝ,
      B = A + D.Q * (zeroProjMatrix D x₀ * M * zeroProjMatrix D x₀) * D.Q⁻¹} =
      {B | ∃ M, B = A + diagSliceUnidentMap D x₀ M} := by
    ext B; simp only [Set.mem_ofPred_eq, diagSliceUnidentMap_apply]
  rw [hslice, ← finrank_diagSliceUnidentTangent D x₀, diagSliceUnidentTangent_def]
  exact existsUnique_mem_affinePriorSet_inter_range_iff S A A₀ (diagSliceUnidentMap D x₀)
    (priorCoeffSlice D x₀ S) fun M ↦ by
      rw [diagSliceUnidentMap_apply]; exact priorCoeffSlice_mulVec_vec D x₀ S M

/-- Concrete counterexample showing that the Rouché–Capelli equality
`rank(S̃ | b) = rank(S̃)` does not imply properness of affine prior information, even for a
nontrivial (`S ≠ 0`) affine constraint: on the 3D system `(example1A, example1X0b)`, the nonzero
constraint `B 0 0 - B 0 2 = 1` satisfies both slice and full augmented-rank equalities (because
`example1A` itself lies in the constraint set), yet both `example1A` and `example1Atilde` belong to
the intersection with the diagonal-block slice and with `[example1A]_{example1X0b}`. -/
theorem counterexample_thm_proper_prior_info {T : ℝ} (hT : 0 < T) :
    ∃ (S : Matrix (Fin 1) (Fin 3 × Fin 3) ℝ) (A₀ : Matrix (Fin 3) (Fin 3) ℝ),
      S ≠ 0 ∧
      (augmentCol (priorCoeffSlice example1Decomp example1X0b S)
          (priorRhs S example1A A₀)).rank =
        (priorCoeffSlice example1Decomp example1X0b S).rank ∧
      (augmentCol (priorCoeffFull example1Decomp example1X0b S)
          (priorRhs S example1A A₀)).rank =
        (priorCoeffFull example1Decomp example1X0b S).rank ∧
      ¬ IsProperPriorInfo (affinePriorSet S A₀) example1A example1X0b T ∧
      ¬ ∃! B, B ∈ affinePriorSet S A₀ ∩ {B | ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
          B = example1A + example1Decomp.Q * (zeroProjMatrix example1Decomp example1X0b * M *
            zeroProjMatrix example1Decomp example1X0b) * example1Decomp.Q⁻¹} := by
  let S : Matrix (Fin 1) (Fin 3 × Fin 3) ℝ :=
    Matrix.of fun _ p ↦ match p with | (0, 0) => 1 | (2, 0) => -1 | _ => 0
  have hS_ne : S ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 0) ((0 : Fin 3), (0 : Fin 3))
    norm_num [S] at this
  have hS_eval (B : Matrix (Fin 3) (Fin 3) ℝ) :
      S *ᵥ (B - example1A).vec = fun _ ↦ (B 0 0 - B 0 2) - 1 := by
    ext i; fin_cases i
    simp only [S, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Matrix.vec_eq_uncurry, Function.uncurry, Matrix.sub_apply,
      example1A_def]
    ring
  have hA_mem : example1A ∈ affinePriorSet S example1A := by simp
  have hAt_mem : example1Atilde ∈ affinePriorSet S example1A := by
    rw [mem_affinePriorSet_iff, hS_eval]
    ext i; fin_cases i; norm_num [example1Atilde_def]
  have hb0 : priorRhs S example1A example1A = 0 := by
    rw [priorRhs_def, sub_self, Matrix.vec_zero, mulVec_zero]
  refine ⟨S, example1A, hS_ne, ?_, ?_, ?_, ?_⟩
  · exact (exists_mulVec_eq_iff_rank_augmentCol_eq _ _).mp ⟨0, by rw [hb0, mulVec_zero]⟩
  · exact (exists_mulVec_eq_iff_rank_augmentCol_eq _ _).mp ⟨0, by rw [hb0, mulVec_zero]⟩
  · rintro ⟨B, _, huniq⟩
    have hA : example1A ∈ affinePriorSet S example1A ∩
        unidentifiableClass example1A example1X0b T :=
      ⟨hA_mem, self_mem_unidentifiableClass example1A example1X0b T⟩
    have hAt : example1Atilde ∈ affinePriorSet S example1A ∩
        unidentifiableClass example1A example1X0b T :=
      ⟨hAt_mem, by rw [← example1Slice_three]; exact example1Slice_mem_unidentifiableClass 3 hT⟩
    exact example1Atilde_ne_example1A ((huniq example1Atilde hAt).trans (huniq example1A hA).symm)
  · rintro ⟨B, _, huniq⟩
    rw [← range_example1Slice_eq_diagSlice] at huniq
    have hA : example1A ∈ affinePriorSet S example1A ∩ Set.range example1Slice :=
      ⟨hA_mem, -1, example1Slice_neg_one⟩
    have hAt : example1Atilde ∈ affinePriorSet S example1A ∩ Set.range example1Slice :=
      ⟨hAt_mem, 3, example1Slice_three⟩
    exact example1Atilde_ne_example1A ((huniq example1Atilde hAt).trans (huniq example1A hA).symm)

end RankCriteria

end Papers.arxiv_2103_05660
