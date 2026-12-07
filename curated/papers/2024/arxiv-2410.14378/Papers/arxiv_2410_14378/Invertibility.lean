module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa M. Fernández-Alcalá, José D.
   Jiménez-López, Nicolas Le Bihan, Clive Cheong Took, "An Optimal Linear Fusion Estimation
   Algorithm of Reduced Dimension for T-Proper Systems with Multiple Packet Dropouts",
   arXiv:2410.14378 (v1), https://arxiv.org/abs/2410.14378, DOI:
   https://doi.org/10.3390/s23084047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14378.FusionFilter

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Positive-Definite Invertibility Criterion for Innovation Covariances

This module provides a sufficient positive-definiteness criterion guaranteeing invertibility of
every innovation pseudo-covariance matrix `Ω_k(s)` (`1 ≤ s ≤ t`) in Theorem 1 of
`arXiv:2410.14378v1` via the bicomplex `projℂ` matrix splitting (`Multicomplex.matrixMapProjℂ`),
together with the resulting noise-regularity corollaries of `theorem1_T1_proper_filter` and
`theorem1_T2_proper_filter` and the Remark 6 (`r6`) reduced-dimension cardinality identity.

## Main declarations

- `Papers.«arxiv-2410.14378».posSemidef_matrixMapProjℂ_pseudoCorr`: every auto-pseudo-correlation
  matrix `Γ_{XX}` has positive-semidefinite canonical `ℂ`-projections.
- `Papers.«arxiv-2410.14378».TessarinePacketDropoutModel.isUnit_matOmegaK_of_posDef_noise`:
  if the measurement noise covariance `R⃗(s)` uniformly dominates a positive scalar multiple of the
  identity in both `ℂ`-projections and all packet-reception probabilities are strictly positive,
  then `Ω_k(s)` is invertible for all `1 ≤ s ≤ t`.
- `Papers.«arxiv-2410.14378».TessarinePacketDropoutModel.theorem1_T1_proper_filter_of_posDef_noise`,
  `Papers.«arxiv-2410.14378».TessarinePacketDropoutModel.theorem1_T2_proper_filter_of_posDef_noise`:
  Theorem 1 under positive-definite measurement noise and positive reception probabilities.
- `Papers.«arxiv-2410.14378».reducedObs_card_eq`: Remark 6 (`r6`, `template.tex:797-802`) reduced
  innovation dimension identity `|R × Fin k × ι| = k * |R| * |ι|`.

## Source correspondence

Source: `template.tex` (`arXiv:2410.14378v1`).

- Theorem 1 (`teo centralized filter`, `template.tex:647-768`): `isUnit_matOmegaK_of_posDef_noise`,
  `theorem1_T1_proper_filter_of_posDef_noise`, `theorem1_T2_proper_filter_of_posDef_noise`.
- Remark 6 (`r6`, `template.tex:797-802`): `reducedObs_card_eq`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker ComplexOrder

namespace Papers.arxiv_2410_14378

section PosSemidefHelpers

variable {Ω α : Type*} [MeasurableSpace Ω]

private lemma finite_tessarine_inv : Module.Finite ℝ Tessarine :=
  Module.Finite.of_basis (Multicomplex.standardBasis ℝ 2)

private lemma complete_tessarine_inv : CompleteSpace Tessarine := by
  have : Module.Finite ℝ Tessarine := finite_tessarine_inv
  exact FiniteDimensional.completeSpace ℝ Tessarine

private noncomputable def projℂCLM (c : Fin 2) : Tessarine →L[ℝ] ℂ :=
  { (Multicomplex.projℂ 1 c).toLinearMap.restrictScalars ℝ with
    cont := by
      have : Module.Finite ℝ Tessarine := finite_tessarine_inv
      exact LinearMap.continuous_of_finiteDimensional _ }

private lemma projℂ_integral {P : Measure Ω} {f : Ω → Tessarine} (hf : Integrable f P)
    (c : Fin 2) :
    Multicomplex.projℂ 1 c (∫ ω, f ω ∂P) = ∫ ω, Multicomplex.projℂ 1 c (f ω) ∂P := by
  simpa [projℂCLM] using ((projℂCLM c).integral_comp_comm hf).symm

private lemma projℂ_algebraMap_real (c : Fin 2) (r : ℝ) :
    Multicomplex.projℂ 1 c (algebraMap ℝ Tessarine r) = (r : ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one, Multicomplex.projℂ_real_smul, map_one, Complex.real_smul,
    mul_one]

private lemma norm_projℂ_le (c : Fin 2) (x : Tessarine) :
    ‖Multicomplex.projℂ 1 c x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  have hp := Multicomplex.norm_sq_eq_inv_two_pow_sum_projℂ 1 x
  have hle : ‖Multicomplex.projℂ 1 c x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
    rw [hp, pow_one, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    exact Finset.single_le_sum (f := fun k : Fin 2 ↦ ‖Multicomplex.projℂ 1 k x‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c)
  have hsq : ‖Multicomplex.projℂ 1 c x‖ ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact hle
  have hnonneg : 0 ≤ Real.sqrt 2 * ‖x‖ := by positivity
  nlinarith [norm_nonneg (Multicomplex.projℂ 1 c x)]

private lemma integrable_finset_sum_complex {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_complex {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_complex s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma complex_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.le_def.mpr ⟨by simpa using hr, by simp⟩

private lemma complex_ofReal_pos {r : ℝ} (hr : 0 < r) : (0 : ℂ) < (r : ℂ) :=
  Complex.lt_def.mpr ⟨by simpa using hr, by simp⟩

private lemma integral_ofReal {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) :
    ∫ ω, (f ω : ℂ) ∂P = ((∫ ω, f ω ∂P : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hf

/-- Every auto-pseudo-correlation matrix `Γ_{XX} = E[X Xᴴ]` has positive-semidefinite canonical
`ℂ`-projections `Multicomplex.matrixMapProjℂ 1 c (pseudoCorr P X X)`. -/
theorem posSemidef_matrixMapProjℂ_pseudoCorr [Finite α] {P : Measure Ω}
    {X : Ω → α → Tessarine} (hX : IsL2 P X) (c : Fin 2) :
    (Multicomplex.matrixMapProjℂ 1 c (pseudoCorr P X X)).PosSemidef := by
  let _ : Fintype α := Fintype.ofFinite α
  have : CompleteSpace Tessarine := complete_tessarine_inv
  have hHerm : (Multicomplex.matrixMapProjℂ 1 c (pseudoCorr P X X)).IsHermitian := by
    rw [Matrix.IsHermitian, ← Multicomplex.matrixMapProjℂ_conjTranspose,
      pseudoCorr_conjTranspose hX hX]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  have hentry : ∀ i j : α,
      Multicomplex.matrixMapProjℂ 1 c (pseudoCorr P X X) i j =
        ∫ ω, Multicomplex.projℂ 1 c (X ω i) * star (Multicomplex.projℂ 1 c (X ω j)) ∂P := by
    intro i j
    rw [Multicomplex.matrixMapProjℂ_apply, pseudoCorr_apply,
      projℂ_integral (integrable_mul_star_of_memLp (hX i) (hX j)) c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [map_mul, Multicomplex.projℂ_star]
  have hint : ∀ i j : α, Integrable
      (fun ω ↦ star (v i) *
        (Multicomplex.projℂ 1 c (X ω i) * star (Multicomplex.projℂ 1 c (X ω j))) * v j) P := by
    intro i j
    have hbase : Integrable
        (fun ω ↦ Multicomplex.projℂ 1 c (X ω i) * star (Multicomplex.projℂ 1 c (X ω j))) P := by
      have hcomp := (projℂCLM c).integrable_comp (integrable_mul_star_of_memLp (hX i) (hX j))
      refine hcomp.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      change Multicomplex.projℂ 1 c (X ω i * star (X ω j)) =
        Multicomplex.projℂ 1 c (X ω i) * star (Multicomplex.projℂ 1 c (X ω j))
      rw [map_mul, Multicomplex.projℂ_star]
    exact (hbase.const_mul (star (v i))).mul_const (v j)
  have hnorm_expand : ∀ ω,
      ((Complex.normSq (∑ i : α, star (v i) * Multicomplex.projℂ 1 c (X ω i)) : ℝ) : ℂ) =
        ∑ i : α, ∑ j : α, star (v i) *
          (Multicomplex.projℂ 1 c (X ω i) * star (Multicomplex.projℂ 1 c (X ω j))) * v j := by
    intro ω
    rw [← Complex.mul_conj, ← RCLike.star_def, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul, star_star]
    ring
  have hquad : star v ⬝ᵥ (Multicomplex.matrixMapProjℂ 1 c (pseudoCorr P X X) *ᵥ v) =
      ∫ ω, ((Complex.normSq
        (∑ i : α, star (v i) * Multicomplex.projℂ 1 c (X ω i)) : ℝ) : ℂ) ∂P := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hentry]
    have hsum1 : ∀ i : α,
        star (v i) * (∑ j : α,
            (∫ ω, Multicomplex.projℂ 1 c (X ω i) * star (Multicomplex.projℂ 1 c (X ω j)) ∂P) *
              v j) =
          ∫ ω, ∑ j : α, star (v i) *
            (Multicomplex.projℂ 1 c (X ω i) * star (Multicomplex.projℂ 1 c (X ω j))) * v j ∂P := by
      intro i
      rw [Finset.mul_sum, integral_finset_sum_complex _ fun j _ ↦ hint i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, integral_mul_const, integral_const_mul]
    simp_rw [hsum1]
    rw [← integral_finset_sum_complex _ fun i _ ↦
      integrable_finset_sum_complex _ fun j _ ↦ hint i j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (hnorm_expand ω).symm
  rw [hquad]
  have hintR : Integrable
      (fun ω ↦ Complex.normSq (∑ i : α, star (v i) * Multicomplex.projℂ 1 c (X ω i))) P := by
    have hintC : Integrable (fun ω ↦
        ((Complex.normSq (∑ i : α, star (v i) * Multicomplex.projℂ 1 c (X ω i)) : ℝ) : ℂ)) P := by
      rw [funext hnorm_expand]
      exact integrable_finset_sum_complex _ fun i _ ↦
        integrable_finset_sum_complex _ fun j _ ↦ hint i j
    simpa [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hintC
  rw [integral_ofReal hintR]
  exact complex_ofReal_nonneg (integral_nonneg fun ω ↦ Complex.normSq_nonneg _)

/-- Entrywise Hadamard product of a real correlation matrix `E[g gᵀ]` (for bounded measurable `g`)
with a complex positive-semidefinite matrix `B` is positive semidefinite. -/
theorem posSemidef_hadamard_realCorr [Finite α] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → α → ℝ} (hg_meas : ∀ p, AEStronglyMeasurable (fun ω ↦ g ω p) P)
    (hg_bdd : ∀ p, ∀ᵐ ω ∂P, |g ω p| ≤ 1) {B : Matrix α α ℂ} (hB : B.PosSemidef) :
    ((realCorr P g g).map (algebraMap ℝ ℂ) ⊙ B).PosSemidef := by
  let _ : Fintype α := Fintype.ofFinite α
  have hHerm : ((realCorr P g g).map (algebraMap ℝ ℂ) ⊙ B).IsHermitian := by
    refine Matrix.ext fun p q ↦ ?_
    simp only [Matrix.conjTranspose_apply, Matrix.hadamard_apply, Matrix.map_apply,
      realCorr_apply, star_mul']
    have hBh : star (B q p) = B p q := congrArg (fun M ↦ M p q) hB.isHermitian
    rw [hBh]
    congr 1
    change star ((∫ ω, g ω q * g ω p ∂P : ℝ) : ℂ) = ((∫ ω, g ω p * g ω q ∂P : ℝ) : ℂ)
    rw [RCLike.star_def, Complex.conj_ofReal]
    refine congrArg Complex.ofReal (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_))
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  have hintG : ∀ p q : α, Integrable (fun ω ↦ g ω p * g ω q) P := fun p q ↦ by
    refine (integrable_const (1 : ℝ)).mono' ((hg_meas p).mul (hg_meas q)) ?_
    filter_upwards [hg_bdd p, hg_bdd q] with ω hp hq
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |g ω p| * |g ω q| ≤ 1 * 1 := mul_le_mul hp hq (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hintTerm : ∀ p q : α,
      Integrable (fun ω ↦ star (v p) * (((g ω p * g ω q : ℝ) : ℂ) * B p q) * v q) P := fun p q ↦ by
    have h1 : Integrable (fun ω ↦ ((g ω p * g ω q : ℝ) : ℂ)) P :=
      Complex.ofRealCLM.integrable_comp (hintG p q)
    exact ((h1.mul_const (B p q)).const_mul (star (v p))).mul_const (v q)
  have hquad : star v ⬝ᵥ (((realCorr P g g).map (algebraMap ℝ ℂ) ⊙ B) *ᵥ v) =
      ∫ ω, star (fun p ↦ (g ω p : ℂ) * v p) ⬝ᵥ (B *ᵥ fun p ↦ (g ω p : ℂ) * v p) ∂P := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.hadamard_apply, Matrix.map_apply,
      realCorr_apply]
    have hsum1 : ∀ p : α,
        star (v p) * (∑ q : α,
            (algebraMap ℝ ℂ (∫ ω, g ω p * g ω q ∂P)) * B p q * v q) =
          ∫ ω, ∑ q : α, star (v p) * (((g ω p * g ω q : ℝ) : ℂ) * B p q) * v q ∂P := by
      intro p
      rw [Finset.mul_sum, integral_finset_sum_complex _ fun q _ ↦ hintTerm p q]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      change star (v p) * (((∫ ω, g ω p * g ω q ∂P : ℝ) : ℂ) * B p q * v q) = _
      rw [← integral_ofReal (hintG p q), integral_mul_const, integral_const_mul,
        integral_mul_const]
      ring
    simp_rw [hsum1]
    rw [← integral_finset_sum_complex _ fun p _ ↦
      integrable_finset_sum_complex _ fun q _ ↦ hintTerm p q]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [hquad]
  have hnonneg : ∀ ω, 0 ≤ star (fun p ↦ (g ω p : ℂ) * v p) ⬝ᵥ (B *ᵥ fun p ↦ (g ω p : ℂ) * v p) :=
    fun ω ↦ hB.dotProduct_mulVec_nonneg (fun p ↦ (g ω p : ℂ) * v p)
  have hreal_eq :
      (fun ω ↦ star (fun p ↦ (g ω p : ℂ) * v p) ⬝ᵥ (B *ᵥ fun p ↦ (g ω p : ℂ) * v p)) =
        fun ω ↦
          (((star (fun p ↦ (g ω p : ℂ) * v p) ⬝ᵥ (B *ᵥ fun p ↦ (g ω p : ℂ) * v p)).re : ℝ) : ℂ) :=
    funext fun ω ↦ by
      have him : (star (fun p ↦ (g ω p : ℂ) * v p) ⬝ᵥ (B *ᵥ fun p ↦ (g ω p : ℂ) * v p)).im = 0 :=
        ((Complex.le_def.mp (hnonneg ω)).2).symm
      exact Complex.ext (by simp) (by simp [him])
  have hintQuad : Integrable
      (fun ω ↦ star (fun p ↦ (g ω p : ℂ) * v p) ⬝ᵥ (B *ᵥ fun p ↦ (g ω p : ℂ) * v p)) P := by
    have heq : (fun ω ↦ star (fun p ↦ (g ω p : ℂ) * v p) ⬝ᵥ (B *ᵥ fun p ↦ (g ω p : ℂ) * v p)) =
        fun ω ↦ ∑ p : α, ∑ q : α, star (v p) * (((g ω p * g ω q : ℝ) : ℂ) * B p q) * v q := by
      funext ω
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [heq]
    exact integrable_finset_sum_complex _ fun p _ ↦
      integrable_finset_sum_complex _ fun q _ ↦ hintTerm p q
  have hintRe : Integrable
      (fun ω ↦ (star (fun p ↦ (g ω p : ℂ) * v p) ⬝ᵥ (B *ᵥ fun p ↦ (g ω p : ℂ) * v p)).re) P :=
    Complex.reCLM.integrable_comp hintQuad
  rw [hreal_eq, integral_ofReal hintRe]
  exact complex_ofReal_nonneg (integral_nonneg fun ω ↦ (Complex.le_def.mp (hnonneg ω)).1)

private lemma posDef_mul_mul_conjTranspose_of_right_inv {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq m] {U : Matrix m n ℂ} {D : Matrix n n ℂ}
    (hU : U * Uᴴ = 1) (hD : D.PosDef) :
    (U * D * Uᴴ).PosDef := by
  let _ : Fintype m := Fintype.ofFinite m
  have hinj : Function.Injective Uᴴ.mulVec := by
    intro x y hxy
    have h1 := congrArg U.mulVec hxy
    simpa only [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] using h1
  simpa only [Matrix.conjTranspose_conjTranspose] using hD.conjTranspose_mul_mul_same hinj

private lemma matDeltaK_mul_conjTranspose {R ι : Type*} [Fintype R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] (k : ℕ) (hk : k ≤ 4) :
    matDeltaK k hk R ι * (matDeltaK k hk R ι)ᴴ = 1 := by
  have hT : (projBlock k hk ι)ᴴ = (projBlock k hk ι)ᵀ := by
    refine Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, projBlock_apply]
    split_ifs <;> simp
  have hH : (matDeltaK k hk R ι)ᴴ = (1 : Matrix R R Tessarine) ⊗ₖ (projBlock k hk ι)ᴴ := by
    change ((1 : Matrix R R Tessarine) ⊗ₖ projBlock k hk ι)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [hH, hT]
  change ((1 : Matrix R R Tessarine) ⊗ₖ projBlock k hk ι) *
    ((1 : Matrix R R Tessarine) ⊗ₖ (projBlock k hk ι)ᵀ) = 1
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, projBlock_mul_transpose,
    Matrix.one_kronecker_one]

private lemma matUpsilonK_mul_conjTranspose {R ι : Type*} [Fintype R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] (k : ℕ) (hk : k ≤ 4) :
    matUpsilonK k hk R ι * (matUpsilonK k hk R ι)ᴴ = 1 := by
  rw [matUpsilonK_eq_matDeltaK_mul_matUpsilon, Matrix.conjTranspose_mul]
  calc
    matDeltaK k hk R ι * matUpsilon R ι * ((matUpsilon R ι)ᴴ * (matDeltaK k hk R ι)ᴴ)
      = matDeltaK k hk R ι * (matUpsilon R ι * (matUpsilon R ι)ᴴ) * (matDeltaK k hk R ι)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = matDeltaK k hk R ι * (matDeltaK k hk R ι)ᴴ := by
        rw [matUpsilon_mul_conjTranspose, Matrix.mul_one]
    _ = 1 := matDeltaK_mul_conjTranspose k hk

private lemma matrixMapProjℂ_smul_real {m n : Type*} (c : Fin 2) (δ : ℝ)
    (A : Matrix m n Tessarine) :
    Multicomplex.matrixMapProjℂ 1 c (δ • A) = (δ : ℂ) • Multicomplex.matrixMapProjℂ 1 c A := by
  ext i j
  simp only [Multicomplex.matrixMapProjℂ_apply, Matrix.smul_apply, Multicomplex.projℂ_real_smul,
    Complex.real_smul, smul_eq_mul]

private lemma matrixMapProjℂ_hadamard {m n : Type*} (c : Fin 2)
    (A B : Matrix m n Tessarine) :
    Multicomplex.matrixMapProjℂ 1 c (A ⊙ B) =
      Multicomplex.matrixMapProjℂ 1 c A ⊙ Multicomplex.matrixMapProjℂ 1 c B := by
  ext i j
  simp [Multicomplex.matrixMapProjℂ_apply, Matrix.hadamard_apply]

end PosSemidefHelpers

namespace TessarinePacketDropoutModel

section InnovationInvertibility

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

/-- If `R⃗(t)` dominates `δ • I` (`δ > 0`) in both `ℂ`-projections, then the reduced measurement
noise covariance `R_k(t)` has positive-definite `ℂ`-projections. -/
theorem posDef_matrixMapProjℂ_matRK (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hR : ∀ c : Fin 2, (Multicomplex.matrixMapProjℂ 1 c (M.matVecR t - δ • 1)).PosSemidef)
    (c : Fin 2) :
    (Multicomplex.matrixMapProjℂ 1 c (M.matRK k hk t)).PosDef := by
  have hRK : M.matRK k hk t = matDeltaK k hk R ι * M.matVecR t * (matDeltaK k hk R ι)ᴴ := by
    change pseudoCorr P (fun ω ↦ matDeltaK k hk R ι *ᵥ M.vecV t ω)
        (fun ω ↦ matDeltaK k hk R ι *ᵥ M.vecV t ω) = _
    rw [pseudoCorr_mulVec_left _ (M.vecV_L2 t) ((M.vecV_L2 t).mulVec _),
      pseudoCorr_mulVec_right _ (M.vecV_L2 t) (M.vecV_L2 t), Matrix.mul_assoc]
    rfl
  have hsplit : M.matVecR t = (M.matVecR t - δ • 1) + δ • 1 := (sub_add_cancel _ _).symm
  rw [hRK, hsplit, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, matDeltaK_mul_conjTranspose, Multicomplex.matrixMapProjℂ_add,
    Multicomplex.matrixMapProjℂ_mul, Multicomplex.matrixMapProjℂ_mul,
    Multicomplex.matrixMapProjℂ_conjTranspose, matrixMapProjℂ_smul_real,
    Multicomplex.matrixMapProjℂ_one]
  have h1 : (Multicomplex.matrixMapProjℂ 1 c (matDeltaK k hk R ι) *
      Multicomplex.matrixMapProjℂ 1 c (M.matVecR t - δ • 1) *
      (Multicomplex.matrixMapProjℂ 1 c (matDeltaK k hk R ι))ᴴ).PosSemidef :=
    (hR c).mul_mul_conjTranspose_same _
  have h2 : ((δ : ℂ) • (1 : Matrix (R × Fin k × ι) (R × Fin k × ι) ℂ)).PosDef := by
    have hδC : (0 : ℂ) < (δ : ℂ) := complex_ofReal_pos hδ
    have h1pd : (1 : Matrix (R × Fin k × ι) (R × Fin k × ι) ℂ).PosDef := Matrix.PosDef.one
    exact h1pd.smul hδC
  exact h2.posSemidef_add h1

/-- If `R⃗(t)` dominates `δ • I` (`δ > 0`) in both `ℂ`-projections and every Bernoulli reception
probability at time `t` is strictly positive, then `matOmegaTerm2 k hk t` has positive-definite
`ℂ`-projections. -/
theorem posDef_matrixMapProjℂ_matOmegaTerm2 (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4) (t : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hR : ∀ c : Fin 2, (Multicomplex.matrixMapProjℂ 1 c (M.matVecR t - δ • 1)).PosSemidef)
    (hp : ∀ r ν j, 0 < (M.prob r t ν j : ℝ)) (c : Fin 2) :
    (Multicomplex.matrixMapProjℂ 1 c (M.matOmegaTerm2 k hk t)).PosDef := by
  have hsplit : (matUpsilon R ι)ᴴ * M.matVecR t * matUpsilon R ι =
      (matUpsilon R ι)ᴴ * (M.matVecR t - δ • 1) * matUpsilon R ι + δ • 1 := by
    have hRsplit : M.matVecR t = (M.matVecR t - δ • 1) + δ • 1 := (sub_add_cancel _ _).symm
    conv_lhs => rw [hRsplit]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      matUpsilon_conjTranspose_mul]
  change (Multicomplex.matrixMapProjℂ 1 c (matUpsilonK k hk R ι *
      ((realCorr P (M.vecGammaReal t) (M.vecGammaReal t)).map (algebraMap ℝ Tessarine) ⊙
        ((matUpsilon R ι)ᴴ * M.matVecR t * matUpsilon R ι)) *
      (matUpsilonK k hk R ι)ᴴ)).PosDef
  rw [hsplit, Multicomplex.matrixMapProjℂ_mul, Multicomplex.matrixMapProjℂ_mul,
    Multicomplex.matrixMapProjℂ_conjTranspose, matrixMapProjℂ_hadamard,
    Multicomplex.matrixMapProjℂ_add, Matrix.hadamard_add]
  have hmap : Multicomplex.matrixMapProjℂ 1 c
      ((realCorr P (M.vecGammaReal t) (M.vecGammaReal t)).map (algebraMap ℝ Tessarine)) =
      (realCorr P (M.vecGammaReal t) (M.vecGammaReal t)).map (algebraMap ℝ ℂ) := by
    ext p q
    simp only [Multicomplex.matrixMapProjℂ_apply, Matrix.map_apply, projℂ_algebraMap_real]
    rfl
  rw [hmap]
  have hBpsd : (Multicomplex.matrixMapProjℂ 1 c
      ((matUpsilon R ι)ᴴ * (M.matVecR t - δ • 1) * matUpsilon R ι)).PosSemidef := by
    rw [Multicomplex.matrixMapProjℂ_mul, Multicomplex.matrixMapProjℂ_mul,
      Multicomplex.matrixMapProjℂ_conjTranspose]
    exact (hR c).conjTranspose_mul_mul_same _
  have hHad1 : ((realCorr P (M.vecGammaReal t) (M.vecGammaReal t)).map (algebraMap ℝ ℂ) ⊙
      Multicomplex.matrixMapProjℂ 1 c
        ((matUpsilon R ι)ᴴ * (M.matVecR t - δ • 1) * matUpsilon R ι)).PosSemidef :=
    posSemidef_hadamard_realCorr
      (fun p ↦ (M.measurable_vecGammaReal_apply t p).aestronglyMeasurable)
      (fun p ↦ M.gammaReal_ae_abs_le_one p.1 t p.2.1 p.2.2) hBpsd
  have hHad2_eq : (realCorr P (M.vecGammaReal t) (M.vecGammaReal t)).map (algebraMap ℝ ℂ) ⊙
      Multicomplex.matrixMapProjℂ 1 c (δ • (1 : Matrix (R × Fin 4 × ι) _ Tessarine)) =
      Matrix.diagonal fun p : R × Fin 4 × ι ↦ ((δ * (M.prob p.1 t p.2.1 p.2.2 : ℝ) : ℝ) : ℂ) := by
    ext p q
    rw [Matrix.hadamard_apply, Matrix.map_apply, matrixMapProjℂ_smul_real,
      Multicomplex.matrixMapProjℂ_one, Matrix.smul_apply]
    by_cases h : p = q
    · subst h
      simp only [Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.diagonal_apply_eq,
        M.realCorr_vecGammaReal, ↓reduceIte, Complex.ofReal_mul]
      change ((M.prob p.1 t p.2.1 p.2.2 : ℝ) : ℂ) * (δ : ℂ) =
        (δ : ℂ) * ((M.prob p.1 t p.2.1 p.2.2 : ℝ) : ℂ)
      ring
    · simp [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
  have hHad2 : ((realCorr P (M.vecGammaReal t) (M.vecGammaReal t)).map (algebraMap ℝ ℂ) ⊙
      Multicomplex.matrixMapProjℂ 1 c (δ • (1 : Matrix (R × Fin 4 × ι) _ Tessarine))).PosDef := by
    rw [hHad2_eq]
    exact Matrix.PosDef.diagonal fun p ↦
      complex_ofReal_pos (mul_pos hδ (hp p.1 p.2.1 p.2.2))
  have hMid : ((realCorr P (M.vecGammaReal t) (M.vecGammaReal t)).map (algebraMap ℝ ℂ) ⊙
      Multicomplex.matrixMapProjℂ 1 c
        ((matUpsilon R ι)ᴴ * (M.matVecR t - δ • 1) * matUpsilon R ι) +
      (realCorr P (M.vecGammaReal t) (M.vecGammaReal t)).map (algebraMap ℝ ℂ) ⊙
      Multicomplex.matrixMapProjℂ 1 c (δ • (1 : Matrix (R × Fin 4 × ι) _ Tessarine))).PosDef :=
    hHad2.posSemidef_add hHad1
  have hU : Multicomplex.matrixMapProjℂ 1 c (matUpsilonK k hk R ι) *
      (Multicomplex.matrixMapProjℂ 1 c (matUpsilonK k hk R ι))ᴴ = 1 := by
    rw [← Multicomplex.matrixMapProjℂ_conjTranspose, ← Multicomplex.matrixMapProjℂ_mul,
      matUpsilonK_mul_conjTranspose, Multicomplex.matrixMapProjℂ_one]
  exact posDef_mul_mul_conjTranspose_of_right_inv hU hMid

/-- **Sufficient positive-definite invertibility criterion for `Ω_k(s)` (`1 ≤ s ≤ t`)**:
under the `𝕋_k`-block-diagonal dynamics and `Π̄_k^{γ⃗}(s) = Π_k(s) Δ_k`, if for every `1 ≤ s ≤ t`
the measurement noise covariance `R⃗(s)` dominates `δ s • I` (`δ s > 0`) in both `ℂ`-projections
and every Bernoulli probability at `2 ≤ s ≤ t` is strictly positive, then `Ω_k(s)` is invertible
for every `1 ≤ s ≤ t`. -/
theorem isUnit_matOmegaK_of_posDef_noise (M : TessarinePacketDropoutModel P R ι)
    (k : ℕ) (hk : k ≤ 4)
    (PiK : ℕ → Matrix (R × Fin k × ι) (R × Fin k × ι) Tessarine)
    (hPhi : ∀ (t : ℕ) (a : Fin k) (b : Fin 4) (i j : ι), k ≤ b.val →
      barPhi (M.F t) (Fin.castLE hk a, i) (b, j) = 0)
    (hPiK : ∀ t, 2 ≤ t → M.matBarPiK k hk t = PiK t * matDeltaK k hk R ι)
    (hPiKHerm : ∀ t, 2 ≤ t → (PiK t).IsHermitian)
    (δ : ℕ → ℝ) (hδ : ∀ s, 1 ≤ s → 0 < δ s)
    (hR : ∀ s, 1 ≤ s → ∀ c : Fin 2,
      (Multicomplex.matrixMapProjℂ 1 c (M.matVecR s - δ s • 1)).PosSemidef)
    (hp : ∀ s, 2 ≤ s → ∀ r ν j, 0 < (M.prob r s ν j : ℝ)) :
    ∀ t, ∀ s, 1 ≤ s → s ≤ t → IsUnit (M.matOmegaK k hk PiK s) := by
  intro t
  induction t with
  | zero =>
    intro s hs1 hs0; omega
  | succ m ih =>
    intro s hs1 hsm
    by_cases hlt : s ≤ m
    · exact ih s hs1 hlt
    · have hseq : s = m + 1 := by omega
      subst hseq
      apply Multicomplex.isUnit_matrix_of_forall_posDef_projℂ 1
      intro c
      cases m with
      | zero =>
        rw [matOmegaK_one, Multicomplex.matrixMapProjℂ_add, M.matDK1_eq_pseudoCorr]
        have h1 : (Multicomplex.matrixMapProjℂ 1 c
            (matCk k R ι * pseudoCorr P (M.stateK k hk 1) (M.stateK k hk 1) *
              (matCk k R ι)ᵀ)).PosSemidef := by
          rw [← matCk_conjTranspose, Multicomplex.matrixMapProjℂ_mul,
            Multicomplex.matrixMapProjℂ_mul, Multicomplex.matrixMapProjℂ_conjTranspose]
          exact (posSemidef_matrixMapProjℂ_pseudoCorr
            (M.stateK_L2 k hk 1) c).mul_mul_conjTranspose_same _
        have h2 : (Multicomplex.matrixMapProjℂ 1 c (M.matRK k hk 1)).PosDef :=
          M.posDef_matrixMapProjℂ_matRK k hk 1 (hδ 1 le_rfl) (hR 1 le_rfl) c
        exact h2.posSemidef_add h1
      | succ n =>
        rw [matOmegaK_succ_succ, Multicomplex.matrixMapProjℂ_add, Multicomplex.matrixMapProjℂ_add]
        have hT1 : (Multicomplex.matrixMapProjℂ 1 c (M.matOmegaTerm1 k hk (n + 2))).PosSemidef := by
          rw [← M.pseudoCorr_deltaD_signal_eq_matOmegaTerm1 k hk n]
          exact posSemidef_matrixMapProjℂ_pseudoCorr
            (M.matDeltaDVecGammaK_mulVec_L2 k hk (n + 2)
              (((M.state_L2 (n + 2)).augVec.mulVec _).sub (M.vecY_L2 (n + 1)))) c
        have hT2 : (Multicomplex.matrixMapProjℂ 1 c (M.matOmegaTerm2 k hk (n + 2))).PosDef :=
          M.posDef_matrixMapProjℂ_matOmegaTerm2 k hk (n + 2) (hδ (n + 2) (by omega))
            (hR (n + 2) (by omega)) (hp (n + 2) (by omega)) c
        have hPpred_eq : M.matPKPred k hk PiK (n + 2) =
            pseudoCorr P
              (fun ω ↦ M.stateK k hk (n + 2) ω - M.hatXKPred k hk PiK (n + 2) ω)
              (fun ω ↦ M.stateK k hk (n + 2) ω - M.hatXKPred k hk PiK (n + 2) ω) := by
          have hred := M.theorem1_centralized_filter_reduced k hk PiK hPhi hPiK hPiKHerm (n + 1)
            (Nat.succ_pos n) (fun r hr1 hrm ↦ ih r hr1 hrm)
          exact hred.2.2.2.1.symm
        have hT3 : (Multicomplex.matrixMapProjℂ 1 c
            (PiK (n + 2) * matCk k R ι * M.matPKPred k hk PiK (n + 2) *
              (matCk k R ι)ᵀ * PiK (n + 2))).PosSemidef := by
          have hPC : PiK (n + 2) * matCk k R ι * M.matPKPred k hk PiK (n + 2) *
              (matCk k R ι)ᵀ * PiK (n + 2) =
              (PiK (n + 2) * matCk k R ι) * M.matPKPred k hk PiK (n + 2) *
                (PiK (n + 2) * matCk k R ι)ᴴ := by
            rw [Matrix.conjTranspose_mul, matCk_conjTranspose, hPiKHerm (n + 2) (by omega),
              Matrix.mul_assoc]
          rw [hPC, hPpred_eq, Multicomplex.matrixMapProjℂ_mul, Multicomplex.matrixMapProjℂ_mul,
            Multicomplex.matrixMapProjℂ_conjTranspose]
          exact (posSemidef_matrixMapProjℂ_pseudoCorr
            ((M.stateK_L2 k hk (n + 2)).sub
              (M.hatXKPred_L2 k hk PiK (n + 2))) c).mul_mul_conjTranspose_same _
        exact (hT2.posSemidef_add hT1).add_posSemidef hT3

/-- Full widely linear (WL) LLMS optimality of the `𝕋_1`-proper (`k = 1`) centralized fusion
filter under positive-definite measurement noise: when the measurement noise covariance dominates
`δ s • I` (`δ s > 0`) in both `ℂ`-projections and every Bernoulli reception probability is strictly
positive for `s ≥ 2`, invertibility of `Ω_1(1), …, Ω_1(t)` holds automatically and the reduced
recursive filter is globally WL-optimal with exact error pseudo-covariances. -/
theorem theorem1_T1_proper_filter_of_posDef_noise (M : TessarinePacketDropoutModel P R ι)
    (hx0 : IsT1Proper P (fun _ : Unit ↦ M.x0))
    (hu : IsT1Proper P M.u)
    (hF : ∀ t, M.F t 1 = 0 ∧ M.F t 2 = 0 ∧ M.F t 3 = 0)
    (hv : ∀ r, IsT1Proper P (M.v r))
    (huv : ∀ r, IsCrossT1Proper P M.u (M.v r))
    (hp : ∀ r t μ j, M.prob r t μ j = M.prob r t 0 j)
    (δ : ℕ → ℝ) (hδ : ∀ s, 1 ≤ s → 0 < δ s)
    (hR : ∀ s, 1 ≤ s → ∀ c : Fin 2,
      (Multicomplex.matrixMapProjℂ 1 c (M.matVecR s - δ s • 1)).PosSemidef)
    (hpPos : ∀ s, 2 ≤ s → ∀ r ν j, 0 < (M.prob r s ν j : ℝ))
    (t : ℕ) (ht : 1 ≤ t) :
    IsLLMSProj P (M.state t) (M.stackedObsFull t)
      (M.hatXTkFil 1 (by decide) (by decide) M.matPiK1 t) ∧
    pseudoCorr P
      (fun ω ↦ M.state t ω - M.hatXTkFil 1 (by decide) (by decide) M.matPiK1 t ω)
      (fun ω ↦ M.state t ω - M.hatXTkFil 1 (by decide) (by decide) M.matPiK1 t ω) =
      M.matPTkFil 1 (by decide) (by decide) M.matPiK1 t ∧
    (∀ H : Matrix ι (Fin t × R × Fin 4 × ι) Tessarine,
      mse P (M.state t) (M.hatXTkFil 1 (by decide) (by decide) M.matPiK1 t) ≤
        mse P (M.state t) (fun ω ↦ H *ᵥ M.stackedObsFull t ω)) ∧
    IsLLMSProj P (M.stateK 1 (by decide) (t + 1)) (M.stackedObsK 1 (by decide) t)
      (M.hatXKPred 1 (by decide) M.matPiK1 (t + 1)) ∧
    pseudoCorr P
      (fun ω ↦ M.stateK 1 (by decide) (t + 1) ω - M.hatXKPred 1 (by decide) M.matPiK1 (t + 1) ω)
      (fun ω ↦ M.stateK 1 (by decide) (t + 1) ω - M.hatXKPred 1 (by decide) M.matPiK1 (t + 1) ω) =
      M.matPKPred 1 (by decide) M.matPiK1 (t + 1) := by
  have hPhi : ∀ (s : ℕ) (a : Fin 1) (b : Fin 4) (i j : ι), 1 ≤ b.val →
      barPhi (M.F s) (Fin.castLE (by decide) a, i) (b, j) = 0 := fun s a b i j hb ↦
    (isBlockDiagT1_barPhi_iff (M.F s)).2 (hF s) (Fin.castLE (by decide) a) b i j
      (by intro heq; have hval := congrArg Fin.val heq; simp at hval; omega)
  have hUnit := M.isUnit_matOmegaK_of_posDef_noise 1 (by decide) M.matPiK1 hPhi
    (fun s _ ↦ M.matBarPiK_one_eq s (fun r μ j ↦ hp r s μ j))
    (fun s _ ↦ M.matPiK1_isHermitian s) δ hδ hR hpPos t
  exact M.theorem1_T1_proper_filter hx0 hu hF hv huv hp t ht hUnit

/-- Full widely linear (WL) LLMS optimality of the `𝕋_2`-proper (`k = 2`) centralized fusion
filter under positive-definite measurement noise: when the measurement noise covariance dominates
`δ s • I` (`δ s > 0`) in both `ℂ`-projections and every Bernoulli reception probability is strictly
positive for `s ≥ 2`, invertibility of `Ω_2(1), …, Ω_2(t)` holds automatically and the reduced
recursive filter is globally WL-optimal with exact error pseudo-covariances. -/
theorem theorem1_T2_proper_filter_of_posDef_noise (M : TessarinePacketDropoutModel P R ι)
    (hx0 : IsT2Proper P (fun _ : Unit ↦ M.x0))
    (hu : IsT2Proper P M.u)
    (hF : ∀ t, M.F t 2 = 0 ∧ M.F t 3 = 0)
    (hv : ∀ r, IsT2Proper P (M.v r))
    (huv : ∀ r, IsCrossT2Proper P M.u (M.v r))
    (hp02 : ∀ r t j, M.prob r t 2 j = M.prob r t 0 j)
    (hp13 : ∀ r t j, M.prob r t 3 j = M.prob r t 1 j)
    (δ : ℕ → ℝ) (hδ : ∀ s, 1 ≤ s → 0 < δ s)
    (hR : ∀ s, 1 ≤ s → ∀ c : Fin 2,
      (Multicomplex.matrixMapProjℂ 1 c (M.matVecR s - δ s • 1)).PosSemidef)
    (hpPos : ∀ s, 2 ≤ s → ∀ r ν j, 0 < (M.prob r s ν j : ℝ))
    (t : ℕ) (ht : 1 ≤ t) :
    IsLLMSProj P (M.state t) (M.stackedObsFull t)
      (M.hatXTkFil 2 (by decide) (by decide) M.matPiK2 t) ∧
    pseudoCorr P
      (fun ω ↦ M.state t ω - M.hatXTkFil 2 (by decide) (by decide) M.matPiK2 t ω)
      (fun ω ↦ M.state t ω - M.hatXTkFil 2 (by decide) (by decide) M.matPiK2 t ω) =
      M.matPTkFil 2 (by decide) (by decide) M.matPiK2 t ∧
    (∀ H : Matrix ι (Fin t × R × Fin 4 × ι) Tessarine,
      mse P (M.state t) (M.hatXTkFil 2 (by decide) (by decide) M.matPiK2 t) ≤
        mse P (M.state t) (fun ω ↦ H *ᵥ M.stackedObsFull t ω)) ∧
    IsLLMSProj P (M.stateK 2 (by decide) (t + 1)) (M.stackedObsK 2 (by decide) t)
      (M.hatXKPred 2 (by decide) M.matPiK2 (t + 1)) ∧
    pseudoCorr P
      (fun ω ↦ M.stateK 2 (by decide) (t + 1) ω - M.hatXKPred 2 (by decide) M.matPiK2 (t + 1) ω)
      (fun ω ↦ M.stateK 2 (by decide) (t + 1) ω - M.hatXKPred 2 (by decide) M.matPiK2 (t + 1) ω) =
      M.matPKPred 2 (by decide) M.matPiK2 (t + 1) := by
  have hPhi : ∀ (s : ℕ) (a : Fin 2) (b : Fin 4) (i j : ι), 2 ≤ b.val →
      barPhi (M.F s) (Fin.castLE (by decide) a, i) (b, j) = 0 := fun s a b i j hb ↦
    (isBlockDiagT2_barPhi_iff (M.F s)).2 (hF s) (Fin.castLE (by decide) a) b i j
      (by dsimp only; have ha : (Fin.castLE (by decide) a : Fin 4).val < 2 := a.isLt; omega)
  have hUnit := M.isUnit_matOmegaK_of_posDef_noise 2 (by decide) M.matPiK2 hPhi
    (fun s _ ↦ M.matBarPiK_two_eq s (fun r j ↦ hp02 r s j) (fun r j ↦ hp13 r s j))
    (fun s _ ↦ M.matPiK2_isHermitian s) δ hδ hR hpPos t
  exact M.theorem1_T2_proper_filter hx0 hu hF hv huv hp02 hp13 t ht hUnit

end InnovationInvertibility

end TessarinePacketDropoutModel

/-- Reduced-dimension vs. full widely linear (WL) innovation cardinality: the reduced innovation
vector `ε_k(t)` has tessarine dimension `k * |R| * |ι|`, whereas the full WL innovation vector has
tessarine dimension `4 * |R| * |ι|`. -/
theorem reducedObs_card_eq (R ι : Type*) [Fintype R] [Fintype ι] (k : ℕ) :
    Fintype.card (R × Fin k × ι) = k * Fintype.card R * Fintype.card ι ∧
    Fintype.card (R × Fin 4 × ι) = 4 * Fintype.card R * Fintype.card ι := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  constructor <;> ring

end Papers.arxiv_2410_14378
