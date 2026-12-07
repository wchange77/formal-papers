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

public import Papers.arxiv_2410_14378.Examples

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Sharpness Counterexamples for `arXiv:2410.14378v1`

This module constructs genuine-carrier counterexamples on `CanonicalSensorSpec.toModel` instances
over `canonicalMeasure` (`CoinIdx Unit (Fin 2) → ℝ`), demonstrating the sharpness of the three
repairs documented in `README.md#formalization-notes` for `arXiv:2410.14378v1`:

1. **Proposition 1(2) and `\eqref{Pi_k}`–`\eqref{Pi_2a,b}` literal Bernoulli pairing**
   (`template.tex:519, 551-566, 943, 1025`): `erratum1_prop1_T2_literal_pairing_counterexample`
   constructs a 2D system (`erratum1Spec.toModel`) satisfying all `𝕋_2`-properness hypotheses on
   `(x(0), u, Φ̄, v, (u, v))` and the paper's literal pairing `p_r = p_η = 1/10`,
   `p_{η'} = p_{η''} = 2/10`, yet `Π̄_2^{γ⃗}(2) ≠ Π_2 * Δ_2` for every matrix `Π_2` (in particular
   for `literalMatPiK2`) and `y(t)` fails to be `𝕋_2`-proper.
2. **Proposition 1(1)–(2) state-properness necessity on singular covariance**
   (`template.tex:487, 501`): `erratum2_prop1_singular_cov_necessity_counterexample` constructs a
   2D system (`erratum2Spec.toModel`) with nonzero `𝕋_1`-proper initial covariance
   `Γ_{x̄}(0, 0) ≠ 0` supported on a tessarine zero-divisor ideal and nonzero
   `F_3(0) = ((1 + η') / 2) I_2 ≠ 0`, yet `x(t)` is both `𝕋_1`-proper and `𝕋_2`-proper for all
   `t`.
3. **Theorem 1 `t = 1` boundary branch and unsplit `H_k(1)` gain suboptimality**
   (`template.tex:674, 694-716, 732, 740, 1161, 1190`):
   `erratum3_theorem1_boundary_and_gain_counterexample` constructs a 2D `𝕋_1`-proper system
   (`erratum3Spec.toModel`) satisfying all hypotheses of Proposition 1(1) and Theorem 1 (with
   `p = 1/2 < 1` and positive-definite sensor noise), proving that the literal unsplit `Ω_1(1)`
   formula, the literal `Γ_{x̄ y⃗}(2, 1)` formula, and the unsplit predictor with
   `H_1^{\mathrm{lit}}(1) = S_1(1) Π_1(1) Ω_1(1)⁻¹` all fail at `t = 1, 2`, with strictly larger
   mean-square prediction error.

## Source correspondence

Source: `template.tex` (`arXiv:2410.14378v1`) and
`README.md#formalization-notes`.

- Entry 1 (`template.tex:519, 551-566, 943, 1025`): `literalMatPiK2`, `erratum1Spec`,
  `erratum1_prop1_T2_literal_pairing_counterexample`.
- Entry 2 (`template.tex:487, 501`): `erratum2Spec`,
  `erratum2_prop1_singular_cov_necessity_counterexample`.
- Entry 3 (`template.tex:674, 694-716, 732, 740, 1161, 1190`): `literalOmega1`,
  `literalGammaBarXYPrev2`, `literalHatX1Pred2`, `erratum3Spec`,
  `erratum3_theorem1_boundary_and_gain_counterexample`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker unitInterval ComplexOrder

namespace Papers.arxiv_2410_14378

section SharedHelpers

private lemma algebraMap_tessarine_ne_zero {r : ℝ} (hr : r ≠ 0) :
    algebraMap ℝ Tessarine r ≠ 0 := by
  intro h
  have hre := congrArg rePart h
  simp only [algebraMap_eq_mkTessarine, rePart_mkTessarine, map_zero] at hre
  exact hr hre

private lemma rePart_one_tessarine : rePart (1 : Tessarine) = 1 := by
  have h1 : (1 : Tessarine) = mkTessarine 1 0 0 0 := by simp [mkTessarine_def]
  rw [h1, rePart_mkTessarine]

private lemma matrix_diagonal_smul_tessarine {α : Type*} [DecidableEq α] (c : ℝ) :
    Matrix.diagonal (fun _ : α ↦ algebraMap ℝ Tessarine c) =
      c • (1 : Matrix α α Tessarine) := by
  refine Matrix.ext fun p q ↦ ?_
  by_cases h : p = q
  · subst h; simp [Algebra.algebraMap_eq_smul_one]
  · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, h]

private lemma matC_mul_transpose_unit {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matC Unit ι * (matC Unit ι)ᵀ = 1 := by
  refine Matrix.ext fun ⟨u₁, a₁, i₁⟩ ⟨u₂, a₂, i₂⟩ ↦ ?_
  have hu1 : u₁ = () := Subsingleton.elim u₁ ()
  have hu2 : u₂ = () := Subsingleton.elim u₂ ()
  subst hu1; subst hu2
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single i₁]
    · by_cases h : (a₁, i₁) = (a₂, i₂)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        simp [matC_apply, Matrix.transpose_apply]
      · simp [matC_apply, Matrix.transpose_apply, h, Ne.symm h]
    · intro j _ hji; simp [matC_apply, Matrix.transpose_apply, Ne.symm hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i₁))
  · intro b _ hba
    exact Finset.sum_eq_zero fun j _ ↦ by simp [matC_apply, Matrix.transpose_apply, Ne.symm hba]
  · intro ha; exact False.elim (ha (Finset.mem_univ a₁))

private lemma matCk_mul_transpose_unit {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    matCk k Unit ι * (matCk k Unit ι)ᵀ = 1 := by
  refine Matrix.ext fun ⟨u₁, a₁, i₁⟩ ⟨u₂, a₂, i₂⟩ ↦ ?_
  have hu1 : u₁ = () := Subsingleton.elim u₁ ()
  have hu2 : u₂ = () := Subsingleton.elim u₂ ()
  subst hu1; subst hu2
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single i₁]
    · by_cases h : (a₁, i₁) = (a₂, i₂)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        simp [matCk_apply, Matrix.transpose_apply]
      · simp [matCk_apply, Matrix.transpose_apply, h, Ne.symm h]
    · intro j _ hji; simp [matCk_apply, Matrix.transpose_apply, Ne.symm hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i₁))
  · intro b _ hba
    exact Finset.sum_eq_zero fun j _ ↦ by simp [matCk_apply, Matrix.transpose_apply, Ne.symm hba]
  · intro ha; exact False.elim (ha (Finset.mem_univ a₁))

private lemma matCk_transpose_mul_unit {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    (matCk k Unit ι)ᵀ * matCk k Unit ι = 1 := by
  refine Matrix.ext fun ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ ↦ ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single i₁]
    · by_cases h : (a₁, i₁) = (a₂, i₂)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        simp [matCk_apply, Matrix.transpose_apply]
      · simp [matCk_apply, Matrix.transpose_apply, h]
    · intro j _ hji; simp [matCk_apply, Matrix.transpose_apply, hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i₁))
  · intro b _ hba
    exact Finset.sum_eq_zero fun j _ ↦ by simp [matCk_apply, Matrix.transpose_apply, hba]
  · intro ha; exact False.elim (ha (Finset.mem_univ a₁))

private lemma matDeltaK_mul_conjTranspose_local {R ι : Type*} [Fintype R] [DecidableEq R]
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

private lemma matUpsilonK_mul_conjTranspose_local {R ι : Type*} [Fintype R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] (k : ℕ) (hk : k ≤ 4) :
    matUpsilonK k hk R ι * (matUpsilonK k hk R ι)ᴴ = 1 := by
  rw [matUpsilonK_eq_matDeltaK_mul_matUpsilon, Matrix.conjTranspose_mul]
  calc
    matDeltaK k hk R ι * matUpsilon R ι * ((matUpsilon R ι)ᴴ * (matDeltaK k hk R ι)ᴴ)
      = matDeltaK k hk R ι * (matUpsilon R ι * (matUpsilon R ι)ᴴ) * (matDeltaK k hk R ι)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = matDeltaK k hk R ι * (matDeltaK k hk R ι)ᴴ := by
        rw [matUpsilon_mul_conjTranspose, Matrix.mul_one]
    _ = 1 := matDeltaK_mul_conjTranspose_local k hk

private lemma real_smul_one_inv {α : Type*} [Fintype α] [DecidableEq α] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix α α Tessarine))⁻¹ = c⁻¹ • (1 : Matrix α α Tessarine) := by
  have hmul : (c • (1 : Matrix α α Tessarine)) * (c⁻¹ • (1 : Matrix α α Tessarine)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  exact Matrix.inv_eq_right_inv hmul

private lemma complete_tessarine_sharp : CompleteSpace Tessarine := by
  have : Module.Finite ℝ Tessarine := Module.Finite.of_basis (Multicomplex.standardBasis ℝ 2)
  exact FiniteDimensional.completeSpace ℝ Tessarine

private noncomputable def rePartCLMSharp : Tessarine →L[ℝ] ℝ :=
  { rePart with
    cont := by
      have : Module.Finite ℝ Tessarine := Module.Finite.of_basis (Multicomplex.standardBasis ℝ 2)
      exact LinearMap.continuous_of_finiteDimensional rePart }

private lemma rePart_mul_star_eq_norm_sq (z : Tessarine) :
    rePart (z * star z) = ‖z‖ ^ 2 := by
  rw [← mkTessarine_parts z]
  set a := rePart z; set b := etaPart z; set c := etaPrimePart z; set d := etaDoublePrimePart z
  have h1 : etaPrime * eta = etaDoublePrime := by rw [mul_comm, eta_mul_etaPrime]
  have h2 : etaDoublePrime * etaPrime = eta := by rw [mul_comm, etaPrime_mul_etaDoublePrime]
  have hmul : mkTessarine a b c d * star (mkTessarine a b c d) =
      mkTessarine (a * a + b * b + c * c + d * d) 0 (2 * (a * c + b * d)) 0 := by
    rw [star_mkTessarine]
    simp only [mkTessarine_def, add_mul, mul_add, mul_neg, smul_mul_smul_comm,
      mul_one, one_mul, eta_mul_eta, etaPrime_mul_etaPrime, etaDoublePrime_mul_etaDoublePrime,
      eta_mul_etaPrime, etaPrime_mul_etaDoublePrime, etaDoublePrime_mul_eta,
      eta_mul_etaDoublePrime, h1, h2, smul_neg, neg_smul, add_smul]
    module
  rw [hmul, rePart_mkTessarine, norm_sq_tessarine, Fin.sum_univ_four]
  simp only [tessarinePart_zero, tessarinePart_one, tessarinePart_two, tessarinePart_three,
    rePart_mkTessarine, etaPart_mkTessarine, etaPrimePart_mkTessarine,
    etaDoublePrimePart_mkTessarine]
  ring

private lemma mse_eq_sum_rePart_pseudoCorr {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {P : Measure Ω} {X Y : Ω → α → Tessarine} (hX : IsL2 P X) (hY : IsL2 P Y) :
    mse P X Y =
      ∑ p : α, rePart (pseudoCorr P (fun ω ↦ X ω - Y ω) (fun ω ↦ X ω - Y ω) p p) := by
  have : CompleteSpace Tessarine := complete_tessarine_sharp
  have hD : IsL2 P (fun ω ↦ X ω - Y ω) := hX.sub hY
  change ∑ p : α, ∫ ω, ‖X ω p - Y ω p‖ ^ 2 ∂P = _
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcomm := rePartCLMSharp.integral_comp_comm (integrable_mul_star_of_memLp (hD p) (hD p))
  rw [pseudoCorr_apply]
  change ∫ ω, ‖X ω p - Y ω p‖ ^ 2 ∂P =
    rePartCLMSharp (∫ ω, (X ω - Y ω) p * star ((X ω - Y ω) p) ∂P)
  rw [← hcomm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  change ‖X ω p - Y ω p‖ ^ 2 = rePart ((X ω p - Y ω p) * star (X ω p - Y ω p))
  exact (rePart_mul_star_eq_norm_sq (X ω p - Y ω p)).symm

private lemma integral_finset_sum_sharp {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset (Fin 4)) (f : Fin 4 → Ω → E) (hf : ∀ μ ∈ s, Integrable (f μ) P) :
    ∫ ω, (∑ μ ∈ s, f μ ω) ∂P = ∑ μ ∈ s, ∫ ω, f μ ω ∂P := by
  classical
  have hboth : Integrable (fun ω ↦ ∑ μ ∈ s, f μ ω) P ∧
      ∫ ω, (∑ μ ∈ s, f μ ω) ∂P = ∑ μ ∈ s, ∫ ω, f μ ω ∂P := by
    induction s using Finset.induction with
    | empty => simp
    | @insert μ s hμs ih =>
      obtain ⟨ih_int, ih_eq⟩ := ih fun ν hν ↦ hf ν (Finset.mem_insert_of_mem hν)
      have hμ := hf μ (Finset.mem_insert_self μ s)
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_insert hμs]; exact hμ.add ih_int
      · simp_rw [Finset.sum_insert hμs]; rw [integral_add hμ ih_int, ih_eq]
  exact hboth.2

private lemma mixTessarine_zero (ξ : Fin 4 → ℝ) : mixTessarine 0 0 0 0 ξ = 0 := by
  simp [mixTessarine_def, mkTessarine_def]

private lemma pseudoCorr_vecY_two_one_of_state_zero {Ω R ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] (M : TessarinePacketDropoutModel P R ι)
    (hstate : ∀ t ω, M.state t ω = 0) :
    pseudoCorr P (M.vecY 2) (M.vecY 1) = (1 - M.matBarPiFull 2) * M.matVecR 1 := by
  have hy2 : M.vecY 2 = fun ω ↦
      M.matDVecGamma 2 ω *ᵥ M.vecZ 2 ω + M.matDVecOneSubGamma 2 ω *ᵥ M.vecY 1 ω :=
    funext (M.vecY_succ_succ 0)
  have hgammaX : ∀ t, M.gammaBarX t = 0 := fun t ↦ by
    have hst : (fun ω ↦ augVec (M.state t ω)) = fun _ _ ↦ (0 : Tessarine) := by
      funext ω ⟨a, i⟩; simp [augVec_apply, hstate]
    change pseudoCorr P (fun ω ↦ augVec (M.state t ω)) (fun ω ↦ augVec (M.state t ω)) = 0
    rw [hst, pseudoCorr_zero_left]
  have hzy : pseudoCorr P (M.vecZ 2) (M.vecY 1) = 0 := by
    rw [M.pseudoCorr_vecZ_vecY_prev 0]
    have hst : (fun ω ↦ augVec (M.state 2 ω)) = fun _ _ ↦ (0 : Tessarine) := by
      funext ω ⟨a, i⟩; simp [augVec_apply, hstate]
    have hxy : M.gammaBarXYPrev 2 = 0 := by
      change pseudoCorr P (fun ω ↦ augVec (M.state 2 ω)) (M.vecY 1) = 0
      rw [hst, pseudoCorr_zero_left]
    rw [hxy, Matrix.mul_zero]
  have hy1 : M.gammaVecY 1 = M.matVecR 1 := by
    rw [M.gammaVecY_one, hgammaX 1, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  rw [hy2,
    pseudoCorr_add_left (M.matDVecGamma_mulVec_L2 2 (M.vecZ_L2 2))
      (M.matDVecOneSubGamma_mulVec_L2 2 (M.vecY_L2 1)) (M.vecY_L2 1),
    M.pseudoCorr_matDVecGamma_left 2 (M.vecZ_L2 2) (M.vecY_L2 1)
      (M.isPastMeasurable_vecZ 2 2) (M.isPastMeasurable_vecY (by decide)),
    M.pseudoCorr_matDVecOneSubGamma_left 2 (M.vecY_L2 1) (M.vecY_L2 1)
      (M.isPastMeasurable_vecY (by decide)) (M.isPastMeasurable_vecY (by decide)),
    hzy, Matrix.mul_zero, zero_add]
  change M.matBarPiOneSubFull 2 * M.gammaVecY 1 = _
  rw [M.matBarPiOneSubFull_eq_one_sub 2, hy1]

private lemma pseudoCorr_vecY_eq_availObs {Ω R ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (M : TessarinePacketDropoutModel P R ι) (r₁ r₂ : R) (t s : ℕ) (p q : Fin 4 × ι) :
    pseudoCorr P (M.vecY t) (M.vecY s) (r₁, p) (r₂, q) =
      pseudoCorr P (fun ω ↦ augVec (M.availObs r₁ t ω))
        (fun ω ↦ augVec (M.availObs r₂ s ω)) p q := by
  rw [pseudoCorr_apply, pseudoCorr_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma pseudoCorr_augVec_of_realCorr_eq_id {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Finite ι] [DecidableEq ι] {X : Ω → ι → Tessarine} (hX : IsL2 P X)
    (hreal : realCorr P (fun ω ↦ realVec (X ω)) (fun ω ↦ realVec (X ω)) =
      (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) ℝ)) :
    pseudoCorr P (fun ω ↦ augVec (X ω)) (fun ω ↦ augVec (X ω)) =
      (4 : ℝ) • (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [pseudoCorr_augVec_eq_realCorr hX hX, hreal]
  have hmap : ((1 : Matrix (Fin 4 × ι) (Fin 4 × ι) ℝ).map (algebraMap ℝ Tessarine)) =
      (1 : Matrix (Fin 4 × ι) (Fin 4 × ι) Tessarine) := by
    refine Matrix.ext fun p q ↦ ?_
    by_cases h : p = q
    · subst h; simp [mkTessarine_def]
    · rw [Matrix.map_apply, Matrix.one_apply_ne h, map_zero, Matrix.one_apply_ne h]
  rw [hmap, Matrix.mul_one, matT_mul_conjTranspose]

private lemma matC_conjTranspose_local {R ι : Type*} [DecidableEq ι] :
    (matC R ι)ᴴ = (matC R ι)ᵀ :=
  TessarinePacketDropoutModel.matC_conjTranspose R ι

private lemma matCk_conjTranspose_local {R ι : Type*} [DecidableEq ι] (k : ℕ) :
    (matCk k R ι)ᴴ = (matCk k R ι)ᵀ :=
  TessarinePacketDropoutModel.matCk_conjTranspose k R ι

end SharedHelpers

section Erratum1LiteralT2Pairing

/-- Alternative `Π_2(t)` matrix with `Π_a = diag(p_r + p_{η'})` and
`Π_b = diag(p_r - p_{η'})`, stacked across sensors `r : R`. -/
noncomputable def literalMatPiK2 {Ω R ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    Matrix (R × Fin 2 × ι) (R × Fin 2 × ι) Tessarine :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      matPi2 (fun j ↦ (M.prob p.1 t 0 j : ℝ)) (fun j ↦ (M.prob p.1 t 2 j : ℝ)) p.2 q.2
    else 0

/-- Unfolding lemma for `literalMatPiK2`. -/
theorem literalMatPiK2_def {Ω R ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (M : TessarinePacketDropoutModel P R ι) (t : ℕ) :
    literalMatPiK2 M t =
      Matrix.of fun p q ↦
        if p.1 = q.1 then
          matPi2 (fun j ↦ (M.prob p.1 t 0 j : ℝ)) (fun j ↦ (M.prob p.1 t 2 j : ℝ)) p.2 q.2
        else 0 := by
  unfold literalMatPiK2; rfl

/-- Entrywise evaluation of `literalMatPiK2`. -/
@[simp]
theorem literalMatPiK2_apply {Ω R ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (M : TessarinePacketDropoutModel P R ι) (t : ℕ) (p q : R × Fin 2 × ι) :
    literalMatPiK2 M t p q =
      if p.1 = q.1 then
        matPi2 (fun j ↦ (M.prob p.1 t 0 j : ℝ)) (fun j ↦ (M.prob p.1 t 2 j : ℝ)) p.2 q.2
      else 0 := by
  rw [literalMatPiK2_def]; rfl

/-- Canonical 2D sensor specification witnessing sharpness of the `𝕋_2` Bernoulli probability
pairing: `x(0) = 0`, `u = 0`, `F = 0`, isotropic white sensor noise `v(t)` with `R⃗(t) = 4 I`,
and mismatched component reception probabilities `p_r = p_η = 1/10`, `p_{η'} = p_{η''} = 2/10`. -/
noncomputable def erratum1Spec : CanonicalSensorSpec Unit (Fin 2) where
  F := fun _ _ ↦ 0
  cX0 := fun _ _ ↦ 0
  cU0 := fun _ _ ↦ 0
  cV := fun _ _ _ ↦ 1 / Real.sqrt 2
  alpha := fun _ ↦ 0
  prob := fun _ _ μ _ ↦
    if μ.val < 2 then ⟨(1 : ℝ) / 10, by constructor <;> norm_num⟩
    else ⟨(2 : ℝ) / 10, by constructor <;> norm_num⟩

private lemma erratum1Spec_prob_val (r : Unit) (t : ℕ) (μ : Fin 4) (j : Fin 2) :
    (erratum1Spec.prob r t μ j : ℝ) = if μ.val < 2 then 1 / 10 else 2 / 10 := by
  fin_cases μ <;> simp [erratum1Spec]

private lemma erratum1Spec_state_zero (t : ℕ) (ω : CoinIdx Unit (Fin 2) → ℝ) :
    erratum1Spec.toModel.state t ω = 0 := by
  induction t with
  | zero =>
    funext i
    change erratum1Spec.toModel.x0 ω i = 0
    simp [CanonicalSensorSpec.x0Vec_apply, erratum1Spec, mixTessarine_zero]
  | succ t _ =>
    funext i
    change (∑ c : Fin 4, (erratum1Spec.toModel.F t c *ᵥ
        fun j ↦ conjAt c (erratum1Spec.toModel.state t ω j)) i) +
      erratum1Spec.toModel.u t ω i = 0
    simp [erratum1Spec, CanonicalSensorSpec.uVec_apply, CanonicalSensorSpec.u0Vec_apply,
      mixTessarine_zero]

private lemma erratum1Spec_matBarPiFull_entry (t : ℕ) :
    erratum1Spec.toModel.matBarPiFull t ((), 0, 0) ((), 2, 0) =
      algebraMap ℝ Tessarine (-(1 : ℝ) / 20) := by
  have hsub := matT_diagonal_matT_conjTranspose_apply
    (fun q : Fin 4 × Fin 2 ↦ (erratum1Spec.prob () t q.1 q.2 : ℝ)) 0 2 (0 : Fin 2) (0 : Fin 2)
  rw [Matrix.mul_apply] at hsub
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply] at hsub
  change (matUpsilon Unit (Fin 2) *
      Matrix.diagonal (fun p : Unit × Fin 4 × Fin 2 ↦
        algebraMap ℝ Tessarine (erratum1Spec.toModel.prob p.1 t p.2.1 p.2.2 : ℝ)) *
      (matUpsilon Unit (Fin 2))ᴴ) ((), 0, 0) ((), 2, 0) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.mul_diagonal,
    Matrix.conjTranspose_apply, matUpsilon_apply, ↓reduceIte, one_mul,
    CanonicalSensorSpec.toModel_prob]
  change (∑ q : Fin 4 × Fin 2, matT (Fin 2) (0, 0) q *
      algebraMap ℝ Tessarine (erratum1Spec.prob () t q.1 q.2 : ℝ) *
      star (matT (Fin 2) (2, 0) q)) = _
  rw [hsub]
  have hk : (kleinMul 0 2).val = 2 := rfl
  simp only [↓reduceIte, hk, erratum1Spec_prob_val]
  norm_num

private lemma erratum1Spec_matBarPiK_two_entry :
    erratum1Spec.toModel.matBarPiK 2 (by decide) 2 ((), 0, 0) ((), 2, 0) =
      algebraMap ℝ Tessarine (-(1 : ℝ) / 20) := by
  have hsub := matTk_two_diagonal_matT_conjTranspose_entry_zero_two
    (fun q : Fin 4 × Fin 2 ↦ (erratum1Spec.prob () 2 q.1 q.2 : ℝ)) (0 : Fin 2)
    (by simp [erratum1Spec_prob_val]) (by simp [erratum1Spec_prob_val])
  rw [Matrix.mul_apply] at hsub
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply] at hsub
  change (matUpsilonK 2 (by decide) Unit (Fin 2) *
      Matrix.diagonal (fun p : Unit × Fin 4 × Fin 2 ↦
        algebraMap ℝ Tessarine (erratum1Spec.toModel.prob p.1 2 p.2.1 p.2.2 : ℝ)) *
      (matUpsilon Unit (Fin 2))ᴴ) ((), 0, 0) ((), 2, 0) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.mul_diagonal,
    Matrix.conjTranspose_apply, matUpsilonK_apply, matUpsilon_apply, ↓reduceIte, one_mul,
    CanonicalSensorSpec.toModel_prob]
  change (∑ q : Fin 4 × Fin 2, matTk 2 (by decide) (Fin 2) (0, 0) q *
      algebraMap ℝ Tessarine (erratum1Spec.prob () 2 q.1 q.2 : ℝ) *
      star (matT (Fin 2) (2, 0) q)) = _
  rw [hsub]
  simp only [erratum1Spec_prob_val]
  norm_num

private lemma erratum1Spec_matVecR (t : ℕ) :
    erratum1Spec.toModel.matVecR t =
      (4 : ℝ) • (1 : Matrix (Unit × Fin 4 × Fin 2) (Unit × Fin 4 × Fin 2) Tessarine) := by
  have hR := erratum1Spec.matVecR_eq_diagonal_of_isotropic (fun _ ↦ 1) (fun _ _ _ ↦ rfl) t
  rw [hR]
  have hfun : (fun p : Unit × Fin 4 × Fin 2 ↦ algebraMap ℝ Tessarine (4 * (1 : ℝ) ^ 2)) =
      fun _ ↦ algebraMap ℝ Tessarine 4 := by funext _; norm_num
  rw [hfun, matrix_diagonal_smul_tessarine]

/-- Sharpness counterexample for the `𝕋_2` Bernoulli probability pairing: on the 2D
packet-dropout model `M := erratum1Spec.toModel` over `P := canonicalMeasure erratum1Spec.prob`,
all `𝕋_2`-properness hypotheses on `(x(0), u, Φ̄, v, (u, v))` hold together with strictly positive
probabilities satisfying `p_r = p_η = 1/10` and `p_{η'} = p_{η''} = 2/10`; nevertheless:
1. `Π̄_2^{γ⃗}(2)` has nonzero `(0, 2)` off-block entry `-1/20 ≠ 0`, so `Π̄_2^{γ⃗}(2) ≠ Π_2 * Δ_2`
   for every matrix `Π_2` (and in particular for `literalMatPiK2 M 2`);
2. the available observation process `y(t)` fails to be `𝕋_2`-proper (and `(x, y)` fails to be
   jointly `𝕋_2`-proper). -/
theorem erratum1_prop1_T2_literal_pairing_counterexample :
    let P := canonicalMeasure erratum1Spec.prob
    let M := erratum1Spec.toModel
    IsT2Proper P (fun _ : Unit ↦ M.x0) ∧
    IsT2Proper P M.u ∧
    (∀ t, M.F t 2 = 0 ∧ M.F t 3 = 0) ∧
    (∀ r, IsT2Proper P (M.v r)) ∧
    (∀ r, IsCrossT2Proper P M.u (M.v r)) ∧
    (∀ r t j, M.prob r t 0 j = M.prob r t 1 j ∧ M.prob r t 2 j = M.prob r t 3 j) ∧
    (∀ r t μ j, 0 < (M.prob r t μ j : ℝ)) ∧
    M.matBarPiK 2 (by decide) 2 ((), 0, 0) ((), 2, 0) ≠ 0 ∧
    (∀ Pi2 : Matrix (Unit × Fin 2 × Fin 2) (Unit × Fin 2 × Fin 2) Tessarine,
      M.matBarPiK 2 (by decide) 2 ≠ Pi2 * matDeltaK 2 (by decide) Unit (Fin 2)) ∧
    M.matBarPiK 2 (by decide) 2 ≠ literalMatPiK2 M 2 * matDeltaK 2 (by decide) Unit (Fin 2) ∧
    ¬ IsT2Proper P (M.availObs ()) ∧
    ¬ IsJointlyT2Proper P M.state (M.availObs ()) := by
  dsimp only
  obtain ⟨hx0, hu, hv, huv⟩ := erratum1Spec.proper_T2_of_sq_sub_eq
    (fun _ ↦ by simp [erratum1Spec]) (fun _ ↦ by simp [erratum1Spec])
    (fun _ _ ↦ by simp [erratum1Spec])
  have hF : ∀ t, erratum1Spec.toModel.F t 2 = 0 ∧ erratum1Spec.toModel.F t 3 = 0 :=
    fun _ ↦ by simp [erratum1Spec]
  have hpair : ∀ r t j, erratum1Spec.toModel.prob r t 0 j = erratum1Spec.toModel.prob r t 1 j ∧
      erratum1Spec.toModel.prob r t 2 j = erratum1Spec.toModel.prob r t 3 j :=
    fun _ _ _ ↦ by simp [erratum1Spec]
  have hpos : ∀ r t μ j, 0 < (erratum1Spec.toModel.prob r t μ j : ℝ) := by
    intro r t μ j
    rw [CanonicalSensorSpec.toModel_prob, erratum1Spec_prob_val]
    split_ifs <;> norm_num
  have hentry_ne : erratum1Spec.toModel.matBarPiK 2 (by decide) 2 ((), 0, 0) ((), 2, 0) ≠ 0 := by
    rw [erratum1Spec_matBarPiK_two_entry]
    exact algebraMap_tessarine_ne_zero (by norm_num)
  have hno_factor : ∀ Pi2 : Matrix (Unit × Fin 2 × Fin 2) (Unit × Fin 2 × Fin 2) Tessarine,
      erratum1Spec.toModel.matBarPiK 2 (by decide) 2 ≠
        Pi2 * matDeltaK 2 (by decide) Unit (Fin 2) := by
    intro Pi2 heq
    have h0 := congrArg (fun A ↦ A ((), 0, 0) ((), 2, 0)) heq
    have hrhs : (Pi2 * matDeltaK 2 (by decide) Unit (Fin 2)) ((), 0, 0) ((), 2, 0) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : Fin.castLE (by decide : 2 ≤ 4) a ≠ (2 : Fin 4) := by
        intro h
        have hv : a.val = 2 := by simpa using congrArg Fin.val h
        omega
      simp [matDeltaK_apply, projBlock_apply, hne]
    rw [hrhs] at h0
    exact hentry_ne h0
  have hnotT2 : ¬ IsT2Proper (canonicalMeasure erratum1Spec.prob)
      (erratum1Spec.toModel.availObs ()) := by
    intro hT2
    have hbd := (isT2Proper_iff_augVec_blockDiag (erratum1Spec.toModel.availObs_L2 ())).1
      hT2 2 1 0 2 0 0 (by decide)
    have hcorr := pseudoCorr_vecY_two_one_of_state_zero
      erratum1Spec.toModel erratum1Spec_state_zero
    rw [erratum1Spec_matVecR 1, Matrix.mul_smul, Matrix.mul_one] at hcorr
    have hent := congrArg (fun A ↦ A ((), 0, 0) ((), 2, 0)) hcorr
    rw [Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply_ne (by decide : (((), (0 : Fin 4), (0 : Fin 2)) : Unit × Fin 4 × Fin 2) ≠
        ((), (2 : Fin 4), (0 : Fin 2))),
      zero_sub, erratum1Spec_matBarPiFull_entry 2, smul_neg, Algebra.algebraMap_eq_smul_one,
      smul_smul, ← neg_smul, ← Algebra.algebraMap_eq_smul_one] at hent
    have hval : pseudoCorr (canonicalMeasure erratum1Spec.prob)
        (fun ω ↦ augVec (erratum1Spec.toModel.availObs () 2 ω))
        (fun ω ↦ augVec (erratum1Spec.toModel.availObs () 1 ω)) (0, 0) (2, 0) =
        algebraMap ℝ Tessarine ((1 : ℝ) / 5) := by
      have hnum : -((4 : ℝ) * (-(1 : ℝ) / 20)) = 1 / 5 := by norm_num
      rw [hnum] at hent
      rw [← pseudoCorr_vecY_eq_availObs erratum1Spec.toModel () () 2 1 (0, 0) (2, 0)]
      exact hent
    rw [hval] at hbd
    exact algebraMap_tessarine_ne_zero (by norm_num) hbd
  exact ⟨hx0, hu, hF, hv, huv, hpair, hpos, hentry_ne, hno_factor,
    hno_factor (literalMatPiK2 erratum1Spec.toModel 2), hnotT2, fun hJ ↦ hnotT2 hJ.2.1⟩

end Erratum1LiteralT2Pairing

section Erratum2SingularCovarianceNecessity

/-- Idempotent tessarine zero divisor `e_+ = (1 + η') / 2`. -/
private noncomputable def ePlus : Tessarine :=
  (2 : ℝ)⁻¹ • (1 + etaPrime)

private lemma ePlus_mul_tEta_mkTessarine_symm (a b : ℝ) :
    ePlus * tEta (mkTessarine a b a b) = 0 := by
  have h1 : etaPrime * eta = etaDoublePrime := by rw [mul_comm, eta_mul_etaPrime]
  rw [ePlus, tEta_mkTessarine]
  have hmul : (1 + etaPrime) * mkTessarine a b (-a) (-b) = 0 := by
    simp only [mkTessarine_def, add_mul, mul_add, one_mul, mul_one, mul_smul_comm, neg_smul,
      mul_neg, etaPrime_mul_etaPrime, etaPrime_mul_etaDoublePrime, h1]
    module
  rw [smul_mul_assoc, hmul, smul_zero]

private lemma rePart_ePlus : rePart ePlus = (2 : ℝ)⁻¹ := by
  have hdef : ePlus = mkTessarine ((2 : ℝ)⁻¹) 0 ((2 : ℝ)⁻¹) 0 := by
    simp [ePlus, mkTessarine_def, smul_add]
  rw [hdef, rePart_mkTessarine]

/-- Canonical 2D sensor specification witnessing singular-covariance non-necessity of
block-diagonal `Φ̄(0)`: `x(0)` is `𝕋_1`-proper with nonzero covariance supported on the
zero-divisor ideal `e_+ 𝕋` (`cX0 _ = ![1/2, 1/2, 0, 0]`), `u = 0`, and `F_3(0) = e_+ I_2 ≠ 0`
annihilates `x^η(0)` pointwise, making `x(t) = 0` for all `t ≥ 1`. -/
noncomputable def erratum2Spec : CanonicalSensorSpec Unit (Fin 2) where
  F := fun t c ↦ if t = 0 ∧ c = 2 then ePlus • (1 : Matrix (Fin 2) (Fin 2) Tessarine) else 0
  cX0 := fun _ μ ↦ if μ.val < 2 then (2 : ℝ)⁻¹ else 0
  cU0 := fun _ _ ↦ 0
  cV := fun _ _ _ ↦ 1 / Real.sqrt 2
  alpha := fun _ ↦ 0
  prob := fun _ _ _ _ ↦ ⟨(2 : ℝ)⁻¹, by constructor <;> norm_num⟩

private lemma erratum2Spec_state_succ_zero (t : ℕ) (ω : CoinIdx Unit (Fin 2) → ℝ) :
    erratum2Spec.toModel.state (t + 1) ω = 0 := by
  have hu0 : ∀ s ω', erratum2Spec.toModel.u s ω' = 0 := fun s ω' ↦ by
    funext i
    simp [CanonicalSensorSpec.uVec_apply, CanonicalSensorSpec.u0Vec_apply, erratum2Spec,
      mixTessarine_zero]
  cases t with
  | zero =>
    funext i
    change (∑ c : Fin 4, (erratum2Spec.toModel.F 0 c *ᵥ
        fun j ↦ conjAt c (erratum2Spec.toModel.x0 ω j)) i) + erratum2Spec.toModel.u 0 ω i = 0
    rw [hu0 0 ω, Pi.zero_apply, add_zero, Finset.sum_eq_single (2 : Fin 4)]
    · have hF2 : erratum2Spec.toModel.F 0 2 = ePlus • (1 : Matrix (Fin 2) (Fin 2) Tessarine) := by
        simp [erratum2Spec]
      rw [hF2, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, conjAt_two,
        CanonicalSensorSpec.toModel_x0, CanonicalSensorSpec.x0Vec_apply, mixTessarine_def]
      simp only [erratum2Spec, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, add_zero,
        sub_zero, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
        show ¬ ((2 : ℕ) < 2) by decide, show ¬ ((3 : Fin 4).val < 2) by decide, ↓reduceIte]
      exact ePlus_mul_tEta_mkTessarine_symm _ _
    · intro c _ hc
      have hFc : erratum2Spec.toModel.F 0 c = 0 := by simp [erratum2Spec, hc]
      simp [hFc]
    · intro h2; exact False.elim (h2 (Finset.mem_univ (2 : Fin 4)))
  | succ s =>
    funext i
    change (∑ c : Fin 4, (erratum2Spec.toModel.F (s + 1) c *ᵥ
        fun j ↦ conjAt c (erratum2Spec.toModel.state (s + 1) ω j)) i) +
      erratum2Spec.toModel.u (s + 1) ω i = 0
    have hF : ∀ c : Fin 4, erratum2Spec.toModel.F (s + 1) c = 0 := fun c ↦ by simp [erratum2Spec]
    simp [hF, hu0]

private lemma erratum2Spec_gammaBarX_zero_ne_zero :
    erratum2Spec.toModel.gammaBarX 0 ≠ 0 := by
  have : CompleteSpace Tessarine := complete_tessarine_sharp
  intro h0
  have hent := congrArg (fun A ↦ rePart (A (0, 0) (0, 0))) h0
  simp only [Matrix.zero_apply, map_zero] at hent
  have hre : rePart (erratum2Spec.toModel.gammaBarX 0 (0, 0) (0, 0)) = 1 := by
    have hL2 : IsL2 (canonicalMeasure erratum2Spec.prob) erratum2Spec.x0Vec := by
      simpa using erratum2Spec.toModel.x0_L2
    change rePart (∫ ω, erratum2Spec.toModel.x0 ω 0 * star (erratum2Spec.toModel.x0 ω 0)
        ∂(canonicalMeasure erratum2Spec.prob)) = 1
    rw [CanonicalSensorSpec.toModel_x0]
    have hcomm := rePartCLMSharp.integral_comp_comm
      (integrable_mul_star_of_memLp (hL2 0) (hL2 0))
    change rePartCLMSharp (∫ ω, erratum2Spec.x0Vec ω 0 * star (erratum2Spec.x0Vec ω 0)
        ∂(canonicalMeasure erratum2Spec.prob)) = 1
    rw [← hcomm]
    have hpt : (fun ω ↦ rePartCLMSharp (erratum2Spec.x0Vec ω 0 * star (erratum2Spec.x0Vec ω 0))) =
        fun ω ↦ ∑ μ : Fin 4,
          realVec (erratum2Spec.x0Vec ω) (μ, 0) * realVec (erratum2Spec.x0Vec ω) (μ, 0) := by
      funext ω
      change rePart (erratum2Spec.x0Vec ω 0 * star (erratum2Spec.x0Vec ω 0)) = _
      rw [rePart_mul_star_eq_norm_sq, norm_sq_tessarine]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      simp [realVec_apply, sq]
    rw [hpt, integral_finset_sum_sharp Finset.univ
      (fun μ ω ↦ realVec (erratum2Spec.x0Vec ω) (μ, 0) * realVec (erratum2Spec.x0Vec ω) (μ, 0))
      (fun μ _ ↦ (hL2.realVec (μ, 0)).integrable_mul (hL2.realVec (μ, 0)))]
    have hterm : ∀ μ : Fin 4,
        ∫ ω, realVec (erratum2Spec.x0Vec ω) (μ, 0) * realVec (erratum2Spec.x0Vec ω) (μ, 0)
          ∂(canonicalMeasure erratum2Spec.prob) = (4 : ℝ)⁻¹ := fun μ ↦ by
      change realCorr (canonicalMeasure erratum2Spec.prob)
          (fun ω ↦ realVec (erratum2Spec.x0Vec ω)) (fun ω ↦ realVec (erratum2Spec.x0Vec ω))
          (μ, 0) (μ, 0) = (4 : ℝ)⁻¹
      rw [erratum2Spec.realCorr_x0Vec μ μ 0 0]
      fin_cases μ <;> simp [erratum2Spec] <;> norm_num
    simp_rw [hterm]
    norm_num
  rw [hre] at hent
  norm_num at hent

/-- Sharpness counterexample for state-properness necessity on singular covariances: on the 2D
packet-dropout model `M := erratum2Spec.toModel` over `P := canonicalMeasure erratum2Spec.prob`,
`x(0)` and `u` are `𝕋_1`-proper, the initial covariance `Γ_{x̄}(0, 0)` is nonzero (supported on
the tessarine zero-divisor ideal `e_+ 𝕋`), and the state process `x(t)` is both `𝕋_1`-proper and
`𝕋_2`-proper for all `t`, yet `F_3(0) = e_+ I_2 ≠ 0`, so `Φ̄(0)` is neither `𝕋_1`-block-diagonal
nor `𝕋_2`-block-diagonal. -/
theorem erratum2_prop1_singular_cov_necessity_counterexample :
    let P := canonicalMeasure erratum2Spec.prob
    let M := erratum2Spec.toModel
    IsT1Proper P (fun _ : Unit ↦ M.x0) ∧
    IsT1Proper P M.u ∧
    IsT1Proper P M.state ∧
    IsT2Proper P M.state ∧
    M.gammaBarX 0 ≠ 0 ∧
    M.F 0 2 ≠ 0 ∧
    ¬ IsBlockDiagT1 (barPhi (M.F 0)) ∧
    ¬ IsBlockDiagT2 (barPhi (M.F 0)) := by
  dsimp only
  obtain ⟨hx0, hu, _, _⟩ := erratum2Spec.proper_T1_of_eq
    (fun _ ↦ by simp [erratum2Spec]) (fun _ ↦ by simp [erratum2Spec])
    (fun _ _ ↦ by simp [erratum2Spec])
  have hx_T1 : IsT1Proper (canonicalMeasure erratum2Spec.prob) erratum2Spec.toModel.state := by
    rw [isT1Proper_iff_augVec_blockDiag erratum2Spec.toModel.state_L2]
    intro t s a b i j hab
    cases t with
    | zero =>
      cases s with
      | zero =>
        exact (isT1Proper_iff_augVec_blockDiag (fun _ : Unit ↦ erratum2Spec.toModel.x0_L2)).1
          hx0 () () a b i j hab
      | succ s' =>
        have hst : (fun ω ↦ augVec (erratum2Spec.toModel.state (s' + 1) ω)) =
            fun _ _ ↦ (0 : Tessarine) := by
          funext ω ⟨c, l⟩
          simp [augVec_apply, erratum2Spec_state_succ_zero]
        rw [hst, pseudoCorr_zero_right, Matrix.zero_apply]
    | succ t' =>
      have hst : (fun ω ↦ augVec (erratum2Spec.toModel.state (t' + 1) ω)) =
          fun _ _ ↦ (0 : Tessarine) := by
        funext ω ⟨c, l⟩
        simp [augVec_apply, erratum2Spec_state_succ_zero]
      rw [hst, pseudoCorr_zero_left, Matrix.zero_apply]
  have hF2_ne : erratum2Spec.toModel.F 0 2 ≠ 0 := by
    intro h0
    have hre := congrArg (fun A : Matrix (Fin 2) (Fin 2) Tessarine ↦ rePart (A 0 0)) h0
    have hlhs : rePart (erratum2Spec.toModel.F 0 2 0 0) = (2 : ℝ)⁻¹ := by
      simp [erratum2Spec, rePart_ePlus]
    rw [hlhs, Matrix.zero_apply, map_zero] at hre
    norm_num at hre
  have hnotBD1 : ¬ IsBlockDiagT1 (barPhi (erratum2Spec.toModel.F 0)) := fun h ↦
    hF2_ne ((isBlockDiagT1_barPhi_iff (erratum2Spec.toModel.F 0)).1 h).2.1
  have hnotBD2 : ¬ IsBlockDiagT2 (barPhi (erratum2Spec.toModel.F 0)) := fun h ↦
    hF2_ne ((isBlockDiagT2_barPhi_iff (erratum2Spec.toModel.F 0)).1 h).1
  exact ⟨hx0, hu, hx_T1, hx_T1.toT2, erratum2Spec_gammaBarX_zero_ne_zero, hF2_ne,
    hnotBD1, hnotBD2⟩

end Erratum2SingularCovarianceNecessity

section Erratum3Theorem1BoundaryAndGain

/-- Unsplit innovation pseudo-covariance expression evaluated at `t = 1` for `k = 1`, without
separating the `y^{(i)}(1) = z^{(i)}(1)` initial condition. -/
noncomputable def literalOmega1 {Ω R ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (M : TessarinePacketDropoutModel P R ι) :
    Matrix (R × Fin 1 × ι) (R × Fin 1 × ι) Tessarine :=
  M.matOmegaTerm1 1 (by decide) 1 +
    M.matOmegaTerm2 1 (by decide) 1 +
    M.matPiK1 1 * matCk 1 R ι * M.matPKPred 1 (by decide) M.matPiK1 1 *
      (matCk 1 R ι)ᵀ * M.matPiK1 1

/-- Unfolding lemma for `literalOmega1`. -/
theorem literalOmega1_def {Ω R ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (M : TessarinePacketDropoutModel P R ι) :
    literalOmega1 M =
      M.matOmegaTerm1 1 (by decide) 1 +
        M.matOmegaTerm2 1 (by decide) 1 +
        M.matPiK1 1 * matCk 1 R ι * M.matPKPred 1 (by decide) M.matPiK1 1 *
          (matCk 1 R ι)ᵀ * M.matPiK1 1 := by
  unfold literalOmega1; rfl

/-- Unsplit lag-1 cross-covariance expression `Φ̄(1) Γ_{x̄ y⃗}(1, 1) + S⃗(1) Π̄^{γ⃗}(1)` at
`t = 2`, without separating the `y^{(i)}(1) = z^{(i)}(1)` initial condition. -/
noncomputable def literalGammaBarXYPrev2 {Ω R ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (M : TessarinePacketDropoutModel P R ι) :
    Matrix (Fin 4 × ι) (R × Fin 4 × ι) Tessarine :=
  barPhi (M.F 1) * M.gammaBarXY 1 + M.matVecS 1 * M.matBarPiFull 1

/-- Unfolding lemma for `literalGammaBarXYPrev2`. -/
theorem literalGammaBarXYPrev2_def {Ω R ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (M : TessarinePacketDropoutModel P R ι) :
    literalGammaBarXYPrev2 M =
      barPhi (M.F 1) * M.gammaBarXY 1 + M.matVecS 1 * M.matBarPiFull 1 := by
  unfold literalGammaBarXYPrev2; rfl

/-- Unsplit one-step predictor at `t = 2` (`k = 1`) using the gain
`H_1^{\mathrm{lit}}(1) = S_1(1) Π_1(1) Ω_1(1)⁻¹`. -/
noncomputable def literalHatX1Pred2 {Ω R ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (M : TessarinePacketDropoutModel P R ι) (ω : Ω) : Fin 1 × ι → Tessarine :=
  M.matPhiK 1 (by decide) 1 *ᵥ M.hatXKFil 1 (by decide) M.matPiK1 1 ω +
    (M.matSK 1 (by decide) 1 * M.matPiK1 1 * (M.matOmegaK 1 (by decide) M.matPiK1 1)⁻¹) *ᵥ
      M.innovK 1 (by decide) M.matPiK1 1 ω

/-- Unfolding lemma for `literalHatX1Pred2`. -/
theorem literalHatX1Pred2_def {Ω R ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (M : TessarinePacketDropoutModel P R ι) :
    literalHatX1Pred2 M = fun ω ↦
      M.matPhiK 1 (by decide) 1 *ᵥ M.hatXKFil 1 (by decide) M.matPiK1 1 ω +
        (M.matSK 1 (by decide) 1 * M.matPiK1 1 * (M.matOmegaK 1 (by decide) M.matPiK1 1)⁻¹) *ᵥ
          M.innovK 1 (by decide) M.matPiK1 1 ω := by
  unfold literalHatX1Pred2; rfl

/-- Pointwise evaluation of `literalHatX1Pred2`. -/
@[simp]
theorem literalHatX1Pred2_apply {Ω R ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (M : TessarinePacketDropoutModel P R ι) (ω : Ω) :
    literalHatX1Pred2 M ω =
      M.matPhiK 1 (by decide) 1 *ᵥ M.hatXKFil 1 (by decide) M.matPiK1 1 ω +
        (M.matSK 1 (by decide) 1 * M.matPiK1 1 * (M.matOmegaK 1 (by decide) M.matPiK1 1)⁻¹) *ᵥ
          M.innovK 1 (by decide) M.matPiK1 1 ω := by
  rw [literalHatX1Pred2_def]

/-- Canonical 2D sensor specification witnessing the necessity of the `t = 1` boundary branch
when `p(1) < 1`: `𝕋_1`-proper isotropic initial state `x(0)` (`Γ_{x̄}(0, 0) = 4 I`), `F = 0`,
correlated state/sensor noise `u(t) = v(t)` (`cU0 = 0`, `alpha = 1`, `Q̄(t) = R⃗(t) = 4 I`,
`S⃗(t) = 4 𝒞ᵀ`), and uniform Bernoulli reception probability `p = 1/2 < 1`. -/
noncomputable def erratum3Spec : CanonicalSensorSpec Unit (Fin 2) where
  F := fun _ _ ↦ 0
  cX0 := fun _ _ ↦ 1 / Real.sqrt 2
  cU0 := fun _ _ ↦ 0
  cV := fun _ _ _ ↦ 1 / Real.sqrt 2
  alpha := fun _ ↦ 1
  prob := fun _ _ _ _ ↦ ⟨(2 : ℝ)⁻¹, by constructor <;> norm_num⟩

private lemma erratum3Spec_u_eq_v (t : ℕ) :
    erratum3Spec.toModel.u t = erratum3Spec.toModel.v () t := by
  funext ω i
  simp [CanonicalSensorSpec.uVec_apply, CanonicalSensorSpec.u0Vec_apply, erratum3Spec,
    mixTessarine_zero]

private lemma erratum3Spec_matVecR (t : ℕ) :
    erratum3Spec.toModel.matVecR t =
      (4 : ℝ) • (1 : Matrix (Unit × Fin 4 × Fin 2) (Unit × Fin 4 × Fin 2) Tessarine) := by
  have hR := erratum3Spec.matVecR_eq_diagonal_of_isotropic (fun _ ↦ 1) (fun _ _ _ ↦ rfl) t
  rw [hR]
  have hfun : (fun p : Unit × Fin 4 × Fin 2 ↦ algebraMap ℝ Tessarine (4 * (1 : ℝ) ^ 2)) =
      fun _ ↦ algebraMap ℝ Tessarine 4 := by funext _; norm_num
  rw [hfun, matrix_diagonal_smul_tessarine]

private lemma erratum3Spec_pseudoCorr_v (t : ℕ) :
    pseudoCorr (canonicalMeasure erratum3Spec.prob)
      (fun ω ↦ augVec (erratum3Spec.vVec () t ω)) (fun ω ↦ augVec (erratum3Spec.vVec () t ω)) =
      (4 : ℝ) • (1 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) Tessarine) := by
  have hR := erratum3Spec_matVecR t
  refine Matrix.ext fun p q ↦ ?_
  have hrel : pseudoCorr (canonicalMeasure erratum3Spec.prob)
      (fun ω ↦ augVec (erratum3Spec.vVec () t ω))
      (fun ω ↦ augVec (erratum3Spec.vVec () t ω)) p q =
      erratum3Spec.toModel.matVecR t ((), p) ((), q) := by
    change _ = pseudoCorr (canonicalMeasure erratum3Spec.prob)
      (fun ω ↦ augVec (erratum3Spec.toModel.v () t ω))
      (fun ω ↦ augVec (erratum3Spec.toModel.v () t ω)) p q
    rw [CanonicalSensorSpec.toModel_v]
  rw [hrel, hR]
  by_cases h : p = q
  · subst h; simp
  · have hne : (((), p) : Unit × Fin 4 × Fin 2) ≠ ((), q) := fun he ↦ h (Prod.ext_iff.mp he).2
    simp [Matrix.one_apply_ne h, Matrix.one_apply_ne hne]

private lemma erratum3Spec_matBarQ (t : ℕ) :
    erratum3Spec.toModel.matBarQ t =
      (4 : ℝ) • (1 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) Tessarine) := by
  change pseudoCorr (canonicalMeasure erratum3Spec.prob)
      (fun ω ↦ augVec (erratum3Spec.toModel.u t ω))
      (fun ω ↦ augVec (erratum3Spec.toModel.u t ω)) = _
  rw [erratum3Spec_u_eq_v t, CanonicalSensorSpec.toModel_v]
  exact erratum3Spec_pseudoCorr_v t

private lemma erratum3Spec_gammaBarX_zero :
    erratum3Spec.toModel.gammaBarX 0 =
      (4 : ℝ) • (1 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) Tessarine) := by
  change pseudoCorr (canonicalMeasure erratum3Spec.prob)
    (fun ω ↦ augVec (erratum3Spec.toModel.x0 ω)) (fun ω ↦ augVec (erratum3Spec.toModel.x0 ω)) = _
  refine pseudoCorr_augVec_of_realCorr_eq_id erratum3Spec.toModel.x0_L2 ?_
  refine Matrix.ext fun ⟨μ, i⟩ ⟨ν, j⟩ ↦ ?_
  rw [CanonicalSensorSpec.toModel_x0, erratum3Spec.realCorr_x0Vec μ ν i j]
  have hsum : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsub : (1 / Real.sqrt 2) ^ 2 - (1 / Real.sqrt 2) ^ 2 = (0 : ℝ) := sub_self _
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, erratum3Spec, hsum, hsub]
    fin_cases μ <;> fin_cases ν <;> simp
  · simp [hij, Matrix.one_apply_ne (show (μ, i) ≠ (ν, j) from fun h ↦ hij (Prod.ext_iff.mp h).2)]

private lemma erratum3Spec_barPhi_zero (t : ℕ) : barPhi (erratum3Spec.toModel.F t) = 0 := by
  rw [CanonicalSensorSpec.toModel_F]
  refine Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_
  change conjAt a ((0 : Matrix (Fin 2) (Fin 2) Tessarine) i j) = 0
  simp

private lemma erratum3Spec_gammaBarX_one :
    erratum3Spec.toModel.gammaBarX 1 =
      (4 : ℝ) • (1 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) Tessarine) := by
  rw [erratum3Spec.toModel.gammaBarX_succ 0, erratum3Spec_barPhi_zero 0, Matrix.zero_mul,
    Matrix.zero_mul, zero_add, erratum3Spec_matBarQ 0]

private lemma erratum3Spec_matVecS (t : ℕ) :
    erratum3Spec.toModel.matVecS t = (4 : ℝ) • (matC Unit (Fin 2))ᵀ := by
  refine Matrix.ext fun ⟨a, i⟩ ⟨u, b, j⟩ ↦ ?_
  have hu : u = () := Subsingleton.elim u ()
  subst hu
  rw [erratum3Spec.matVecS_apply t a b () i j, erratum3Spec_pseudoCorr_v t]
  change algebraMap ℝ Tessarine (1 : ℝ) * (((4 : ℝ) • (1 : Matrix (Fin 4 × Fin 2)
      (Fin 4 × Fin 2) Tessarine)) (a, i) (b, j)) = _
  rw [map_one, one_mul, Matrix.smul_apply, Matrix.smul_apply, Matrix.transpose_apply, matC_apply]
  by_cases h : (a, i) = (b, j)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
  · simp [Matrix.one_apply_ne h, Ne.symm h]

private lemma erratum3Spec_matBarPiFull (t : ℕ) :
    erratum3Spec.toModel.matBarPiFull t =
      (2 : ℝ)⁻¹ • (1 : Matrix (Unit × Fin 4 × Fin 2) (Unit × Fin 4 × Fin 2) Tessarine) := by
  change matUpsilon Unit (Fin 2) *
      Matrix.diagonal (fun p : Unit × Fin 4 × Fin 2 ↦
        algebraMap ℝ Tessarine (erratum3Spec.toModel.prob p.1 t p.2.1 p.2.2 : ℝ)) *
      (matUpsilon Unit (Fin 2))ᴴ = _
  have hdiag : Matrix.diagonal (fun p : Unit × Fin 4 × Fin 2 ↦
      algebraMap ℝ Tessarine (erratum3Spec.toModel.prob p.1 t p.2.1 p.2.2 : ℝ)) =
      (2 : ℝ)⁻¹ • (1 : Matrix (Unit × Fin 4 × Fin 2) (Unit × Fin 4 × Fin 2) Tessarine) := by
    have hfun : (fun p : Unit × Fin 4 × Fin 2 ↦
        algebraMap ℝ Tessarine (erratum3Spec.toModel.prob p.1 t p.2.1 p.2.2 : ℝ)) =
        fun _ ↦ algebraMap ℝ Tessarine ((2 : ℝ)⁻¹) := by
      funext _; simp [erratum3Spec]
    rw [hfun, matrix_diagonal_smul_tessarine]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, matUpsilon_mul_conjTranspose]

private lemma erratum3Spec_matPiK1 (t : ℕ) :
    erratum3Spec.toModel.matPiK1 t =
      (2 : ℝ)⁻¹ • (1 : Matrix (Unit × Fin 1 × Fin 2) (Unit × Fin 1 × Fin 2) Tessarine) := by
  refine Matrix.ext fun ⟨u₁, a₁, i₁⟩ ⟨u₂, a₂, i₂⟩ ↦ ?_
  have hu1 : u₁ = () := Subsingleton.elim u₁ ()
  have hu2 : u₂ = () := Subsingleton.elim u₂ ()
  have ha1 : a₁ = 0 := Subsingleton.elim a₁ 0
  have ha2 : a₂ = 0 := Subsingleton.elim a₂ 0
  subst hu1; subst hu2; subst ha1; subst ha2
  change (Matrix.diagonal fun q : Fin 1 × Fin 2 ↦
      algebraMap ℝ Tessarine (erratum3Spec.toModel.prob () t 0 q.2 : ℝ)) (0, i₁) (0, i₂) = _
  rw [Matrix.smul_apply]
  by_cases hi : i₁ = i₂
  · subst hi; simp [erratum3Spec, Algebra.algebraMap_eq_smul_one]
  · have hne1 : ((0 : Fin 1), i₁) ≠ (0, i₂) := fun h ↦ hi (Prod.ext_iff.mp h).2
    have hne2 : (((), (0 : Fin 1), i₁) : Unit × Fin 1 × Fin 2) ≠ ((), 0, i₂) :=
      fun h ↦ hi (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
    simp [Matrix.diagonal_apply_ne _ hne1, Matrix.one_apply_ne hne2]

private lemma erratum3Spec_matDK1 :
    erratum3Spec.toModel.matDK1 1 (by decide) =
      (4 : ℝ) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) Tessarine) := by
  change projBlock 1 (by decide) (Fin 2) * erratum3Spec.toModel.gammaBarX 1 *
      (projBlock 1 (by decide) (Fin 2))ᵀ = _
  rw [erratum3Spec_gammaBarX_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    projBlock_mul_transpose]

private lemma erratum3Spec_matRK_one :
    erratum3Spec.toModel.matRK 1 (by decide) 1 =
      (4 : ℝ) • (1 : Matrix (Unit × Fin 1 × Fin 2) (Unit × Fin 1 × Fin 2) Tessarine) := by
  have hRK : erratum3Spec.toModel.matRK 1 (by decide) 1 =
      matDeltaK 1 (by decide) Unit (Fin 2) * erratum3Spec.toModel.matVecR 1 *
        (matDeltaK 1 (by decide) Unit (Fin 2))ᴴ := by
    change pseudoCorr (canonicalMeasure erratum3Spec.prob)
        (fun ω ↦ matDeltaK 1 (by decide) Unit (Fin 2) *ᵥ erratum3Spec.toModel.vecV 1 ω)
        (fun ω ↦ matDeltaK 1 (by decide) Unit (Fin 2) *ᵥ erratum3Spec.toModel.vecV 1 ω) = _
    rw [pseudoCorr_mulVec_left _ (erratum3Spec.toModel.vecV_L2 1)
        ((erratum3Spec.toModel.vecV_L2 1).mulVec _),
      pseudoCorr_mulVec_right _ (erratum3Spec.toModel.vecV_L2 1) (erratum3Spec.toModel.vecV_L2 1),
      Matrix.mul_assoc]
    rfl
  rw [hRK, erratum3Spec_matVecR 1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    matDeltaK_mul_conjTranspose_local]

private lemma erratum3Spec_matSK_one :
    erratum3Spec.toModel.matSK 1 (by decide) 1 = (4 : ℝ) • (matCk 1 Unit (Fin 2))ᵀ := by
  have hSK : erratum3Spec.toModel.matSK 1 (by decide) 1 =
      projBlock 1 (by decide) (Fin 2) * erratum3Spec.toModel.matVecS 1 *
        (matDeltaK 1 (by decide) Unit (Fin 2))ᴴ := by
    change pseudoCorr (canonicalMeasure erratum3Spec.prob)
        (fun ω ↦ projBlock 1 (by decide) (Fin 2) *ᵥ augVec (erratum3Spec.toModel.u 1 ω))
        (fun ω ↦ matDeltaK 1 (by decide) Unit (Fin 2) *ᵥ erratum3Spec.toModel.vecV 1 ω) = _
    rw [pseudoCorr_mulVec_left _ (erratum3Spec.toModel.u_L2 1).augVec
        ((erratum3Spec.toModel.vecV_L2 1).mulVec _),
      pseudoCorr_mulVec_right _ (erratum3Spec.toModel.u_L2 1).augVec
        (erratum3Spec.toModel.vecV_L2 1),
      Matrix.mul_assoc]
    rfl
  have hP : projBlock 1 (by decide) (Fin 2) * (matC Unit (Fin 2))ᵀ *
      (matDeltaK 1 (by decide) Unit (Fin 2))ᴴ = (matCk 1 Unit (Fin 2))ᵀ := by
    have hT := congrArg Matrix.conjTranspose (matDeltaK_mul_matC 1 (by decide) (R := Unit)
      (ι := Fin 2))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, matC_conjTranspose_local,
      matCk_conjTranspose_local] at hT
    have hPB : (projBlock 1 (by decide) (Fin 2))ᴴ = (projBlock 1 (by decide) (Fin 2))ᵀ := by
      refine Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_
      simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, projBlock_apply]
      split_ifs <;> simp
    rw [hPB] at hT
    calc
      projBlock 1 (by decide) (Fin 2) * (matC Unit (Fin 2))ᵀ *
          (matDeltaK 1 (by decide) Unit (Fin 2))ᴴ
        = projBlock 1 (by decide) (Fin 2) *
            ((matC Unit (Fin 2))ᵀ * (matDeltaK 1 (by decide) Unit (Fin 2))ᴴ) := by
          rw [Matrix.mul_assoc]
      _ = projBlock 1 (by decide) (Fin 2) *
            ((projBlock 1 (by decide) (Fin 2))ᵀ * (matCk 1 Unit (Fin 2))ᵀ) := by
          rw [hT]
      _ = (projBlock 1 (by decide) (Fin 2) * (projBlock 1 (by decide) (Fin 2))ᵀ) *
            (matCk 1 Unit (Fin 2))ᵀ := by
          rw [← Matrix.mul_assoc]
      _ = (matCk 1 Unit (Fin 2))ᵀ := by
          rw [projBlock_mul_transpose, Matrix.one_mul]
  rw [hSK, erratum3Spec_matVecS 1, Matrix.mul_smul, Matrix.smul_mul, hP]

private lemma erratum3Spec_matOmegaK_one :
    erratum3Spec.toModel.matOmegaK 1 (by decide) erratum3Spec.toModel.matPiK1 1 =
      (8 : ℝ) • (1 : Matrix (Unit × Fin 1 × Fin 2) (Unit × Fin 1 × Fin 2) Tessarine) := by
  rw [TessarinePacketDropoutModel.matOmegaK_one, erratum3Spec_matDK1, erratum3Spec_matRK_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, matCk_mul_transpose_unit, ← add_smul]
  norm_num

private lemma upsilonH_matC_mul_matCT_upsilon :
    (matUpsilon Unit (Fin 2))ᴴ * matC Unit (Fin 2) * (matC Unit (Fin 2))ᵀ *
      matUpsilon Unit (Fin 2) = 1 := by
  calc
    (matUpsilon Unit (Fin 2))ᴴ * matC Unit (Fin 2) * (matC Unit (Fin 2))ᵀ *
        matUpsilon Unit (Fin 2)
      = (matUpsilon Unit (Fin 2))ᴴ * (matC Unit (Fin 2) * (matC Unit (Fin 2))ᵀ) *
          matUpsilon Unit (Fin 2) := by simp only [Matrix.mul_assoc]
    _ = (matUpsilon Unit (Fin 2))ᴴ * matUpsilon Unit (Fin 2) := by
        rw [matC_mul_transpose_unit, Matrix.mul_one]
    _ = 1 := matUpsilon_conjTranspose_mul

private lemma erratum3Spec_literalOmega1 :
    literalOmega1 erratum3Spec.toModel =
      (4 : ℝ) • (1 : Matrix (Unit × Fin 1 × Fin 2) (Unit × Fin 1 × Fin 2) Tessarine) := by
  let I4 : Matrix (Unit × Fin 4 × Fin 2) (Unit × Fin 4 × Fin 2) Tessarine := 1
  have hPsi1 : erratum3Spec.toModel.matPsi1 1 = (4 : ℝ) • I4 := by
    change (matUpsilon Unit (Fin 2))ᴴ * matC Unit (Fin 2) * erratum3Spec.toModel.gammaBarX 1 *
        (matC Unit (Fin 2))ᵀ * matUpsilon Unit (Fin 2) = _
    rw [erratum3Spec_gammaBarX_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_one, upsilonH_matC_mul_matCT_upsilon]
  have hgammaXYPrev1 :
      erratum3Spec.toModel.gammaBarXYPrev 1 = (4 : ℝ) • (matC Unit (Fin 2))ᵀ := by
    have hst1 : (fun ω ↦ augVec (erratum3Spec.toModel.state 1 ω)) =
        fun ω ↦ augVec (erratum3Spec.toModel.u 0 ω) := by
      funext ω
      rw [erratum3Spec.toModel.augVec_state_succ 0 ω, erratum3Spec_barPhi_zero 0,
        Matrix.zero_mulVec, zero_add]
    have hy0 : erratum3Spec.toModel.vecY 0 =
        fun ω ↦ matC Unit (Fin 2) *ᵥ augVec (erratum3Spec.toModel.x0 ω) +
          erratum3Spec.toModel.vecV 0 ω :=
      funext (erratum3Spec.toModel.vecZ_eq 0)
    have hux : pseudoCorr (canonicalMeasure erratum3Spec.prob)
        (fun ω ↦ augVec (erratum3Spec.toModel.u 0 ω))
        (fun ω ↦ augVec (erratum3Spec.toModel.x0 ω)) = 0 := by
      rw [← pseudoCorr_conjTranspose erratum3Spec.toModel.x0_L2.augVec
          (erratum3Spec.toModel.u_L2 0).augVec,
        erratum3Spec.toModel.x0_orth_u 0, Matrix.conjTranspose_zero]
    change pseudoCorr (canonicalMeasure erratum3Spec.prob)
      (fun ω ↦ augVec (erratum3Spec.toModel.state 1 ω)) (erratum3Spec.toModel.vecY 0) = _
    rw [hst1, hy0,
      pseudoCorr_add_right (erratum3Spec.toModel.u_L2 0).augVec
        (erratum3Spec.toModel.x0_L2.augVec.mulVec _) (erratum3Spec.toModel.vecV_L2 0),
      pseudoCorr_mulVec_right _ (erratum3Spec.toModel.u_L2 0).augVec
        erratum3Spec.toModel.x0_L2.augVec,
      hux, Matrix.zero_mul, zero_add]
    exact erratum3Spec_matVecS 0
  have hPsi2 : erratum3Spec.toModel.matPsi2 1 = (4 : ℝ) • I4 := by
    change (matUpsilon Unit (Fin 2))ᴴ * matC Unit (Fin 2) *
        erratum3Spec.toModel.gammaBarXYPrev 1 * matUpsilon Unit (Fin 2) = _
    rw [hgammaXYPrev1, Matrix.mul_smul, Matrix.smul_mul, upsilonH_matC_mul_matCT_upsilon]
  have hPsi2H : (erratum3Spec.toModel.matPsi2 1)ᴴ = (4 : ℝ) • I4 := by
    rw [hPsi2, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  have hPsi3 : erratum3Spec.toModel.matPsi3 1 = (8 : ℝ) • I4 := by
    have hy0 : erratum3Spec.toModel.gammaVecY 0 = (8 : ℝ) • I4 := by
      change pseudoCorr (canonicalMeasure erratum3Spec.prob)
        (erratum3Spec.toModel.vecZ 0) (erratum3Spec.toModel.vecZ 0) = _
      rw [erratum3Spec.toModel.pseudoCorr_vecZ_self 0, erratum3Spec_gammaBarX_zero,
        erratum3Spec_matVecR 0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        matC_mul_transpose_unit, ← add_smul]
      norm_num
    change (matUpsilon Unit (Fin 2))ᴴ * erratum3Spec.toModel.gammaVecY 0 *
        matUpsilon Unit (Fin 2) = _
    rw [hy0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, matUpsilon_conjTranspose_mul]
  have hT1 : erratum3Spec.toModel.matOmegaTerm1 1 (by decide) 1 =
      (1 : Matrix (Unit × Fin 1 × Fin 2) (Unit × Fin 1 × Fin 2) Tessarine) := by
    change matUpsilonK 1 (by decide) Unit (Fin 2) *
        ((realCov (canonicalMeasure erratum3Spec.prob)
          (erratum3Spec.toModel.vecGammaReal 1)).map (algebraMap ℝ Tessarine) ⊙
          (erratum3Spec.toModel.matPsi1 1 - erratum3Spec.toModel.matPsi2 1 -
            (erratum3Spec.toModel.matPsi2 1)ᴴ + erratum3Spec.toModel.matPsi3 1)) *
        (matUpsilonK 1 (by decide) Unit (Fin 2))ᴴ = _
    rw [hPsi2H, hPsi1, hPsi2, hPsi3]
    have hcomb : (4 : ℝ) • I4 - (4 : ℝ) • I4 - (4 : ℝ) • I4 + (8 : ℝ) • I4 = (4 : ℝ) • I4 := by
      rw [← sub_smul, ← sub_smul, ← add_smul]; norm_num
    rw [hcomb]
    have hhad : (realCov (canonicalMeasure erratum3Spec.prob)
        (erratum3Spec.toModel.vecGammaReal 1)).map (algebraMap ℝ Tessarine) ⊙ ((4 : ℝ) • I4) =
        I4 := by
      refine Matrix.ext fun p q ↦ ?_
      rw [Matrix.hadamard_apply, Matrix.map_apply,
        erratum3Spec.toModel.realCov_vecGammaReal 1 p q, Matrix.smul_apply]
      by_cases h : p = q
      · subst h
        simp only [↓reduceIte, I4, Matrix.one_apply_eq, CanonicalSensorSpec.toModel_prob]
        change algebraMap ℝ Tessarine ((2 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹)) *
            ((4 : ℝ) • (1 : Tessarine)) = 1
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm, mul_one]
        norm_num
      · simp [h, I4, Matrix.one_apply_ne h]
    rw [hhad, Matrix.mul_one, matUpsilonK_mul_conjTranspose_local]
  have hT2 : erratum3Spec.toModel.matOmegaTerm2 1 (by decide) 1 =
      (2 : ℝ) • (1 : Matrix (Unit × Fin 1 × Fin 2) (Unit × Fin 1 × Fin 2) Tessarine) := by
    change matUpsilonK 1 (by decide) Unit (Fin 2) *
        ((realCorr (canonicalMeasure erratum3Spec.prob)
          (erratum3Spec.toModel.vecGammaReal 1) (erratum3Spec.toModel.vecGammaReal 1)).map
            (algebraMap ℝ Tessarine) ⊙
          ((matUpsilon Unit (Fin 2))ᴴ * erratum3Spec.toModel.matVecR 1 *
            matUpsilon Unit (Fin 2))) *
        (matUpsilonK 1 (by decide) Unit (Fin 2))ᴴ = _
    rw [erratum3Spec_matVecR 1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      matUpsilon_conjTranspose_mul]
    have hhad : (realCorr (canonicalMeasure erratum3Spec.prob)
        (erratum3Spec.toModel.vecGammaReal 1) (erratum3Spec.toModel.vecGammaReal 1)).map
          (algebraMap ℝ Tessarine) ⊙ ((4 : ℝ) • I4) = (2 : ℝ) • I4 := by
      refine Matrix.ext fun p q ↦ ?_
      rw [Matrix.hadamard_apply, Matrix.map_apply,
        erratum3Spec.toModel.realCorr_vecGammaReal 1 p q, Matrix.smul_apply, Matrix.smul_apply]
      by_cases h : p = q
      · subst h
        simp only [↓reduceIte, I4, Matrix.one_apply_eq, CanonicalSensorSpec.toModel_prob]
        change algebraMap ℝ Tessarine ((2 : ℝ)⁻¹) * ((4 : ℝ) • (1 : Tessarine)) =
          (2 : ℝ) • (1 : Tessarine)
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm, mul_one]
        norm_num
      · simp [h, I4, Matrix.one_apply_ne h]
    rw [hhad, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      matUpsilonK_mul_conjTranspose_local]
  have hT3 : erratum3Spec.toModel.matPiK1 1 * matCk 1 Unit (Fin 2) *
      erratum3Spec.toModel.matPKPred 1 (by decide) erratum3Spec.toModel.matPiK1 1 *
      (matCk 1 Unit (Fin 2))ᵀ * erratum3Spec.toModel.matPiK1 1 =
      (1 : Matrix (Unit × Fin 1 × Fin 2) (Unit × Fin 1 × Fin 2) Tessarine) := by
    change erratum3Spec.toModel.matPiK1 1 * matCk 1 Unit (Fin 2) *
        erratum3Spec.toModel.matDK1 1 (by decide) *
        (matCk 1 Unit (Fin 2))ᵀ * erratum3Spec.toModel.matPiK1 1 = _
    rw [erratum3Spec_matPiK1 1, erratum3Spec_matDK1]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      matCk_mul_transpose_unit, smul_smul]
    norm_num
  rw [literalOmega1_def, hT1, hT2, hT3]
  have hsum : (1 : Matrix (Unit × Fin 1 × Fin 2) (Unit × Fin 1 × Fin 2) Tessarine) +
      (2 : ℝ) • 1 + 1 = (1 : ℝ) • 1 + (2 : ℝ) • 1 + (1 : ℝ) • 1 := by
    simp only [one_smul]
  rw [hsum, ← add_smul, ← add_smul]
  norm_num

private lemma erratum3Spec_matPhiK_one :
    erratum3Spec.toModel.matPhiK 1 (by decide) 1 = 0 := by
  change projBlock 1 (by decide) (Fin 2) * barPhi (erratum3Spec.toModel.F 1) *
      (projBlock 1 (by decide) (Fin 2))ᵀ = 0
  rw [erratum3Spec_barPhi_zero 1, Matrix.mul_zero, Matrix.zero_mul]

private lemma erratum3Spec_mse_diff_eq_one :
    mse (canonicalMeasure erratum3Spec.prob)
      (erratum3Spec.toModel.hatXKPred 1 (by decide) erratum3Spec.toModel.matPiK1 2)
      (literalHatX1Pred2 erratum3Spec.toModel) = 1 := by
  have hH_exact : erratum3Spec.toModel.matHK 1 (by decide) erratum3Spec.toModel.matPiK1 1 =
      (2 : ℝ)⁻¹ • (matCk 1 Unit (Fin 2))ᵀ := by
    rw [erratum3Spec.toModel.matHK_one 1 (by decide) erratum3Spec.toModel.matPiK1,
      erratum3Spec_matSK_one, erratum3Spec_matOmegaK_one,
      real_smul_one_inv (by norm_num : (8 : ℝ) ≠ 0)]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    norm_num
  have hH_lit : erratum3Spec.toModel.matSK 1 (by decide) 1 * erratum3Spec.toModel.matPiK1 1 *
      (erratum3Spec.toModel.matOmegaK 1 (by decide) erratum3Spec.toModel.matPiK1 1)⁻¹ =
      (4 : ℝ)⁻¹ • (matCk 1 Unit (Fin 2))ᵀ := by
    rw [erratum3Spec_matSK_one, erratum3Spec_matPiK1 1, erratum3Spec_matOmegaK_one,
      real_smul_one_inv (by norm_num : (8 : ℝ) ≠ 0)]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    norm_num
  have hdiff : (fun ω ↦ erratum3Spec.toModel.hatXKPred 1 (by decide)
        erratum3Spec.toModel.matPiK1 2 ω - literalHatX1Pred2 erratum3Spec.toModel ω) =
      fun ω ↦ ((4 : ℝ)⁻¹ • (matCk 1 Unit (Fin 2))ᵀ) *ᵥ
        erratum3Spec.toModel.obsK 1 (by decide) 1 ω := by
    funext ω
    rw [erratum3Spec.toModel.hatXKPred_succ_succ 1 (by decide) erratum3Spec.toModel.matPiK1 0 ω,
      literalHatX1Pred2_apply, erratum3Spec_matPhiK_one, Matrix.zero_mulVec, zero_add, hH_exact,
      hH_lit, erratum3Spec.toModel.innovK_one]
    simp only [zero_add]
    rw [← Matrix.sub_mulVec, ← sub_smul]
    norm_num
  have hlit_L2 : IsL2 (canonicalMeasure erratum3Spec.prob)
      (literalHatX1Pred2 erratum3Spec.toModel) := by
    have heq : literalHatX1Pred2 erratum3Spec.toModel =
        fun ω ↦ ((4 : ℝ)⁻¹ • (matCk 1 Unit (Fin 2))ᵀ) *ᵥ
          erratum3Spec.toModel.obsK 1 (by decide) 1 ω := by
      funext ω
      rw [literalHatX1Pred2_apply, erratum3Spec_matPhiK_one, Matrix.zero_mulVec, zero_add, hH_lit,
        erratum3Spec.toModel.innovK_one]
    rw [heq]
    exact (erratum3Spec.toModel.obsK_L2 1 (by decide) 1).mulVec _
  have hobs1_cov : pseudoCorr (canonicalMeasure erratum3Spec.prob)
      (erratum3Spec.toModel.obsK 1 (by decide) 1) (erratum3Spec.toModel.obsK 1 (by decide) 1) =
      (8 : ℝ) • (1 : Matrix (Unit × Fin 1 × Fin 2) (Unit × Fin 1 × Fin 2) Tessarine) := by
    have h1 : erratum3Spec.toModel.obsK 1 (by decide) 1 =
        fun ω ↦ matDeltaK 1 (by decide) Unit (Fin 2) *ᵥ erratum3Spec.toModel.vecY 1 ω := rfl
    have hY1 : erratum3Spec.toModel.gammaVecY 1 =
        (8 : ℝ) • (1 : Matrix (Unit × Fin 4 × Fin 2) (Unit × Fin 4 × Fin 2) Tessarine) := by
      rw [erratum3Spec.toModel.gammaVecY_one, erratum3Spec_gammaBarX_one, erratum3Spec_matVecR 1,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, matC_mul_transpose_unit, ← add_smul]
      norm_num
    rw [h1, pseudoCorr_mulVec_left _ (erratum3Spec.toModel.vecY_L2 1)
        ((erratum3Spec.toModel.vecY_L2 1).mulVec _),
      pseudoCorr_mulVec_right _ (erratum3Spec.toModel.vecY_L2 1) (erratum3Spec.toModel.vecY_L2 1),
      ← Matrix.mul_assoc]
    change matDeltaK 1 (by decide) Unit (Fin 2) * erratum3Spec.toModel.gammaVecY 1 *
      (matDeltaK 1 (by decide) Unit (Fin 2))ᴴ = _
    rw [hY1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, matDeltaK_mul_conjTranspose_local]
  have hD_cov : pseudoCorr (canonicalMeasure erratum3Spec.prob)
      (fun ω ↦ erratum3Spec.toModel.hatXKPred 1 (by decide) erratum3Spec.toModel.matPiK1 2 ω -
        literalHatX1Pred2 erratum3Spec.toModel ω)
      (fun ω ↦ erratum3Spec.toModel.hatXKPred 1 (by decide) erratum3Spec.toModel.matPiK1 2 ω -
        literalHatX1Pred2 erratum3Spec.toModel ω) =
      (2 : ℝ)⁻¹ • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) Tessarine) := by
    rw [hdiff, pseudoCorr_mulVec_left _ (erratum3Spec.toModel.obsK_L2 1 (by decide) 1)
        ((erratum3Spec.toModel.obsK_L2 1 (by decide) 1).mulVec _),
      pseudoCorr_mulVec_right _ (erratum3Spec.toModel.obsK_L2 1 (by decide) 1)
        (erratum3Spec.toModel.obsK_L2 1 (by decide) 1),
      hobs1_cov, Matrix.conjTranspose_smul, star_trivial, ← matCk_conjTranspose_local,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, matCk_conjTranspose_local,
      matCk_transpose_mul_unit, smul_smul]
    norm_num
  rw [mse_eq_sum_rePart_pseudoCorr
      (erratum3Spec.toModel.hatXKPred_L2 1 (by decide) erratum3Spec.toModel.matPiK1 2) hlit_L2,
    hD_cov]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, map_smul, smul_eq_mul, rePart_one_tessarine,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

/-- Sharpness counterexample for the `t = 1` boundary branch and `H_k(1)` gain when `p(1) < 1`:
on the 2D `𝕋_1`-proper model `M := erratum3Spec.toModel` over
`P := canonicalMeasure erratum3Spec.prob` (with uniform reception probability `p = 1/2 < 1` and
positive-definite noise `R⃗(t) = 4 I`), all hypotheses of `prop1_joint_T1` and
`theorem1_T1_proper_filter_of_posDef_noise` hold, yet:
1. the unsplit innovation covariance expression `literalOmega1 M` (`4 I`) differs from the true
   initial innovation covariance `Ω_1(1) = Γ_{ε_1(1), ε_1(1)} = 8 I`;
2. the unsplit lag-1 cross-covariance `Φ̄(1) Γ_{x̄ y⃗}(1, 1) + S⃗(1) Π̄^{γ⃗}(1)` (`2 𝒞ᵀ`) differs
   from the true `Γ_{x̄ y⃗}(2, 1) = 4 𝒞ᵀ`;
3. the unsplit predictor `literalHatX1Pred2 M` using `H_1^{\mathrm{lit}}(1) = S_1(1) Π_1(1)
   Ω_1(1)⁻¹` is not an LLMS projection of `x_1(2)` onto `{y_1(1)}` and incurs strictly larger
   mean-square error than the exact optimal predictor `M.hatXKPred 1 _ M.matPiK1 2`. -/
theorem erratum3_theorem1_boundary_and_gain_counterexample :
    let P := canonicalMeasure erratum3Spec.prob
    let M := erratum3Spec.toModel
    IsT1Proper P (fun _ : Unit ↦ M.x0) ∧
    IsT1Proper P M.u ∧
    (∀ t, M.F t 1 = 0 ∧ M.F t 2 = 0 ∧ M.F t 3 = 0) ∧
    (∀ r, IsT1Proper P (M.v r)) ∧
    (∀ r, IsCrossT1Proper P M.u (M.v r)) ∧
    (∀ r t μ j, M.prob r t μ j = M.prob r t 0 j) ∧
    (∀ s, 1 ≤ s → ∀ c : Fin 2,
      (Multicomplex.matrixMapProjℂ 1 c (M.matVecR s - (4 : ℝ) • 1)).PosSemidef) ∧
    (∀ s, 2 ≤ s → ∀ r ν j, 0 < (M.prob r s ν j : ℝ)) ∧
    literalOmega1 M ≠ M.matOmegaK 1 (by decide) M.matPiK1 1 ∧
    literalOmega1 M ≠
      pseudoCorr P (M.innovK 1 (by decide) M.matPiK1 1) (M.innovK 1 (by decide) M.matPiK1 1) ∧
    literalGammaBarXYPrev2 M ≠ M.gammaBarXYPrev 2 ∧
    literalGammaBarXYPrev2 M ≠ pseudoCorr P (fun ω ↦ augVec (M.state 2 ω)) (M.vecY 1) ∧
    ¬ IsLLMSProj P (M.stateK 1 (by decide) 2) (M.stackedObsK 1 (by decide) 1)
        (literalHatX1Pred2 M) ∧
    mse P (M.stateK 1 (by decide) 2) (M.hatXKPred 1 (by decide) M.matPiK1 2) <
      mse P (M.stateK 1 (by decide) 2) (literalHatX1Pred2 M) := by
  dsimp only
  obtain ⟨hx0, hu, hv, huv⟩ := erratum3Spec.proper_T1_of_eq
    (fun _ ↦ by simp [erratum3Spec]) (fun _ ↦ by simp [erratum3Spec])
    (fun _ _ ↦ by simp [erratum3Spec])
  have hF : ∀ t, erratum3Spec.toModel.F t 1 = 0 ∧ erratum3Spec.toModel.F t 2 = 0 ∧
      erratum3Spec.toModel.F t 3 = 0 := fun _ ↦ by simp [erratum3Spec]
  have hp : ∀ r t μ j, erratum3Spec.toModel.prob r t μ j = erratum3Spec.toModel.prob r t 0 j :=
    fun _ _ _ _ ↦ by simp [erratum3Spec]
  have hR : ∀ s, 1 ≤ s → ∀ c : Fin 2,
      (Multicomplex.matrixMapProjℂ 1 c
        (erratum3Spec.toModel.matVecR s - (4 : ℝ) • 1)).PosSemidef := fun s _ c ↦ by
    rw [erratum3Spec_matVecR s, sub_self]
    have hz : Multicomplex.matrixMapProjℂ 1 c
        (0 : Matrix (Unit × Fin 4 × Fin 2) (Unit × Fin 4 × Fin 2) Tessarine) = 0 := by
      ext p q; simp [Multicomplex.matrixMapProjℂ_apply]
    rw [hz]
    exact Matrix.PosSemidef.zero
  have hpPos : ∀ s, 2 ≤ s → ∀ r ν j, 0 < (erratum3Spec.toModel.prob r s ν j : ℝ) :=
    fun _ _ _ _ _ ↦ by
      simp only [CanonicalSensorSpec.toModel_prob]
      change 0 < (2 : ℝ)⁻¹; norm_num
  have hPhi : ∀ (s : ℕ) (a : Fin 1) (b : Fin 4) (i j : Fin 2), 1 ≤ b.val →
      barPhi (erratum3Spec.toModel.F s) (Fin.castLE (by decide) a, i) (b, j) = 0 :=
    fun s _ _ _ _ _ ↦ by rw [erratum3Spec_barPhi_zero s, Matrix.zero_apply]
  have hUnit := erratum3Spec.toModel.isUnit_matOmegaK_of_posDef_noise 1 (by decide)
    erratum3Spec.toModel.matPiK1 hPhi
    (fun s _ ↦ erratum3Spec.toModel.matBarPiK_one_eq s (fun r μ j ↦ hp r s μ j))
    (fun s _ ↦ erratum3Spec.toModel.matPiK1_isHermitian s) (fun _ ↦ 4) (fun _ _ ↦ by norm_num)
    hR hpPos 1
  have hred := erratum3Spec.toModel.theorem1_centralized_filter_reduced 1 (by decide)
    erratum3Spec.toModel.matPiK1 hPhi
    (fun s _ ↦ erratum3Spec.toModel.matBarPiK_one_eq s (fun r μ j ↦ hp r s μ j))
    (fun s _ ↦ erratum3Spec.toModel.matPiK1_isHermitian s) 1 le_rfl hUnit
  have hOmega_ne : literalOmega1 erratum3Spec.toModel ≠
      erratum3Spec.toModel.matOmegaK 1 (by decide) erratum3Spec.toModel.matPiK1 1 := by
    intro heq
    rw [erratum3Spec_literalOmega1, erratum3Spec_matOmegaK_one] at heq
    have hre := congrArg (fun A ↦ rePart (A ((), 0, 0) ((), 0, 0))) heq
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, map_smul, smul_eq_mul,
      rePart_one_tessarine, mul_one] at hre
    norm_num at hre
  have hOmega_corr_ne : literalOmega1 erratum3Spec.toModel ≠
      pseudoCorr (canonicalMeasure erratum3Spec.prob)
        (erratum3Spec.toModel.innovK 1 (by decide) erratum3Spec.toModel.matPiK1 1)
        (erratum3Spec.toModel.innovK 1 (by decide) erratum3Spec.toModel.matPiK1 1) := by
    rw [hred.2.2.2.2.2.1]
    exact hOmega_ne
  have hXY_ne : literalGammaBarXYPrev2 erratum3Spec.toModel ≠
      erratum3Spec.toModel.gammaBarXYPrev 2 := by
    intro heq
    rw [literalGammaBarXYPrev2_def, erratum3Spec.toModel.gammaBarXYPrev_two,
      erratum3Spec_barPhi_zero 1, Matrix.zero_mul, zero_add, zero_add, erratum3Spec_matVecS 1,
      erratum3Spec_matBarPiFull 1, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      at heq
    have hre := congrArg (fun A ↦ rePart (A (0, 0) ((), 0, 0))) heq
    simp only [Matrix.smul_apply, Matrix.transpose_apply, matC_apply, ↓reduceIte, map_smul,
      smul_eq_mul, rePart_one_tessarine, mul_one] at hre
    norm_num at hre
  have hpred : IsLLMSProj (canonicalMeasure erratum3Spec.prob)
      (erratum3Spec.toModel.stateK 1 (by decide) 2)
      (erratum3Spec.toModel.stackedObsK 1 (by decide) 1)
      (erratum3Spec.toModel.hatXKPred 1 (by decide) erratum3Spec.toModel.matPiK1 2) :=
    (erratum3Spec.toModel.theorem1_T1_proper_filter_of_posDef_noise hx0 hu hF hv huv hp
      (fun _ ↦ 4) (fun _ _ ↦ by norm_num) hR hpPos 1 le_rfl).2.2.2.1
  let H_lit : Matrix (Fin 1 × Fin 2) (Fin 1 × Unit × Fin 1 × Fin 2) Tessarine :=
    Matrix.of fun p q ↦
      (erratum3Spec.toModel.matSK 1 (by decide) 1 * erratum3Spec.toModel.matPiK1 1 *
        (erratum3Spec.toModel.matOmegaK 1 (by decide) erratum3Spec.toModel.matPiK1 1)⁻¹) p q.2
  have hlit_span : literalHatX1Pred2 erratum3Spec.toModel =
      fun ω ↦ H_lit *ᵥ erratum3Spec.toModel.stackedObsK 1 (by decide) 1 ω := by
    funext ω p
    rw [literalHatX1Pred2_apply, erratum3Spec_matPhiK_one, Matrix.zero_mulVec, zero_add,
      erratum3Spec.toModel.innovK_one]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, H_lit,
      Matrix.of_apply, TessarinePacketDropoutModel.stackedObsK_apply, Fin.val_zero, zero_add]
  have hmse_lt : mse (canonicalMeasure erratum3Spec.prob)
      (erratum3Spec.toModel.stateK 1 (by decide) 2)
      (erratum3Spec.toModel.hatXKPred 1 (by decide) erratum3Spec.toModel.matPiK1 2) <
      mse (canonicalMeasure erratum3Spec.prob) (erratum3Spec.toModel.stateK 1 (by decide) 2)
        (literalHatX1Pred2 erratum3Spec.toModel) := by
    have hpyth := mse_eq_add_of_isLLMSProj (erratum3Spec.toModel.stateK_L2 1 (by decide) 2)
      (erratum3Spec.toModel.stackedObsK_L2 1 (by decide) 1) hpred H_lit
    rw [← hlit_span, erratum3Spec_mse_diff_eq_one] at hpyth
    linarith
  have hnot_proj : ¬ IsLLMSProj (canonicalMeasure erratum3Spec.prob)
      (erratum3Spec.toModel.stateK 1 (by decide) 2)
      (erratum3Spec.toModel.stackedObsK 1 (by decide) 1)
      (literalHatX1Pred2 erratum3Spec.toModel) := by
    intro hlit_proj
    rcases hpred.1 with ⟨G_opt, hG_opt⟩
    have hle := mse_le_of_isLLMSProj (erratum3Spec.toModel.stateK_L2 1 (by decide) 2)
      (erratum3Spec.toModel.stackedObsK_L2 1 (by decide) 1) hlit_proj G_opt
    rw [← hG_opt] at hle
    exact not_le_of_gt hmse_lt hle
  exact ⟨hx0, hu, hF, hv, huv, hp, hR, hpPos, hOmega_ne, hOmega_corr_ne, hXY_ne, hXY_ne,
    hnot_proj, hmse_lt⟩

end Erratum3Theorem1BoundaryAndGain

end Papers.arxiv_2410_14378
