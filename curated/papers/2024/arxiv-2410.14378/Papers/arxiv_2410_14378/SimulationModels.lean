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

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 5 Simulation Models and Intended-Domain Witnesses

This module constructs concrete probability-space realizations and intended-domain witnesses for
both numerical simulation models in Section 5 of `arXiv:2410.14378v1`:

1. **Example 1 (Section 5.1 adaptation, `template.tex:809-983`)**: a Section-3-compatible 2D
   (`ι = Fin 2`) 5-sensor (`R = Fin 5`) adaptation of Section 5.1 using the same 5 sensors,
   `F₁(t) = (0.3 + 0.3 η + 0.1 η' + 0.2 η'') I_2`, coupling weights
   `α = (0.5, 0.3, 0.9, 0.6, 0.2)`, isotropic sensor-noise variances
   `β = (95, 125, 87, 83, 73)`, and real covariance parameters `(a, b, c)` / `(d, e, f)`.
   Whereas `template.tex:805, 814, 840` writes scalar state `n = 1` with `F₂ = 0` and
   `v^{(i)}(t) = α_i u(t) + w^{(i)}(t)` (which induces nonzero cross-sensor noise covariance
   contrary to Section 3's cross-sensor independence assumption at `template.tex:403`),
   `example1T1Spec` and `example1T2Spec` use the Section-3-compatible reversed coupling
   `u(t) = u₀(t) + ∑_r α_r v^{(r)}(t)` so `v^{(r)}` remain mutually independent with covariance
   `β_r I` while private innovation `u₀` carries `(a, b, c)` and `S⃗(t) ≠ 0`. In addition,
   `example1T2Spec` sets `F₂(t) = I_2 ≠ 0` and uses the repaired Erratum 1 probability pairing
   (`p_r = p_{η'}`, `p_η = p_{η''}`) to witness genuine semi-widely linear strictly `𝕋_2`-proper
   dynamics (`¬ IsT1Proper`).
2. **Example 2 (Section 5.2, `template.tex:985-1047`)**: exact realization of the 2D discrete-time
   motion state-space model (`R = Unit`, `ι = Fin 2`) with `F₁ = [[1, 0.04], [0, 1]]`, `x(0) = 0`,
   rank-1 state noise `[0.0008, 0.04]ᵀ ϖ(t)` driven by `ϖ(t)` with real covariance
   `(a = b = 3, c = 2)`, and independent 2D observation noise `v(t)` with real covariance
   `(a = b = 6.5, c = 0.1)`, witnessing Proposition 1 and Theorem 1 in both the `𝕋_1`-proper
   (Case 12) and repaired `𝕋_2`-proper (Case 17 under Erratum 1 pairing) regimes.

## Main declarations

- `Papers.«arxiv-2410.14378».example1T1Spec`, `example1_T1_joint_witness`,
  `example1_T1_case3_witness`: 5-sensor 2D `𝕋_1`-proper model and full Proposition 1 + Theorem 1
  witness.
- `Papers.«arxiv-2410.14378».example1T2Spec`, `example1_T2_joint_witness`,
  `example1_T2_case7_witness`: 5-sensor 2D strictly `𝕋_2`-proper model with nonzero `F₂` and
  distinct repaired component dropout rates, plus full Proposition 1 + Theorem 1 witness.
- `Papers.«arxiv-2410.14378».example2Model`, `example2_motion_T1_witness`,
  `example2_motion_T2_witness`: exact bidimensional motion model with covariance verification and
  Case 12 / repaired Case 17 witnesses.

## Source correspondence

Source: `template.tex` (`arXiv:2410.14378v1`).

- Section 5.1 Example 1 (`template.tex:809-983`, Cases 1–10): adapted in `example1T1Spec`,
  `example1T1Model`, `example1_T1_joint_witness`, `example1_T1_case3_witness`, `example1T2Spec`,
  `example1T2Model`, `example1_T2_joint_witness`, `example1_T2_case7_witness`.
- Section 5.2 Example 2 (`template.tex:985-1047`, Cases 12 and repaired Case 17): realized in
  `example2Model`, `example2_realCorr_varpi`, `example2_realCorr_v`, `example2_motion_T1_witness`,
  `example2_motion_T2_witness`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker unitInterval ComplexOrder

namespace Papers.arxiv_2410_14378

section AuxiliaryHelpers

/-- Concrete helper to build a point in the unit interval `[0, 1]`. -/
def unitProb (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : I := ⟨x, ⟨h0, h1⟩⟩

/-- Value projection of `unitProb`. -/
@[simp]
lemma unitProb_val (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (unitProb x h0 h1 : ℝ) = x := by rfl

/-- Named rational reception probabilities in `[0, 1]` used in concrete witness models. -/
noncomputable def probHalf : I := unitProb (1 / 2) (by norm_num) (by norm_num)

/-- Probability `0.3` in `[0, 1]`. -/
noncomputable def probThreeTenths : I := unitProb (3 / 10) (by norm_num) (by norm_num)

/-- Probability `0.4` in `[0, 1]`. -/
noncomputable def probFourTenths : I := unitProb (4 / 10) (by norm_num) (by norm_num)

private lemma projℂ_algebraMap_real_sim (c : Fin 2) (r : ℝ) :
    Multicomplex.projℂ 1 c (algebraMap ℝ Tessarine r) = (r : ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one, Multicomplex.projℂ_real_smul, map_one, Complex.real_smul,
    mul_one]

private lemma posSemidef_diagonal_of_nonneg {α : Type*} [DecidableEq α]
    (d : α → ℝ) (hd : ∀ p, 0 ≤ d p) :
    (Matrix.diagonal fun p : α ↦ (d p : ℂ)).PosSemidef :=
  Matrix.PosSemidef.diagonal fun p ↦ Complex.le_def.mpr ⟨by simpa using hd p, by simp⟩

private lemma matrixMapProjℂ_diagonal_sub_smul_one {α : Type*} [DecidableEq α]
    (c : Fin 2) (d : α → Tessarine) (δ : ℝ) :
    Multicomplex.matrixMapProjℂ 1 c (Matrix.diagonal d - δ • (1 : Matrix α α Tessarine)) =
      Matrix.diagonal fun p : α ↦ Multicomplex.projℂ 1 c (d p) - (δ : ℂ) := by
  ext p q
  rw [Multicomplex.matrixMapProjℂ_apply, Matrix.sub_apply, Matrix.smul_apply, map_sub,
    Multicomplex.projℂ_real_smul, Complex.real_smul]
  by_cases h : p = q
  · subst h; simp [Matrix.diagonal_apply_eq]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Uniform `projℂ` lower bound for a real diagonal noise matrix `diag(d p)`. -/
private lemma posSemidef_projℂ_real_diag_sub {α : Type*} [DecidableEq α]
    (d : α → ℝ) (δ : ℝ) (hd : ∀ p, δ ≤ d p) (c : Fin 2) :
    (Multicomplex.matrixMapProjℂ 1 c
      (Matrix.diagonal (fun p : α ↦ algebraMap ℝ Tessarine (d p)) - δ • 1)).PosSemidef := by
  rw [matrixMapProjℂ_diagonal_sub_smul_one]
  have heq : (Matrix.diagonal fun p : α ↦
      Multicomplex.projℂ 1 c (algebraMap ℝ Tessarine (d p)) - (δ : ℂ)) =
      Matrix.diagonal fun p : α ↦ ((d p - δ : ℝ) : ℂ) := by
    ext p q
    by_cases h : p = q
    · subst h
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, projℂ_algebraMap_real_sim,
        Complex.ofReal_sub]
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [heq]
  exact posSemidef_diagonal_of_nonneg (fun p ↦ d p - δ) (fun p ↦ sub_nonneg.mpr (hd p))

private lemma integral_finset_sum_sim {Ω E μ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset μ) (f : μ → Ω → E) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s his ih =>
    obtain ⟨ih_int, ih_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hi := hf i (Finset.mem_insert_self i s)
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert his]; exact hi.add ih_int
    · simp_rw [Finset.sum_insert his]; rw [integral_add hi ih_int, ih_eq]

/-- Closed-form augmented pseudo-correlation for a `𝕋_1`-proper coordinatewise-independent
real-covariance pattern `[[a, 0, c, 0], [0, a, 0, c], [c, 0, a, 0], [0, c, 0, a]]`. -/
private lemma pseudoCorr_augVec_of_T1_pattern {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [DecidableEq ι]
    {X : Ω → ι → Tessarine} (hX : IsL2 P X) (aVal cVal : ℝ)
    (hreal : ∀ (μ ν : Fin 4) (i j : ι),
      realCorr P (fun ω ↦ realVec (X ω)) (fun ω ↦ realVec (X ω)) (μ, i) (ν, j) =
        if i = j then
          match μ.val, ν.val with
          | 0, 0 => aVal | 2, 2 => aVal
          | 1, 1 => aVal | 3, 3 => aVal
          | 0, 2 => cVal | 2, 0 => cVal
          | 1, 3 => cVal | 3, 1 => cVal
          | _, _ => 0
        else 0) :
    pseudoCorr P (fun ω ↦ augVec (X ω)) (fun ω ↦ augVec (X ω)) =
      Matrix.diagonal fun p : Fin 4 × ι ↦
        if p.1 = 0 ∨ p.1 = 1 then
          mkTessarine (4 * aVal) 0 (4 * cVal) 0
        else
          mkTessarine (4 * aVal) 0 (-4 * cVal) 0 := by
  have hfin : Module.Finite ℝ Tessarine := Module.Finite.of_basis (Multicomplex.standardBasis ℝ 2)
  have hcomp : CompleteSpace Tessarine := FiniteDimensional.completeSpace ℝ Tessarine
  have h1 : etaPrime * eta = etaDoublePrime := by rw [mul_comm, eta_mul_etaPrime]
  have h2 : etaDoublePrime * etaPrime = eta := by rw [mul_comm, etaPrime_mul_etaDoublePrime]
  have hT1 : IsT1Proper P (fun _ : Unit ↦ X) := by
    refine isCrossT1Proper_of_realCorr_pattern (fun _ ↦ hX) (fun _ ↦ hX)
      (fun _ _ ↦ Matrix.diagonal fun _ : ι ↦ aVal)
      (fun _ _ ↦ Matrix.diagonal fun _ : ι ↦ cVal) ?_
    intro _ _ μ ν i j
    rw [hreal μ ν i j]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Matrix.diagonal_apply_eq]
      fin_cases μ <;> fin_cases ν <;> rfl
    · simp only [hij, ↓reduceIte, Matrix.diagonal_apply_ne _ hij]
      fin_cases μ <;> fin_cases ν <;> rfl
  have hblk := (isT1Proper_iff_augVec_blockDiag (fun _ : Unit ↦ hX)).1 hT1 () ()
  refine Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_
  by_cases hab : a = b
  · subst hab
    have hdiag_entry :
        pseudoCorr P (fun ω ↦ augVec (X ω)) (fun ω ↦ augVec (X ω)) (a, i) (a, j) =
          conjAt a (pseudoCorr P X X i j) := by
      let fCLM : Tessarine →L[ℝ] Tessarine :=
        { (conjAt a).toLinearMap with cont := LinearMap.continuous_of_finiteDimensional _ }
      rw [pseudoCorr_apply, pseudoCorr_apply]
      have hcomm : fCLM (∫ ω, X ω i * star (X ω j) ∂P) =
          ∫ ω, fCLM (X ω i * star (X ω j)) ∂P :=
        (fCLM.integral_comp_comm (integrable_mul_star_of_memLp (hX i) (hX j))).symm
      change ∫ ω, conjAt a (X ω i) * star (conjAt a (X ω j)) ∂P =
        fCLM (∫ ω, X ω i * star (X ω j) ∂P)
      rw [hcomm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      change conjAt a (X ω i) * star (conjAt a (X ω j)) = conjAt a (X ω i * star (X ω j))
      rw [map_mul, conjAt_star]
    have hXX : pseudoCorr P X X i j =
        if i = j then mkTessarine (4 * aVal) 0 (4 * cVal) 0 else 0 := by
      have hsum : pseudoCorr P X X i j =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            realCorr P (fun ω ↦ realVec (X ω)) (fun ω ↦ realVec (X ω)) (μ, i) (ν, j) •
              (tessarineUnit μ * star (tessarineUnit ν)) := by
        rw [pseudoCorr_apply]
        have hexp : ∀ ω, X ω i * star (X ω j) =
            ∑ μ : Fin 4, ∑ ν : Fin 4,
              (realVec (X ω) (μ, i) * realVec (X ω) (ν, j)) •
                (tessarineUnit μ * star (tessarineUnit ν)) := fun ω ↦ by
          conv_lhs =>
            rw [← sum_tessarinePart_smul_unit (X ω i), ← sum_tessarinePart_smul_unit (X ω j)]
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [star_smul, star_trivial, smul_mul_smul_comm, realVec_apply, realVec_apply]
        simp_rw [hexp]
        have hint : ∀ μ ν : Fin 4, Integrable
            (fun ω ↦ (realVec (X ω) (μ, i) * realVec (X ω) (ν, j)) •
              (tessarineUnit μ * star (tessarineUnit ν))) P := fun μ ν ↦
          ((hX.realVec (μ, i)).integrable_mul (hX.realVec (ν, j))).smul_const _
        rw [(integral_finset_sum_sim Finset.univ _ fun μ _ ↦
          (integral_finset_sum_sim Finset.univ _ fun ν _ ↦ hint μ ν).1).2]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [(integral_finset_sum_sim Finset.univ _ fun ν _ ↦ hint μ ν).2]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [integral_smul_const, realCorr_apply]
      rw [hsum]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hs : ∀ b : Fin 4, star (tessarineUnit b) =
            match b.val with
            | 0 => 1 | 1 => -eta | 2 => etaPrime | _ => -etaDoublePrime := fun b ↦ by
          rw [tessarineUnit_eq_mkTessarine]
          fin_cases b <;> (simp only [star_mkTessarine]; simp [mkTessarine_def])
        simp_rw [hreal, hs, Fin.sum_univ_four]
        simp only [↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
          tessarineUnit_zero, tessarineUnit_one, tessarineUnit_two, tessarineUnit_three,
          zero_smul, add_zero, zero_add, mul_neg, mul_one, one_mul,
          eta_mul_eta, etaPrime_mul_etaPrime, etaDoublePrime_mul_etaDoublePrime,
          eta_mul_etaPrime, etaPrime_mul_etaDoublePrime, etaDoublePrime_mul_eta,
          eta_mul_etaDoublePrime, h1, h2, smul_neg, neg_neg, mkTessarine_def]
        module
      · simp_rw [hreal, hij]; simp
    rw [hdiag_entry, hXX]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Matrix.diagonal_apply_eq]
      fin_cases a <;> simp
    · simp [hij]
  · have hne : (a, i) ≠ (b, j) := fun h ↦ hab (Prod.ext_iff.mp h).1
    rw [Matrix.diagonal_apply_ne _ hne]
    exact hblk a b i j hab

/-- Shared non-degeneracy lemma showing `spec.toModel.matVecS t ≠ 0` whenever sensor `0` has
nonzero coupling `alpha 0` and nonzero diagonal noise variance `R⃗(t) ((0,0,0), (0,0,0))`. -/
private lemma matVecS_ne_zero_of_entry {R ι : Type*} [Fintype R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] (spec : CanonicalSensorSpec R ι) (t : ℕ)
    (r0 : R) (i0 : ι) (c : ℝ) (hc : spec.alpha r0 * c ≠ 0)
    (hR0 : spec.toModel.matVecR t (r0, 0, i0) (r0, 0, i0) = algebraMap ℝ Tessarine c) :
    spec.toModel.matVecS t ≠ 0 := by
  intro hzero
  have hentry := congrArg (fun M ↦ M ((0 : Fin 4), i0) (r0, (0 : Fin 4), i0)) hzero
  rw [spec.matVecS_apply t 0 0 r0 i0 i0, Matrix.zero_apply] at hentry
  have hv0 : pseudoCorr (canonicalMeasure spec.prob)
      (fun ω ↦ augVec (spec.vVec r0 t ω))
      (fun ω ↦ augVec (spec.vVec r0 t ω)) (0, i0) (0, i0) = algebraMap ℝ Tessarine c := by
    have hmatR : spec.toModel.matVecR t (r0, 0, i0) (r0, 0, i0) =
        pseudoCorr (canonicalMeasure spec.prob)
          (fun ω ↦ augVec (spec.vVec r0 t ω))
          (fun ω ↦ augVec (spec.vVec r0 t ω)) (0, i0) (0, i0) := by
      change pseudoCorr (canonicalMeasure spec.prob)
        (fun ω q ↦ augVec (spec.toModel.v q.1 t ω) q.2)
        (fun ω q ↦ augVec (spec.toModel.v q.1 t ω) q.2) (r0, 0, i0) (r0, 0, i0) = _
      simp [pseudoCorr_apply, CanonicalSensorSpec.toModel_v]
    rw [← hmatR, hR0]
  rw [hv0, ← map_mul] at hentry
  have hre := congrArg rePart hentry
  simp only [algebraMap_eq_mkTessarine, rePart_mkTessarine, map_zero] at hre
  exact hc hre

end AuxiliaryHelpers

section Example1Models

/-- Isotropic sensor-noise variances `β = (95, 125, 87, 83, 73)` for the 5-sensor model. -/
def example1Beta : Fin 5 → ℝ := ![95, 125, 87, 83, 73]

/-- Cross-correlation coupling weights `α = (0.5, 0.3, 0.9, 0.6, 0.2)` for the 5-sensor model. -/
noncomputable def example1Alpha : Fin 5 → ℝ := ![1 / 2, 3 / 10, 9 / 10, 6 / 10, 2 / 10]

/-- Scalar transition coefficient `F₁ = 0.3 + 0.3 η + 0.1 η' + 0.2 η''` for the 5-sensor model. -/
noncomputable def example1F1Coeff : Tessarine :=
  mkTessarine (3 / 10) (3 / 10) (1 / 10) (2 / 10)

/-- Lower bound `73 ≤ β_r` for every sensor `r : Fin 5`. -/
lemma example1Beta_ge (r : Fin 5) : (73 : ℝ) ≤ example1Beta r := by
  fin_cases r <;> norm_num [example1Beta]

/-- Strict positivity `0 < β_r` for every sensor `r : Fin 5`. -/
lemma example1Beta_pos (r : Fin 5) : 0 < example1Beta r :=
  lt_of_lt_of_le (by norm_num) (example1Beta_ge r)

/-- Five-sensor 2D `𝕋_1`-proper specification (`R = Fin 5`, `ι = Fin 2`):
- `F_1(t) = (0.3 + 0.3 η + 0.1 η' + 0.2 η'') I_2`, `F_2 = F_3 = F_4 = 0`;
- `x(0)` real covariance with `d = e = 4`, `f = 1.5`;
- private innovation `u₀(t)` real covariance with `a = b = 1`, `c = -0.5`;
- mutually independent isotropic sensor noises `v^{(r)}(t)` with real covariance `β_r I`;
- correlated total state noise `u(t) = u₀(t) + ∑_r α_r v^{(r)}(t)` (`S⃗(t) ≠ 0`);
- uniform packet-reception probability `p ∈ [0, 1]`. -/
noncomputable def example1T1Spec (p : I) : CanonicalSensorSpec (Fin 5) (Fin 2) where
  F _ c := match c.val with
    | 0 => example1F1Coeff • (1 : Matrix (Fin 2) (Fin 2) Tessarine)
    | _ => 0
  cX0 _ := ![Real.sqrt (11 / 4), Real.sqrt (11 / 4), Real.sqrt (5 / 4), Real.sqrt (5 / 4)]
  cU0 _ := ![1 / 2, 1 / 2, Real.sqrt (3 / 4), Real.sqrt (3 / 4)]
  cV r _ _ := Real.sqrt (example1Beta r) / Real.sqrt 2
  alpha := example1Alpha
  prob _ _ _ _ := p

/-- Concrete 5-sensor 2D `𝕋_1`-proper `TessarinePacketDropoutModel`. -/
noncomputable abbrev example1T1Model (p : I) :
    TessarinePacketDropoutModel (canonicalMeasure (example1T1Spec p).prob) (Fin 5) (Fin 2) :=
  (example1T1Spec p).toModel

/-- Initial-state real covariance for `example1T1Spec`: `d = e = 4` and `f = 3/2`. -/
theorem example1T1_realCorr_x0 (p : I) (μ ν : Fin 4) (i j : Fin 2) :
    realCorr (canonicalMeasure (example1T1Spec p).prob)
      (fun ω ↦ realVec ((example1T1Model p).x0 ω))
      (fun ω ↦ realVec ((example1T1Model p).x0 ω)) (μ, i) (ν, j) =
      if i = j then
        match μ.val, ν.val with
        | 0, 0 => 4 | 2, 2 => 4 | 1, 1 => 4 | 3, 3 => 4
        | 0, 2 => 3 / 2 | 2, 0 => 3 / 2 | 1, 3 => 3 / 2 | 3, 1 => 3 / 2
        | _, _ => 0
      else 0 := by
  rw [CanonicalSensorSpec.toModel_x0, (example1T1Spec p).realCorr_x0Vec μ ν i j]
  by_cases hij : i = j
  · subst hij
    have h11 : Real.sqrt (11 / 4 : ℝ) ^ 2 = 11 / 4 := Real.sq_sqrt (by norm_num)
    have h5 : Real.sqrt (5 / 4 : ℝ) ^ 2 = 5 / 4 := Real.sq_sqrt (by norm_num)
    simp only [↓reduceIte, example1T1Spec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    fin_cases μ <;> fin_cases ν <;> simp only [h11, h5] <;> norm_num
  · simp [hij]

/-- Private state-noise real covariance for `example1T1Spec`: `a = b = 1` and `c = -1/2`. -/
theorem example1T1_realCorr_u0 (p : I) (t s : ℕ) (μ ν : Fin 4) (i j : Fin 2) :
    realCorr (canonicalMeasure (example1T1Spec p).prob)
      (fun ω ↦ realVec ((example1T1Spec p).u0Vec t ω))
      (fun ω ↦ realVec ((example1T1Spec p).u0Vec s ω)) (μ, i) (ν, j) =
      if t = s ∧ i = j then
        match μ.val, ν.val with
        | 0, 0 => 1 | 2, 2 => 1 | 1, 1 => 1 | 3, 3 => 1
        | 0, 2 => -(1 / 2) | 2, 0 => -(1 / 2) | 1, 3 => -(1 / 2) | 3, 1 => -(1 / 2)
        | _, _ => 0
      else 0 := by
  rw [(example1T1Spec p).realCorr_u0Vec t s μ ν i j]
  by_cases hti : t = s ∧ i = j
  · rcases hti with ⟨rfl, rfl⟩
    have h3 : Real.sqrt (3 / 4 : ℝ) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
    simp only [and_self, ↓reduceIte, example1T1Spec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    fin_cases μ <;> fin_cases ν <;> simp only [h3] <;> norm_num
  · simp [hti]

/-- Isotropic sensor-noise real covariance `diag(β_r, β_r, β_r, β_r) δ_{t,s}` for
`example1T1Spec`. -/
theorem example1T1_realCorr_v (p : I) (r : Fin 5) (t s : ℕ) (μ ν : Fin 4) (i j : Fin 2) :
    realCorr (canonicalMeasure (example1T1Spec p).prob)
      (fun ω ↦ realVec ((example1T1Model p).v r t ω))
      (fun ω ↦ realVec ((example1T1Model p).v r s ω)) (μ, i) (ν, j) =
      if t = s ∧ i = j ∧ μ = ν then example1Beta r else 0 := by
  rw [CanonicalSensorSpec.toModel_v, (example1T1Spec p).realCorr_vVec r t s μ ν i j]
  have hsq : (Real.sqrt (example1Beta r) / Real.sqrt 2) ^ 2 = example1Beta r / 2 := by
    rw [div_pow, Real.sq_sqrt (le_of_lt (example1Beta_pos r)), Real.sq_sqrt (by norm_num)]
  by_cases hti : t = s ∧ i = j
  · rcases hti with ⟨rfl, rfl⟩
    simp only [and_self, true_and, ↓reduceIte, example1T1Spec, hsq]
    fin_cases μ <;> fin_cases ν <;> simp
  · have hnot : ¬ (t = s ∧ i = j ∧ μ = ν) := fun h ↦ hti ⟨h.1, h.2.1⟩
    simp [hti, hnot]

/-- Closed-form measurement-noise covariance `R⃗(s) = diag(4 β_r)` for `example1T1Model`. -/
theorem example1T1_matVecR (p : I) (s : ℕ) :
    (example1T1Model p).matVecR s =
      Matrix.diagonal fun q : Fin 5 × Fin 4 × Fin 2 ↦
        algebraMap ℝ Tessarine (4 * example1Beta q.1) := by
  rw [(example1T1Spec p).matVecR_eq_diagonal_of_isotropic
    (fun r ↦ Real.sqrt (example1Beta r)) (fun _ _ _ ↦ rfl) s]
  congr 1; funext q; rw [Real.sq_sqrt (le_of_lt (example1Beta_pos q.1))]

/-- Uniform positive-definiteness lower bound `R⃗(s) ⪰ 292 • I` (`292 = 4 * 73 > 0`) for
`example1T1Model`. -/
theorem example1T1_matVecR_posDef (p : I) (s : ℕ) (c : Fin 2) :
    (Multicomplex.matrixMapProjℂ 1 c
      ((example1T1Model p).matVecR s - (292 : ℝ) • 1)).PosSemidef := by
  rw [example1T1_matVecR p s]
  refine posSemidef_projℂ_real_diag_sub (fun q : Fin 5 × Fin 4 × Fin 2 ↦ 4 * example1Beta q.1)
    292 (fun q ↦ by linarith [example1Beta_ge q.1]) c

/-- Non-degeneracy of state/measurement noise cross-correlation in `example1T1Model`:
`S⃗(t) ≠ 0`. -/
theorem example1T1_matVecS_ne_zero (p : I) (t : ℕ) :
    (example1T1Model p).matVecS t ≠ 0 := by
  refine matVecS_ne_zero_of_entry (example1T1Spec p) t 0 0 (4 * example1Beta 0)
    (by norm_num [example1T1Spec, example1Alpha, example1Beta]) ?_
  have hR := congrArg (fun M ↦ M ((0 : Fin 5), (0 : Fin 4), (0 : Fin 2))
    ((0 : Fin 5), (0 : Fin 4), (0 : Fin 2))) (example1T1_matVecR p t)
  simpa [Matrix.diagonal_apply_eq] using hR

/-- Joint intended-domain witness for `example1T1Model`: for any reception probability
`0 < p < 1` and every `t ≥ 1`, the 5-sensor correlated-noise 2D system `example1T1Model p` jointly
satisfies `S⃗(1) ≠ 0`, `(p : ℝ) < 1`, joint and cross-sensor `𝕋_1`-properness, automatic
invertibility of `Ω_1(s)` (`1 ≤ s ≤ t`), and full widely linear LLMS optimality of the reduced
`𝕋_1`-proper centralized fusion filter. -/
theorem example1_T1_joint_witness (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (t : ℕ) (ht : 1 ≤ t) :
    let P := canonicalMeasure (example1T1Spec p).prob
    let M := example1T1Model p
    M.matVecS 1 ≠ 0 ∧ (M.prob 0 1 0 0 : ℝ) < 1 ∧
    ((∀ r, IsJointlyT1Proper P M.state (M.availObs r)) ∧
      (∀ r₁ r₂, IsCrossT1Proper P (M.availObs r₁) (M.availObs r₂)) ∧
      (∀ t' s', IsSensorRowBlockDiagT1
        (pseudoCorr P (fun ω ↦ augVec (M.state t' ω)) (M.vecY s'))) ∧
      (∀ t' s', IsSensorBlockDiagT1 (pseudoCorr P (M.vecY t') (M.vecY s')))) ∧
    (∀ s, 1 ≤ s → s ≤ t → IsUnit (M.matOmegaK 1 (by decide) M.matPiK1 s)) ∧
    (IsLLMSProj P (M.state t) (M.stackedObsFull t)
        (M.hatXTkFil 1 (by decide) (by decide) M.matPiK1 t) ∧
      pseudoCorr P
        (fun ω ↦ M.state t ω - M.hatXTkFil 1 (by decide) (by decide) M.matPiK1 t ω)
        (fun ω ↦ M.state t ω - M.hatXTkFil 1 (by decide) (by decide) M.matPiK1 t ω) =
        M.matPTkFil 1 (by decide) (by decide) M.matPiK1 t ∧
      (∀ H : Matrix (Fin 2) (Fin t × Fin 5 × Fin 4 × Fin 2) Tessarine,
        mse P (M.state t) (M.hatXTkFil 1 (by decide) (by decide) M.matPiK1 t) ≤
          mse P (M.state t) (fun ω ↦ H *ᵥ M.stackedObsFull t ω)) ∧
      IsLLMSProj P (M.stateK 1 (by decide) (t + 1)) (M.stackedObsK 1 (by decide) t)
        (M.hatXKPred 1 (by decide) M.matPiK1 (t + 1)) ∧
      pseudoCorr P
        (fun ω ↦ M.stateK 1 (by decide) (t + 1) ω -
          M.hatXKPred 1 (by decide) M.matPiK1 (t + 1) ω)
        (fun ω ↦ M.stateK 1 (by decide) (t + 1) ω -
          M.hatXKPred 1 (by decide) M.matPiK1 (t + 1) ω) =
        M.matPKPred 1 (by decide) M.matPiK1 (t + 1)) := by
  dsimp only
  obtain ⟨hx0, hu, hv, huv⟩ := (example1T1Spec p).proper_T1_of_eq
    (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩)
  have hF : ∀ s, (example1T1Model p).F s 1 = 0 ∧ (example1T1Model p).F s 2 = 0 ∧
      (example1T1Model p).F s 3 = 0 := fun _ ↦ by
    simp [CanonicalSensorSpec.toModel_F, example1T1Spec]
  have hpEq : ∀ r s μ j, (example1T1Model p).prob r s μ j = (example1T1Model p).prob r s 0 j :=
    fun _ _ _ _ ↦ by simp [CanonicalSensorSpec.toModel_prob, example1T1Spec]
  have hpPos : ∀ s, 2 ≤ s → ∀ r ν j, 0 < ((example1T1Model p).prob r s ν j : ℝ) :=
    fun _ _ _ _ _ ↦ by simpa [CanonicalSensorSpec.toModel_prob, example1T1Spec] using hp0
  have hp1' : ((example1T1Model p).prob 0 1 0 0 : ℝ) < 1 := by
    simpa [CanonicalSensorSpec.toModel_prob, example1T1Spec] using hp1
  have hPhi : ∀ (s : ℕ) (a : Fin 1) (b : Fin 4) (i j : Fin 2), 1 ≤ b.val →
      barPhi ((example1T1Model p).F s) (Fin.castLE (by decide) a, i) (b, j) = 0 :=
    fun s a b i j hb ↦ (isBlockDiagT1_barPhi_iff ((example1T1Model p).F s)).2 (hF s)
      (Fin.castLE (by decide) a) b i j
      (by intro heq; have hval := congrArg Fin.val heq; simp at hval; omega)
  have hUnit := (example1T1Model p).isUnit_matOmegaK_of_posDef_noise 1 (by decide)
    (example1T1Model p).matPiK1 hPhi
    (fun s _ ↦ (example1T1Model p).matBarPiK_one_eq s (fun r μ j ↦ hpEq r s μ j))
    (fun s _ ↦ (example1T1Model p).matPiK1_isHermitian s)
    (fun _ ↦ 292) (fun _ _ ↦ by norm_num) (fun s _ c ↦ example1T1_matVecR_posDef p s c) hpPos t
  refine ⟨example1T1_matVecS_ne_zero p 1, hp1',
    (example1T1Model p).prop1_joint_T1 hx0 hu hF hv huv hpEq, hUnit,
    (example1T1Model p).theorem1_T1_proper_filter_of_posDef_noise hx0 hu hF hv huv hpEq
      (fun _ ↦ 292) (fun _ _ ↦ by norm_num) (fun s _ c ↦ example1T1_matVecR_posDef p s c)
      hpPos t ht⟩

/-- Concrete instantiation of `example1_T1_joint_witness` at uniform rate `p = 0.5`. -/
theorem example1_T1_case3_witness (t : ℕ) (ht : 1 ≤ t) :
    let P := canonicalMeasure (example1T1Spec probHalf).prob
    let M := example1T1Model probHalf
    M.matVecS 1 ≠ 0 ∧
    (∀ s, 1 ≤ s → s ≤ t → IsUnit (M.matOmegaK 1 (by decide) M.matPiK1 s)) ∧
    IsLLMSProj P (M.state t) (M.stackedObsFull t)
      (M.hatXTkFil 1 (by decide) (by decide) M.matPiK1 t) := by
  have h := example1_T1_joint_witness probHalf
    (by norm_num [probHalf]) (by norm_num [probHalf]) t ht
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Five-sensor 2D strictly `𝕋_2`-proper specification (`R = Fin 5`, `ι = Fin 2`):
- `F_1(t) = (0.3 + 0.3 η + 0.1 η' + 0.2 η'') I_2`, `F_2(t) = I_2` (genuinely semi-widely linear,
  so `barPhi (F t)` is `𝕋_2`-block-diagonal but not `𝕋_1`-block-diagonal), `F_3 = F_4 = 0`;
- `x(0)` real covariance with `d = 4`, `e = 3`, `f = 1.5` (strictly `𝕋_2`-proper since `d ≠ e`);
- private innovation `u₀(t)` real covariance with `a = 1`, `b = 2`, `c = -0.5`;
- mutually independent isotropic sensor noises `v^{(r)}(t)` with real covariance `β_r I` and
  coupling `α = (0.5, 0.3, 0.9, 0.6, 0.2)`;
- paired `𝕋_2` Bernoulli reception probabilities `p_r = p_{η'} = pr` and `p_η = p_{η''} = pEta`. -/
noncomputable def example1T2Spec (pr pEta : I) : CanonicalSensorSpec (Fin 5) (Fin 2) where
  F _ c := match c.val with
    | 0 => example1F1Coeff • (1 : Matrix (Fin 2) (Fin 2) Tessarine)
    | 1 => (1 : Matrix (Fin 2) (Fin 2) Tessarine)
    | _ => 0
  cX0 _ := ![Real.sqrt (11 / 4), 3 / 2, Real.sqrt (5 / 4), Real.sqrt (3 / 4)]
  cU0 _ := ![1 / 2, Real.sqrt (3 / 4), Real.sqrt (3 / 4), Real.sqrt (5 / 4)]
  cV r _ _ := Real.sqrt (example1Beta r) / Real.sqrt 2
  alpha := example1Alpha
  prob _ _ μ _ := match μ.val with
    | 0 => pr
    | 2 => pr
    | _ => pEta

/-- Concrete 5-sensor 2D strictly `𝕋_2`-proper `TessarinePacketDropoutModel`. -/
noncomputable abbrev example1T2Model (pr pEta : I) :
    TessarinePacketDropoutModel
      (canonicalMeasure (example1T2Spec pr pEta).prob) (Fin 5) (Fin 2) :=
  (example1T2Spec pr pEta).toModel

/-- Initial-state real covariance for `example1T2Spec`: `d = 4`, `e = 3`, `f = 3/2`. -/
theorem example1T2_realCorr_x0 (pr pEta : I) (μ ν : Fin 4) (i j : Fin 2) :
    realCorr (canonicalMeasure (example1T2Spec pr pEta).prob)
      (fun ω ↦ realVec ((example1T2Model pr pEta).x0 ω))
      (fun ω ↦ realVec ((example1T2Model pr pEta).x0 ω)) (μ, i) (ν, j) =
      if i = j then
        match μ.val, ν.val with
        | 0, 0 => 4 | 2, 2 => 4
        | 1, 1 => 3 | 3, 3 => 3
        | 0, 2 => 3 / 2 | 2, 0 => 3 / 2 | 1, 3 => 3 / 2 | 3, 1 => 3 / 2
        | _, _ => 0
      else 0 := by
  rw [CanonicalSensorSpec.toModel_x0, (example1T2Spec pr pEta).realCorr_x0Vec μ ν i j]
  by_cases hij : i = j
  · subst hij
    have h11 : Real.sqrt (11 / 4 : ℝ) ^ 2 = 11 / 4 := Real.sq_sqrt (by norm_num)
    have h5 : Real.sqrt (5 / 4 : ℝ) ^ 2 = 5 / 4 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt (3 / 4 : ℝ) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
    simp only [↓reduceIte, example1T2Spec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    fin_cases μ <;> fin_cases ν <;> simp only [h11, h5, h3] <;> norm_num
  · simp [hij]

/-- Private state-noise real covariance for `example1T2Spec`: `a = 1`, `b = 2`, `c = -1/2`. -/
theorem example1T2_realCorr_u0 (pr pEta : I) (t s : ℕ) (μ ν : Fin 4) (i j : Fin 2) :
    realCorr (canonicalMeasure (example1T2Spec pr pEta).prob)
      (fun ω ↦ realVec ((example1T2Spec pr pEta).u0Vec t ω))
      (fun ω ↦ realVec ((example1T2Spec pr pEta).u0Vec s ω)) (μ, i) (ν, j) =
      if t = s ∧ i = j then
        match μ.val, ν.val with
        | 0, 0 => 1 | 2, 2 => 1
        | 1, 1 => 2 | 3, 3 => 2
        | 0, 2 => -(1 / 2) | 2, 0 => -(1 / 2) | 1, 3 => -(1 / 2) | 3, 1 => -(1 / 2)
        | _, _ => 0
      else 0 := by
  rw [(example1T2Spec pr pEta).realCorr_u0Vec t s μ ν i j]
  by_cases hti : t = s ∧ i = j
  · rcases hti with ⟨rfl, rfl⟩
    have h3 : Real.sqrt (3 / 4 : ℝ) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
    have h5 : Real.sqrt (5 / 4 : ℝ) ^ 2 = 5 / 4 := Real.sq_sqrt (by norm_num)
    simp only [and_self, ↓reduceIte, example1T2Spec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    fin_cases μ <;> fin_cases ν <;> simp only [h3, h5] <;> norm_num
  · simp [hti]

/-- Strict `𝕋_2`-properness of `example1T2Model`: `x(0)` is not `𝕋_1`-proper because
`d = 4 ≠ 3 = e` yields a nonzero `E[x(0)_0 * x(0)_0]` (`Γ_{x x^*}(0, 0) ≠ 0`). -/
theorem example1T2_x0_not_T1Proper (pr pEta : I) :
    ¬ IsT1Proper (canonicalMeasure (example1T2Spec pr pEta).prob)
      (fun _ : Unit ↦ (example1T2Model pr pEta).x0) := by
  intro hT1
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) Tessarine ↦ M 0 0)
    (hT1 () () 1 (by decide))
  rw [Matrix.zero_apply] at h1
  have hL2 := (example1T2Model pr pEta).x0_L2
  have hre : rePart (pseudoCorr (canonicalMeasure (example1T2Spec pr pEta).prob)
      (example1T2Model pr pEta).x0
      (fun ω l ↦ conjAt 1 ((example1T2Model pr pEta).x0 ω l)) 0 0) = 2 := by
    have : Module.Finite ℝ Tessarine := Module.Finite.of_basis (Multicomplex.standardBasis ℝ 2)
    have : CompleteSpace Tessarine := FiniteDimensional.completeSpace ℝ Tessarine
    let reCLM : Tessarine →L[ℝ] ℝ :=
      { rePart with cont := LinearMap.continuous_of_finiteDimensional _ }
    rw [pseudoCorr_apply]
    have hcomm : reCLM (∫ ω, (example1T2Model pr pEta).x0 ω 0 *
        star (conjAt 1 ((example1T2Model pr pEta).x0 ω 0))
        ∂canonicalMeasure (example1T2Spec pr pEta).prob) =
        ∫ ω, reCLM ((example1T2Model pr pEta).x0 ω 0 *
          star (conjAt 1 ((example1T2Model pr pEta).x0 ω 0)))
          ∂canonicalMeasure (example1T2Spec pr pEta).prob :=
      (reCLM.integral_comp_comm
        (integrable_mul_star_of_memLp (hL2 0) ((hL2.conjAt 1) 0))).symm
    change reCLM _ = 2
    rw [hcomm]
    have hpt : ∀ ω, reCLM ((example1T2Model pr pEta).x0 ω 0 *
        star (conjAt 1 ((example1T2Model pr pEta).x0 ω 0))) =
        (realVec ((example1T2Model pr pEta).x0 ω) (0, 0) *
          realVec ((example1T2Model pr pEta).x0 ω) (0, 0) -
         realVec ((example1T2Model pr pEta).x0 ω) (1, 0) *
          realVec ((example1T2Model pr pEta).x0 ω) (1, 0)) +
        (realVec ((example1T2Model pr pEta).x0 ω) (2, 0) *
          realVec ((example1T2Model pr pEta).x0 ω) (2, 0) -
         realVec ((example1T2Model pr pEta).x0 ω) (3, 0) *
          realVec ((example1T2Model pr pEta).x0 ω) (3, 0)) := fun ω ↦ by
      have h1' : etaPrime * eta = etaDoublePrime := by rw [mul_comm, eta_mul_etaPrime]
      have h2' : etaDoublePrime * etaPrime = eta := by rw [mul_comm, etaPrime_mul_etaDoublePrime]
      set z := (example1T2Model pr pEta).x0 ω 0
      change rePart (z * star (conjAt 1 z)) = _
      rw [conjAt_one, tConj_eq_star, star_star]
      conv_lhs => rw [← mkTessarine_parts z]
      simp only [mkTessarine_def, realVec_apply, tessarinePart_zero, tessarinePart_one,
        tessarinePart_two, tessarinePart_three]
      simp only [add_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul,
        eta_mul_eta, etaPrime_mul_etaPrime, etaDoublePrime_mul_etaDoublePrime,
        eta_mul_etaPrime, etaPrime_mul_etaDoublePrime, etaDoublePrime_mul_eta,
        eta_mul_etaDoublePrime, h1', h2', smul_neg, map_add, map_neg, map_smul,
        show rePart (1 : Tessarine) = 1 by
          simpa [mkTessarine_def] using rePart_mkTessarine 1 0 0 0,
        show rePart eta = 0 by
          simpa [mkTessarine_def] using rePart_mkTessarine 0 1 0 0,
        show rePart etaPrime = 0 by
          simpa [mkTessarine_def] using rePart_mkTessarine 0 0 1 0,
        show rePart etaDoublePrime = 0 by
          simpa [mkTessarine_def] using rePart_mkTessarine 0 0 0 1]
      ring
    simp_rw [hpt]
    let f : Fin 4 → (CoinIdx (Fin 5) (Fin 2) → ℝ) → ℝ := fun μ ω ↦
      realVec ((example1T2Model pr pEta).x0 ω) (μ, 0) *
        realVec ((example1T2Model pr pEta).x0 ω) (μ, 0)
    have hi : ∀ μ : Fin 4, Integrable (f μ) (canonicalMeasure (example1T2Spec pr pEta).prob) :=
      fun μ ↦ (hL2.realVec (μ, 0)).integrable_mul (hL2.realVec (μ, 0))
    have h01 : Integrable (fun ω ↦ f 0 ω - f 1 ω)
        (canonicalMeasure (example1T2Spec pr pEta).prob) := (hi 0).sub (hi 1)
    have h23 : Integrable (fun ω ↦ f 2 ω - f 3 ω)
        (canonicalMeasure (example1T2Spec pr pEta).prob) := (hi 2).sub (hi 3)
    change ∫ ω, ((f 0 ω - f 1 ω) + (f 2 ω - f 3 ω))
      ∂canonicalMeasure (example1T2Spec pr pEta).prob = 2
    rw [integral_add h01 h23, integral_sub (hi 0) (hi 1), integral_sub (hi 2) (hi 3)]
    have hc : ∀ μ : Fin 4,
        ∫ ω, f μ ω ∂canonicalMeasure (example1T2Spec pr pEta).prob =
        realCorr (canonicalMeasure (example1T2Spec pr pEta).prob)
          (fun ω ↦ realVec ((example1T2Model pr pEta).x0 ω))
          (fun ω ↦ realVec ((example1T2Model pr pEta).x0 ω)) (μ, 0) (μ, 0) :=
      fun _ ↦ rfl
    rw [hc 0, hc 1, hc 2, hc 3,
      example1T2_realCorr_x0 pr pEta 0 0 0 0, example1T2_realCorr_x0 pr pEta 1 1 0 0,
      example1T2_realCorr_x0 pr pEta 2 2 0 0, example1T2_realCorr_x0 pr pEta 3 3 0 0]
    norm_num
  rw [h1, map_zero] at hre
  norm_num at hre

/-- Closed-form measurement-noise covariance `R⃗(s) = diag(4 β_r)` for `example1T2Model`. -/
theorem example1T2_matVecR (pr pEta : I) (s : ℕ) :
    (example1T2Model pr pEta).matVecR s =
      Matrix.diagonal fun q : Fin 5 × Fin 4 × Fin 2 ↦
        algebraMap ℝ Tessarine (4 * example1Beta q.1) := by
  rw [(example1T2Spec pr pEta).matVecR_eq_diagonal_of_isotropic
    (fun r ↦ Real.sqrt (example1Beta r)) (fun _ _ _ ↦ rfl) s]
  congr 1; funext q; rw [Real.sq_sqrt (le_of_lt (example1Beta_pos q.1))]

/-- Uniform positive-definiteness lower bound `R⃗(s) ⪰ 292 • I` for `example1T2Model`. -/
theorem example1T2_matVecR_posDef (pr pEta : I) (s : ℕ) (c : Fin 2) :
    (Multicomplex.matrixMapProjℂ 1 c
      ((example1T2Model pr pEta).matVecR s - (292 : ℝ) • 1)).PosSemidef := by
  rw [example1T2_matVecR pr pEta s]
  refine posSemidef_projℂ_real_diag_sub (fun q : Fin 5 × Fin 4 × Fin 2 ↦ 4 * example1Beta q.1)
    292 (fun q ↦ by linarith [example1Beta_ge q.1]) c

/-- Non-degeneracy of state/measurement noise cross-correlation in `example1T2Model`:
`S⃗(t) ≠ 0`. -/
theorem example1T2_matVecS_ne_zero (pr pEta : I) (t : ℕ) :
    (example1T2Model pr pEta).matVecS t ≠ 0 := by
  refine matVecS_ne_zero_of_entry (example1T2Spec pr pEta) t 0 0 (4 * example1Beta 0)
    (by norm_num [example1T2Spec, example1Alpha, example1Beta]) ?_
  have hR := congrArg (fun M ↦ M ((0 : Fin 5), (0 : Fin 4), (0 : Fin 2))
    ((0 : Fin 5), (0 : Fin 4), (0 : Fin 2))) (example1T2_matVecR pr pEta t)
  simpa [Matrix.diagonal_apply_eq] using hR

/-- Joint intended-domain witness for `example1T2Model`: for any strictly positive
`pr, pEta ∈ (0, 1]` with `pr ≠ pEta` and every `t ≥ 1`, the 5-sensor semi-widely linear system
`example1T2Model pr pEta` jointly witnesses strict `𝕋_2`-properness (`¬ IsT1Proper` on `x(0)`),
genuine semi-widely linear dynamics (`F_2(0) ≠ 0`), distinct paired component dropout rates
(`p_r ≠ p_η`), nontrivial noise cross-correlation (`S⃗(1) ≠ 0`), joint and cross-sensor
`𝕋_2`-properness, and full widely linear LLMS optimality of the reduced `𝕋_2`-proper filter. -/
theorem example1_T2_joint_witness (pr pEta : I) (hpr : 0 < (pr : ℝ)) (hpEta : 0 < (pEta : ℝ))
    (hne : pr ≠ pEta) (t : ℕ) (ht : 1 ≤ t) :
    let P := canonicalMeasure (example1T2Spec pr pEta).prob
    let M := example1T2Model pr pEta
    ¬ IsT1Proper P (fun _ : Unit ↦ M.x0) ∧ M.F 0 1 ≠ 0 ∧
    M.prob 0 2 0 0 ≠ M.prob 0 2 1 0 ∧ M.matVecS 1 ≠ 0 ∧
    ((∀ r, IsJointlyT2Proper P M.state (M.availObs r)) ∧
      (∀ r₁ r₂, IsCrossT2Proper P (M.availObs r₁) (M.availObs r₂)) ∧
      (∀ t' s', IsSensorRowBlockDiagT2
        (pseudoCorr P (fun ω ↦ augVec (M.state t' ω)) (M.vecY s'))) ∧
      (∀ t' s', IsSensorBlockDiagT2 (pseudoCorr P (M.vecY t') (M.vecY s')))) ∧
    (IsLLMSProj P (M.state t) (M.stackedObsFull t)
        (M.hatXTkFil 2 (by decide) (by decide) M.matPiK2 t) ∧
      pseudoCorr P
        (fun ω ↦ M.state t ω - M.hatXTkFil 2 (by decide) (by decide) M.matPiK2 t ω)
        (fun ω ↦ M.state t ω - M.hatXTkFil 2 (by decide) (by decide) M.matPiK2 t ω) =
        M.matPTkFil 2 (by decide) (by decide) M.matPiK2 t ∧
      (∀ H : Matrix (Fin 2) (Fin t × Fin 5 × Fin 4 × Fin 2) Tessarine,
        mse P (M.state t) (M.hatXTkFil 2 (by decide) (by decide) M.matPiK2 t) ≤
          mse P (M.state t) (fun ω ↦ H *ᵥ M.stackedObsFull t ω)) ∧
      IsLLMSProj P (M.stateK 2 (by decide) (t + 1)) (M.stackedObsK 2 (by decide) t)
        (M.hatXKPred 2 (by decide) M.matPiK2 (t + 1)) ∧
      pseudoCorr P
        (fun ω ↦ M.stateK 2 (by decide) (t + 1) ω -
          M.hatXKPred 2 (by decide) M.matPiK2 (t + 1) ω)
        (fun ω ↦ M.stateK 2 (by decide) (t + 1) ω -
          M.hatXKPred 2 (by decide) M.matPiK2 (t + 1) ω) =
        M.matPKPred 2 (by decide) M.matPiK2 (t + 1)) := by
  dsimp only
  have hX0 : ∀ i : Fin 2, (example1T2Spec pr pEta).cX0 i 0 ^ 2 -
      (example1T2Spec pr pEta).cX0 i 2 ^ 2 =
      (example1T2Spec pr pEta).cX0 i 1 ^ 2 - (example1T2Spec pr pEta).cX0 i 3 ^ 2 := by
    intro _
    simp only [example1T2Spec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hU0 : ∀ i : Fin 2, (example1T2Spec pr pEta).cU0 i 0 ^ 2 -
      (example1T2Spec pr pEta).cU0 i 2 ^ 2 =
      (example1T2Spec pr pEta).cU0 i 1 ^ 2 - (example1T2Spec pr pEta).cU0 i 3 ^ 2 := by
    intro _
    simp only [example1T2Spec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨hx0, hu, hv, huv⟩ :=
    (example1T2Spec pr pEta).proper_T2_of_sq_sub_eq hX0 hU0 (fun _ _ ↦ rfl)
  have hF : ∀ s, (example1T2Model pr pEta).F s 2 = 0 ∧ (example1T2Model pr pEta).F s 3 = 0 :=
    fun _ ↦ by simp [CanonicalSensorSpec.toModel_F, example1T2Spec]
  have hF1 : (example1T2Model pr pEta).F 0 1 ≠ 0 := by
    intro h0
    rw [CanonicalSensorSpec.toModel_F] at h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) Tessarine ↦ M 0 0) h0
    simp [example1T2Spec] at h00
  have hp02 : ∀ r s j, (example1T2Model pr pEta).prob r s 2 j =
      (example1T2Model pr pEta).prob r s 0 j := fun _ _ _ ↦ by
    simp [CanonicalSensorSpec.toModel_prob, example1T2Spec]
  have hp13 : ∀ r s j, (example1T2Model pr pEta).prob r s 3 j =
      (example1T2Model pr pEta).prob r s 1 j := fun _ _ _ ↦ by
    simp [CanonicalSensorSpec.toModel_prob, example1T2Spec]
  have hne' : (example1T2Model pr pEta).prob 0 2 0 0 ≠
      (example1T2Model pr pEta).prob 0 2 1 0 := by
    simpa [CanonicalSensorSpec.toModel_prob, example1T2Spec] using hne
  have hpPos : ∀ s, 2 ≤ s → ∀ r ν j, 0 < ((example1T2Model pr pEta).prob r s ν j : ℝ) := by
    intro _ _ _ ν _
    rw [CanonicalSensorSpec.toModel_prob]
    fin_cases ν
    · exact hpr
    · exact hpEta
    · exact hpr
    · exact hpEta
  refine ⟨example1T2_x0_not_T1Proper pr pEta, hF1, hne',
    example1T2_matVecS_ne_zero pr pEta 1,
    (example1T2Model pr pEta).prop1_joint_T2 hx0 hu hF hv huv hp02 hp13,
    (example1T2Model pr pEta).theorem1_T2_proper_filter_of_posDef_noise hx0 hu hF hv huv hp02 hp13
      (fun _ ↦ 292) (fun _ _ ↦ by norm_num) (fun s _ c ↦ example1T2_matVecR_posDef pr pEta s c)
      hpPos t ht⟩

/-- Concrete instantiation of `example1_T2_joint_witness` at
`p_r = p_{η'} = 0.3` and `p_η = p_{η''} = 0.4`. -/
theorem example1_T2_case7_witness (t : ℕ) (ht : 1 ≤ t) :
    let P := canonicalMeasure (example1T2Spec probThreeTenths probFourTenths).prob
    let M := example1T2Model probThreeTenths probFourTenths
    ¬ IsT1Proper P (fun _ : Unit ↦ M.x0) ∧ M.matVecS 1 ≠ 0 ∧
    IsLLMSProj P (M.state t) (M.stackedObsFull t)
      (M.hatXTkFil 2 (by decide) (by decide) M.matPiK2 t) := by
  have hne : probThreeTenths ≠ probFourTenths := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [probThreeTenths, probFourTenths, unitProb] at hv
  have h := example1_T2_joint_witness probThreeTenths probFourTenths
    (by norm_num [probThreeTenths]) (by norm_num [probFourTenths]) hne t ht
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.1⟩

end Example1Models

section Example2MotionModel

/-- Transition matrix `F₁ = [[1, 0.04], [0, 1]]` (`0.04 = 1/25`) for the 2D motion model. -/
noncomputable def example2F1 : Matrix (Fin 2) (Fin 2) Tessarine :=
  !![1, algebraMap ℝ Tessarine (1 / 25); 0, 1]

/-- Real input-coupling matrix `B = [[0.0008, 0], [0.04, 0]]` mapping `[ϖ(t), 0]ᵀ` to the
rank-1 2D driving noise `[0.0008, 0.04]ᵀ ϖ(t)`. -/
noncomputable def example2BReal : Matrix (Fin 2) (Fin 2) ℝ :=
  !![8 / 10000, 0; 1 / 25, 0]

/-- Tessarine-lifted input-coupling matrix `B_𝕋 = algebraMap ℝ 𝕋 (B)`. -/
noncomputable def example2B : Matrix (Fin 2) (Fin 2) Tessarine :=
  example2BReal.map (algebraMap ℝ Tessarine)

/-- Base `CanonicalSensorSpec Unit (Fin 2)` providing the probability space, initial state
`x(0) = 0`, scalar driving white noise `ϖ(t)` in coordinate `0` of `u0Vec t`, and independent 2D
observation noise `v(t)` for the 2D motion model. -/
noncomputable def example2BaseSpec (prob : Unit → ℕ → Fin 4 → Fin 2 → I) :
    CanonicalSensorSpec Unit (Fin 2) where
  F _ c := match c.val with
    | 0 => example2F1
    | _ => 0
  cX0 _ _ := 0
  cU0 i := match i.val with
    | 0 => ![Real.sqrt (5 / 2), Real.sqrt (5 / 2), Real.sqrt (1 / 2), Real.sqrt (1 / 2)]
    | _ => 0
  cV _ _ := ![Real.sqrt (33 / 10), Real.sqrt (33 / 10), Real.sqrt (16 / 5), Real.sqrt (16 / 5)]
  alpha _ := 0
  prob := prob

/-- Scalar driving white noise `ϖ(t)` of the 2D motion model. -/
noncomputable def example2Varpi (prob : Unit → ℕ → Fin 4 → Fin 2 → I) (t : ℕ)
    (ω : CoinIdx Unit (Fin 2) → ℝ) : Tessarine :=
  (example2BaseSpec prob).u0Vec t ω 0

/-- Rank-1 2D state noise `u(t) = [0.0008, 0.04]ᵀ ϖ(t) = B *ᵥ u_raw(t)`. -/
noncomputable def example2U (prob : Unit → ℕ → Fin 4 → Fin 2 → I) (t : ℕ)
    (ω : CoinIdx Unit (Fin 2) → ℝ) : Fin 2 → Tessarine :=
  example2B *ᵥ (example2BaseSpec prob).u0Vec t ω

private lemma example2U_eq_vec (prob : Unit → ℕ → Fin 4 → Fin 2 → I) (t : ℕ)
    (ω : CoinIdx Unit (Fin 2) → ℝ) :
    example2U prob t ω =
      ![algebraMap ℝ Tessarine (8 / 10000) * example2Varpi prob t ω,
        algebraMap ℝ Tessarine (1 / 25) * example2Varpi prob t ω] := by
  funext i
  fin_cases i <;>
    simp [example2U, example2B, example2BReal, example2Varpi, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, mkTessarine_def]

private lemma augVec_example2B_mulVec (z : Fin 2 → Tessarine) :
    augVec (example2B *ᵥ z) =
      ((1 : Matrix (Fin 4) (Fin 4) Tessarine) ⊗ₖ example2B) *ᵥ augVec z := by
  funext ⟨a, i⟩
  simp only [augVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte, one_mul, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfix : conjAt a (example2B i j) = example2B i j := by
      simp only [example2B, Matrix.map_apply, algebraMap_eq_mkTessarine]
      fin_cases a <;> simp
    rw [hfix]
  · intro b _ hba
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Ne.symm hba]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private lemma example2BaseSpec_prob (prob : Unit → ℕ → Fin 4 → Fin 2 → I) :
    (example2BaseSpec prob).prob = prob := rfl

private lemma example2BaseSpec_u_eq_u0Vec (prob : Unit → ℕ → Fin 4 → Fin 2 → I) (t : ℕ) :
    (example2BaseSpec prob).toModel.u t = (example2BaseSpec prob).u0Vec t := by
  funext ω i
  rw [CanonicalSensorSpec.toModel_u, CanonicalSensorSpec.uVec_apply]
  simp [example2BaseSpec]

private lemma example2U_L2 (prob : Unit → ℕ → Fin 4 → Fin 2 → I) (t : ℕ) :
    IsL2 (canonicalMeasure prob) (example2U prob t) := by
  have hu0 : IsL2 (canonicalMeasure prob) ((example2BaseSpec prob).u0Vec t) := by
    rw [← example2BaseSpec_u_eq_u0Vec prob t]
    exact (example2BaseSpec prob).toModel.u_L2 t
  exact hu0.mulVec example2B

private lemma example2U_meas (prob : Unit → ℕ → Fin 4 → Fin 2 → I) (t : ℕ) :
    Measurable (example2U prob t) := by
  have hu0 : Measurable ((example2BaseSpec prob).u0Vec t) := by
    rw [← example2BaseSpec_u_eq_u0Vec prob t]
    exact (example2BaseSpec prob).toModel.u_meas t
  have hvarpi : Measurable (example2Varpi prob t) := (measurable_pi_apply (0 : Fin 2)).comp hu0
  refine Measurable.of_eval fun i ↦ ?_
  have heq : (fun ω ↦ example2U prob t ω i) = fun ω ↦
      ![algebraMap ℝ Tessarine (8 / 10000) * example2Varpi prob t ω,
        algebraMap ℝ Tessarine (1 / 25) * example2Varpi prob t ω] i :=
    funext fun ω ↦ congrFun (example2U_eq_vec prob t ω) i
  rw [heq]
  fin_cases i <;> exact (continuous_const_mul _).measurable.comp hvarpi

private lemma example2U_mean (prob : Unit → ℕ → Fin 4 → Fin 2 → I) (t : ℕ) :
    expVec (canonicalMeasure prob) (example2U prob t) = 0 := by
  have : Module.Finite ℝ Tessarine := Module.Finite.of_basis (Multicomplex.standardBasis ℝ 2)
  have : CompleteSpace Tessarine := FiniteDimensional.completeSpace ℝ Tessarine
  have hu0_mean : expVec (canonicalMeasure prob) ((example2BaseSpec prob).u0Vec t) = 0 := by
    rw [← example2BaseSpec_u_eq_u0Vec prob t]
    exact (example2BaseSpec prob).toModel.u_mean t
  have hu0_L2 : IsL2 (canonicalMeasure prob) ((example2BaseSpec prob).u0Vec t) := by
    rw [← example2BaseSpec_u_eq_u0Vec prob t]
    exact (example2BaseSpec prob).toModel.u_L2 t
  have hmul_zero : ∀ c : Tessarine,
      ∫ ω, c * example2Varpi prob t ω ∂canonicalMeasure prob = 0 := fun c ↦ by
    let lCLM : Tessarine →L[ℝ] Tessarine :=
      { LinearMap.mulLeft ℝ c with cont := LinearMap.continuous_of_finiteDimensional _ }
    have hint : Integrable (example2Varpi prob t) (canonicalMeasure prob) :=
      (hu0_L2 0).integrable (by norm_num)
    have h0 : ∫ ω, example2Varpi prob t ω ∂canonicalMeasure prob = 0 := congrFun hu0_mean 0
    change ∫ ω, lCLM (example2Varpi prob t ω) ∂canonicalMeasure prob = 0
    rw [lCLM.integral_comp_comm hint, h0, map_zero]
  funext i
  change ∫ ω, example2U prob t ω i ∂canonicalMeasure prob = 0
  simp_rw [example2U_eq_vec]
  fin_cases i <;> exact hmul_zero _

/-- Concrete `TessarinePacketDropoutModel` for the 2D motion system, with transition matrix
`F₁ = [[1, 0.04], [0, 1]]`, `x(0) = 0`, rank-1 driving state noise `u(t) = [0.0008, 0.04]ᵀ ϖ(t)`,
and independent 2D single-sensor observation noise `v(t)`. -/
noncomputable def example2Model (prob : Unit → ℕ → Fin 4 → Fin 2 → I) :
    TessarinePacketDropoutModel (canonicalMeasure prob) Unit (Fin 2) where
  F := (example2BaseSpec prob).F
  x0 := (example2BaseSpec prob).x0Vec
  u := example2U prob
  v := (example2BaseSpec prob).vVec
  gamma := (example2BaseSpec prob).gammaVec
  prob := prob
  x0_meas := by
    simpa [CanonicalSensorSpec.toModel_x0] using (example2BaseSpec prob).toModel.x0_meas
  u_meas := example2U_meas prob
  v_meas r t := by
    simpa [CanonicalSensorSpec.toModel_v] using (example2BaseSpec prob).toModel.v_meas r t
  gamma_meas r t := by
    simpa [CanonicalSensorSpec.toModel_gamma] using (example2BaseSpec prob).toModel.gamma_meas r t
  x0_L2 := by
    simpa [CanonicalSensorSpec.toModel_x0, example2BaseSpec_prob] using
      (example2BaseSpec prob).toModel.x0_L2
  u_L2 := example2U_L2 prob
  v_L2 r t := by
    simpa [CanonicalSensorSpec.toModel_v, example2BaseSpec_prob] using
      (example2BaseSpec prob).toModel.v_L2 r t
  x0_mean := by
    simpa [CanonicalSensorSpec.toModel_x0, example2BaseSpec_prob] using
      (example2BaseSpec prob).toModel.x0_mean
  u_mean := example2U_mean prob
  v_mean r t := by
    simpa [CanonicalSensorSpec.toModel_v, example2BaseSpec_prob] using
      (example2BaseSpec prob).toModel.v_mean r t
  u_white t s hts := by
    have hu0L2 : ∀ k, IsL2 (canonicalMeasure prob) ((example2BaseSpec prob).u0Vec k) := fun k ↦ by
      rw [← example2BaseSpec_u_eq_u0Vec prob k]; exact (example2BaseSpec prob).toModel.u_L2 k
    simp_rw [example2U, augVec_example2B_mulVec]
    rw [pseudoCorr_mulVec_left _ (hu0L2 t).augVec ((hu0L2 s).augVec.mulVec _),
      pseudoCorr_mulVec_right _ (hu0L2 t).augVec (hu0L2 s).augVec]
    have hw := (example2BaseSpec prob).toModel.u_white t s hts
    rw [example2BaseSpec_u_eq_u0Vec, example2BaseSpec_u_eq_u0Vec, example2BaseSpec_prob] at hw
    rw [hw, Matrix.zero_mul, Matrix.mul_zero]
  v_white r₁ r₂ t s hrts := by
    simpa [CanonicalSensorSpec.toModel_v, example2BaseSpec_prob] using
      (example2BaseSpec prob).toModel.v_white r₁ r₂ t s hrts
  uv_white r t s hts := by
    have hu0L2 : IsL2 (canonicalMeasure prob) ((example2BaseSpec prob).u0Vec t) := by
      rw [← example2BaseSpec_u_eq_u0Vec prob t]; exact (example2BaseSpec prob).toModel.u_L2 t
    have hvL2 : IsL2 (canonicalMeasure prob) ((example2BaseSpec prob).vVec r s) := by
      simpa [CanonicalSensorSpec.toModel_v, example2BaseSpec_prob] using
        (example2BaseSpec prob).toModel.v_L2 r s
    simp_rw [example2U, augVec_example2B_mulVec]
    rw [pseudoCorr_mulVec_left _ hu0L2.augVec hvL2.augVec]
    have hw := (example2BaseSpec prob).toModel.uv_white r t s hts
    rw [example2BaseSpec_u_eq_u0Vec, CanonicalSensorSpec.toModel_v, example2BaseSpec_prob] at hw
    rw [hw, Matrix.mul_zero]
  x0_orth_u t := by
    have hu0L2 : IsL2 (canonicalMeasure prob) ((example2BaseSpec prob).u0Vec t) := by
      rw [← example2BaseSpec_u_eq_u0Vec prob t]; exact (example2BaseSpec prob).toModel.u_L2 t
    have hx0L2 : IsL2 (canonicalMeasure prob) ((example2BaseSpec prob).x0Vec) := by
      simpa [CanonicalSensorSpec.toModel_x0, example2BaseSpec_prob] using
        (example2BaseSpec prob).toModel.x0_L2
    simp_rw [example2U, augVec_example2B_mulVec]
    rw [pseudoCorr_mulVec_right _ hx0L2.augVec hu0L2.augVec]
    have hw := (example2BaseSpec prob).toModel.x0_orth_u t
    rw [CanonicalSensorSpec.toModel_x0, example2BaseSpec_u_eq_u0Vec, example2BaseSpec_prob] at hw
    rw [hw, Matrix.zero_mul]
  x0_orth_v r t := by
    simpa [CanonicalSensorSpec.toModel_x0, CanonicalSensorSpec.toModel_v,
      example2BaseSpec_prob] using (example2BaseSpec prob).toModel.x0_orth_v r t
  gamma_law r t μ j := by
    simpa [CanonicalSensorSpec.toModel_gamma, CanonicalSensorSpec.toModel_prob,
      example2BaseSpec_prob] using (example2BaseSpec prob).toModel.gamma_law r t μ j
  gamma_iIndep := by
    simpa [CanonicalSensorSpec.toModel_gamma, example2BaseSpec_prob] using
      (example2BaseSpec prob).toModel.gamma_iIndep
  gamma_indep_signals := by
    have hbase := (example2BaseSpec prob).toModel.gamma_indep_signals
    simp only [CanonicalSensorSpec.toModel_gamma, CanonicalSensorSpec.toModel_x0,
      CanonicalSensorSpec.toModel_v, example2BaseSpec_u_eq_u0Vec, example2BaseSpec_prob] at hbase
    let lift :
        ((Fin 2 → Tessarine) × (ℕ → Fin 2 → Tessarine) × (Unit → ℕ → Fin 2 → Tessarine)) →
        ((Fin 2 → Tessarine) × (ℕ → Fin 2 → Tessarine) × (Unit → ℕ → Fin 2 → Tessarine)) :=
      fun q ↦ (q.1, fun t ↦ example2B *ᵥ q.2.1 t, q.2.2)
    have hlift : Measurable lift := by
      refine measurable_fst.prodMk
        ((Measurable.of_eval fun t ↦ Measurable.of_eval fun i ↦ ?_).prodMk
          (measurable_snd.comp measurable_snd))
      have heq : (fun q : (Fin 2 → Tessarine) × (ℕ → Fin 2 → Tessarine) ×
          (Unit → ℕ → Fin 2 → Tessarine) ↦ (example2B *ᵥ q.2.1 t) i) =
          fun q ↦ ![algebraMap ℝ Tessarine (8 / 10000) * q.2.1 t 0,
            algebraMap ℝ Tessarine (1 / 25) * q.2.1 t 0] i := by
        funext q
        fin_cases i <;>
          simp [example2B, example2BReal, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            mkTessarine_def]
      rw [heq]
      have hq0 : Measurable (fun q : (Fin 2 → Tessarine) × (ℕ → Fin 2 → Tessarine) ×
          (Unit → ℕ → Fin 2 → Tessarine) ↦ q.2.1 t 0) :=
        (measurable_pi_apply (0 : Fin 2)).comp
          ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd))
      fin_cases i <;> exact (continuous_const_mul _).measurable.comp hq0
    have hcomp := hbase.comp measurable_id hlift
    have heq : (lift ∘ fun ω ↦ ((example2BaseSpec prob).x0Vec ω,
        fun t ↦ (example2BaseSpec prob).u0Vec t ω,
        fun r t ↦ (example2BaseSpec prob).vVec r t ω)) =
        fun ω ↦ ((example2BaseSpec prob).x0Vec ω,
          fun t ↦ example2U prob t ω,
          fun r t ↦ (example2BaseSpec prob).vVec r t ω) := rfl
    simpa only [Function.id_comp, heq] using hcomp

/-- Real covariance matrix of the scalar driving noise `ϖ(t)` in `example2Model`:
`[[3, 0, 2, 0], [0, 3, 0, 2], [2, 0, 3, 0], [0, 2, 0, 3]] δ_{t,s}`. -/
theorem example2_realCorr_varpi (prob : Unit → ℕ → Fin 4 → Fin 2 → I)
    (t s : ℕ) (μ ν : Fin 4) :
    realCorr (canonicalMeasure prob)
      (fun ω ↦ realVec (fun _ : Unit ↦ example2Varpi prob t ω))
      (fun ω ↦ realVec (fun _ : Unit ↦ example2Varpi prob s ω)) (μ, ()) (ν, ()) =
      if t = s then
        match μ.val, ν.val with
        | 0, 0 => 3 | 2, 2 => 3 | 1, 1 => 3 | 3, 3 => 3
        | 0, 2 => 2 | 2, 0 => 2 | 1, 3 => 2 | 3, 1 => 2
        | _, _ => 0
      else 0 := by
  have h := (example2BaseSpec prob).realCorr_u0Vec t s μ ν 0 0
  rw [example2BaseSpec_prob] at h
  change realCorr (canonicalMeasure prob)
    (fun ω ↦ realVec ((example2BaseSpec prob).u0Vec t ω))
    (fun ω ↦ realVec ((example2BaseSpec prob).u0Vec s ω)) (μ, 0) (ν, 0) = _
  rw [h]
  have h52 : Real.sqrt (5 / 2 : ℝ) ^ 2 = 5 / 2 := Real.sq_sqrt (by norm_num)
  have h12 : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  by_cases hts : t = s
  · subst hts
    simp only [and_self, ↓reduceIte, example2BaseSpec, Fin.val_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    fin_cases μ <;> fin_cases ν <;> simp only [h52, h12] <;> norm_num
  · simp [hts]

/-- Real covariance matrix of the 2D observation noise `v(t)` in `example2Model`: independent
components with `[[6.5, 0, 0.1, 0], [0, 6.5, 0, 0.1], [0.1, 0, 6.5, 0],
[0, 0.1, 0, 6.5]] δ_{t,s}`. -/
theorem example2_realCorr_v (prob : Unit → ℕ → Fin 4 → Fin 2 → I)
    (t s : ℕ) (μ ν : Fin 4) (i j : Fin 2) :
    realCorr (canonicalMeasure prob)
      (fun ω ↦ realVec ((example2Model prob).v () t ω))
      (fun ω ↦ realVec ((example2Model prob).v () s ω)) (μ, i) (ν, j) =
      if t = s ∧ i = j then
        match μ.val, ν.val with
        | 0, 0 => 65 / 10 | 2, 2 => 65 / 10 | 1, 1 => 65 / 10 | 3, 3 => 65 / 10
        | 0, 2 => 1 / 10 | 2, 0 => 1 / 10 | 1, 3 => 1 / 10 | 3, 1 => 1 / 10
        | _, _ => 0
      else 0 := by
  have h := (example2BaseSpec prob).realCorr_vVec () t s μ ν i j
  rw [example2BaseSpec_prob] at h
  change realCorr (canonicalMeasure prob)
    (fun ω ↦ realVec ((example2BaseSpec prob).vVec () t ω))
    (fun ω ↦ realVec ((example2BaseSpec prob).vVec () s ω)) (μ, i) (ν, j) = _
  rw [h]
  have h33 : Real.sqrt (33 / 10 : ℝ) ^ 2 = 33 / 10 := Real.sq_sqrt (by norm_num)
  have h16 : Real.sqrt (16 / 5 : ℝ) ^ 2 = 16 / 5 := Real.sq_sqrt (by norm_num)
  by_cases hti : t = s ∧ i = j
  · rcases hti with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, example2BaseSpec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    fin_cases μ <;> fin_cases ν <;> simp only [h33, h16] <;> norm_num
  · simp [hti]

/-- Closed-form measurement-noise covariance `R⃗(s)` for `example2Model`: diagonal with entries
`26 ± 0.4 η'` (`4 * 6.5 = 26`, `4 * 0.1 = 2/5`). -/
theorem example2_matVecR (prob : Unit → ℕ → Fin 4 → Fin 2 → I) (s : ℕ) :
    (example2Model prob).matVecR s =
      Matrix.diagonal fun p : Unit × Fin 4 × Fin 2 ↦
        if p.2.1 = 0 ∨ p.2.1 = 1 then
          mkTessarine 26 0 (2 / 5) 0
        else
          mkTessarine 26 0 (-(2 / 5)) 0 := by
  have hdiag := pseudoCorr_augVec_of_T1_pattern
    ((example2Model prob).v_L2 () s) (65 / 10) (1 / 10)
    (fun μ ν i j ↦ by
      rw [example2_realCorr_v prob s s μ ν i j]
      by_cases hij : i = j
      · subst hij; simp only [and_self, ↓reduceIte]; fin_cases μ <;> fin_cases ν <;> rfl
      · simp [hij])
  refine Matrix.ext fun ⟨r₁, a, i⟩ ⟨r₂, b, j⟩ ↦ ?_
  cases r₁; cases r₂
  have hentry : (example2Model prob).matVecR s ((), a, i) ((), b, j) =
      pseudoCorr (canonicalMeasure prob)
        (fun ω ↦ augVec ((example2Model prob).v () s ω))
        (fun ω ↦ augVec ((example2Model prob).v () s ω)) (a, i) (b, j) := rfl
  rw [hentry, hdiag]
  by_cases h : (a, i) = (b, j)
  · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
    simp only [Matrix.diagonal_apply_eq]
    split_ifs <;> congr 1 <;> norm_num
  · have hne : (((), a, i) : Unit × Fin 4 × Fin 2) ≠ ((), b, j) := fun heq ↦
      h (Prod.ext_iff.mp heq).2
    simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ hne]

/-- Uniform positive-definiteness lower bound `R⃗(s) ⪰ 25 • I` (`26 ± 0.4 ≥ 25 > 0`) for
`example2Model`. -/
theorem example2_matVecR_posDef (prob : Unit → ℕ → Fin 4 → Fin 2 → I) (s : ℕ) (c : Fin 2) :
    (Multicomplex.matrixMapProjℂ 1 c
      ((example2Model prob).matVecR s - (25 : ℝ) • 1)).PosSemidef := by
  rw [example2_matVecR prob s, matrixMapProjℂ_diagonal_sub_smul_one]
  let d : Unit × Fin 4 × Fin 2 → ℝ := fun p ↦
    match c.val with
    | 0 => if p.2.1 = 0 ∨ p.2.1 = 1 then 3 / 5 else 7 / 5
    | _ => if p.2.1 = 0 ∨ p.2.1 = 1 then 7 / 5 else 3 / 5
  have heq : (Matrix.diagonal fun p : Unit × Fin 4 × Fin 2 ↦
      Multicomplex.projℂ 1 c (if p.2.1 = 0 ∨ p.2.1 = 1 then
        mkTessarine 26 0 (2 / 5) 0 else mkTessarine 26 0 (-(2 / 5)) 0) - ((25 : ℝ) : ℂ)) =
      Matrix.diagonal fun p : Unit × Fin 4 × Fin 2 ↦ (d p : ℂ) := by
    ext p q
    by_cases h : p = q
    · subst h
      simp only [Matrix.diagonal_apply_eq, d]
      fin_cases c <;> split_ifs <;> (apply Complex.ext <;> simp; norm_num)
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [heq]
  refine posSemidef_diagonal_of_nonneg d fun p ↦ ?_
  fin_cases c <;> dsimp only [d] <;> split_ifs <;> norm_num

private lemma example2_proper_T1 (prob : Unit → ℕ → Fin 4 → Fin 2 → I) :
    IsT1Proper (canonicalMeasure prob) (fun _ : Unit ↦ (example2Model prob).x0) ∧
    IsT1Proper (canonicalMeasure prob) (example2Model prob).u ∧
    (∀ r, IsT1Proper (canonicalMeasure prob) ((example2Model prob).v r)) ∧
    (∀ r, IsCrossT1Proper (canonicalMeasure prob) (example2Model prob).u
      ((example2Model prob).v r)) := by
  obtain ⟨hx0, hu0, hv, huv0⟩ := (example2BaseSpec prob).proper_T1_of_eq
    (fun _ ↦ ⟨rfl, rfl⟩)
    (fun i ↦ by fin_cases i <;> exact ⟨rfl, rfl⟩)
    (fun _ _ ↦ ⟨rfl, rfl⟩)
  have huEq : (example2BaseSpec prob).toModel.u = (example2BaseSpec prob).u0Vec :=
    funext (example2BaseSpec_u_eq_u0Vec prob)
  simp only [CanonicalSensorSpec.toModel_x0, CanonicalSensorSpec.toModel_v,
    huEq, example2BaseSpec_prob] at hx0 hu0 hv huv0
  have hu0L2 : ∀ t, IsL2 (canonicalMeasure prob) ((example2BaseSpec prob).u0Vec t) := fun t ↦ by
    rw [← example2BaseSpec_u_eq_u0Vec prob t]; exact (example2BaseSpec prob).toModel.u_L2 t
  have hvL2 : ∀ r s, IsL2 (canonicalMeasure prob) ((example2BaseSpec prob).vVec r s) :=
    fun r s ↦ by
      simpa [CanonicalSensorSpec.toModel_v, example2BaseSpec_prob] using
        (example2BaseSpec prob).toModel.v_L2 r s
  have hkron : IsBlockDiagT1 ((1 : Matrix (Fin 4) (Fin 4) Tessarine) ⊗ₖ example2B) := by
    intro a' b' i' j' hab'
    have hne : a' ≠ b' := hab'
    change (1 : Matrix (Fin 4) (Fin 4) Tessarine) a' b' * example2B i' j' = 0
    rw [Matrix.one_apply_ne hne, zero_mul]
  have hu : IsT1Proper (canonicalMeasure prob) (example2Model prob).u := by
    rw [isT1Proper_iff_augVec_blockDiag (example2Model prob).u_L2]
    intro t s a b i j hab
    change pseudoCorr (canonicalMeasure prob)
      (fun ω ↦ augVec (example2U prob t ω))
      (fun ω ↦ augVec (example2U prob s ω)) (a, i) (b, j) = 0
    simp_rw [example2U, augVec_example2B_mulVec]
    rw [pseudoCorr_mulVec_left _ (hu0L2 t).augVec ((hu0L2 s).augVec.mulVec _),
      pseudoCorr_mulVec_right _ (hu0L2 t).augVec (hu0L2 s).augVec, ← Matrix.mul_assoc]
    have hblk : IsBlockDiagT1 (pseudoCorr (canonicalMeasure prob)
        (fun ω ↦ augVec ((example2BaseSpec prob).u0Vec t ω))
        (fun ω ↦ augVec ((example2BaseSpec prob).u0Vec s ω))) :=
      (isT1Proper_iff_augVec_blockDiag hu0L2).1 hu0 t s
    have hkronH : IsBlockDiagT1 ((1 : Matrix (Fin 4) (Fin 4) Tessarine) ⊗ₖ example2B)ᴴ := by
      intro a' b' i' j' hab'
      rw [Matrix.conjTranspose_apply, hkron b' a' j' i' (Ne.symm hab'), star_zero]
    exact ((hkron.mul hblk).mul hkronH) a b i j hab
  have huv : ∀ r, IsCrossT1Proper (canonicalMeasure prob) (example2Model prob).u
      ((example2Model prob).v r) := by
    intro r
    rw [isCrossT1Proper_iff_augVec_blockDiag (example2Model prob).u_L2
      ((example2Model prob).v_L2 r)]
    intro t s a b i j hab
    change pseudoCorr (canonicalMeasure prob)
      (fun ω ↦ augVec (example2U prob t ω))
      (fun ω ↦ augVec ((example2BaseSpec prob).vVec r s ω)) (a, i) (b, j) = 0
    simp_rw [example2U, augVec_example2B_mulVec]
    rw [pseudoCorr_mulVec_left _ (hu0L2 t).augVec (hvL2 r s).augVec]
    have hblk : IsBlockDiagT1 (pseudoCorr (canonicalMeasure prob)
        (fun ω ↦ augVec ((example2BaseSpec prob).u0Vec t ω))
        (fun ω ↦ augVec ((example2BaseSpec prob).vVec r s ω))) :=
      (isCrossT1Proper_iff_augVec_blockDiag hu0L2 (hvL2 r)).1 (huv0 r) t s
    exact (hkron.mul hblk) a b i j hab
  exact ⟨hx0, hu, hv, huv⟩

/-- Coordinate-dependent `𝕋_1`-proper reception-probability assignment for `example2Model`
(`p_1 = 0.3`, `p_2 = 0.4`). -/
noncomputable def example2Case12Prob : Unit → ℕ → Fin 4 → Fin 2 → I
  | _, _, _, ⟨0, _⟩ => probThreeTenths
  | _, _, _, ⟨1, _⟩ => probFourTenths

/-- Intended-domain `𝕋_1`-proper witness for `example2Model` (`p_1 = 0.3 ≠ 0.4 = p_2`): proves
distinct coordinate dropout rates, joint `𝕋_1`-properness, and full widely linear LLMS optimality
of the reduced `𝕋_1`-proper filter for every `t ≥ 1`. -/
theorem example2_motion_T1_witness (t : ℕ) (ht : 1 ≤ t) :
    let P := canonicalMeasure example2Case12Prob
    let M := example2Model example2Case12Prob
    M.prob () 2 0 0 ≠ M.prob () 2 0 1 ∧
    ((∀ r, IsJointlyT1Proper P M.state (M.availObs r)) ∧
      (∀ r₁ r₂, IsCrossT1Proper P (M.availObs r₁) (M.availObs r₂)) ∧
      (∀ t' s', IsSensorRowBlockDiagT1
        (pseudoCorr P (fun ω ↦ augVec (M.state t' ω)) (M.vecY s'))) ∧
      (∀ t' s', IsSensorBlockDiagT1 (pseudoCorr P (M.vecY t') (M.vecY s')))) ∧
    (IsLLMSProj P (M.state t) (M.stackedObsFull t)
        (M.hatXTkFil 1 (by decide) (by decide) M.matPiK1 t) ∧
      pseudoCorr P
        (fun ω ↦ M.state t ω - M.hatXTkFil 1 (by decide) (by decide) M.matPiK1 t ω)
        (fun ω ↦ M.state t ω - M.hatXTkFil 1 (by decide) (by decide) M.matPiK1 t ω) =
        M.matPTkFil 1 (by decide) (by decide) M.matPiK1 t ∧
      (∀ H : Matrix (Fin 2) (Fin t × Unit × Fin 4 × Fin 2) Tessarine,
        mse P (M.state t) (M.hatXTkFil 1 (by decide) (by decide) M.matPiK1 t) ≤
          mse P (M.state t) (fun ω ↦ H *ᵥ M.stackedObsFull t ω)) ∧
      IsLLMSProj P (M.stateK 1 (by decide) (t + 1)) (M.stackedObsK 1 (by decide) t)
        (M.hatXKPred 1 (by decide) M.matPiK1 (t + 1)) ∧
      pseudoCorr P
        (fun ω ↦ M.stateK 1 (by decide) (t + 1) ω -
          M.hatXKPred 1 (by decide) M.matPiK1 (t + 1) ω)
        (fun ω ↦ M.stateK 1 (by decide) (t + 1) ω -
          M.hatXKPred 1 (by decide) M.matPiK1 (t + 1) ω) =
        M.matPKPred 1 (by decide) M.matPiK1 (t + 1)) := by
  dsimp only
  obtain ⟨hx0, hu, hv, huv⟩ := example2_proper_T1 example2Case12Prob
  have hF : ∀ s, (example2Model example2Case12Prob).F s 1 = 0 ∧
      (example2Model example2Case12Prob).F s 2 = 0 ∧
      (example2Model example2Case12Prob).F s 3 = 0 := fun _ ↦ ⟨rfl, rfl, rfl⟩
  have hpEq : ∀ r s μ j, (example2Model example2Case12Prob).prob r s μ j =
      (example2Model example2Case12Prob).prob r s 0 j := by
    intro _ _ _ j; fin_cases j <;> rfl
  have hpPos : ∀ s, 2 ≤ s → ∀ r ν j,
      0 < ((example2Model example2Case12Prob).prob r s ν j : ℝ) := by
    intro _ _ _ _ j
    fin_cases j <;>
      norm_num [example2Model, example2Case12Prob, probThreeTenths, probFourTenths, unitProb]
  have hne : (example2Model example2Case12Prob).prob () 2 0 0 ≠
      (example2Model example2Case12Prob).prob () 2 0 1 := by
    intro h
    have hv' := congrArg Subtype.val h
    norm_num [example2Model, example2Case12Prob, probThreeTenths, probFourTenths, unitProb] at hv'
  refine ⟨hne,
    (example2Model example2Case12Prob).prop1_joint_T1 hx0 hu hF hv huv hpEq,
    (example2Model example2Case12Prob).theorem1_T1_proper_filter_of_posDef_noise hx0 hu hF hv huv
      hpEq (fun _ ↦ 25) (fun _ _ ↦ by norm_num)
      (fun s _ c ↦ example2_matVecR_posDef example2Case12Prob s c) hpPos t ht⟩

/-- Coordinate- and component-dependent `𝕋_2`-proper reception-probability assignment for
`example2Model` (`p_{1,r} = p_{1,η'} = 0.3`, `p_{1,η} = p_{1,η''} = 0.4`,
`p_{2,r} = p_{2,η'} = 0.4`, `p_{2,η} = p_{2,η''} = 0.5`). -/
noncomputable def example2Case17Prob : Unit → ℕ → Fin 4 → Fin 2 → I
  | _, _, ⟨0, _⟩, ⟨0, _⟩ => probThreeTenths
  | _, _, ⟨2, _⟩, ⟨0, _⟩ => probThreeTenths
  | _, _, ⟨1, _⟩, ⟨0, _⟩ => probFourTenths
  | _, _, ⟨3, _⟩, ⟨0, _⟩ => probFourTenths
  | _, _, ⟨0, _⟩, ⟨1, _⟩ => probFourTenths
  | _, _, ⟨2, _⟩, ⟨1, _⟩ => probFourTenths
  | _, _, ⟨1, _⟩, ⟨1, _⟩ => probHalf
  | _, _, ⟨3, _⟩, ⟨1, _⟩ => probHalf

/-- Intended-domain `𝕋_2`-proper witness for `example2Model`: proves distinct component and
coordinate dropout rates, joint `𝕋_2`-properness, and full widely linear LLMS optimality of the
reduced `𝕋_2`-proper filter for every `t ≥ 1`. -/
theorem example2_motion_T2_witness (t : ℕ) (ht : 1 ≤ t) :
    let P := canonicalMeasure example2Case17Prob
    let M := example2Model example2Case17Prob
    M.prob () 2 0 0 ≠ M.prob () 2 1 0 ∧ M.prob () 2 0 0 ≠ M.prob () 2 0 1 ∧
    ((∀ r, IsJointlyT2Proper P M.state (M.availObs r)) ∧
      (∀ r₁ r₂, IsCrossT2Proper P (M.availObs r₁) (M.availObs r₂)) ∧
      (∀ t' s', IsSensorRowBlockDiagT2
        (pseudoCorr P (fun ω ↦ augVec (M.state t' ω)) (M.vecY s'))) ∧
      (∀ t' s', IsSensorBlockDiagT2 (pseudoCorr P (M.vecY t') (M.vecY s')))) ∧
    (IsLLMSProj P (M.state t) (M.stackedObsFull t)
        (M.hatXTkFil 2 (by decide) (by decide) M.matPiK2 t) ∧
      pseudoCorr P
        (fun ω ↦ M.state t ω - M.hatXTkFil 2 (by decide) (by decide) M.matPiK2 t ω)
        (fun ω ↦ M.state t ω - M.hatXTkFil 2 (by decide) (by decide) M.matPiK2 t ω) =
        M.matPTkFil 2 (by decide) (by decide) M.matPiK2 t ∧
      (∀ H : Matrix (Fin 2) (Fin t × Unit × Fin 4 × Fin 2) Tessarine,
        mse P (M.state t) (M.hatXTkFil 2 (by decide) (by decide) M.matPiK2 t) ≤
          mse P (M.state t) (fun ω ↦ H *ᵥ M.stackedObsFull t ω)) ∧
      IsLLMSProj P (M.stateK 2 (by decide) (t + 1)) (M.stackedObsK 2 (by decide) t)
        (M.hatXKPred 2 (by decide) M.matPiK2 (t + 1)) ∧
      pseudoCorr P
        (fun ω ↦ M.stateK 2 (by decide) (t + 1) ω -
          M.hatXKPred 2 (by decide) M.matPiK2 (t + 1) ω)
        (fun ω ↦ M.stateK 2 (by decide) (t + 1) ω -
          M.hatXKPred 2 (by decide) M.matPiK2 (t + 1) ω) =
        M.matPKPred 2 (by decide) M.matPiK2 (t + 1)) := by
  dsimp only
  obtain ⟨hx0, hu, hv, huv⟩ := example2_proper_T1 example2Case17Prob
  have hx0' : IsT2Proper (canonicalMeasure example2Case17Prob)
      (fun _ : Unit ↦ (example2Model example2Case17Prob).x0) := hx0.toT2
  have hu' : IsT2Proper (canonicalMeasure example2Case17Prob)
      (example2Model example2Case17Prob).u := hu.toT2
  have hv' : ∀ r, IsT2Proper (canonicalMeasure example2Case17Prob)
      ((example2Model example2Case17Prob).v r) := fun r ↦ (hv r).toT2
  have huv' : ∀ r, IsCrossT2Proper (canonicalMeasure example2Case17Prob)
      (example2Model example2Case17Prob).u ((example2Model example2Case17Prob).v r) :=
    fun r ↦ (huv r).toT2
  have hF : ∀ s, (example2Model example2Case17Prob).F s 2 = 0 ∧
      (example2Model example2Case17Prob).F s 3 = 0 := fun _ ↦ ⟨rfl, rfl⟩
  have hp02 : ∀ r s j, (example2Model example2Case17Prob).prob r s 2 j =
      (example2Model example2Case17Prob).prob r s 0 j := by
    intro _ _ j; fin_cases j <;> rfl
  have hp13 : ∀ r s j, (example2Model example2Case17Prob).prob r s 3 j =
      (example2Model example2Case17Prob).prob r s 1 j := by
    intro _ _ j; fin_cases j <;> rfl
  have hpPos : ∀ s, 2 ≤ s → ∀ r ν j,
      0 < ((example2Model example2Case17Prob).prob r s ν j : ℝ) := by
    intro _ _ _ ν j
    fin_cases ν <;> fin_cases j <;>
      norm_num [example2Model, example2Case17Prob, probThreeTenths, probFourTenths, probHalf,
        unitProb]
  have hne1 : (example2Model example2Case17Prob).prob () 2 0 0 ≠
      (example2Model example2Case17Prob).prob () 2 1 0 := by
    intro h
    have hv1 := congrArg Subtype.val h
    norm_num [example2Model, example2Case17Prob, probThreeTenths, probFourTenths, unitProb] at hv1
  have hne2 : (example2Model example2Case17Prob).prob () 2 0 0 ≠
      (example2Model example2Case17Prob).prob () 2 0 1 := by
    intro h
    have hv2 := congrArg Subtype.val h
    norm_num [example2Model, example2Case17Prob, probThreeTenths, probFourTenths, unitProb] at hv2
  refine ⟨hne1, hne2,
    (example2Model example2Case17Prob).prop1_joint_T2 hx0' hu' hF hv' huv' hp02 hp13,
    (example2Model example2Case17Prob).theorem1_T2_proper_filter_of_posDef_noise hx0' hu' hF hv'
      huv' hp02 hp13 (fun _ ↦ 25) (fun _ _ ↦ by norm_num)
      (fun s _ c ↦ example2_matVecR_posDef example2Case17Prob s c) hpPos t ht⟩

end Example2MotionModel

end Papers.arxiv_2410_14378
