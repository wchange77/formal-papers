module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Giuseppe Caire, Sławomir
   Stańczak, "Robust mmWave/sub-THz multi-connectivity using minimal coordination and coarse
   synchronization", arXiv:2308.02324 (v1), https://arxiv.org/abs/2308.02324. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02324.Model
public import Papers.arxiv_2308_02324.LogCosineIntegral

import PaperLib.InformationTheory.GaussianChannel
import PaperLib.Probability.Concentration.Hoeffding
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Transmitter Selection, Non-Coherent Joint Transmission, and Rate Monotonicity

Formalization of the transmitter selection and non-coherent joint transmission (NCJT) baselines,
strict monotonicity and asymptotic growth of `rBar`, and the rate comparison (`prop:R_NCJT`)
under standard Lean axioms.

* `IsValidTxSelection`, `txSelectionChoice`, `txSelectionPolicy`, `txSelectionErgodicRate`:
  transmitter selection choosing an active transmitter when `1 ≤ activeCount b`, achieving
  `(1 - p_B^L) log (1 + P)`.
* `ncjtCovMatrix`, `ncjtEffChannel`, `rBar`, `ncjtErgodicRate`: rank-one NCJT covariance `P • 1₁`,
  effective fading coefficient, phase-averaged rate `rBar i P`, and ergodic rate.
* `rBar_strictMono`, `le_liminf_rBar_div_log`, `tendsto_rBar_atTop`: `rBar · P` is strictly
  increasing, satisfies `exp (-1) ≤ liminf rBar i P / log (1 + i P)`, and tends to `∞`.
* `ncjtErgodicRate_ge_txSelection`, `ncjtErgodicRate_strictMono`, `tendsto_ncjtErgodicRate_atTop`:
  NCJT outperforms transmitter selection, is strictly increasing in `L`, and diverges to `∞`.
-/

public section

namespace Papers.arxiv_2308_02324

open InformationTheory Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder ENNReal ProbabilityTheory RealInnerProductSpace Topology unitInterval

/-! ### Transmitter selection -/

/-- A transmitter selection rule `lStar` is valid if it selects a non-blocked transmitter
whenever at least one transmitter is active (`1 ≤ activeCount b`). -/
def IsValidTxSelection {L : ℕ} (lStar : (Fin L → Bool) → Fin L) : Prop :=
  ∀ b, 1 ≤ activeCount b → b (lStar b) = true

/-- Definitional characterization of `IsValidTxSelection`. -/
theorem isValidTxSelection_def {L : ℕ} (lStar : (Fin L → Bool) → Fin L) :
    IsValidTxSelection lStar ↔ ∀ b, 1 ≤ activeCount b → b (lStar b) = true := by rfl

/-- Canonical transmitter selection choosing the smallest active index when one exists and `0`
otherwise. -/
noncomputable def txSelectionChoice {L : ℕ} [NeZero L] (b : Fin L → Bool) : Fin L :=
  if h : (Finset.univ.filter fun l ↦ b l = true).Nonempty then
    (Finset.univ.filter fun l ↦ b l = true).min' h
  else 0

/-- Definitional characterization of `txSelectionChoice`. -/
theorem txSelectionChoice_def {L : ℕ} [NeZero L] :
    (txSelectionChoice (L := L)) = fun b ↦
      if h : (Finset.univ.filter fun l ↦ b l = true).Nonempty then
        (Finset.univ.filter fun l ↦ b l = true).min' h
      else 0 := by rfl

/-- Evaluation formula for `txSelectionChoice`. -/
@[simp]
theorem txSelectionChoice_apply {L : ℕ} [NeZero L] (b : Fin L → Bool) :
    txSelectionChoice b =
      if h : (Finset.univ.filter fun l ↦ b l = true).Nonempty then
        (Finset.univ.filter fun l ↦ b l = true).min' h
      else 0 := by rfl

/-- The canonical choice `txSelectionChoice` is a valid transmitter selection rule. -/
theorem isValidTxSelection_txSelectionChoice (L : ℕ) [NeZero L] :
    IsValidTxSelection (txSelectionChoice (L := L)) := by
  intro b hb
  have hne : (Finset.univ.filter fun l ↦ b l = true).Nonempty := by
    rw [activeCount_pos_iff] at hb
    by_contra hempty
    apply hb; funext l
    have hnot : l ∉ Finset.univ.filter (fun j ↦ b j = true) :=
      Finset.not_nonempty_iff_eq_empty.mp hempty ▸ Finset.notMem_empty l
    exact Bool.eq_false_iff.mpr (by simpa using hnot)
  have hmem := Finset.min'_mem (Finset.univ.filter fun l ↦ b l = true) hne
  simpa [txSelectionChoice_apply, hne] using hmem

/-- Existence of a valid transmitter selection rule whenever `L ≠ 0`. -/
theorem exists_isValidTxSelection (L : ℕ) [NeZero L] :
    ∃ lStar, IsValidTxSelection (L := L) lStar :=
  ⟨txSelectionChoice, isValidTxSelection_txSelectionChoice L⟩

/-- Partial-CSIT transmit covariance policy corresponding to transmitter selection `lStar` with
per-transmitter power `P`. -/
noncomputable def txSelectionPolicy {L : ℕ} (P : ℝ)
    (lStar : (Fin L → Bool) → Fin L) (b : Fin L → Bool) : Matrix (Fin L) (Fin L) ℂ :=
  if 1 ≤ activeCount b then Matrix.single (lStar b) (lStar b) (P : ℂ) else 0

/-- Definitional characterization of `txSelectionPolicy`. -/
theorem txSelectionPolicy_def {L : ℕ} (P : ℝ) (lStar : (Fin L → Bool) → Fin L) :
    txSelectionPolicy P lStar =
      fun b ↦ if 1 ≤ activeCount b then Matrix.single (lStar b) (lStar b) (P : ℂ) else 0 := by
  rfl

/-- Evaluation formula for `txSelectionPolicy`. -/
@[simp]
theorem txSelectionPolicy_apply {L : ℕ} (P : ℝ) (lStar : (Fin L → Bool) → Fin L)
    (b : Fin L → Bool) :
    txSelectionPolicy P lStar b =
      if 1 ≤ activeCount b then Matrix.single (lStar b) (lStar b) (P : ℂ) else 0 := by rfl

private lemma matrix_single_diag_eq_diagonal {L : ℕ} (i : Fin L) (c : ℂ) :
    Matrix.single i i c = Matrix.diagonal (Pi.single i c) := by
  ext a b
  simp only [Matrix.single_apply, Matrix.diagonal_apply]
  by_cases h1 : i = a <;> by_cases h2 : i = b <;> by_cases h3 : a = b <;>
    simp [h1, h2, h3, Ne.symm]

/-- Transmitter selection yields an admissible partial-CSIT covariance policy when `0 ≤ P`. -/
theorem isAdmissibleCSITPolicy_txSelectionPolicy {L : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (lStar : (Fin L → Bool) → Fin L) :
    IsAdmissibleCSITPolicy P (txSelectionPolicy P lStar) := by
  rw [isAdmissibleCSITPolicy_def]
  intro b
  rw [txSelectionPolicy_apply]
  split_ifs with hb
  · refine ⟨?_, fun l ↦ ?_⟩
    · rw [matrix_single_diag_eq_diagonal]
      refine Matrix.PosSemidef.diagonal fun k ↦ ?_
      by_cases hk : k = lStar b
      · rw [hk, Pi.single_eq_same]; exact Complex.nonneg_iff.mpr ⟨hP, rfl⟩
      · rw [Pi.single_eq_of_ne hk]; exact le_rfl
    · by_cases hl : lStar b = l
      · simp [hl]
      · simpa [hl] using hP
  · exact ⟨Matrix.PosSemidef.zero, fun l ↦ by simpa using hP⟩

/-- Instantaneous mutual information rate under a valid transmitter selection rule. -/
theorem instCapacityRate_txSelectionPolicy {L : ℕ} (P : ℝ) {lStar : (Fin L → Bool) → Fin L}
    (hlStar : IsValidTxSelection lStar) (b : Fin L → Bool) (t : Fin L → ℝ) :
    instCapacityRate (txSelectionPolicy P lStar) b t =
      if 1 ≤ activeCount b then Real.log (1 + P) else 0 := by
  rw [instCapacityRate_apply, txSelectionPolicy_apply]
  split_ifs with hb
  · have hmul : Matrix.single (lStar b) (lStar b) (P : ℂ) *ᵥ channelVec b t =
        Pi.single (lStar b) ((P : ℂ) * channelVec b t (lStar b)) := by
      ext i
      by_cases hi : i = lStar b
      · subst hi; simp [Matrix.mulVec, dotProduct, Matrix.single_apply, mul_comm]
      · simp [Matrix.mulVec, dotProduct, Ne.symm hi]
    have hdot : star (channelVec b t) ⬝ᵥ
        (Matrix.single (lStar b) (lStar b) (P : ℂ) *ᵥ channelVec b t) =
        (P : ℂ) * (Complex.normSq (channelVec b t (lStar b)) : ℂ) := by
      rw [hmul]
      simp only [dotProduct, Pi.star_apply, Pi.single_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [show star (channelVec b t (lStar b)) * ((P : ℂ) * channelVec b t (lStar b)) =
          (P : ℂ) * (channelVec b t (lStar b) * star (channelVec b t (lStar b))) from by ring,
        Complex.star_def, Complex.mul_conj]
    have hnsq : Complex.normSq (channelVec b t (lStar b)) = 1 := by
      rw [channelVec_apply, normSq_channelCoeff, hlStar b hb]; simp
    rw [hdot, hnsq, Complex.ofReal_one, mul_one, Complex.ofReal_re]
  · simp

/-- Ergodic rate of any valid transmitter selection rule is `(1 - p_B ^ L) log (1 + P)`. -/
theorem txSelectionErgodicRate {L : ℕ} {p_B : unitInterval} (P : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {β : Fin L → Ω → Bool} (θ : Fin L → Ω → ℝ)
    (hIndep : iIndepFun β Pr) (hLaw : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr)
    {lStar : (Fin L → Bool) → Fin L} (hlStar : IsValidTxSelection lStar) :
    ∫ ω, instCapacityRate (txSelectionPolicy P lStar) (fun l ↦ β l ω) (fun l ↦ θ l ω) ∂Pr =
      (1 - (p_B : ℝ) ^ L) * Real.log (1 + P) := by
  have hBin := hasLaw_activeCount_binomial hIndep hLaw
  let S : Set Ω := {ω | 1 ≤ activeCount (fun l ↦ β l ω)}
  have hS : NullMeasurableSet S Pr :=
    hBin.aemeasurable.nullMeasurableSet_preimage (s := {n : ℕ | 1 ≤ n}) .of_discrete
  have hfn : (fun ω ↦ instCapacityRate (txSelectionPolicy P lStar)
      (fun l ↦ β l ω) (fun l ↦ θ l ω)) = S.indicator (fun _ ↦ Real.log (1 + P)) := by
    funext ω
    rw [instCapacityRate_txSelectionPolicy P hlStar]
    split_ifs with h1
    · rw [Set.indicator_of_mem (show ω ∈ S from h1)]
    · rw [Set.indicator_of_notMem (show ω ∉ S from h1)]
  rw [hfn, integral_indicator₀ hS, setIntegral_const, smul_eq_mul,
    prob_activeCount_pos hIndep hLaw]

/-- Ergodic rate of canonical transmitter selection on the canonical product space `modelMeasure`.
-/
theorem txSelectionErgodicRate_modelMeasure (L : ℕ) [NeZero L] (p_B : unitInterval) (P : ℝ) :
    ∫ ω : (Fin L → Bool) × (Fin L → ℝ),
        instCapacityRate (txSelectionPolicy P (txSelectionChoice (L := L))) ω.1 ω.2
        ∂(modelMeasure L p_B) =
      (1 - (p_B : ℝ) ^ L) * Real.log (1 + P) :=
  txSelectionErgodicRate P (fun l ω ↦ ω.2 l) (iIndepFun_blockage_modelMeasure L p_B)
    (hasLaw_blockage_modelMeasure L p_B) (isValidTxSelection_txSelectionChoice L)

/-! ### Non-coherent joint transmission -/

/-- Constant rank-one covariance matrix `P • 1₁` of non-coherent joint transmission (NCJT). -/
noncomputable def ncjtCovMatrix (L : ℕ) (P : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  (P : ℂ) • Matrix.of (fun _ _ ↦ (1 : ℂ))

/-- Definitional characterization of `ncjtCovMatrix`. -/
theorem ncjtCovMatrix_def :
    ncjtCovMatrix = fun (L : ℕ) (P : ℝ) ↦ (P : ℂ) • Matrix.of (fun _ _ : Fin L ↦ (1 : ℂ)) :=
  by rfl

/-- Entrywise evaluation formula for `ncjtCovMatrix`. -/
@[simp]
theorem ncjtCovMatrix_apply (L : ℕ) (P : ℝ) (i j : Fin L) :
    ncjtCovMatrix L P i j = (P : ℂ) := by
  rw [ncjtCovMatrix_def]; simp

/-- Scalar-multiple characterization of `ncjtCovMatrix`. -/
theorem ncjtCovMatrix_eq_smul (L : ℕ) (P : ℝ) :
    ncjtCovMatrix L P = (P : ℂ) • Matrix.of (fun _ _ ↦ (1 : ℂ)) := by rfl

/-- The NCJT covariance matrix is positive semidefinite whenever `0 ≤ P`. -/
theorem posSemidef_ncjtCovMatrix (L : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    (ncjtCovMatrix L P).PosSemidef := by
  have hones : (Matrix.of fun _ _ : Fin L ↦ (1 : ℂ)).PosSemidef := by
    refine ⟨by ext i j; simp, fun x ↦ ?_⟩
    let s : ℂ := x.sum fun _ xi ↦ xi
    rw [show (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * Matrix.of (fun _ _ : Fin L ↦ (1 : ℂ)) i j * xj) = star s * s from by
      simp only [Matrix.of_apply, mul_one, s, Finsupp.sum, star_sum, Finset.mul_sum,
        Finset.sum_mul]; rw [Finset.sum_comm]]
    exact star_mul_self_nonneg s
  simpa [ncjtCovMatrix_eq_smul, Complex.coe_smul] using hones.smul hP

/-- The constant NCJT policy `Q(b) = ncjtCovMatrix L P` is an admissible partial-CSIT policy
whenever `0 ≤ P`. -/
theorem isAdmissibleCSITPolicy_ncjtCovMatrix (L : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    IsAdmissibleCSITPolicy P (fun _ ↦ ncjtCovMatrix L P) := by
  rw [isAdmissibleCSITPolicy_def]
  exact fun _ ↦ ⟨posSemidef_ncjtCovMatrix L hP, fun l ↦ by simp⟩

/-- Effective scalar small-scale fading coefficient `h = ∑_{l=1}^L β_l exp (I θ_l)` induced by
non-coherent joint transmission. -/
noncomputable def ncjtEffChannel {L : ℕ} (b : Fin L → Bool) (t : Fin L → ℝ) : ℂ :=
  ∑ l : Fin L, channelCoeff (b l) (t l)

/-- Definitional characterization of `ncjtEffChannel`. -/
theorem ncjtEffChannel_def {L : ℕ} :
    (ncjtEffChannel : (Fin L → Bool) → (Fin L → ℝ) → ℂ) =
      fun b t ↦ ∑ l : Fin L, channelCoeff (b l) (t l) := by rfl

/-- Evaluation formula for `ncjtEffChannel`. -/
@[simp]
theorem ncjtEffChannel_apply {L : ℕ} (b : Fin L → Bool) (t : Fin L → ℝ) :
    ncjtEffChannel b t = ∑ l : Fin L, channelCoeff (b l) (t l) := by rfl

/-- Instantaneous rate under the NCJT covariance policy equals `log (1 + |h|² P)`. -/
theorem instCapacityRate_ncjtCovMatrix {L : ℕ} (P : ℝ) (b : Fin L → Bool) (t : Fin L → ℝ) :
    instCapacityRate (fun _ ↦ ncjtCovMatrix L P) b t =
      Real.log (1 + ‖ncjtEffChannel b t‖ ^ 2 * P) := by
  rw [instCapacityRate_apply]; congr 2
  have hmul : ncjtCovMatrix L P *ᵥ channelVec b t = fun _ ↦ (P : ℂ) * ncjtEffChannel b t := by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hdot : star (channelVec b t) ⬝ᵥ (ncjtCovMatrix L P *ᵥ channelVec b t) =
      (P : ℂ) * (Complex.normSq (ncjtEffChannel b t) : ℂ) := by
    rw [hmul]; simp only [dotProduct, Pi.star_apply]
    have hstar : ∑ i : Fin L, star (channelVec b t i) = star (ncjtEffChannel b t) := by
      rw [ncjtEffChannel_apply, star_sum]; simp
    rw [show ∑ i : Fin L, star (channelVec b t i) * ((P : ℂ) * ncjtEffChannel b t) =
        (P : ℂ) * (ncjtEffChannel b t * star (ncjtEffChannel b t)) from by
      rw [← Finset.sum_mul, hstar]; ring, Complex.star_def, Complex.mul_conj]
  rw [hdot, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm P]

/-- Expected NCJT rate `rBar i P = E[log (1 + |∑_{l=1}^i exp (I θ_l)|² P)]` with `i` active
transmitters under i.i.d. uniform phases on `(0, 2π]`. -/
noncomputable def rBar (i : ℕ) (P : ℝ) : ℝ :=
  ∫ t : Fin i → ℝ,
    Real.log (1 + ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 * P)
      ∂(Measure.pi fun _ : Fin i ↦ phaseMeasure)

/-- Definitional characterization of `rBar`. -/
theorem rBar_def :
    rBar = fun (i : ℕ) (P : ℝ) ↦
      ∫ t : Fin i → ℝ,
        Real.log (1 + ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 * P)
          ∂(Measure.pi fun _ : Fin i ↦ phaseMeasure) := by rfl

/-- Evaluation formula for `rBar`. -/
@[simp]
theorem rBar_apply (i : ℕ) (P : ℝ) :
    rBar i P =
      ∫ t : Fin i → ℝ,
        Real.log (1 + ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 * P)
          ∂(Measure.pi fun _ : Fin i ↦ phaseMeasure) := by rfl

/-- With zero active transmitters, `rBar 0 P = 0`. -/
theorem rBar_zero (P : ℝ) : rBar 0 P = 0 := by rw [rBar_apply]; simp

/-- With one active transmitter, `rBar 1 P = log (1 + P)`. -/
theorem rBar_one (P : ℝ) : rBar 1 P = Real.log (1 + P) := by
  rw [rBar_apply]
  have heq : (fun t : Fin 1 → ℝ ↦
      Real.log (1 + ‖∑ l : Fin 1, Complex.exp (Complex.I * t l)‖ ^ 2 * P)) =
      fun _ ↦ Real.log (1 + P) := by funext t; simp
  rw [heq, integral_const, probReal_univ, one_smul]

/-- Nonnegativity of `rBar i P` whenever `0 ≤ P`. -/
theorem rBar_nonneg {i : ℕ} {P : ℝ} (hP : 0 ≤ P) : 0 ≤ rBar i P := by
  rw [rBar_apply]
  exact integral_nonneg fun t ↦ Real.log_nonneg (le_add_of_nonneg_right (by positivity))

private lemma norm_sum_cexp_le {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    ‖∑ l : ι, Complex.exp (Complex.I * t l)‖ ≤ Fintype.card ι :=
  (norm_sum_le _ _).trans (by simp [Complex.norm_exp_I_mul_ofReal])

private lemma measurable_log_one_add_mul_norm_sq {Ω : Type*} [MeasurableSpace Ω] {h : Ω → ℂ}
    (hm : Measurable h) (P : ℝ) : Measurable (fun ω ↦ Real.log (1 + ‖h ω‖ ^ 2 * P)) :=
  Real.measurable_log.comp (measurable_const.add
    (((continuous_norm.measurable.comp hm).pow_const 2).mul measurable_const))

private lemma integrable_log_one_add_mul_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {h : Ω → ℂ} (hm : Measurable h)
    {B P : ℝ} (hB : ∀ ω, ‖h ω‖ ≤ B) (hP : 0 ≤ P) :
    Integrable (fun ω ↦ Real.log (1 + ‖h ω‖ ^ 2 * P)) μ := by
  refine Integrable.of_bound (measurable_log_one_add_mul_norm_sq hm P).aestronglyMeasurable
    (Real.log (1 + B ^ 2 * P)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hpos : 0 < 1 + ‖h ω‖ ^ 2 * P := by positivity
  have hsq : ‖h ω‖ ^ 2 ≤ B ^ 2 := by nlinarith [norm_nonneg (h ω), hB ω]
  rw [Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))]
  exact Real.log_le_log hpos (by nlinarith)

private lemma measurable_sum_cexp {ι : Type*} [Fintype ι] :
    Measurable (fun t : ι → ℝ ↦ ∑ l : ι, Complex.exp (Complex.I * t l)) :=
  Finset.measurable_sum _ fun l _ ↦
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply l)))).measurable

private lemma measurable_ncjtEffChannel {L : ℕ} :
    Measurable (fun p : (Fin L → Bool) × (Fin L → ℝ) ↦ ncjtEffChannel p.1 p.2) := by
  rw [ncjtEffChannel_def]
  exact Finset.measurable_sum _ fun l _ ↦ measurable_channelCoeff.comp
    (f := fun p : (Fin L → Bool) × (Fin L → ℝ) ↦ (p.1 l, p.2 l))
    (((measurable_pi_apply l).comp measurable_fst).prodMk
      ((measurable_pi_apply l).comp measurable_snd))

/-- Deterministic upper bound `rBar i P ≤ log (1 + i² P)` whenever `0 ≤ P`. -/
theorem rBar_le_bound {i : ℕ} {P : ℝ} (hP : 0 ≤ P) :
    rBar i P ≤ Real.log (1 + (i : ℝ) ^ 2 * P) := by
  rw [rBar_apply]
  have hint := integrable_log_one_add_mul_norm_sq
    (Measure.pi fun _ : Fin i ↦ phaseMeasure) measurable_sum_cexp
    (fun t ↦ by simpa using norm_sum_cexp_le t) hP
  refine (integral_mono hint (integrable_const (Real.log (1 + (i : ℝ) ^ 2 * P))) fun t ↦ ?_).trans
    (by simp)
  have hnorm : ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ≤ (i : ℝ) := by
    simpa using norm_sum_cexp_le t
  have hsq : ‖∑ l : Fin i, Complex.exp (Complex.I * t l)‖ ^ 2 ≤ (i : ℝ) ^ 2 := by gcongr
  exact Real.log_le_log (by positivity) (by nlinarith)

/-- Representation of `rBar i P` for any i.i.d. sequence of `phaseMeasure`-distributed phases. -/
theorem rBar_eq_integral_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {θ : ℕ → Ω → ℝ} (hIndep : iIndepFun θ Pr) (hLaw : ∀ l, HasLaw (θ l) phaseMeasure Pr)
    (i : ℕ) (P : ℝ) :
    rBar i P =
      ∫ ω, Real.log (1 + ‖∑ l : Fin i, Complex.exp (Complex.I * θ l ω)‖ ^ 2 * P) ∂Pr := by
  have : IsProbabilityMeasure Pr := hIndep.isProbabilityMeasure
  have hPi : HasLaw (fun ω (l : Fin i) ↦ θ l ω) (Measure.pi fun _ : Fin i ↦ phaseMeasure) Pr :=
    (hIndep.precomp Fin.val_injective).hasLaw_pi fun l ↦ hLaw l
  rw [rBar_apply, ← hPi.map_eq, integral_map hPi.aemeasurable
    (measurable_log_one_add_mul_norm_sq measurable_sum_cexp P).aestronglyMeasurable]

/-- Ergodic rate achieved by non-coherent joint transmission over the canonical product space
`modelMeasure L p_B`. -/
noncomputable def ncjtErgodicRate (L : ℕ) (p_B : unitInterval) (P : ℝ) : ℝ :=
  ∫ ω : (Fin L → Bool) × (Fin L → ℝ),
    Real.log (1 + ‖ncjtEffChannel ω.1 ω.2‖ ^ 2 * P) ∂(modelMeasure L p_B)

/-- Definitional characterization of `ncjtErgodicRate`. -/
theorem ncjtErgodicRate_def :
    ncjtErgodicRate = fun (L : ℕ) (p_B : unitInterval) (P : ℝ) ↦
      ∫ ω : (Fin L → Bool) × (Fin L → ℝ),
        Real.log (1 + ‖ncjtEffChannel ω.1 ω.2‖ ^ 2 * P) ∂(modelMeasure L p_B) := by rfl

/-- Evaluation formula for `ncjtErgodicRate`. -/
@[simp]
theorem ncjtErgodicRate_apply (L : ℕ) (p_B : unitInterval) (P : ℝ) :
    ncjtErgodicRate L p_B P =
      ∫ ω : (Fin L → Bool) × (Fin L → ℝ),
        Real.log (1 + ‖ncjtEffChannel ω.1 ω.2‖ ^ 2 * P) ∂(modelMeasure L p_B) := by rfl

/-- `ncjtErgodicRate L p_B P` equals the expected instantaneous rate under `ncjtCovMatrix`. -/
theorem ncjtErgodicRate_eq_integral_instCapacityRate (L : ℕ) (p_B : unitInterval) (P : ℝ) :
    ncjtErgodicRate L p_B P =
      ∫ ω : (Fin L → Bool) × (Fin L → ℝ),
        instCapacityRate (fun _ ↦ ncjtCovMatrix L P) ω.1 ω.2 ∂(modelMeasure L p_B) := by
  rw [ncjtErgodicRate_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    (instCapacityRate_ncjtCovMatrix P ω.1 ω.2).symm)

/-- Representation of `ncjtErgodicRate` on any probability space carrying independent blockages
and independent uniform phases. -/
theorem ncjtErgodicRate_eq_integral {L : ℕ} {p_B : unitInterval} (P : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {β : Fin L → Ω → Bool} {θ : Fin L → Ω → ℝ}
    (hβ_indep : iIndepFun β Pr) (hβ_law : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr)
    (hθ_indep : iIndepFun θ Pr) (hθ_law : ∀ l, HasLaw (θ l) phaseMeasure Pr)
    (hβθ_indep : IndepFun (fun ω l ↦ β l ω) (fun ω l ↦ θ l ω) Pr) :
    ncjtErgodicRate L p_B P =
      ∫ ω, Real.log (1 + ‖ncjtEffChannel (fun l ↦ β l ω) (fun l ↦ θ l ω)‖ ^ 2 * P) ∂Pr := by
  have : IsProbabilityMeasure Pr := hβ_indep.isProbabilityMeasure
  have hjoint : HasLaw (fun ω ↦ (fun l ↦ β l ω, fun l ↦ θ l ω)) (modelMeasure L p_B) Pr := by
    rw [modelMeasure_def]
    exact (indepFun_iff_hasLaw_prodMk_prod (hβ_indep.hasLaw_pi hβ_law)
      (hθ_indep.hasLaw_pi hθ_law)).mp hβθ_indep
  rw [ncjtErgodicRate_apply, ← hjoint.map_eq, integral_map hjoint.aemeasurable
    (measurable_log_one_add_mul_norm_sq measurable_ncjtEffChannel P).aestronglyMeasurable]

/-- With zero transmitters, `ncjtErgodicRate 0 p_B P = 0`. -/
theorem ncjtErgodicRate_zero (p_B : unitInterval) (P : ℝ) :
    ncjtErgodicRate 0 p_B P = 0 := by
  rw [ncjtErgodicRate_apply]; simp [ncjtEffChannel_apply]

/-- Nonnegativity of `ncjtErgodicRate` whenever `0 ≤ P`. -/
theorem ncjtErgodicRate_nonneg {L : ℕ} {p_B : unitInterval} {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ ncjtErgodicRate L p_B P := by
  rw [ncjtErgodicRate_apply]
  exact integral_nonneg fun ω ↦ Real.log_nonneg (le_add_of_nonneg_right (by positivity))

/-! ### Monotonicity and unbounded growth of `rBar` -/

/-- Strict monotonicity of `rBar · P` in the number of active transmitters when `0 < P`. -/
theorem rBar_strictMono {P : ℝ} (hP : 0 < P) : StrictMono (fun i ↦ rBar i P) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  let μi : Measure (Fin i → ℝ) := Measure.pi fun _ : Fin i ↦ phaseMeasure
  let e : (Fin (i + 1) → ℝ) ≃ᵐ ℝ × (Fin i → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (i + 1) ↦ ℝ) (0 : Fin (i + 1))
  have he : MeasurePreserving e (Measure.pi fun _ : Fin (i + 1) ↦ phaseMeasure)
      (phaseMeasure.prod μi) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (i + 1) ↦ phaseMeasure) (0 : Fin (i + 1))
  let G : ℝ × (Fin i → ℝ) → ℂ := fun p ↦
    (∑ j : Fin i, Complex.exp (Complex.I * p.2 j)) + Complex.exp (Complex.I * p.1) * 1
  let F : ℝ × (Fin i → ℝ) → ℝ := fun p ↦ Real.log (1 + ‖G p‖ ^ 2 * P)
  have hcomp : (fun t : Fin (i + 1) → ℝ ↦
      Real.log (1 + ‖∑ l : Fin (i + 1), Complex.exp (Complex.I * t l)‖ ^ 2 * P)) =
      fun t ↦ F (e t) := by
    funext t; dsimp [F, G, e]
    rw [Fin.sum_univ_succ, add_comm (Complex.exp (Complex.I * t 0))]
    simp only [mul_one]; rfl
  have hG_meas : Measurable G :=
    (measurable_sum_cexp.comp measurable_snd).add
      ((Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst))).mul
        measurable_const)
  have hG_bd : ∀ p : ℝ × (Fin i → ℝ), ‖G p‖ ≤ (i : ℝ) + 1 := fun p ↦
    (norm_add_le _ _).trans (by
      linarith [show ‖∑ j : Fin i, Complex.exp (Complex.I * p.2 j)‖ ≤ (i : ℝ) by
        simpa using norm_sum_cexp_le p.2,
        show ‖Complex.exp (Complex.I * p.1) * 1‖ = 1 by simp [Complex.norm_exp_I_mul_ofReal]])
  have hF_int : Integrable F (phaseMeasure.prod μi) :=
    integrable_log_one_add_mul_norm_sq _ hG_meas hG_bd hP.le
  let g : (Fin i → ℝ) → ℝ := fun u ↦
    Real.log (1 + ‖∑ j : Fin i, Complex.exp (Complex.I * u j)‖ ^ 2 * P)
  let h : (Fin i → ℝ) → ℝ := fun u ↦
    closedFormGain (‖∑ j : Fin i, Complex.exp (Complex.I * u j)‖ ^ 2 * P) P
  have hinner (u : Fin i → ℝ) : (∫ x : ℝ, F (x, u) ∂phaseMeasure) = h u := by
    dsimp [F, G, h]; rw [phaseMeasure_def]
    exact (expected_log_one_add_mul_norm_sq_phaseShift _ 1 P hP.le).trans (by simp)
  have hr_succ : rBar (i + 1) P = ∫ u : Fin i → ℝ, h u ∂μi := by
    rw [rBar_apply, hcomp, he.integral_comp' F, integral_prod_symm F hF_int]
    exact integral_congr_ae (Filter.Eventually.of_forall hinner)
  have hr_i : rBar i P = ∫ u : Fin i → ℝ, g u ∂μi := by rw [rBar_apply]
  have hg_int : Integrable g μi := integrable_log_one_add_mul_norm_sq _ measurable_sum_cexp
    (fun u ↦ by simpa using norm_sum_cexp_le u) hP.le
  have hh_int : Integrable h μi :=
    hF_int.integral_prod_right.congr (Filter.Eventually.of_forall hinner)
  have hlt : ∀ u : Fin i → ℝ, 0 < h u - g u := fun u ↦
    sub_pos.mpr (closedFormGain_pos_gt (by positivity) hP)
  have hpos_int : 0 < ∫ u : Fin i → ℝ, (h u - g u) ∂μi := by
    have hsupp : Function.support (fun u : Fin i → ℝ ↦ h u - g u) = Set.univ :=
      Set.eq_univ_of_forall fun u ↦ (hlt u).ne'
    rw [integral_pos_iff_support_of_nonneg (fun u ↦ (hlt u).le) (hh_int.sub hg_int),
      hsupp, measure_univ]
    exact zero_lt_one
  rw [integral_sub hh_int hg_int] at hpos_int
  rw [hr_i, hr_succ]; linarith

/-- Weak monotonicity of `rBar · P` in the number of active transmitters when `0 ≤ P`. -/
theorem rBar_mono {P : ℝ} (hP : 0 ≤ P) : Monotone (fun i ↦ rBar i P) := by
  rcases hP.eq_or_lt with rfl | hP_pos
  · intro i j _; simp [rBar_apply]
  · exact (rBar_strictMono hP_pos).monotone

private lemma cexp_I_mul_re (x : ℝ) : (Complex.exp (Complex.I * x)).re = Real.cos x := by
  rw [mul_comm Complex.I _, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

private lemma cexp_I_mul_im (x : ℝ) : (Complex.exp (Complex.I * x)).im = Real.sin x := by
  rw [mul_comm Complex.I _, Complex.exp_mul_I]; simp [Complex.sin_ofReal_re]

private lemma complexToR2_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    complexToR2 (∑ i ∈ s, f i) = ∑ i ∈ s, complexToR2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [complexToR2_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, complexToR2_add, ih]

private lemma integrable_phase_of_bound {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : Integrable f phaseMeasure :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

private lemma tendstoInDistribution_proj_phase_sum {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {θ : ℕ → Ω → ℝ} (hIndep : iIndepFun θ Pr)
    (hLaw : ∀ l, HasLaw (θ l) phaseMeasure Pr) (t : EuclideanSpace ℝ (Fin 2)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        (√n)⁻¹ * ∑ l ∈ Finset.range n, ⟪complexToR2 (Complex.exp (Complex.I * θ l ω)), t⟫)
      Filter.atTop (fun z : ℂ ↦ ⟪complexToR2 z, t⟫) (fun _ ↦ Pr) (complexGaussian1D 0 1) := by
  let g : ℝ → ℝ := fun u ↦ Real.cos u * t 0 + Real.sin u * t 1
  have hg_cont : Continuous g := by fun_prop
  let X : ℕ → Ω → ℝ := fun l ω ↦ g (θ l ω)
  have hX_eq : ∀ l ω, ⟪complexToR2 (Complex.exp (Complex.I * θ l ω)), t⟫ = X l ω := fun l ω ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, complexToR2_eval_zero,
      complexToR2_eval_one, cexp_I_mul_re, cexp_I_mul_im, X, g]
    ring
  simp_rw [hX_eq]
  have hX_indep : iIndepFun X Pr := hIndep.comp (fun _ ↦ g) (fun _ ↦ hg_cont.measurable)
  have hX_law (l : ℕ) : HasLaw (X l) (phaseMeasure.map g) Pr :=
    (HasLaw.mk hg_cont.measurable.aemeasurable rfl).fun_comp (hLaw l)
  have hX_ident (l : ℕ) : IdentDistrib (X l) (X 0) Pr Pr :=
    ⟨(hX_law l).aemeasurable, (hX_law 0).aemeasurable,
      (hX_law l).map_eq.trans (hX_law 0).map_eq.symm⟩
  have hX_memLp : MemLp (X 0) 2 Pr :=
    MemLp.of_bound (hX_law 0).aemeasurable.aestronglyMeasurable ‖t‖
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [← hX_eq 0 ω, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (by rw [norm_complexToR2, Complex.norm_exp_I_mul_ofReal, one_mul]))
  have hcos_int := integrable_phase_of_bound Real.continuous_cos Real.abs_cos_le_one
  have hsin_int := integrable_phase_of_bound Real.continuous_sin Real.abs_sin_le_one
  have hX_mean : Pr[X 0] = 0 := by
    change ∫ ω, g (θ 0 ω) ∂Pr = 0
    rw [← integral_map (hLaw 0).aemeasurable hg_cont.aestronglyMeasurable, (hLaw 0).map_eq]
    change ∫ u : ℝ, Real.cos u * t 0 + Real.sin u * t 1 ∂phaseMeasure = 0
    rw [integral_add (hcos_int.mul_const _) (hsin_int.mul_const _), integral_mul_const,
      integral_mul_const, integral_cos_phaseMeasure, integral_sin_phaseMeasure]
    simp
  have hX_var : Var[X 0; Pr] = (1 / 2 : ℝ) * ‖t‖ ^ 2 := by
    rw [variance_eq_integral (hX_law 0).aemeasurable, hX_mean]
    simp only [sub_zero]
    change ∫ ω, g (θ 0 ω) ^ 2 ∂Pr = (1 / 2 : ℝ) * ‖t‖ ^ 2
    have hg2_meas : Measurable (fun u ↦ g u ^ 2) := ((continuous_pow 2).comp hg_cont).measurable
    rw [← integral_map (hLaw 0).aemeasurable hg2_meas.aestronglyMeasurable, (hLaw 0).map_eq]
    have hcos2 : Integrable (fun u ↦ t 0 ^ 2 * Real.cos u ^ 2) phaseMeasure :=
      (integrable_phase_of_bound (C := 1) (by fun_prop) fun u ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]; exact Real.cos_sq_le_one u).const_mul _
    have hsin2 : Integrable (fun u ↦ t 1 ^ 2 * Real.sin u ^ 2) phaseMeasure :=
      (integrable_phase_of_bound (C := 1) (by fun_prop) fun u ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one u).const_mul _
    have hcs : Integrable (fun u ↦ 2 * t 0 * t 1 * (Real.cos u * Real.sin u)) phaseMeasure :=
      (integrable_phase_of_bound (C := 1) (by fun_prop) fun u ↦ by
        rw [abs_mul]; simpa using mul_le_mul (Real.abs_cos_le_one u) (Real.abs_sin_le_one u)
          (abs_nonneg _) zero_le_one).const_mul _
    have heq2 : (fun u ↦ g u ^ 2) = fun u ↦
        (t 0 ^ 2 * Real.cos u ^ 2 + 2 * t 0 * t 1 * (Real.cos u * Real.sin u)) +
          t 1 ^ 2 * Real.sin u ^ 2 := by funext u; dsimp [g]; ring
    rw [heq2, integral_add (hcos2.fun_add hcs) hsin2, integral_add hcos2 hcs, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_cos_sq_phaseMeasure,
      integral_sin_sq_phaseMeasure, integral_cos_mul_sin_phaseMeasure,
      show ‖t‖ ^ 2 = t 0 ^ 2 + t 1 ^ 2 from by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]]
    ring
  have hY : HasLaw (fun z : ℂ ↦ ⟪complexToR2 z, t⟫)
      (gaussianReal 0 Var[X 0; Pr].toNNReal) (complexGaussian1D 0 1) := by
    refine ⟨((continuous_id.inner continuous_const).measurable.comp
      complexToR2.measurable).aemeasurable, ?_⟩
    have hmap : (complexGaussian1D 0 1).map (fun z : ℂ ↦ ⟪complexToR2 z, t⟫) =
        ((complexGaussian1D 0 1).map complexToR2).map (fun x ↦ ⟪t, x⟫) := by
      rw [Measure.map_map (by fun_prop) complexToR2.measurable]
      congr 1; funext z; exact real_inner_comm _ _
    have hS : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by norm_num)
    rw [hmap, map_complexToR2_complexGaussian1D 0 zero_le_one, complexToR2_zero,
      map_inner_multivariateGaussian 0 t hS,
      show ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin t =
        (1 / 2 : ℝ) • t from by simp,
      inner_zero_right, inner_smul_right, real_inner_self_eq_norm_sq, hX_var]
  simpa [hX_mean] using tendstoInDistribution_inv_sqrt_mul_sum_sub hY hX_memLp hX_indep hX_ident

private lemma map_norm_sq_complexGaussian1D_zero_one :
    (complexGaussian1D 0 1).map (fun z : ℂ ↦ ‖z‖ ^ 2) = expMeasure 1 := by
  rw [complexGaussian1D_def, Measure.map_map (by fun_prop) (by fun_prop)]
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
  have hC : C.PosSemidef := by
    rw [show C = 1 from by ext i j; simp [C]]; exact Matrix.PosSemidef.one
  rw [show (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ (fun f : Unit → ℂ ↦ f ()) =
      fun f : Unit → ℂ ↦ ‖f () - (0 : ℂ)‖ ^ 2 from by funext f; simp]
  change Measure.map (fun f : Unit → ℂ ↦ ‖f () - (0 : ℂ)‖ ^ 2)
      (properComplexGaussianMeasure (fun _ : Unit ↦ (0 : ℂ)) C) = expMeasure 1
  rw [map_norm_sq_sub_eval_properComplexGaussianMeasure (fun _ : Unit ↦ (0 : ℂ)) hC ()]
  have hC_re : (C () ()).re = 1 := by simp [C]
  simp [hC_re]

private lemma tendstoInDistribution_norm_sq_phase_sum {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = expMeasure 1) {θ : ℕ → Ω → ℝ} (hIndep : iIndepFun θ Pr)
    (hLaw : ∀ l, HasLaw (θ l) phaseMeasure Pr) :
    TendstoInDistribution
      (fun (i : ℕ) ω ↦ (i : ℝ)⁻¹ * ‖∑ l ∈ Finset.range i, Complex.exp (Complex.I * θ l ω)‖ ^ 2)
      Filter.atTop id (fun _ ↦ Pr) μ := by
  subst hμ
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun l ω ↦
    complexToR2 (Complex.exp (Complex.I * θ l ω))
  have hV_meas : ∀ l, AEMeasurable (V l) Pr := fun l ↦
    complexToR2.measurable.comp_aemeasurable
      ((Complex.continuous_exp.measurable.comp
        (measurable_const.mul Complex.continuous_ofReal.measurable)).comp_aemeasurable
        (hLaw l).aemeasurable)
  let S : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    (√n)⁻¹ • ∑ l ∈ Finset.range n, V l ω
  have hS_meas : ∀ n, AEMeasurable (S n) Pr := fun n ↦
    (Finset.aemeasurable_fun_sum _ fun l _ ↦ hV_meas l).const_smul (√n)⁻¹
  have hCW : TendstoInDistribution S Filter.atTop complexToR2 (fun _ ↦ Pr)
      (complexGaussian1D 0 1) := by
    rw [tendstoInDistribution_iff_tendstoInDistribution_inner
      complexToR2.measurable.aemeasurable hS_meas]
    intro t
    have heq : (fun (n : ℕ) ω ↦ ⟪S n ω, t⟫) =
        fun (n : ℕ) ω ↦ (√n)⁻¹ * ∑ l ∈ Finset.range n, ⟪V l ω, t⟫ := by
      funext n ω; dsimp [S]; rw [inner_smul_left, RCLike.conj_to_real, sum_inner]
    rw [heq]; exact tendstoInDistribution_proj_phase_sum hIndep hLaw t
  have hsq := hCW.continuous_comp (g := fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) (by fun_prop)
  have heq_lhs : (fun (n : ℕ) ↦ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) ∘ S n) =
      fun (i : ℕ) ω ↦
        (i : ℝ)⁻¹ * ‖∑ l ∈ Finset.range i, Complex.exp (Complex.I * θ l ω)‖ ^ 2 := by
    funext i ω; dsimp [S, V]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg i),
      ← complexToR2_sum, norm_complexToR2]
  have hident : IdentDistrib ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) ∘ complexToR2) id
      (complexGaussian1D 0 1) (expMeasure 1) := by
    refine ⟨(by fun_prop), aemeasurable_id, ?_⟩
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) ∘ complexToR2 =
        fun z : ℂ ↦ ‖z‖ ^ 2 from by funext z; simp [norm_complexToR2],
      map_norm_sq_complexGaussian1D_zero_one, Measure.map_id]
  rw [heq_lhs] at hsq
  exact ⟨hsq.forall_aemeasurable, aemeasurable_id, by simpa [hident.map_eq] using hsq.tendsto⟩

/-- By the 2D central limit theorem, continuous mapping, and Portmanteau theorem, the normalized
squared sum of i.i.d. uniform phase factors exceeds `1` with limiting probability `exp (-1)`. -/
theorem tendsto_prob_inv_mul_norm_sq_phase_sum_ge_one {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} {θ : ℕ → Ω → ℝ} (hIndep : iIndepFun θ Pr)
    (hLaw : ∀ l, HasLaw (θ l) phaseMeasure Pr) :
    Filter.Tendsto
      (fun i : ℕ ↦ Pr.real
        {ω | 1 ≤ (i : ℝ)⁻¹ * ‖∑ l ∈ Finset.range i, Complex.exp (Complex.I * θ l ω)‖ ^ 2})
      Filter.atTop (𝓝 (Real.exp (-1))) := by
  have : IsProbabilityMeasure Pr := hIndep.isProbabilityMeasure
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hdist := tendstoInDistribution_norm_sq_phase_sum rfl hIndep hLaw
  have hcoe := NNReal.tendsto_coe.mpr
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hdist.tendsto
      (E := Set.Ici (1 : ℝ)) (by simp [Measure.map_id]))
  convert hcoe using 1
  · ext i; rw [ProbabilityMeasure.coeFn_mk]; dsimp only; rw [Measure.real,
      Measure.map_apply_of_aemeasurable (hdist.forall_aemeasurable i) measurableSet_Ici]; rfl
  · rw [ProbabilityMeasure.coeFn_mk, Measure.map_id]; congr 1; dsimp only
    change Real.exp (-1) = (expMeasure 1).real (Set.Ici (1 : ℝ))
    rw [show Set.Ici (1 : ℝ) = Set.Ioi 1 ∪ {1} from by ext x; simp [le_iff_lt_or_eq, eq_comm],
      measureReal_union (by simp [Set.disjoint_iff]) (measurableSet_singleton 1),
      show (expMeasure 1).real {1} = 0 from by simp [measureReal_def], add_zero,
      measureReal_Ioi_expMeasure zero_lt_one 1]
    simp

private lemma rBar_div_log_le_bound {P : ℝ} (hP : 0 < P) (i : ℕ) :
    rBar i P / Real.log (1 + (i : ℝ) * P) ≤ 2 + Real.log (1 + P⁻¹) / Real.log (1 + P) := by
  have hlogP : 0 < Real.log (1 + P) := Real.log_pos (by linarith)
  have hlog_inv : 0 ≤ Real.log (1 + P⁻¹) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [Nat.cast_zero, zero_mul, add_zero, Real.log_one, div_zero]
    linarith [div_nonneg hlog_inv hlogP.le]
  · have hi_ge : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hlog_ge : Real.log (1 + P) ≤ Real.log (1 + (i : ℝ) * P) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hlog_pos : 0 < Real.log (1 + (i : ℝ) * P) := lt_of_lt_of_le hlogP hlog_ge
    have hpoly : 1 + (i : ℝ) ^ 2 * P ≤ (1 + (i : ℝ) * P) ^ 2 * (1 + P⁻¹) := by
      have hprod : (1 + (i : ℝ) * P) ^ 2 * (1 + P⁻¹) =
          1 + (i : ℝ) ^ 2 * P + (P⁻¹ + 2 * (i : ℝ) + 2 * (i : ℝ) * P + (i : ℝ) ^ 2 * P ^ 2) := by
        field_simp [hP.ne']; ring
      linarith [show 0 ≤ P⁻¹ + 2 * (i : ℝ) + 2 * (i : ℝ) * P + (i : ℝ) ^ 2 * P ^ 2 by positivity]
    have hlog_le : rBar i P ≤ 2 * Real.log (1 + (i : ℝ) * P) + Real.log (1 + P⁻¹) := by
      calc rBar i P ≤ Real.log (1 + (i : ℝ) ^ 2 * P) := rBar_le_bound hP.le
        _ ≤ Real.log ((1 + (i : ℝ) * P) ^ 2 * (1 + P⁻¹)) := Real.log_le_log (by positivity) hpoly
        _ = 2 * Real.log (1 + (i : ℝ) * P) + Real.log (1 + P⁻¹) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
    have hdiv_le : rBar i P / Real.log (1 + (i : ℝ) * P) ≤
        2 + Real.log (1 + P⁻¹) / Real.log (1 + (i : ℝ) * P) := by
      rw [div_le_iff₀ hlog_pos]
      calc rBar i P ≤ 2 * Real.log (1 + (i : ℝ) * P) + Real.log (1 + P⁻¹) := hlog_le
        _ = (2 + Real.log (1 + P⁻¹) / Real.log (1 + (i : ℝ) * P)) *
            Real.log (1 + (i : ℝ) * P) := by field_simp [hlog_pos.ne']
    exact hdiv_le.trans (add_le_add_right (div_le_div_of_nonneg_left hlog_inv hlogP hlog_ge) 2)

/-- Asymptotic lower bound `exp (-1) ≤ liminf rBar i P / log (1 + i P)` for `0 < P`. -/
theorem le_liminf_rBar_div_log {P : ℝ} (hP : 0 < P) :
    Real.exp (-1) ≤
      Filter.liminf (fun i : ℕ ↦ rBar i P / Real.log (1 + (i : ℝ) * P)) Filter.atTop := by
  let Ω := ℕ → ℝ
  let Pr : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ phaseMeasure
  let θ : ℕ → Ω → ℝ := fun l ω ↦ ω l
  have hIndep : iIndepFun θ Pr :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hLaw : ∀ l : ℕ, HasLaw (θ l) phaseMeasure Pr := fun l ↦
    ⟨(measurable_pi_apply l).aemeasurable, Measure.infinitePi_map_eval _ l⟩
  have hle_ev : ∀ᶠ i : ℕ in Filter.atTop,
      Pr.real {ω | 1 ≤ (i : ℝ)⁻¹ * ‖∑ l ∈ Finset.range i, Complex.exp (Complex.I * θ l ω)‖ ^ 2} ≤
        rBar i P / Real.log (1 + (i : ℝ) * P) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
    have hlog_pos : 0 < Real.log (1 + (i : ℝ) * P) :=
      Real.log_pos (by linarith [mul_pos hi_pos hP])
    let S_fn : Ω → ℂ := fun ω ↦ ∑ l ∈ Finset.range i, Complex.exp (Complex.I * θ l ω)
    let f : Ω → ℝ := fun ω ↦ Real.log (1 + ‖S_fn ω‖ ^ 2 * P)
    have hr_eq : rBar i P = ∫ ω, f ω ∂Pr := by
      rw [rBar_eq_integral_of_iIndepFun hIndep hLaw i P]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        dsimp [f, S_fn]
        rw [Fin.sum_univ_eq_sum_range (fun l ↦ Complex.exp (Complex.I * θ l ω)) i])
    have hS_meas : Measurable S_fn := Finset.measurable_sum _ fun l _ ↦
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply l)))).measurable
    have hf_int : Integrable f Pr := integrable_log_one_add_mul_norm_sq Pr hS_meas (B := (i : ℝ))
      (fun ω ↦ (norm_sum_le _ _).trans (by simp [Complex.norm_exp_I_mul_ofReal])) hP.le
    have hf_nn : ∀ᵐ ω ∂Pr, 0 ≤ f ω := Filter.Eventually.of_forall fun ω ↦
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hf_nn hf_int (Real.log (1 + (i : ℝ) * P))
    have hset : {ω : Ω | Real.log (1 + (i : ℝ) * P) ≤ f ω} =
        {ω : Ω | 1 ≤ (i : ℝ)⁻¹ * ‖S_fn ω‖ ^ 2} := by
      ext ω; simp only [Set.mem_ofPred_eq, f]
      rw [Real.log_le_log_iff (by positivity) (by positivity), add_le_add_iff_left,
        le_inv_mul_iff₀ hi_pos, mul_one, mul_le_mul_iff_left₀ hP]
    rw [hset, ← hr_eq] at hmarkov
    exact (le_div_iff₀' hlog_pos).mpr hmarkov
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun i : ℕ ↦ rBar i P / Real.log (1 + (i : ℝ) * P)) :=
    (Filter.isBoundedUnder_of (f := Filter.atTop)
      ⟨2 + Real.log (1 + P⁻¹) / Real.log (1 + P), rBar_div_log_le_bound hP⟩).isCoboundedUnder_ge
  rw [← (tendsto_prob_inv_mul_norm_sq_phase_sum_ge_one hIndep hLaw).liminf_eq (f := Filter.atTop)]
  exact Filter.liminf_le_liminf hle_ev
    (Filter.isBoundedUnder_of ⟨0, fun _ ↦ measureReal_nonneg⟩) hcobdd

/-- Unboundedness of `rBar i P` as `i → ∞` whenever `0 < P`. -/
theorem tendsto_rBar_atTop {P : ℝ} (hP : 0 < P) :
    Filter.Tendsto (fun i : ℕ ↦ rBar i P) Filter.atTop Filter.atTop := by
  let c : ℝ := (1 / 2 : ℝ) * Real.exp (-1)
  have hc_lt : c < Real.exp (-1) := by dsimp [c]; linarith [Real.exp_pos (-1)]
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun i : ℕ ↦ rBar i P / Real.log (1 + (i : ℝ) * P)) :=
    Filter.isBoundedUnder_of ⟨0, fun i ↦ div_nonneg (rBar_nonneg hP.le)
      (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))⟩
  have hev : ∀ᶠ i : ℕ in Filter.atTop, c < rBar i P / Real.log (1 + (i : ℝ) * P) :=
    Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hc_lt (le_liminf_rBar_div_log hP)) hbdd
  have hlog_tend : Filter.Tendsto (fun i : ℕ ↦ c * Real.log (1 + (i : ℝ) * P))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp
      (Filter.tendsto_atTop_mono
        (fun i : ℕ ↦ by linarith : ∀ i : ℕ, (i : ℝ) * P ≤ 1 + (i : ℝ) * P)
        (tendsto_natCast_atTop_atTop.atTop_mul_const hP)))
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlog_tend
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with i hi h1
  exact (lt_div_iff₀ (Real.log_pos (by linarith [mul_pos (Nat.cast_pos.mpr h1) hP]))).mp hi |>.le

/-! ### Gains of non-coherent joint transmission (`prop:R_NCJT`) -/

private lemma integral_pi_equiv_rBar {α : Type*} [Fintype α] {k : ℕ} (e : Fin k ≃ α) (P : ℝ) :
    ∫ t : α → ℝ, Real.log (1 + ‖∑ l : α, Complex.exp (Complex.I * t l)‖ ^ 2 * P)
        ∂(Measure.pi fun _ : α ↦ phaseMeasure) = rBar k P := by
  let ψ : (Fin k → ℝ) ≃ᵐ (α → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : α ↦ ℝ) e
  have hψ : MeasurePreserving ψ (Measure.pi fun _ : Fin k ↦ phaseMeasure)
      (Measure.pi fun _ : α ↦ phaseMeasure) :=
    measurePreserving_piCongrLeft (fun _ : α ↦ phaseMeasure) e
  rw [← hψ.integral_comp', rBar_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hsum : ∑ l : α, Complex.exp (Complex.I * ψ t l) =
      ∑ j : Fin k, Complex.exp (Complex.I * t j) := by
    rw [← e.sum_comp fun l ↦ Complex.exp (Complex.I * ψ t l)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ψ t (e j) = t j from by
      change (MeasurableEquiv.piCongrLeft (fun _ : α ↦ ℝ) e) t (e j) = t j
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]]
  rw [hsum]

/-- Conditioning on a blockage profile `b` reduces the phase average of NCJT to
`rBar (activeCount b) P`. -/
theorem integral_ncjtEffChannel_phaseMeasure {L : ℕ} (b : Fin L → Bool) {P : ℝ} (hP : 0 ≤ P) :
    ∫ t : Fin L → ℝ, Real.log (1 + ‖ncjtEffChannel b t‖ ^ 2 * P)
        ∂(Measure.pi fun _ : Fin L ↦ phaseMeasure) =
      rBar (activeCount b) P := by
  let p : Fin L → Prop := fun l ↦ b l = true
  let e : (Fin L → ℝ) ≃ᵐ ({l : Fin L // p l} → ℝ) × ({l : Fin L // ¬p l} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin L ↦ ℝ) p
  have he : MeasurePreserving e (Measure.pi fun _ : Fin L ↦ phaseMeasure)
      ((Measure.pi fun _ : {l : Fin L // p l} ↦ phaseMeasure).prod
        (Measure.pi fun _ : {l : Fin L // ¬p l} ↦ phaseMeasure)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin L ↦ phaseMeasure) p
  have hchan : ∀ (t₁ : {l : Fin L // p l} → ℝ) (t₂ : {l : Fin L // ¬p l} → ℝ),
      ncjtEffChannel b (e.symm (t₁, t₂)) =
        ∑ l : {l : Fin L // p l}, Complex.exp (Complex.I * t₁ l) := by
    intro t₁ t₂
    rw [ncjtEffChannel_apply, ← Fintype.sum_subtype_add_sum_subtype p
      fun l ↦ channelCoeff (b l) (e.symm (t₁, t₂) l)]
    have hzero : ∑ l : {l : Fin L // ¬p l}, channelCoeff (b l) (e.symm (t₁, t₂) l) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [channelCoeff_apply, Bool.eq_false_iff.mpr l.2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hval : e.symm (t₁, t₂) l = t₁ l := by
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, l.2]
    rw [hval, channelCoeff_apply, l.2]; simp
  let F : ({l : Fin L // p l} → ℝ) × ({l : Fin L // ¬p l} → ℝ) → ℝ := fun q ↦
    Real.log (1 + ‖∑ l : {l : Fin L // p l}, Complex.exp (Complex.I * q.1 l)‖ ^ 2 * P)
  have hcomp : (fun t : Fin L → ℝ ↦ Real.log (1 + ‖ncjtEffChannel b t‖ ^ 2 * P)) =
      fun t ↦ F (e t) := by
    funext t; dsimp [F]
    have h := hchan (e t).1 (e t).2
    rw [e.symm_apply_apply t] at h; rw [h]
  have hF_int : Integrable F
      ((Measure.pi fun _ : {l : Fin L // p l} ↦ phaseMeasure).prod
        (Measure.pi fun _ : {l : Fin L // ¬p l} ↦ phaseMeasure)) :=
    integrable_log_one_add_mul_norm_sq _ (measurable_sum_cexp.comp measurable_fst) (B := (L : ℝ))
      (fun q ↦ (norm_sum_cexp_le q.1).trans (by
        have hle : Fintype.card {l : Fin L // p l} ≤ L := by
          simpa using Fintype.card_subtype_le p
        exact_mod_cast hle)) hP
  have hprod_const :
      ∫ t₁ : {l : Fin L // p l} → ℝ, (∫ t₂ : {l : Fin L // ¬p l} → ℝ, F (t₁, t₂)
          ∂(Measure.pi fun _ : {l : Fin L // ¬p l} ↦ phaseMeasure))
        ∂(Measure.pi fun _ : {l : Fin L // p l} ↦ phaseMeasure) =
      ∫ t₁ : {l : Fin L // p l} → ℝ,
        Real.log (1 + ‖∑ l : {l : Fin L // p l}, Complex.exp (Complex.I * t₁ l)‖ ^ 2 * P)
          ∂(Measure.pi fun _ : {l : Fin L // p l} ↦ phaseMeasure) :=
    integral_congr_ae (Filter.Eventually.of_forall fun t₁ ↦ by
      dsimp [F]; rw [integral_const, probReal_univ, one_smul])
  rw [hcomp, he.integral_comp' F, integral_prod F hF_int, hprod_const]
  have hcard : Fintype.card {l : Fin L // p l} = activeCount b := by
    rw [Fintype.card_subtype, activeCount_apply, Finset.card_filter]
  exact integral_pi_equiv_rBar (Fintype.equivFinOfCardEq hcard).symm P

private lemma pi_bernoulli_iIndepFun (L : ℕ) (p_B : unitInterval) :
    iIndepFun (fun l (b : Fin L → Bool) ↦ b l)
      (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) :=
  iIndepFun_pi (X := fun (_ : Fin L) (x : Bool) ↦ x) fun _ ↦ measurable_id.aemeasurable

private lemma pi_bernoulli_hasLaw (L : ℕ) (p_B : unitInterval) (l : Fin L) :
    HasLaw (fun b : Fin L → Bool ↦ b l) Ber(false, true, p_B)
      (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)) :=
  (measurePreserving_eval (μ := fun _ : Fin L ↦ Ber(false, true, p_B)) l).hasLaw

/-- Law-of-total-expectation representation `ncjtErgodicRate L p_B P = E[rBar (α_L) P]`. -/
theorem ncjtErgodicRate_eq_integral_rBar {L : ℕ} {p_B : unitInterval} {P : ℝ} (hP : 0 ≤ P) :
    ncjtErgodicRate L p_B P = ∫ k : ℕ, rBar k P ∂Bin(L, σ p_B) := by
  let μb : Measure (Fin L → Bool) := Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)
  let μt : Measure (Fin L → ℝ) := Measure.pi fun _ : Fin L ↦ phaseMeasure
  have hbd : ∀ ω : (Fin L → Bool) × (Fin L → ℝ), ‖ncjtEffChannel ω.1 ω.2‖ ≤ (L : ℝ) := fun ω ↦
    (norm_sum_le _ _).trans (by
      calc ∑ l : Fin L, ‖channelCoeff (ω.1 l) (ω.2 l)‖
          ≤ ∑ _l : Fin L, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ by
            cases ω.1 l <;> simp [channelCoeff_apply, Complex.norm_exp_I_mul_ofReal]
        _ = (L : ℝ) := by simp)
  have hf_int := integrable_log_one_add_mul_norm_sq (μb.prod μt) measurable_ncjtEffChannel hbd hP
  rw [ncjtErgodicRate_apply, modelMeasure_def, integral_prod _ hf_int]
  have hinner :
      ∫ b : Fin L → Bool, (∫ t : Fin L → ℝ, Real.log (1 + ‖ncjtEffChannel b t‖ ^ 2 * P) ∂μt)
          ∂μb =
        ∫ b : Fin L → Bool, rBar (activeCount b) P ∂μb :=
    integral_congr_ae (Filter.Eventually.of_forall fun b ↦
      integral_ncjtEffChannel_phaseMeasure b hP)
  rw [hinner]
  have hBin :=
    hasLaw_activeCount_binomial (pi_bernoulli_iIndepFun L p_B) (pi_bernoulli_hasLaw L p_B)
  rw [← hBin.map_eq, integral_map hBin.aemeasurable
    (Measurable.of_discrete (f := fun k : ℕ ↦ rBar k P)).aestronglyMeasurable]

/-- Representation of `ncjtErgodicRate` as `E[rBar (activeCount β) P]` on an arbitrary
probability space. -/
theorem ncjtErgodicRate_eq_integral_activeCount {L : ℕ} {p_B : unitInterval} {P : ℝ} (hP : 0 ≤ P)
    {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {β : Fin L → Ω → Bool}
    (hIndep : iIndepFun β Pr) (hLaw : ∀ l, HasLaw (β l) Ber(false, true, p_B) Pr) :
    ncjtErgodicRate L p_B P = ∫ ω, rBar (activeCount (fun l ↦ β l ω)) P ∂Pr := by
  have hBin := hasLaw_activeCount_binomial hIndep hLaw
  rw [ncjtErgodicRate_eq_integral_rBar hP, ← hBin.map_eq, integral_map hBin.aemeasurable
    (Measurable.of_discrete (f := fun k : ℕ ↦ rBar k P)).aestronglyMeasurable]

/-- Finite binomial sum expansion of `ncjtErgodicRate L p_B P`. -/
theorem ncjtErgodicRate_eq_sum_binomial {L : ℕ} {p_B : unitInterval} {P : ℝ} (hP : 0 ≤ P) :
    ncjtErgodicRate L p_B P =
      ∑ i ∈ Finset.range (L + 1), Bin(L, σ p_B).real {i} * rBar i P := by
  rw [ncjtErgodicRate_eq_integral_rBar hP, integral_binomial, ← Nat.range_succ_eq_Iic]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [binomial_real_singleton, smul_eq_mul]

/-- Stochastic dominance of the active transmitter count `activeCount` as `L` increases. -/
theorem pi_bernoulli_prob_le_activeCount_mono (L i : ℕ) (p_B : unitInterval) :
    (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real {b | i ≤ activeCount b} ≤
      (Measure.pi fun _ : Fin (L + 1) ↦ Ber(false, true, p_B)).real {b | i ≤ activeCount b} := by
  let μL := Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)
  let μL1 := Measure.pi fun _ : Fin (L + 1) ↦ Ber(false, true, p_B)
  let e : (Fin (L + 1) → Bool) ≃ᵐ Bool × (Fin L → Bool) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) ↦ Bool) (0 : Fin (L + 1))
  have hsnd : MeasurePreserving (Prod.snd ∘ e) μL1 μL := measurePreserving_snd.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (L + 1) ↦ Ber(false, true, p_B))
      (0 : Fin (L + 1)))
  have hpre : {b : Fin (L + 1) → Bool | i ≤ activeCount (Prod.snd (e b))} ⊆
      {b : Fin (L + 1) → Bool | i ≤ activeCount b} := fun b hb ↦ by
    simp only [Set.mem_ofPred_eq] at hb ⊢
    have hsplit : activeCount b = (if b 0 then 1 else 0) + activeCount (Prod.snd (e b)) := by
      rw [activeCount_apply, Fin.sum_univ_succ, activeCount_apply]; rfl
    omega
  rw [show μL.real {b | i ≤ activeCount b} =
      μL1.real {b : Fin (L + 1) → Bool | i ≤ activeCount (Prod.snd (e b))} from by
    rw [Measure.real, Measure.real, ← hsnd.map_eq,
      Measure.map_apply hsnd.measurable .of_discrete]; rfl]
  exact measureReal_mono hpre

/-- Part (i) of Proposition `prop:R_NCJT`: NCJT always achieves at least the transmitter-selection
ergodic rate `(1 - p_B^L) log (1 + P)`. -/
theorem ncjtErgodicRate_ge_txSelection {L : ℕ} {p_B : unitInterval} {P : ℝ} (hP : 0 ≤ P) :
    (1 - (p_B : ℝ) ^ L) * Real.log (1 + P) ≤ ncjtErgodicRate L p_B P := by
  rw [ncjtErgodicRate_eq_sum_binomial hP, Finset.sum_range_succ', rBar_zero, mul_zero, add_zero]
  have hsum_ge :
      (∑ i ∈ Finset.range L, Bin(L, σ p_B).real {i + 1}) * Real.log (1 + P) ≤
        ∑ i ∈ Finset.range L, Bin(L, σ p_B).real {i + 1} * rBar (i + 1) P := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (by rw [← rBar_one P]; exact rBar_mono hP (Nat.succ_pos i)) measureReal_nonneg
  have hsum_one : ∑ i ∈ Finset.range (L + 1), Bin(L, σ p_B).real {i} = 1 := by
    have h1 := integral_binomial (n := L) (p := σ p_B) (fun _ : ℕ ↦ (1 : ℝ))
    rw [integral_const, probReal_univ, one_smul, ← Nat.range_succ_eq_Iic] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [binomial_real_singleton, smul_eq_mul, mul_one]
  rw [Finset.sum_range_succ', binomial_real_zero, unitInterval.coe_symm_eq, sub_sub_cancel]
    at hsum_one
  rwa [show ∑ i ∈ Finset.range L, Bin(L, σ p_B).real {i + 1} = 1 - (p_B : ℝ) ^ L from by linarith]
    at hsum_ge

private lemma ncjtErgodicRate_eq_sum_tail_diff (L : ℕ) (p_B : unitInterval) {P : ℝ} (hP : 0 ≤ P) :
    ncjtErgodicRate L p_B P =
      ∑ i ∈ Finset.range L,
        (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real {b | i + 1 ≤ activeCount b} *
          (rBar (i + 1) P - rBar i P) := by
  let μL := Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)
  let Δ : ℕ → ℝ := fun i ↦ rBar (i + 1) P - rBar i P
  have hr := ncjtErgodicRate_eq_integral_activeCount hP
    (pi_bernoulli_iIndepFun L p_B) (pi_bernoulli_hasLaw L p_B)
  have hfn : (fun b : Fin L → Bool ↦ rBar (activeCount b) P) =
      fun b ↦ ∑ i ∈ Finset.range L,
        {b' : Fin L → Bool | i + 1 ≤ activeCount b'}.indicator (fun _ ↦ Δ i) b := by
    funext b
    have htele : rBar (activeCount b) P = ∑ i ∈ Finset.range (activeCount b), Δ i := by
      simpa [Δ, rBar_zero] using (Finset.sum_range_sub (fun i ↦ rBar i P) (activeCount b)).symm
    have hfilt : (Finset.range L).filter (fun i ↦ i + 1 ≤ activeCount b) =
        Finset.range (activeCount b) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; have hle := activeCount_le b; omega
    rw [htele, ← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [hr, hfn, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_indicator_const _ .of_discrete, smul_eq_mul]
  · intro i _; exact Integrable.of_finite

/-- Part (ii) of Proposition `prop:R_NCJT`: `ncjtErgodicRate · p_B P` is strictly increasing in
the number of transmitters `L` whenever `p_B < 1` and `0 < P`. -/
theorem ncjtErgodicRate_strictMono {p_B : unitInterval} {P : ℝ}
    (hpB : (p_B : ℝ) < 1) (hP : 0 < P) :
    StrictMono (fun L ↦ ncjtErgodicRate L p_B P) := by
  refine strictMono_nat_of_lt_succ fun L ↦ ?_
  rw [ncjtErgodicRate_eq_sum_tail_diff L p_B hP.le,
    ncjtErgodicRate_eq_sum_tail_diff (L + 1) p_B hP.le, Finset.sum_range_succ]
  have hΔ_pos : ∀ i : ℕ, 0 < rBar (i + 1) P - rBar i P :=
    fun i ↦ sub_pos.mpr (rBar_strictMono hP (Nat.lt_succ_self i))
  have hsum_le :
      ∑ i ∈ Finset.range L,
          (Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)).real {b | i + 1 ≤ activeCount b} *
            (rBar (i + 1) P - rBar i P) ≤
        ∑ i ∈ Finset.range L,
          (Measure.pi fun _ : Fin (L + 1) ↦ Ber(false, true, p_B)).real
            {b | i + 1 ≤ activeCount b} * (rBar (i + 1) P - rBar i P) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (pi_bernoulli_prob_le_activeCount_mono L (i + 1) p_B) (hΔ_pos i).le
  have hlast_pos : 0 < (Measure.pi fun _ : Fin (L + 1) ↦ Ber(false, true, p_B)).real
      {b | L + 1 ≤ activeCount b} * (rBar (L + 1) P - rBar L P) := by
    refine mul_pos ?_ (hΔ_pos L)
    let μL1 := Measure.pi fun _ : Fin (L + 1) ↦ Ber(false, true, p_B)
    have hmono := measureReal_mono (μ := μL1) (Set.singleton_subset_iff.mpr
      (show (fun _ : Fin (L + 1) ↦ true) ∈
        {b : Fin (L + 1) → Bool | L + 1 ≤ activeCount b} by simp [activeCount_apply]))
    have hsing : μL1.real {fun _ : Fin (L + 1) ↦ true} = (1 - (p_B : ℝ)) ^ (L + 1) := by
      rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]; simp
    linarith [pow_pos (sub_pos.mpr hpB) (L + 1)]
  linarith

/-- Part (iii) of Proposition `prop:R_NCJT`: `ncjtErgodicRate L p_B P → ∞` as `L → ∞` whenever
`p_B < 1` and `0 < P`. -/
theorem tendsto_ncjtErgodicRate_atTop {p_B : unitInterval} {P : ℝ}
    (hpB : (p_B : ℝ) < 1) (hP : 0 < P) :
    Filter.Tendsto (fun L : ℕ ↦ ncjtErgodicRate L p_B P) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro M
  obtain ⟨i, hi⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rBar_atTop hP) (2 * max M 1)
  have hr_pos : 0 < rBar i P := by linarith [hi i le_rfl, le_max_right M 1]
  have hr_half : M ≤ (1 / 2 : ℝ) * rBar i P := by linarith [hi i le_rfl, le_max_left M 1]
  let μ : ℝ := 1 - (p_B : ℝ)
  have hμ_pos : 0 < μ := sub_pos.mpr hpB
  have hexp_tend : Filter.Tendsto
      (fun L : ℕ ↦ Real.exp (-2 * (L : ℝ) * (μ / 2) ^ 2 / (1 - 0) ^ 2))
      Filter.atTop (𝓝 0) := by
    rw [show (fun L : ℕ ↦ Real.exp (-2 * (L : ℝ) * (μ / 2) ^ 2 / (1 - 0) ^ 2)) =
        fun L : ℕ ↦ Real.exp (-(2 * (μ / 2) ^ 2 * (L : ℝ))) from by funext L; ring_nf]
    exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop))
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp
    (hexp_tend.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨L₂, hL₂⟩ := exists_nat_gt (2 * (i : ℝ) / μ)
  refine ⟨max L₁ (max L₂ 1), fun L hL ↦ ?_⟩
  have hL_ge₁ : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL_ge₂ : (L₂ : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_pos : (0 : ℝ) < (L : ℝ) :=
    Nat.cast_pos.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL)
  let μL : Measure (Fin L → Bool) := Measure.pi fun _ : Fin L ↦ Ber(false, true, p_B)
  let ind : Bool → ℝ := fun x ↦ if x then 1 else 0
  let Z : Fin L → (Fin L → Bool) → ℝ := fun l b ↦ ind (b l)
  have hZ_indep : iIndepFun Z μL :=
    (pi_bernoulli_iIndepFun L p_B).comp (fun _ ↦ ind) fun _ ↦ .of_discrete
  have hZ_mem : ∀ l : Fin L, ∀ᵐ b ∂μL, Z l b ∈ Set.Icc (0 : ℝ) 1 := fun l ↦
    Filter.Eventually.of_forall fun b ↦ by cases hbl : b l <;> simp [Z, ind, hbl]
  have hZ_mean : ∀ l : Fin L, ∫ b, Z l b ∂μL = μ := fun l ↦ by
    have hlaw := pi_bernoulli_hasLaw L p_B l
    change ∫ b : Fin L → Bool, ind (b l) ∂μL = μ
    rw [← integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable, hlaw.map_eq,
      show ind = ({true} : Set Bool).indicator 1 from by ext x; cases x <;> simp [ind],
      integral_indicator_one (measurableSet_singleton true)]
    simp [μ]
  have hhoeff := hoeffding_empiricalMean_le_neg_le hZ_indep
    (fun _ ↦ Measurable.of_discrete.aemeasurable) hZ_mem (by norm_num : (0 : ℝ) ≤ 1)
    (by positivity : 0 ≤ μ / 2)
  have htail_sub : {b : Fin L → Bool | activeCount b < i} ⊆
      {b : Fin L → Bool | (L : ℝ)⁻¹ * ∑ l : Fin L, (Z l b - ∫ b', Z l b' ∂μL) ≤ -(μ / 2)} :=
    fun b hb ↦ by
      simp only [Set.mem_ofPred_eq] at hb ⊢
      have hsum_eq : ∑ l : Fin L, (Z l b - ∫ b', Z l b' ∂μL) =
          (activeCount b : ℝ) - (L : ℝ) * μ := by
        simp_rw [hZ_mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Z, ind]
        rw [activeCount_cast_real]
      have hratio : (i : ℝ) / (L : ℝ) < μ / 2 := by
        rw [div_lt_iff₀ hL_pos]; linarith [(div_lt_iff₀ hμ_pos).mp (lt_of_lt_of_le hL₂ hL_ge₂)]
      rw [hsum_eq, mul_sub, inv_mul_cancel_left₀ hL_pos.ne']
      have hdiv : (L : ℝ)⁻¹ * (activeCount b : ℝ) < (i : ℝ) / (L : ℝ) := by
        rw [inv_mul_eq_div]; exact div_lt_div_of_pos_right (by exact_mod_cast hb) hL_pos
      linarith
  have hgood_ge : (1 / 2 : ℝ) ≤ μL.real {b : Fin L → Bool | i ≤ activeCount b} := by
    rw [show {b : Fin L → Bool | i ≤ activeCount b} = {b : Fin L → Bool | activeCount b < i}ᶜ from
        by ext b; simp [not_lt], measureReal_compl (MeasurableSet.of_discrete), probReal_univ]
    linarith [(measureReal_mono htail_sub).trans (hhoeff.trans (hL₁ L hL_ge₁))]
  have hBin :=
    hasLaw_activeCount_binomial (pi_bernoulli_iIndepFun L p_B) (pi_bernoulli_hasLaw L p_B)
  have hbin_ge : (1 / 2 : ℝ) ≤ (Bin(L, σ p_B)).real (Set.Ici i) := by
    rwa [show (Bin(L, σ p_B)).real (Set.Ici i) =
        μL.real {b : Fin L → Bool | i ≤ activeCount b} from by
      rw [← hBin.map_eq, map_measureReal_apply .of_discrete .of_discrete]; rfl]
  have hmarkov : (Bin(L, σ p_B)).real (Set.Ici i) * rBar i P ≤ ncjtErgodicRate L p_B P := by
    rw [ncjtErgodicRate_eq_integral_rBar hP.le, ← smul_eq_mul,
      ← integral_indicator_const (rBar i P) .of_discrete]
    refine integral_mono (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      |rBar i P| (Filter.Eventually.of_forall fun k ↦ by
        by_cases hk : k ∈ Set.Ici i <;> simp [hk]))
      (integrable_binomial fun k ↦ rBar k P) fun k ↦ ?_
    by_cases hk : k ∈ Set.Ici i
    · simp only [Set.indicator_of_mem hk]; exact rBar_mono hP.le hk
    · simp only [Set.indicator_of_notMem hk]; exact rBar_nonneg hP.le
  linarith [mul_le_mul_of_nonneg_right hbin_ge hr_pos.le]

end Papers.arxiv_2308_02324
