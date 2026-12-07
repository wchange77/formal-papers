module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Bhandari, Jakiw Pidstrigach,
   Sebastian Reich, "Affine Invariant ensemble transform methods to improve predictive uncertainty
   in neural networks", arXiv:2309.04742 (v1, 2023-09-09), https://arxiv.org/abs/2309.04742.
   Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.BurkholderDavisGundy
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2309_04742.DynamicalSystems
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.IdentDistrib
import TauCeti.Analysis.InnerProductSpace.Sylvester
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.Probability.Moments.Covariance

/-!
# Appendix A Preliminary Lemmas and Empirical Wasserstein Coupling Bounds

Appendix A analytical and probabilistic lemmas and the empirical coupling upper bound on the
$2$-Wasserstein distance under standard Lean axioms for Diksha Bhandari, Jakiw Pidstrigach, and
Sebastian Reich, *Affine Invariant ensemble transform methods to improve predictive uncertainty in
neural networks* (`arXiv:2309.04742v1`, Section 3.1.2 and Appendix A):

1. **Real-valued $L^p$ moment norm and martingale moment bounds**: `rvLpNorm`, Minkowski's
   inequality, exponent monotonicity, and the discrete Burkholder–Davis–Gundy proof of
   `high_moments_bound_sum` and `high_moments_bound_avg` with Euclidean and matrix corollaries.
2. **Fixed-kernel Gaussian expectation local Lipschitz regularity**: `fixedKernelPSDSet`,
   `fixedKernelPSDBoundedSet`, Sylvester Lipschitz continuity of `CFC.sqrt`, and quantitative plus
   local Lipschitz continuity of $(m, P) \mapsto \mathbb{E}_{\mathcal{N}(m, P)}[f]$.
3. **Coupling covariance difference and empirical $W_2$ bounds**:
   `matOpNorm_measureCov_sub_le_of_isCoupling`, `matOpNorm_empCov_sub_le`, and
   `toReal_wassersteinEDist_empMeasure_le`.

## Source correspondence
- `journal.tex` (`arXiv:2309.04742v1`): Section 3.1.2
  (`\label{equ:w2_upper_bound_coupling}`, lines 589–592), Appendix A
  (`\label{lemma:high_moments_bound}`, lines 1305–1418; `\label{sec:notation_proofs}`
  Item 4, line 1429), and Appendix B.3 (lines 1714–1715).

## Formalization notes
None in the declarations of this module.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2309_04742

/-! ### 1. Real-Valued $L^p$ Norm and High-Moments Martingale Bounds -/

section HighMomentsBound

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Real-valued $L^p$ moment norm $\mathbb{E}[|X|^p]^{1/p}$ of a scalar random variable `X`. -/
def rvLpNorm (P : Measure Ω) (p : ℝ) (X : Ω → ℝ) : ℝ := (∫ ω, |X ω| ^ p ∂P) ^ (1 / p)

theorem rvLpNorm_def (P : Measure Ω) (p : ℝ) (X : Ω → ℝ) :
    rvLpNorm P p X = (∫ ω, |X ω| ^ p ∂P) ^ (1 / p) := (rfl)

@[simp] theorem rvLpNorm_nonneg (P : Measure Ω) (p : ℝ) (X : Ω → ℝ) : 0 ≤ rvLpNorm P p X :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

theorem rvLpNorm_congr_ae {P : Measure Ω} (p : ℝ) {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    rvLpNorm P p X = rvLpNorm P p Y :=
  congrArg (· ^ (1 / p)) (integral_congr_ae (hXY.mono fun _ hω ↦ by dsimp only; rw [hω]))

/-- For `0 < p` and `X ∈ L^p(P)`, `rvLpNorm P p X` equals `(eLpNorm X (ofReal p) P).toReal`. -/
theorem rvLpNorm_eq_toReal_eLpNorm {P : Measure Ω} {p : ℝ} (hp : 0 < p) {X : Ω → ℝ}
    (hX : MemLp X (ENNReal.ofReal p) P) :
    rvLpNorm P p X = (eLpNorm X (ENNReal.ofReal p) P).toReal := by
  rw [hX.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _), rvLpNorm_def, one_div]
  simp_rw [Real.norm_eq_abs]

/-- Positive homogeneity `‖c * X‖_p = |c| * ‖X‖_p` for `0 < p`. -/
theorem rvLpNorm_const_mul (P : Measure Ω) {p : ℝ} (hp : 0 < p) (c : ℝ) (X : Ω → ℝ) :
    rvLpNorm P p (fun ω ↦ c * X ω) = |c| * rvLpNorm P p X := by
  rw [rvLpNorm_def, rvLpNorm_def, show (fun ω ↦ |c * X ω| ^ p) = fun ω ↦ |c| ^ p * |X ω| ^ p from
    funext fun ω ↦ by rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (X ω))],
    integral_const_mul, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Pointwise domination `|X| ≤ |Y|` a.e. implies `rvLpNorm P p X ≤ rvLpNorm P p Y`. -/
theorem rvLpNorm_mono {P : Measure Ω} {p : ℝ} (hp : 0 < p) {X Y : Ω → ℝ}
    (hX : AEStronglyMeasurable X P) (hY : MemLp Y (ENNReal.ofReal p) P)
    (hle : ∀ᵐ ω ∂P, |X ω| ≤ |Y ω|) : rvLpNorm P p X ≤ rvLpNorm P p Y := by
  have hle' : ∀ᵐ ω ∂P, ‖X ω‖ ≤ ‖Y ω‖ := hle.mono fun _ hω ↦ by simpa [Real.norm_eq_abs] using hω
  rw [rvLpNorm_eq_toReal_eLpNorm hp (hY.mono hX hle'), rvLpNorm_eq_toReal_eLpNorm hp hY]
  exact ENNReal.toReal_mono hY.eLpNorm_ne_top (eLpNorm_mono_ae hX hle')

/-- Minkowski triangle inequality for `rvLpNorm` when `1 ≤ p`. -/
theorem rvLpNorm_add_le {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p) {X Y : Ω → ℝ}
    (hX : MemLp X (ENNReal.ofReal p) P) (hY : MemLp Y (ENNReal.ofReal p) P) :
    rvLpNorm P p (fun ω ↦ X ω + Y ω) ≤ rvLpNorm P p X + rvLpNorm P p Y := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  change rvLpNorm P p (X + Y) ≤ _
  rw [rvLpNorm_eq_toReal_eLpNorm hp0 (hX.add hY), rvLpNorm_eq_toReal_eLpNorm hp0 hX,
    rvLpNorm_eq_toReal_eLpNorm hp0 hY, ← ENNReal.toReal_add hX.eLpNorm_ne_top hY.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hX.eLpNorm_ne_top, hY.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hp))

private lemma memLp_finset_sum_fun {ι E : Type*} [NormedAddCommGroup E] {P : Measure Ω}
    (s : Finset ι) {p : ℝ≥0∞} {X : ι → Ω → E} (hX : ∀ i ∈ s, MemLp (X i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, X i ω) p P :=
  (memLp_finsetSum' s hX).ae_eq (.of_forall fun ω ↦ Finset.sum_apply ω s X)

/-- Finite-sum Minkowski inequality for `rvLpNorm` when `1 ≤ p`. -/
theorem rvLpNorm_finset_sum_le {ι : Type*} {P : Measure Ω} (s : Finset ι) {p : ℝ} (hp : 1 ≤ p)
    {X : ι → Ω → ℝ} (hX : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P) :
    rvLpNorm P p (fun ω ↦ ∑ i ∈ s, X i ω) ≤ ∑ i ∈ s, rvLpNorm P p (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    simp_rw [Finset.sum_empty]
    have h0 : (∫ _ : Ω, |(0 : ℝ)| ^ p ∂P) = 0 := by simp [Real.zero_rpow hp0.ne']
    rw [rvLpNorm_def, h0, Real.zero_rpow (one_div_ne_zero hp0.ne')]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := rvLpNorm_add_le hp (hX a (Finset.mem_insert_self a s))
      (memLp_finset_sum_fun s fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))
    linarith [ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)]

/-- Monotonicity `rvLpNorm P p X ≤ rvLpNorm P q X` for `0 < p ≤ q` on a probability space. -/
theorem rvLpNorm_le_of_le {P : Measure Ω} [IsProbabilityMeasure P] {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) {X : Ω → ℝ} (hX : MemLp X (ENNReal.ofReal q) P) :
    rvLpNorm P p X ≤ rvLpNorm P q X := by
  have hpq' : ENNReal.ofReal p ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hpq
  rw [rvLpNorm_eq_toReal_eLpNorm hp (hX.mono_exponent hpq'),
    rvLpNorm_eq_toReal_eLpNorm (hp.trans_le hpq) hX]
  exact ENNReal.toReal_mono hX.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hpq')

/-- Explicit positive constant $C_p = \mathrm{discreteBdgConst}(p)^{1/p}$ for high moments. -/
def highMomentsConst (p : ℝ) : ℝ := MeasureTheory.discreteBdgConst p ^ (1 / p)

theorem highMomentsConst_def (p : ℝ) :
    highMomentsConst p = MeasureTheory.discreteBdgConst p ^ (1 / p) := (rfl)

theorem highMomentsConst_pos (p : ℝ) : 0 < highMomentsConst p :=
  Real.rpow_pos_of_pos (MeasureTheory.discreteBdgConst_pos p) (1 / p)

theorem highMomentsConst_nonneg (p : ℝ) : 0 ≤ highMomentsConst p := (highMomentsConst_pos p).le

/-- Uniform-moment martingale sum bound via discrete Burkholder–Davis–Gundy. -/
theorem high_moments_bound_sum_of_le {P : Measure Ω} [IsProbabilityMeasure P] {p M : ℝ}
    (hp : 1 ≤ p) (hM : 0 ≤ M) {J : ℕ} {ξ : Fin J → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun ξ P) (hmean : ∀ j, ∫ ω, ξ j ω ∂P = 0)
    (hLp : ∀ j, MemLp (ξ j) (ENNReal.ofReal (2 * p)) P)
    (hbdd : ∀ j, rvLpNorm P (2 * p) (ξ j) ≤ M) :
    rvLpNorm P p (fun ω ↦ ∑ j : Fin J, ξ j ω) ≤ highMomentsConst p * M * Real.sqrt J := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp2_pos : 0 < p / 2 := by positivity
  let ξ' : Fin J → Ω → ℝ := fun j ↦ (hLp j).aestronglyMeasurable.aemeasurable.mk (ξ j)
  have hξ'_meas : ∀ j, Measurable (ξ' j) :=
    fun j ↦ (hLp j).aestronglyMeasurable.aemeasurable.measurable_mk
  have hξ'_ae : ∀ j, ξ' j =ᵐ[P] ξ j :=
    fun j ↦ (hLp j).aestronglyMeasurable.aemeasurable.ae_eq_mk.symm
  have hξ'_lp : ∀ j, MemLp (ξ' j) (ENNReal.ofReal (2 * p)) P :=
    fun j ↦ (hLp j).ae_eq (hξ'_ae j).symm
  have hindep' : ProbabilityTheory.iIndepFun ξ' P :=
    (ProbabilityTheory.iIndepFun_congr fun j ↦ (hξ'_ae j).symm).mp hindep
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› :=
    { seq n := ⨆ (j : Fin J) (_ : j.1 < n), MeasurableSpace.comap (ξ' j) inferInstance
      mono' _ _ hmn := biSup_mono fun _ hj ↦ hj.trans_le hmn
      le' _ := iSup₂_le fun j _ ↦ (hξ'_meas j).comap_le }
  let S : ℕ → Ω → ℝ := fun n ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin J ↦ j.1 < n), ξ' j
  have hS_inc : ∀ k : ℕ, S (k + 1) - S k = if hk : k < J then ξ' ⟨k, hk⟩ else 0 := fun k ↦ by
    by_cases hk : k < J
    · simp only [hk, ↓reduceDIte, S]
      have hfilt : Finset.univ.filter (fun j : Fin J ↦ j.1 < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin J ↦ j.1 < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp : (⟨k, hk⟩ : Fin J) ∉ _), add_sub_cancel_right]
    · simp only [hk, ↓reduceDIte, S]
      have hfilt : Finset.univ.filter (fun j : Fin J ↦ j.1 < k + 1) =
          Finset.univ.filter (fun j : Fin J ↦ j.1 < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt, sub_self]
  have hS_mg : Martingale S ℱ P := by
    have h1 : ENNReal.ofReal 1 = (1 : ℝ≥0∞) := by simp
    refine martingale_of_condExp_sub_eq_zero_nat (fun n ↦ ?_) (fun n ↦ ?_) (fun k ↦ ?_)
    · exact Finset.stronglyMeasurable_sum _ fun j hj ↦ (Measurable.of_comap_le
        (le_iSup₂ (f := fun (j : Fin J) (_ : j.1 < n) ↦
          MeasurableSpace.comap (ξ' j) inferInstance) j
          (Finset.mem_filter.mp hj).2)).stronglyMeasurable
    · exact (memLp_finsetSum' _ fun j _ ↦ h1 ▸ (hξ'_lp j).mono_exponent
        (ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ 2 * p))).integrable le_rfl
    · rw [hS_inc k]
      by_cases hk : k < J
      · simp only [hk, ↓reduceDIte]
        let jk : Fin J := ⟨k, hk⟩
        have hdisj : Disjoint ({jk} : Set (Fin J)) {j : Fin J | j.1 < k} := by
          rw [Set.disjoint_singleton_left]; simp [jk]
        have hind_step : Indep (MeasurableSpace.comap (ξ' jk) inferInstance) (ℱ k) P := by
          simpa [ℱ] using ProbabilityTheory.indep_iSup_of_disjoint (fun j ↦ (hξ'_meas j).comap_le)
            ((ProbabilityTheory.iIndepFun_iff_iIndep _ _ _).mp hindep') hdisj
        have hce := condExp_indep_eq (hξ'_meas jk).comap_le (ℱ.le k)
          (Measurable.of_comap_le le_rfl).stronglyMeasurable hind_step
        rw [(integral_congr_ae (hξ'_ae jk)).trans (hmean jk)] at hce
        exact hce
      · simp only [hk, ↓reduceDIte]; exact Filter.EventuallyEq.of_eq condExp_zero
  have hqv_eq : ∀ ω, quadraticVariation S J ω = ∑ j : Fin J, (ξ' j ω) ^ 2 := fun ω ↦ by
    rw [quadraticVariation_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hstep : S (j.1 + 1) ω - S j.1 ω = ξ' j ω := by
      simpa only [Pi.sub_apply, j.2, ↓reduceDIte, Fin.eta] using congrFun (hS_inc j.1) ω
    rw [hstep, Real.norm_eq_abs, sq_abs]
  let η : Fin J → Ω → ℝ := fun j ω ↦ (ξ' j ω) ^ 2
  have hpow_id : ∀ (j : Fin J) (ω : Ω), (ξ' j ω ^ 2) ^ p = |ξ' j ω| ^ (2 * p) := fun j ω ↦ by
    rw [← sq_abs (ξ' j ω), ← Real.rpow_natCast |ξ' j ω| 2, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hη_lp : ∀ j, MemLp (η j) (ENNReal.ofReal p) P := fun j ↦ by
    refine (integrable_norm_rpow_iff ((hξ'_meas j).pow_const 2).aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hp0.le]
    have hint := (hξ'_lp j).integrable_norm_rpow
      (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by positivity)] at hint
    exact hint.congr (.of_forall fun ω ↦ by
      dsimp only [η]; rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, hpow_id j ω])
  have hη_norm : ∀ j, rvLpNorm P p (η j) ≤ M ^ 2 := fun j ↦ by
    have heq : rvLpNorm P p (η j) = rvLpNorm P (2 * p) (ξ j) ^ 2 := by
      rw [← rvLpNorm_congr_ae (2 * p) (hξ'_ae j), rvLpNorm_def, rvLpNorm_def,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        show 1 / (2 * p) * ((2 : ℕ) : ℝ) = 1 / p by push_cast; field_simp [hp0.ne']]
      exact congrArg (· ^ (1 / p)) (integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only [η]; rw [abs_of_nonneg (sq_nonneg _), hpow_id j ω]))
    exact heq ▸ pow_le_pow_left₀ (rvLpNorm_nonneg _ _ _) (hbdd j) 2
  have hQV_lp : MemLp (quadraticVariation S J) (ENNReal.ofReal p) P :=
    (memLp_finset_sum_fun Finset.univ fun j _ ↦ hη_lp j).ae_eq
      (.of_forall fun ω ↦ (hqv_eq ω).symm)
  have hquad : Integrable (fun ω ↦ quadraticVariation S J ω ^ (p / 2)) P := by
    have h1 := (hQV_lp.mono_exponent
      (ENNReal.ofReal_le_ofReal (by linarith : p / 2 ≤ p))).integrable_norm_rpow
        (ENNReal.ofReal_ne_zero_iff.mpr hp2_pos) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp2_pos.le] at h1
    exact h1.congr (.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_of_nonneg (quadraticVariation_nonneg S J ω)])
  have hbdg := hS_mg.integral_abs_rpow_le_quadraticVariation (.of_forall fun _ ↦ by simp [S])
    hp J hquad
  have hQV_jensen : ∫ ω, quadraticVariation S J ω ^ (p / 2) ∂P ≤
      rvLpNorm P p (quadraticVariation S J) ^ (p / 2) := by
    have hid : ∫ ω, quadraticVariation S J ω ^ (p / 2) ∂P =
        rvLpNorm P (p / 2) (quadraticVariation S J) ^ (p / 2) := by
      have hnn : 0 ≤ ∫ ω, |quadraticVariation S J ω| ^ (p / 2) ∂P :=
        integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg (quadraticVariation S J ω)) (p / 2)
      rw [rvLpNorm_def, ← Real.rpow_mul hnn, one_div_mul_cancel hp2_pos.ne', Real.rpow_one]
      exact integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [abs_of_nonneg (quadraticVariation_nonneg S J ω)])
    exact hid ▸ Real.rpow_le_rpow (rvLpNorm_nonneg _ _ _)
      (rvLpNorm_le_of_le hp2_pos (by linarith) hQV_lp) hp2_pos.le
  have hQV_tri : rvLpNorm P p (quadraticVariation S J) ≤ (M * Real.sqrt J) ^ 2 := by
    rw [rvLpNorm_congr_ae p (.of_forall hqv_eq)]
    exact (rvLpNorm_finset_sum_le Finset.univ hp fun j _ ↦ hη_lp j).trans
      ((Finset.sum_le_sum fun j _ ↦ hη_norm j).trans_eq
        (by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg J), mul_comm]))
  have hSJ_ae : (fun ω ↦ ∑ j : Fin J, ξ j ω) =ᵐ[P] S J := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hξ'_ae j).symm] with ω hω
    simp only [S, Finset.filter_true_of_mem fun (j : Fin J) _ ↦ j.2, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ hω j
  rw [rvLpNorm_congr_ae p hSJ_ae, rvLpNorm_def]
  have hint_le : ∫ ω, |S J ω| ^ p ∂P ≤
      MeasureTheory.discreteBdgConst p * ((M * Real.sqrt J) ^ 2) ^ (p / 2) :=
    hbdg.trans (mul_le_mul_of_nonneg_left
      (hQV_jensen.trans (Real.rpow_le_rpow (rvLpNorm_nonneg _ _ _) hQV_tri hp2_pos.le))
      (MeasureTheory.discreteBdgConst_pos p).le)
  refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    hint_le (by positivity)).trans_eq ?_
  have hMJ : 0 ≤ M * Real.sqrt J := mul_nonneg hM (Real.sqrt_nonneg _)
  rw [Real.mul_rpow (MeasureTheory.discreteBdgConst_pos p).le (by positivity),
    ← highMomentsConst_def, ← Real.rpow_natCast (M * Real.sqrt J) 2, ← Real.rpow_mul hMJ,
    ← Real.rpow_mul hMJ,
    show ((2 : ℕ) : ℝ) * (p / 2) * (1 / p) = 1 by push_cast; field_simp [hp0.ne'],
    Real.rpow_one, mul_assoc]

/-- **High-moments martingale sum bound** for centered i.i.d. random variables. -/
theorem high_moments_bound_sum {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} (hp : 1 ≤ p)
    {J : ℕ} (hJ : 0 < J) {ξ : Fin J → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun ξ P)
    (hident : ∀ j, ProbabilityTheory.IdentDistrib (ξ j) (ξ ⟨0, hJ⟩) P P)
    (hmean : ∫ ω, ξ ⟨0, hJ⟩ ω ∂P = 0) (hLp : MemLp (ξ ⟨0, hJ⟩) (ENNReal.ofReal (2 * p)) P) :
    rvLpNorm P p (fun ω ↦ ∑ j : Fin J, ξ j ω) ≤
      highMomentsConst p * rvLpNorm P (2 * p) (ξ ⟨0, hJ⟩) * Real.sqrt J := by
  have hp2 : 0 < 2 * p := by linarith
  have hLp_all : ∀ j, MemLp (ξ j) (ENNReal.ofReal (2 * p)) P :=
    fun j ↦ (hident j).symm.memLp_snd hLp
  refine high_moments_bound_sum_of_le hp (rvLpNorm_nonneg _ _ _) hindep
    (fun j ↦ (hident j).integral_eq.trans hmean) hLp_all fun j ↦ ?_
  rw [rvLpNorm_eq_toReal_eLpNorm hp2 (hLp_all j), rvLpNorm_eq_toReal_eLpNorm hp2 hLp,
    (hident j).eLpNorm_eq]

/-- Uniform-moment high-moments bound for empirical averages `(1 / J) * ∑ j, ξ_j`. -/
theorem high_moments_bound_avg_of_le {P : Measure Ω} [IsProbabilityMeasure P] {p M : ℝ}
    (hp : 1 ≤ p) (hM : 0 ≤ M) {J : ℕ} (hJ : 0 < J) {ξ : Fin J → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun ξ P) (hmean : ∀ j, ∫ ω, ξ j ω ∂P = 0)
    (hLp : ∀ j, MemLp (ξ j) (ENNReal.ofReal (2 * p)) P)
    (hbdd : ∀ j, rvLpNorm P (2 * p) (ξ j) ≤ M) :
    rvLpNorm P p (fun ω ↦ (1 / (J : ℝ)) * ∑ j : Fin J, ξ j ω) ≤
      highMomentsConst p * M * (J : ℝ) ^ (-1 / 2 : ℝ) := by
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  rw [rvLpNorm_const_mul P (zero_lt_one.trans_le hp), abs_of_pos (one_div_pos.mpr hJpos)]
  refine (mul_le_mul_of_nonneg_left (high_moments_bound_sum_of_le hp hM hindep hmean hLp hbdd)
    (by positivity)).trans_eq ?_
  rw [show (1 / (J : ℝ)) * (highMomentsConst p * M * Real.sqrt J) =
      highMomentsConst p * M * ((J : ℝ)⁻¹ * Real.sqrt J) by ring,
    ← Real.rpow_neg_one (J : ℝ), Real.sqrt_eq_rpow, ← Real.rpow_add hJpos]
  congr 2; ring

/-- **High-moments empirical average bound** for centered i.i.d. random variables. -/
theorem high_moments_bound_avg {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} (hp : 1 ≤ p)
    {J : ℕ} (hJ : 0 < J) {ξ : Fin J → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun ξ P)
    (hident : ∀ j, ProbabilityTheory.IdentDistrib (ξ j) (ξ ⟨0, hJ⟩) P P)
    (hmean : ∫ ω, ξ ⟨0, hJ⟩ ω ∂P = 0) (hLp : MemLp (ξ ⟨0, hJ⟩) (ENNReal.ofReal (2 * p)) P) :
    rvLpNorm P p (fun ω ↦ (1 / (J : ℝ)) * ∑ j : Fin J, ξ j ω) ≤
      highMomentsConst p * rvLpNorm P (2 * p) (ξ ⟨0, hJ⟩) * (J : ℝ) ^ (-1 / 2 : ℝ) := by
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  rw [rvLpNorm_const_mul P (zero_lt_one.trans_le hp), abs_of_pos (one_div_pos.mpr hJpos)]
  refine (mul_le_mul_of_nonneg_left (high_moments_bound_sum hp hJ hindep hident hmean hLp)
    (by positivity)).trans_eq ?_
  rw [show (1 / (J : ℝ)) * (highMomentsConst p * rvLpNorm P (2 * p) (ξ ⟨0, hJ⟩) * Real.sqrt J) =
      highMomentsConst p * rvLpNorm P (2 * p) (ξ ⟨0, hJ⟩) * ((J : ℝ)⁻¹ * Real.sqrt J) by ring,
    ← Real.rpow_neg_one (J : ℝ), Real.sqrt_eq_rpow, ← Real.rpow_add hJpos]
  congr 2; ring

private lemma sqrt_sum_sq_le_sum_abs {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Real.sqrt (∑ i : ι, v i ^ 2) ≤ ∑ i : ι, |v i| := by
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  rw [sq, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [← sq_abs (v i), sq]).trans_le
    (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun k ↦ |v k|) (fun _ _ ↦ abs_nonneg _) hi) (abs_nonneg _))

private lemma high_moments_bound_avg_sum_abs {ι : Type*} [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : ℕ} (hJ : 0 < J) {p M : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M)
    {Z : ι → Fin J → Ω → ℝ} (hindep : ∀ i, ProbabilityTheory.iIndepFun (Z i) P)
    (hmean : ∀ i j, ∫ ω, Z i j ω ∂P = 0)
    (hLp : ∀ i j, MemLp (Z i j) (ENNReal.ofReal (2 * p)) P)
    (hbdd : ∀ i j, rvLpNorm P (2 * p) (Z i j) ≤ M) {Y : Ω → ℝ}
    (hY_sm : AEStronglyMeasurable Y P)
    (hY_le : ∀ ω, |Y ω| ≤ ∑ i : ι, |(1 / (J : ℝ)) * ∑ j : Fin J, Z i j ω|) :
    rvLpNorm P p Y ≤ (Fintype.card ι : ℝ) * highMomentsConst p * M * (J : ℝ) ^ (-1 / 2 : ℝ) := by
  let A : ι → Ω → ℝ := fun i ω ↦ ‖(1 / (J : ℝ)) * ∑ j : Fin J, Z i j ω‖
  have hA_lp : ∀ i, MemLp (A i) (ENNReal.ofReal p) P := fun i ↦
    ((memLp_finset_sum_fun Finset.univ fun j _ ↦ (hLp i j).mono_exponent
      (ENNReal.ofReal_le_ofReal (by linarith : p ≤ 2 * p))).const_mul (1 / (J : ℝ))).norm
  have hA_bdd : ∀ i, rvLpNorm P p (A i) ≤ highMomentsConst p * M * (J : ℝ) ^ (-1 / 2 : ℝ) := by
    intro i
    have heq : rvLpNorm P p (A i) =
        rvLpNorm P p (fun ω ↦ (1 / (J : ℝ)) * ∑ j : Fin J, Z i j ω) := by
      simp [A, rvLpNorm_def, Real.norm_eq_abs]
    exact heq ▸ high_moments_bound_avg_of_le hp hM hJ (hindep i) (hmean i) (hLp i) (hbdd i)
  have hmono : rvLpNorm P p Y ≤ rvLpNorm P p (fun ω ↦ ∑ i : ι, A i ω) :=
    rvLpNorm_mono (zero_lt_one.trans_le hp) hY_sm
      (memLp_finset_sum_fun Finset.univ fun i _ ↦ hA_lp i) (.of_forall fun ω ↦ by
        dsimp only [A]; simp_rw [Real.norm_eq_abs]; exact (hY_le ω).trans (le_abs_self _))
  calc
    rvLpNorm P p Y ≤ ∑ i : ι, rvLpNorm P p (A i) :=
      hmono.trans (rvLpNorm_finset_sum_le Finset.univ hp fun i _ ↦ hA_lp i)
    _ ≤ ∑ _i : ι, (highMomentsConst p * M * (J : ℝ) ^ (-1 / 2 : ℝ)) :=
      Finset.sum_le_sum fun i _ ↦ hA_bdd i
    _ = (Fintype.card ι : ℝ) * highMomentsConst p * M * (J : ℝ) ^ (-1 / 2 : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Euclidean-vector corollary of `high_moments_bound_avg_of_le`. -/
theorem high_moments_bound_avg_euclidean {P : Measure Ω} [IsProbabilityMeasure P] {D J : ℕ}
    (hJ : 0 < J) {p M : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M)
    {ξ : Fin J → Ω → EuclideanSpace ℝ (Fin D)} (hindep : ProbabilityTheory.iIndepFun ξ P)
    (hmean : ∀ j, ∫ ω, ξ j ω ∂P = 0) (hLp : ∀ j, MemLp (ξ j) (ENNReal.ofReal (2 * p)) P)
    (hbdd : ∀ j, rvLpNorm P (2 * p) (fun ω ↦ ‖ξ j ω‖) ≤ M) :
    rvLpNorm P p (fun ω ↦ ‖((J : ℝ)⁻¹) • ∑ j : Fin J, ξ j ω‖) ≤
      (D : ℝ) * highMomentsConst p * M * (J : ℝ) ^ (-1 / 2 : ℝ) := by
  let proj : Fin D → EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  have hvec_sm : AEStronglyMeasurable (fun ω ↦ ‖((J : ℝ)⁻¹) • ∑ j : Fin J, ξ j ω‖) P :=
    ((memLp_finset_sum_fun Finset.univ fun j _ ↦
      (hLp j).mono_exponent (ENNReal.ofReal_le_ofReal (by linarith : p ≤ 2 * p))).const_smul
        ((J : ℝ)⁻¹)).norm.aestronglyMeasurable
  simpa using high_moments_bound_avg_sum_abs (ι := Fin D) hJ hp hM (Z := fun i j ω ↦ ξ j ω i)
    (fun i ↦ hindep.comp (fun _ ↦ proj i) (fun _ ↦ (proj i).continuous.measurable))
    (fun i j ↦ by
      have hc := (proj i).integral_comp_comm
        ((hLp j).integrable (by simpa using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ 2 * p)))
      simpa [proj, hmean j] using hc)
    (fun i j ↦ (proj i).comp_memLp' (hLp j))
    (fun i j ↦ (rvLpNorm_mono (by linarith) ((proj i).comp_memLp' (hLp j)).aestronglyMeasurable
      (hLp j).norm (.of_forall fun ω ↦ by
        rw [abs_of_nonneg (norm_nonneg _), ← Real.norm_eq_abs]
        simpa [proj] using PiLp.norm_apply_le (ξ j ω) i)).trans (hbdd j))
    hvec_sm fun ω ↦ by
      rw [abs_of_nonneg (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
      rw [EuclideanSpace.norm_sq_eq]
      exact (Real.sqrt_le_sqrt (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
        simp [WithLp.ofLp_sum, Finset.sum_apply, one_div, Real.norm_eq_abs,
          mul_pow, sq_abs]))).trans (sqrt_sum_sq_le_sum_abs _)

/-- Matrix Frobenius-norm corollary of `high_moments_bound_avg_of_le`. -/
theorem high_moments_bound_avg_matrix_frob {P : Measure Ω} [IsProbabilityMeasure P] {m n J : ℕ}
    (hJ : 0 < J) {p M : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M)
    {Ξ : Fin J → Ω → Matrix (Fin m) (Fin n) ℝ} (hindep : ProbabilityTheory.iIndepFun Ξ P)
    (hmean : ∀ j i k, ∫ ω, Ξ j ω i k ∂P = 0)
    (hLp : ∀ j i k, MemLp (fun ω ↦ Ξ j ω i k) (ENNReal.ofReal (2 * p)) P)
    (hbdd : ∀ j i k, rvLpNorm P (2 * p) (fun ω ↦ Ξ j ω i k) ≤ M) :
    rvLpNorm P p (fun ω ↦ matFrobNorm (((J : ℝ)⁻¹) • ∑ j : Fin J, Ξ j ω)) ≤
      (m : ℝ) * (n : ℝ) * highMomentsConst p * M * (J : ℝ) ^ (-1 / 2 : ℝ) := by
  have hsum_eq : ∀ ω, ∑ i : Fin m, ∑ k : Fin n, (((J : ℝ)⁻¹) • ∑ j : Fin J, Ξ j ω) i k ^ 2 =
      ∑ ik : Fin m × Fin n, ((1 / (J : ℝ)) * ∑ j : Fin J, Ξ j ω ik.1 ik.2) ^ 2 := fun ω ↦ by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [Matrix.smul_apply, Matrix.sum_apply, one_div]
  have hfrob_sm : AEStronglyMeasurable
      (fun ω ↦ matFrobNorm (((J : ℝ)⁻¹) • ∑ j : Fin J, Ξ j ω)) P := by
    have hsq : AEStronglyMeasurable
        (fun ω ↦ ∑ ik : Fin m × Fin n, ((1 / (J : ℝ)) * ∑ j : Fin J, Ξ j ω ik.1 ik.2) ^ 2) P :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun ik _ ↦
        (continuous_pow 2).comp_aestronglyMeasurable
          ((memLp_finset_sum_fun Finset.univ fun j _ ↦ (hLp j ik.1 ik.2).mono_exponent
            (ENNReal.ofReal_le_ofReal (by linarith : p ≤ 2 * p))).const_mul
              (1 / (J : ℝ))).aestronglyMeasurable
    refine (Real.continuous_sqrt.comp_aestronglyMeasurable hsq).congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [← Real.sqrt_sq (matFrobNorm_nonneg _), matFrobNorm_sq_eq_sum, hsum_eq ω]
  have hmain := high_moments_bound_avg_sum_abs (ι := Fin m × Fin n) hJ hp hM
    (Z := fun ik j ω ↦ Ξ j ω ik.1 ik.2)
    (fun ik ↦ hindep.comp (fun _ B ↦ B ik.1 ik.2)
      (fun _ ↦ (measurable_pi_apply ik.2).comp (measurable_pi_apply ik.1)))
    (fun ik j ↦ hmean j ik.1 ik.2) (fun ik j ↦ hLp j ik.1 ik.2) (fun ik j ↦ hbdd j ik.1 ik.2)
    hfrob_sm fun ω ↦ by
      rw [abs_of_nonneg (matFrobNorm_nonneg _), ← Real.sqrt_sq (matFrobNorm_nonneg _),
        matFrobNorm_sq_eq_sum, hsum_eq ω]
      exact sqrt_sum_sq_le_sum_abs _
  simpa [Nat.cast_mul, mul_assoc] using hmain

end HighMomentsBound

/-! ### 2. Fixed-Kernel PSD Strata and Gaussian Expectation Local Lipschitz Regularity -/

section GaussianLocalLipschitz

variable {D : ℕ}

/-- Fixed-kernel PSD stratum $A = \{(m, P) : P \succeq 0,\; \ker P = S\}$. -/
def fixedKernelPSDSet (S : Submodule ℝ (EuclideanSpace ℝ (Fin D))) :
    Set (EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ) :=
  { q | q.2.PosSemidef ∧ LinearMap.ker q.2.toEuclideanLin = S }

theorem fixedKernelPSDSet_def (S : Submodule ℝ (EuclideanSpace ℝ (Fin D))) :
    fixedKernelPSDSet S = { q | q.2.PosSemidef ∧ LinearMap.ker q.2.toEuclideanLin = S } := (rfl)

@[simp] theorem mem_fixedKernelPSDSet {S : Submodule ℝ (EuclideanSpace ℝ (Fin D))}
    {q : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ} :
    q ∈ fixedKernelPSDSet S ↔ q.2.PosSemidef ∧ LinearMap.ker q.2.toEuclideanLin = S := Iff.rfl

/-- Bounded coercivity subset $A_R \subseteq A$ with spectral floor $1/R$ on $S^\perp$. -/
def fixedKernelPSDBoundedSet (S : Submodule ℝ (EuclideanSpace ℝ (Fin D))) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ) :=
  { q ∈ fixedKernelPSDSet S |
    (∀ v ∈ Sᗮ, (1 / R) * ‖v‖ ^ 2 ≤ ⟪q.2.toEuclideanLin v, v⟫) ∧ matOpNorm q.2 ≤ R ∧ ‖q.1‖ ≤ R }

theorem fixedKernelPSDBoundedSet_def (S : Submodule ℝ (EuclideanSpace ℝ (Fin D))) (R : ℝ) :
    fixedKernelPSDBoundedSet S R = { q ∈ fixedKernelPSDSet S |
      (∀ v ∈ Sᗮ, (1 / R) * ‖v‖ ^ 2 ≤ ⟪q.2.toEuclideanLin v, v⟫) ∧
        matOpNorm q.2 ≤ R ∧ ‖q.1‖ ≤ R } := (rfl)

@[simp] theorem mem_fixedKernelPSDBoundedSet {S : Submodule ℝ (EuclideanSpace ℝ (Fin D))} {R : ℝ}
    {q : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ} :
    q ∈ fixedKernelPSDBoundedSet S R ↔ q ∈ fixedKernelPSDSet S ∧
      (∀ v ∈ Sᗮ, (1 / R) * ‖v‖ ^ 2 ≤ ⟪q.2.toEuclideanLin v, v⟫) ∧
      matOpNorm q.2 ≤ R ∧ ‖q.1‖ ≤ R := Iff.rfl

theorem fixedKernelPSDBoundedSet_mono (S : Submodule ℝ (EuclideanSpace ℝ (Fin D)))
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) :
    fixedKernelPSDBoundedSet S R₁ ⊆ fixedKernelPSDBoundedSet S R₂ := fun _ ⟨hqS, hc, hop, hm⟩ ↦
  ⟨hqS, fun v hv ↦ (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hR₁ hR)
    (sq_nonneg _)).trans (hc v hv), hop.trans hR, hm.trans hR⟩

private lemma inner_symm_toEuclideanLin {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ (Fin D)) : ⟪M.toEuclideanLin x, y⟫ = ⟪x, M.toEuclideanLin y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hM.apply i j]; ring

private lemma toEuclideanLin_sqrt_comp {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.PosSemidef)
    (x : EuclideanSpace ℝ (Fin D)) :
    (CFC.sqrt P).toEuclideanLin ((CFC.sqrt P).toEuclideanLin x) = P.toEuclideanLin x := by
  have hQQ : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  conv_rhs => rw [← hQQ]
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_eq_inner_sqrt {P : Matrix (Fin D) (Fin D) ℝ}
    (hP : P.PosSemidef) (x y : EuclideanSpace ℝ (Fin D)) :
    ⟪P.toEuclideanLin x, y⟫ =
      ⟪(CFC.sqrt P).toEuclideanLin x, (CFC.sqrt P).toEuclideanLin y⟫ := by
  rw [← toEuclideanLin_sqrt_comp hP x, inner_symm_toEuclideanLin
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg P)).isHermitian.isSymm]

private lemma ker_sqrt_eq_ker {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.PosSemidef) :
    LinearMap.ker (CFC.sqrt P).toEuclideanLin = LinearMap.ker P.toEuclideanLin := by
  ext x; simp only [LinearMap.mem_ker]
  refine ⟨fun hx ↦ by rw [← toEuclideanLin_sqrt_comp hP x, hx, map_zero], fun hx ↦ ?_⟩
  have h0 := inner_toEuclideanLin_eq_inner_sqrt hP x x
  rw [hx, inner_zero_left, real_inner_self_eq_norm_sq] at h0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0.symm)

private lemma exists_coercive_on_orthogonal {S : Submodule ℝ (EuclideanSpace ℝ (Fin D))}
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.PosSemidef)
    (hker : LinearMap.ker P.toEuclideanLin = S) :
    ∃ c > 0, ∀ v ∈ Sᗮ, c * ‖v‖ ^ 2 ≤ ⟪P.toEuclideanLin v, v⟫ := by
  let K : Set ↥Sᗮ := Metric.sphere (0 : ↥Sᗮ) 1
  rcases K.eq_empty_or_nonempty with hK | hKne
  · refine ⟨1, zero_lt_one, fun v hv ↦ ?_⟩
    have hv0 : v = 0 := by
      by_contra hv_ne
      exact hK.subset (show (‖v‖⁻¹ • ⟨v, hv⟩ : ↥Sᗮ) ∈ K by
        simp [K, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)])
    simp [hv0]
  · let φ : ↥Sᗮ → ℝ := fun u ↦ ⟪P.toEuclideanLin u.1, u.1⟫
    have hφ_cont : Continuous φ :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) P).continuous.comp continuous_subtype_val).inner
        continuous_subtype_val
    obtain ⟨u₀, hu₀K, hu₀_min⟩ := (isCompact_sphere (0 : ↥Sᗮ) 1).exists_isMinOn hKne
      hφ_cont.continuousOn
    have hu₀_pos : 0 < φ u₀ := by
      let w : EuclideanSpace ℝ (Fin D) := u₀.1
      have hnorm1 : ‖w‖ = 1 := by simpa [K, w] using hu₀K
      change 0 < ⟪P.toEuclideanLin w, w⟫
      rw [inner_toEuclideanLin_eq_inner_sqrt hP, real_inner_self_eq_norm_sq]
      refine sq_pos_of_ne_zero fun hzero ↦ ?_
      have hmemS : w ∈ S := hker ▸ (ker_sqrt_eq_ker hP ▸ LinearMap.mem_ker.mpr
        (norm_eq_zero.mp hzero))
      have h0 : ⟪w, w⟫ = 0 := (S.mem_orthogonal w).mp u₀.2 w hmemS
      rw [real_inner_self_eq_norm_sq, hnorm1] at h0; norm_num at h0
    refine ⟨φ u₀, hu₀_pos, fun v hv ↦ ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have huK : (‖v‖⁻¹ • ⟨v, hv⟩ : ↥Sᗮ) ∈ K := by simp [K, norm_smul, inv_mul_cancel₀ hvn.ne']
      have hle : φ u₀ ≤ ‖v‖⁻¹ ^ 2 * ⟪P.toEuclideanLin v, v⟫ := (hu₀_min huK).trans_eq (by
        simp only [φ, Submodule.coe_smul_of_tower, map_smul, real_inner_smul_left,
          real_inner_smul_right]; ring)
      exact (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)).trans_eq (by field_simp [hvn.ne'])

/-- Every `q₀ ∈ fixedKernelPSDSet S` admits `R, δ > 0` placing its relative `(δ, δ)`-neighborhood
inside `fixedKernelPSDBoundedSet S R`. -/
theorem exists_mem_fixedKernelPSDBoundedSet_of_nhd {S : Submodule ℝ (EuclideanSpace ℝ (Fin D))}
    {q₀ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ} (hq₀ : q₀ ∈ fixedKernelPSDSet S) :
    ∃ R > 0, ∃ δ > 0, ∀ q ∈ fixedKernelPSDSet S,
      ‖q.1 - q₀.1‖ ≤ δ → matOpNorm (q.2 - q₀.2) ≤ δ → q ∈ fixedKernelPSDBoundedSet S R := by
  obtain ⟨c, hc_pos, hc⟩ := exists_coercive_on_orthogonal hq₀.1 hq₀.2
  let δ : ℝ := c / 2
  let R : ℝ := max (2 / c) (max (matOpNorm q₀.2 + δ) (‖q₀.1‖ + δ))
  refine ⟨R, (div_pos two_pos hc_pos).trans_le (le_max_left _ _), δ, half_pos hc_pos,
    fun q hqS h1 h2 ↦ ⟨hqS, fun v hv ↦ ?_, ?_, ?_⟩⟩
  · have hdiff : |⟪(q.2 - q₀.2).toEuclideanLin v, v⟫| ≤ δ * ‖v‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans
        (((mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le _ _) (norm_nonneg _)).trans_eq
          (by ring)).trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)))
    have hsplit : ⟪q.2.toEuclideanLin v, v⟫ =
        ⟪q₀.2.toEuclideanLin v, v⟫ + ⟪(q.2 - q₀.2).toEuclideanLin v, v⟫ := by
      rw [← inner_add_left, ← LinearMap.add_apply, ← map_add, add_sub_cancel]
    have hinvR : 1 / R ≤ c / 2 := by
      simpa [one_div_div] using
        one_div_le_one_div_of_le (div_pos two_pos hc_pos) (le_max_left _ _)
    have hle1 : (1 / R) * ‖v‖ ^ 2 ≤ c * ‖v‖ ^ 2 - δ * ‖v‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hinvR (sq_nonneg _)).trans_eq (by dsimp only [δ]; ring)
    linarith [hc v hv, (abs_le.mp hdiff).1]
  · have htri : matOpNorm q.2 ≤ matOpNorm q₀.2 + matOpNorm (q.2 - q₀.2) := by
      simpa only [add_sub_cancel] using matOpNorm_add_le q₀.2 (q.2 - q₀.2)
    exact (htri.trans (by linarith)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have htri : ‖q.1‖ ≤ ‖q₀.1‖ + ‖q.1 - q₀.1‖ := by
      simpa only [add_sub_cancel] using norm_add_le q₀.1 (q.1 - q₀.1)
    exact (htri.trans (by linarith)).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Any two points in `fixedKernelPSDSet S` lie in a common `fixedKernelPSDBoundedSet S R`. -/
theorem exists_mem_fixedKernelPSDBoundedSet_pair {S : Submodule ℝ (EuclideanSpace ℝ (Fin D))}
    {q₁ q₂ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ}
    (hq₁ : q₁ ∈ fixedKernelPSDSet S) (hq₂ : q₂ ∈ fixedKernelPSDSet S) :
    ∃ R > 0, q₁ ∈ fixedKernelPSDBoundedSet S R ∧ q₂ ∈ fixedKernelPSDBoundedSet S R := by
  obtain ⟨R₁, hR₁, δ₁, hδ₁, h1⟩ := exists_mem_fixedKernelPSDBoundedSet_of_nhd hq₁
  obtain ⟨R₂, hR₂, δ₂, hδ₂, h2⟩ := exists_mem_fixedKernelPSDBoundedSet_of_nhd hq₂
  exact ⟨max R₁ R₂, hR₁.trans_le (le_max_left _ _),
    fixedKernelPSDBoundedSet_mono S hR₁ (le_max_left _ _)
      (h1 q₁ hq₁ (by simp [hδ₁.le]) (by simp [hδ₁.le])),
    fixedKernelPSDBoundedSet_mono S hR₂ (le_max_right _ _)
      (h2 q₂ hq₂ (by simp [hδ₂.le]) (by simp [hδ₂.le]))⟩

private lemma sqrt_mapsTo_orthogonal_and_coercive {S : Submodule ℝ (EuclideanSpace ℝ (Fin D))}
    {R : ℝ} (hR : 0 < R) {q : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ}
    (hq : q ∈ fixedKernelPSDBoundedSet S R) :
    (∀ v ∈ Sᗮ, (CFC.sqrt q.2).toEuclideanLin v ∈ Sᗮ) ∧
      ∀ v ∈ Sᗮ, (1 / Real.sqrt R) * ‖v‖ ^ 2 ≤ ⟪(CFC.sqrt q.2).toEuclideanLin v, v⟫ := by
  have hQ_psd : (CFC.sqrt q.2).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg q.2)
  have hQ_symm : (CFC.sqrt q.2).IsSymm := hQ_psd.isHermitian.isSymm
  have hkerQ : LinearMap.ker (CFC.sqrt q.2).toEuclideanLin = S :=
    (ker_sqrt_eq_ker hq.1.1).trans hq.1.2
  have hmaps : ∀ v ∈ Sᗮ, (CFC.sqrt q.2).toEuclideanLin v ∈ Sᗮ := fun v _ ↦
    (S.mem_orthogonal _).mpr fun s hs ↦ by
      have hs0 : (CFC.sqrt q.2).toEuclideanLin s = 0 := by rwa [← hkerQ, LinearMap.mem_ker] at hs
      rw [← inner_symm_toEuclideanLin hQ_symm, hs0, inner_zero_left]
  refine ⟨hmaps, fun v hv ↦ ?_⟩
  let Tlin : ↥Sᗮ →ₗ[ℝ] ↥Sᗮ :=
    { toFun u := ⟨(CFC.sqrt q.2).toEuclideanLin u.1, hmaps u.1 u.2⟩
      map_add' x y := Subtype.ext (map_add _ x.1 y.1)
      map_smul' c x := Subtype.ext (map_smul _ c x.1) }
  have hTsymm : Tlin.IsSymmetric := fun x y ↦ inner_symm_toEuclideanLin hQ_symm x.1 y.1
  let b := hTsymm.eigenvectorBasis rfl
  have heig_ge : ∀ i, 1 / Real.sqrt R ≤ hTsymm.eigenvalues rfl i := fun i ↦ by
    have hbi_app : Tlin (b i) = (hTsymm.eigenvalues rfl i) • b i :=
      hTsymm.apply_eigenvectorBasis rfl i
    have hbi_norm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hnn : 0 ≤ hTsymm.eigenvalues rfl i := by
      have h0 : 0 ≤ ⟪(CFC.sqrt q.2).toEuclideanLin (b i).1, (b i).1⟫ := by
        simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          dotProduct, mul_comm] using hQ_psd.dotProduct_mulVec_nonneg (b i).1.ofLp
      have h1 : ⟪Tlin (b i), b i⟫ = hTsymm.eigenvalues rfl i := by
        rw [hbi_app, real_inner_smul_left, real_inner_self_eq_norm_sq, hbi_norm, one_pow, mul_one]
      exact h1 ▸ h0
    refine (sq_le_sq₀ (by positivity) hnn).mp ?_
    rw [div_pow, one_pow, Real.sq_sqrt hR.le]
    have hcoerc := hq.2.1 (b i).1 (b i).2
    have hnorm1 : ‖(b i).1‖ = 1 := hbi_norm
    rw [hnorm1, one_pow, mul_one, inner_toEuclideanLin_eq_inner_sqrt hq.1.1,
      real_inner_self_eq_norm_sq] at hcoerc
    have hTnorm : ‖(CFC.sqrt q.2).toEuclideanLin (b i).1‖ ^ 2 =
        (hTsymm.eigenvalues rfl i) ^ 2 := by
      change ‖Tlin (b i)‖ ^ 2 = _
      rw [hbi_app, norm_smul, Real.norm_eq_abs, hbi_norm, mul_one, sq_abs]
    exact hTnorm ▸ hcoerc
  let x : ↥Sᗮ := ⟨v, hv⟩
  have hTx_vec : Tlin x = ∑ i, (hTsymm.eigenvalues rfl i * ⟪b i, x⟫) • b i := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul]
      dsimp only [b]
      rw [hTsymm.apply_eigenvectorBasis rfl i, smul_smul, mul_comm]
      rfl
  change (1 / Real.sqrt R) * ‖x‖ ^ 2 ≤ ⟪Tlin x, x⟫
  rw [hTx_vec, sum_inner, ← b.sum_sq_inner_right x, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [real_inner_smul_left, mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (heig_ge i) (sq_nonneg _)

/-- **Matrix square-root Lipschitz bound on `fixedKernelPSDBoundedSet S R`**. -/
theorem matOpNorm_sqrt_sub_sqrt_le_of_fixedKernel {S : Submodule ℝ (EuclideanSpace ℝ (Fin D))}
    {R : ℝ} (hR : 0 < R) {q₁ q₂ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ}
    (hq₁ : q₁ ∈ fixedKernelPSDBoundedSet S R) (hq₂ : q₂ ∈ fixedKernelPSDBoundedSet S R) :
    matOpNorm (CFC.sqrt q₁.2 - CFC.sqrt q₂.2) ≤
      (Real.sqrt R / 2) * matOpNorm (q₁.2 - q₂.2) := by
  obtain ⟨hmaps₁, hcoerc₁⟩ := sqrt_mapsTo_orthogonal_and_coercive hR hq₁
  obtain ⟨hmaps₂, hcoerc₂⟩ := sqrt_mapsTo_orthogonal_and_coercive hR hq₂
  let mkCLM : ∀ (Q : Matrix (Fin D) (Fin D) ℝ)
      (_ : ∀ v ∈ Sᗮ, Q.toEuclideanLin v ∈ Sᗮ), ↥Sᗮ →L[ℝ] ↥Sᗮ := fun Q hQ ↦
    LinearMap.toContinuousLinearMap
      { toFun u := ⟨Q.toEuclideanLin u.1, hQ u.1 u.2⟩
        map_add' x y := Subtype.ext (map_add _ x.1 y.1)
        map_smul' c x := Subtype.ext (map_smul _ c x.1) }
  let A : ↥Sᗮ →L[ℝ] ↥Sᗮ := mkCLM (CFC.sqrt q₁.2) hmaps₁
  let B : ↥Sᗮ →L[ℝ] ↥Sᗮ := mkCLM (CFC.sqrt q₂.2) hmaps₂
  have hsylv := ContinuousLinearMap.add_mul_norm_le_norm_comp_add_comp (𝕜 := ℝ)
    (α := 1 / Real.sqrt R) (β := 1 / Real.sqrt R) (A := A) (B := B)
    (fun u ↦ by simpa [A, mkCLM] using hcoerc₁ u.1 u.2)
    (fun u ↦ by simpa [B, mkCLM] using hcoerc₂ u.1 u.2) (A - B)
  have hcomp_diff : ‖A ∘L (A - B) + (A - B) ∘L B‖ ≤ matOpNorm (q₁.2 - q₂.2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (matOpNorm_nonneg _) fun u ↦ ?_
    have halg : A ∘L (A - B) + (A - B) ∘L B = A ∘L A - B ∘L B := by
      ext w; simp [sub_eq_add_neg, add_assoc]
    have happ : ((A ∘L (A - B) + (A - B) ∘L B) u).1 = (q₁.2 - q₂.2).toEuclideanLin u.1 := by
      rw [halg, sub_apply, Submodule.coe_sub, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply]
      change (CFC.sqrt q₁.2).toEuclideanLin ((CFC.sqrt q₁.2).toEuclideanLin u.1) -
        (CFC.sqrt q₂.2).toEuclideanLin ((CFC.sqrt q₂.2).toEuclideanLin u.1) = _
      rw [toEuclideanLin_sqrt_comp hq₁.1.1, toEuclideanLin_sqrt_comp hq₂.1.1,
        ← LinearMap.sub_apply, ← map_sub]
    change ‖((A ∘L (A - B) + (A - B) ∘L B) u).1‖ ≤ matOpNorm (q₁.2 - q₂.2) * ‖u.1‖
    rw [happ]; exact norm_toEuclideanLin_le (q₁.2 - q₂.2) u.1
  have hAB_norm : ‖A - B‖ ≤ (Real.sqrt R / 2) * matOpNorm (q₁.2 - q₂.2) := by
    have hsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
    have hmul := mul_le_mul_of_nonneg_left (hsylv.trans hcomp_diff)
      (by positivity : 0 ≤ Real.sqrt R / 2)
    rwa [← mul_assoc, show (Real.sqrt R / 2) * (1 / Real.sqrt R + 1 / Real.sqrt R) = 1 by
      field_simp [hsqrt_pos.ne']; ring, one_mul] at hmul
  rw [matOpNorm_eq_opNorm_toContinuousLinearMap]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (matOpNorm_nonneg _)) fun z ↦ ?_
  let zS := S.starProjection z
  let zP := z - zS
  have hzP_mem : zP ∈ Sᗮ := S.sub_starProjection_mem_orthogonal z
  have hzP_norm : ‖zP‖ ≤ ‖z‖ := by
    rw [show zP = Sᗮ.starProjection z from (S.starProjection_orthogonal_val z).symm]
    exact (Sᗮ.starProjection.le_opNorm z).trans
      (mul_le_of_le_one_left (norm_nonneg z) (Submodule.starProjection_norm_le (K := Sᗮ)))
  have hker₁ : (CFC.sqrt q₁.2).toEuclideanLin zS = 0 := by
    have hm : zS ∈ S := S.starProjection_apply_mem z
    rwa [← hq₁.1.2, ← ker_sqrt_eq_ker hq₁.1.1, LinearMap.mem_ker] at hm
  have hker₂ : (CFC.sqrt q₂.2).toEuclideanLin zS = 0 := by
    have hm : zS ∈ S := S.starProjection_apply_mem z
    rwa [← hq₂.1.2, ← ker_sqrt_eq_ker hq₂.1.1, LinearMap.mem_ker] at hm
  have happ : (CFC.sqrt q₁.2 - CFC.sqrt q₂.2).toEuclideanLin.toContinuousLinearMap z =
      ((A - B) ⟨zP, hzP_mem⟩).1 := by
    change (CFC.sqrt q₁.2 - CFC.sqrt q₂.2).toEuclideanLin z = _
    rw [show z = zS + zP by simp [zP], map_add, map_sub, LinearMap.sub_apply,
      hker₁, hker₂, sub_self, zero_add]; rfl
  rw [happ]
  exact ((A - B).le_opNorm ⟨zP, hzP_mem⟩).trans
    (mul_le_mul hAB_norm hzP_norm (norm_nonneg _)
      (mul_nonneg (by positivity) (matOpNorm_nonneg _)))

/-- Representation of `measureExp (multivariateGaussian m P) f` via `stdGaussian`. -/
theorem measureExp_multivariateGaussian_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : EuclideanSpace ℝ (Fin D)) (P : Matrix (Fin D) (Fin D) ℝ)
    {f : EuclideanSpace ℝ (Fin D) → E} (hf : Continuous f) :
    measureExp (multivariateGaussian m P) f =
      ∫ z, f (m + (CFC.sqrt P).toEuclideanLin z) ∂(stdGaussian (EuclideanSpace ℝ (Fin D))) := by
  rw [measureExp_def, multivariateGaussian, integral_map (by fun_prop) hf.aestronglyMeasurable]
  rfl

private lemma integral_norm_stdGaussian_le_sqrt :
    ∫ z : EuclideanSpace ℝ (Fin D), ‖z‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin D))) ≤
      Real.sqrt D := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin D))
  have hL2 : MemLp (fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z‖) (ENNReal.ofReal 2) μ := by
    simpa using (IsGaussian.memLp_two_id (μ := μ)).norm
  have hmono := rvLpNorm_le_of_le zero_lt_one one_le_two hL2
  have h1 : rvLpNorm μ 1 (fun z ↦ ‖z‖) = ∫ z, ‖z‖ ∂μ := by simp [rvLpNorm_def]
  have h2 : rvLpNorm μ 2 (fun z ↦ ‖z‖) = Real.sqrt (∫ z, ‖z‖ ^ 2 ∂μ) := by
    rw [rvLpNorm_def, ← Real.sqrt_eq_rpow]
    exact congrArg Real.sqrt (integral_congr_ae (.of_forall fun z ↦ by
      dsimp only; rw [abs_of_nonneg (norm_nonneg z), Real.rpow_two]))
  have hsq : ∫ z, ‖z‖ ^ 2 ∂μ = D := by
    have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (μ := μ) IsGaussian.memLp_two_id 0
    have htr : (TauCeti.covMatrix μ).trace = D := by
      rw [show μ = multivariateGaussian 0 (1 : Matrix (Fin D) (Fin D) ℝ) from
          multivariateGaussian_zero_one.symm,
        TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one]; simp
    simpa [μ, sub_zero, htr] using hcov
  rwa [h1, h2, hsq] at hmono

private lemma integrable_comp_affine_stdGaussian {E : Type*} [NormedAddCommGroup E]
    {K : NNReal} {f : EuclideanSpace ℝ (Fin D) → E} (hf : LipschitzWith K f)
    (m : EuclideanSpace ℝ (Fin D)) (A : Matrix (Fin D) (Fin D) ℝ) :
    Integrable (fun z ↦ f (m + A.toEuclideanLin z)) (stdGaussian (EuclideanSpace ℝ (Fin D))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin D))
  have hcont : Continuous (fun z ↦ f (m + A.toEuclideanLin z)) :=
    hf.continuous.comp (continuous_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous)
  have hnorm_int : Integrable (fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z‖) μ :=
    (IsGaussian.integrable_id (μ := μ)).norm
  refine ((integrable_const ‖f m‖).add
    (hnorm_int.const_mul ((K : ℝ) * matOpNorm A))).mono' hcont.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  have hlip : ‖f (m + A.toEuclideanLin z) - f m‖ ≤ (K : ℝ) * ‖A.toEuclideanLin z‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul (m + A.toEuclideanLin z) m
  have htri : ‖f (m + A.toEuclideanLin z)‖ ≤ ‖f m‖ + ‖f (m + A.toEuclideanLin z) - f m‖ := by
    simpa [add_sub_cancel] using norm_add_le (f m) (f (m + A.toEuclideanLin z) - f m)
  have hop : (K : ℝ) * ‖A.toEuclideanLin z‖ ≤ ((K : ℝ) * matOpNorm A) * ‖z‖ :=
    (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A z) (NNReal.coe_nonneg K)).trans_eq
      (mul_assoc _ _ _).symm
  dsimp only [Pi.add_apply]; linarith

/-- **Quantitative Gaussian expectation Lipschitz bound on `fixedKernelPSDBoundedSet S R`**. -/
theorem norm_measureExp_multivariateGaussian_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Submodule ℝ (EuclideanSpace ℝ (Fin D))} {K : NNReal}
    {f : EuclideanSpace ℝ (Fin D) → E} (hf : LipschitzWith K f) {R : ℝ} (hR : 0 < R)
    {q₁ q₂ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ}
    (hq₁ : q₁ ∈ fixedKernelPSDBoundedSet S R) (hq₂ : q₂ ∈ fixedKernelPSDBoundedSet S R) :
    ‖measureExp (multivariateGaussian q₁.1 q₁.2) f -
        measureExp (multivariateGaussian q₂.1 q₂.2) f‖ ≤
      (K : ℝ) * (‖q₁.1 - q₂.1‖ +
        (Real.sqrt R / 2) * Real.sqrt D * matOpNorm (q₁.2 - q₂.2)) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin D))
  let g₁ := fun z : EuclideanSpace ℝ (Fin D) ↦ f (q₁.1 + (CFC.sqrt q₁.2).toEuclideanLin z)
  let g₂ := fun z : EuclideanSpace ℝ (Fin D) ↦ f (q₂.1 + (CFC.sqrt q₂.2).toEuclideanLin z)
  have hg₁ : Integrable g₁ μ := integrable_comp_affine_stdGaussian hf q₁.1 (CFC.sqrt q₁.2)
  have hg₂ : Integrable g₂ μ := integrable_comp_affine_stdGaussian hf q₂.1 (CFC.sqrt q₂.2)
  rw [measureExp_multivariateGaussian_eq q₁.1 q₁.2 hf.continuous,
    measureExp_multivariateGaussian_eq q₂.1 q₂.2 hf.continuous, ← integral_sub hg₁ hg₂]
  have hsqrt_lip := matOpNorm_sqrt_sub_sqrt_le_of_fixedKernel hR hq₁ hq₂
  set c₁ : ℝ := (K : ℝ) * ‖q₁.1 - q₂.1‖
  set c₂ : ℝ := (K : ℝ) * ((Real.sqrt R / 2) * matOpNorm (q₁.2 - q₂.2))
  have hc₂_nn : 0 ≤ c₂ :=
    mul_nonneg (NNReal.coe_nonneg K) (mul_nonneg (by positivity) (matOpNorm_nonneg _))
  have hpt : ∀ z, ‖g₁ z - g₂ z‖ ≤ c₁ + c₂ * ‖z‖ := fun z ↦ by
    have h0 := hf.dist_le_mul (q₁.1 + (CFC.sqrt q₁.2).toEuclideanLin z)
      (q₂.1 + (CFC.sqrt q₂.2).toEuclideanLin z)
    rw [dist_eq_norm, dist_eq_norm] at h0
    have hlip : ‖g₁ z - g₂ z‖ ≤
        (K : ℝ) * (‖q₁.1 - q₂.1‖ + ‖(CFC.sqrt q₁.2 - CFC.sqrt q₂.2).toEuclideanLin z‖) :=
      (h0.trans_eq (congrArg ((K : ℝ) * ‖·‖) (by rw [map_sub, LinearMap.sub_apply]; abel))).trans
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (NNReal.coe_nonneg K))
    have hz : (K : ℝ) * ‖(CFC.sqrt q₁.2 - CFC.sqrt q₂.2).toEuclideanLin z‖ ≤ c₂ * ‖z‖ :=
      (mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_le _ z).trans
        (mul_le_mul_of_nonneg_right hsqrt_lip (norm_nonneg z)))
          (NNReal.coe_nonneg K)).trans_eq (by dsimp only [c₂]; ring)
    dsimp only [c₁]; linarith
  have hnorm_int : Integrable (fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z‖) μ :=
    (IsGaussian.integrable_id (μ := μ)).norm
  have hmaj : Integrable (fun z ↦ c₁ + c₂ * ‖z‖) μ :=
    (integrable_const c₁).add (hnorm_int.const_mul c₂)
  calc
    ‖∫ z, (g₁ z - g₂ z) ∂μ‖ ≤ ∫ z, ‖g₁ z - g₂ z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (c₁ + c₂ * ‖z‖) ∂μ := integral_mono (hg₁.sub hg₂).norm hmaj hpt
    _ = c₁ + c₂ * ∫ z, ‖z‖ ∂μ := by
          rw [integral_add (integrable_const c₁) (hnorm_int.const_mul c₂),
            integral_const, integral_const_mul]
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    _ ≤ c₁ + c₂ * Real.sqrt D := by
          linarith [mul_le_mul_of_nonneg_left (integral_norm_stdGaussian_le_sqrt (D := D)) hc₂_nn]
    _ = (K : ℝ) * (‖q₁.1 - q₂.1‖ + (Real.sqrt R / 2) * Real.sqrt D * matOpNorm (q₁.2 - q₂.2)) := by
          dsimp only [c₁, c₂]; ring

open scoped Matrix.Norms.Frobenius in
/-- **Local Lipschitz continuity of `(m, P) ↦ measureExp (multivariateGaussian m P) f` on
`fixedKernelPSDSet S`**. -/
theorem locallyLipschitzOn_measureExp_multivariateGaussian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Submodule ℝ (EuclideanSpace ℝ (Fin D))) {K : NNReal}
    {f : EuclideanSpace ℝ (Fin D) → E} (hf : LipschitzWith K f) :
    LocallyLipschitzOn (fixedKernelPSDSet S)
      (fun q ↦ measureExp (multivariateGaussian q.1 q.2) f) := by
  intro q₀ hq₀
  obtain ⟨R, hR, δ, hδ, hnhd⟩ := exists_mem_fixedKernelPSDBoundedSet_of_nhd hq₀
  let Cval : ℝ := (K : ℝ) * (1 + (Real.sqrt R / 2) * Real.sqrt D)
  let K' : NNReal := ⟨Cval, by positivity⟩
  have hK' : (K' : ℝ) = Cval := rfl
  let t := fixedKernelPSDSet S ∩ Metric.closedBall q₀ δ
  have ht_mem : t ∈ 𝓝[fixedKernelPSDSet S] q₀ :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds q₀ hδ))
  have hmem_bdd : ∀ {q}, q ∈ t → q ∈ fixedKernelPSDBoundedSet S R := fun {q} hq ↦ by
    have hball : max (dist q.1 q₀.1) (dist q.2 q₀.2) ≤ δ := by
      simpa [Prod.dist_eq] using Metric.mem_closedBall.mp hq.2
    exact hnhd q hq.1 (by simpa [dist_eq_norm] using (le_max_left _ _).trans hball)
      ((matOpNorm_le_matFrobNorm _).trans
        (by simpa [matFrobNorm_def, dist_eq_norm] using (le_max_right _ _).trans hball))
  refine ⟨K', t, ht_mem, LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  have hlip := norm_measureExp_multivariateGaussian_sub_le hf hR (hmem_bdd hq₁) (hmem_bdd hq₂)
  have hd1 : ‖q₁.1 - q₂.1‖ ≤ dist q₁ q₂ := by
    rw [Prod.dist_eq, dist_eq_norm]; exact le_max_left _ _
  have hd2 : matOpNorm (q₁.2 - q₂.2) ≤ dist q₁ q₂ :=
    (matOpNorm_le_matFrobNorm _).trans
      (by rw [Prod.dist_eq, matFrobNorm_def, dist_eq_norm]; exact le_max_right _ _)
  rw [dist_eq_norm, hK']
  calc
    ‖measureExp (multivariateGaussian q₁.1 q₁.2) f -
        measureExp (multivariateGaussian q₂.1 q₂.2) f‖
        ≤ (K : ℝ) * (dist q₁ q₂ + (Real.sqrt R / 2) * Real.sqrt D * dist q₁ q₂) :=
          hlip.trans (by gcongr)
    _ = Cval * dist q₁ q₂ := by dsimp only [Cval]; ring

private def logisticLipConst {N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) : NNReal :=
  ⟨(1 / 4 : ℝ) * matFrobNorm Φ, mul_nonneg (by norm_num) (matFrobNorm_nonneg Φ)⟩

private lemma lipschitzWith_logisticProb {N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) :
    LipschitzWith (logisticLipConst Φ) (logisticProb Φ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_logisticProb_sub_le Φ x y

/-- Quantitative Gaussian expectation Lipschitz bound for `logisticProb Φ`. -/
theorem norm_measureExp_logisticProb_sub_le {N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin D))} {R : ℝ} (hR : 0 < R)
    {q₁ q₂ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ}
    (hq₁ : q₁ ∈ fixedKernelPSDBoundedSet S R) (hq₂ : q₂ ∈ fixedKernelPSDBoundedSet S R) :
    ‖measureExp (multivariateGaussian q₁.1 q₁.2) (logisticProb Φ) -
        measureExp (multivariateGaussian q₂.1 q₂.2) (logisticProb Φ)‖ ≤
      ((1 / 4 : ℝ) * matFrobNorm Φ) * (‖q₁.1 - q₂.1‖ +
        (Real.sqrt R / 2) * Real.sqrt D * matOpNorm (q₁.2 - q₂.2)) :=
  norm_measureExp_multivariateGaussian_sub_le (lipschitzWith_logisticProb Φ) hR hq₁ hq₂

open scoped Matrix.Norms.Frobenius in
/-- Local Lipschitz continuity of `(m, P) ↦ measureExp (multivariateGaussian m P)
(logisticProb Φ)` on `fixedKernelPSDSet S`. -/
theorem locallyLipschitzOn_measureExp_logisticProb {N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin D))) :
    LocallyLipschitzOn (fixedKernelPSDSet S)
      (fun q ↦ measureExp (multivariateGaussian q.1 q.2) (logisticProb Φ)) :=
  locallyLipschitzOn_measureExp_multivariateGaussian S (lipschitzWith_logisticProb Φ)

private def logisticWeightDiagVec {N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ)
    (θ : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n ↦ logisticProb Φ θ n * (1 - logisticProb Φ θ n)

private lemma lipschitzWith_logisticWeightDiagVec {N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) :
    LipschitzWith (logisticLipConst Φ) (logisticWeightDiagVec Φ) := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  have hdiag : logisticWeightMat Φ θ₁ - logisticWeightMat Φ θ₂ =
      Matrix.diagonal fun n ↦ logisticProb Φ θ₁ n * (1 - logisticProb Φ θ₁ n) -
        logisticProb Φ θ₂ n * (1 - logisticProb Φ θ₂ n) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [logisticWeightMat_apply_self]
    · simp [logisticWeightMat_apply_ne Φ _ hij, hij]
  have heq : ‖logisticWeightDiagVec Φ θ₁ - logisticWeightDiagVec Φ θ₂‖ =
      matFrobNorm (logisticWeightMat Φ θ₁ - logisticWeightMat Φ θ₂) := by
    rw [hdiag, matFrobNorm_diagonal, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun n _ ↦ by
      simp [logisticWeightDiagVec, Real.norm_eq_abs])
  rw [dist_eq_norm, dist_eq_norm, heq]
  exact matFrobNorm_logisticWeightMat_sub_le Φ θ₁ θ₂

private lemma matFrobNorm_measureExpMat_logisticWeightMat_sub_eq {N : ℕ}
    (Φ : Matrix (Fin D) (Fin N) ℝ) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin D)))
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    matFrobNorm (measureExpMat μ₁ (logisticWeightMat Φ) -
      measureExpMat μ₂ (logisticWeightMat Φ)) =
      ‖measureExp μ₁ (logisticWeightDiagVec Φ) - measureExp μ₂ (logisticWeightDiagVec Φ)‖ := by
  have hdiag : ∀ (μ : Measure (EuclideanSpace ℝ (Fin D))) [IsFiniteMeasure μ],
      measureExpMat μ (logisticWeightMat Φ) =
        Matrix.diagonal fun n ↦ measureExp μ (logisticWeightDiagVec Φ) n := fun μ _ ↦ by
    have hint : Integrable (logisticWeightDiagVec Φ) μ :=
      Integrable.of_bound (lipschitzWith_logisticWeightDiagVec Φ).continuous.aestronglyMeasurable
        ((1 / 4 : ℝ) * Real.sqrt N) (.of_forall fun θ ↦ by
          have hn : ‖logisticWeightDiagVec Φ θ‖ = matFrobNorm (logisticWeightMat Φ θ) := by
            rw [logisticWeightMat_def, matFrobNorm_diagonal, ← Real.sqrt_sq (norm_nonneg _),
              EuclideanSpace.norm_sq_eq]
            exact congrArg Real.sqrt (Finset.sum_congr rfl fun n _ ↦ by
              rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]; rfl)
          exact hn ▸ matFrobNorm_logisticWeightMat_le Φ θ)
    ext i j; by_cases hij : i = j
    · subst hij; rw [measureExpMat_apply, Matrix.diagonal_apply_eq, measureExp_def]
      simpa [logisticWeightDiagVec] using (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
    · simp [measureExpMat_apply, logisticWeightMat_apply_ne Φ _ hij, hij]
  rw [hdiag μ₁, hdiag μ₂]
  let Δ := measureExp μ₁ (logisticWeightDiagVec Φ) - measureExp μ₂ (logisticWeightDiagVec Φ)
  have hsub : (Matrix.diagonal fun n ↦ measureExp μ₁ (logisticWeightDiagVec Φ) n) -
      (Matrix.diagonal fun n ↦ measureExp μ₂ (logisticWeightDiagVec Φ) n) =
      Matrix.diagonal fun n ↦ Δ n := by
    ext i j; by_cases hij : i = j <;> simp [Δ, hij]
  rw [hsub, matFrobNorm_diagonal, ← Real.sqrt_sq (norm_nonneg Δ), EuclideanSpace.norm_sq_eq]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs])

/-- Quantitative Frobenius-norm Lipschitz bound for `measureExpMat · (logisticWeightMat Φ)`. -/
theorem matFrobNorm_measureExpMat_logisticWeightMat_sub_le {N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin D))} {R : ℝ} (hR : 0 < R)
    {q₁ q₂ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ}
    (hq₁ : q₁ ∈ fixedKernelPSDBoundedSet S R) (hq₂ : q₂ ∈ fixedKernelPSDBoundedSet S R) :
    matFrobNorm (measureExpMat (multivariateGaussian q₁.1 q₁.2) (logisticWeightMat Φ) -
        measureExpMat (multivariateGaussian q₂.1 q₂.2) (logisticWeightMat Φ)) ≤
      ((1 / 4 : ℝ) * matFrobNorm Φ) * (‖q₁.1 - q₂.1‖ +
        (Real.sqrt R / 2) * Real.sqrt D * matOpNorm (q₁.2 - q₂.2)) := by
  rw [matFrobNorm_measureExpMat_logisticWeightMat_sub_eq]
  exact norm_measureExp_multivariateGaussian_sub_le (lipschitzWith_logisticWeightDiagVec Φ)
    hR hq₁ hq₂

/-- Quantitative operator-norm Lipschitz bound for `measureExpMat · (logisticWeightMat Φ)`. -/
theorem matOpNorm_measureExpMat_logisticWeightMat_sub_le {N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin D))} {R : ℝ} (hR : 0 < R)
    {q₁ q₂ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ}
    (hq₁ : q₁ ∈ fixedKernelPSDBoundedSet S R) (hq₂ : q₂ ∈ fixedKernelPSDBoundedSet S R) :
    matOpNorm (measureExpMat (multivariateGaussian q₁.1 q₁.2) (logisticWeightMat Φ) -
        measureExpMat (multivariateGaussian q₂.1 q₂.2) (logisticWeightMat Φ)) ≤
      ((1 / 4 : ℝ) * matFrobNorm Φ) * (‖q₁.1 - q₂.1‖ +
        (Real.sqrt R / 2) * Real.sqrt D * matOpNorm (q₁.2 - q₂.2)) :=
  (matOpNorm_le_matFrobNorm _).trans
    (matFrobNorm_measureExpMat_logisticWeightMat_sub_le Φ hR hq₁ hq₂)

open scoped Matrix.Norms.Frobenius in
/-- Quantitative Frobenius `‖·‖` bound for `measureExpMat · (logisticWeightMat Φ)`. -/
theorem norm_measureExpMat_logisticWeightMat_sub_le {N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin D))} {R : ℝ} (hR : 0 < R)
    {q₁ q₂ : EuclideanSpace ℝ (Fin D) × Matrix (Fin D) (Fin D) ℝ}
    (hq₁ : q₁ ∈ fixedKernelPSDBoundedSet S R) (hq₂ : q₂ ∈ fixedKernelPSDBoundedSet S R) :
    ‖measureExpMat (multivariateGaussian q₁.1 q₁.2) (logisticWeightMat Φ) -
        measureExpMat (multivariateGaussian q₂.1 q₂.2) (logisticWeightMat Φ)‖ ≤
      ((1 / 4 : ℝ) * matFrobNorm Φ) * (‖q₁.1 - q₂.1‖ +
        (Real.sqrt R / 2) * Real.sqrt D * matOpNorm (q₁.2 - q₂.2)) := by
  rw [← matFrobNorm_def]; exact matFrobNorm_measureExpMat_logisticWeightMat_sub_le Φ hR hq₁ hq₂

open scoped Matrix.Norms.Frobenius in
/-- Local Lipschitz continuity of `(m, P) ↦ measureExpMat (multivariateGaussian m P)
(logisticWeightMat Φ)` on `fixedKernelPSDSet S`. -/
theorem locallyLipschitzOn_measureExpMat_logisticWeightMat {N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin D))) :
    LocallyLipschitzOn (fixedKernelPSDSet S)
      (fun q ↦ measureExpMat (multivariateGaussian q.1 q.2) (logisticWeightMat Φ)) := by
  intro q₀ hq₀
  obtain ⟨K', t, ht, hlip⟩ := locallyLipschitzOn_measureExp_multivariateGaussian S
    (lipschitzWith_logisticWeightDiagVec Φ) hq₀
  refine ⟨K', t, ht, LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  have h1 := hlip.dist_le_mul q₁ hq₁ q₂ hq₂
  rw [dist_eq_norm, dist_eq_norm] at h1 ⊢
  rwa [← matFrobNorm_def, matFrobNorm_measureExpMat_logisticWeightMat_sub_eq]

end GaussianLocalLipschitz

/-! ### 3. Coupling Covariance Difference Bound and Empirical $2$-Wasserstein Bound -/

section CovarianceAndWassersteinBounds

variable {D : ℕ}

private lemma integral_mul_norm_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {γ : Measure α}
    {f g : α → ℝ} (hf_nn : ∀ z, 0 ≤ f z) (hg_nn : ∀ z, 0 ≤ g z)
    (hf : MemLp f 2 γ) (hg : MemLp g 2 γ) :
    ∫ z, f z * g z ∂γ ≤ Real.sqrt (∫ z, f z ^ 2 ∂γ) * Real.sqrt (∫ z, g z ^ 2 ∂γ) := by
  have hp2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hconj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  simpa only [Real.sqrt_eq_rpow, one_div, Real.rpow_two] using
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (.of_forall hf_nn) (.of_forall hg_nn) (hp2.symm ▸ hf) (hp2.symm ▸ hg)

private lemma inner_measureCov_eq_integral (μ : Measure (EuclideanSpace ℝ (Fin D)))
    [IsProbabilityMeasure μ] (hμ_id : MemLp id 2 μ) (a w : EuclideanSpace ℝ (Fin D)) :
    ⟪a, (measureCov μ).toEuclideanLin w⟫ =
      ∫ x, ⟪a, x - measureMean μ⟫ * ⟪w, x - measureMean μ⟫ ∂μ := by
  rw [measureCov_def, ← TauCeti.covarianceBilin_eq_covMatrix μ hμ_id a w,
    covarianceBilin_apply_eq_cov hμ_id, covariance]
  have hm : ∀ b : EuclideanSpace ℝ (Fin D), ∫ x, ⟪b, x⟫ ∂μ = ⟪b, measureMean μ⟫ := fun b ↦ by
    simpa [measureMean_def, real_inner_comm b] using
      (innerSL ℝ b).integral_comp_comm (hμ_id.integrable one_le_two)
  rw [hm a, hm w]; exact integral_congr_ae (.of_forall fun _ ↦ by simp [inner_sub_right])

private lemma integral_norm_sub_measureMean_sq (μ : Measure (EuclideanSpace ℝ (Fin D)))
    [IsProbabilityMeasure μ] (hμ_id : MemLp id 2 μ) :
    ∫ x, ‖x - measureMean μ‖ ^ 2 ∂μ = (measureCov μ).trace := by
  rw [TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix μ hμ_id
    (measureMean μ), ← measureMean_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    ← measureCov_def]

/-- **Coupling covariance difference bound** across any coupling `γ` of `μ` and `ν`. -/
theorem matOpNorm_measureCov_sub_le_of_isCoupling
    {μ ν : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D))}
    (hγ : TauCeti.IsCoupling γ μ ν) :
    matOpNorm (measureCov μ - measureCov ν) ≤
      (Real.sqrt (measureCov μ).trace + Real.sqrt (measureCov ν).trace) *
        Real.sqrt (∫ z, ‖(z.1 - measureMean μ) - (z.2 - measureMean ν)‖ ^ 2 ∂γ) := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hμ_id : MemLp id 2 μ := hμ.memLp_id
  have hν_id : MemLp id 2 ν := hν.memLp_id
  let u := fun z : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦ z.1 - measureMean μ
  let v := fun z : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦ z.2 - measureMean ν
  let δ := fun z : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦ u z - v z
  have hu_L2 : MemLp u 2 γ :=
    (hμ_id.comp_measurePreserving hγ.measurePreserving_fst).sub (memLp_const _)
  have hv_L2 : MemLp v 2 γ :=
    (hν_id.comp_measurePreserving hγ.measurePreserving_snd).sub (memLp_const _)
  have hδ_L2 : MemLp δ 2 γ := hu_L2.sub hv_L2
  have hu_sq : ∫ z, ‖u z‖ ^ 2 ∂γ = (measureCov μ).trace := by
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x - measureMean μ‖ ^ 2 := by
      fun_prop
    exact (hγ.integral_comp_fst hc.aestronglyMeasurable).trans
      (integral_norm_sub_measureMean_sq μ hμ_id)
  have hv_sq : ∫ z, ‖v z‖ ^ 2 ∂γ = (measureCov ν).trace := by
    have hc : Continuous fun y : EuclideanSpace ℝ (Fin D) ↦ ‖y - measureMean ν‖ ^ 2 := by
      fun_prop
    exact (hγ.integral_comp_snd hc.aestronglyMeasurable).trans
      (integral_norm_sub_measureMean_sq ν hν_id)
  set B : ℝ := (Real.sqrt (measureCov μ).trace + Real.sqrt (measureCov ν).trace) *
    Real.sqrt (∫ z, ‖δ z‖ ^ 2 ∂γ)
  rw [matOpNorm_eq_opNorm_toContinuousLinearMap]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  let a := (measureCov μ - measureCov ν).toEuclideanLin w
  rcases eq_or_lt_of_le (norm_nonneg a) with ha0 | ha_pos
  · change ‖a‖ ≤ B * ‖w‖; rw [← ha0]; positivity
  · let F := fun z : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
      ⟪a, u z⟫ * ⟪w, δ z⟫ + ⟪a, δ z⟫ * ⟪w, v z⟫
    have hinner_a : ‖a‖ ^ 2 = ∫ z, F z ∂γ := by
      have hcμ : Continuous fun x : EuclideanSpace ℝ (Fin D) ↦
          ⟪a, x - measureMean μ⟫ * ⟪w, x - measureMean μ⟫ := by fun_prop
      have hcν : Continuous fun y : EuclideanSpace ℝ (Fin D) ↦
          ⟪a, y - measureMean ν⟫ * ⟪w, y - measureMean ν⟫ := by fun_prop
      have hbμ : ⟪a, (measureCov μ).toEuclideanLin w⟫ = ∫ z, ⟪a, u z⟫ * ⟪w, u z⟫ ∂γ :=
        (inner_measureCov_eq_integral μ hμ_id a w).trans
          (hγ.integral_comp_fst hcμ.aestronglyMeasurable).symm
      have hbν : ⟪a, (measureCov ν).toEuclideanLin w⟫ = ∫ z, ⟪a, v z⟫ * ⟪w, v z⟫ ∂γ :=
        (inner_measureCov_eq_integral ν hν_id a w).trans
          (hγ.integral_comp_snd hcν.aestronglyMeasurable).symm
      have hint1 : Integrable (fun z ↦ ⟪a, u z⟫ * ⟪w, u z⟫) γ :=
        ((innerSL ℝ a).comp_memLp' hu_L2).integrable_mul ((innerSL ℝ w).comp_memLp' hu_L2)
      have hint2 : Integrable (fun z ↦ ⟪a, v z⟫ * ⟪w, v z⟫) γ :=
        ((innerSL ℝ a).comp_memLp' hv_L2).integrable_mul ((innerSL ℝ w).comp_memLp' hv_L2)
      rw [← real_inner_self_eq_norm_sq, show ⟪a, a⟫ = ⟪a, (measureCov μ).toEuclideanLin w⟫ -
          ⟪a, (measureCov ν).toEuclideanLin w⟫ by
        change ⟪a, (measureCov μ - measureCov ν).toEuclideanLin w⟫ = _
        rw [map_sub, LinearMap.sub_apply, inner_sub_right],
        hbμ, hbν, ← integral_sub hint1 hint2]
      exact integral_congr_ae (.of_forall fun z ↦ by simp only [F, δ, inner_sub_right]; ring)
    have hpt : ∀ z, |F z| ≤ (‖a‖ * ‖w‖) * (‖u z‖ * ‖δ z‖ + ‖v z‖ * ‖δ z‖) := fun z ↦ by
      have h1 : |⟪a, u z⟫ * ⟪w, δ z⟫| ≤ (‖a‖ * ‖w‖) * (‖u z‖ * ‖δ z‖) := by
        rw [abs_mul]; exact (mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have h2 : |⟪a, δ z⟫ * ⟪w, v z⟫| ≤ (‖a‖ * ‖w‖) * (‖v z‖ * ‖δ z‖) := by
        rw [abs_mul]; exact (mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hint_lhs : Integrable F γ :=
      (((innerSL ℝ a).comp_memLp' hu_L2).integrable_mul ((innerSL ℝ w).comp_memLp' hδ_L2)).add
        (((innerSL ℝ a).comp_memLp' hδ_L2).integrable_mul ((innerSL ℝ w).comp_memLp' hv_L2))
    have hint_uδ : Integrable (fun z ↦ ‖u z‖ * ‖δ z‖) γ := hu_L2.norm.integrable_mul hδ_L2.norm
    have hint_vδ : Integrable (fun z ↦ ‖v z‖ * ‖δ z‖) γ := hv_L2.norm.integrable_mul hδ_L2.norm
    have hcs_u : ∫ z, ‖u z‖ * ‖δ z‖ ∂γ ≤
        Real.sqrt (measureCov μ).trace * Real.sqrt (∫ z, ‖δ z‖ ^ 2 ∂γ) :=
      hu_sq ▸ integral_mul_norm_le_sqrt_mul_sqrt (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
        hu_L2.norm hδ_L2.norm
    have hcs_v : ∫ z, ‖v z‖ * ‖δ z‖ ∂γ ≤
        Real.sqrt (measureCov ν).trace * Real.sqrt (∫ z, ‖δ z‖ ^ 2 ∂γ) :=
      hv_sq ▸ integral_mul_norm_le_sqrt_mul_sqrt (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
        hv_L2.norm hδ_L2.norm
    have hsq_le : ‖a‖ * ‖a‖ ≤ ‖a‖ * (B * ‖w‖) := by
      rw [← sq, hinner_a]
      calc
        ∫ z, F z ∂γ ≤ ∫ z, |F z| ∂γ := (le_abs_self _).trans
          (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F)
        _ ≤ ∫ z, (‖a‖ * ‖w‖) * (‖u z‖ * ‖δ z‖ + ‖v z‖ * ‖δ z‖) ∂γ :=
          integral_mono hint_lhs.abs ((hint_uδ.add hint_vδ).const_mul _) hpt
        _ = (‖a‖ * ‖w‖) * ((∫ z, ‖u z‖ * ‖δ z‖ ∂γ) + ∫ z, ‖v z‖ * ‖δ z‖ ∂γ) := by
          rw [integral_const_mul, integral_add hint_uδ hint_vδ]
        _ ≤ (‖a‖ * ‖w‖) * B :=
          mul_le_mul_of_nonneg_left (by dsimp only [B]; linarith) (by positivity)
        _ = ‖a‖ * (B * ‖w‖) := by ring
    exact le_of_mul_le_mul_left hsq_le ha_pos

/-- Finite-ensemble empirical measures `empMeasure θ` have finite moments of all orders `p`. -/
theorem hasFiniteMoment_empMeasure {J : ℕ} (p : ℝ≥0∞) (θ : Fin J → EuclideanSpace ℝ (Fin D)) :
    TauCeti.HasFiniteMoment p (empMeasure θ) := by
  classical
  have : IsFiniteMeasure (empMeasure θ) := by rw [empMeasure_def]; infer_instance
  let s : Finset (EuclideanSpace ℝ (Fin D)) := Finset.univ.image θ
  have hs_ae : ∀ᵐ y ∂empMeasure θ, y ∈ s := by
    rw [ae_iff]
    change empMeasure θ (s : Set (EuclideanSpace ℝ (Fin D)))ᶜ = 0
    rw [empMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_apply
      (s.finite_toSet.isClosed.measurableSet.compl)]
    have hsum : (∑ j : Fin J, ((s : Set _)ᶜ).indicator
        (1 : EuclideanSpace ℝ (Fin D) → ℝ≥0∞) (θ j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem
        (not_not.mpr (Finset.mem_coe.mpr (Finset.mem_image_of_mem θ (Finset.mem_univ j)))) _
    rw [hsum, mul_zero]
  exact TauCeti.hasFiniteMoment_of_ae_mem_finset 0 hs_ae

private lemma isCoupling_empiricalPair {J : ℕ} (θ η : Fin J → EuclideanSpace ℝ (Fin D)) :
    TauCeti.IsCoupling
      (TauCeti.Probability.empiricalFiniteMeasure (fun j : Fin J ↦ (θ j, η j)) :
        Measure (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)))
      (empMeasure θ) (empMeasure η) := by
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, ← MeasureTheory.FiniteMeasure.toMeasure_map,
      TauCeti.Probability.map_empiricalFiniteMeasure measurable_fst, empMeasure_def]; rfl
  · rw [Measure.snd, ← MeasureTheory.FiniteMeasure.toMeasure_map,
      TauCeti.Probability.map_empiricalFiniteMeasure measurable_snd, empMeasure_def]; rfl

private lemma sum_centered_norm_sq_le {J : ℕ} (hJ : 0 < J)
    (v : Fin J → EuclideanSpace ℝ (Fin D)) :
    ∑ j : Fin J, ‖v j - empMean v‖ ^ 2 ≤ ∑ j : Fin J, ‖v j‖ ^ 2 := by
  have hexp : ∑ j : Fin J, ‖v j‖ ^ 2 =
      (∑ j : Fin J, ‖v j - empMean v‖ ^ 2) + (J : ℝ) * ‖empMean v‖ ^ 2 := by
    have hterm : ∀ j : Fin J, ‖v j‖ ^ 2 =
        (‖v j - empMean v‖ ^ 2 + 2 * ⟪v j - empMean v, empMean v⟫) + ‖empMean v‖ ^ 2 :=
      fun j ↦ by simpa only [sub_add_cancel] using norm_add_sq_real (v j - empMean v) (empMean v)
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner,
      sum_sub_empMean_eq_zero hJ v, inner_zero_left, mul_zero, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [mul_nonneg (Nat.cast_nonneg J) (sq_nonneg ‖empMean v‖)]

/-- **Finite-ensemble empirical covariance difference bound** for `0 < J`. -/
theorem matOpNorm_empCov_sub_le {J : ℕ} (hJ : 0 < J)
    (θ η : Fin J → EuclideanSpace ℝ (Fin D)) :
    matOpNorm (empCov η - empCov θ) ≤
      (Real.sqrt (empCov θ).trace + Real.sqrt (empCov η).trace) *
        Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J, ‖η j - θ j‖ ^ 2) := by
  let _ : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hJ
  have : IsProbabilityMeasure (empMeasure η) := by rw [empMeasure_def]; infer_instance
  have : IsProbabilityMeasure (empMeasure θ) := by rw [empMeasure_def]; infer_instance
  let γ : Measure (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) :=
    (TauCeti.Probability.empiricalFiniteMeasure (fun j : Fin J ↦ (η j, θ j)) : Measure _)
  have hbound := matOpNorm_measureCov_sub_le_of_isCoupling (hasFiniteMoment_empMeasure 2 η)
    (hasFiniteMoment_empMeasure 2 θ) (isCoupling_empiricalPair η θ)
  rw [measureCov_empMeasure hJ η, measureCov_empMeasure hJ θ, measureMean_empMeasure η,
    measureMean_empMeasure θ, add_comm (Real.sqrt (empCov η).trace)] at hbound
  have hint : ∫ z, ‖(z.1 - empMean η) - (z.2 - empMean θ)‖ ^ 2 ∂γ =
      (1 / (J : ℝ)) * ∑ j : Fin J, ‖(η j - θ j) - empMean (fun k ↦ η k - θ k)‖ ^ 2 := by
    have h1 := TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass
      (x := fun j : Fin J ↦ (η j, θ j)) (fun z ↦ ‖(z.1 - empMean η) - (z.2 - empMean θ)‖ ^ 2)
    have hmean_sub : empMean (fun k ↦ η k - θ k) = empMean η - empMean θ := by
      simp [empMean_eq_smul_sum, Finset.sum_sub_distrib, smul_sub]
    simpa only [γ, Fintype.card_fin, smul_eq_mul, one_div, hmean_sub, sub_sub_sub_comm] using h1
  refine hbound.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
  rw [hint]
  exact mul_le_mul_of_nonneg_left (sum_centered_norm_sq_le hJ (fun k ↦ η k - θ k)) (by positivity)

/-- Upper bound on `TauCeti.wassersteinEDist 2 (empMeasure θ) (empMeasure η)` in `ℝ≥0∞`. -/
theorem wassersteinEDist_empMeasure_le_ofReal {J : ℕ} (hJ : 0 < J)
    (θ η : Fin J → EuclideanSpace ℝ (Fin D)) :
    TauCeti.wassersteinEDist 2 (empMeasure θ) (empMeasure η) ≤
      ENNReal.ofReal (Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J, ‖θ j - η j‖ ^ 2)) := by
  let γ : Measure (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D)) :=
    (TauCeti.Probability.empiricalFiniteMeasure (fun j : Fin J ↦ (θ j, η j)) : Measure _)
  have hrpow := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (isCoupling_empiricalPair θ η)
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hrpow
  have hlint : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂γ =
      ENNReal.ofReal ((1 / (J : ℝ)) * ∑ j : Fin J, ‖θ j - η j‖ ^ 2) := by
    rw [TauCeti.Probability.lintegral_empiricalFiniteMeasure (measurable_edist.pow_const (2 : ℝ)),
      Fintype.card_fin]
    have hinv : ((J : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / (J : ℝ)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hJ), ENNReal.ofReal_natCast]
    have hsum : (∑ j : Fin J, edist (θ j) (η j) ^ (2 : ℝ)) =
        ENNReal.ofReal (∑ j : Fin J, ‖θ j - η j‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
        Real.rpow_two]
    rw [hinv, hsum, ← ENNReal.ofReal_mul (by positivity)]
  rw [hlint] at hrpow
  have hhalf := ENNReal.rpow_le_rpow hrpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by ring, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← Real.sqrt_eq_rpow] at hhalf
  exact hhalf

/-- Finiteness `wassersteinEDist 2 (empMeasure θ) (empMeasure η) ≠ ⊤` for `0 < J`. -/
theorem wassersteinEDist_empMeasure_ne_top {J : ℕ} (hJ : 0 < J)
    (θ η : Fin J → EuclideanSpace ℝ (Fin D)) :
    TauCeti.wassersteinEDist 2 (empMeasure θ) (empMeasure η) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (wassersteinEDist_empMeasure_le_ofReal hJ θ η)

/-- **Empirical coupling $2$-Wasserstein upper bound** for `0 < J`. -/
theorem toReal_wassersteinEDist_empMeasure_le {J : ℕ} (hJ : 0 < J)
    (θ η : Fin J → EuclideanSpace ℝ (Fin D)) :
    (TauCeti.wassersteinEDist 2 (empMeasure θ) (empMeasure η)).toReal ≤
      Real.sqrt ((1 / (J : ℝ)) * ∑ j : Fin J, ‖θ j - η j‖ ^ 2) := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (wassersteinEDist_empMeasure_le_ofReal hJ θ η)
  rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hle

end CovarianceAndWassersteinBounds

end Papers.arxiv_2309_04742
