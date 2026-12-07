module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Maximilian Siebel, "Lower
   Bounds for Nonparametric Estimation of Ordinary Differential Equations", arXiv:2407.14993 (v1),
   https://arxiv.org/abs/2407.14993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14993.StubbleProbabilistic

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Estimator Classes and Combined Stubble Lower Bounds

Formalizes under standard Lean axioms the estimator measurability classes and combined expected
squared-error minimax lower bounds in the stubble model (`arXiv:2407.14993v1`, Section 3.4):
`PointwiseEstimator`, `SupEstimator`, `JointMeasurableEstimator`,
`combine_prob_det_expectation_sq`, Corollary 3.11 (`stubble_combined_nice`), Remark 3.12(iv)
(`stubble_rate_compare_iff`), `div_log_mono_on_exp_one`, `onlyn_pt_alg`, `onlyn_sup_alg`, and
Corollary 3.13 (`stubble_combined_nice_onlyn`).

## Source correspondence

* Estimator classes & combined expected squared-error helper (`sec_stubble.tex`) —
  `PointwiseEstimator`, `SupEstimator`, `JointMeasurableEstimator`,
  `combine_prob_det_expectation_sq`.
* Corollary 3.11 (`\label{cor:stubble:nice}`, `sec_stubble.tex`) — `stubble_combined_nice`.
* Remark 3.12(iv) (`\label{eq:stubble:nice:compare}`, `sec_stubble.tex`) —
  `stubble_rate_compare_iff`.
* Corollary 3.13 (`\label{cor:stubble:nice:onlyn}`, `sec_stubble.tex`) —
  `stubble_combined_nice_onlyn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14993

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal BigOperators Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev VF (d : ℕ) := Euc d → Euc d

/-! ### 1. Estimator classes and combined expectation helper -/

/-- Class of estimators `fHat` whose evaluation `y ↦ fHat y x₀` at `x₀` is measurable. -/
def PointwiseEstimator (n d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Set ((Fin n → EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) :=
  {fHat | Measurable fun y ↦ fHat y x₀}

lemma pointwiseEstimator_def (n d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    PointwiseEstimator n d x₀ = {fHat | Measurable fun y ↦ fHat y x₀} := by rfl

@[simp, grind =]
lemma mem_pointwiseEstimator_iff {n d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {fHat : (Fin n → EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))} :
    fHat ∈ PointwiseEstimator n d x₀ ↔ Measurable fun y ↦ fHat y x₀ := by rfl

/-- Class of estimators `fHat` whose supremum loss `y ↦ supLoss X (fHat y) f` against every
target continuous on `X` is measurable. -/
def SupEstimator (n d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) :
    Set ((Fin n → EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) :=
  {fHat | ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
    ContinuousOn f X → Measurable fun y ↦ supLoss X (fHat y) f}

lemma supEstimator_def (n d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) :
    SupEstimator n d X =
      {fHat | ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        ContinuousOn f X → Measurable fun y ↦ supLoss X (fHat y) f} := by rfl

@[simp, grind =]
lemma mem_supEstimator_iff {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {fHat : (Fin n → EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))} :
    fHat ∈ SupEstimator n d X ↔
      ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        ContinuousOn f X → Measurable fun y ↦ supLoss X (fHat y) f := by rfl

lemma zero_mem_supEstimator (n d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) :
    (0 : (Fin n → EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) ∈ SupEstimator n d X :=
  fun _ _ ↦ by simpa only [Pi.zero_apply] using measurable_const

lemma mem_supEstimator_of_continuousOn {n d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {fHat : (Fin n → EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))}
    (hcont : ∀ y, ContinuousOn (fHat y) X)
    (hmeas : ∀ x ∈ X, Measurable fun y ↦ fHat y x) :
    fHat ∈ SupEstimator n d X :=
  fun _ hf ↦ measurable_supLoss hf hcont hmeas

lemma mem_supEstimator_of_piecewise {ι : Type*} [Countable ι] {n d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {B : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hcover : X ⊆ ⋃ i, B i)
    {fHat : (Fin n → EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))}
    (hcont : ∀ i y, ContinuousOn (fHat y) (X ∩ B i))
    (hmeas : ∀ i, ∀ x ∈ X ∩ B i, Measurable fun y ↦ fHat y x) :
    fHat ∈ SupEstimator n d X := by
  intro f hf
  have heq : (fun y ↦ supLoss X (fHat y) f) = fun y ↦ ⨆ i, supLoss (X ∩ B i) (fHat y) f := by
    ext y; apply le_antisymm
    · rw [supLoss_def]; refine iSup₂_le fun x hx ↦ ?_
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
      refine le_trans ?_ (le_iSup (fun i ↦ supLoss (X ∩ B i) (fHat y) f) i)
      rw [supLoss_def]; exact le_biSup (fun x ↦ edist (fHat y x) (f x)) ⟨hx, hi⟩
    · refine iSup_le fun i ↦ ?_
      rw [supLoss_def, supLoss_def]
      exact iSup₂_le fun x hx ↦ le_biSup (fun x ↦ edist (fHat y x) (f x)) hx.1
  rw [heq]
  exact Measurable.iSup fun i ↦
    measurable_supLoss (hf.mono Set.inter_subset_left) (hcont i) (hmeas i)

/-- Class of jointly measurable estimators `(y, x) ↦ fHat y x`. -/
def JointMeasurableEstimator (n d : ℕ) :
    Set ((Fin n → EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) :=
  {fHat | Measurable (Function.uncurry fHat)}

lemma jointMeasurableEstimator_def (n d : ℕ) :
    JointMeasurableEstimator n d = {fHat | Measurable (Function.uncurry fHat)} := by rfl

@[simp, grind =]
lemma mem_jointMeasurableEstimator_iff {n d : ℕ}
    {fHat : (Fin n → EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))} :
    fHat ∈ JointMeasurableEstimator n d ↔ Measurable (Function.uncurry fHat) := by rfl

lemma ofReal_div_le_of_mul_le {r c : ℝ} {L : ℝ≥0∞} (hc : 0 < c)
    (h : ENNReal.ofReal r ≤ ENNReal.ofReal c * L) : ENNReal.ofReal (r / c) ≤ L := by
  have hm := mul_le_mul_right h (ENNReal.ofReal c⁻¹)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_eq_div, inv_mul_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_mul] at hm

lemma combine_prob_det_expectation_sq {Obs Param : Type*} [MeasurableSpace Obs]
    {Θ : Set Param} {P : Param → Measure Obs} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ))
    {ρ : Param → Param → ℝ≥0∞} {Estim : Set (Obs → Param)} (hEstim : Estim.Nonempty)
    (hmeas : ∀ fHat ∈ Estim, ∀ θ ∈ Θ, AEMeasurable (fun y ↦ ρ (fHat y) θ) (P θ))
    {C_prob C_det C r_prob r_det r_goal : ℝ} (hC_prob : 0 < C_prob) (hC_det : 0 < C_det)
    (hr_prob : 0 ≤ r_prob) (hr_det : 0 ≤ r_det) (hr_goal : 0 ≤ r_goal)
    (hgoal_le : r_goal ≤ C_det * r_det) (hC_ge : 4 * C_prob ^ 2 + 8 * C_det ^ 2 ≤ C)
    (hprob : (1 / 4 : ℝ) ≤ ⨅ fHat : Obs → Param, ⨆ θ : Θ,
      (P θ.1).real {y | ENNReal.ofReal r_prob ≤ ENNReal.ofReal C_prob * ρ (fHat y) θ.1})
    (hdet : (1 / 2 : ℝ) ≤ ⨅ fHat : Obs → Param, ⨆ θ : Θ,
      (P θ.1).real {y | ENNReal.ofReal (r_det / 2) ≤ ρ (fHat y) θ.1}) :
    ENNReal.ofReal (r_prob ^ 2 + r_goal ^ 2) ≤
      ENNReal.ofReal C * ⨅ fHat : Estim, ⨆ θ : Θ, ∫⁻ y, ρ (fHat.1 y) θ.1 ^ (2 : ℝ) ∂(P θ.1) := by
  have : Nonempty (Obs → Param) := ⟨hEstim.some⟩; have : Nonempty Estim := hEstim.to_subtype
  have hprob_est : (1 / 4 : ℝ) ≤ ⨅ fHat : Estim, ⨆ θ : Θ,
      (P θ.1).real {y | ENNReal.ofReal (r_prob / C_prob) ≤ ρ (fHat.1 y) θ.1} := by
    have hb : BddBelow (Set.range fun g : Obs → Param ↦ ⨆ θ : Θ,
        (P θ.1).real {y | ENNReal.ofReal r_prob ≤ ENNReal.ofReal C_prob * ρ (g y) θ.1}) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
    refine le_ciInf fun fHat ↦ (hprob.trans (ciInf_le hb fHat.1)).trans ?_
    by_cases hΘ : Nonempty Θ
    · refine ciSup_le fun θ ↦ ?_; have := hP θ.1 θ.2
      have hb2 : BddAbove (Set.range fun θ' : Θ ↦
          (P θ'.1).real {y | ENNReal.ofReal (r_prob / C_prob) ≤ ρ (fHat.1 y) θ'.1}) :=
        ⟨1, by rintro _ ⟨θ', rfl⟩; have := hP θ'.1 θ'.2
               exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
      exact (measureReal_mono fun y hy ↦ ofReal_div_le_of_mul_le hC_prob hy).trans (le_ciSup hb2 θ)
    · have : IsEmpty Θ := not_nonempty_iff.mp hΘ; simp
  have hdet_est : (1 / 2 : ℝ) ≤ ⨅ fHat : Estim, ⨆ θ : Θ,
      (P θ.1).real {y | ENNReal.ofReal (r_det / 2) ≤ ρ (fHat.1 y) θ.1} := by
    have hb : BddBelow (Set.range fun g : Obs → Param ↦ ⨆ θ : Θ,
        (P θ.1).real {y | ENNReal.ofReal (r_det / 2) ≤ ρ (g y) θ.1}) :=
      ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.iSup_nonneg fun _ ↦ measureReal_nonneg⟩
    exact le_ciInf fun fHat ↦ hdet.trans (ciInf_le hb fHat.1)
  set Risk : ℝ≥0∞ := ⨅ fHat : Estim, ⨆ θ : Θ, ∫⁻ y, ρ (fHat.1 y) θ.1 ^ (2 : ℝ) ∂(P θ.1)
  have he1 := reduction_to_expectation_sq hP id (div_nonneg hr_prob hC_prob.le) (by norm_num)
    hEstim hmeas hprob_est
  have he2 := reduction_to_expectation_sq hP id (div_nonneg hr_det zero_le_two) (by norm_num)
    hEstim hmeas hdet_est
  dsimp only [id_eq] at he1 he2
  have hm1 : ENNReal.ofReal (r_prob ^ 2) ≤ ENNReal.ofReal (4 * C_prob ^ 2) * Risk := by
    have h := mul_le_mul_right he1 (ENNReal.ofReal (4 * C_prob ^ 2))
    rwa [← ENNReal.ofReal_mul (by positivity), show 4 * C_prob ^ 2 * (1 / 4 * (r_prob / C_prob) ^ 2)
      = r_prob ^ 2 by field_simp [hC_prob.ne']] at h
  have hm2 : ENNReal.ofReal (r_goal ^ 2) ≤ ENNReal.ofReal (8 * C_det ^ 2) * Risk := by
    have h := mul_le_mul_right he2 (ENNReal.ofReal (8 * C_det ^ 2))
    rw [← ENNReal.ofReal_mul (by positivity)] at h
    exact (ENNReal.ofReal_le_ofReal
      ((pow_le_pow_left₀ hr_goal hgoal_le 2).trans_eq (by ring))).trans h
  rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact (add_le_add hm1 hm2).trans ((by rw [← add_mul, ← ENNReal.ofReal_add (by positivity)
    (by positivity)] : _ = ENNReal.ofReal (4 * C_prob ^ 2 + 8 * C_det ^ 2) * Risk).trans_le
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC_ge) Risk))

/-! ### 2. Combined expected squared-error lower bounds (Corollaries 3.11 & 3.13) -/

/-- **Corollary 3.11**: combined expected squared-error minimax lower
bounds in the stubble model under equidistant observation times and bounded per-trajectory sample
counts. -/
theorem stubble_combined_nice {d nMax : ℕ} (hd : 0 < d) (hnMax : 0 < nMax) {β : ℝ} (hβ : 1 ≤ β)
    {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ Cnoise Ccvr : ℝ}
    (hL : ∀ k, 0 < L k) (hLβ : 0 < Lβ) :
    ∃ C > (0 : ℝ),
      ∀ {m : ℕ}, 0 < m → ∀ {nObs : Fin m → ℕ}, (∀ j, 0 < nObs j) → maxObsCount nObs ≤ nMax →
      ∀ {xInit : Fin m → EuclideanSpace ℝ (Fin d)} {T : Fin m → ℝ}
        {t : (j : Fin m) → Fin (nObs j) → ℝ} {dt : ℝ}
        {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P],
        HasNoiseKLBound P Cnoise → HasCover xInit Ccvr → IsEquidistantTime T t dt →
        let n : ℕ := ∑ j : Fin m, nObs j
        dt ≤ C⁻¹ → C ≤ (n : ℝ) * dt ^ 2 →
        (∀ x₀ ∈ unitCube d,
          ENNReal.ofReal (((n : ℝ) * dt ^ 2) ^ (-(2 * β / (2 * β + (d : ℝ)))) + dt ^ (2 * β)) ≤
            ENNReal.ofReal C * ⨅ fHat : PointwiseEstimator n d x₀,
              ⨆ f : odeSmoothClass d β L Lβ,
                ∫⁻ y, pointwiseLoss x₀ (fHat.1 y) f.1 ^ (2 : ℝ)
                  ∂(obsLaw (stubbleObs nObs xInit t f.1) P)) ∧
        (ENNReal.ofReal ((((n : ℝ) * dt ^ 2) / Real.log ((n : ℝ) * dt ^ 2)) ^
            (-(2 * β / (2 * β + (d : ℝ)))) + dt ^ (2 * β)) ≤
          ENNReal.ofReal C * ⨅ fHat : SupEstimator n d (unitCube d),
            ⨆ f : odeSmoothClass d β L Lβ,
              ∫⁻ y, supLoss (unitCube d) (fHat.1 y) f.1 ^ (2 : ℝ)
                ∂(obsLaw (stubbleObs nObs xInit t f.1) P)) ∧
        (ENNReal.ofReal (((n : ℝ) * dt ^ 2) ^ (-(2 * β / (2 * β + (d : ℝ)))) + dt ^ (2 * β)) ≤
          ENNReal.ofReal C * ⨅ fHat : JointMeasurableEstimator n d,
            ⨆ f : odeSmoothClass d β L Lβ,
              ∫⁻ y, euclideanLpLoss (unitCube d) 2 (fHat.1 y) f.1 ^ (2 : ℝ)
                ∂(obsLaw (stubbleObs nObs xInit t f.1) P)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  let γ : ℝ := 2 * β + (d : ℝ); have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨C_prob, hC_prob, hprob_all⟩ :=
    stubble_probabilistic (Cnoise := Cnoise) (Ccvr := Ccvr) hd hβ hL hLβ one_le_two
  obtain ⟨C_det, hC_det, hdet_all⟩ := stubble_deterministic hd hβ hL hLβ one_le_two
  let K_n : ℝ := ((nMax : ℝ) ^ 3) ^ (β / γ); have hK_n_pos : 0 < K_n := by positivity
  let C_raw : ℝ := max C_det (max C_prob
    (max ((nMax : ℝ) * (C_prob * (nMax : ℝ) ^ 3) ^ ((d : ℝ) / (2 * β)))
      (4 * (K_n * C_prob) ^ 2 + 8 * C_det ^ 2)))
  let C : ℝ := max (Real.exp 6) (4 * C_raw)
  refine ⟨C, lt_of_lt_of_le (Real.exp_pos 6) (le_max_left _ _),
    fun {m} hm {nObs} hnObs hnMax_le {xInit T t dt P} _ hNoise hCover hequi ↦ ?_⟩
  intro n hdt_le hu_ge; rcases isEquidistantTime_iff.mp hequi with ⟨hdt_pos, hT_eq, ht_eq⟩
  have hCraw_pos : 0 < C_raw := lt_of_lt_of_le hC_det (le_max_left _ _)
  have hCraw_le : C_raw ≤ C := by linarith [le_max_right (Real.exp 6) (4 * C_raw)]
  have hC_ge1 : (1 : ℝ) ≤ C :=
    (by linarith [Real.add_one_le_exp (6 : ℝ)] : (1 : ℝ) ≤ Real.exp 6).trans (le_max_left _ _)
  have hT_pos : ∀ j, 0 < T j := fun j ↦ by
    rw [hT_eq j]; exact mul_pos (Nat.cast_pos.mpr (hnObs j)) hdt_pos
  have hTmax_eq : maxObsTime hm T = (maxObsCount nObs : ℝ) * dt := by
    rw [maxObsTime_def]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ (hT_eq j).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_maxObsCount nObs j)) hdt_pos.le)) ?_
    by_contra hlt; push Not at hlt
    have hall : ∀ j : Fin m, nObs j ≤ maxObsCount nObs - 1 := fun j ↦ by
      have hj := ((hT_eq j).symm.trans_le (maxObsTime_def hm T ▸ le_maxObsTime hm T j)).trans_lt hlt
      have := Nat.cast_lt.mp (lt_of_mul_lt_mul_right hj hdt_pos.le); omega
    have hle := Finset.sup_le (s := Finset.univ) (f := nObs) fun j _ ↦ hall j
    have : 0 < maxObsCount nObs := (hnObs ⟨0, hm⟩).trans_le (le_maxObsCount nObs ⟨0, hm⟩)
    rw [← maxObsCount_def] at hle; omega
  let u : ℝ := (n : ℝ) * dt ^ 2; let M : ℝ := (m : ℝ) * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2
  have hM_eq : M = (m : ℝ) * (maxObsCount nObs : ℝ) ^ 3 * dt ^ 2 := by
    dsimp [M]; rw [hTmax_eq]; ring
  have hmax_ge1 : (1 : ℝ) ≤ (maxObsCount nObs : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt ((hnObs ⟨0, hm⟩).trans_le (le_maxObsCount nObs ⟨0, hm⟩))
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      Nat.succ_le_of_lt (hnObs j) : m ≤ n)
  have hn_le_mmax : (n : ℝ) ≤ (m : ℝ) * (maxObsCount nObs : ℝ) := by
    exact_mod_cast (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      le_maxObsCount nObs j).trans_eq (by simp)
  have hmax_le_nMax : (maxObsCount nObs : ℝ) ≤ (nMax : ℝ) := Nat.cast_le.mpr hnMax_le
  have hu_le_M : u ≤ M := by
    rw [hM_eq]; dsimp [u]
    exact mul_le_mul_of_nonneg_right (hn_le_mmax.trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hmax_ge1 (by omega)) (Nat.cast_nonneg m)))
      (sq_nonneg dt)
  have hM_le_u : M ≤ (nMax : ℝ) ^ 3 * u := by
    rw [hM_eq]; dsimp [u]; exact (mul_le_mul_of_nonneg_right (mul_le_mul hm_le_n
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_le_nMax 3) (by positivity) (Nat.cast_nonneg n))
      (sq_nonneg dt)).trans_eq (by ring)
  have hdt_le1 : dt ≤ 1 := hdt_le.trans (inv_le_one_of_one_le₀ hC_ge1)
  have hcond_lo :
      C_prob * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2 ≤ (m : ℝ) ^ (2 * β / (d : ℝ)) := by
    have hdt_sq1 : dt ^ 2 ≤ 1 := by nlinarith
    have hC_le_n : C ≤ (n : ℝ) := hu_ge.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) hdt_sq1)
    have hB_le_C : (nMax : ℝ) * (C_prob * (nMax : ℝ) ^ 3) ^ ((d : ℝ) / (2 * β)) ≤ C :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hCraw_le
    have hmn : C ≤ (m : ℝ) * (nMax : ℝ) := hC_le_n.trans
      (hn_le_mmax.trans (mul_le_mul_of_nonneg_left hmax_le_nMax (Nat.cast_nonneg m)))
    have hrpow := Real.rpow_le_rpow (by positivity) (by nlinarith [hB_le_C] :
      (C_prob * (nMax : ℝ) ^ 3) ^ ((d : ℝ) / (2 * β)) ≤ (m : ℝ)) (by positivity : 0 ≤ 2 * β / d)
    rw [← Real.rpow_mul (by positivity),
      show ((d : ℝ) / (2 * β)) * (2 * β / (d : ℝ)) = 1 by field_simp [hd_pos.ne', hβ_pos.ne'],
      Real.rpow_one] at hrpow
    exact (by rw [hTmax_eq]; ring : C_prob * (maxObsCount nObs : ℝ) * maxObsTime hm T ^ 2 =
      C_prob * (maxObsCount nObs : ℝ) ^ 3 * dt ^ 2).trans_le ((mul_le_of_le_one_right
      (by positivity) hdt_sq1).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_le_nMax 3) hC_prob.le).trans hrpow))
  have hCprob_le_M : C_prob ≤ M :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans hCraw_le).trans (hu_ge.trans hu_le_M)
  obtain ⟨hprob_pt, hprob_sup, hprob_lp⟩ :=
    hprob_all hm hnObs hT_pos hequi.mem_Icc hNoise hCover hcond_lo hCprob_le_M
  have hu_ge_e6 : Real.exp 6 ≤ u := (le_max_left _ _).trans hu_ge
  have hu_pos : 0 < u := (Real.exp_pos 6).trans_le hu_ge_e6
  have hlogu_pos : 0 < Real.log u :=
    Real.log_pos (lt_of_lt_of_le (by linarith [Real.add_one_le_exp (6 : ℝ)]) hu_ge_e6)
  have hlogM_ge : Real.log u ≤ Real.log M := Real.log_le_log hu_pos hu_le_M
  have hdiv_le : M / Real.log M ≤ (nMax : ℝ) ^ 3 * (u / Real.log u) :=
    (div_le_div_of_nonneg_left (hu_pos.le.trans hu_le_M) hlogu_pos hlogM_ge).trans
      ((div_le_div_of_nonneg_right hM_le_u hlogu_pos.le).trans_eq (mul_div_assoc _ _ _))
  have hθ₀ : (0 : VF d) ∈ odeSmoothClass d β L Lβ :=
    zero_mem_odeSmoothClass hβ_pos (fun k ↦ (hL k).le) hLβ.le
  have hrate_u : u ^ (-(β / γ)) ≤ K_n * M ^ (-(β / γ)) := by
    have hr := Real.rpow_le_rpow_of_nonpos (hu_pos.trans_le hu_le_M) hM_le_u
      (neg_nonpos.mpr (by positivity : 0 ≤ β / γ))
    rw [Real.mul_rpow (by positivity) hu_pos.le, Real.rpow_neg (by positivity)] at hr
    exact (by field_simp [hK_n_pos.ne'] : u ^ (-(β / γ)) = K_n * (K_n⁻¹ * u ^ (-(β / γ)))).trans_le
      (mul_le_mul_of_nonneg_left hr hK_n_pos.le)
  have hrate_ulog : (u / Real.log u) ^ (-(β / γ)) ≤ K_n * (M / Real.log M) ^ (-(β / γ)) := by
    have hr := Real.rpow_le_rpow_of_nonpos (div_pos (hu_pos.trans_le hu_le_M)
      (hlogu_pos.trans_le hlogM_ge)) hdiv_le (neg_nonpos.mpr (by positivity : 0 ≤ β / γ))
    rw [Real.mul_rpow (by positivity) (div_pos hu_pos hlogu_pos).le,
      Real.rpow_neg (by positivity)] at hr
    exact (by field_simp [hK_n_pos.ne'] :
      (u / Real.log u) ^ (-(β / γ)) = K_n * (K_n⁻¹ * (u / Real.log u) ^ (-(β / γ)))).trans_le
      (mul_le_mul_of_nonneg_left hr hK_n_pos.le)
  have hlift_prob : ∀ (loss : VF d → VF d → ℝ≥0∞) {r_m r_u : ℝ}, r_u ≤ K_n * r_m →
      (1 / 4 : ℝ) ≤ (⨅ fHat : (Fin n → Euc d) → VF d, ⨆ f : odeSmoothClass d β L Lβ,
        (obsLaw (stubbleObs nObs xInit t f.1) P).real
          {y | ENNReal.ofReal r_m ≤ ENNReal.ofReal C_prob * loss (fHat y) f.1}) →
      (1 / 4 : ℝ) ≤ ⨅ fHat : (Fin n → Euc d) → VF d, ⨆ f : odeSmoothClass d β L Lβ,
        (obsLaw (stubbleObs nObs xInit t f.1) P).real
          {y | ENNReal.ofReal r_u ≤ ENNReal.ofReal (K_n * C_prob) * loss (fHat y) f.1} :=
    fun loss {_ _} hru hp_in ↦ hp_in.trans (minimax_loss_mono_gen ⟨0, hθ₀⟩ Subset.rfl
      (fun f ↦ obsLaw (stubbleObs nObs xInit t f) P) (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P)
      loss hK_n_pos le_rfl hru)
  have hdt_Cdet : dt ∈ Set.Ioc 0 C_det⁻¹ :=
    ⟨hdt_pos, hdt_le.trans (inv_anti₀ hC_det ((le_max_left _ _).trans hCraw_le))⟩
  have hobs_eq_of_flow : ∀ {f₀ f₁ : VF d},
      (∀ (i : ℤ) (x : Euc d), odeFlow f₀ x ((i : ℝ) * dt) = odeFlow f₁ x ((i : ℝ) * dt)) →
      ∀ k : Fin n, stubbleObs nObs xInit t f₀ k = stubbleObs nObs xInit t f₁ k := by
    intro f₀ f₁ hfl k; simp only [stubbleObs_apply, ht_eq]
    exact_mod_cast hfl ((obsIndexEquiv nObs k).2.1 + 1 : ℕ) (xInit (obsIndexEquiv nObs k).1)
  have hC_comb : 4 * (K_n * C_prob) ^ 2 + 8 * C_det ^ 2 ≤ C :=
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hCraw_le)
  have hcont_smooth : ∀ f ∈ odeSmoothClass d β L Lβ, ContinuousOn f (unitCube d) := fun f hf ↦
    (continuous_of_mem_holderClassVec hβ (fun k ↦ (hL k).le) hLβ.le
      (by rwa [odeSmoothClass_def] at hf)).continuousOn
  have hsq_rpow : ∀ {w : ℝ}, 0 ≤ w → (w ^ (-(β / γ))) ^ 2 = w ^ (-(2 * β / γ)) := fun {w} hw ↦ by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hw]; congr 1; push_cast; ring
  have hsq_dt : (dt ^ β) ^ 2 = dt ^ (2 * β) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hdt_pos.le]; congr 1; push_cast; ring
  obtain ⟨f₀_z, hf₀_z, f₁_z, hf₁_z, hfl_z, hpt_z, hlp_z⟩ :=
    hdet_all 0 (mem_unitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩) dt hdt_Cdet
  refine ⟨fun x₀ hx₀ ↦ ?_, ?_, ?_⟩
  · obtain ⟨f₀, hf₀, f₁, hf₁, hfl, hpt_x₀, _⟩ := hdet_all x₀ hx₀ dt hdt_Cdet
    have hc := combine_prob_det_expectation_sq (P := fun f ↦ obsLaw (stubbleObs nObs xInit t f) P)
      (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P) (Estim := PointwiseEstimator n d x₀)
      ⟨0, measurable_const⟩ (fun _ hfHat f _ ↦ (measurable_pointwiseLoss x₀ f _ hfHat).aemeasurable)
      (mul_pos hK_n_pos hC_prob) hC_det (by positivity) (norm_nonneg _)
      (Real.rpow_nonneg hdt_pos.le β) hpt_x₀ hC_comb
      (hlift_prob (pointwiseLoss x₀) hrate_u (hprob_pt x₀ hx₀))
      (master_deterministic_pointwise (fTarget := id) (P := P) hf₀ hf₁ (hobs_eq_of_flow hfl) x₀)
    rwa [hsq_rpow hu_pos.le, hsq_dt] at hc
  · have hsup_sep : ENNReal.ofReal (dt ^ β / C_det) ≤ supLoss (unitCube d) f₀_z f₁_z := by
      refine (ENNReal.ofReal_le_ofReal ((div_le_iff₀' hC_det).mpr hpt_z)).trans ?_
      rw [← dist_eq_norm, ← edist_dist, supLoss_def]
      exact le_biSup (fun x ↦ edist (f₀_z x) (f₁_z x))
        (mem_unitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    have hc := combine_prob_det_expectation_sq (P := fun f ↦ obsLaw (stubbleObs nObs xInit t f) P)
      (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P) (Estim := SupEstimator n d (unitCube d))
      ⟨0, zero_mem_supEstimator n d (unitCube d)⟩
      (fun _ hfHat f hf ↦ ((mem_supEstimator_iff.mp hfHat) f (hcont_smooth f hf)).aemeasurable)
      (mul_pos hK_n_pos hC_prob) hC_det (by positivity) (by positivity)
      (Real.rpow_nonneg hdt_pos.le β) (mul_div_cancel₀ _ hC_det.ne').ge hC_comb
      (hlift_prob (supLoss (unitCube d)) hrate_ulog hprob_sup)
      (master_deterministic_sup (fTarget := id) (P := P) hf₀_z hf₁_z (hobs_eq_of_flow hfl_z)
        (by positivity) hsup_sep)
    rwa [hsq_rpow (div_pos hu_pos hlogu_pos).le, hsq_dt] at hc
  · have hc := combine_prob_det_expectation_sq (P := fun f ↦ obsLaw (stubbleObs nObs xInit t f) P)
      (fun _ _ ↦ instIsProbabilityMeasureObsLaw _ P) (Estim := JointMeasurableEstimator n d)
      ⟨0, measurable_const⟩
      (fun _ hfHat f hf ↦ (measurable_euclideanLpLoss_of_continuousOn (measurableSet_unitCube d)
        two_pos (hcont_smooth f hf) hfHat).aemeasurable)
      (mul_pos hK_n_pos hC_prob) hC_det (by positivity) (by positivity)
      (Real.rpow_nonneg hdt_pos.le β) (mul_div_cancel₀ _ hC_det.ne').ge hC_comb
      (hlift_prob (euclideanLpLoss (unitCube d) 2) hrate_u hprob_lp)
      (master_deterministic_lp (fTarget := id) (P := P) hf₀_z hf₁_z (hobs_eq_of_flow hfl_z)
        one_le_two (by positivity) (ofReal_div_le_of_mul_le hC_det hlp_z))
    rwa [hsq_rpow hu_pos.le, hsq_dt] at hc

/-- **Remark 3.12(iv)**: equivalence characterizing when the
probabilistic squared-error rate dominates the deterministic discretization rate. -/
theorem stubble_rate_compare_iff {d n : ℕ} (hn : 0 < n) {β dt : ℝ} (hβ : 0 < β) (hdt : 0 < dt) :
    dt ^ (2 * β) ≤ ((n : ℝ) * dt ^ 2) ^ (-(2 * β / (2 * β + (d : ℝ)))) ↔
      dt ≤ (n : ℝ) ^ (-(1 / (2 * (β + 1) + (d : ℝ)))) := by
  let γ : ℝ := 2 * β + (d : ℝ); have hγ : 0 < γ := by dsimp [γ]; positivity
  let Γ : ℝ := 2 * (β + 1) + (d : ℝ); have hΓ : 0 < Γ := by dsimp [Γ]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hdt _) (Real.rpow_pos_of_pos (by positivity) _),
    ← Real.log_le_log_iff hdt (Real.rpow_pos_of_pos hn_pos _),
    Real.log_rpow hdt, Real.log_rpow (by positivity), Real.log_mul hn_pos.ne' (pow_pos hdt 2).ne',
    Real.log_pow, Real.log_rpow hn_pos]; push_cast
  constructor <;> intro h
  · have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ γ / (2 * β))
    have hl : γ / (2 * β) * (2 * β * Real.log dt) = γ * Real.log dt := by field_simp [hβ.ne']
    have hr : γ / (2 * β) * (-(2 * β / γ) * (Real.log (n : ℝ) + 2 * Real.log dt)) =
        -(Real.log (n : ℝ) + 2 * Real.log dt) := by field_simp [hβ.ne', hγ.ne']
    have hΓ_le : Γ * Real.log dt ≤ -Real.log (n : ℝ) := by dsimp [Γ, γ]; linarith
    exact ((le_div_iff₀' hΓ).mpr hΓ_le).trans_eq (by ring)
  · have hΓ_le : Γ * Real.log dt ≤ -Real.log (n : ℝ) := (le_div_iff₀' hΓ).mp (h.trans_eq (by ring))
    have hγ_le : γ * Real.log dt ≤ -(Real.log (n : ℝ) + 2 * Real.log dt) := by
      dsimp [Γ, γ] at hΓ_le ⊢; linarith
    have hm := mul_le_mul_of_nonneg_left hγ_le (by positivity : 0 ≤ 2 * β / γ)
    linarith [show 2 * β / γ * (γ * Real.log dt) = 2 * β * Real.log dt by field_simp [hγ.ne'],
      show 2 * β / γ * -(Real.log (n : ℝ) + 2 * Real.log dt) =
        -(2 * β / γ) * (Real.log (n : ℝ) + 2 * Real.log dt) by ring]

lemma div_log_mono_on_exp_one {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx; have hy_pos : 0 < y := hx_pos.trans_le hxy
  have hlogx : 1 ≤ Real.log x := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hlogy_ge : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans_le hlogx
  rw [div_le_div_iff₀ hlogx_pos (hlogx_pos.trans_le hlogy_ge)]
  have hexp : Real.log y - Real.log x + 1 ≤ y / x :=
    (Real.add_one_le_exp _).trans_eq
      (by rw [Real.exp_sub, Real.exp_log hy_pos, Real.exp_log hx_pos])
  have hdiv : (Real.log y - Real.log x) / Real.log x + 1 ≤ y / x := by
    linarith [div_le_self (sub_nonneg.mpr hlogy_ge) hlogx, hexp]
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv hlogx_pos.le) hx_pos.le
  linarith [show ((Real.log y - Real.log x) / Real.log x + 1) * Real.log x * x = x * Real.log y by
      field_simp [hlogx_pos.ne']; ring,
    show y / x * Real.log x * x = y * Real.log x by field_simp [hx_pos.ne']]

lemma onlyn_pt_alg {d : ℕ} (hd : 0 < d) {β n_r dt : ℝ} (hβ : 0 < β) (hdt : 0 < dt)
    (hn : Real.exp 6 ≤ n_r) (hu : Real.exp 6 ≤ n_r * dt ^ 2) :
    let γ : ℝ := 2 * β + (d : ℝ); let Γ : ℝ := 2 * (β + 1) + (d : ℝ)
    n_r ^ (-(2 * β / Γ)) ≤ (n_r * dt ^ 2) ^ (-(2 * β / γ)) + dt ^ (2 * β) := by
  intro γ Γ; have hn_pos : 0 < n_r := (Real.exp_pos 6).trans_le hn
  have hγ_pos : 0 < γ := by positivity
  have hΓ_pos : 0 < Γ := by positivity
  have hu_pos : 0 < n_r * dt ^ 2 := (Real.exp_pos 6).trans_le hu
  rcases le_or_gt (n_r ^ (-(1 / Γ))) dt with hge | hlt
  · have hr := Real.rpow_le_rpow (by positivity) hge (by positivity : 0 ≤ 2 * β)
    rw [← Real.rpow_mul hn_pos.le, show -(1 / Γ) * (2 * β) = -(2 * β / Γ) by ring] at hr
    exact hr.trans (le_add_of_nonneg_left (by positivity))
  · have hu_le : n_r * dt ^ 2 ≤ n_r ^ (γ / Γ) := by
      calc n_r * dt ^ 2 ≤ n_r * (n_r ^ (-(1 / Γ))) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdt.le hlt.le 2) hn_pos.le
        _ = n_r ^ (1 : ℝ) * n_r ^ (-(2 / Γ)) := by
            rw [Real.rpow_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; congr 2; ring
        _ = n_r ^ (γ / Γ) := by
            rw [← Real.rpow_add hn_pos]; congr 1; field_simp [hΓ_pos.ne']; dsimp [Γ, γ]; ring
    have hr := Real.rpow_le_rpow_of_nonpos hu_pos hu_le
      (neg_nonpos.mpr (by positivity : 0 ≤ 2 * β / γ))
    rw [← Real.rpow_mul hn_pos.le,
      show (γ / Γ) * -(2 * β / γ) = -(2 * β / Γ) by field_simp [hγ_pos.ne', hΓ_pos.ne']] at hr
    exact hr.trans (le_add_of_nonneg_right (by positivity))

lemma onlyn_sup_alg {d : ℕ} (hd : 0 < d) {β n_r dt : ℝ} (hβ : 1 ≤ β) (hdt : 0 < dt)
    (hn : Real.exp 6 ≤ n_r) (hu : Real.exp 6 ≤ n_r * dt ^ 2) :
    let γ : ℝ := 2 * β + (d : ℝ); let Γ : ℝ := 2 * (β + 1) + (d : ℝ)
    (n_r / Real.log n_r) ^ (-(2 * β / Γ)) ≤
      4 * (((n_r * dt ^ 2) / Real.log (n_r * dt ^ 2)) ^ (-(2 * β / γ)) + dt ^ (2 * β)) := by
  intro γ Γ; let u := n_r * dt ^ 2; have hn_pos : 0 < n_r := (Real.exp_pos 6).trans_le hn
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hu_pos : 0 < u := (Real.exp_pos 6).trans_le hu; have hγ_pos : 0 < γ := by positivity
  have hΓ_pos : 0 < Γ := by positivity
  have hlogn_ge6 : 6 ≤ Real.log n_r := by
    rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hn
  have hlogn_pos : 0 < Real.log n_r := by linarith
  let W : ℝ := n_r / Real.log n_r; have hW_pos : 0 < W := div_pos hn_pos hlogn_pos
  have hsqrt_le_W : Real.sqrt n_r ≤ W :=
    (div_eq_iff (Real.sqrt_pos.mpr hn_pos).ne').mpr (Real.mul_self_sqrt hn_pos.le).symm ▸
      div_le_div_of_nonneg_left hn_pos.le hlogn_pos (log_le_sqrt_of_pos hn_pos)
  have hlogW_ge : (1 / 2 : ℝ) * Real.log n_r ≤ Real.log W := by
    linarith [Real.log_le_log (Real.sqrt_pos.mpr hn_pos) hsqrt_le_W, Real.log_sqrt hn_pos.le]
  rcases le_or_gt (W ^ (-(1 / Γ))) dt with hge | hlt
  · have hr := Real.rpow_le_rpow (by positivity) hge (by positivity : 0 ≤ 2 * β)
    rw [← Real.rpow_mul hW_pos.le, show -(1 / Γ) * (2 * β) = -(2 * β / Γ) by ring] at hr
    linarith [Real.rpow_nonneg (div_nonneg hu_pos.le (Real.log_nonneg
      ((by linarith [Real.add_one_le_exp (6 : ℝ)] : (1 : ℝ) ≤ Real.exp 6).trans hu)))
      (-(2 * β / γ)), Real.rpow_nonneg hdt.le (2 * β)]
  · let y : ℝ := Real.log n_r * W ^ (γ / Γ)
    have hu_le_y : u ≤ y := by
      calc u ≤ n_r * (W ^ (-(1 / Γ))) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdt.le hlt.le 2) hn_pos.le
        _ = Real.log n_r * (W ^ (1 : ℝ) * W ^ (-(2 / Γ))) := by
            rw [Real.rpow_one, ← mul_assoc, mul_div_cancel₀ n_r hlogn_pos.ne',
              ← Real.rpow_natCast _ 2, ← Real.rpow_mul hW_pos.le]; congr 2; ring
        _ = y := by
            dsimp [y]; rw [← Real.rpow_add hW_pos]; congr 2; field_simp [hΓ_pos.ne']
            dsimp [Γ, γ]; ring
    have he1_le_u : Real.exp 1 ≤ u := (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 6)).trans hu
    have hlogy_ge : (γ / (2 * Γ)) * Real.log n_r ≤ Real.log y := by
      dsimp [y]
      rw [Real.log_mul hlogn_pos.ne' (Real.rpow_pos_of_pos hW_pos _).ne', Real.log_rpow hW_pos]
      have hll : 0 ≤ Real.log (Real.log n_r) := Real.log_nonneg (by linarith)
      have hm := mul_le_mul_of_nonneg_left hlogW_ge (by positivity : 0 ≤ γ / Γ)
      linarith [show (γ / Γ) * ((1 / 2 : ℝ) * Real.log n_r) = (γ / (2 * Γ)) * Real.log n_r by ring]
    have hy_div_le : y / Real.log y ≤ 4 * W ^ (γ / Γ) := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hlogy_ge).trans ?_
      rw [show y / ((γ / (2 * Γ)) * Real.log n_r) = (2 * Γ / γ) * W ^ (γ / Γ) by
        dsimp [y]; field_simp [hlogn_pos.ne', hγ_pos.ne', hΓ_pos.ne']]
      have h2Γ_le : 2 * Γ ≤ 4 * γ := by
        dsimp [Γ, γ]; linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ_pos).mpr h2Γ_le) (by positivity)
    have hulog_pos : 0 < u / Real.log u := div_pos hu_pos
      (Real.log_pos (lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) he1_le_u))
    have hr := Real.rpow_le_rpow_of_nonpos hulog_pos
      ((div_log_mono_on_exp_one he1_le_u hu_le_y).trans hy_div_le)
      (neg_nonpos.mpr (by positivity : 0 ≤ 2 * β / γ))
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hW_pos.le,
      show (γ / Γ) * -(2 * β / γ) = -(2 * β / Γ) by field_simp [hγ_pos.ne', hΓ_pos.ne']] at hr
    have h4_ge : (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (-(2 * β / γ)) := by
      rw [show (1 / 4 : ℝ) = (4 : ℝ) ^ (-(1 : ℝ)) by norm_num]
      have : 2 * β / γ ≤ 1 := (div_le_one hγ_pos).mpr (by dsimp [γ]; linarith)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hmul := (mul_le_mul_of_nonneg_right h4_ge (by positivity)).trans hr
    linarith [Real.rpow_nonneg hdt.le (2 * β)]

/-- **Corollary 3.13**: step-size-independent expected
squared-error minimax lower bounds in the stubble model depending only on the total sample size
`n = ∑ j, nObs j`. -/
theorem stubble_combined_nice_onlyn {d nMax : ℕ} (hd : 0 < d) (hnMax : 0 < nMax) {β : ℝ}
    (hβ : 1 ≤ β) {L : Fin (strictFloorNat β + 1) → ℝ} {Lβ Cnoise Ccvr : ℝ}
    (hL : ∀ k, 0 < L k) (hLβ : 0 < Lβ) :
    ∃ C > (0 : ℝ),
      ∀ {m : ℕ}, 0 < m → ∀ {nObs : Fin m → ℕ}, (∀ j, 0 < nObs j) → maxObsCount nObs ≤ nMax →
      ∀ {xInit : Fin m → EuclideanSpace ℝ (Fin d)} {T : Fin m → ℝ}
        {t : (j : Fin m) → Fin (nObs j) → ℝ} {dt : ℝ}
        {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P],
        HasNoiseKLBound P Cnoise → HasCover xInit Ccvr → IsEquidistantTime T t dt →
        let n : ℕ := ∑ j : Fin m, nObs j
        dt ≤ C⁻¹ → C ≤ (n : ℝ) * dt ^ 2 →
        (∀ x₀ ∈ unitCube d,
          ENNReal.ofReal ((n : ℝ) ^ (-(2 * β / (2 * (β + 1) + (d : ℝ))))) ≤
            ENNReal.ofReal C * ⨅ fHat : PointwiseEstimator n d x₀,
              ⨆ f : odeSmoothClass d β L Lβ,
                ∫⁻ y, pointwiseLoss x₀ (fHat.1 y) f.1 ^ (2 : ℝ)
                  ∂(obsLaw (stubbleObs nObs xInit t f.1) P)) ∧
        (ENNReal.ofReal (((n : ℝ) / Real.log (n : ℝ)) ^ (-(2 * β / (2 * (β + 1) + (d : ℝ))))) ≤
          ENNReal.ofReal C * ⨅ fHat : SupEstimator n d (unitCube d),
            ⨆ f : odeSmoothClass d β L Lβ,
              ∫⁻ y, supLoss (unitCube d) (fHat.1 y) f.1 ^ (2 : ℝ)
                ∂(obsLaw (stubbleObs nObs xInit t f.1) P)) ∧
        (ENNReal.ofReal ((n : ℝ) ^ (-(2 * β / (2 * (β + 1) + (d : ℝ))))) ≤
          ENNReal.ofReal C * ⨅ fHat : JointMeasurableEstimator n d,
            ⨆ f : odeSmoothClass d β L Lβ,
              ∫⁻ y, euclideanLpLoss (unitCube d) 2 (fHat.1 y) f.1 ^ (2 : ℝ)
                ∂(obsLaw (stubbleObs nObs xInit t f.1) P)) := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  obtain ⟨C₀, hC₀, hnice⟩ :=
    stubble_combined_nice (Cnoise := Cnoise) (Ccvr := Ccvr) hd hnMax hβ hL hLβ
  let C : ℝ := max (Real.exp 6) (4 * C₀)
  refine ⟨C, lt_of_lt_of_le (Real.exp_pos 6) (le_max_left _ _),
    fun {m} hm {nObs} hnObs hnMax_le {xInit T t dt P} _ hNoise hCover hequi ↦ ?_⟩
  intro n hdt_le hu_ge; have hdt_pos : 0 < dt := (isEquidistantTime_iff.mp hequi).1
  have hC₀_le : C₀ ≤ C := by linarith [le_max_right (Real.exp 6) (4 * C₀)]
  obtain ⟨hpt_n, hsup_n, hl2_n⟩ := hnice hm hnObs hnMax_le hNoise hCover hequi
    (hdt_le.trans (inv_anti₀ hC₀ hC₀_le)) (hC₀_le.trans hu_ge)
  have hu_ge_e6 : Real.exp 6 ≤ (n : ℝ) * dt ^ 2 := (le_max_left _ _).trans hu_ge
  have hdt_le1 : dt ≤ 1 := hdt_le.trans (inv_le_one_of_one_le₀
    ((by linarith [Real.add_one_le_exp (6 : ℝ)] : (1 : ℝ) ≤ Real.exp 6).trans (le_max_left _ _)))
  have hn_ge_e6 : Real.exp 6 ≤ (n : ℝ) :=
    hu_ge_e6.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) (by nlinarith))
  have hpt_alg := onlyn_pt_alg hd hβ_pos hdt_pos hn_ge_e6 hu_ge_e6
  have hsup_alg := onlyn_sup_alg hd hβ hdt_pos hn_ge_e6 hu_ge_e6
  refine ⟨fun x₀ hx₀ ↦ ?_, ?_, ?_⟩
  · exact (ENNReal.ofReal_le_ofReal hpt_alg).trans
      ((hpt_n x₀ hx₀).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC₀_le) _))
  · refine (ENNReal.ofReal_le_ofReal hsup_alg).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num)]
    exact (mul_le_mul_right hsup_n (ENNReal.ofReal 4)).trans
      ((by rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)] :
        _ = ENNReal.ofReal (4 * C₀) * _).trans_le
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _))
  · exact (ENNReal.ofReal_le_ofReal hpt_alg).trans
      (hl2_n.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC₀_le) _))

end
end Papers.arxiv_2407_14993

end
