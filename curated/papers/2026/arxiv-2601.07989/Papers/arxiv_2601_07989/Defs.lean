module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelaziz Bounhar, Mireille Sarkiss,
   Michèle Wigger, "Distributed Detection under Stringent Resource Constraints",
   arXiv:2601.07989 (v1), https://arxiv.org/abs/2601.07989. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Problem Setups and Optimal Stein Exponents for Resource-Limited Distributed Detection

Canonical `PMF`/`DiscreteChannel` problem definitions for distributed binary hypothesis testing over
discrete memoryless channels under three stringent communication regimes:

1. **Block codes and error metrics**: `DetectionScheme`, `schemeJointPMF`, `jointErrorProb`,
   `typeIError`, `typeIIError`, `missDetRate`, and `IsRateAchieved` (totalization-safe via
   `ENNReal.log` in `EReal`, with exact exponential-decay equivalence).
2. **Operational Stein exponents**:
   - Sublinear channel uses `k : ℕ → ℕ`: `IsSublinearSeq`, `IsSublinAchievable`,
     `steinExponentSublin`.
   - Almost-sure sublinear block cost `C : ℕ → ℝ`: `IsZeroCostFn`, `IsSublinearCostSeq`,
     `blockCost`, `SatisfiesASCost`, `IsStrCostAchievable`, `steinExponentStrCost`.
   - Expected sublinear block cost under `H = 0` or both hypotheses: `expectedCost`,
     `IsExpCostH0Achievable`, `steinExponentExpCostH0`, `IsExpCostBothAchievable`,
     `steinExponentExpCostBoth`.
3. **Channel dichotomy and single-letter exponents**: `HasZeroErrorInputPair`, `exponentE1`,
   `exponentE2`, `exponentE3`, compactness attainment of `exponentE1` and `exponentE3`, basic
   monotone relations across the three regimes, and a non-degenerate `Bool` witness.

## Source correspondence

In `ResourceLimited_Detection_v5.tex` (`arXiv:2601.07989v1`):
- Section II.A: `DetectionScheme`,
  `typeIError`, `typeIIError`, `IsSublinearSeq`, `IsSublinAchievable`, `steinExponentSublin`.
- Section II.B: `HasZeroErrorInputPair`.
- Section III:
  `IsZeroCostFn`, `IsSublinearCostSeq`, `blockCost`, `SatisfiesASCost`, `IsStrCostAchievable`,
  `steinExponentStrCost`.
- Section IV: `expectedCost`,
  `IsExpCostH0Achievable`, `steinExponentExpCostH0`, `IsExpCostBothAchievable`,
  `steinExponentExpCostBoth`, `exponentE1`, `exponentE2`, `exponentE3`.

## Formalization Notes

None for the definitions in this module.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2601_07989

/-! ### 1. Distributed detection schemes, joint channel laws, and error rates -/

section SchemesAndErrors

/-- A distributed binary hypothesis testing scheme `(f^{(n)}, g^{(n)})` for `n` source
observations and `m` channel uses over input/output alphabets `X` and `Y`. Decision `0` declares
null hypothesis `H = 0` and decision `1` declares alternative hypothesis `H = 1`. -/
@[ext]
structure DetectionScheme (U V X Y : Type*) (n m : ℕ) where
  /-- Sensor block encoder mapping `n` observations `U^n` to `m` channel inputs `X^m`. -/
  encode : (Fin n → U) → (Fin m → X)
  /-- Decision center binary test mapping side observations `V^n` and outputs `Y^m` to
  `{0, 1}`. -/
  decode : (Fin n → V) → (Fin m → Y) → Fin 2

private noncomputable def uvSplitEquiv (U V : Type*) (n : ℕ) :
    (Fin n → U × V) ≃ (Fin n → U) × (Fin n → V) where
  toFun w := (fun i ↦ (w i).1, fun i ↦ (w i).2)
  invFun uv := fun i ↦ (uv.1 i, uv.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Joint probability mass function of `((U^n, V^n), Y^m)` induced by source law `R : PMF (U × V)`,
memoryless channel `Γ : DiscreteChannel X Y`, and detection scheme `S`. -/
noncomputable def schemeJointPMF {U V X Y : Type*} (R : PMF (U × V)) (Γ : DiscreteChannel X Y)
    {n m : ℕ} (S : DetectionScheme U V X Y n m) :
    PMF (((Fin n → U) × (Fin n → V)) × (Fin m → Y)) :=
  channelJointPMF
    ((PMF.pi fun _ : Fin n ↦ R).map fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))
    fun uv ↦ dmcExtend m Γ (S.encode uv.1)

/-- Definitional unfolding of `schemeJointPMF`. -/
theorem schemeJointPMF_def {U V X Y : Type*} (R : PMF (U × V)) (Γ : DiscreteChannel X Y)
    {n m : ℕ} (S : DetectionScheme U V X Y n m) :
    schemeJointPMF R Γ S =
      channelJointPMF
        ((PMF.pi fun _ : Fin n ↦ R).map fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))
        fun uv ↦ dmcExtend m Γ (S.encode uv.1) := by rfl

/-- Pointwise evaluation of `schemeJointPMF R Γ S` at `((u, v), y)`. -/
@[simp, grind =]
theorem schemeJointPMF_apply {U V X Y : Type*} (R : PMF (U × V)) (Γ : DiscreteChannel X Y)
    {n m : ℕ} (S : DetectionScheme U V X Y n m) (u : Fin n → U) (v : Fin n → V)
    (y : Fin m → Y) :
    schemeJointPMF R Γ S ((u, v), y) =
      PMF.pi (fun _ : Fin n ↦ R) (fun i ↦ (u i, v i)) * dmcExtend m Γ (S.encode u) y := by
  classical
  rw [schemeJointPMF_def, channelJointPMF_apply, PMF.map_apply,
    tsum_eq_single (fun i ↦ (u i, v i))]
  · simp
  · intro w hw
    have hne : (fun i ↦ (w i).1, fun i ↦ (w i).2) ≠ (u, v) := fun heq ↦ hw <| by
      simpa [uvSplitEquiv] using congrArg (uvSplitEquiv U V n).symm heq
    simp [hne.symm]

/-- Probability that scheme `S` outputs decision `target : Fin 2` under source law `R` and DMC
`Γ`. -/
noncomputable def jointErrorProb {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (R : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ}
    (S : DetectionScheme U V X Y n m) (target : Fin 2) : ℝ :=
  ∑ u : Fin n → U, ∑ v : Fin n → V, ∑ y : Fin m → Y,
    if S.decode v y = target then
      (PMF.pi (fun _ : Fin n ↦ R) fun i ↦ (u i, v i)).toReal *
        (dmcExtend m Γ (S.encode u) y).toReal
    else 0

/-- Definitional expansion of `jointErrorProb`. -/
theorem jointErrorProb_def {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (R : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ}
    (S : DetectionScheme U V X Y n m) (target : Fin 2) :
    jointErrorProb R Γ S target =
      ∑ u : Fin n → U, ∑ v : Fin n → V, ∑ y : Fin m → Y,
        if S.decode v y = target then
          (PMF.pi (fun _ : Fin n ↦ R) fun i ↦ (u i, v i)).toReal *
            (dmcExtend m Γ (S.encode u) y).toReal
        else 0 := by rfl

/-- Type-I (false-alarm) error probability `Pr[g(V^n, Y^m) = 1 | H = 0]` of scheme `S`. -/
noncomputable def typeIError {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ}
    (S : DetectionScheme U V X Y n m) : ℝ :=
  jointErrorProb P Γ S 1

/-- Type-II (miss-detection) error probability `Pr[g(V^n, Y^m) = 0 | H = 1]` of scheme `S`. -/
noncomputable def typeIIError {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (Q : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ}
    (S : DetectionScheme U V X Y n m) : ℝ :=
  jointErrorProb Q Γ S 0

/-- Definitional unfolding of `typeIError`. -/
theorem typeIError_def {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ} (S : DetectionScheme U V X Y n m) :
    typeIError P Γ S = jointErrorProb P Γ S 1 := by rfl

/-- Definitional unfolding of `typeIIError`. -/
theorem typeIIError_def {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (Q : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ} (S : DetectionScheme U V X Y n m) :
    typeIIError Q Γ S = jointErrorProb Q Γ S 0 := by rfl

/-- Total mass identity for `jointErrorProb`: summing over both decisions yields `1`. -/
theorem jointErrorProb_zero_add_one {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (R : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ} (S : DetectionScheme U V X Y n m) :
    jointErrorProb R Γ S 0 + jointErrorProb R Γ S 1 = 1 := by
  simp only [jointErrorProb_def]
  have hsum : (∑ u : Fin n → U, ∑ v : Fin n → V, ∑ y : Fin m → Y,
      (PMF.pi (fun _ : Fin n ↦ R) fun i ↦ (u i, v i)).toReal *
        (dmcExtend m Γ (S.encode u) y).toReal) = 1 := by
    have hinner : ∀ u : Fin n → U, (∑ v : Fin n → V, ∑ y : Fin m → Y,
        (PMF.pi (fun _ : Fin n ↦ R) fun i ↦ (u i, v i)).toReal *
          (dmcExtend m Γ (S.encode u) y).toReal) =
        ∑ v : Fin n → V, (PMF.pi (fun _ : Fin n ↦ R) fun i ↦ (u i, v i)).toReal := fun u ↦ by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.mul_sum, (dmcExtend m Γ (S.encode u)).sum_toReal_eq_one, mul_one]
    simp_rw [hinner, ← Fintype.sum_prod_type', ← (uvSplitEquiv U V n).sum_comp]
    simpa [uvSplitEquiv] using (PMF.pi fun _ : Fin n ↦ R).sum_toReal_eq_one
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans hsum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hd : S.decode v y = S.decode v y := rfl
  generalize S.decode v y = d at hd ⊢
  fin_cases d <;> simp

/-- Nonnegativity of `jointErrorProb`. -/
theorem jointErrorProb_nonneg {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (R : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ} (S : DetectionScheme U V X Y n m)
    (target : Fin 2) : 0 ≤ jointErrorProb R Γ S target := by
  rw [jointErrorProb_def]
  exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun y _ ↦ by
    split_ifs <;> positivity

/-- Upper bound `jointErrorProb ≤ 1`. -/
theorem jointErrorProb_le_one {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (R : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ} (S : DetectionScheme U V X Y n m)
    (target : Fin 2) : jointErrorProb R Γ S target ≤ 1 := by
  fin_cases target <;>
    dsimp <;>
    linarith [jointErrorProb_zero_add_one R Γ S,
      jointErrorProb_nonneg R Γ S 0, jointErrorProb_nonneg R Γ S 1]

/-- Complement identity `1 - typeIError P Γ S = jointErrorProb P Γ S 0`. -/
@[simp, grind =]
theorem one_sub_typeIError {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ} (S : DetectionScheme U V X Y n m) :
    1 - typeIError P Γ S = jointErrorProb P Γ S 0 := by
  rw [typeIError_def]; linarith [jointErrorProb_zero_add_one P Γ S]

/-- Nonnegativity of `typeIError`. -/
theorem typeIError_nonneg {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ} (S : DetectionScheme U V X Y n m) :
    0 ≤ typeIError P Γ S := jointErrorProb_nonneg P Γ S 1

/-- Upper bound `typeIError ≤ 1`. -/
theorem typeIError_le_one {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ} (S : DetectionScheme U V X Y n m) :
    typeIError P Γ S ≤ 1 := jointErrorProb_le_one P Γ S 1

/-- Nonnegativity of `typeIIError`. -/
theorem typeIIError_nonneg {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (Q : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ} (S : DetectionScheme U V X Y n m) :
    0 ≤ typeIIError Q Γ S := jointErrorProb_nonneg Q Γ S 0

/-- Upper bound `typeIIError ≤ 1`. -/
theorem typeIIError_le_one {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (Q : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ} (S : DetectionScheme U V X Y n m) :
    typeIIError Q Γ S ≤ 1 := jointErrorProb_le_one Q Γ S 0

/-- Bridge between `jointErrorProb` and the real measure of the decision event under
`schemeJointPMF`. -/
theorem jointErrorProb_eq_measureReal {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (R : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ} (S : DetectionScheme U V X Y n m)
    (target : Fin 2) :
    jointErrorProb R Γ S target =
      (let _ : MeasurableSpace (((Fin n → U) × (Fin n → V)) × (Fin m → Y)) := ⊤
       (schemeJointPMF R Γ S).toMeasure.real {z | S.decode z.1.2 z.2 = target}) := by
  classical
  let _ : MeasurableSpace (((Fin n → U) × (Fin n → V)) × (Fin m → Y)) := ⊤
  rw [measureReal_def, PMF.toMeasure_apply_fintype]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [ENNReal.toReal_sum fun z _ ↦ by
    split_ifs <;> [exact (schemeJointPMF R Γ S).apply_ne_top z; exact ENNReal.zero_ne_top],
    Fintype.sum_prod_type, Fintype.sum_prod_type, jointErrorProb_def]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
    Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with h
  · rw [schemeJointPMF_apply, ENNReal.toReal_mul]
  · simp

end SchemesAndErrors

/-! ### 2. Totalization-guarded miss-detection rate and achievability predicate -/

section RateAndAchievability

/-- Extended-real block miss-detection rate `-(ENNReal.log (ENNReal.ofReal (β n))) / n` in `EReal`,
evaluating to `⊤` whenever `β n = 0` and `-Real.log (β n) / n` when `0 < β n ≤ 1`. -/
noncomputable def missDetRate (β : ℕ → ℝ) (n : ℕ) : EReal :=
  -(ENNReal.log (ENNReal.ofReal (β n))) / ((n : ℝ) : EReal)

/-- Definitional unfolding of `missDetRate`. -/
theorem missDetRate_def (β : ℕ → ℝ) (n : ℕ) :
    missDetRate β n = -(ENNReal.log (ENNReal.ofReal (β n))) / ((n : ℝ) : EReal) := by rfl

/-- Nonnegativity of `missDetRate β n` whenever `β n ≤ 1`. -/
theorem missDetRate_nonneg {β : ℕ → ℝ} {n : ℕ} (hβ : β n ≤ 1) :
    (0 : EReal) ≤ missDetRate β n := by
  have hle1 : ENNReal.ofReal (β n) ≤ 1 := ENNReal.ofReal_le_one.mpr hβ
  have hlog : ENNReal.log (ENNReal.ofReal (β n)) ≤ 0 := ENNReal.log_le_zero_iff.mpr hle1
  have hneg : (0 : EReal) ≤ -ENNReal.log (ENNReal.ofReal (β n)) := by
    simpa only [neg_zero] using EReal.neg_le_neg_iff.mpr hlog
  exact EReal.div_nonneg hneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg n))

/-- An error-probability sequence `(α, β)` achieves Type-I level `ε` and Type-II exponent
`θ : ℝ≥0∞` when `limsup α ≤ ε` and `(θ : EReal) ≤ liminf (missDetRate β)`. -/
def IsRateAchieved (α β : ℕ → ℝ) (ε : ℝ) (θ : ℝ≥0∞) : Prop :=
  Filter.limsup α Filter.atTop ≤ ε ∧ (θ : EReal) ≤ Filter.liminf (missDetRate β) Filter.atTop

/-- Definitional unfolding of `IsRateAchieved`. -/
theorem isRateAchieved_def (α β : ℕ → ℝ) (ε : ℝ) (θ : ℝ≥0∞) :
    IsRateAchieved α β ε θ =
      (Filter.limsup α Filter.atTop ≤ ε ∧
        (θ : EReal) ≤ Filter.liminf (missDetRate β) Filter.atTop) := by rfl

/-- Monotonicity of `IsRateAchieved` in the miss-detection exponent `θ`. -/
theorem IsRateAchieved.mono_exponent {α β : ℕ → ℝ} {ε : ℝ} {θ₁ θ₂ : ℝ≥0∞}
    (hle : θ₁ ≤ θ₂) (h : IsRateAchieved α β ε θ₂) : IsRateAchieved α β ε θ₁ :=
  ⟨h.1, (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle).trans h.2⟩

/-- Monotonicity of `IsRateAchieved` in the Type-I level `ε`. -/
theorem IsRateAchieved.mono_level {α β : ℕ → ℝ} {ε₁ ε₂ : ℝ} {θ : ℝ≥0∞}
    (hle : ε₁ ≤ ε₂) (h : IsRateAchieved α β ε₁ θ) : IsRateAchieved α β ε₂ θ :=
  ⟨h.1.trans hle, h.2⟩

/-- Characterization of `IsRateAchieved` by eventual exponential decay `β n ≤ exp (-n * θ')` for
every real `θ'` with `ENNReal.ofReal θ' < θ`, whenever `0 ≤ β n ≤ 1` for all `n`. -/
theorem isRateAchieved_iff {α β : ℕ → ℝ} {ε : ℝ} {θ : ℝ≥0∞}
    (hβ0 : ∀ n, 0 ≤ β n) (hβ1 : ∀ n, β n ≤ 1) :
    IsRateAchieved α β ε θ ↔
      Filter.limsup α Filter.atTop ≤ ε ∧
        ∀ θ' : ℝ, ENNReal.ofReal θ' < θ →
          ∀ᶠ n in Filter.atTop, β n ≤ Real.exp (-(n : ℝ) * θ') := by
  refine and_congr_right fun _ ↦ ⟨fun hlim θ' hθ' ↦ ?_, fun hexp ↦ ?_⟩
  · have hlt_ereal : (ENNReal.ofReal θ' : EReal) < Filter.liminf (missDetRate β) Filter.atTop :=
      (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hθ').trans_le hlim
    have hev := (eventually_lt_of_lt_liminf hlt_ereal).and (eventually_ge_atTop 1)
    refine hev.mono fun n ⟨hn_lt, hn1⟩ ↦ ?_
    by_cases hbn : β n = 0
    · rw [hbn]; exact (Real.exp_pos _).le
    · have hbn_pos : 0 < β n := lt_of_le_of_ne (hβ0 n) (Ne.symm hbn)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hrate : missDetRate β n = ((-Real.log (β n) / (n : ℝ) : ℝ) : EReal) := by
        rw [missDetRate_def, ENNReal.log_ofReal_of_pos hbn_pos, ← EReal.coe_neg, ← EReal.coe_div]
      have hθ'_le : (θ' : EReal) ≤ (ENNReal.ofReal θ' : EReal) := by
        rw [EReal.coe_ennreal_ofReal]
        exact EReal.coe_le_coe_iff.mpr (le_max_left _ _)
      have hlt_real : θ' < -Real.log (β n) / (n : ℝ) :=
        EReal.coe_lt_coe_iff.mp (hθ'_le.trans_lt (hrate ▸ hn_lt))
      have hmul := (lt_div_iff₀ hn_pos).mp hlt_real
      exact le_of_lt ((Real.exp_log hbn_pos).symm.trans_lt
        (Real.exp_lt_exp.mpr (show Real.log (β n) < -(n : ℝ) * θ' by linarith)))
  · by_contra hnot
    push Not at hnot
    set L := Filter.liminf (missDetRate β) Filter.atTop
    have hL_nn : (0 : EReal) ≤ L :=
      (Filter.liminf_const (0 : EReal)).symm.trans_le
        (Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ missDetRate_nonneg (hβ1 n)))
    have hL_lt_top : L < ⊤ := hnot.trans_le le_top
    obtain ⟨L_r, hLr_eq⟩ : ∃ r : ℝ, L = (r : EReal) := by
      cases hL : L with
      | bot => exact False.elim (not_lt_of_ge (hL ▸ hL_nn) (EReal.bot_lt_coe 0))
      | top => exact False.elim (lt_irrefl (⊤ : EReal) (hL ▸ hL_lt_top))
      | coe r => exact ⟨r, rfl⟩
    have hLr_nn : 0 ≤ L_r := EReal.coe_le_coe_iff.mp (hLr_eq ▸ hL_nn)
    have hLr_enn : ENNReal.ofReal L_r < θ := by
      refine EReal.coe_ennreal_lt_coe_ennreal_iff.mp ?_
      rw [EReal.coe_ennreal_ofReal, max_eq_left hLr_nn, ← hLr_eq]
      exact hnot
    obtain ⟨θ', hLr_lt_θ', hθ'_lt⟩ : ∃ θ' : ℝ, L_r < θ' ∧ ENNReal.ofReal θ' < θ := by
      by_cases hθ_top : θ = ⊤
      · exact ⟨L_r + 1, by linarith, hθ_top ▸ ENNReal.ofReal_lt_top⟩
      · have hθ_pos : 0 < θ.toReal := ENNReal.toReal_pos (zero_le.trans_lt hLr_enn).ne' hθ_top
        have hθ_eq : ENNReal.ofReal θ.toReal = θ := ENNReal.ofReal_toReal hθ_top
        have hlt_real : L_r < θ.toReal := by
          have h1 : ENNReal.ofReal L_r < ENNReal.ofReal θ.toReal := by rwa [hθ_eq]
          exact (ENNReal.ofReal_lt_ofReal_iff hθ_pos).mp h1
        refine ⟨(L_r + θ.toReal) / 2, by linarith, ?_⟩
        conv_rhs => rw [← hθ_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hθ_pos).mpr (by linarith)
    have hev : ∀ᶠ n in Filter.atTop, (θ' : EReal) ≤ missDetRate β n := by
      filter_upwards [hexp θ' hθ'_lt, eventually_ge_atTop 1] with n hn_exp hn1
      by_cases hbn : β n = 0
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        rw [missDetRate_def, hbn, ENNReal.ofReal_zero, ENNReal.log_zero, EReal.neg_bot]
        exact (EReal.le_div_iff_mul_le (EReal.coe_pos.mpr hn_pos) (EReal.coe_ne_top _)).mpr le_top
      · have hbn_pos : 0 < β n := lt_of_le_of_ne (hβ0 n) (Ne.symm hbn)
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hlog : Real.log (β n) ≤ -(n : ℝ) * θ' :=
          (Real.log_le_iff_le_exp hbn_pos).mpr hn_exp
        have hdiv : θ' ≤ -Real.log (β n) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
        rw [missDetRate_def, ENNReal.log_ofReal_of_pos hbn_pos, ← EReal.coe_neg, ← EReal.coe_div]
        exact EReal.coe_le_coe_iff.mpr hdiv
    have hθ'_le_L : (θ' : EReal) ≤ L :=
      (Filter.liminf_const (θ' : EReal)).symm.trans_le (Filter.liminf_le_liminf hev)
    rw [hLr_eq, EReal.coe_le_coe_iff] at hθ'_le_L
    linarith

end RateAndAchievability

/-! ### 3. Operational setups and Stein exponents -/

section OperationalSetups

/-- A blocklength sequence `k : ℕ → ℕ` grows sublinearly in `n` when `k n → ∞` and
`k n / n → 0` as `n → ∞`. -/
def IsSublinearSeq (k : ℕ → ℕ) : Prop :=
  Filter.Tendsto k Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) Filter.atTop (𝓝 0)

/-- Definitional unfolding of `IsSublinearSeq`. -/
theorem isSublinearSeq_def (k : ℕ → ℕ) :
    IsSublinearSeq k =
      (Filter.Tendsto k Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) Filter.atTop (𝓝 0)) := by rfl

/-- Achievability of miss-detection exponent `θ > 0` at Type-I level `ε` using `k n` channel
uses at blocklength `n`. -/
def IsSublinAchievable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (k : ℕ → ℕ) (ε : ℝ) (θ : ℝ≥0∞) : Prop :=
  0 < θ ∧ ∃ S : ∀ n : ℕ, DetectionScheme U V X Y n (k n),
    IsRateAchieved (fun n ↦ typeIError P Γ (S n)) (fun n ↦ typeIIError Q Γ (S n)) ε θ

/-- Definitional unfolding of `IsSublinAchievable`. -/
theorem isSublinAchievable_def {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (k : ℕ → ℕ) (ε : ℝ) (θ : ℝ≥0∞) :
    IsSublinAchievable P Q Γ k ε θ =
      (0 < θ ∧ ∃ S : ∀ n : ℕ, DetectionScheme U V X Y n (k n),
        IsRateAchieved (fun n ↦ typeIError P Γ (S n)) (fun n ↦ typeIIError Q Γ (S n)) ε θ) := by
  rfl

/-- Optimal Stein exponent under `k n` channel uses at Type-I level `ε`. -/
noncomputable def steinExponentSublin {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (k : ℕ → ℕ) (ε : ℝ) : ℝ≥0∞ :=
  sSup {θ : ℝ≥0∞ | IsSublinAchievable P Q Γ k ε θ}

/-- Definitional unfolding of `steinExponentSublin`. -/
theorem steinExponentSublin_def {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (k : ℕ → ℕ) (ε : ℝ) :
    steinExponentSublin P Q Γ k ε = sSup {θ : ℝ≥0∞ | IsSublinAchievable P Q Γ k ε θ} := by rfl

/-- A nonnegative input cost function `c : X → ℝ` has `0` as its unique zero-cost symbol. -/
def IsZeroCostFn {X : Type*} [Zero X] (c : X → ℝ) : Prop :=
  (∀ x : X, 0 ≤ c x) ∧ (∀ x : X, c x = 0 ↔ x = 0)

/-- Definitional unfolding of `IsZeroCostFn`. -/
theorem isZeroCostFn_def {X : Type*} [Zero X] (c : X → ℝ) :
    IsZeroCostFn c = ((∀ x : X, 0 ≤ c x) ∧ (∀ x : X, c x = 0 ↔ x = 0)) := by rfl

/-- A block-cost sequence `C : ℕ → ℝ` is nonnegative, diverges to `∞`, and grows sublinearly
(`C n / n → 0`). -/
def IsSublinearCostSeq (C : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ C n) ∧ Filter.Tendsto C Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n : ℕ ↦ C n / n) Filter.atTop (𝓝 0)

/-- Definitional unfolding of `IsSublinearCostSeq`. -/
theorem isSublinearCostSeq_def (C : ℕ → ℝ) :
    IsSublinearCostSeq C =
      ((∀ n : ℕ, 0 ≤ C n) ∧ Filter.Tendsto C Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n : ℕ ↦ C n / n) Filter.atTop (𝓝 0)) := by rfl

/-- Total block cost `∑ i, c (x i)` of a channel input sequence `x : Fin n → X`. -/
noncomputable def blockCost {X : Type*} (c : X → ℝ) {n : ℕ} (x : Fin n → X) : ℝ :=
  ∑ i : Fin n, c (x i)

/-- Definitional unfolding of `blockCost`. -/
theorem blockCost_def {X : Type*} (c : X → ℝ) {n : ℕ} (x : Fin n → X) :
    blockCost c x = ∑ i : Fin n, c (x i) := by rfl

/-- Almost-sure block-cost constraint under source distributions `P` and `Q`: every source tuple
`u` occurring with positive probability under either `P_U^n` or `Q_U^n` has `blockCost c (f u) ≤ C`.
-/
def SatisfiesASCost {U V X : Type*} (P Q : PMF (U × V)) (c : X → ℝ) {n : ℕ} (C : ℝ)
    (encode : (Fin n → U) → (Fin n → X)) : Prop :=
  ∀ u : Fin n → U,
    (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u ≠ 0 ∨
      PMF.pi (fun _ : Fin n ↦ Q.map Prod.fst) u ≠ 0) →
      blockCost c (encode u) ≤ C

/-- Definitional unfolding of `SatisfiesASCost`. -/
theorem satisfiesASCost_def {U V X : Type*} (P Q : PMF (U × V)) (c : X → ℝ) {n : ℕ} (C : ℝ)
    (encode : (Fin n → U) → (Fin n → X)) :
    SatisfiesASCost P Q c C encode =
      (∀ u : Fin n → U,
        (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u ≠ 0 ∨
          PMF.pi (fun _ : Fin n ↦ Q.map Prod.fst) u ≠ 0) →
          blockCost c (encode u) ≤ C) := by rfl

/-- Expected block cost `E_{U^n ~ R_U^n}[∑ i, c (f(U^n)_i)]` under source law `R`. -/
noncomputable def expectedCost {U V X : Type*} [Fintype U] (R : PMF (U × V)) (c : X → ℝ) {n : ℕ}
    (encode : (Fin n → U) → (Fin n → X)) : ℝ :=
  ∑ u : Fin n → U,
    (PMF.pi (fun _ : Fin n ↦ R.map Prod.fst) u).toReal * blockCost c (encode u)

/-- Definitional unfolding of `expectedCost`. -/
theorem expectedCost_def {U V X : Type*} [Fintype U] (R : PMF (U × V)) (c : X → ℝ) {n : ℕ}
    (encode : (Fin n → U) → (Fin n → X)) :
    expectedCost R c encode =
      ∑ u : Fin n → U,
        (PMF.pi (fun _ : Fin n ↦ R.map Prod.fst) u).toReal * blockCost c (encode u) := by rfl

/-- Almost-sure cost bound implies expected cost bound under both `P` and `Q`. -/
theorem expectedCost_le_of_satisfiesASCost {U V X : Type*} [Fintype U]
    (P Q : PMF (U × V)) {c : X → ℝ} {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {encode : (Fin n → U) → (Fin n → X)} (hAS : SatisfiesASCost P Q c C encode) :
    expectedCost P c encode ≤ C ∧ expectedCost Q c encode ≤ C := by
  have hbound (R : PMF (U × V))
      (hR : ∀ u, PMF.pi (fun _ : Fin n ↦ R.map Prod.fst) u ≠ 0 → blockCost c (encode u) ≤ C) :
      expectedCost R c encode ≤ C := by
    rw [expectedCost_def]
    calc
      ∑ u : Fin n → U,
          (PMF.pi (fun _ : Fin n ↦ R.map Prod.fst) u).toReal * blockCost c (encode u)
        ≤ ∑ u : Fin n → U, (PMF.pi (fun _ : Fin n ↦ R.map Prod.fst) u).toReal * C := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          by_cases hu : PMF.pi (fun _ : Fin n ↦ R.map Prod.fst) u = 0
          · rw [hu, ENNReal.toReal_zero, zero_mul]
            exact by positivity
          · exact mul_le_mul_of_nonneg_left (hR u hu) ENNReal.toReal_nonneg
      _ = C := by
          rw [← Finset.sum_mul, (PMF.pi (fun _ : Fin n ↦ R.map Prod.fst)).sum_toReal_eq_one,
            one_mul]
  exact ⟨hbound P fun u hu ↦ hAS u (Or.inl hu), hbound Q fun u hu ↦ hAS u (Or.inr hu)⟩

/-- Achievability under almost-sure sublinear block-cost constraint `C n`. -/
def IsStrCostAchievable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (c : X → ℝ) (C : ℕ → ℝ) (ε : ℝ)
    (θ : ℝ≥0∞) : Prop :=
  0 < θ ∧ ∃ S : ∀ n : ℕ, DetectionScheme U V X Y n n,
    (∀ n : ℕ, SatisfiesASCost P Q c (C n) (S n).encode) ∧
    IsRateAchieved (fun n ↦ typeIError P Γ (S n)) (fun n ↦ typeIIError Q Γ (S n)) ε θ

/-- Definitional unfolding of `IsStrCostAchievable`. -/
theorem isStrCostAchievable_def {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (c : X → ℝ) (C : ℕ → ℝ) (ε : ℝ)
    (θ : ℝ≥0∞) :
    IsStrCostAchievable P Q Γ c C ε θ =
      (0 < θ ∧ ∃ S : ∀ n : ℕ, DetectionScheme U V X Y n n,
        (∀ n : ℕ, SatisfiesASCost P Q c (C n) (S n).encode) ∧
        IsRateAchieved (fun n ↦ typeIError P Γ (S n)) (fun n ↦ typeIIError Q Γ (S n)) ε θ) := by
  rfl

/-- Optimal Stein exponent under almost-sure sublinear block-cost constraints `{C n}`. -/
noncomputable def steinExponentStrCost {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (c : X → ℝ) (C : ℕ → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  sSup {θ : ℝ≥0∞ | IsStrCostAchievable P Q Γ c C ε θ}

/-- Definitional unfolding of `steinExponentStrCost`. -/
theorem steinExponentStrCost_def {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (c : X → ℝ) (C : ℕ → ℝ) (ε : ℝ) :
    steinExponentStrCost P Q Γ c C ε =
      sSup {θ : ℝ≥0∞ | IsStrCostAchievable P Q Γ c C ε θ} := by rfl

/-- Achievability under expected sublinear cost constraint imposed only under hypothesis `H = 0`.
-/
def IsExpCostH0Achievable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (c : X → ℝ) (C : ℕ → ℝ) (ε : ℝ)
    (θ : ℝ≥0∞) : Prop :=
  0 < θ ∧ ∃ S : ∀ n : ℕ, DetectionScheme U V X Y n n,
    (∀ n : ℕ, expectedCost P c (S n).encode ≤ C n) ∧
    IsRateAchieved (fun n ↦ typeIError P Γ (S n)) (fun n ↦ typeIIError Q Γ (S n)) ε θ

/-- Definitional unfolding of `IsExpCostH0Achievable`. -/
theorem isExpCostH0Achievable_def {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (c : X → ℝ) (C : ℕ → ℝ) (ε : ℝ)
    (θ : ℝ≥0∞) :
    IsExpCostH0Achievable P Q Γ c C ε θ =
      (0 < θ ∧ ∃ S : ∀ n : ℕ, DetectionScheme U V X Y n n,
        (∀ n : ℕ, expectedCost P c (S n).encode ≤ C n) ∧
        IsRateAchieved (fun n ↦ typeIError P Γ (S n)) (fun n ↦ typeIIError Q Γ (S n)) ε θ) := by
  rfl

/-- Optimal Stein exponent under expected cost constraint imposed only under `H = 0`. -/
noncomputable def steinExponentExpCostH0 {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (c : X → ℝ) (C : ℕ → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  sSup {θ : ℝ≥0∞ | IsExpCostH0Achievable P Q Γ c C ε θ}

/-- Definitional unfolding of `steinExponentExpCostH0`. -/
theorem steinExponentExpCostH0_def {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (c : X → ℝ) (C : ℕ → ℝ) (ε : ℝ) :
    steinExponentExpCostH0 P Q Γ c C ε =
      sSup {θ : ℝ≥0∞ | IsExpCostH0Achievable P Q Γ c C ε θ} := by rfl

/-- Achievability under expected sublinear cost constraints imposed under both hypotheses `H = 0`
and `H = 1`. -/
def IsExpCostBothAchievable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (c : X → ℝ) (C : ℕ → ℝ) (ε : ℝ)
    (θ : ℝ≥0∞) : Prop :=
  0 < θ ∧ ∃ S : ∀ n : ℕ, DetectionScheme U V X Y n n,
    (∀ n : ℕ, expectedCost P c (S n).encode ≤ C n) ∧
    (∀ n : ℕ, expectedCost Q c (S n).encode ≤ C n) ∧
    IsRateAchieved (fun n ↦ typeIError P Γ (S n)) (fun n ↦ typeIIError Q Γ (S n)) ε θ

/-- Definitional unfolding of `IsExpCostBothAchievable`. -/
theorem isExpCostBothAchievable_def {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (c : X → ℝ) (C : ℕ → ℝ) (ε : ℝ)
    (θ : ℝ≥0∞) :
    IsExpCostBothAchievable P Q Γ c C ε θ =
      (0 < θ ∧ ∃ S : ∀ n : ℕ, DetectionScheme U V X Y n n,
        (∀ n : ℕ, expectedCost P c (S n).encode ≤ C n) ∧
        (∀ n : ℕ, expectedCost Q c (S n).encode ≤ C n) ∧
        IsRateAchieved (fun n ↦ typeIError P Γ (S n)) (fun n ↦ typeIIError Q Γ (S n)) ε θ) := by
  rfl

/-- Optimal Stein exponent under expected cost constraints imposed under both `H = 0` and `H = 1`.
-/
noncomputable def steinExponentExpCostBoth {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (c : X → ℝ) (C : ℕ → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  sSup {θ : ℝ≥0∞ | IsExpCostBothAchievable P Q Γ c C ε θ}

/-- Definitional unfolding of `steinExponentExpCostBoth`. -/
theorem steinExponentExpCostBoth_def {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (c : X → ℝ) (C : ℕ → ℝ) (ε : ℝ) :
    steinExponentExpCostBoth P Q Γ c C ε =
      sSup {θ : ℝ≥0∞ | IsExpCostBothAchievable P Q Γ c C ε θ} := by rfl

/-- Monotonicity: almost-sure cost achievability implies expected-cost achievability under both
hypotheses whenever `0 ≤ C n`. -/
theorem isExpCostBothAchievable_of_isStrCostAchievable {U V X Y : Type*} [Fintype U] [Fintype V]
    [Fintype Y] {P Q : PMF (U × V)} {Γ : DiscreteChannel X Y} {c : X → ℝ} {C : ℕ → ℝ}
    (hC : ∀ n, 0 ≤ C n) {ε : ℝ} {θ : ℝ≥0∞} (h : IsStrCostAchievable P Q Γ c C ε θ) :
    IsExpCostBothAchievable P Q Γ c C ε θ := by
  obtain ⟨hθ, S, hAS, hrate⟩ := h
  exact ⟨hθ, S, fun n ↦ (expectedCost_le_of_satisfiesASCost P Q (hC n) (hAS n)).1,
    fun n ↦ (expectedCost_le_of_satisfiesASCost P Q (hC n) (hAS n)).2, hrate⟩

/-- Monotonicity: expected-cost achievability under both hypotheses implies expected-cost
achievability under `H = 0` alone. -/
theorem isExpCostH0Achievable_of_isExpCostBothAchievable {U V X Y : Type*} [Fintype U] [Fintype V]
    [Fintype Y] {P Q : PMF (U × V)} {Γ : DiscreteChannel X Y} {c : X → ℝ} {C : ℕ → ℝ} {ε : ℝ}
    {θ : ℝ≥0∞} (h : IsExpCostBothAchievable P Q Γ c C ε θ) :
    IsExpCostH0Achievable P Q Γ c C ε θ :=
  ⟨h.1, let ⟨S, hP, _, hrate⟩ := h.2; ⟨S, hP, hrate⟩⟩

/-- Hierarchy of Stein exponents: `θ*_{str-cost} ≤ θ*_{Exp-cost, both} ≤ θ*_{Exp-cost, H=0}`
whenever `0 ≤ C n`. -/
theorem steinExponentStrCost_le_steinExponentExpCostBoth {U V X Y : Type*} [Fintype U]
    [Fintype V] [Fintype Y] (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (c : X → ℝ)
    {C : ℕ → ℝ} (hC : ∀ n, 0 ≤ C n) (ε : ℝ) :
    steinExponentStrCost P Q Γ c C ε ≤ steinExponentExpCostBoth P Q Γ c C ε :=
  sSup_le_sSup fun _ ↦ isExpCostBothAchievable_of_isStrCostAchievable hC

/-- Ordering `θ*_{Exp-cost, both} ≤ θ*_{Exp-cost, H=0}`. -/
theorem steinExponentExpCostBoth_le_steinExponentExpCostH0 {U V X Y : Type*} [Fintype U]
    [Fintype V] [Fintype Y] (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) (c : X → ℝ)
    (C : ℕ → ℝ) (ε : ℝ) :
    steinExponentExpCostBoth P Q Γ c C ε ≤ steinExponentExpCostH0 P Q Γ c C ε :=
  sSup_le_sSup fun _ ↦ isExpCostH0Achievable_of_isExpCostBothAchievable

end OperationalSetups

/-! ### 4. Channel connectivity dichotomy and single-letter exponents `E₁`, `E₂`, `E₃` -/

section ExponentsAndConnectivity

/-- A discrete memoryless channel `Γ : DiscreteChannel X Y` is partially connected (equivalently,
admits a zero-error input pair for a single output symbol) if there exist inputs `x₀, x₁ : X` and
an output `yStar : Y` with `0 < Γ x₀ yStar` and `Γ x₁ yStar = 0`. -/
def HasZeroErrorInputPair {X Y : Type*} (Γ : DiscreteChannel X Y) : Prop :=
  ∃ x₀ x₁ : X, ∃ yStar : Y, 0 < Γ x₀ yStar ∧ Γ x₁ yStar = 0

/-- Definitional unfolding of `HasZeroErrorInputPair`. -/
theorem hasZeroErrorInputPair_def {X Y : Type*} (Γ : DiscreteChannel X Y) :
    HasZeroErrorInputPair Γ = (∃ x₀ x₁ : X, ∃ yStar : Y, 0 < Γ x₀ yStar ∧ Γ x₁ yStar = 0) := by
  rfl

/-- Characterization of the complement `¬ HasZeroErrorInputPair Γ`: every output symbol `y : Y` is
either reachable with positive probability from every input, or unreachable from every input. -/
theorem not_hasZeroErrorInputPair_iff {X Y : Type*} (Γ : DiscreteChannel X Y) :
    ¬ HasZeroErrorInputPair Γ ↔
      ∀ y : Y, (∀ x : X, 0 < Γ x y) ∨ (∀ x : X, Γ x y = 0) := by
  refine ⟨fun hnot y ↦ ?_, fun hall ⟨x₀, x₁, y, hpos, hzero⟩ ↦ ?_⟩
  · by_cases hex : ∃ x₀ : X, 0 < Γ x₀ y
    · obtain ⟨x₀, hx₀⟩ := hex
      refine Or.inl fun x₁ ↦ lt_of_le_of_ne bot_le fun h0 ↦
        hnot ⟨x₀, x₁, y, hx₀, h0.symm⟩
    · push Not at hex
      exact Or.inr fun x ↦ le_antisymm (hex x) bot_le
  · rcases hall y with hpos_all | hzero_all
    · exact (hpos_all x₁).ne' hzero
    · exact hpos.ne' (hzero_all x₀)

/-- Single-letter exponent `E₁ = inf { D(μ_{UV} ‖ Q_{UV}) : μ_U = P_U, μ_V = P_V }` in
`ℝ≥0∞`. -/
noncomputable def exponentE1 {U V : Type*} (P Q : PMF (U × V)) : ℝ≥0∞ :=
  let _ : MeasurableSpace (U × V) := ⊤
  sInf {d : ℝ≥0∞ | ∃ μ : PMF (U × V),
    μ.map Prod.fst = P.map Prod.fst ∧ μ.map Prod.snd = P.map Prod.snd ∧
      d = InformationTheory.klDiv μ.toMeasure Q.toMeasure}

/-- Definitional unfolding of `exponentE1`. -/
theorem exponentE1_def {U V : Type*} (P Q : PMF (U × V)) :
    exponentE1 P Q =
      (let _ : MeasurableSpace (U × V) := ⊤
       sInf {d : ℝ≥0∞ | ∃ μ : PMF (U × V),
         μ.map Prod.fst = P.map Prod.fst ∧ μ.map Prod.snd = P.map Prod.snd ∧
           d = InformationTheory.klDiv μ.toMeasure Q.toMeasure}) := by rfl

/-- Single-letter exponent
`E₂ = D(P_V ‖ Q_V) + max_{x̂ ≠ 0} D(Γ(·|0) ‖ Γ(·|x̂))` in `ℝ≥0∞`. -/
noncomputable def exponentE2 {U V X Y : Type*} [Zero X] [Fintype X] [DecidableEq X]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) : ℝ≥0∞ :=
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSpace Y := ⊤
  InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure +
    (Finset.univ.erase (0 : X)).sup fun xHat ↦
      InformationTheory.klDiv (Γ 0).toMeasure (Γ xHat).toMeasure

/-- Definitional unfolding of `exponentE2`. -/
theorem exponentE2_def {U V X Y : Type*} [Zero X] [Fintype X] [DecidableEq X]
    (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) :
    exponentE2 P Q Γ =
      (let _ : MeasurableSpace V := ⊤
       let _ : MeasurableSpace Y := ⊤
       InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure +
         (Finset.univ.erase (0 : X)).sup fun xHat ↦
           InformationTheory.klDiv (Γ 0).toMeasure (Γ xHat).toMeasure) := by rfl

/-- Single-letter exponent `E₃ = inf { D(μ_{UV} ‖ Q_{UV}) : μ_U = Q_U, μ_V = P_V }` in
`ℝ≥0∞`. -/
noncomputable def exponentE3 {U V : Type*} (P Q : PMF (U × V)) : ℝ≥0∞ :=
  let _ : MeasurableSpace (U × V) := ⊤
  sInf {d : ℝ≥0∞ | ∃ μ : PMF (U × V),
    μ.map Prod.fst = Q.map Prod.fst ∧ μ.map Prod.snd = P.map Prod.snd ∧
      d = InformationTheory.klDiv μ.toMeasure Q.toMeasure}

/-- Definitional unfolding of `exponentE3`. -/
theorem exponentE3_def {U V : Type*} (P Q : PMF (U × V)) :
    exponentE3 P Q =
      (let _ : MeasurableSpace (U × V) := ⊤
       sInf {d : ℝ≥0∞ | ∃ μ : PMF (U × V),
         μ.map Prod.fst = Q.map Prod.fst ∧ μ.map Prod.snd = P.map Prod.snd ∧
           d = InformationTheory.klDiv μ.toMeasure Q.toMeasure}) := by rfl

/-- Equivalence between `⊤`-measurable `klDiv` on PMFs and any `MeasurableSingletonClass`
instance on countable types. -/
theorem klDiv_pmf_top_eq {α : Type*} [Countable α] [inst : MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) :
    (let _ : MeasurableSpace α := ⊤
     InformationTheory.klDiv p.toMeasure q.toMeasure) =
      InformationTheory.klDiv p.toMeasure q.toMeasure := by
  have htop : inst = ⊤ :=
    MeasurableSpace.ext fun s ↦ iff_of_true (Set.to_countable s).measurableSet trivial
  subst htop
  rfl

/-- Exact finite-sum formula for `InformationTheory.klDiv` of finite PMFs whenever
`p.support ⊆ q.support`, along with nonnegativity of `discreteKLDiv`. -/
theorem klDiv_pmf_eq_ofReal_discreteKLDiv_of_support {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} (hsub : p.support ⊆ q.support) :
    InformationTheory.klDiv p.toMeasure q.toMeasure =
      ENNReal.ofReal (discreteKLDiv p.toProbDist q.toProbDist) ∧
    0 ≤ discreteKLDiv p.toProbDist q.toProbDist := by
  classical
  have hzero : ∀ a : α, q a = 0 → p a = 0 := fun a hqa ↦ by
    by_contra hpne
    have hmem : a ∈ q.support := hsub (by rwa [PMF.mem_support_iff])
    rw [PMF.mem_support_iff] at hmem
    exact hmem hqa
  have hq0 : ∀ a : α, q.toProbDist a = 0 → p.toProbDist a = 0 := fun a ha ↦ by
    have hqa : q a = 0 :=
      ((ENNReal.toReal_eq_zero_iff (q a)).mp
        (by simpa [PMF.toProbDist_apply] using ha)).resolve_right (q.apply_ne_top a)
    simp [PMF.toProbDist_apply, hzero a hqa]
  have hnonneg : 0 ≤ discreteKLDiv p.toProbDist q.toProbDist :=
    discreteKLDiv_nonneg (fun a ↦ p.toProbDist_nonneg a) (fun a ↦ q.toProbDist_nonneg a)
      p.sum_toReal_eq_one q.sum_toReal_eq_one hq0
  have hac : p.toMeasure ≪ q.toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hqa : q.toMeasure {a} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp ha)) hs
    rw [PMF.toMeasure_apply_singleton q a (measurableSet_singleton a)] at hqa
    rw [PMF.toMeasure_apply_singleton p a (measurableSet_singleton a), hzero a hqa]
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr p.toMeasure q.toMeasure) (μ := p.toMeasure) Integrable.of_finite]
  refine ⟨?_, hnonneg⟩
  congr 1
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  rw [discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [smul_eq_mul]
  by_cases hqa : q a = 0
  · simp [PMF.toMeasure_apply_singleton p a (measurableSet_singleton a),
      hzero a hqa, PMF.toProbDist_apply]
  · have hq_meas : q.toMeasure {a} ≠ 0 := by
      rwa [PMF.toMeasure_apply_singleton q a (measurableSet_singleton a)]
    have hq_top : q.toMeasure {a} ≠ ∞ := measure_ne_top q.toMeasure _
    rw [Measure.llr_eq_log_real_div_real_singleton p.toMeasure q.toMeasure a hq_meas hq_top,
      Measure.real_def, Measure.real_def,
      PMF.toMeasure_apply_singleton p a (measurableSet_singleton a),
      PMF.toMeasure_apply_singleton q a (measurableSet_singleton a),
      PMF.toProbDist_apply, PMF.toProbDist_apply]

/-- Exact finite-sum formula for `InformationTheory.klDiv` of finite PMFs when `q` has full
support. -/
theorem klDiv_pmf_eq_ofReal_discreteKLDiv {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) (hq : ∀ a : α, 0 < q a) :
    InformationTheory.klDiv p.toMeasure q.toMeasure =
      ENNReal.ofReal (discreteKLDiv p.toProbDist q.toProbDist) ∧
    0 ≤ discreteKLDiv p.toProbDist q.toProbDist :=
  klDiv_pmf_eq_ofReal_discreteKLDiv_of_support fun a _ ↦ (hq a).ne'

/-- Divergence of finite PMFs equals `⊤` if and only if support inclusion fails. -/
theorem klDiv_pmf_eq_top_iff_not_support_subset {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) :
    InformationTheory.klDiv p.toMeasure q.toMeasure = ⊤ ↔ ¬ p.support ⊆ q.support := by
  have _ := Fintype.ofFinite α
  constructor
  · intro htop hsub
    have hfin := (klDiv_pmf_eq_ofReal_discreteKLDiv_of_support hsub).1
    rw [htop] at hfin
    exact ENNReal.top_ne_ofReal hfin
  · intro hnsub
    rw [Set.not_subset] at hnsub
    obtain ⟨a, hpa, hqa⟩ := hnsub
    rw [PMF.mem_support_iff] at hpa hqa
    push Not at hqa
    have hnac : ¬ p.toMeasure ≪ q.toMeasure := fun hac ↦ by
      have hq0 : q.toMeasure {a} = 0 := by
        rw [PMF.toMeasure_apply_singleton q a (measurableSet_singleton a), hqa]
      have hp0 := hac hq0
      rw [PMF.toMeasure_apply_singleton p a (measurableSet_singleton a)] at hp0
      exact hpa hp0
    exact klDiv_of_not_ac hnac

/-- Finiteness of `InformationTheory.klDiv` under support inclusion. -/
theorem klDiv_pmf_ne_top_of_support {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} (hsub : p.support ⊆ q.support) :
    InformationTheory.klDiv p.toMeasure q.toMeasure ≠ ⊤ := by
  have _ := Fintype.ofFinite α
  rw [(klDiv_pmf_eq_ofReal_discreteKLDiv_of_support hsub).1]
  exact ENNReal.ofReal_ne_top

/-- Finiteness of `InformationTheory.klDiv` when `q` has full support. -/
theorem klDiv_pmf_ne_top {α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p q : PMF α) (hq : ∀ a : α, 0 < q a) :
    InformationTheory.klDiv p.toMeasure q.toMeasure ≠ ⊤ :=
  klDiv_pmf_ne_top_of_support fun a _ ↦ (hq a).ne'

/-- Data-processing inequality for the second marginal of joint PMFs on `U × V`. -/
theorem klDiv_snd_le_klDiv {U V : Type*} (p q : PMF (U × V)) :
    (let _ : MeasurableSpace V := ⊤
     InformationTheory.klDiv (p.map Prod.snd).toMeasure (q.map Prod.snd).toMeasure) ≤
      (let _ : MeasurableSpace (U × V) := ⊤
       InformationTheory.klDiv p.toMeasure q.toMeasure) := by
  let _ : MeasurableSpace (U × V) := ⊤
  let _ : MeasurableSpace V := ⊤
  have hmeas : Measurable (Prod.snd : U × V → V) := fun _ _ ↦ trivial
  dsimp only
  rw [← PMF.toMeasure_map Prod.snd p hmeas, ← PMF.toMeasure_map Prod.snd q hmeas]
  exact InformationTheory.klDiv_map_le _ _ hmeas

private lemma continuous_sum_fun {ι β : Type*} [TopologicalSpace β]
    (s : Finset ι) (g : ι → β → ℝ) (hg : ∀ i, Continuous (g i)) :
    Continuous fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a).add ih

private lemma exists_isMin_klDiv_marginals {U V : Type*} [Fintype U] [Fintype V]
    (mU : PMF U) (mV : PMF V) (Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) :
    ∃ μ : PMF (U × V), μ.map Prod.fst = mU ∧ μ.map Prod.snd = mV ∧
      (let _ : MeasurableSpace (U × V) := ⊤
       sInf {d : ℝ≥0∞ | ∃ μ' : PMF (U × V), μ'.map Prod.fst = mU ∧ μ'.map Prod.snd = mV ∧
         d = InformationTheory.klDiv μ'.toMeasure Q.toMeasure} =
         InformationTheory.klDiv μ.toMeasure Q.toMeasure) ∧
      (let _ : MeasurableSpace (U × V) := ⊤
       InformationTheory.klDiv μ.toMeasure Q.toMeasure =
         ENNReal.ofReal (discreteKLDiv μ.toProbDist Q.toProbDist)) ∧
      0 ≤ discreteKLDiv μ.toProbDist Q.toProbDist := by
  classical
  let _ : MeasurableSpace (U × V) := ⊤
  let _ : MeasurableSingletonClass (U × V) := ⟨fun _ ↦ trivial⟩
  let μ₀ : PMF (U × V) := mU.bind fun u ↦ mV.map fun v ↦ (u, v)
  have hμ₀_apply : ∀ u v, μ₀ (u, v) = mU u * mV v := fun u v ↦ by
    simp only [μ₀, PMF.bind_apply, PMF.map_apply]
    rw [tsum_eq_single u]
    · simp only [Prod.mk.injEq, true_and]
      rw [tsum_eq_single v]
      · simp
      · intro v' hv'; simp [hv'.symm]
    · intro u' hu'
      rw [tsum_fintype]
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ ↦ by
        split_ifs with h
        · exact False.elim (hu' (congrArg Prod.fst h).symm)
        · rfl)
  have hsum_V : ∑ v : V, mV v = 1 := by simpa [tsum_fintype] using mV.tsum_coe
  have hsum_U : ∑ u : U, mU u = 1 := by simpa [tsum_fintype] using mU.tsum_coe
  have hμ₀_fst : μ₀.map Prod.fst = mU := by
    ext u
    rw [PMF.map_fst_apply_fintype]
    simp_rw [hμ₀_apply, ← Finset.mul_sum, hsum_V, mul_one]
  have hμ₀_snd : μ₀.map Prod.snd = mV := by
    ext v
    rw [PMF.map_snd_apply_fintype]
    simp_rw [hμ₀_apply, ← Finset.sum_mul, hsum_U, one_mul]
  let K : Set (U × V → ℝ) :=
    {μ | IsProbDist μ ∧
      (∀ u : U, ∑ v : V, μ (u, v) = (mU u).toReal) ∧
      (∀ v : V, ∑ u : U, μ (u, v) = (mV v).toReal)}
  have hK_sub : K ⊆ Set.univ.pi fun _ : U × V ↦ Set.Icc (0 : ℝ) 1 := fun μ hμ uv _ ↦
    hμ.1.mem_Icc uv
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {μ : U × V → ℝ | ∀ uv, 0 ≤ μ uv} := by
      rw [show {μ : U × V → ℝ | ∀ uv, 0 ≤ μ uv} = ⋂ uv, {μ : U × V → ℝ | 0 ≤ μ uv} from by
        ext μ; simp]
      exact isClosed_iInter fun uv ↦ isClosed_le continuous_const (continuous_apply uv)
    have h2 : IsClosed {μ : U × V → ℝ | ∑ uv : U × V, μ uv = 1} :=
      isClosed_eq (continuous_sum_fun _ _ fun uv ↦ continuous_apply uv) continuous_const
    have h3 : IsClosed {μ : U × V → ℝ | ∀ u : U, ∑ v : V, μ (u, v) = (mU u).toReal} := by
      rw [show {μ : U × V → ℝ | ∀ u : U, ∑ v : V, μ (u, v) = (mU u).toReal} =
        ⋂ u : U, {μ : U × V → ℝ | ∑ v : V, μ (u, v) = (mU u).toReal} from by ext μ; simp]
      exact isClosed_iInter fun u ↦
        isClosed_eq (continuous_sum_fun _ _ fun v ↦ continuous_apply (u, v)) continuous_const
    have h4 : IsClosed {μ : U × V → ℝ | ∀ v : V, ∑ u : U, μ (u, v) = (mV v).toReal} := by
      rw [show {μ : U × V → ℝ | ∀ v : V, ∑ u : U, μ (u, v) = (mV v).toReal} =
        ⋂ v : V, {μ : U × V → ℝ | ∑ u : U, μ (u, v) = (mV v).toReal} from by ext μ; simp]
      exact isClosed_iInter fun v ↦
        isClosed_eq (continuous_sum_fun _ _ fun u ↦ continuous_apply (u, v)) continuous_const
    have hKeq : K =
        ({μ : U × V → ℝ | ∀ uv, 0 ≤ μ uv} ∩ {μ : U × V → ℝ | ∑ uv : U × V, μ uv = 1}) ∩
        ({μ : U × V → ℝ | ∀ u : U, ∑ v : V, μ (u, v) = (mU u).toReal} ∩
         {μ : U × V → ℝ | ∀ v : V, ∑ u : U, μ (u, v) = (mV v).toReal}) := by
      ext μ; simp [K, isProbDist_iff, and_assoc]
    rw [hKeq]
    exact (h1.inter h2).inter (h3.inter h4)
  have hK_cpt : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  have hmem_K (σ : PMF (U × V)) (hfst : σ.map Prod.fst = mU) (hsnd : σ.map Prod.snd = mV) :
      σ.toProbDist ∈ K := by
    refine ⟨σ.isProbDist_toProbDist, fun u ↦ ?_, fun v ↦ ?_⟩
    · simp only [PMF.toProbDist_apply]
      rw [← ENNReal.toReal_sum fun v _ ↦ σ.apply_ne_top _, ← PMF.map_fst_apply_fintype, hfst]
    · simp only [PMF.toProbDist_apply]
      rw [← ENNReal.toReal_sum fun u _ ↦ σ.apply_ne_top _, ← PMF.map_snd_apply_fintype, hsnd]
  have hQ_pos : ∀ uv : U × V, Q.toProbDist uv ≠ 0 := fun uv ↦
    (ENNReal.toReal_pos (hQ uv).ne' (Q.apply_ne_top uv)).ne'
  let F : (U × V → ℝ) → ℝ := fun μ ↦ discreteKLDiv μ Q.toProbDist
  have hF_eq : F = fun μ ↦ ∑ uv : U × V,
      Q.toProbDist uv * ((μ uv / Q.toProbDist uv) * Real.log (μ uv / Q.toProbDist uv)) := by
    funext μ
    dsimp only [F]
    rw [discreteKLDiv_eq_sum]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    rw [← mul_assoc, mul_div_cancel₀ _ (hQ_pos uv)]
  have hF_cont : Continuous F := by
    rw [hF_eq]
    refine continuous_sum_fun Finset.univ _ fun uv ↦ ?_
    exact continuous_const.mul (Real.continuous_mul_log.comp ((continuous_apply uv).div_const _))
  have hSr_cpt : IsCompact (F '' K) := hK_cpt.image hF_cont
  have hSr_ne : (F '' K).Nonempty :=
    ⟨F μ₀.toProbDist, μ₀.toProbDist, hmem_K μ₀ hμ₀_fst hμ₀_snd, rfl⟩
  obtain ⟨μ_r, hμr_K, hμr_min⟩ := hSr_cpt.isClosed.csInf_mem hSr_ne hSr_cpt.bddBelow
  let μ : PMF (U × V) := hμr_K.1.toPMF
  have hμ_fst : μ.map Prod.fst = mU := by
    ext u
    refine (ENNReal.toReal_eq_toReal_iff' ((μ.map Prod.fst).apply_ne_top u)
      (mU.apply_ne_top u)).mp ?_
    rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun v _ ↦ μ.apply_ne_top _]
    simp_rw [μ, hμr_K.1.toReal_toPMF_apply]
    exact hμr_K.2.1 u
  have hμ_snd : μ.map Prod.snd = mV := by
    ext v
    refine (ENNReal.toReal_eq_toReal_iff' ((μ.map Prod.snd).apply_ne_top v)
      (mV.apply_ne_top v)).mp ?_
    rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun u _ ↦ μ.apply_ne_top _]
    simp_rw [μ, hμr_K.1.toReal_toPMF_apply]
    exact hμr_K.2.2 v
  have hkl_μ := klDiv_pmf_eq_ofReal_discreteKLDiv μ Q hQ
  have hF_le : ∀ σ ∈ K, discreteKLDiv μ.toProbDist Q.toProbDist ≤ F σ := fun σ hσ ↦ by
    have h1 : sInf (F '' K) ≤ F σ := csInf_le hSr_cpt.bddBelow ⟨σ, hσ, rfl⟩
    rw [← hμr_min] at h1
    simpa [F, μ, hμr_K.1.toProbDist_toPMF] using h1
  refine ⟨μ, hμ_fst, hμ_snd, le_antisymm ?_ ?_, hkl_μ.1, hkl_μ.2⟩
  · exact sInf_le ⟨μ, hμ_fst, hμ_snd, rfl⟩
  · refine le_sInf ?_
    rintro d ⟨μ', hμ'_fst, hμ'_snd, rfl⟩
    rw [hkl_μ.1, (klDiv_pmf_eq_ofReal_discreteKLDiv μ' Q hQ).1]
    exact ENNReal.ofReal_le_ofReal (hF_le μ'.toProbDist (hmem_K μ' hμ'_fst hμ'_snd))

/-- Attainment of the single-letter exponent `exponentE1` by a joint PMF `μ` with marginals
`(P_U, P_V)`, whenever `Q` has full support on finite alphabets `U × V`. -/
theorem exists_isMin_exponentE1 {U V : Type*} [Fintype U] [Fintype V] (P Q : PMF (U × V))
    (hQ : ∀ uv : U × V, 0 < Q uv) :
    ∃ μ : PMF (U × V), μ.map Prod.fst = P.map Prod.fst ∧ μ.map Prod.snd = P.map Prod.snd ∧
      (let _ : MeasurableSpace (U × V) := ⊤
       exponentE1 P Q = InformationTheory.klDiv μ.toMeasure Q.toMeasure) ∧
      exponentE1 P Q = ENNReal.ofReal (discreteKLDiv μ.toProbDist Q.toProbDist) ∧
      0 ≤ discreteKLDiv μ.toProbDist Q.toProbDist := by
  obtain ⟨μ, hfst, hsnd, hsInf, hofReal, hnonneg⟩ :=
    exists_isMin_klDiv_marginals (P.map Prod.fst) (P.map Prod.snd) Q hQ
  refine ⟨μ, hfst, hsnd, ?_, ?_, hnonneg⟩
  · rw [exponentE1_def]; exact hsInf
  · rw [exponentE1_def, hsInf]; exact hofReal

/-- Finiteness of `exponentE1 P Q` when `Q` has full support on finite alphabets. -/
theorem exponentE1_ne_top {U V : Type*} [Finite U] [Finite V] (P Q : PMF (U × V))
    (hQ : ∀ uv : U × V, 0 < Q uv) : exponentE1 P Q ≠ ⊤ := by
  have _ := Fintype.ofFinite U
  have _ := Fintype.ofFinite V
  obtain ⟨μ, _, _, _, hofReal, _⟩ := exists_isMin_exponentE1 P Q hQ
  rw [hofReal]
  exact ENNReal.ofReal_ne_top

/-- Upper bound `exponentE1 P Q ≤ D(P ‖ Q)`. -/
theorem exponentE1_le_klDiv {U V : Type*} (P Q : PMF (U × V)) :
    exponentE1 P Q ≤
      (let _ : MeasurableSpace (U × V) := ⊤
       InformationTheory.klDiv P.toMeasure Q.toMeasure) :=
  sInf_le ⟨P, rfl, rfl, rfl⟩

/-- Marginal lower bound `D(P_V ‖ Q_V) ≤ exponentE1 P Q`. -/
theorem klDiv_snd_le_exponentE1 {U V : Type*} (P Q : PMF (U × V)) :
    (let _ : MeasurableSpace V := ⊤
     InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure) ≤
      exponentE1 P Q := by
  refine le_sInf ?_
  rintro d ⟨μ, _, hμ_snd, rfl⟩
  calc
    (let _ : MeasurableSpace V := ⊤
     InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure)
      = (let _ : MeasurableSpace V := ⊤
         InformationTheory.klDiv (μ.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure) := by
        rw [hμ_snd]
    _ ≤ (let _ : MeasurableSpace (U × V) := ⊤
         InformationTheory.klDiv μ.toMeasure Q.toMeasure) := klDiv_snd_le_klDiv μ Q

/-- Attainment of the single-letter exponent `exponentE3` by a joint PMF `μ` with marginals
`(Q_U, P_V)`, whenever `Q` has full support on finite alphabets `U × V`. -/
theorem exists_isMin_exponentE3 {U V : Type*} [Fintype U] [Fintype V] (P Q : PMF (U × V))
    (hQ : ∀ uv : U × V, 0 < Q uv) :
    ∃ μ : PMF (U × V), μ.map Prod.fst = Q.map Prod.fst ∧ μ.map Prod.snd = P.map Prod.snd ∧
      (let _ : MeasurableSpace (U × V) := ⊤
       exponentE3 P Q = InformationTheory.klDiv μ.toMeasure Q.toMeasure) ∧
      exponentE3 P Q = ENNReal.ofReal (discreteKLDiv μ.toProbDist Q.toProbDist) ∧
      0 ≤ discreteKLDiv μ.toProbDist Q.toProbDist := by
  obtain ⟨μ, hfst, hsnd, hsInf, hofReal, hnonneg⟩ :=
    exists_isMin_klDiv_marginals (Q.map Prod.fst) (P.map Prod.snd) Q hQ
  refine ⟨μ, hfst, hsnd, ?_, ?_, hnonneg⟩
  · rw [exponentE3_def]; exact hsInf
  · rw [exponentE3_def, hsInf]; exact hofReal

/-- Finiteness of `exponentE3 P Q` when `Q` has full support on finite alphabets. -/
theorem exponentE3_ne_top {U V : Type*} [Finite U] [Finite V] (P Q : PMF (U × V))
    (hQ : ∀ uv : U × V, 0 < Q uv) : exponentE3 P Q ≠ ⊤ := by
  have _ := Fintype.ofFinite U
  have _ := Fintype.ofFinite V
  obtain ⟨μ, _, _, _, hofReal, _⟩ := exists_isMin_exponentE3 P Q hQ
  rw [hofReal]
  exact ENNReal.ofReal_ne_top

/-- Marginal lower bound `D(P_V ‖ Q_V) ≤ exponentE3 P Q`. -/
theorem klDiv_snd_le_exponentE3 {U V : Type*} (P Q : PMF (U × V)) :
    (let _ : MeasurableSpace V := ⊤
     InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure) ≤
      exponentE3 P Q := by
  refine le_sInf ?_
  rintro d ⟨μ, _, hμ_snd, rfl⟩
  calc
    (let _ : MeasurableSpace V := ⊤
     InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure)
      = (let _ : MeasurableSpace V := ⊤
         InformationTheory.klDiv (μ.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure) := by
        rw [hμ_snd]
    _ ≤ (let _ : MeasurableSpace (U × V) := ⊤
         InformationTheory.klDiv μ.toMeasure Q.toMeasure) := klDiv_snd_le_klDiv μ Q

/-- Under `¬ HasZeroErrorInputPair Γ`, every two channel inputs share the exact same output support.
-/
theorem support_subset_of_not_hasZeroErrorInputPair {X Y : Type*} {Γ : DiscreteChannel X Y}
    (hconn : ¬ HasZeroErrorInputPair Γ) (x₀ x₁ : X) : (Γ x₀).support ⊆ (Γ x₁).support := by
  intro y hy
  rw [PMF.mem_support_iff] at hy ⊢
  rcases (not_hasZeroErrorInputPair_iff Γ).mp hconn y with hpos | hzero
  · exact (hpos x₁).ne'
  · exact absurd (hzero x₀) hy

/-- Finiteness of `exponentE2 P Q Γ` when `¬ HasZeroErrorInputPair Γ` and `P_V` is supported on
`Q_V`. -/
theorem exponentE2_ne_top_of_not_hasZeroErrorInputPair {U V X Y : Type*} [Finite V] [Zero X]
    [Fintype X] [DecidableEq X] [Finite Y] {P Q : PMF (U × V)} {Γ : DiscreteChannel X Y}
    (hconn : ¬ HasZeroErrorInputPair Γ)
    (hPV : (P.map Prod.snd).support ⊆ (Q.map Prod.snd).support) :
    exponentE2 P Q Γ ≠ ⊤ := by
  have _ := Fintype.ofFinite V
  have _ := Fintype.ofFinite Y
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [exponentE2_def]
  refine ENNReal.add_ne_top.mpr ⟨klDiv_pmf_ne_top_of_support hPV, ?_⟩
  rw [ne_eq, Finset.sup_eq_top_iff]
  rintro ⟨xHat, _, htop⟩
  exact klDiv_pmf_ne_top_of_support (support_subset_of_not_hasZeroErrorInputPair hconn 0 xHat) htop

/-- Coordinate-wise expectation expansion of `expectedCost`. -/
theorem expectedCost_eq_sum_coord {U V X : Type*} [Fintype U] (R : PMF (U × V)) (c : X → ℝ)
    {n : ℕ} (encode : (Fin n → U) → (Fin n → X)) :
    expectedCost R c encode =
      ∑ i : Fin n, ∑ u : Fin n → U,
        (PMF.pi (fun _ : Fin n ↦ R.map Prod.fst) u).toReal * c (encode u i) := by
  rw [expectedCost_def]
  simp_rw [blockCost_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- Non-degenerate domain witness on `Fin 2`: concrete source laws `P, Q : PMF (Fin 2 × Fin 2)`,
fully-connected DMC `Γ : DiscreteChannel (Fin 2) (Fin 2)`, and cost function `c : Fin 2 → ℝ`
satisfying `IsZeroCostFn c`, `¬ HasZeroErrorInputPair Γ`, and `0 < E₃ < E₂ < E₁ < ⊤`. -/
theorem exists_fin_two_detection_witness :
    ∃ (P Q : PMF (Fin 2 × Fin 2)) (Γ : DiscreteChannel (Fin 2) (Fin 2)) (c : Fin 2 → ℝ),
      (∀ uv : Fin 2 × Fin 2, 0 < Q uv) ∧ ¬ HasZeroErrorInputPair Γ ∧ IsZeroCostFn c ∧
      0 < exponentE3 P Q ∧ exponentE3 P Q < exponentE2 P Q Γ ∧
      exponentE2 P Q Γ < exponentE1 P Q ∧ exponentE1 P Q < ⊤ := by
  let P : PMF (Fin 2 × Fin 2) := PMF.pure (0, 0)
  let Q : PMF (Fin 2 × Fin 2) := PMF.uniformFintype (Fin 2 × Fin 2)
  let Γ : DiscreteChannel (Fin 2) (Fin 2) := fun x ↦
    PMF.ofFintype (fun y ↦ ENNReal.ofReal (if y = x then 3 / 4 else 1 / 4)) (by
      rw [Fin.sum_univ_two]
      fin_cases x <;> dsimp <;> rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num)
  let c : Fin 2 → ℝ := fun x ↦ if x = 0 then 0 else 1
  have hQ_apply : ∀ uv : Fin 2 × Fin 2, Q uv = ENNReal.ofReal (1 / 4) := fun uv ↦ by
    refine (ENNReal.toReal_eq_toReal_iff' (Q.apply_ne_top uv) ENNReal.ofReal_ne_top).mp ?_
    simp [Q, PMF.uniformFintype_apply]
  have hQ_pos : ∀ uv : Fin 2 × Fin 2, 0 < Q uv := fun uv ↦ by rw [hQ_apply]; norm_num
  have hconn : ¬ HasZeroErrorInputPair Γ := by
    intro ⟨x₀, x₁, y, _, hzero⟩
    fin_cases x₁ <;> fin_cases y <;> simp [Γ, PMF.ofFintype_apply] at hzero <;> norm_num at hzero
  have hc : IsZeroCostFn c :=
    ⟨fun x ↦ by fin_cases x <;> norm_num [c], fun x ↦ by fin_cases x <;> norm_num [c]⟩
  have hPfst : P.map Prod.fst = PMF.pure 0 := by simp [P, PMF.pure_map]
  have hPsnd : P.map Prod.snd = PMF.pure 0 := by simp [P, PMF.pure_map]
  have hQfst : Q.map Prod.fst = PMF.uniformFintype (Fin 2) := by
    ext u
    refine (ENNReal.toReal_eq_toReal_iff' ((Q.map Prod.fst).apply_ne_top u)
      ((PMF.uniformFintype (Fin 2)).apply_ne_top u)).mp ?_
    rw [PMF.map_fst_apply_fintype, Fin.sum_univ_two, hQ_apply, hQ_apply,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    simp [PMF.uniformFintype_apply]
    norm_num
  have hQsnd : Q.map Prod.snd = PMF.uniformFintype (Fin 2) := by
    ext v
    refine (ENNReal.toReal_eq_toReal_iff' ((Q.map Prod.snd).apply_ne_top v)
      ((PMF.uniformFintype (Fin 2)).apply_ne_top v)).mp ?_
    rw [PMF.map_snd_apply_fintype, Fin.sum_univ_two, hQ_apply, hQ_apply,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    simp [PMF.uniformFintype_apply]
    norm_num
  have hE1 : exponentE1 P Q = ENNReal.ofReal (Real.log 4) := by
    obtain ⟨μ, hfst, hsnd, _, hE1_real, _⟩ := exists_isMin_exponentE1 P Q hQ_pos
    have hμ_eq : μ = P := by
      have h10_11 : μ (1, 0) = 0 ∧ μ (1, 1) = 0 := by
        have h := congrArg (fun p : PMF (Fin 2) ↦ p 1) (hfst.trans hPfst)
        rw [PMF.map_fst_apply_fintype, Fin.sum_univ_two, PMF.pure_apply] at h
        simpa [add_eq_zero] using h
      have h01 : μ (0, 1) = 0 := by
        have h := congrArg (fun p : PMF (Fin 2) ↦ p 1) (hsnd.trans hPsnd)
        rw [PMF.map_snd_apply_fintype, Fin.sum_univ_two, PMF.pure_apply] at h
        simpa [h10_11.2] using h
      have h00 : μ (0, 0) = 1 := by
        have h := congrArg (fun p : PMF (Fin 2) ↦ p 0) (hfst.trans hPfst)
        rw [PMF.map_fst_apply_fintype, Fin.sum_univ_two, PMF.pure_apply] at h
        simpa [h01] using h
      ext ⟨u, v⟩
      fin_cases u <;> fin_cases v <;> simp [P, PMF.pure_apply, h00, h01, h10_11.1, h10_11.2]
    rw [hE1_real, hμ_eq, discreteKLDiv_eq_sum]
    congr 1
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, PMF.toProbDist_apply, P, PMF.pure_apply,
      hQ_apply]
    norm_num
  have hE3 : exponentE3 P Q = ENNReal.ofReal (Real.log 2) := by
    obtain ⟨μ, hfst, hsnd, _, hE3_real, _⟩ := exists_isMin_exponentE3 P Q hQ_pos
    have hμ1 : μ (0, 1) = 0 ∧ μ (1, 1) = 0 := by
      have h := congrArg (fun p : PMF (Fin 2) ↦ p 1) (hsnd.trans hPsnd)
      rw [PMF.map_snd_apply_fintype, Fin.sum_univ_two, PMF.pure_apply] at h
      simpa [add_eq_zero] using h
    have h00 : μ (0, 0) = 1 / 2 := by
      have h := congrArg (fun p : PMF (Fin 2) ↦ p 0) (hfst.trans hQfst)
      rw [PMF.map_fst_apply_fintype, Fin.sum_univ_two, PMF.uniformFintype_apply] at h
      simpa [hμ1.1, Fintype.card_fin] using h
    have h10 : μ (1, 0) = 1 / 2 := by
      have h := congrArg (fun p : PMF (Fin 2) ↦ p 1) (hfst.trans hQfst)
      rw [PMF.map_fst_apply_fintype, Fin.sum_univ_two, PMF.uniformFintype_apply] at h
      simpa [hμ1.2, Fintype.card_fin] using h
    rw [hE3_real, discreteKLDiv_eq_sum]
    congr 1
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, PMF.toProbDist_apply, hμ1.1, hμ1.2, h00,
      h10, hQ_apply]
    norm_num; ring
  have hE2 : exponentE2 P Q Γ = ENNReal.ofReal (Real.log 2 + (1 / 2 : ℝ) * Real.log 3) := by
    let _ : MeasurableSpace (Fin 2) := ⊤
    let _ : MeasurableSingletonClass (Fin 2) := ⟨fun _ ↦ trivial⟩
    have hPV_kl : InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure =
        ENNReal.ofReal (Real.log 2) := by
      rw [hPsnd, hQsnd, (klDiv_pmf_eq_ofReal_discreteKLDiv (PMF.pure 0)
        (PMF.uniformFintype (Fin 2)) fun b ↦ by simp [PMF.uniformFintype_apply]).1]
      congr 1
      rw [discreteKLDiv_eq_sum]
      simp [Fin.sum_univ_two, PMF.toProbDist_apply, PMF.pure_apply, PMF.uniformFintype_apply,
        Fintype.card_fin]
    have hchan_kl : InformationTheory.klDiv (Γ 0).toMeasure (Γ 1).toMeasure =
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.log 3) := by
      have hpos : ∀ y : Fin 2, 0 < Γ 1 y := fun y ↦ by
        fin_cases y <;> simp [Γ, PMF.ofFintype_apply]
      rw [(klDiv_pmf_eq_ofReal_discreteKLDiv (Γ 0) (Γ 1) hpos).1]
      congr 1
      rw [discreteKLDiv_eq_sum]
      simp only [Fin.sum_univ_two, PMF.toProbDist_apply, Γ, PMF.ofFintype_apply]
      norm_num
      rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv]
      ring
    have hsup : (Finset.univ.erase (0 : Fin 2)).sup
        (fun xHat ↦ InformationTheory.klDiv (Γ 0).toMeasure (Γ xHat).toMeasure) =
        InformationTheory.klDiv (Γ 0).toMeasure (Γ 1).toMeasure := by
      rw [show (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} from by decide]
      simp
    rw [exponentE2_def]
    dsimp only
    rw [hPV_kl, hsup, hchan_kl,
      ← ENNReal.ofReal_add (Real.log_pos (by norm_num)).le
        (mul_nonneg (by norm_num) (Real.log_pos (by norm_num)).le)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_lt : (1 / 2 : ℝ) * Real.log 3 < Real.log 2 := by
    have h34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  refine ⟨P, Q, Γ, c, hQ_pos, hconn, hc, ?_, ?_, ?_, ?_⟩
  · rw [hE3]; exact ENNReal.ofReal_pos.mpr hlog2
  · rw [hE3, hE2]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  · rw [hE2, hE1]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    exact (ENNReal.ofReal_lt_ofReal_iff (by rw [h4]; linarith)).mpr (by rw [h4]; linarith)
  · rw [hE1]; exact ENNReal.ofReal_lt_top

end ExponentsAndConnectivity

end Papers.arxiv_2601_07989

end
