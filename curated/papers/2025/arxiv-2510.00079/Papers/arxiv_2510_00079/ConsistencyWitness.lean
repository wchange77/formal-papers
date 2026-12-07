module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Huang, "Directed Information
   $γ$-covering: An Information-Theoretic Framework for Context Engineering", arXiv:2510.00079
   (v1), https://arxiv.org/abs/2510.00079v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00079.EstimatorConsistency

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Non-Vacuity Witness for Theorem 3.2

Constructs `exists_nontrivial_estimator_consistency_high_prob`: an explicit non-vacuous
$T_1 = T_2 = 2$ witness for Theorem 3.2 (`estimator_consistency_high_prob`) on
`(Fin 8 × Fin 8, P₈ ⊗ P₈)` with a strictly intermediate causal filtration `⊥ < ℱ 0 < ⊤`,
non-vacuous conditional sub-Gaussianity `HasCondSubgaussianMGF (ℱ 0) (ℱ.le 0) (ξ 1) σSq P`,
strictly positive directed information, full reference support at both steps, normalized
`pCond`/`pCondGiven`, and support-guarded Assumption (A1). (The companion bare-(A1)+(A2)
counterexample lives in `ConsistencyCounterexample.lean`.)

## Main declarations

- `Papers.arxiv_2510_00079.exists_nontrivial_estimator_consistency_high_prob`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2510_00079

section ConsistencyWitness

private abbrev pFin8 : Measure (Fin 8) := (PMF.uniformFintype (Fin 8)).toMeasure

private def corrSourceChunk (ω : Fin 8) (_ : Fin 1) : Bool := decide (4 ≤ ω.val)

private def corrTargetChunk (ω : Fin 8) (_ : Fin 1) : Bool := decide (ω.val = 3 ∨ 5 ≤ ω.val)

private lemma map_real_singleton {Ω α : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : Measure Ω) (f : Ω → α) (a : α) :
    (P.map f).real {a} = P.real (f ⁻¹' {a}) := by
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton a),
    ← Measure.real]

private lemma uniformFin8_map_real_singleton {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : Fin 8 → α) (a : α) :
    (pFin8.map f).real {a} =
      ((Finset.univ.filter (fun ω : Fin 8 ↦ f ω = a)).card : ℝ) / 8 := by
  classical
  rw [map_real_singleton]
  have hpre : f ⁻¹' ({a} : Set α) =
      ((Finset.univ.filter (fun ω : Fin 8 ↦ f ω = a) : Finset (Fin 8)) : Set (Fin 8)) := by
    ext ω; simp
  rw [Measure.real, hpre, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top pFin8 _]
  have hsing : ∀ ω : Fin 8, (pFin8 {ω}).toReal = (8 : ℝ)⁻¹ := fun ω ↦ by
    simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
      PMF.uniformFintype_apply]
  simp_rw [hsing, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private lemma uniformFin8_real_set (p : Fin 8 → Bool) (b : Bool) :
    pFin8.real {ω : Fin 8 | p ω = b} =
      ((Finset.univ.filter (fun ω : Fin 8 ↦ p ω = b)).card : ℝ) / 8 := by
  have h := uniformFin8_map_real_singleton p b
  rwa [map_real_singleton] at h

private lemma uniformFin8_corrTarget_real (y : Bool) :
    pFin8.real {ω : Fin 8 | corrTargetChunk ω 0 = y} = 1 / 2 := by
  rw [uniformFin8_real_set (fun ω ↦ corrTargetChunk ω 0) y]
  cases y <;> norm_num [
    show (Finset.univ.filter (fun ω : Fin 8 ↦ corrTargetChunk ω 0 = false)).card = 4 from by
      decide,
    show (Finset.univ.filter (fun ω : Fin 8 ↦ corrTargetChunk ω 0 = true)).card = 4 from by
      decide]

private lemma uniformFin8_corrSource_real (x : Bool) :
    pFin8.real {ω : Fin 8 | corrSourceChunk ω 0 = x} = 1 / 2 := by
  rw [uniformFin8_real_set (fun ω ↦ corrSourceChunk ω 0) x]
  cases x <;> norm_num [
    show (Finset.univ.filter (fun ω : Fin 8 ↦ corrSourceChunk ω 0 = false)).card = 4 from by
      decide,
    show (Finset.univ.filter (fun ω : Fin 8 ↦ corrSourceChunk ω 0 = true)).card = 4 from by
      decide]

private lemma uniformFin8_pair_real (p q : Fin 8 → Bool) (a b : Bool) :
    pFin8.real {ω : Fin 8 | p ω = b ∧ q ω = a} =
      ((Finset.univ.filter (fun ω : Fin 8 ↦ p ω = b ∧ q ω = a)).card : ℝ) / 8 := by
  have h := uniformFin8_map_real_singleton (fun ω : Fin 8 ↦ (p ω, q ω)) (b, a)
  rw [map_real_singleton] at h
  have hset : (fun ω : Fin 8 ↦ (p ω, q ω)) ⁻¹' {(b, a)} =
      {ω : Fin 8 | p ω = b ∧ q ω = a} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_ofPred_eq]
  have hfilt : Finset.univ.filter (fun ω : Fin 8 ↦ (p ω, q ω) = (b, a)) =
      Finset.univ.filter (fun ω : Fin 8 ↦ p ω = b ∧ q ω = a) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  rwa [hset, hfilt] at h

private lemma uniformFin8_corrPair_real (x y : Bool) :
    pFin8.real {ω : Fin 8 | corrTargetChunk ω 0 = y ∧ corrSourceChunk ω 0 = x} =
      if x == y then 3 / 8 else 1 / 8 := by
  rw [uniformFin8_pair_real (fun ω ↦ corrTargetChunk ω 0) (fun ω ↦ corrSourceChunk ω 0) x y]
  cases x <;> cases y <;> norm_num [
    show (Finset.univ.filter (fun ω : Fin 8 ↦
      corrTargetChunk ω 0 = false ∧ corrSourceChunk ω 0 = false)).card = 3 from by decide,
    show (Finset.univ.filter (fun ω : Fin 8 ↦
      corrTargetChunk ω 0 = true ∧ corrSourceChunk ω 0 = false)).card = 1 from by decide,
    show (Finset.univ.filter (fun ω : Fin 8 ↦
      corrTargetChunk ω 0 = false ∧ corrSourceChunk ω 0 = true)).card = 1 from by decide,
    show (Finset.univ.filter (fun ω : Fin 8 ↦
      corrTargetChunk ω 0 = true ∧ corrSourceChunk ω 0 = true)).card = 3 from by decide]

private lemma finZero_fun_eq {n : ℕ} [NeZero n] {α : Type*} (f g : Fin (0 : Fin n).val → α) :
    f = g :=
  funext fun ⟨k, hk⟩ ↦ by rw [Fin.val_zero] at hk; exact absurd hk (Nat.not_lt_zero k)

private lemma causalPrefix_zero_iff (ω : Fin 8)
    (xPrefix : {s : Fin 1 // s.val ≤ (0 : Fin 1).val} → Bool) :
    tokenCausalPrefix corrSourceChunk 0 ω = xPrefix ↔
      corrSourceChunk ω 0 = xPrefix ⟨0, Nat.zero_le _⟩ :=
  ⟨fun h ↦ congrFun h ⟨0, Nat.zero_le _⟩, fun h ↦ by
    ext ⟨s, hs⟩; obtain rfl : s = 0 := Subsingleton.elim s 0; exact h⟩

private lemma corrTargetChunk_refUncond (t : Fin 1) (yPrev : Fin t.val → Bool) (y : Bool) :
    refTokenCondProb corrTargetChunk pFin8 t yPrev y = 1 / 2 := by
  obtain rfl : t = 0 := Subsingleton.elim t 0
  rw [refTokenCondProb_def, uniformFin8_map_real_singleton, uniformFin8_map_real_singleton,
    show Finset.univ.filter (fun ω : Fin 8 ↦
        (tokenAt corrTargetChunk 0 ω, tokenStrictPrefix corrTargetChunk 0 ω) = (y, yPrev)) =
      Finset.univ.filter (fun ω : Fin 8 ↦ corrTargetChunk ω 0 = y) from by
        ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, finZero_fun_eq _ _⟩⟩,
    show Finset.univ.filter (fun ω : Fin 8 ↦
        tokenStrictPrefix corrTargetChunk 0 ω = yPrev) = Finset.univ from by
      ext ω; simp [finZero_fun_eq _ yPrev]]
  cases y <;> norm_num [
    show (Finset.univ.filter (fun ω : Fin 8 ↦ corrTargetChunk ω 0 = false)).card = 4 from by
      decide,
    show (Finset.univ.filter (fun ω : Fin 8 ↦ corrTargetChunk ω 0 = true)).card = 4 from by
      decide]

private lemma corrSourceChunk_refGiven (t : Fin 1) (yPrev : Fin t.val → Bool)
    (xPrefix : {s : Fin 1 // s.val ≤ t.val} → Bool) (y : Bool) :
    refTokenCondProbGiven corrSourceChunk corrTargetChunk pFin8 t yPrev xPrefix y =
      if xPrefix ⟨0, Nat.zero_le _⟩ == y then 3 / 4 else 1 / 4 := by
  obtain rfl : t = 0 := Subsingleton.elim t 0
  rw [refTokenCondProbGiven_def, uniformFin8_map_real_singleton, uniformFin8_map_real_singleton,
    show Finset.univ.filter (fun ω : Fin 8 ↦ (tokenAt corrTargetChunk 0 ω,
        (tokenStrictPrefix corrTargetChunk 0 ω,
          tokenCausalPrefix corrSourceChunk (0 : Fin 1).val ω)) = (y, (yPrev, xPrefix))) =
      Finset.univ.filter (fun ω : Fin 8 ↦
        corrTargetChunk ω 0 = y ∧ corrSourceChunk ω 0 = xPrefix ⟨0, Nat.zero_le _⟩) from by
        ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, (causalPrefix_zero_iff ω xPrefix).1 h3⟩,
          fun ⟨h1, h3⟩ ↦ ⟨h1, finZero_fun_eq _ _, (causalPrefix_zero_iff ω xPrefix).2 h3⟩⟩,
    show Finset.univ.filter (fun ω : Fin 8 ↦ (tokenStrictPrefix corrTargetChunk 0 ω,
        tokenCausalPrefix corrSourceChunk (0 : Fin 1).val ω) = (yPrev, xPrefix)) =
      Finset.univ.filter (fun ω : Fin 8 ↦
        corrSourceChunk ω 0 = xPrefix ⟨0, Nat.zero_le _⟩) from by
        ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        exact ⟨fun ⟨_, h2⟩ ↦ (causalPrefix_zero_iff ω xPrefix).1 h2,
          fun h2 ↦ ⟨finZero_fun_eq _ _, (causalPrefix_zero_iff ω xPrefix).2 h2⟩⟩]
  cases hx : xPrefix ⟨0, Nat.zero_le _⟩ <;> cases y <;> norm_num [
    show (Finset.univ.filter (fun ω : Fin 8 ↦
      corrTargetChunk ω 0 = false ∧ corrSourceChunk ω 0 = false)).card = 3 from by decide,
    show (Finset.univ.filter (fun ω : Fin 8 ↦
      corrTargetChunk ω 0 = true ∧ corrSourceChunk ω 0 = false)).card = 1 from by decide,
    show (Finset.univ.filter (fun ω : Fin 8 ↦
      corrTargetChunk ω 0 = false ∧ corrSourceChunk ω 0 = true)).card = 1 from by decide,
    show (Finset.univ.filter (fun ω : Fin 8 ↦
      corrTargetChunk ω 0 = true ∧ corrSourceChunk ω 0 = true)).card = 3 from by decide,
    show (Finset.univ.filter (fun ω : Fin 8 ↦
      corrSourceChunk ω 0 = false)).card = 4 from by decide,
    show (Finset.univ.filter (fun ω : Fin 8 ↦
      corrSourceChunk ω 0 = true)).card = 4 from by decide]

private lemma corrChunk_directedInfo_eq :
    directedInfo corrSourceChunk corrTargetChunk pFin8 = (1 / 4 : ℝ) * Real.log (27 / 16) := by
  have h1 : AEMeasurable corrSourceChunk pFin8 := Measurable.of_discrete.aemeasurable
  have h2 : AEMeasurable corrTargetChunk pFin8 := Measurable.of_discrete.aemeasurable
  rw [directedInfo_def, Fin.sum_univ_one,
    ← integral_refPerTokenLogRatio_eq_condMutualInfo h1 h2 0,
    integral_fintype (μ := pFin8) Integrable.of_finite]
  have hterm : ∀ ω : Fin 8,
      pFin8.real {ω} • refPerTokenLogRatio corrSourceChunk corrTargetChunk pFin8 0 ω =
        (8 : ℝ)⁻¹ * (if (corrSourceChunk ω 0 == corrTargetChunk ω 0) = true then
          Real.log (3 / 4) - Real.log (1 / 2) else Real.log (1 / 4) - Real.log (1 / 2)) := by
    intro ω
    rw [smul_eq_mul, Measure.real, refPerTokenLogRatio_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
      PMF.uniformFintype_apply, corrSourceChunk_refGiven, corrTargetChunk_refUncond,
      show tokenCausalPrefix corrSourceChunk (0 : Fin 1).val ω ⟨0, Nat.zero_le _⟩ =
          corrSourceChunk ω 0 from rfl,
      show tokenAt corrTargetChunk 0 ω = corrTargetChunk ω 0 from rfl]
    simp only [Fintype.card_fin, ENNReal.toReal_inv]
    split_ifs <;> rfl
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul,
    show (Finset.univ.filter (fun ω : Fin 8 ↦
      (corrSourceChunk ω 0 == corrTargetChunk ω 0) = true)).card = 6 from by decide,
    show (Finset.univ.filter (fun ω : Fin 8 ↦
      ¬((corrSourceChunk ω 0 == corrTargetChunk ω 0) = true))).card = 2 from by decide]
  have hd1 : Real.log (3 / 4 : ℝ) - Real.log (1 / 2) = Real.log (3 / 2) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hd2 : Real.log (1 / 4 : ℝ) - Real.log (1 / 2) = Real.log (1 / 2) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hcomb : (3 : ℝ) * Real.log (3 / 2) + Real.log (1 / 2) = Real.log (27 / 16) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  push_cast; linarith

private lemma integral_corrChunk_refPerTokenLogRatio_eq :
    ∫ ω : Fin 8, refPerTokenLogRatio corrSourceChunk corrTargetChunk pFin8 0 ω ∂pFin8 =
      (1 / 4 : ℝ) * Real.log (27 / 16) := by
  have h1 : AEMeasurable corrSourceChunk pFin8 := Measurable.of_discrete.aemeasurable
  have h2 : AEMeasurable corrTargetChunk pFin8 := Measurable.of_discrete.aemeasurable
  rw [integral_refPerTokenLogRatio_eq_condMutualInfo h1 h2 0]
  have hdir := corrChunk_directedInfo_eq
  rw [directedInfo_def, Fin.sum_univ_one] at hdir
  exact hdir

private lemma log_bd_quarter_one {x : ℝ} (hx1 : (1 / 4 : ℝ) ≤ x) (hx2 : x ≤ 1) :
    -3 ≤ Real.log x ∧ Real.log x ≤ 0 :=
  ⟨by
    have hpos : 0 < x := by linarith
    have hinv : x⁻¹ ≤ 4 := (inv_le_comm₀ (by norm_num) hpos).1 (by linarith)
    linarith [Real.one_sub_inv_le_log_of_pos hpos], Real.log_nonpos (by linarith) hx2⟩

private lemma sigmaSq_nine_eq : ((‖(3 : ℝ) - (-3)‖₊ / 2 : ℝ≥0) ^ 2) = 9 := by
  apply NNReal.eq
  norm_num

private lemma perTokenLogRatio_mem_Icc_neg_three_three {T₁ T₂ : ℕ} {V₁ V₂ : Type*}
    {pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ}
    {pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ}
    (hpCond : ∀ t yPrev y, (1 / 4 : ℝ) ≤ pCond t yPrev y ∧ pCond t yPrev y ≤ 1)
    (hpCondGiven :
      ∀ t yPrev xPrefix y, (1 / 4 : ℝ) ≤ pCondGiven t yPrev xPrefix y ∧
        pCondGiven t yPrev xPrefix y ≤ 1)
    (x : Fin T₁ → V₁) (y : Fin T₂ → V₂) (t : Fin T₂) :
    perTokenLogRatio pCond pCondGiven x y t ∈ Set.Icc (-3 : ℝ) 3 := by
  rw [perTokenLogRatio_def]
  let yPrev : Fin t.val → V₂ := fun s ↦ y ⟨s.val, s.isLt.trans t.isLt⟩
  let xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁ := fun s ↦ x s.val
  have h1 := log_bd_quarter_one (hpCondGiven t yPrev xPrefix (y t)).1
    (hpCondGiven t yPrev xPrefix (y t)).2
  have h2 := log_bd_quarter_one (hpCond t yPrev (y t)).1 (hpCond t yPrev (y t)).2
  exact ⟨by linarith, by linarith⟩

private lemma hasSubgaussianMGF_centered_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) (hf_meas : AEMeasurable f P)
    (hbd : ∀ ω, f ω ∈ Set.Icc (-3 : ℝ) 3) :
    HasSubgaussianMGF (fun ω ↦ f ω - ∫ ω', f ω' ∂P) ((‖(3 : ℝ) - (-3)‖₊ / 2) ^ 2) P :=
  ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := P) (a := (-3 : ℝ)) (b := 3)
    hf_meas (ae_of_all P hbd)

private lemma witness_hasSubgaussianMGF
    (pCond : (t : Fin 1) → (Fin t.val → Bool) → Bool → ℝ)
    (pCondGiven :
      (t : Fin 1) → (Fin t.val → Bool) → ({s : Fin 1 // s.val ≤ t.val} → Bool) → Bool → ℝ)
    (hpCond : ∀ t yPrev y, (1 / 4 : ℝ) ≤ pCond t yPrev y ∧ pCond t yPrev y ≤ 1)
    (hpCondGiven :
      ∀ t yPrev xPrefix y, (1 / 4 : ℝ) ≤ pCondGiven t yPrev xPrefix y ∧
        pCondGiven t yPrev xPrefix y ≤ 1) :
    let σSq : ℝ≥0 := (‖(3 : ℝ) - (-3)‖₊ / 2) ^ 2
    HasSubgaussianMGF (fun ω ↦
      perTokenLogRatio pCond pCondGiven (corrSourceChunk ω) (corrTargetChunk ω) 0 -
        ∫ ω', perTokenLogRatio pCond pCondGiven (corrSourceChunk ω') (corrTargetChunk ω') 0
          ∂pFin8)
      σSq pFin8 :=
  hasSubgaussianMGF_centered_of_mem_Icc pFin8 _ Measurable.of_discrete.aemeasurable
    fun _ ↦ perTokenLogRatio_mem_Icc_neg_three_three hpCond hpCondGiven _ _ 0

private lemma log_div_abs_le_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a / b ≤ 2)
    (h2 : b / a ≤ 2) : |Real.log a - Real.log b| ≤ 1 :=
  abs_le.2 ⟨by linarith [Real.log_div hb.ne' ha.ne', Real.log_le_sub_one_of_pos (div_pos hb ha)],
    by linarith [Real.log_div ha.ne' hb.ne', Real.log_le_sub_one_of_pos (div_pos ha hb)]⟩

private lemma sum_bool_ite_beq (x : Bool) {a b : ℝ} (hab : a + b = 1) :
    ∑ y : Bool, (if x == y then a else b) = 1 := by
  rw [Fintype.univ_bool, Finset.sum_pair (by decide)]
  cases x
  · rw [ite_eq_right (by decide : ¬((false == true) = true)),
      ite_eq_left (by decide : (false == false) = true)]; linarith
  · rw [ite_eq_left (by decide : (true == true) = true),
      ite_eq_right (by decide : ¬((true == false) = true))]; linarith

end ConsistencyWitness

section TwoStepWitness

private def twoSourceChunk (ω : Fin 8 × Fin 8) (t : Fin 2) : Bool :=
  if t.val = 0 then corrSourceChunk ω.1 0 else corrSourceChunk ω.2 0

private def twoTargetChunk (ω : Fin 8 × Fin 8) (t : Fin 2) : Bool :=
  if t.val = 0 then corrTargetChunk ω.1 0 else corrTargetChunk ω.2 0

private def twoPCond (t : Fin 2) (_ : Fin t.val → Bool) (y : Bool) : ℝ :=
  if y then 1 / 4 else 3 / 4

private def twoPCondGiven (t : Fin 2) (_ : Fin t.val → Bool)
    (xPrefix : {s : Fin 2 // s.val ≤ t.val} → Bool) (y : Bool) : ℝ :=
  if xPrefix ⟨t, le_rfl⟩ == y then 2 / 3 else 1 / 3

private def oneStepPCond : (t : Fin 1) → (Fin t.val → Bool) → Bool → ℝ :=
  fun _ _ y ↦ if y then 1 / 4 else 3 / 4

private def oneStepPCondGiven :
    (t : Fin 1) → (Fin t.val → Bool) → ({s : Fin 1 // s.val ≤ t.val} → Bool) → Bool → ℝ :=
  fun _ _ x y ↦ if x ⟨0, Nat.zero_le _⟩ == y then 2 / 3 else 1 / 3

private def twoFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Fin 8 × Fin 8)) where
  seq k := if k = 0 then
      MeasurableSpace.comap (fun ω : Fin 8 × Fin 8 ↦ (twoSourceChunk ω 0, twoTargetChunk ω 0))
        inferInstance
    else ⊤
  mono' i j hij := by
    by_cases hj : j = 0
    · subst hj; obtain rfl := Nat.le_zero.1 hij; exact le_rfl
    · dsimp; rw [ite_eq_right hj]; exact le_top
  le' _ _ _ := MeasurableSet.of_discrete

private lemma twoFiltration_nontrivial : ⊥ < twoFiltration 0 ∧ twoFiltration 0 < ⊤ := by
  have h0 : twoFiltration 0 =
      MeasurableSpace.comap (fun ω : Fin 8 × Fin 8 ↦ (twoSourceChunk ω 0, twoTargetChunk ω 0))
        inferInstance := rfl
  rw [h0]
  refine ⟨lt_of_le_of_ne bot_le fun hbot ↦ ?_, lt_of_le_of_ne le_top fun htop ↦ ?_⟩
  · let S : Set (Fin 8 × Fin 8) :=
      (fun ω ↦ (twoSourceChunk ω 0, twoTargetChunk ω 0)) ⁻¹' {p : Bool × Bool | p.1 = true}
    have hS : MeasurableSet[⊥] S := by
      rw [hbot]; exact ⟨{p : Bool × Bool | p.1 = true}, MeasurableSet.of_discrete, rfl⟩
    rcases MeasurableSpace.measurableSet_bot_iff.1 hS with hEmpty | hUniv
    · have hmem : ((⟨4, by decide⟩ : Fin 8), (⟨0, by decide⟩ : Fin 8)) ∈ S := by
        change decide (4 ≤ (4 : ℕ)) = true; decide
      rw [hEmpty] at hmem; exact hmem
    · have hnot : ((⟨0, by decide⟩ : Fin 8), (⟨0, by decide⟩ : Fin 8)) ∉ S := by
        change ¬ (decide (4 ≤ (0 : ℕ)) = true); decide
      exact hnot (hUniv.symm ▸ Set.mem_univ _)
  · let ω₀ : Fin 8 × Fin 8 := (⟨0, by decide⟩, ⟨0, by decide⟩)
    let ω₁ : Fin 8 × Fin 8 := (⟨0, by decide⟩, ⟨1, by decide⟩)
    have hcomap : MeasurableSet[MeasurableSpace.comap
        (fun ω : Fin 8 × Fin 8 ↦ (twoSourceChunk ω 0, twoTargetChunk ω 0)) inferInstance]
        ({ω₀} : Set (Fin 8 × Fin 8)) := by rw [htop]; trivial
    obtain ⟨U, _, hU⟩ := hcomap
    have h0mem : (twoSourceChunk ω₀ 0, twoTargetChunk ω₀ 0) ∈ U := by
      have : ω₀ ∈ ({ω₀} : Set (Fin 8 × Fin 8)) := rfl; rwa [← hU] at this
    have h1mem : ω₁ ∈ ({ω₀} : Set (Fin 8 × Fin 8)) := by
      rw [← hU]; exact h0mem
    exact absurd (congrArg (fun p : Fin 8 × Fin 8 ↦ p.2.val) h1mem) (by decide)

private lemma twoTarget_strictPrefix_one (yPrev₁ : Fin (1 : Fin 2).val → Bool) (ω₁ ω₂ : Fin 8) :
    tokenStrictPrefix twoTargetChunk 1 (ω₁, ω₂) = yPrev₁ ↔
      corrTargetChunk ω₁ 0 = yPrev₁ ⟨0, Nat.zero_lt_one⟩ :=
  ⟨fun h ↦ congrFun h ⟨0, Nat.zero_lt_one⟩, fun h ↦ funext fun ⟨k, hk⟩ ↦ by
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact h⟩

private lemma twoTarget_refUncond (t : Fin 2) (yPrev : Fin t.val → Bool) (y : Bool) :
    refTokenCondProb twoTargetChunk (pFin8.prod pFin8) t yPrev y = 1 / 2 := by
  revert yPrev
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · intro yPrev₀
    rw [refTokenCondProb_def, map_real_singleton, map_real_singleton,
      show (fun ω : Fin 8 × Fin 8 ↦
          (tokenAt twoTargetChunk 0 ω, tokenStrictPrefix twoTargetChunk 0 ω)) ⁻¹' {(y, yPrev₀)} =
        {ω₁ : Fin 8 | corrTargetChunk ω₁ 0 = y} ×ˢ Set.univ from by
        ext ⟨ω₁, ω₂⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
          Set.mem_ofPred_eq, Set.mem_univ, and_true]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, finZero_fun_eq _ _⟩⟩,
      show (tokenStrictPrefix twoTargetChunk 0) ⁻¹' {yPrev₀} = Set.univ ×ˢ Set.univ from by
        ext ⟨ω₁, ω₂⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.univ_prod_univ,
          Set.mem_univ, iff_true]; exact finZero_fun_eq _ _,
      measureReal_prod_prod, measureReal_prod_prod, uniformFin8_corrTarget_real, probReal_univ]
    norm_num
  · intro yPrev₁
    rw [refTokenCondProb_def, map_real_singleton, map_real_singleton,
      show (fun ω : Fin 8 × Fin 8 ↦
          (tokenAt twoTargetChunk 1 ω, tokenStrictPrefix twoTargetChunk 1 ω)) ⁻¹' {(y, yPrev₁)} =
        {ω₁ : Fin 8 | corrTargetChunk ω₁ 0 = yPrev₁ ⟨0, Nat.zero_lt_one⟩} ×ˢ
          {ω₂ : Fin 8 | corrTargetChunk ω₂ 0 = y} from by
        ext ⟨ω₁, ω₂⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
          Set.mem_ofPred_eq]
        rw [twoTarget_strictPrefix_one yPrev₁ ω₁ ω₂, and_comm]; rfl,
      show (tokenStrictPrefix twoTargetChunk 1) ⁻¹' {yPrev₁} =
        {ω₁ : Fin 8 | corrTargetChunk ω₁ 0 = yPrev₁ ⟨0, Nat.zero_lt_one⟩} ×ˢ Set.univ from by
        ext ⟨ω₁, ω₂⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_ofPred_eq,
          Set.mem_univ, and_true]
        exact twoTarget_strictPrefix_one yPrev₁ ω₁ ω₂,
      measureReal_prod_prod, measureReal_prod_prod, uniformFin8_corrTarget_real,
      uniformFin8_corrTarget_real, probReal_univ]
    norm_num

private lemma twoSource_refGiven (t : Fin 2) (yPrev : Fin t.val → Bool)
    (xPrefix : {s : Fin 2 // s.val ≤ t.val} → Bool) (y : Bool) :
    refTokenCondProbGiven twoSourceChunk twoTargetChunk (pFin8.prod pFin8) t yPrev xPrefix y =
      if xPrefix ⟨t, le_rfl⟩ == y then 3 / 4 else 1 / 4 := by
  revert yPrev xPrefix
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · intro yPrev₀ xPrefix₀
    have hc0 : ∀ ω₁ ω₂ : Fin 8,
        tokenCausalPrefix twoSourceChunk (0 : Fin 2).val (ω₁, ω₂) = xPrefix₀ ↔
          corrSourceChunk ω₁ 0 = xPrefix₀ ⟨0, le_rfl⟩ := fun ω₁ ω₂ ↦
      ⟨fun h ↦ congrFun h ⟨0, le_rfl⟩, fun h ↦ funext fun ⟨s, hs⟩ ↦ by
        obtain rfl : s = 0 := Fin.ext (Nat.eq_zero_of_le_zero hs); exact h⟩
    rw [refTokenCondProbGiven_def, map_real_singleton, map_real_singleton,
      show (fun ω : Fin 8 × Fin 8 ↦ (tokenAt twoTargetChunk 0 ω,
          (tokenStrictPrefix twoTargetChunk 0 ω,
            tokenCausalPrefix twoSourceChunk (0 : Fin 2).val ω))) ⁻¹' {(y, (yPrev₀, xPrefix₀))} =
        {ω₁ : Fin 8 | corrTargetChunk ω₁ 0 = y ∧
          corrSourceChunk ω₁ 0 = xPrefix₀ ⟨0, le_rfl⟩} ×ˢ Set.univ from by
        ext ⟨ω₁, ω₂⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
          Set.mem_ofPred_eq, Set.mem_univ, and_true]
        rw [hc0 ω₁ ω₂]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, finZero_fun_eq _ _, h3⟩⟩,
      show (fun ω : Fin 8 × Fin 8 ↦ (tokenStrictPrefix twoTargetChunk 0 ω,
          tokenCausalPrefix twoSourceChunk (0 : Fin 2).val ω)) ⁻¹' {(yPrev₀, xPrefix₀)} =
        {ω₁ : Fin 8 | corrSourceChunk ω₁ 0 = xPrefix₀ ⟨0, le_rfl⟩} ×ˢ Set.univ from by
        ext ⟨ω₁, ω₂⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
          Set.mem_ofPred_eq, Set.mem_univ, and_true]
        rw [hc0 ω₁ ω₂]; exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨finZero_fun_eq _ _, h2⟩⟩,
      measureReal_prod_prod, measureReal_prod_prod, uniformFin8_corrPair_real,
      uniformFin8_corrSource_real, probReal_univ]
    split_ifs <;> norm_num
  · intro yPrev₁ xPrefix₁
    have hc1 : ∀ ω₁ ω₂ : Fin 8,
        tokenCausalPrefix twoSourceChunk (1 : Fin 2).val (ω₁, ω₂) = xPrefix₁ ↔
          corrSourceChunk ω₁ 0 = xPrefix₁ ⟨0, Nat.zero_le _⟩ ∧
            corrSourceChunk ω₂ 0 = xPrefix₁ ⟨1, le_rfl⟩ := fun ω₁ ω₂ ↦
      ⟨fun h ↦ ⟨congrFun h ⟨0, Nat.zero_le _⟩, congrFun h ⟨1, le_rfl⟩⟩,
        fun ⟨h0, h1⟩ ↦ funext fun ⟨⟨s, hs2⟩, hs1⟩ ↦ by
          rcases s with _ | _ | k
          · exact h0
          · exact h1
          · exact absurd hs2 (Nat.not_lt.2 (Nat.le_add_left 2 k))⟩
    have hne : (if xPrefix₁ ⟨0, Nat.zero_le _⟩ == yPrev₁ ⟨0, Nat.zero_lt_one⟩ then
        (3 / 8 : ℝ) else 1 / 8) ≠ 0 := by split_ifs <;> norm_num
    rw [refTokenCondProbGiven_def, map_real_singleton, map_real_singleton,
      show (fun ω : Fin 8 × Fin 8 ↦ (tokenAt twoTargetChunk 1 ω,
          (tokenStrictPrefix twoTargetChunk 1 ω,
            tokenCausalPrefix twoSourceChunk (1 : Fin 2).val ω))) ⁻¹' {(y, (yPrev₁, xPrefix₁))} =
        {ω₁ : Fin 8 | corrTargetChunk ω₁ 0 = yPrev₁ ⟨0, Nat.zero_lt_one⟩ ∧
            corrSourceChunk ω₁ 0 = xPrefix₁ ⟨0, Nat.zero_le _⟩} ×ˢ
          {ω₂ : Fin 8 | corrTargetChunk ω₂ 0 = y ∧
            corrSourceChunk ω₂ 0 = xPrefix₁ ⟨1, le_rfl⟩} from by
        ext ⟨ω₁, ω₂⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
          Set.mem_ofPred_eq]
        rw [twoTarget_strictPrefix_one yPrev₁ ω₁ ω₂, hc1 ω₁ ω₂]
        exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h2, h3⟩, ⟨h1, h4⟩⟩,
          fun ⟨⟨h2, h3⟩, ⟨h1, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩,
      show (fun ω : Fin 8 × Fin 8 ↦ (tokenStrictPrefix twoTargetChunk 1 ω,
          tokenCausalPrefix twoSourceChunk (1 : Fin 2).val ω)) ⁻¹' {(yPrev₁, xPrefix₁)} =
        {ω₁ : Fin 8 | corrTargetChunk ω₁ 0 = yPrev₁ ⟨0, Nat.zero_lt_one⟩ ∧
            corrSourceChunk ω₁ 0 = xPrefix₁ ⟨0, Nat.zero_le _⟩} ×ˢ
          {ω₂ : Fin 8 | corrSourceChunk ω₂ 0 = xPrefix₁ ⟨1, le_rfl⟩} from by
        ext ⟨ω₁, ω₂⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
          Set.mem_ofPred_eq]
        rw [twoTarget_strictPrefix_one yPrev₁ ω₁ ω₂, hc1 ω₁ ω₂]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩,
      measureReal_prod_prod, measureReal_prod_prod, uniformFin8_corrPair_real,
      uniformFin8_corrPair_real, uniformFin8_corrSource_real, mul_div_mul_left _ _ hne]
    split_ifs <;> norm_num

private lemma twoChunk_directedInfo_pos :
    0 < directedInfo twoSourceChunk twoTargetChunk (pFin8.prod pFin8) := by
  let P := pFin8.prod pFin8
  have h1 : AEMeasurable twoSourceChunk P := Measurable.of_discrete.aemeasurable
  have h2 : AEMeasurable twoTargetChunk P := Measurable.of_discrete.aemeasurable
  rw [directedInfo_def, Fin.sum_univ_two,
    ← integral_refPerTokenLogRatio_eq_condMutualInfo h1 h2 0,
    ← integral_refPerTokenLogRatio_eq_condMutualInfo h1 h2 1]
  have h0 : ∀ ω : Fin 8 × Fin 8, refPerTokenLogRatio twoSourceChunk twoTargetChunk P 0 ω =
      refPerTokenLogRatio corrSourceChunk corrTargetChunk pFin8 0 ω.1 := fun ω ↦ by
    rw [refPerTokenLogRatio_def, refPerTokenLogRatio_def, twoSource_refGiven,
      twoTarget_refUncond, corrSourceChunk_refGiven, corrTargetChunk_refUncond]; rfl
  have h1eq : ∀ ω : Fin 8 × Fin 8, refPerTokenLogRatio twoSourceChunk twoTargetChunk P 1 ω =
      refPerTokenLogRatio corrSourceChunk corrTargetChunk pFin8 0 ω.2 := fun ω ↦ by
    rw [refPerTokenLogRatio_def, refPerTokenLogRatio_def, twoSource_refGiven,
      twoTarget_refUncond, corrSourceChunk_refGiven, corrTargetChunk_refUncond]; rfl
  simp_rw [h0, h1eq]
  have hint0 :
      ∫ ω : Fin 8 × Fin 8, refPerTokenLogRatio corrSourceChunk corrTargetChunk pFin8 0 ω.1 ∂P =
        ∫ ω₁ : Fin 8, refPerTokenLogRatio corrSourceChunk corrTargetChunk pFin8 0 ω₁ ∂pFin8 := by
    dsimp only [P]; rw [integral_fun_fst, probReal_univ, one_smul]
  have hint1 :
      ∫ ω : Fin 8 × Fin 8, refPerTokenLogRatio corrSourceChunk corrTargetChunk pFin8 0 ω.2 ∂P =
        ∫ ω₂ : Fin 8, refPerTokenLogRatio corrSourceChunk corrTargetChunk pFin8 0 ω₂ ∂pFin8 := by
    dsimp only [P]; rw [integral_fun_snd, probReal_univ, one_smul]
  rw [hint0, hint1, integral_corrChunk_refPerTokenLogRatio_eq]
  have hlog : 0 < Real.log (27 / 16) := Real.log_pos (by norm_num)
  linarith

private def twoWitnessXi (k : ℕ) (ω : Fin 8 × Fin 8) : ℝ :=
  if hk : k < 2 then
    perTokenLogRatio twoPCond twoPCondGiven (twoSourceChunk ω) (twoTargetChunk ω) ⟨k, hk⟩ -
      ∫ ω', perTokenLogRatio twoPCond twoPCondGiven (twoSourceChunk ω') (twoTargetChunk ω')
        ⟨k, hk⟩ ∂(pFin8.prod pFin8)
  else 0

private def oneStepXi (ω : Fin 8) : ℝ :=
  perTokenLogRatio oneStepPCond oneStepPCondGiven (corrSourceChunk ω) (corrTargetChunk ω) 0 -
    ∫ ω', perTokenLogRatio oneStepPCond oneStepPCondGiven (corrSourceChunk ω')
      (corrTargetChunk ω') 0 ∂pFin8

private lemma twoWitnessXi_zero_eq : twoWitnessXi 0 = oneStepXi ∘ Prod.fst := by
  funext ω
  have hpt : ∀ ω' : Fin 8 × Fin 8,
      perTokenLogRatio twoPCond twoPCondGiven (twoSourceChunk ω') (twoTargetChunk ω') 0 =
        perTokenLogRatio oneStepPCond oneStepPCondGiven (corrSourceChunk ω'.1)
          (corrTargetChunk ω'.1) 0 := fun _ ↦ rfl
  have hint :
      ∫ ω' : Fin 8 × Fin 8,
          perTokenLogRatio twoPCond twoPCondGiven (twoSourceChunk ω') (twoTargetChunk ω') 0
            ∂(pFin8.prod pFin8) =
        ∫ ω₁' : Fin 8, perTokenLogRatio oneStepPCond oneStepPCondGiven (corrSourceChunk ω₁')
          (corrTargetChunk ω₁') 0 ∂pFin8 := by
    simp_rw [hpt]
    rw [integral_fun_fst (f := fun ω₁ ↦
      perTokenLogRatio oneStepPCond oneStepPCondGiven (corrSourceChunk ω₁) (corrTargetChunk ω₁)
        0), probReal_univ, one_smul]
  dsimp [twoWitnessXi, oneStepXi, Function.comp_apply]
  rw [hpt ω, hint]

private lemma twoWitnessXi_one_eq : twoWitnessXi 1 = oneStepXi ∘ Prod.snd := by
  funext ω
  have hpt : ∀ ω' : Fin 8 × Fin 8,
      perTokenLogRatio twoPCond twoPCondGiven (twoSourceChunk ω') (twoTargetChunk ω') 1 =
        perTokenLogRatio oneStepPCond oneStepPCondGiven (corrSourceChunk ω'.2)
          (corrTargetChunk ω'.2) 0 := fun _ ↦ rfl
  have hint :
      ∫ ω' : Fin 8 × Fin 8,
          perTokenLogRatio twoPCond twoPCondGiven (twoSourceChunk ω') (twoTargetChunk ω') 1
            ∂(pFin8.prod pFin8) =
        ∫ ω₂' : Fin 8, perTokenLogRatio oneStepPCond oneStepPCondGiven (corrSourceChunk ω₂')
          (corrTargetChunk ω₂') 0 ∂pFin8 := by
    simp_rw [hpt]
    rw [integral_fun_snd (f := fun ω₂ ↦
      perTokenLogRatio oneStepPCond oneStepPCondGiven (corrSourceChunk ω₂) (corrTargetChunk ω₂)
        0), probReal_univ, one_smul]
  dsimp [twoWitnessXi, oneStepXi, Function.comp_apply]
  rw [hpt ω, hint]

private lemma oneStepXi_hasSubgaussianMGF :
    HasSubgaussianMGF oneStepXi ((‖(3 : ℝ) - (-3)‖₊ / 2) ^ 2) pFin8 :=
  witness_hasSubgaussianMGF oneStepPCond oneStepPCondGiven
    (fun _ _ y ↦ by dsimp [oneStepPCond]; split_ifs <;> norm_num)
    (fun _ _ _ _ ↦ by dsimp [oneStepPCondGiven]; split_ifs <;> norm_num)

private lemma twoWitness_stronglyAdapted : StronglyAdapted twoFiltration twoWitnessXi := by
  intro k
  rcases k with _ | n
  · let g₀ : Bool × Bool → ℝ := fun p ↦
      (Real.log (if p.1 == p.2 then 2 / 3 else 1 / 3) -
        Real.log (if p.2 then 1 / 4 else 3 / 4)) -
      ∫ ω', perTokenLogRatio twoPCond twoPCondGiven (twoSourceChunk ω') (twoTargetChunk ω') 0
        ∂(pFin8.prod pFin8)
    have hcomp : twoWitnessXi 0 =
        g₀ ∘ (fun ω : Fin 8 × Fin 8 ↦ (twoSourceChunk ω 0, twoTargetChunk ω 0)) := by
      funext ω; dsimp [twoWitnessXi]; rfl
    rw [hcomp]
    exact StronglyMeasurable.of_discrete.comp_measurable (comap_measurable _)
  · dsimp [twoFiltration]
    exact measurable_from_top.stronglyMeasurable

private lemma twoWitness_hasCondSubgaussianMGF_one :
    HasCondSubgaussianMGF (twoFiltration 0) (twoFiltration.le 0) (twoWitnessXi 1)
      ((‖(3 : ℝ) - (-3)‖₊ / 2) ^ 2) (pFin8.prod pFin8) := by
  let P := pFin8.prod pFin8
  let σSq : ℝ≥0 := (‖(3 : ℝ) - (-3)‖₊ / 2) ^ 2
  have h_subG_one : HasSubgaussianMGF (twoWitnessXi 1) σSq P := by
    rw [twoWitnessXi_one_eq]
    have hmap : HasSubgaussianMGF oneStepXi σSq (P.map Prod.snd) := by
      dsimp only [P]; rw [measurePreserving_snd.map_eq]; exact oneStepXi_hasSubgaussianMGF
    exact hmap.of_map measurable_snd.aemeasurable
  have hindep_comap :
      Indep (MeasurableSpace.comap Prod.snd inferInstance)
        (MeasurableSpace.comap Prod.fst inferInstance) P :=
    (IndepFun_iff_Indep Prod.snd Prod.fst P).1
      (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).symm
  have hle_fst : twoFiltration 0 ≤ MeasurableSpace.comap Prod.fst inferInstance := by
    dsimp [twoFiltration]
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun ω₁ : Fin 8 ↦ (corrSourceChunk ω₁ 0, corrTargetChunk ω₁ 0)) Measurable.of_discrete rfl
  have hindep := indep_of_indep_of_le_right hindep_comap hle_fst
  refine Kernel.HasSubgaussianMGF.of_rat (fun _ ↦ by
      rw [condExpKernel_comp_trim (twoFiltration.le 0)]; exact Integrable.of_finite)
    (fun q ↦ ?_)
  let f : Fin 8 × Fin 8 → ℝ := fun ω ↦ Real.exp ((q : ℝ) * twoWitnessXi 1 ω)
  have hf_snd : StronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance] f := by
    have hcomp : f = (fun ω₂ : Fin 8 ↦ Real.exp ((q : ℝ) * oneStepXi ω₂)) ∘ Prod.snd := by
      funext ω; dsimp [f]; rw [twoWitnessXi_one_eq]; rfl
    rw [hcomp]
    exact StronglyMeasurable.of_discrete.comp_measurable (comap_measurable Prod.snd)
  have hce_trim : P[f | twoFiltration 0] =ᵐ[P.trim (twoFiltration.le 0)] fun _ ↦ P[f] :=
    StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable (twoFiltration.le 0)
      stronglyMeasurable_condExp stronglyMeasurable_const
      (MeasureTheory.condExp_indep_eq measurable_snd.comap_le (twoFiltration.le 0) hf_snd hindep)
  have hce_kernel :
      P[f | twoFiltration 0] =ᵐ[P.trim (twoFiltration.le 0)]
        fun ω' ↦ ∫ ω, f ω ∂(condExpKernel P (twoFiltration 0) ω') :=
    condExp_ae_eq_trim_integral_condExpKernel (twoFiltration.le 0) Integrable.of_finite
  filter_upwards [hce_kernel, hce_trim] with ω' hk ht
  exact (hk.symm.trans ht).trans_le (h_subG_one.mgf_le (q : ℝ))

/-- **Intended-domain non-vacuity witness for Theorem 3.2 (`estimator_consistency_high_prob`)**:
on the product uniform probability space `(Fin 8 × Fin 8, P₈ ⊗ P₈)` with $T_1 = T_2 = 2$,
correlated full-support binary chunks ($\mathrm{DI}_{1 \to 2} > 0$), a strictly intermediate causal
filtration $\bot < \mathcal{F}_0 < \top$, genuine normalized conditional distributions satisfying
support-guarded Assumption (A1) with $\varepsilon = 1 > 0$, non-vacuously proved conditional
sub-Gaussianity (`HasCondSubgaussianMGF (ℱ 0) (ℱ.le 0) (ξ 1) σSq P`) with variance proxy
$\sigma^2 = 9 > 0$ via Hoeffding's lemma, and $\delta = 1/2$, the headline high-probability
consistency bound holds. -/
theorem exists_nontrivial_estimator_consistency_high_prob :
    let P₈ := (PMF.uniformFintype (Fin 8)).toMeasure
    let P := P₈.prod P₈
    ∃ (C₁ : Fin 8 × Fin 8 → Fin 2 → Bool) (C₂ : Fin 8 × Fin 8 → Fin 2 → Bool)
      (pCond : (t : Fin 2) → (Fin t.val → Bool) → Bool → ℝ)
      (pCondGiven :
        (t : Fin 2) → (Fin t.val → Bool) → ({s : Fin 2 // s.val ≤ t.val} → Bool) → Bool → ℝ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 8 × Fin 8)))
      (ξ : ℕ → Fin 8 × Fin 8 → ℝ)
      (ε : ℝ) (σSq : ℝ≥0) (δ : ℝ),
      0 < directedInfo C₁ C₂ P ∧
      0 < ε ∧ 0 < (σSq : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
      ⊥ < ℱ 0 ∧ ℱ 0 < ⊤ ∧
      (∀ t yPrev y, 0 ≤ pCond t yPrev y) ∧
      (∀ t yPrev, ∑ y : Bool, pCond t yPrev y = 1) ∧
      (∀ t yPrev xPrefix y, 0 ≤ pCondGiven t yPrev xPrefix y) ∧
      (∀ t yPrev xPrefix, ∑ y : Bool, pCondGiven t yPrev xPrefix y = 1) ∧
      (∀ t yPrev y, 0 < refTokenCondProb C₂ P t yPrev y) ∧
      (∀ t yPrev xPrefix y, 0 < refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y) ∧
      (∀ t yPrev xPrefix y, 0 < refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y →
        0 < pCondGiven t yPrev xPrefix y ∧
          |Real.log (pCondGiven t yPrev xPrefix y) -
            Real.log (refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y)| ≤ ε) ∧
      (∀ t yPrev y, 0 < refTokenCondProb C₂ P t yPrev y →
        0 < pCond t yPrev y ∧
          |Real.log (pCond t yPrev y) - Real.log (refTokenCondProb C₂ P t yPrev y)| ≤ ε) ∧
      (∀ (k : ℕ) (hk : k < 2) (ω : Fin 8 × Fin 8),
        ξ k ω = perTokenLogRatio pCond pCondGiven (C₁ ω) (C₂ ω) ⟨k, hk⟩ -
          ∫ ω', perTokenLogRatio pCond pCondGiven (C₁ ω') (C₂ ω') ⟨k, hk⟩ ∂P) ∧
      StronglyAdapted ℱ ξ ∧
      HasSubgaussianMGF (ξ 0) σSq P ∧
      HasCondSubgaussianMGF (ℱ 0) (ℱ.le 0) (ξ 1) σSq P ∧
      1 - δ ≤ P.real {ω |
        |empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω) -
          (2 : ℝ)⁻¹ * directedInfo C₁ C₂ P| ≤
        ε + Real.sqrt (2 * (σSq : ℝ) * Real.log (2 / δ) / (2 : ℝ))} := by
  intro P₈ P
  let σSq : ℝ≥0 := (‖(3 : ℝ) - (-3)‖₊ / 2) ^ 2
  have hpCond_nonneg : ∀ t yPrev y, 0 ≤ twoPCond t yPrev y := fun _ _ y ↦ by
    dsimp [twoPCond]; split_ifs <;> norm_num
  have hpCond_sum : ∀ t yPrev, ∑ y : Bool, twoPCond t yPrev y = 1 := fun _ _ ↦ by
    rw [Fintype.univ_bool, Finset.sum_pair (by decide)]; dsimp [twoPCond]; norm_num
  have hpCondGiven_nonneg : ∀ t yPrev xPrefix y, 0 ≤ twoPCondGiven t yPrev xPrefix y :=
    fun _ _ _ _ ↦ by dsimp [twoPCondGiven]; split_ifs <;> norm_num
  have hpCondGiven_sum : ∀ t yPrev xPrefix, ∑ y : Bool, twoPCondGiven t yPrev xPrefix y = 1 :=
    fun t _ x ↦ by dsimp [twoPCondGiven]; exact sum_bool_ite_beq (x ⟨t, le_rfl⟩) (by norm_num)
  have hsuppU : ∀ t yPrev y, 0 < refTokenCondProb twoTargetChunk P t yPrev y := fun t yPrev y ↦ by
    dsimp only [P, P₈]; rw [twoTarget_refUncond]; norm_num
  have hsuppG : ∀ t yPrev xPrefix y,
      0 < refTokenCondProbGiven twoSourceChunk twoTargetChunk P t yPrev xPrefix y :=
    fun t yPrev xPrefix y ↦ by
      dsimp only [P, P₈]; rw [twoSource_refGiven]; split_ifs <;> norm_num
  have hA1Given : ∀ (t : Fin 2) (yPrev : Fin t.val → Bool)
      (xPrefix : {s : Fin 2 // s.val ≤ t.val} → Bool) (y : Bool),
      0 < refTokenCondProbGiven twoSourceChunk twoTargetChunk P t yPrev xPrefix y →
        0 < twoPCondGiven t yPrev xPrefix y ∧
          |Real.log (twoPCondGiven t yPrev xPrefix y) -
            Real.log (refTokenCondProbGiven twoSourceChunk twoTargetChunk
              P t yPrev xPrefix y)| ≤ 1 := fun t yPrev xPrefix y _ ↦ by
    refine ⟨by dsimp [twoPCondGiven]; split_ifs <;> norm_num, ?_⟩
    dsimp only [P, P₈]; rw [twoSource_refGiven]; dsimp [twoPCondGiven]; split_ifs <;>
      exact log_div_abs_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hA1Uncond : ∀ (t : Fin 2) (yPrev : Fin t.val → Bool) (y : Bool),
      0 < refTokenCondProb twoTargetChunk P t yPrev y →
        0 < twoPCond t yPrev y ∧
          |Real.log (twoPCond t yPrev y) - Real.log (refTokenCondProb twoTargetChunk P t yPrev y)| ≤
            1 := fun t yPrev y _ ↦ by
    refine ⟨by dsimp [twoPCond]; split_ifs <;> norm_num, ?_⟩
    dsimp only [P, P₈]; rw [twoTarget_refUncond]; dsimp [twoPCond]; split_ifs <;>
      exact log_div_abs_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hξ : ∀ (k : ℕ) (hk : k < 2) (ω : Fin 8 × Fin 8),
      twoWitnessXi k ω =
        perTokenLogRatio twoPCond twoPCondGiven (twoSourceChunk ω) (twoTargetChunk ω) ⟨k, hk⟩ -
          ∫ ω', perTokenLogRatio twoPCond twoPCondGiven (twoSourceChunk ω') (twoTargetChunk ω')
            ⟨k, hk⟩ ∂P := fun k hk ω ↦ by dsimp [twoWitnessXi]; rw [dite_eq_left hk]
  have h0 : HasSubgaussianMGF (twoWitnessXi 0) σSq P := by
    rw [twoWitnessXi_zero_eq]
    have hmap : HasSubgaussianMGF oneStepXi σSq (P.map Prod.fst) := by
      dsimp only [P, P₈]; rw [measurePreserving_fst.map_eq]; exact oneStepXi_hasSubgaussianMGF
    exact hmap.of_map measurable_fst.aemeasurable
  have h_subG : ∀ k < 2 - 1, HasCondSubgaussianMGF (twoFiltration k) (twoFiltration.le k)
      (twoWitnessXi (k + 1)) σSq P := fun k hk ↦ by
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact twoWitness_hasCondSubgaussianMGF_one
  have hσ_pos : 0 < (σSq : ℝ) := by dsimp [σSq]; norm_num
  have hHP := estimator_consistency_high_prob
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    hpCond_nonneg hpCond_sum hpCondGiven_nonneg hpCondGiven_sum hA1Given hA1Uncond
    hσ_pos hξ twoWitness_stronglyAdapted h0 h_subG (δ := 1 / 2) (by norm_num) (by norm_num)
  rw [show ((2 : ℕ) : ℝ) = 2 from by norm_num] at hHP
  exact ⟨twoSourceChunk, twoTargetChunk, twoPCond, twoPCondGiven, twoFiltration, twoWitnessXi,
    1, σSq, 1 / 2, twoChunk_directedInfo_pos, by norm_num, hσ_pos, by norm_num, by norm_num,
    twoFiltration_nontrivial.1, twoFiltration_nontrivial.2,
    hpCond_nonneg, hpCond_sum, hpCondGiven_nonneg, hpCondGiven_sum,
    hsuppU, hsuppG, hA1Given, hA1Uncond, hξ, twoWitness_stronglyAdapted, h0,
    twoWitness_hasCondSubgaussianMGF_one, hHP⟩

end TwoStepWitness

end Papers.arxiv_2510_00079
