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
# Bare-(A1)+(A2) Counterexample for Estimator Consistency (Theorem 3.2)

Constructs `exists_counterexample_consistency_bare_A1_A2`: for every $T \ge 2$, a finite
probability space exhibiting positive directed-information rate ($\ge \frac{1}{16}\log(27/16)$),
exact full-support model match under support-guarded (A1) ($\varepsilon = 0$), and both
unconditional and conditional sub-Gaussian centering under Assumption (A2) ($\sigma^2 = 9$), where
the empirical estimator fails to concentrate around the directed-information rate with probability
at least $1/2$ because conditional-mean constancy fails across prefixes.

## Main declarations

- `Papers.arxiv_2510_00079.exists_counterexample_consistency_bare_A1_A2`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2510_00079

section CounterexampleHelpers

private abbrev pFin8 : Measure (Fin 8) := (PMF.uniformFintype (Fin 8)).toMeasure

private abbrev pBool : Measure Bool := (PMF.uniformFintype Bool).toMeasure

private abbrev pPi (m : ℕ) : Measure (Fin m → Fin 8) := Measure.pi fun _ : Fin m ↦ pFin8

private abbrev pCounter (n : ℕ) : Measure (Bool × (Fin (n + 1) → Fin 8)) :=
  pBool.prod (pPi (n + 1))

private abbrev pRest (n : ℕ) : Measure (Bool × (Fin n → Fin 8)) :=
  pBool.prod (pPi n)

private def corrSourceChunk (ω : Fin 8) (_ : Fin 1) : Bool := decide (4 ≤ ω.val)

private def corrTargetChunk (ω : Fin 8) (_ : Fin 1) : Bool := decide (ω.val = 3 ∨ 5 ≤ ω.val)

private def indepTarget (ω : Fin 8) : Bool := decide (ω.val % 4 < 2)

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

private lemma uniformBool_real_singleton (b : Bool) : pBool.real {b} = 1 / 2 := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_bool]
  norm_num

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

private lemma uniformFin8_indepTarget_real (y : Bool) :
    pFin8.real {ω : Fin 8 | indepTarget ω = y} = 1 / 2 := by
  rw [uniformFin8_real_set indepTarget y]
  cases y <;> norm_num [
    show (Finset.univ.filter (fun ω : Fin 8 ↦ indepTarget ω = false)).card = 4 from by decide,
    show (Finset.univ.filter (fun ω : Fin 8 ↦ indepTarget ω = true)).card = 4 from by decide]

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

private lemma uniformFin8_indepPair_real (x y : Bool) :
    pFin8.real {ω : Fin 8 | indepTarget ω = y ∧ corrSourceChunk ω 0 = x} = 1 / 4 := by
  rw [uniformFin8_pair_real indepTarget (fun ω ↦ corrSourceChunk ω 0) x y]
  cases x <;> cases y <;> norm_num [
    show (Finset.univ.filter (fun ω : Fin 8 ↦
      indepTarget ω = false ∧ corrSourceChunk ω 0 = false)).card = 2 from by decide,
    show (Finset.univ.filter (fun ω : Fin 8 ↦
      indepTarget ω = true ∧ corrSourceChunk ω 0 = false)).card = 2 from by decide,
    show (Finset.univ.filter (fun ω : Fin 8 ↦
      indepTarget ω = false ∧ corrSourceChunk ω 0 = true)).card = 2 from by decide,
    show (Finset.univ.filter (fun ω : Fin 8 ↦
      indepTarget ω = true ∧ corrSourceChunk ω 0 = true)).card = 2 from by decide]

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
  rw [directedInfo_def, Fin.sum_univ_one]
  have hcm : condMutualInfoRVReal (tokenCausalPrefix corrSourceChunk (0 : Fin 1).val)
      (tokenAt corrTargetChunk 0) (tokenStrictPrefix corrTargetChunk 0) pFin8 =
      ∫ ω : Fin 8, refPerTokenLogRatio corrSourceChunk corrTargetChunk pFin8 0 ω ∂pFin8 :=
    (integral_refPerTokenLogRatio_eq_condMutualInfo h1 h2 0).symm
  rw [hcm, integral_fintype (μ := pFin8) Integrable.of_finite]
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
  rw [integral_refPerTokenLogRatio_eq_condMutualInfo h1 h2 0,
    ← Fin.sum_univ_one (f := fun t : Fin 1 ↦ condMutualInfoRVReal
      (tokenCausalPrefix corrSourceChunk t.val) (tokenAt corrTargetChunk t)
      (tokenStrictPrefix corrTargetChunk t) pFin8),
    ← directedInfo_def]
  exact corrChunk_directedInfo_eq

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
  let xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁ := fun s ↦ x s.1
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

private lemma sum_bool_ite_beq (x : Bool) {a b : ℝ} (hab : a + b = 1) :
    ∑ y : Bool, (if x == y then a else b) = 1 := by
  rw [Fintype.univ_bool, Finset.sum_pair (by decide)]
  cases x
  · rw [ite_eq_right (by decide : ¬((false == true) = true)),
      ite_eq_left (by decide : (false == false) = true)]; linarith
  · rw [ite_eq_left (by decide : (true == true) = true),
      ite_eq_right (by decide : ¬((true == false) = true))]; linarith

end CounterexampleHelpers

section BareA1A2Counterexample

private def ceSource (n : ℕ) (ω : Bool × (Fin (n + 1) → Fin 8)) (t : Fin (n + 1)) : Bool :=
  if t.val = 0 then false else corrSourceChunk (ω.2 t) 0

private def ceTarget (n : ℕ) (ω : Bool × (Fin (n + 1) → Fin 8)) (t : Fin (n + 1)) : Bool :=
  if t.val = 0 then ω.1 else if ω.1 then corrTargetChunk (ω.2 t) 0 else indepTarget (ω.2 t)

private def cePCond (n : ℕ) : (t : Fin (n + 1)) → (Fin t.val → Bool) → Bool → ℝ :=
  fun _ _ _ ↦ 1 / 2

private def cePCondGiven (n : ℕ) :
    (t : Fin (n + 1)) → (Fin t.val → Bool) →
      ({s : Fin (n + 1) // s.val ≤ t.val} → Bool) → Bool → ℝ :=
  fun t yPrev xPrefix y ↦
    if hk : t.val = 0 then 1 / 2
    else if yPrev ⟨0, Nat.pos_of_ne_zero hk⟩ then
      (if xPrefix ⟨t, le_rfl⟩ == y then 3 / 4 else 1 / 4)
    else 1 / 2

private def counterEquiv (n : ℕ) (t : Fin (n + 1)) :
    (Bool × (Fin (n + 1) → Fin 8)) ≃ᵐ ((Bool × (Fin n → Fin 8)) × Fin 8) :=
  ((MeasurableEquiv.refl Bool).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Fin 8) t)).trans
    (((MeasurableEquiv.refl Bool).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)

private lemma counterEquiv_fst_apply (n : ℕ) (t : Fin (n + 1))
    (ω : Bool × (Fin (n + 1) → Fin 8)) :
    (counterEquiv n t ω).1 = (ω.1, fun j ↦ ω.2 (t.succAbove j)) := rfl

private lemma counterEquiv_snd_apply (n : ℕ) (t : Fin (n + 1))
    (ω : Bool × (Fin (n + 1) → Fin 8)) :
    (counterEquiv n t ω).2 = ω.2 t := rfl

private lemma counterEquiv_measurePreserving (n : ℕ) (t : Fin (n + 1)) :
    MeasurePreserving (counterEquiv n t) (pCounter n) ((pRest n).prod pFin8) := by
  have h1 : MeasurePreserving
      (Prod.map id ⇑(MeasurableEquiv.piFinSuccAbove (fun _ ↦ Fin 8) t))
      (pCounter n) (pBool.prod (pFin8.prod (pPi n))) :=
    (MeasurePreserving.id pBool).prod (measurePreserving_piFinSuccAbove (fun _ ↦ pFin8) t)
  have h2 : MeasurePreserving
      (Prod.map id (Prod.swap : Fin 8 × (Fin n → Fin 8) → (Fin n → Fin 8) × Fin 8))
      (pBool.prod (pFin8.prod (pPi n))) (pBool.prod ((pPi n).prod pFin8)) :=
    (MeasurePreserving.id pBool).prod (Measure.measurePreserving_swap (μ := pFin8) (ν := pPi n))
  have hassoc := measurePreserving_prodAssoc pBool (pPi n) pFin8
  have h3 : MeasurePreserving
      ⇑(MeasurableEquiv.prodAssoc (α := Bool) (β := Fin n → Fin 8) (γ := Fin 8)).symm
      (pBool.prod ((pPi n).prod pFin8)) ((pRest n).prod pFin8) :=
    ⟨MeasurableEquiv.prodAssoc.symm.measurable,
      ((MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq _).1 hassoc.map_eq).symm⟩
  refine ⟨(counterEquiv n t).measurable, ?_⟩
  rw [show (⇑(counterEquiv n t) : Bool × (Fin (n + 1) → Fin 8) → _) =
      ⇑(MeasurableEquiv.prodAssoc (α := Bool) (β := Fin n → Fin 8) (γ := Fin 8)).symm ∘
        (Prod.map id Prod.swap ∘ Prod.map id
          ⇑(MeasurableEquiv.piFinSuccAbove (fun _ ↦ Fin 8) t)) from funext fun ⟨_, _⟩ ↦ rfl]
  exact (h3.comp (h2.comp h1)).map_eq

private lemma counterEquiv_rect_real (n : ℕ) (t : Fin (n + 1))
    (S₁ : Set (Bool × (Fin n → Fin 8))) (S₂ : Set (Fin 8)) :
    (pCounter n).real (counterEquiv n t ⁻¹' (S₁ ×ˢ S₂)) = (pRest n).real S₁ * pFin8.real S₂ := by
  rw [Measure.real, ← Measure.map_apply (counterEquiv n t).measurable MeasurableSet.of_discrete,
    (counterEquiv_measurePreserving n t).map_eq, ← Measure.real, measureReal_prod_prod]

private lemma pRest_singleton_pos (n : ℕ) (u : Bool × (Fin n → Fin 8)) :
    0 < (pRest n).real {u} := by
  rcases u with ⟨b, g⟩
  rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton,
    ENNReal.toReal_mul, ENNReal.toReal_prod]
  have hb : 0 < (pBool {b}).toReal := by rw [← Measure.real, uniformBool_real_singleton]; norm_num
  have hf : ∀ i : Fin n, 0 < (pFin8 {g i}).toReal := fun i ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]; norm_num
  exact mul_pos hb (Finset.prod_pos fun i _ ↦ hf i)

private def ceTargetPrefix (n : ℕ) (t : Fin (n + 1)) (u : Bool × (Fin n → Fin 8))
    (s : Fin t.val) : Bool :=
  ceTarget n (u.1, Fin.insertNth (α := fun _ ↦ Fin 8) t 0 u.2) ⟨s.val, s.isLt.trans t.isLt⟩

private lemma ceTargetPrefix_eq_of_lt {n : ℕ} (t : Fin (n + 1))
    (ω : Bool × (Fin (n + 1) → Fin 8)) (s : Fin t.val) :
    tokenStrictPrefix (ceTarget n) t ω s = ceTargetPrefix n t (counterEquiv n t ω).1 s := by
  let s' : Fin (n + 1) := ⟨s.val, s.isLt.trans t.isLt⟩
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt s.isLt : s' ≠ t)
  have hcoord :
      (Fin.insertNth (α := fun _ ↦ Fin 8) t 0 (counterEquiv n t ω).1.2) s' = ω.2 s' := by
    rw [← hj, Fin.insertNth_apply_succAbove, counterEquiv_fst_apply]
  rw [tokenStrictPrefix_apply]; dsimp [ceTargetPrefix, ceTarget]
  rw [hcoord, counterEquiv_fst_apply]

private lemma ceSourcePrefix_eq_of_lt {n : ℕ} (t : Fin (n + 1))
    (ω : Bool × (Fin (n + 1) → Fin 8)) (s : Fin (n + 1)) (hs : s.val < t.val) :
    ceSource n ω s =
      ceSource n ((counterEquiv n t ω).1.1,
        Fin.insertNth (α := fun _ ↦ Fin 8) t 0 (counterEquiv n t ω).1.2) s := by
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt hs)
  have hcoord :
      (Fin.insertNth (α := fun _ ↦ Fin 8) t 0 (counterEquiv n t ω).1.2) s = ω.2 s := by
    rw [← hj, Fin.insertNth_apply_succAbove, counterEquiv_fst_apply]
  dsimp [ceSource]; rw [hcoord]

private lemma ce_refUncond_zero (n : ℕ) (yPrev : Fin (0 : Fin (n + 1)).val → Bool) (y : Bool) :
    refTokenCondProb (ceTarget n) (pCounter n) 0 yPrev y = 1 / 2 := by
  rw [refTokenCondProb_def, map_real_singleton, map_real_singleton,
    show (fun ω ↦ (tokenAt (ceTarget n) 0 ω, tokenStrictPrefix (ceTarget n) 0 ω)) ⁻¹'
        {(y, yPrev)} = ({y} : Set Bool) ×ˢ Set.univ from by
      ext ⟨b, f⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
        Set.mem_univ, and_true]
      rw [tokenAt_apply]; dsimp [ceTarget]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, finZero_fun_eq _ _⟩⟩,
    show (tokenStrictPrefix (ceTarget n) 0) ⁻¹' {yPrev} = Set.univ ×ˢ Set.univ from by
      ext ⟨b, f⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.univ_prod_univ,
        Set.mem_univ, iff_true]; exact finZero_fun_eq _ _,
    measureReal_prod_prod, measureReal_prod_prod, uniformBool_real_singleton,
    probReal_univ, probReal_univ]
  norm_num

private lemma ce_refUncond (n : ℕ) (t : Fin (n + 1)) (yPrev : Fin t.val → Bool) (y : Bool) :
    refTokenCondProb (ceTarget n) (pCounter n) t yPrev y = 1 / 2 := by
  by_cases ht0 : t.val = 0
  · obtain rfl : t = 0 := Fin.ext (ht0.trans (Fin.val_zero _).symm)
    exact ce_refUncond_zero n yPrev y
  · let b₀ : Bool := yPrev ⟨0, Nat.pos_of_ne_zero ht0⟩
    let S_prev : Set (Bool × (Fin n → Fin 8)) := {u | ceTargetPrefix n t u = yPrev}
    have hpre_eq : ∀ ω, tokenStrictPrefix (ceTarget n) t ω = yPrev ↔
        (counterEquiv n t ω).1 ∈ S_prev := fun ω ↦ by
      simp only [S_prev, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ by ext s; rw [← ceTargetPrefix_eq_of_lt t ω s, h],
        fun h ↦ by ext s; rw [ceTargetPrefix_eq_of_lt t ω s, h]⟩
    have hb0_eq : ∀ {u}, u ∈ S_prev → u.1 = b₀ := fun {u} hu ↦
      congrFun hu ⟨0, Nat.pos_of_ne_zero ht0⟩
    have hnum_set :
        (fun ω ↦ (tokenAt (ceTarget n) t ω, tokenStrictPrefix (ceTarget n) t ω)) ⁻¹' {(y, yPrev)} =
          counterEquiv n t ⁻¹'
            (S_prev ×ˢ {x : Fin 8 | (if b₀ then corrTargetChunk x 0 else indepTarget x) = y}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
        Set.mem_ofPred_eq, counterEquiv_snd_apply]
      rw [hpre_eq ω]
      constructor
      · rintro ⟨hy, hu⟩
        have hb : ω.1 = b₀ := hb0_eq hu
        rw [tokenAt_apply] at hy; dsimp [ceTarget] at hy; rw [ite_eq_right ht0, hb] at hy
        exact ⟨hu, hy⟩
      · rintro ⟨hu, hx⟩
        have hb : ω.1 = b₀ := hb0_eq hu
        refine ⟨?_, hu⟩
        rw [tokenAt_apply]; dsimp [ceTarget]; rw [ite_eq_right ht0, hb]; exact hx
    have hden_set : (tokenStrictPrefix (ceTarget n) t) ⁻¹' {yPrev} =
        counterEquiv n t ⁻¹' (S_prev ×ˢ Set.univ) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_univ,
        and_true]; exact hpre_eq ω
    let f₀ : Fin (n + 1) → Fin 8 := fun k ↦ if hk : k.val < t.val then
      if b₀ then (if yPrev ⟨k.val, hk⟩ then ⟨3, by decide⟩ else ⟨2, by decide⟩)
      else (if yPrev ⟨k.val, hk⟩ then ⟨0, by decide⟩ else ⟨2, by decide⟩) else ⟨0, by decide⟩
    have hu₀ : (counterEquiv n t (b₀, f₀)).1 ∈ S_prev := by
      rw [← hpre_eq (b₀, f₀)]; ext s; rw [tokenStrictPrefix_apply]; dsimp [ceTarget]
      by_cases hs0 : s.val = 0
      · rw [ite_eq_left hs0]; exact congrArg yPrev (Fin.ext hs0.symm)
      · rw [ite_eq_right hs0]; dsimp [f₀]; rw [dite_eq_left s.isLt]
        cases hb : b₀ <;> cases hy : yPrev s <;> simp [corrTargetChunk, indepTarget]
    have hS_ne : (pRest n).real S_prev ≠ 0 :=
      ((pRest_singleton_pos n _).trans_le (measureReal_mono (Set.singleton_subset_iff.2 hu₀))).ne'
    have hP8 : pFin8.real
        {x : Fin 8 | (if b₀ then corrTargetChunk x 0 else indepTarget x) = y} = 1 / 2 := by
      cases hb : b₀
      · simp [uniformFin8_indepTarget_real y]
      · simp [uniformFin8_corrTarget_real y]
    rw [refTokenCondProb_def, map_real_singleton, map_real_singleton, hnum_set, hden_set,
      counterEquiv_rect_real, counterEquiv_rect_real, hP8, probReal_univ,
      mul_div_mul_left _ _ hS_ne, div_one]

private lemma ce_refGiven_zero (n : ℕ) (yPrev : Fin (0 : Fin (n + 1)).val → Bool)
    (xPrefix : {s : Fin (n + 1) // s.val ≤ (0 : Fin (n + 1)).val} → Bool) (y : Bool)
    (hpos : 0 < refTokenCondProbGiven (ceSource n) (ceTarget n) (pCounter n) 0 yPrev xPrefix y) :
    refTokenCondProbGiven (ceSource n) (ceTarget n) (pCounter n) 0 yPrev xPrefix y =
      cePCondGiven n 0 yPrev xPrefix y := by
  have hx0 : xPrefix ⟨0, le_rfl⟩ = false := by
    by_contra hxtrue
    have hx1 : xPrefix ⟨0, le_rfl⟩ = true := Bool.eq_true_of_not_eq_false hxtrue
    have hempty :
        (fun ω : Bool × (Fin (n + 1) → Fin 8) ↦ (tokenAt (ceTarget n) 0 ω,
          (tokenStrictPrefix (ceTarget n) 0 ω,
            tokenCausalPrefix (ceSource n) (0 : Fin (n + 1)).val ω))) ⁻¹'
          {(y, (yPrev, xPrefix))} = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro _ _ hxp; have hcon := congrFun hxp ⟨0, le_rfl⟩
      rw [tokenCausalPrefix_apply] at hcon; dsimp [ceSource] at hcon
      exact Bool.false_ne_true (hcon.trans hx1)
    rw [refTokenCondProbGiven_def, map_real_singleton, hempty, measureReal_empty, zero_div] at hpos
    exact lt_irrefl 0 hpos
  have hc0 : ∀ ω, tokenCausalPrefix (ceSource n) (0 : Fin (n + 1)).val ω = xPrefix := fun ω ↦ by
    ext ⟨s, hs⟩; rw [Fin.val_zero] at hs
    obtain rfl : s = 0 := Fin.ext ((Nat.eq_zero_of_le_zero hs).trans (Fin.val_zero _).symm)
    rw [tokenCausalPrefix_apply]; dsimp [ceSource]; exact hx0.symm
  rw [refTokenCondProbGiven_def, map_real_singleton, map_real_singleton,
    show (fun ω : Bool × (Fin (n + 1) → Fin 8) ↦ (tokenAt (ceTarget n) 0 ω,
        (tokenStrictPrefix (ceTarget n) 0 ω,
          tokenCausalPrefix (ceSource n) (0 : Fin (n + 1)).val ω))) ⁻¹'
        {(y, (yPrev, xPrefix))} = ({y} : Set Bool) ×ˢ Set.univ from by
      ext ⟨b, f⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
        Set.mem_univ, and_true]
      rw [tokenAt_apply]; dsimp [ceTarget]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, finZero_fun_eq _ _, hc0 (b, f)⟩⟩,
    show (fun ω : Bool × (Fin (n + 1) → Fin 8) ↦ (tokenStrictPrefix (ceTarget n) 0 ω,
        tokenCausalPrefix (ceSource n) (0 : Fin (n + 1)).val ω)) ⁻¹' {(yPrev, xPrefix)} =
      Set.univ ×ˢ Set.univ from by
      ext ⟨b, f⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
        Set.univ_prod_univ, Set.mem_univ, iff_true]; exact ⟨finZero_fun_eq _ _, hc0 (b, f)⟩,
    measureReal_prod_prod, measureReal_prod_prod, uniformBool_real_singleton,
    probReal_univ, probReal_univ]
  dsimp [cePCondGiven]; norm_num

private lemma ce_refGiven_at_pos (n : ℕ) (t : Fin (n + 1)) (yPrev : Fin t.val → Bool)
    (xPrefix : {s : Fin (n + 1) // s.val ≤ t.val} → Bool) (y : Bool)
    (hpos : 0 < refTokenCondProbGiven (ceSource n) (ceTarget n) (pCounter n) t yPrev xPrefix y) :
    refTokenCondProbGiven (ceSource n) (ceTarget n) (pCounter n) t yPrev xPrefix y =
      cePCondGiven n t yPrev xPrefix y := by
  by_cases ht0 : t.val = 0
  · obtain rfl : t = 0 := Fin.ext (ht0.trans (Fin.val_zero _).symm)
    exact ce_refGiven_zero n yPrev xPrefix y hpos
  · let b₀ : Bool := yPrev ⟨0, Nat.pos_of_ne_zero ht0⟩
    let S_cond : Set (Bool × (Fin n → Fin 8)) := {u | ceTargetPrefix n t u = yPrev ∧
      ∀ s : {s : Fin (n + 1) // s.val < t.val},
        ceSource n (u.1, Fin.insertNth (α := fun _ ↦ Fin 8) t 0 u.2) s.1 =
          xPrefix ⟨s.1, s.2.le⟩}
    let T_x : Set (Fin 8) := {x | corrSourceChunk x 0 = xPrefix ⟨t, le_rfl⟩}
    let T_xy : Set (Fin 8) :=
      {x | (if b₀ then corrTargetChunk x 0 else indepTarget x) = y ∧
        corrSourceChunk x 0 = xPrefix ⟨t, le_rfl⟩}
    have hpre_cond : ∀ ω, (tokenStrictPrefix (ceTarget n) t ω = yPrev ∧
        tokenCausalPrefix (ceSource n) t.val ω = xPrefix) ↔
        (counterEquiv n t ω).1 ∈ S_cond ∧ (counterEquiv n t ω).2 ∈ T_x := fun ω ↦ by
      simp only [S_cond, T_x, Set.mem_ofPred_eq, counterEquiv_snd_apply]
      constructor
      · rintro ⟨hy, hx⟩
        refine ⟨⟨by ext s; rw [← ceTargetPrefix_eq_of_lt t ω s, hy], fun ⟨s, hs⟩ ↦ by
            rw [← ceSourcePrefix_eq_of_lt t ω s hs]; exact congrFun hx ⟨s, hs.le⟩⟩, ?_⟩
        have ht := congrFun hx ⟨t, le_rfl⟩
        rw [tokenCausalPrefix_apply] at ht; dsimp [ceSource] at ht; rw [ite_eq_right ht0] at ht
        exact ht
      · rintro ⟨⟨hy, hxs⟩, hxt⟩
        refine ⟨by ext s; rw [ceTargetPrefix_eq_of_lt t ω s, hy], funext fun ⟨s, hs⟩ ↦ ?_⟩
        rw [tokenCausalPrefix_apply]
        by_cases hlt : s.val < t.val
        · rw [ceSourcePrefix_eq_of_lt t ω s hlt]; exact hxs ⟨s, hlt⟩
        · obtain rfl : s = t := Fin.ext (le_antisymm hs (Nat.not_lt.1 hlt))
          dsimp [ceSource]; rw [ite_eq_right ht0]; exact hxt
    have hb0_eq : ∀ {u}, u ∈ S_cond → u.1 = b₀ := fun {u} hu ↦
      congrFun hu.1 ⟨0, Nat.pos_of_ne_zero ht0⟩
    have hnum_set :
        (fun ω ↦ (tokenAt (ceTarget n) t ω,
          (tokenStrictPrefix (ceTarget n) t ω, tokenCausalPrefix (ceSource n) t.val ω))) ⁻¹'
            {(y, (yPrev, xPrefix))} = counterEquiv n t ⁻¹' (S_cond ×ˢ T_xy) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod]
      constructor
      · rintro ⟨hy, hpair⟩
        obtain ⟨hu, hx⟩ := (hpre_cond ω).1 hpair
        have hb : ω.1 = b₀ := hb0_eq hu
        rw [tokenAt_apply] at hy; dsimp [ceTarget] at hy; rw [ite_eq_right ht0, hb] at hy
        exact ⟨hu, hy, hx⟩
      · rintro ⟨hu, hy, hx⟩
        have hb : ω.1 = b₀ := hb0_eq hu
        refine ⟨?_, (hpre_cond ω).2 ⟨hu, hx⟩⟩
        rw [tokenAt_apply]; dsimp [ceTarget]; rw [ite_eq_right ht0, hb]; exact hy
    have hden_set :
        (fun ω ↦ (tokenStrictPrefix (ceTarget n) t ω,
          tokenCausalPrefix (ceSource n) t.val ω)) ⁻¹' {(yPrev, xPrefix)} =
          counterEquiv n t ⁻¹' (S_cond ×ˢ T_x) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod]
      exact hpre_cond ω
    rw [refTokenCondProbGiven_def, map_real_singleton, map_real_singleton, hnum_set, hden_set,
      counterEquiv_rect_real, counterEquiv_rect_real] at hpos ⊢
    have hS_ne : (pRest n).real S_cond ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, zero_div] at hpos; exact lt_irrefl 0 hpos
    rw [mul_div_mul_left _ _ hS_ne]; dsimp [cePCondGiven]; rw [dite_eq_right ht0]
    by_cases hb : b₀ = true
    · rw [ite_eq_left hb]
      have hTxy : pFin8.real T_xy = if xPrefix ⟨t, le_rfl⟩ == y then 3 / 8 else 1 / 8 := by
        dsimp [T_xy]; simp_rw [ite_eq_left hb]; exact uniformFin8_corrPair_real _ y
      rw [hTxy, uniformFin8_corrSource_real]; split_ifs <;> norm_num
    · rw [ite_eq_right hb]
      have hTxy : pFin8.real T_xy = 1 / 4 := by
        dsimp [T_xy]; simp_rw [ite_eq_right hb]; exact uniformFin8_indepPair_real _ y
      rw [hTxy, uniformFin8_corrSource_real]; norm_num

private lemma ce_refGiven_eval_pos (n : ℕ) (t : Fin (n + 1))
    (ω : Bool × (Fin (n + 1) → Fin 8)) :
    0 < refTokenCondProbGiven (ceSource n) (ceTarget n) (pCounter n) t
      (tokenStrictPrefix (ceTarget n) t ω) (tokenCausalPrefix (ceSource n) t.val ω)
      (tokenAt (ceTarget n) t ω) := by
  rw [refTokenCondProbGiven_def, map_real_singleton, map_real_singleton]
  have hω_pos : 0 < (pCounter n).real {ω} := pRest_singleton_pos (n + 1) ω
  exact div_pos
    (hω_pos.trans_le (measureReal_mono (Set.singleton_subset_iff.2 rfl)))
    (hω_pos.trans_le (measureReal_mono (Set.singleton_subset_iff.2 rfl)))

private def ceScoreStep (b : Bool) (x : Fin 8) : ℝ :=
  if b then
    Real.log (if corrSourceChunk x 0 == corrTargetChunk x 0 then 3 / 4 else 1 / 4) -
      Real.log (1 / 2)
  else 0

private lemma ceScoreStep_mem_Icc (b : Bool) (x : Fin 8) :
    ceScoreStep b x ∈ Set.Icc (-3 : ℝ) 3 := by
  cases b
  · dsimp [ceScoreStep]; norm_num
  · dsimp [ceScoreStep]
    have h1 := log_bd_quarter_one (x := if corrSourceChunk x 0 == corrTargetChunk x 0 then
      (3 / 4 : ℝ) else 1 / 4) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    have h2 := log_bd_quarter_one (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    exact ⟨by linarith, by linarith⟩

private lemma ce_perTokenLogRatio_zero (n : ℕ) (t : Fin (n + 1)) (ht0 : t.val = 0)
    (ω : Bool × (Fin (n + 1) → Fin 8)) :
    perTokenLogRatio (cePCond n) (cePCondGiven n) (ceSource n ω) (ceTarget n ω) t = 0 := by
  rw [perTokenLogRatio_def]; dsimp [cePCond, cePCondGiven]; rw [dite_eq_left ht0, sub_self]

private lemma ce_perTokenLogRatio_pos (n : ℕ) (t : Fin (n + 1)) (ht0 : t.val ≠ 0)
    (ω : Bool × (Fin (n + 1) → Fin 8)) :
    perTokenLogRatio (cePCond n) (cePCondGiven n) (ceSource n ω) (ceTarget n ω) t =
      ceScoreStep ω.1 (ω.2 t) := by
  rw [perTokenLogRatio_def]; dsimp [cePCond, cePCondGiven]; rw [dite_eq_right ht0]
  have hy0 : ceTarget n ω 0 = ω.1 := rfl
  have hx0 : ceSource n ω t = corrSourceChunk (ω.2 t) 0 := by
    dsimp [ceSource]; rw [ite_eq_right ht0]
  have hy1 : ceTarget n ω t =
      if ω.1 then corrTargetChunk (ω.2 t) 0 else indepTarget (ω.2 t) := by
    dsimp [ceTarget]; rw [ite_eq_right ht0]
  cases hb : ω.1
  · simp only [hy0, hb, Bool.false_eq_true, ↓reduceIte, sub_self, ceScoreStep]
  · simp only [hy0, hx0, hy1, hb, ↓reduceIte, ceScoreStep]

private lemma ce_integral_score_step (n : ℕ) (t : Fin (n + 1)) (ht0 : t.val ≠ 0) :
    ∫ ω, perTokenLogRatio (cePCond n) (cePCondGiven n) (ceSource n ω) (ceTarget n ω) t
        ∂(pCounter n) = (1 / 8 : ℝ) * Real.log (27 / 16) := by
  simp_rw [ce_perTokenLogRatio_pos n t ht0,
    show ∀ ω : Bool × (Fin (n + 1) → Fin 8), ceScoreStep ω.1 (ω.2 t) =
      (fun p : (Bool × (Fin n → Fin 8)) × Fin 8 ↦ ceScoreStep p.1.1 p.2) (counterEquiv n t ω)
      from fun _ ↦ rfl]
  rw [(counterEquiv_measurePreserving n t).integral_comp'
      (fun p : (Bool × (Fin n → Fin 8)) × Fin 8 ↦ ceScoreStep p.1.1 p.2),
    integral_prod _ Integrable.of_finite,
    integral_fun_fst (fun b : Bool ↦ ∫ x : Fin 8, ceScoreStep b x ∂pFin8),
    probReal_univ, one_smul, integral_fintype (μ := pBool) Integrable.of_finite,
    Fintype.univ_bool, Finset.sum_pair (by decide), smul_eq_mul, smul_eq_mul,
    uniformBool_real_singleton, uniformBool_real_singleton]
  have hfalse : ∫ x : Fin 8, ceScoreStep false x ∂pFin8 = 0 := by
    simp_rw [show ∀ x, ceScoreStep false x = 0 from fun x ↦ ite_eq_right Bool.false_ne_true]
    rw [integral_zero]
  have htrue : ∫ x : Fin 8, ceScoreStep true x ∂pFin8 = (1 / 4 : ℝ) * Real.log (27 / 16) := by
    rw [show (fun x : Fin 8 ↦ ceScoreStep true x) =
        fun x ↦ refPerTokenLogRatio corrSourceChunk corrTargetChunk pFin8 0 x from funext fun x ↦ by
      rw [refPerTokenLogRatio_def, corrSourceChunk_refGiven, corrTargetChunk_refUncond]
      dsimp [ceScoreStep]; rfl,
      integral_corrChunk_refPerTokenLogRatio_eq]
  rw [hfalse, htrue]; ring

private lemma ce_directedInfo_eq (n : ℕ) :
    directedInfo (ceSource n) (ceTarget n) (pCounter n) =
      (n : ℝ) * ((1 / 8 : ℝ) * Real.log (27 / 16)) := by
  have h1 : AEMeasurable (ceSource n) (pCounter n) := Measurable.of_discrete.aemeasurable
  have h2 : AEMeasurable (ceTarget n) (pCounter n) := Measurable.of_discrete.aemeasurable
  have href : ∀ (t : Fin (n + 1)) (ω : Bool × (Fin (n + 1) → Fin 8)),
      refPerTokenLogRatio (ceSource n) (ceTarget n) (pCounter n) t ω =
        perTokenLogRatio (cePCond n) (cePCondGiven n) (ceSource n ω) (ceTarget n ω) t :=
    fun t ω ↦ by
      rw [refPerTokenLogRatio_def, perTokenLogRatio_def,
        ce_refGiven_at_pos n t _ _ _ (ce_refGiven_eval_pos n t ω), ce_refUncond n t]; rfl
  rw [directedInfo_def]
  simp_rw [← integral_refPerTokenLogRatio_eq_condMutualInfo h1 h2, href]
  rw [Fin.sum_univ_succ]
  simp_rw [ce_perTokenLogRatio_zero n 0 (Fin.val_zero _), integral_zero, zero_add]
  simp_rw [fun j : Fin n ↦ ce_integral_score_step n j.succ (Nat.succ_ne_zero j.val)]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private def ceFiltration (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Bool × (Fin (n + 1) → Fin 8))) where
  seq k := ⨆ (s : Fin (n + 1)) (_ : s.val ≤ k),
    MeasurableSpace.comap (fun ω ↦ (ceSource n ω s, ceTarget n ω s)) inferInstance
  mono' _ _ hij :=
    iSup_le fun s ↦ iSup_le fun hs ↦ le_iSup₂_of_le s (hs.trans hij) le_rfl
  le' _ _ _ := MeasurableSet.of_discrete

private lemma ce_stronglyMeasurable_fst_fn (n k : ℕ) {α : Type*} [TopologicalSpace α]
    (φ : Bool → α) :
    StronglyMeasurable[ceFiltration n k] (fun ω : Bool × (Fin (n + 1) → Fin 8) ↦ φ ω.1) := by
  have hle : MeasurableSpace.comap (fun ω ↦ (ceSource n ω 0, ceTarget n ω 0)) inferInstance ≤
      ceFiltration n k :=
    le_iSup₂_of_le (0 : Fin (n + 1)) (by rw [Fin.val_zero]; exact Nat.zero_le k) le_rfl
  rw [show (fun ω : Bool × (Fin (n + 1) → Fin 8) ↦ φ ω.1) =
      (fun p : Bool × Bool ↦ φ p.2) ∘ (fun ω ↦ (ceSource n ω 0, ceTarget n ω 0)) from
    funext fun ω ↦ by dsimp [ceTarget]]
  exact (StronglyMeasurable.of_discrete.comp_measurable (comap_measurable _)).mono hle

private lemma ceFiltration_le_comap_rest (n k : ℕ) (hk : k + 1 < n + 1) :
    ceFiltration n k ≤
      MeasurableSpace.comap (fun ω ↦ (counterEquiv n ⟨k + 1, hk⟩ ω).1) inferInstance := by
  let t : Fin (n + 1) := ⟨k + 1, hk⟩
  refine iSup_le fun s ↦ iSup_le fun hs ↦ ?_
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt (Nat.lt_succ_of_le hs) : s ≠ t)
  let g : Bool × (Fin n → Fin 8) → Bool × Bool := fun u ↦
    (if s.val = 0 then false else corrSourceChunk (u.2 j) 0,
     if s.val = 0 then u.1 else if u.1 then corrTargetChunk (u.2 j) 0 else indepTarget (u.2 j))
  have hcomp : (fun ω ↦ (ceSource n ω s, ceTarget n ω s)) =
      g ∘ (fun ω ↦ (counterEquiv n t ω).1) := by
    funext ω; dsimp [g, ceSource, ceTarget]; rw [counterEquiv_fst_apply]; dsimp; rw [hj]
  exact MeasurableSpace.comap_le_comap_of_eq_comp g Measurable.of_discrete hcomp

private lemma indicator_preimage_prod_univ {α β γ : Type*} (e : α → β × γ)
    (S : Set β) (f : α → ℝ) (g : β × γ → ℝ) (hfg : ∀ a, f a = g (e a)) (a : α) :
    (e ⁻¹' (S ×ˢ Set.univ)).indicator f a = (S ×ˢ Set.univ).indicator g (e a) := by
  by_cases hmem : e a ∈ S ×ˢ Set.univ
  · rw [Set.indicator_of_mem (Set.mem_preimage.2 hmem), Set.indicator_of_mem hmem, hfg]
  · rw [Set.indicator_of_notMem (mt Set.mem_preimage.1 hmem), Set.indicator_of_notMem hmem]

private lemma ce_condExp_eq (n k : ℕ) (hk : k + 1 < n + 1) (h : Bool × Fin 8 → ℝ) :
    (pCounter n)[fun ω ↦ h (ω.1, ω.2 ⟨k + 1, hk⟩) | ceFiltration n k] =ᵐ[pCounter n]
      fun ω ↦ ∫ x : Fin 8, h (ω.1, x) ∂pFin8 := by
  let t : Fin (n + 1) := ⟨k + 1, hk⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((ceFiltration n).le k) Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun S hS _ ↦ ?_)
    (ce_stronglyMeasurable_fst_fn n k
      (fun b ↦ ∫ x : Fin 8, h (b, x) ∂pFin8)).aestronglyMeasurable).symm
  obtain ⟨S', -, hS'⟩ := ceFiltration_le_comap_rest n k hk S hS
  have hS_pre : S = counterEquiv n t ⁻¹' (S' ×ˢ Set.univ) := by
    rw [← hS']; ext ω; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]; rfl
  rw [← integral_indicator ((ceFiltration n).le k _ hS),
    ← integral_indicator ((ceFiltration n).le k _ hS), hS_pre]
  simp_rw [indicator_preimage_prod_univ (counterEquiv n t) S'
      (fun ω ↦ ∫ x : Fin 8, h (ω.1, x) ∂pFin8)
      (fun q ↦ ∫ x : Fin 8, h (q.1.1, x) ∂pFin8) (fun _ ↦ rfl),
    indicator_preimage_prod_univ (counterEquiv n t) S'
      (fun ω ↦ h (ω.1, ω.2 ⟨k + 1, hk⟩)) (fun q ↦ h (q.1.1, q.2)) (fun _ ↦ rfl)]
  rw [(counterEquiv_measurePreserving n t).integral_comp'
      (fun p ↦ (S' ×ˢ Set.univ).indicator (fun q ↦ ∫ x : Fin 8, h (q.1.1, x) ∂pFin8) p),
    (counterEquiv_measurePreserving n t).integral_comp'
      (fun p ↦ (S' ×ˢ Set.univ).indicator (fun q ↦ h (q.1.1, q.2)) p),
    integral_prod (μ := pRest n) (ν := pFin8)
      (fun p ↦ (S' ×ˢ Set.univ).indicator (fun q ↦ ∫ x : Fin 8, h (q.1.1, x) ∂pFin8) p)
      Integrable.of_finite,
    integral_prod (μ := pRest n) (ν := pFin8)
      (fun p ↦ (S' ×ˢ Set.univ).indicator (fun q ↦ h (q.1.1, q.2)) p)
      Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ S'
  · have hL :
        (fun y : Fin 8 ↦ (S' ×ˢ Set.univ).indicator
          (fun q ↦ ∫ x : Fin 8, h (q.1.1, x) ∂pFin8) (u, y)) =
          fun _ ↦ ∫ x : Fin 8, h (u.1, x) ∂pFin8 :=
      funext fun y ↦ Set.indicator_of_mem (Set.mk_mem_prod hu (Set.mem_univ y)) _
    have hR :
        (fun y : Fin 8 ↦ (S' ×ˢ Set.univ).indicator (fun q ↦ h (q.1.1, q.2)) (u, y)) =
          fun y ↦ h (u.1, y) :=
      funext fun y ↦ Set.indicator_of_mem (Set.mk_mem_prod hu (Set.mem_univ y)) _
    rw [hL, hR, integral_const, probReal_univ, one_smul]
  · have hL :
        (fun y : Fin 8 ↦ (S' ×ˢ Set.univ).indicator
          (fun q ↦ ∫ x : Fin 8, h (q.1.1, x) ∂pFin8) (u, y)) = fun _ ↦ 0 :=
      funext fun y ↦ Set.indicator_of_notMem (s := S' ×ˢ (Set.univ : Set (Fin 8))) (a := (u, y))
        (fun hux ↦ hu (Set.mem_prod.1 hux).1) _
    have hR :
        (fun y : Fin 8 ↦ (S' ×ˢ Set.univ).indicator (fun q ↦ h (q.1.1, q.2)) (u, y)) =
          fun _ ↦ 0 :=
      funext fun y ↦ Set.indicator_of_notMem (s := S' ×ˢ (Set.univ : Set (Fin 8))) (a := (u, y))
        (fun hux ↦ hu (Set.mem_prod.1 hux).1) _
    rw [hL, hR]

private noncomputable def ceDiff (n k : ℕ) (ω : Bool × (Fin (n + 1) → Fin 8)) : ℝ :=
  if hk : k < n + 1 then
    if k = 0 then
      perTokenLogRatio (cePCond n) (cePCondGiven n) (ceSource n ω) (ceTarget n ω) ⟨k, hk⟩ -
        ∫ ω', perTokenLogRatio (cePCond n) (cePCondGiven n) (ceSource n ω') (ceTarget n ω')
          ⟨k, hk⟩ ∂(pCounter n)
    else
      perTokenLogRatio (cePCond n) (cePCondGiven n) (ceSource n ω) (ceTarget n ω) ⟨k, hk⟩ -
        ((pCounter n)[fun ω' ↦
          perTokenLogRatio (cePCond n) (cePCondGiven n) (ceSource n ω') (ceTarget n ω') ⟨k, hk⟩ |
          ceFiltration n (k - 1)]) ω
  else 0

private lemma ceDiff_stronglyAdapted (n : ℕ) : StronglyAdapted (ceFiltration n) (ceDiff n) := by
  intro k
  by_cases hk : k < n + 1
  · by_cases hk0 : k = 0
    · rw [show ceDiff n k = fun _ ↦ 0 from funext fun ω ↦ by
        dsimp [ceDiff]; rw [dite_eq_left hk, ite_eq_left hk0]
        simp_rw [ce_perTokenLogRatio_zero n ⟨k, hk⟩ hk0]; rw [integral_zero, sub_self]]
      exact stronglyMeasurable_const
    · rw [show ceDiff n k = (fun ω ↦ perTokenLogRatio (cePCond n) (cePCondGiven n)
            (ceSource n ω) (ceTarget n ω) ⟨k, hk⟩) -
          ((pCounter n)[fun ω' ↦ perTokenLogRatio (cePCond n) (cePCondGiven n)
            (ceSource n ω') (ceTarget n ω') ⟨k, hk⟩ | ceFiltration n (k - 1)]) from
        funext fun ω ↦ by dsimp [ceDiff]; rw [dite_eq_left hk, ite_eq_right hk0]]
      let t : Fin (n + 1) := ⟨k, hk⟩
      let φ : (Bool × Bool) × (Bool × Bool) → ℝ := fun p ↦
        Real.log (if p.1.2 then (if p.2.1 == p.2.2 then 3 / 4 else 1 / 4) else 1 / 2) -
          Real.log (1 / 2)
      have hm1 : StronglyMeasurable[ceFiltration n k] (fun ω ↦ perTokenLogRatio (cePCond n)
          (cePCondGiven n) (ceSource n ω) (ceTarget n ω) t) := by
        rw [show (fun ω ↦ perTokenLogRatio (cePCond n) (cePCondGiven n)
              (ceSource n ω) (ceTarget n ω) t) =
            φ ∘ fun ω ↦ ((ceSource n ω 0, ceTarget n ω 0), (ceSource n ω t, ceTarget n ω t)) from
          funext fun ω ↦ by
            rw [perTokenLogRatio_def]; dsimp [cePCond, cePCondGiven, φ]; rw [dite_eq_right hk0]
            have hce0 : ceTarget n ω 0 = ω.1 := rfl
            simp only [hce0]]
        have hm0 : Measurable[ceFiltration n k] (fun ω ↦ (ceSource n ω 0, ceTarget n ω 0)) :=
          (comap_measurable _).mono (le_iSup₂_of_le (0 : Fin (n + 1))
            (by rw [Fin.val_zero]; exact Nat.zero_le k) le_rfl) le_rfl
        have hmt : Measurable[ceFiltration n k] (fun ω ↦ (ceSource n ω t, ceTarget n ω t)) :=
          (comap_measurable _).mono (le_iSup₂_of_le t (le_refl k) le_rfl) le_rfl
        exact StronglyMeasurable.of_discrete.comp_measurable (hm0.prodMk hmt)
      exact hm1.sub (stronglyMeasurable_condExp.mono ((ceFiltration n).mono (Nat.sub_le k 1)))
  · rw [show ceDiff n k = fun _ ↦ 0 from funext fun ω ↦ by
      dsimp [ceDiff]; rw [dite_eq_right hk]]
    exact stronglyMeasurable_const

private lemma ceDiff_hasSubgaussianMGF_zero (n : ℕ) :
    HasSubgaussianMGF (ceDiff n 0) 9 (pCounter n) := by
  have hzero : ceDiff n 0 = fun _ ↦ 0 := by
    funext ω; dsimp [ceDiff]
    simp_rw [ce_perTokenLogRatio_zero n 0 (Fin.val_zero _)]; rw [integral_zero, sub_self]
  rw [hzero]
  exact ⟨fun _ ↦ integrable_const _, fun t ↦ by
    rw [mgf_const, mul_zero, Real.exp_zero]; exact Real.one_le_exp (by positivity)⟩

private lemma ceDiff_hasCondSubgaussianMGF (n k : ℕ) (hk : k < n) :
    HasCondSubgaussianMGF (ceFiltration n k) ((ceFiltration n).le k) (ceDiff n (k + 1)) 9
      (pCounter n) := by
  have hk1 : k + 1 < n + 1 := Nat.succ_lt_succ hk
  let t : Fin (n + 1) := ⟨k + 1, hk1⟩
  let ceCenteredStep : Bool → Fin 8 → ℝ := fun b x ↦
    ceScoreStep b x - ∫ y : Fin 8, ceScoreStep b y ∂pFin8
  have hdiff_ae : ceDiff n (k + 1) =ᵐ[pCounter n] fun ω ↦ ceCenteredStep ω.1 (ω.2 t) := by
    rw [show ceDiff n (k + 1) = fun ω ↦ ceScoreStep ω.1 (ω.2 t) -
        ((pCounter n)[fun ω' ↦ ceScoreStep ω'.1 (ω'.2 t) | ceFiltration n k]) ω from
      funext fun ω ↦ by
        dsimp [ceDiff]
        rw [dite_eq_left hk1]
        simp_rw [ce_perTokenLogRatio_pos n ⟨k + 1, hk1⟩ (Nat.succ_ne_zero k)]
        rfl]
    filter_upwards [ce_condExp_eq n k hk1 (Function.uncurry ceScoreStep)] with ω hω
    have hω' :
        (pCounter n)[fun ω' ↦ ceScoreStep ω'.1 (ω'.2 t) | ceFiltration n k] ω =
          ∫ y : Fin 8, ceScoreStep ω.1 y ∂pFin8 := hω
    dsimp [ceCenteredStep]; rw [hω']
  refine Kernel.HasSubgaussianMGF.congr (X := fun ω ↦ ceCenteredStep ω.1 (ω.2 t)) ?_
    (by rw [condExpKernel_comp_trim ((ceFiltration n).le k)]; exact hdiff_ae.symm)
  have hStep_subG : ∀ b : Bool, HasSubgaussianMGF (ceCenteredStep b) 9 pFin8 := fun b ↦ by
    rw [← sigmaSq_nine_eq]
    exact hasSubgaussianMGF_centered_of_mem_Icc pFin8 (ceScoreStep b)
      Measurable.of_discrete.aemeasurable (ceScoreStep_mem_Icc b)
  refine Kernel.HasSubgaussianMGF.of_rat (fun _ ↦ by
      rw [condExpKernel_comp_trim ((ceFiltration n).le k)]; exact Integrable.of_finite)
    fun q ↦ ?_
  let h_q : Bool × Fin 8 → ℝ := fun p ↦ Real.exp ((q : ℝ) * ceCenteredStep p.1 p.2)
  have hce_q_trim : (pCounter n)[fun ω ↦ h_q (ω.1, ω.2 t) | ceFiltration n k] =ᵐ[(pCounter n).trim
        ((ceFiltration n).le k)] fun ω ↦ mgf (ceCenteredStep ω.1) pFin8 (q : ℝ) :=
    StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable ((ceFiltration n).le k)
      stronglyMeasurable_condExp
      (ce_stronglyMeasurable_fst_fn n k (fun b ↦ mgf (ceCenteredStep b) pFin8 (q : ℝ)))
      (ce_condExp_eq n k hk1 h_q)
  have hce_kernel : (pCounter n)[fun ω ↦ h_q (ω.1, ω.2 t) | ceFiltration n k] =ᵐ[(pCounter n).trim
        ((ceFiltration n).le k)] fun ω' ↦ mgf (fun ω ↦ ceCenteredStep ω.1 (ω.2 t))
        (condExpKernel (pCounter n) (ceFiltration n k) ω') (q : ℝ) :=
    condExp_ae_eq_trim_integral_condExpKernel ((ceFiltration n).le k) Integrable.of_finite
  filter_upwards [hce_kernel, hce_q_trim] with ω' hk_trim hq_trim
  exact (hk_trim.symm.trans hq_trim).trans_le ((hStep_subG ω'.1).mgf_le (q : ℝ))

private lemma ce_rate_ge (n : ℕ) (hn : 1 ≤ n) :
    (1 / 16 : ℝ) * Real.log (27 / 16) ≤
      ((n + 1 : ℕ) : ℝ)⁻¹ * directedInfo (ceSource n) (ceTarget n) (pCounter n) := by
  have hlog : 0 < Real.log (27 / 16) := Real.log_pos (by norm_num)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hhalf : (1 / 2 : ℝ) ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ) :=
    (le_div_iff₀ hn1_pos).2 (by push_cast; linarith)
  rw [ce_directedInfo_eq n]
  calc
    (1 / 16 : ℝ) * Real.log (27 / 16)
        = (1 / 2 : ℝ) * ((1 / 8 : ℝ) * Real.log (27 / 16)) := by ring
    _ ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * ((1 / 8 : ℝ) * Real.log (27 / 16)) :=
      mul_le_mul_of_nonneg_right hhalf (mul_nonneg (by norm_num) hlog.le)
    _ = ((n + 1 : ℕ) : ℝ)⁻¹ * ((n : ℝ) * ((1 / 8 : ℝ) * Real.log (27 / 16))) := by ring

private lemma ce_false_emp_zero (n : ℕ) (f : Fin (n + 1) → Fin 8) :
    empiricalPredictiveness (cePCond n) (cePCondGiven n)
      (ceSource n (false, f)) (ceTarget n (false, f)) = 0 := by
  rw [empiricalPredictiveness_eq_avg_perTokenLogRatio]
  have hterm : ∀ t : Fin (n + 1),
      perTokenLogRatio (cePCond n) (cePCondGiven n)
        (ceSource n (false, f)) (ceTarget n (false, f)) t = 0 := fun t ↦ by
    by_cases ht0 : t.val = 0
    · exact ce_perTokenLogRatio_zero n t ht0 (false, f)
    · rw [ce_perTokenLogRatio_pos n t ht0 (false, f)]; simp [ceScoreStep]
  simp_rw [hterm, Finset.sum_const_zero, mul_zero]

/-- **Counterexample to bare (A1) + (A2) consistency (`estimator_consistency_high_prob`)**:
for every sequence length $T \ge 2$, there exist a finite probability space $(\Omega, P)$,
token processes $C_1, C_2 : \Omega \to \mathrm{Fin}\,T \to \mathrm{Bool}$, genuine normalized
full-support conditional distributions matching $p^\star$ exactly on its support
($\varepsilon = 0$), and the natural causal filtration $\mathcal{F}$ such that:
- the directed-information rate satisfies
  $\frac{1}{T}\mathrm{DI}_{1 \to 2} \ge \frac{1}{16}\log(27/16) > 0$;
- both the unconditionally centered scores $s_t^\theta - \mathbb{E}_P[s_t^\theta]$ are
  $\sigma$-sub-Gaussian (`HasSubgaussianMGF ... 9 P`) and the conditionally centered martingale
  differences $d_t = s_t^\theta - \mathbb{E}_P[s_t^\theta \mid \mathcal{F}_{t-1}]$ satisfy
  `HasCondSubgaussianMGF` with $\sigma^2 = 9$ (without requiring
  $\mathbb{E}_P[s_t^\theta \mid \mathcal{F}_{t-1}] = \mathbb{E}_P[s_t^\theta]$);
- yet with probability at least $1/2$,
  $\left|\hat{w}_{1 \to 2} -
    \frac{1}{T}\mathrm{DI}_{1 \to 2}\right| \ge \frac{1}{16}\log(27/16)$. -/
theorem exists_counterexample_consistency_bare_A1_A2 (T : ℕ) (hT : 2 ≤ T) :
    ∃ (Ω : Type) (_ : Fintype Ω) (mΩ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (C₁ : Ω → Fin T → Bool) (C₂ : Ω → Fin T → Bool)
      (pCond : (t : Fin T) → (Fin t.val → Bool) → Bool → ℝ)
      (pCondGiven :
        (t : Fin T) → (Fin t.val → Bool) → ({s : Fin T // s.val ≤ t.val} → Bool) → Bool → ℝ)
      (ℱ : Filtration ℕ mΩ) (σSq : ℝ≥0),
      σSq = 9 ∧ 0 < (σSq : ℝ) ∧
      (∀ k, ℱ k = ⨆ (s : Fin T) (_ : s.val ≤ k),
        MeasurableSpace.comap (fun ω ↦ (C₁ ω s, C₂ ω s)) inferInstance) ∧
      (1 / 16 : ℝ) * Real.log (27 / 16) ≤ (T : ℝ)⁻¹ * directedInfo C₁ C₂ P ∧
      0 < directedInfo C₁ C₂ P ∧
      (∀ t yPrev y, 0 < pCond t yPrev y) ∧
      (∀ t yPrev, ∑ y : Bool, pCond t yPrev y = 1) ∧
      (∀ t yPrev xPrefix y, 0 < pCondGiven t yPrev xPrefix y) ∧
      (∀ t yPrev xPrefix, ∑ y : Bool, pCondGiven t yPrev xPrefix y = 1) ∧
      (∀ t yPrev y, 0 < refTokenCondProb C₂ P t yPrev y) ∧
      (∀ t yPrev y, 0 < refTokenCondProb C₂ P t yPrev y →
        0 < pCond t yPrev y ∧
          |Real.log (pCond t yPrev y) - Real.log (refTokenCondProb C₂ P t yPrev y)| ≤ 0) ∧
      (∀ t yPrev xPrefix y, 0 < refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y →
        0 < pCondGiven t yPrev xPrefix y ∧
          |Real.log (pCondGiven t yPrev xPrefix y) -
            Real.log (refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y)| ≤ 0) ∧
      (∀ t : Fin T,
        HasSubgaussianMGF (fun ω ↦
          perTokenLogRatio pCond pCondGiven (C₁ ω) (C₂ ω) t -
            ∫ ω', perTokenLogRatio pCond pCondGiven (C₁ ω') (C₂ ω') t ∂P) σSq P) ∧
      (let d : ℕ → Ω → ℝ := fun k ω ↦
        if hk : k < T then
          if k = 0 then
            perTokenLogRatio pCond pCondGiven (C₁ ω) (C₂ ω) ⟨k, hk⟩ -
              ∫ ω', perTokenLogRatio pCond pCondGiven (C₁ ω') (C₂ ω') ⟨k, hk⟩ ∂P
          else
            perTokenLogRatio pCond pCondGiven (C₁ ω) (C₂ ω) ⟨k, hk⟩ -
              (P[fun ω' ↦ perTokenLogRatio pCond pCondGiven (C₁ ω') (C₂ ω') ⟨k, hk⟩ |
                ℱ (k - 1)]) ω
        else 0
      StronglyAdapted ℱ d ∧
      HasSubgaussianMGF (d 0) σSq P ∧
      (∀ k < T - 1, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (d (k + 1)) σSq P)) ∧
      1 / 2 ≤ P.real {ω |
        (1 / 16 : ℝ) * Real.log (27 / 16) ≤
          |empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω) -
            (T : ℝ)⁻¹ * directedInfo C₁ C₂ P|} := by
  rcases T with _ | n
  · exact absurd hT (by decide)
  have hn : 1 ≤ n := Nat.le_of_succ_le_succ hT
  refine ⟨Bool × (Fin (n + 1) → Fin 8), inferInstance, inferInstance, inferInstance,
    pCounter n, inferInstance, ceSource n, ceTarget n, cePCond n, cePCondGiven n,
    ceFiltration n, 9, rfl, by norm_num, fun _ ↦ rfl, ce_rate_ge n hn, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [ce_directedInfo_eq n]
    exact mul_pos (Nat.cast_pos.mpr hn) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  · intro _ _ _; dsimp [cePCond]; norm_num
  · intro _ _; rw [Fintype.univ_bool, Finset.sum_pair (by decide)]; dsimp [cePCond]; norm_num
  · intro _ _ _ _; dsimp [cePCondGiven]; split_ifs <;> norm_num
  · intro t yPrev xPrefix
    dsimp [cePCondGiven]
    by_cases ht0 : t.val = 0
    · rw [Finset.sum_pair (by decide), dite_eq_left ht0, dite_eq_left ht0]
      norm_num
    · by_cases hy0 : yPrev ⟨0, Nat.pos_of_ne_zero ht0⟩ = true
      · refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans
          (sum_bool_ite_beq (xPrefix ⟨t, le_rfl⟩) (a := 3 / 4) (b := 1 / 4) (by norm_num))
        rw [dite_eq_right ht0, ite_eq_left hy0]
      · rw [Finset.sum_pair (by decide), dite_eq_right ht0, dite_eq_right ht0,
          ite_eq_right hy0, ite_eq_right hy0]
        norm_num
  · intro t yPrev y; rw [ce_refUncond n t yPrev y]; norm_num
  · intro t yPrev y _
    refine ⟨by dsimp [cePCond]; norm_num, ?_⟩
    rw [ce_refUncond n t yPrev y]; dsimp [cePCond]; norm_num
  · intro t yPrev xPrefix y hpos
    refine ⟨by dsimp [cePCondGiven]; split_ifs <;> norm_num, ?_⟩
    rw [ce_refGiven_at_pos n t yPrev xPrefix y hpos, sub_self, abs_zero]
  · intro t
    rw [← sigmaSq_nine_eq]
    exact hasSubgaussianMGF_centered_of_mem_Icc (pCounter n) _ Measurable.of_discrete.aemeasurable
      fun _ ↦ perTokenLogRatio_mem_Icc_neg_three_three
        (fun _ _ _ ↦ by dsimp [cePCond]; norm_num)
        (fun _ _ _ _ ↦ by dsimp [cePCondGiven]; split_ifs <;> norm_num) _ _ t
  · exact ⟨ceDiff_stronglyAdapted n, ceDiff_hasSubgaussianMGF_zero n,
      fun k hk ↦ ceDiff_hasCondSubgaussianMGF n k (by omega)⟩
  · have hsub : ({false} : Set Bool) ×ˢ Set.univ ⊆ {ω : Bool × (Fin (n + 1) → Fin 8) |
        (1 / 16 : ℝ) * Real.log (27 / 16) ≤
          |empiricalPredictiveness (cePCond n) (cePCondGiven n)
              (ceSource n ω) (ceTarget n ω) -
            ((Nat.succ n : ℕ) : ℝ)⁻¹ * directedInfo (ceSource n) (ceTarget n) (pCounter n)|} := by
      rintro ⟨b, f⟩ hbf
      obtain rfl : b = false := Set.mem_singleton_iff.1 (Set.mem_prod.1 hbf).1
      have hr : (1 / 16 : ℝ) * Real.log (27 / 16) ≤
          ((Nat.succ n : ℕ) : ℝ)⁻¹ * directedInfo (ceSource n) (ceTarget n) (pCounter n) :=
        ce_rate_ge n hn
      have hr_nn : 0 ≤ ((Nat.succ n : ℕ) : ℝ)⁻¹ *
          directedInfo (ceSource n) (ceTarget n) (pCounter n) :=
        (mul_nonneg (by norm_num) (Real.log_pos (by norm_num)).le).trans hr
      simp only [Set.mem_ofPred_eq, ce_false_emp_zero n f, zero_sub, abs_neg, abs_of_nonneg hr_nn]
      exact hr
    rw [show (1 / 2 : ℝ) = (pCounter n).real (({false} : Set Bool) ×ˢ Set.univ) by
      rw [measureReal_prod_prod, uniformBool_real_singleton, probReal_univ, mul_one]]
    exact measureReal_mono hsub

end BareA1A2Counterexample

end Papers.arxiv_2510_00079
