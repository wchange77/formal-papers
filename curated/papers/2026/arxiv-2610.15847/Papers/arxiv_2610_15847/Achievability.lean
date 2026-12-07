module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirreza Zamani, Parastoo Sadeghi, Mikael
   Skoglund, "Residual-Information Generalization Bounds Under Selective Privacy: Extended
   Version", arXiv:2610.15847 (v1), https://arxiv.org/abs/2610.15847v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2610_15847.Generalization
public import TauCeti.MeasureTheory.MeasurableSpace.Option

/-!
# Residual Obstruction and Exact Information-Transfer Achievability

This module formalizes the residual-information obstruction (Proposition 2) and exact
information-transfer achievability for deterministic-task and independent-residual sources
(Theorem 2) from Section III and Appendices D, K, and O of Amirreza Zamani, Parastoo Sadeghi, and
Mikael Skoglund, *"Residual-Information Generalization Bounds Under Selective Privacy: Extended
Version"* (`arXiv:2610.15847v1`), under standard Lean axioms.

## Main declarations

- `condEntropyRVReal_prod_self_left`, `prop_obstruction_condEntropy_eq`,
  `prop_obstruction_shannonEntropy_eq`, `prop_obstruction_single_private`,
  `toReal_mutualInfoRV_snd_prod_self`, `prop_obstruction_single_task`,
  `prop_obstruction_condMutualInfo_eq`, `indepFun_block_of_isIIDSample_prod`,
  `prop_obstruction_private_info_eq_zero`, `prop_obstruction_selectivelyPrivate`,
  `prop_obstruction_task_info_eq`, `prop_obstruction_block_condMutualInfo_eq`: single-sample and
  blocklength-$n$ residual-information obstruction (Proposition 2).
- `shannonEntropyRVReal_fst_prod`, `condEntropyRVReal_fst_prod`, `residualInfoCertRV_fst_prod`,
  `erasureChannel`, `erasureChannel_def`, `aemeasurable_erasureChannel`,
  `condEntropyRVReal_erasureChannel`, `toReal_mutualInfoRV_erasureChannel_self`,
  `condEntropyRVReal_erasureChannel_left`, `toReal_mutualInfoRV_erasureChannel_deterministic`,
  `thm_transfer_tight_deterministic`, `thm_transfer_tight_deterministic_of_pos`,
  `toReal_mutualInfoRV_independent_residual_private`,
  `toReal_mutualInfoRV_independent_residual_task`, `thm_transfer_tight_independent_residual`,
  `thm_transfer_tight_block_deterministic`, `thm_transfer_tight_block_independent_residual`:
  Bernoulli erasure channel (using `ProbabilityTheory.bernoulliMeasure`) and exact transfer
  achievability (Theorem 2).

## Source correspondence

- `\label{prop:obstruction}`, `\label{eq:app-full-identity}`: `ResidualObstruction`.
- `\label{subsec:tightness}`, `\label{eq:app-erasure}`–`\label{eq:app-residual-iy}`:
  `TransferAchievability`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_15847

/-- Local measurable-singleton instance on `Option α`. -/
local instance instMeasurableSingletonClassOption {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] : MeasurableSingletonClass (Option α) :=
  ⟨fun u ↦ by
    cases u with
    | none => exact Option.measurableSet_none
    | some x =>
      simpa only [Set.image_singleton] using
        Option.measurableEmbedding_some.measurableSet_image' (measurableSet_singleton x)⟩

private def piProdMeasurableEquiv (n : ℕ) (X N : Type*) [MeasurableSpace X] [MeasurableSpace N] :
    (Fin n → X × N) ≃ᵐ (Fin n → X) × (Fin n → N) where
  toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
  invFun := fun p i ↦ (p.1 i, p.2 i)
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  measurable_toFun :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)

@[simp] private lemma piProdMeasurableEquiv_apply {n : ℕ} {X N : Type*} [MeasurableSpace X]
    [MeasurableSpace N] (f : Fin n → X × N) :
    piProdMeasurableEquiv n X N f = (fun i ↦ (f i).1, fun i ↦ (f i).2) := rfl

@[simp] private lemma piProdMeasurableEquiv_symm_apply {n : ℕ} {X N : Type*} [MeasurableSpace X]
    [MeasurableSpace N] (p : (Fin n → X) × (Fin n → N)) :
    (piProdMeasurableEquiv n X N).symm p = fun i ↦ (p.1 i, p.2 i) := rfl

private lemma mul_log_div_mul_left (a b : ℝ) :
    a * b * Real.log (a / (a * b)) = a * Real.negMulLog b := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [show a / (a * b) = (a * 1) / (a * b) by ring, mul_div_mul_left 1 b ha, one_div,
      Real.log_inv, Real.negMulLog]; ring

private lemma mul_log_div_mul_right (a b : ℝ) :
    a * b * Real.log (b / (a * b)) = b * Real.negMulLog a := by
  rw [mul_comm a b, mul_log_div_mul_left]

section ResidualObstruction

variable {Ω X N : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
  [MeasurableSingletonClass X] [Fintype N] [MeasurableSpace N] [MeasurableSingletonClass N]

private lemma shannonEntropyRVReal_eq_of_comp_eq {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {A : Ω → α} {B : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) {f : β → α} {g : α → β} (hf : Measurable f)
    (hg : Measurable g) (hAB : A = f ∘ B) (hBA : B = g ∘ A) :
    shannonEntropyRVReal A P = shannonEntropyRVReal B P :=
  le_antisymm (hAB ▸ shannonEntropyRVReal_comp_le hB hf) (hBA ▸ shannonEntropyRVReal_comp_le hA hg)

/-- For any pair $(X, N)$, conditioning $Y = (X, N)$ on $X$ gives $H(X, N \mid X) = H(N \mid X)$. -/
theorem condEntropyRVReal_prod_self_left {X_rv : Ω → X} {N_rv : Ω → N} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X_rv P) (hN : AEMeasurable N_rv P) :
    condEntropyRVReal (fun ω ↦ (X_rv ω, N_rv ω)) X_rv P = condEntropyRVReal N_rv X_rv P := by
  rw [condEntropyRVReal_prod_left hX hN hX]
  have hdet := condEntropyRVReal_comp_self measurable_snd (hN.prodMk hX)
  dsimp only [Function.comp_def] at hdet; linarith

/-- Single-sample independent-residual conditional entropy: for $X \perp N$,
$H(X, N \mid X) = H(N)$. -/
theorem prop_obstruction_condEntropy_eq {X_rv : Ω → X} {N_rv : Ω → N} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X_rv P) (hN : AEMeasurable N_rv P)
    (hindep : X_rv ⟂ᵢ[P] N_rv) :
    condEntropyRVReal (fun ω ↦ (X_rv ω, N_rv ω)) X_rv P = shannonEntropyRVReal N_rv P := by
  rw [condEntropyRVReal_prod_self_left hX hN,
    (condEntropyRVReal_eq_shannonEntropyRVReal_iff hN hX).2 hindep.symm]

/-- Single-sample independent-residual joint entropy: for $X \perp N$,
$H(X, N) = H(X) + H(N)$. -/
theorem prop_obstruction_shannonEntropy_eq {X_rv : Ω → X} {N_rv : Ω → N} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X_rv P) (hN : AEMeasurable N_rv P)
    (hindep : X_rv ⟂ᵢ[P] N_rv) :
    shannonEntropyRVReal (fun ω ↦ (X_rv ω, N_rv ω)) P =
      shannonEntropyRVReal X_rv P + shannonEntropyRVReal N_rv P :=
  (shannonEntropyRVReal_prod_eq_add_iff hX hN).2 hindep

omit [Fintype X] [MeasurableSingletonClass X] [Fintype N] [MeasurableSingletonClass N] in
/-- Single-sample obstruction private leakage: when $X \perp N$, $I(N; X) = 0$. -/
theorem prop_obstruction_single_private {X_rv : Ω → X} {N_rv : Ω → N} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X_rv P) (hN : AEMeasurable N_rv P)
    (hindep : X_rv ⟂ᵢ[P] N_rv) :
    (mutualInfoRV N_rv X_rv P).toReal = 0 := by
  rw [(mutualInfoRV_eq_zero_iff_indepFun hN hX).2 hindep.symm, ENNReal.toReal_zero]

omit [Fintype X] in
/-- For any random variables $X$ and $N$, $I(N; (X, N)) = H(N)$. -/
theorem toReal_mutualInfoRV_snd_prod_self [Finite X] {X_rv : Ω → X} {N_rv : Ω → N} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X_rv P) (hN : AEMeasurable N_rv P) :
    (mutualInfoRV N_rv (fun ω ↦ (X_rv ω, N_rv ω)) P).toReal = shannonEntropyRVReal N_rv P := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hN (hX.prodMk hN)]
  have hdet := condEntropyRVReal_comp_self measurable_snd (hX.prodMk hN)
  dsimp only [Function.comp_def] at hdet; linarith

/-- Single-sample obstruction task information: for $X \perp N$,
$I(N; (X, N)) = H(N) = H(Y \mid X)$. -/
theorem prop_obstruction_single_task {X_rv : Ω → X} {N_rv : Ω → N} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X_rv P) (hN : AEMeasurable N_rv P)
    (hindep : X_rv ⟂ᵢ[P] N_rv) :
    (mutualInfoRV N_rv (fun ω ↦ (X_rv ω, N_rv ω)) P).toReal = shannonEntropyRVReal N_rv P ∧
      (mutualInfoRV N_rv (fun ω ↦ (X_rv ω, N_rv ω)) P).toReal =
        condEntropyRVReal (fun ω ↦ (X_rv ω, N_rv ω)) X_rv P :=
  ⟨toReal_mutualInfoRV_snd_prod_self hX hN,
    (toReal_mutualInfoRV_snd_prod_self hX hN).trans
      (prop_obstruction_condEntropy_eq hX hN hindep).symm⟩

omit [Fintype X] in
/-- Chain-rule diagnostic for $W = N$ and $Y = (X, N)$ with $X \perp N$:
$I(N; Y \mid X) = H(N)$. -/
theorem prop_obstruction_condMutualInfo_eq [Finite X] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace N] [Nonempty N] {X_rv : Ω → X} {N_rv : Ω → N} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X_rv P) (hN : AEMeasurable N_rv P)
    (hindep : X_rv ⟂ᵢ[P] N_rv) :
    (condMutualInfoRV N_rv (fun ω ↦ (X_rv ω, N_rv ω)) X_rv P).toReal =
      shannonEntropyRVReal N_rv P := by
  let _ : Fintype X := Fintype.ofFinite X
  have hchain := toReal_mutualInfoRV_prod_right_eq_add_condMutualInfoRV hN hX (hX.prodMk hN)
  have hpriv := prop_obstruction_single_private hX hN hindep
  have hfull : (mutualInfoRV N_rv (fun ω ↦ (X_rv ω, X_rv ω, N_rv ω)) P).toReal =
      shannonEntropyRVReal N_rv P := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hN (hX.prodMk (hX.prodMk hN))]
    have hdet := condEntropyRVReal_comp_self (measurable_snd.comp measurable_snd)
      (hX.prodMk (hX.prodMk hN))
    dsimp only [Function.comp_def] at hdet; linarith
  linarith

omit [Fintype X] [Fintype N] in
/-- For an i.i.d. paired sample $(X_i, N_i)_{i=1}^n \sim (P_X \otimes P_N)^{\otimes n}$, the block
random variables $X^n$ and $N^n$ are independent. -/
theorem indepFun_block_of_isIIDSample_prod [Finite X] [Finite N] {n : ℕ} {X_seq : Fin n → Ω → X}
    {N_seq : Fin n → Ω → N} {P : Measure Ω} [IsProbabilityMeasure P] {P_X : Measure X}
    {P_N : Measure N} [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_N]
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hN : ∀ i : Fin n, AEMeasurable (N_seq i) P)
    (hXN : IsIIDSample (fun i ω ↦ (X_seq i ω, N_seq i ω)) P (P_X.prod P_N)) :
    (fun ω i ↦ X_seq i ω) ⟂ᵢ[P] (fun ω i ↦ N_seq i ω) := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype N := Fintype.ofFinite N
  have hXN_meas : ∀ i : Fin n, AEMeasurable (fun ω ↦ (X_seq i ω, N_seq i ω)) P :=
    fun i ↦ (hX i).prodMk (hN i)
  have hN_iid : IsIIDSample N_seq P P_N := by
    simpa only [Measure.snd_prod] using hXN.snd hXN_meas
  refine ((condEntropyRVReal_eq_shannonEntropyRVReal_iff (AEMeasurable.of_eval hN)
    (AEMeasurable.of_eval hX)).1 ?_).symm
  rw [condEntropyRVReal_iid_eq hX hN hXN, Measure.prod_swap, condEntropyReal_prod P_N P_X,
    shannonEntropyRVReal_iid_single_eq hN hN_iid]

omit [Fintype X] [Fintype N] in
/-- Block obstruction private leakage: for $W = N^n$ under i.i.d. pairs
$(X_i, N_i)_{i=1}^n \sim (P_X \otimes P_N)^{\otimes n}$, $I(N^n; X^n) = 0$. -/
theorem prop_obstruction_private_info_eq_zero [Finite X] [Finite N] {n : ℕ}
    {X_seq : Fin n → Ω → X} {N_seq : Fin n → Ω → N} {P : Measure Ω} [IsProbabilityMeasure P]
    {P_X : Measure X} {P_N : Measure N} [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_N]
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hN : ∀ i : Fin n, AEMeasurable (N_seq i) P)
    (hXN : IsIIDSample (fun i ω ↦ (X_seq i ω, N_seq i ω)) P (P_X.prod P_N)) :
    (mutualInfoRV (fun ω i ↦ N_seq i ω) (fun ω i ↦ X_seq i ω) P).toReal = 0 :=
  prop_obstruction_single_private (AEMeasurable.of_eval hX) (AEMeasurable.of_eval hN)
    (indepFun_block_of_isIIDSample_prod hX hN hXN)

omit [Fintype X] [Fintype N] in
/-- The release $W = N^n$ is $(X^n, \epsilon_n)$-selectively private for every
$\epsilon_n \ge 0$. -/
theorem prop_obstruction_selectivelyPrivate [Finite X] [Finite N] {n : ℕ}
    {X_seq : Fin n → Ω → X} {N_seq : Fin n → Ω → N} {P : Measure Ω} [IsProbabilityMeasure P]
    {P_X : Measure X} {P_N : Measure N} [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_N]
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hN : ∀ i : Fin n, AEMeasurable (N_seq i) P)
    (hXN : IsIIDSample (fun i ω ↦ (X_seq i ω, N_seq i ω)) P (P_X.prod P_N))
    {ε_n : ℝ} (hε : 0 ≤ ε_n) :
    IsSelectivelyPrivate (fun ω i ↦ N_seq i ω) (fun ω i ↦ X_seq i ω) P ε_n :=
  isSelectivelyPrivate_of_finite <|
    (prop_obstruction_private_info_eq_zero hX hN hXN).trans_le hε

omit [Fintype X] [MeasurableSingletonClass X] [Fintype N] [MeasurableSingletonClass N] in
private lemma aemeasurable_pair_eval {n : ℕ} {X_seq : Fin n → Ω → X} {N_seq : Fin n → Ω → N}
    {P : Measure Ω} (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P)
    (hN : ∀ i : Fin n, AEMeasurable (N_seq i) P) :
    AEMeasurable (fun ω i ↦ (X_seq i ω, N_seq i ω)) P :=
  AEMeasurable.of_eval fun i ↦ (hX i).prodMk (hN i)

/-- Block obstruction task-information identity: for $Y_i = (X_i, N_i)$ with i.i.d. pairs
$(X_i, N_i)_{i=1}^n \sim (P_X \otimes P_N)^{\otimes n}$, $W = N^n$ satisfies
$I(N^n; Y^n) = n H(N) = H(Y^n \mid X^n)$. -/
theorem prop_obstruction_task_info_eq {n : ℕ} {X_seq : Fin n → Ω → X} {N_seq : Fin n → Ω → N}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_X : Measure X} {P_N : Measure N}
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_N]
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hN : ∀ i : Fin n, AEMeasurable (N_seq i) P)
    (hXN : IsIIDSample (fun i ω ↦ (X_seq i ω, N_seq i ω)) P (P_X.prod P_N)) :
    (mutualInfoRV (fun ω i ↦ N_seq i ω) (fun ω i ↦ (X_seq i ω, N_seq i ω)) P).toReal =
        (n : ℝ) * shannonEntropyReal P_N ∧
      condEntropyRVReal (fun ω i ↦ (X_seq i ω, N_seq i ω)) (fun ω i ↦ X_seq i ω) P =
        (n : ℝ) * shannonEntropyReal P_N := by
  have hX_ae := AEMeasurable.of_eval hX
  have hN_ae := AEMeasurable.of_eval hN
  have hXN_ae := aemeasurable_pair_eval hX hN
  have hN_iid : IsIIDSample N_seq P P_N := by
    simpa only [Measure.snd_prod] using hXN.snd fun i ↦ (hX i).prodMk (hN i)
  have hN_ent := shannonEntropyRVReal_iid_single_eq hN hN_iid
  have hprojN : Measurable (fun (f : Fin n → X × N) (i : Fin n) ↦ (f i).2) :=
    Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  refine ⟨?_, ?_⟩
  · rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hN_ae hXN_ae, hN_ent]
    have hdet := condEntropyRVReal_comp_self hprojN hXN_ae
    dsimp only [Function.comp_def] at hdet; linarith
  · have he := condEntropyRVReal_comp_equiv_left (piProdMeasurableEquiv n X N) hXN_ae hX_ae
    dsimp only [Function.comp_def, piProdMeasurableEquiv_apply] at he
    rw [← he, prop_obstruction_condEntropy_eq hX_ae hN_ae
      (indepFun_block_of_isIIDSample_prod hX hN hXN), hN_ent]

omit [Fintype X] in
/-- Full-sample chain-rule diagnostic for the block obstruction release $W = N^n$:
$I(N^n; Y^n \mid X^n) = n H(N)$ while $I(N^n; X^n) = 0$. -/
theorem prop_obstruction_block_condMutualInfo_eq [Finite X] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace N] [Nonempty N] {n : ℕ} {X_seq : Fin n → Ω → X} {N_seq : Fin n → Ω → N}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_X : Measure X} {P_N : Measure N}
    [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_N]
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hN : ∀ i : Fin n, AEMeasurable (N_seq i) P)
    (hXN : IsIIDSample (fun i ω ↦ (X_seq i ω, N_seq i ω)) P (P_X.prod P_N)) :
    (condMutualInfoRV (fun ω i ↦ N_seq i ω) (fun ω i ↦ (X_seq i ω, N_seq i ω))
      (fun ω i ↦ X_seq i ω) P).toReal = (n : ℝ) * shannonEntropyReal P_N := by
  let _ : Fintype X := Fintype.ofFinite X
  have hX_ae := AEMeasurable.of_eval hX
  have hN_ae := AEMeasurable.of_eval hN
  have hXN_ae := aemeasurable_pair_eval hX hN
  have hchain := toReal_mutualInfoRV_prod_right_eq_add_condMutualInfoRV hN_ae hX_ae hXN_ae
  have hpriv := prop_obstruction_private_info_eq_zero hX hN hXN
  have htask := (prop_obstruction_task_info_eq hX hN hXN).1
  have hproj2 : Measurable (fun (f : Fin n → X × N) (i : Fin n) ↦ (f i).2) :=
    Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hfull : (mutualInfoRV (fun ω i ↦ N_seq i ω)
      (fun ω ↦ (fun i ↦ X_seq i ω, fun i ↦ (X_seq i ω, N_seq i ω))) P).toReal =
      (mutualInfoRV (fun ω i ↦ N_seq i ω) (fun ω i ↦ (X_seq i ω, N_seq i ω)) P).toReal := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hN_ae (hX_ae.prodMk hXN_ae),
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hN_ae hXN_ae]
    have hd1 := condEntropyRVReal_comp_self (hproj2.comp measurable_snd) (hX_ae.prodMk hXN_ae)
    have hd2 := condEntropyRVReal_comp_self hproj2 hXN_ae
    dsimp only [Function.comp_def] at hd1 hd2; linarith
  linarith

end ResidualObstruction

section TransferAchievability

private lemma bernoulliMeasure_bool_real_true (p : Set.Icc (0 : ℝ) 1) :
    (ProbabilityTheory.bernoulliMeasure true false p).real {true} = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
    (by simp) (by simp)

private lemma bernoulliMeasure_bool_real_false (p : Set.Icc (0 : ℝ) 1) :
    (ProbabilityTheory.bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
    (by simp) (by simp)

/-- Explicit Bernoulli erasure channel on `Option Y`: on `(ω, b) ∈ Ω × Bool`, outputs
`some (Y_rv ω)` when `b = true` and the erasure symbol `none` when `b = false`. -/
def erasureChannel {Ω Y : Type*} (Y_rv : Ω → Y) (ωb : Ω × Bool) : Option Y :=
  if ωb.2 then some (Y_rv ωb.1) else none

/-- Definitional unfolding of `erasureChannel`. -/
theorem erasureChannel_def {Ω Y : Type*} (Y_rv : Ω → Y) (ωb : Ω × Bool) :
    erasureChannel Y_rv ωb = if ωb.2 then some (Y_rv ωb.1) else none := by
  unfold erasureChannel; rfl

variable {Ω X Y Z N : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
  [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] [Fintype N] [MeasurableSpace N]
  [MeasurableSingletonClass N]

omit [Fintype Z] [MeasurableSingletonClass Z] in
private lemma map_fst_comp_prod {β : Type*} [MeasurableSpace β] {Z_rv : Ω → Z} {P : Measure Ω}
    (ν : Measure β) [IsProbabilityMeasure ν] (hZ : AEMeasurable Z_rv P) :
    (P.prod ν).map (fun ωb : Ω × β ↦ Z_rv ωb.1) = P.map Z_rv := by
  have hfst : (P.prod ν).map Prod.fst = P := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hZ' : AEMeasurable Z_rv ((P.prod ν).map Prod.fst) := by rwa [hfst]
  rw [show (fun ωb : Ω × β ↦ Z_rv ωb.1) = Z_rv ∘ Prod.fst from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hZ' measurable_fst.aemeasurable, hfst]

omit [MeasurableSingletonClass Z] in
/-- Lifting a random variable to a product probability space preserves its real Shannon entropy. -/
theorem shannonEntropyRVReal_fst_prod {β : Type*} [MeasurableSpace β] {Z_rv : Ω → Z}
    {P : Measure Ω} (ν : Measure β) [IsProbabilityMeasure ν] (hZ : AEMeasurable Z_rv P) :
    shannonEntropyRVReal (fun ωb : Ω × β ↦ Z_rv ωb.1) (P.prod ν) = shannonEntropyRVReal Z_rv P := by
  rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def, map_fst_comp_prod ν hZ]

omit [MeasurableSingletonClass X] [MeasurableSingletonClass Y] in
/-- Lifting a pair of random variables to a product space preserves conditional Shannon entropy. -/
theorem condEntropyRVReal_fst_prod {β : Type*} [MeasurableSpace β] {X_rv : Ω → X} {Y_rv : Ω → Y}
    {P : Measure Ω} (ν : Measure β) [IsProbabilityMeasure ν] (hX : AEMeasurable X_rv P)
    (hY : AEMeasurable Y_rv P) :
    condEntropyRVReal (fun ωb : Ω × β ↦ Y_rv ωb.1) (fun ωb : Ω × β ↦ X_rv ωb.1) (P.prod ν) =
      condEntropyRVReal Y_rv X_rv P := by
  rw [condEntropyRVReal_def, condEntropyRVReal_def,
    show (fun ωb : Ω × β ↦ (Y_rv ωb.1, X_rv ωb.1)) =
      fun ωb : Ω × β ↦ (fun ω ↦ (Y_rv ω, X_rv ω)) ωb.1 from rfl,
    map_fst_comp_prod ν (hY.prodMk hX)]

omit [MeasurableSingletonClass X] [MeasurableSingletonClass Y] in
/-- Lifting a pair of random variables to a product space preserves `residualInfoCertRV`. -/
theorem residualInfoCertRV_fst_prod {β : Type*} [MeasurableSpace β] {X_rv : Ω → X} {Y_rv : Ω → Y}
    {P : Measure Ω} (ν : Measure β) [IsProbabilityMeasure ν] (hX : AEMeasurable X_rv P)
    (hY : AEMeasurable Y_rv P) (ε : ℝ) :
    residualInfoCertRV (fun ωb : Ω × β ↦ X_rv ωb.1) (fun ωb : Ω × β ↦ Y_rv ωb.1) (P.prod ν) ε =
      residualInfoCertRV X_rv Y_rv P ε := by
  rw [residualInfoCertRV_def, residualInfoCertRV_def, shannonEntropyRVReal_fst_prod ν hY,
    condEntropyRVReal_fst_prod ν hX hY]

omit [Fintype Y] [MeasurableSingletonClass Y] in
/-- Measurability of `erasureChannel Y_rv` under `P.prod ν`. -/
theorem aemeasurable_erasureChannel {ν : Measure Bool} {Y_rv : Ω → Y} {P : Measure Ω}
    (hY : AEMeasurable Y_rv P) :
    AEMeasurable (erasureChannel Y_rv) (P.prod ν) := by
  have hφ : Measurable (fun yb : Y × Bool ↦ if yb.2 = true then some yb.1 else none) :=
    Measurable.ite (measurable_snd (measurableSet_singleton true))
      (Option.measurable_some.comp measurable_fst) measurable_const
  exact hφ.comp_aemeasurable
    ((hY.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      measurable_snd.aemeasurable)

omit [Fintype Y] [Fintype Z] in
private lemma map_prod_erasureChannel_real_none (p : Set.Icc (0 : ℝ) 1)
    {Z_rv : Ω → Z} {P : Measure Ω} (hZ : AEMeasurable Z_rv P) {g : Z → Y} (hg : Measurable g)
    (z : Z) :
    ((P.prod (ProbabilityTheory.bernoulliMeasure true false p)).map fun ωb : Ω × Bool ↦
      (Z_rv ωb.1, erasureChannel (g ∘ Z_rv) ωb)).real {(z, none)} =
        (1 - (p : ℝ)) * (P.map Z_rv).real {z} := by
  have hZ1 : AEMeasurable (fun ωb : Ω × Bool ↦ Z_rv ωb.1)
      (P.prod (ProbabilityTheory.bernoulliMeasure true false p)) :=
    hZ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hgZ : AEMeasurable (g ∘ Z_rv) P := hg.comp_aemeasurable hZ
  have hpre : (fun ωb : Ω × Bool ↦ (Z_rv ωb.1, erasureChannel (g ∘ Z_rv) ωb)) ⁻¹' {(z, none)} =
      (Z_rv ⁻¹' {z}) ×ˢ ({false} : Set Bool) := by
    ext ⟨ω, b⟩; cases b <;> simp [erasureChannel_def]
  rw [Measure.real, Measure.map_apply_of_aemeasurable (hZ1.prodMk (aemeasurable_erasureChannel hgZ))
    (measurableSet_singleton _), hpre, Measure.prod_prod, ENNReal.toReal_mul,
    ← Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton z), ← Measure.real,
    ← Measure.real, bernoulliMeasure_bool_real_false, mul_comm]

omit [Fintype Y] [Fintype Z] in
private lemma map_prod_erasureChannel_real_some [DecidableEq Y] (p : Set.Icc (0 : ℝ) 1)
    {Z_rv : Ω → Z} {P : Measure Ω} (hZ : AEMeasurable Z_rv P) {g : Z → Y} (hg : Measurable g)
    (z : Z) (y : Y) :
    ((P.prod (ProbabilityTheory.bernoulliMeasure true false p)).map fun ωb : Ω × Bool ↦
      (Z_rv ωb.1, erasureChannel (g ∘ Z_rv) ωb)).real {(z, some y)} =
        if y = g z then (p : ℝ) * (P.map Z_rv).real {z} else 0 := by
  have hZ1 : AEMeasurable (fun ωb : Ω × Bool ↦ Z_rv ωb.1)
      (P.prod (ProbabilityTheory.bernoulliMeasure true false p)) :=
    hZ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hgZ : AEMeasurable (g ∘ Z_rv) P := hg.comp_aemeasurable hZ
  rw [Measure.real, Measure.map_apply_of_aemeasurable (hZ1.prodMk (aemeasurable_erasureChannel hgZ))
    (measurableSet_singleton _)]
  by_cases hy : y = g z
  · subst hy
    have hpre : (fun ωb : Ω × Bool ↦
        (Z_rv ωb.1, erasureChannel (g ∘ Z_rv) ωb)) ⁻¹' {(z, some (g z))} =
        (Z_rv ⁻¹' {z}) ×ˢ ({true} : Set Bool) := by
      ext ⟨ω, b⟩; cases b <;> simp +contextual [erasureChannel_def]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hpre, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton z), ← Measure.real,
      ← Measure.real, bernoulliMeasure_bool_real_true, mul_comm]
  · have hpre : (fun ωb : Ω × Bool ↦ (Z_rv ωb.1, erasureChannel (g ∘ Z_rv) ωb)) ⁻¹' {(z, some y)} =
        ∅ := by
      ext ⟨ω, b⟩; cases b <;> simp +contextual [erasureChannel_def, Ne.symm hy]
    simp [hy, hpre]

private lemma sum_measureReal_singleton_one (μ : Measure Y) [IsProbabilityMeasure μ] :
    ∑ y : Y, μ.real {y} = 1 := by
  have h : μ.real Set.univ = ∑ y : Y, μ.real {y} := by
    rw [show (Set.univ : Set Y) = ↑(Finset.univ : Finset Y) by simp, Measure.real,
      ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
    rfl
  simpa only [probReal_univ] using h.symm

/-- Conditional entropy of $Y$ given $U = \mathrm{erasureChannel}\; Y$:
$H(Y \mid U) = (1 - \alpha) H(Y)$. -/
theorem condEntropyRVReal_erasureChannel {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {Y_rv : Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] (hY : AEMeasurable Y_rv P) :
    condEntropyRVReal (fun ωb ↦ Y_rv ωb.1) (erasureChannel Y_rv)
      (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩)) =
      (1 - α) * shannonEntropyRVReal Y_rv P := by
  classical
  set ρ := (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩)).map
    fun ωb : Ω × Bool ↦ (Y_rv ωb.1, erasureChannel Y_rv ωb)
  have hnone : ∀ y : Y, ρ.real {(y, none)} = (1 - α) * (P.map Y_rv).real {y} :=
    map_prod_erasureChannel_real_none ⟨α, hα₀, hα₁⟩ hY measurable_id
  have hsome : ∀ y y' : Y,
      ρ.real {(y, some y')} = if y' = y then α * (P.map Y_rv).real {y} else 0 :=
    map_prod_erasureChannel_real_some ⟨α, hα₀, hα₁⟩ hY measurable_id
  have hsnd_eq : ∀ u : Option Y, ρ.snd.real {u} = ∑ y : Y, ρ.real {(y, u)} := fun u ↦ by
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton u),
      show Prod.snd ⁻¹' ({u} : Set (Option Y)) =
        ((Finset.univ ×ˢ ({u} : Finset (Option Y)) : Finset (Y × Option Y)) :
          Set (Y × Option Y)) by ext ⟨y', u'⟩; simp [eq_comm],
      ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]
    rfl
  have hsnd_none : ρ.snd.real {none} = 1 - α := by
    rw [hsnd_eq none]
    simp_rw [hnone, ← Finset.mul_sum, sum_measureReal_singleton_one (P.map Y_rv), mul_one]
  have hsnd_some : ∀ y' : Y, ρ.snd.real {some y'} = α * (P.map Y_rv).real {y'} := fun y' ↦ by
    rw [hsnd_eq (some y')]; simp_rw [hsome]; simp
  rw [condEntropyRVReal_def]; change condEntropyReal ρ = (1 - α) * shannonEntropyRVReal Y_rv P
  rw [condEntropyReal_def, Fintype.sum_option, hsnd_none]
  have hsum_some : (∑ y' : Y, ∑ y : Y,
      ρ.real {(y, some y')} * Real.log (ρ.snd.real {some y'} / ρ.real {(y, some y')})) = 0 := by
    refine Finset.sum_eq_zero fun y' _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    rw [hsnd_some y', hsome y y']
    split_ifs with h
    · subst h; by_cases hp : α * (P.map Y_rv).real {y'} = 0 <;> simp [hp]
    · simp
  rw [hsum_some, add_zero, shannonEntropyRVReal_def, shannonEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hnone y, mul_log_div_mul_left]

/-- Mutual information with $U = \mathrm{erasureChannel}\; Y$: $I(U; Y) = \alpha H(Y)$. -/
theorem toReal_mutualInfoRV_erasureChannel_self {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {Y_rv : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P] (hY : AEMeasurable Y_rv P) :
    (mutualInfoRV (erasureChannel Y_rv) (fun ωb ↦ Y_rv ωb.1)
      (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩))).toReal =
      α * shannonEntropyRVReal Y_rv P := by
  have hY1 : AEMeasurable (fun ωb : Ω × Bool ↦ Y_rv ωb.1)
      (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩)) :=
    hY.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hU : AEMeasurable (erasureChannel Y_rv)
      (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩)) :=
    aemeasurable_erasureChannel hY
  rw [mutualInfoRV_comm hU hY1, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY1 hU,
    shannonEntropyRVReal_fst_prod _ hY, condEntropyRVReal_erasureChannel hα₀ hα₁ hY]; ring

/-- Conditional entropy of `erasureChannel (g ∘ Z_rv)` given `Z_rv` equals `Real.binEntropy α`. -/
theorem condEntropyRVReal_erasureChannel_left {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {Z_rv : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z_rv P)
    (g : Z → Y) :
    condEntropyRVReal (erasureChannel (g ∘ Z_rv)) (fun ωb ↦ Z_rv ωb.1)
      (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩)) =
      Real.binEntropy α := by
  classical
  have hg : Measurable g := Measurable.of_discrete
  have hZ1 : AEMeasurable (fun ωb : Ω × Bool ↦ Z_rv ωb.1)
      (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩)) :=
    hZ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hU : AEMeasurable (erasureChannel (g ∘ Z_rv))
      (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩)) :=
    aemeasurable_erasureChannel (hg.comp_aemeasurable hZ)
  set ρ := (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩)).map
    fun ωb : Ω × Bool ↦ (erasureChannel (g ∘ Z_rv) ωb, Z_rv ωb.1)
  have hsnd : ∀ z : Z, ρ.snd.real {z} = (P.map Z_rv).real {z} := fun z ↦ by
    rw [Measure.snd_map_prodMk₀ hU hZ1, map_fst_comp_prod _ hZ]
  have hswap : ∀ (u : Option Y) (z : Z), ρ.real {(u, z)} =
      ((P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩)).map
        fun ωb : Ω × Bool ↦ (Z_rv ωb.1, erasureChannel (g ∘ Z_rv) ωb)).real {(z, u)} :=
    fun u z ↦ by
      rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable (hU.prodMk hZ1)
        (measurableSet_singleton _), Measure.map_apply_of_aemeasurable (hZ1.prodMk hU)
        (measurableSet_singleton _)]; congr 2; ext ωb; simp [and_comm]
  rw [condEntropyRVReal_def]; change condEntropyReal ρ = Real.binEntropy α; rw [condEntropyReal_def]
  have hinner : ∀ z : Z, (∑ u : Option Y,
      ρ.real {(u, z)} * Real.log (ρ.snd.real {z} / ρ.real {(u, z)})) =
      (P.map Z_rv).real {z} * Real.binEntropy α := fun z ↦ by
    rw [Fintype.sum_option, hsnd z, hswap none z,
      map_prod_erasureChannel_real_none ⟨α, hα₀, hα₁⟩ hZ hg z]
    simp_rw [hswap (some _) z, map_prod_erasureChannel_real_some ⟨α, hα₀, hα₁⟩ hZ hg z]
    rw [Finset.sum_eq_single (g z) (fun y _ hy ↦ by simp [hy])
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, mul_log_div_mul_right,
      mul_log_div_mul_right]; ring
  simp_rw [hinner, ← Finset.sum_mul, sum_measureReal_singleton_one (P.map Z_rv), one_mul]

/-- Deterministic-task erasure channel mutual information identity: when $Y = f(X)$,
$H(Y \mid X) = 0$ and $I(U; X) = I(U; Y) = \alpha H(Y)$. -/
theorem toReal_mutualInfoRV_erasureChannel_deterministic {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {X_rv : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X_rv P)
    (f : X → Y) :
    condEntropyRVReal (f ∘ X_rv) X_rv P = 0 ∧
      (mutualInfoRV (erasureChannel (f ∘ X_rv)) (fun ωb ↦ X_rv ωb.1)
        (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩))).toReal =
        α * shannonEntropyRVReal (f ∘ X_rv) P ∧
      (mutualInfoRV (erasureChannel (f ∘ X_rv)) (fun ωb ↦ (f ∘ X_rv) ωb.1)
        (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩))).toReal =
        α * shannonEntropyRVReal (f ∘ X_rv) P := by
  have hf : Measurable f := Measurable.of_discrete
  have hY : AEMeasurable (f ∘ X_rv) P := hf.comp_aemeasurable hX
  have hX1 : AEMeasurable (fun ωb : Ω × Bool ↦ X_rv ωb.1)
      (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩)) :=
    hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hY1 : AEMeasurable (fun ωb : Ω × Bool ↦ (f ∘ X_rv) ωb.1)
      (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩)) :=
    hY.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hU : AEMeasurable (erasureChannel (f ∘ X_rv))
      (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩)) :=
    aemeasurable_erasureChannel hY
  have hIY := toReal_mutualInfoRV_erasureChannel_self hα₀ hα₁ hY
  have hIX : (mutualInfoRV (erasureChannel (f ∘ X_rv)) (fun ωb ↦ X_rv ωb.1)
      (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩))).toReal =
      (mutualInfoRV (erasureChannel (f ∘ X_rv)) (fun ωb ↦ (f ∘ X_rv) ωb.1)
        (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩))).toReal := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hX1,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hY1,
      condEntropyRVReal_erasureChannel_left hα₀ hα₁ hX f,
      show erasureChannel (f ∘ X_rv) = erasureChannel (id ∘ (f ∘ X_rv)) from rfl,
      condEntropyRVReal_erasureChannel_left hα₀ hα₁ hY id]
  exact ⟨condEntropyRVReal_comp_self hf hX, hIX.trans hIY, hIY⟩

private lemma erasureWeight_mem_Icc {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 ≤ ε) :
    let α := if H = 0 then 1 else min 1 (ε / H)
    0 ≤ α ∧ α ≤ 1 := by
  dsimp only; split_ifs with h0
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_min zero_le_one (div_nonneg hε hH), min_le_left 1 _⟩

private lemma erasureWeight_mul_eq_min {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 ≤ ε) :
    (if H = 0 then 1 else min 1 (ε / H)) * H = min H ε := by
  split_ifs with h0
  · subst h0; simp [min_eq_left hε]
  · rw [min_mul_of_nonneg _ _ hH, one_mul, div_mul_cancel₀ _ h0]

/-- Exact transfer achievability for deterministic tasks $Y = f(X)$: erasing $Y$ with weight
$\alpha = \min\{1, \epsilon / H(Y)\}$ attains
$I(U; X') = I(U; Y') = \min\{H(Y), \epsilon\} = \mathsf{h}_\epsilon(X, Y)$. -/
theorem thm_transfer_tight_deterministic {X_rv : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X_rv P) (f : X → Y) {ε : ℝ} (hε : 0 ≤ ε) :
    let H_Y := shannonEntropyRVReal (f ∘ X_rv) P
    let α := if H_Y = 0 then 1 else min 1 (ε / H_Y)
    let Q := P.prod (ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one α))
    let U := erasureChannel (f ∘ X_rv)
    IsProbabilityMeasure Q ∧
      (mutualInfoRV U (fun ωb ↦ X_rv ωb.1) Q).toReal = min H_Y ε ∧
      (mutualInfoRV U (fun ωb ↦ X_rv ωb.1) Q).toReal ≤ ε ∧
      (mutualInfoRV U (fun ωb ↦ (f ∘ X_rv) ωb.1) Q).toReal = min H_Y ε ∧
      (mutualInfoRV U (fun ωb ↦ (f ∘ X_rv) ωb.1) Q).toReal =
        residualInfoCertRV (fun ωb ↦ X_rv ωb.1) (fun ωb ↦ (f ∘ X_rv) ωb.1) Q ε ∧
      (mutualInfoRV U (fun ωb ↦ (f ∘ X_rv) ωb.1) Q).toReal =
        residualInfoCertRV X_rv (f ∘ X_rv) P ε := by
  intro H_Y α Q U
  have hY : AEMeasurable (f ∘ X_rv) P := (Measurable.of_discrete (f := f)).comp_aemeasurable hX
  have hHY : 0 ≤ H_Y := shannonEntropyReal_nonneg (P.map (f ∘ X_rv))
  have ⟨hα₀, hα₁⟩ := erasureWeight_mem_Icc hHY hε
  have hQ : Q = P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩) := by
    dsimp only [Q]; congr 2; exact Set.projIcc_of_mem zero_le_one ⟨hα₀, hα₁⟩
  obtain ⟨hcond0, hIX, hIY⟩ := toReal_mutualInfoRV_erasureChannel_deterministic hα₀ hα₁ hX f
  have hmul : α * H_Y = min H_Y ε := erasureWeight_mul_eq_min hHY hε
  have hcert : residualInfoCertRV X_rv (f ∘ X_rv) P ε = min H_Y ε := by
    rw [residualInfoCertRV_def, hcond0, zero_add]
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hQ, hIX, hmul]
  · rw [hQ, hIX, hmul]; exact min_le_right _ _
  · rw [hQ, hIY, hmul]
  · rw [hQ, residualInfoCertRV_fst_prod _ hX hY, hcert, hIY, hmul]
  · rw [hQ, hIY, hmul, hcert]

/-- Exact transfer achievability for deterministic tasks $Y = f(X)$ when $0 < H(Y)$:
$\alpha = \min\{1, \epsilon / H(Y)\}$ attains
$I(U; Y') = \min\{H(Y), \epsilon\} = \mathsf{h}_\epsilon(X, Y)$. -/
theorem thm_transfer_tight_deterministic_of_pos {X_rv : Ω → X} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X_rv P) (f : X → Y)
    (hHY : 0 < shannonEntropyRVReal (f ∘ X_rv) P) {ε : ℝ} (hε : 0 ≤ ε) :
    let H_Y := shannonEntropyRVReal (f ∘ X_rv) P; let α := min 1 (ε / H_Y)
    let Q := P.prod (ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one α))
    let U := erasureChannel (f ∘ X_rv)
    IsProbabilityMeasure Q ∧
      (mutualInfoRV U (fun ωb ↦ X_rv ωb.1) Q).toReal ≤ ε ∧
      (mutualInfoRV U (fun ωb ↦ (f ∘ X_rv) ωb.1) Q).toReal = min H_Y ε ∧
      (mutualInfoRV U (fun ωb ↦ (f ∘ X_rv) ωb.1) Q).toReal =
        residualInfoCertRV X_rv (f ∘ X_rv) P ε := by
  have h := thm_transfer_tight_deterministic hX f hε
  dsimp only at h ⊢; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hHY.ne'] at h
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

omit [Fintype X] [Fintype N] in
private lemma indepFun_lifted_left_of_indepFun [Finite X] [Finite N] {X_rv : Ω → X} {N_rv : Ω → N}
    {P : Measure Ω} [IsProbabilityMeasure P] (ν : Measure Bool) [IsProbabilityMeasure ν]
    (hX : AEMeasurable X_rv P) (hN : AEMeasurable N_rv P) (hindep : X_rv ⟂ᵢ[P] N_rv) :
    (fun ωb : Ω × Bool ↦ N_rv ωb.1) ⟂ᵢ[P.prod ν] (fun ωb : Ω × Bool ↦ (X_rv ωb.1, ωb.2)) := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype N := Fintype.ofFinite N
  have hN1 : AEMeasurable (fun ωb : Ω × Bool ↦ N_rv ωb.1) (P.prod ν) :=
    hN.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hX1 : AEMeasurable (fun ωb : Ω × Bool ↦ X_rv ωb.1) (P.prod ν) :=
    hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hXB : AEMeasurable (fun ωb : Ω × Bool ↦ (X_rv ωb.1, ωb.2)) (P.prod ν) :=
    hX1.prodMk measurable_snd.aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map hN1 hXB]
  set μ₁ := (P.prod ν).map fun ωb : Ω × Bool ↦ (N_rv ωb.1, (X_rv ωb.1, ωb.2))
  set μ₂ := ((P.prod ν).map fun ωb : Ω × Bool ↦ N_rv ωb.1).prod
    ((P.prod ν).map fun ωb : Ω × Bool ↦ (X_rv ωb.1, ωb.2))
  rw [← μ₁.toPMF_toMeasure, ← μ₂.toPMF_toMeasure, PMF.toMeasure_inj]
  ext ⟨n₀, x₀, b₀⟩
  rw [Measure.toPMF_apply, Measure.toPMF_apply,
    Measure.map_apply_of_aemeasurable (hN1.prodMk hXB) (measurableSet_singleton _),
    show (fun ωb : Ω × Bool ↦ (N_rv ωb.1, (X_rv ωb.1, ωb.2))) ⁻¹' {(n₀, (x₀, b₀))} =
      (N_rv ⁻¹' {n₀} ∩ X_rv ⁻¹' {x₀}) ×ˢ ({b₀} : Set Bool) by ext ⟨ω, b⟩; simp [and_assoc],
    Measure.prod_prod,
    hindep.symm.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton n₀)
      (measurableSet_singleton x₀),
    ← Set.singleton_prod_singleton, Measure.prod_prod, map_fst_comp_prod ν hN,
    Measure.map_apply_of_aemeasurable hN (measurableSet_singleton n₀),
    Measure.map_apply_of_aemeasurable hXB (measurableSet_singleton (x₀, b₀)),
    show (fun ωb : Ω × Bool ↦ (X_rv ωb.1, ωb.2)) ⁻¹' {(x₀, b₀)} =
      (X_rv ⁻¹' {x₀}) ×ˢ ({b₀} : Set Bool) by ext ⟨ω, b⟩; simp,
    Measure.prod_prod, mul_assoc]

private lemma toReal_mutualInfoRV_independent_residual_pair {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {X_rv : Ω → X} {N_rv : Ω → N} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X_rv P) (hN : AEMeasurable N_rv P) (hindep : X_rv ⟂ᵢ[P] N_rv) :
    (mutualInfoRV (fun ωb : Ω × Bool ↦ (N_rv ωb.1, erasureChannel X_rv ωb))
        (fun ωb ↦ X_rv ωb.1)
        (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩))).toReal =
        α * shannonEntropyRVReal X_rv P ∧
      (mutualInfoRV (fun ωb : Ω × Bool ↦ (N_rv ωb.1, erasureChannel X_rv ωb))
        (fun ωb ↦ (X_rv ωb.1, N_rv ωb.1))
        (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩))).toReal =
        shannonEntropyRVReal N_rv P + α * shannonEntropyRVReal X_rv P := by
  set ν := ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩
  set Q := P.prod ν
  have hX1 : AEMeasurable (fun ωb : Ω × Bool ↦ X_rv ωb.1) Q :=
    hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hN1 : AEMeasurable (fun ωb : Ω × Bool ↦ N_rv ωb.1) Q :=
    hN.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hV : AEMeasurable (erasureChannel X_rv) Q := aemeasurable_erasureChannel hX
  have hind := indepFun_lifted_left_of_indepFun ν hX hN hindep
  let ψV : X × Bool → Option X := fun xb ↦ if xb.2 then some xb.1 else none
  let ψVX : X × Bool → Option X × X := fun xb ↦ (if xb.2 then some xb.1 else none, xb.1)
  have hind_NV : (fun ωb : Ω × Bool ↦ N_rv ωb.1) ⟂ᵢ[Q] (erasureChannel X_rv) :=
    hind.comp measurable_id (Measurable.of_discrete (f := ψV))
  have hind_NX : (fun ωb : Ω × Bool ↦ N_rv ωb.1) ⟂ᵢ[Q] (fun ωb : Ω × Bool ↦ X_rv ωb.1) :=
    hind.comp measurable_id measurable_fst
  have hind_NVX : (fun ωb : Ω × Bool ↦ N_rv ωb.1) ⟂ᵢ[Q]
      (fun ωb : Ω × Bool ↦ (erasureChannel X_rv ωb, X_rv ωb.1)) :=
    hind.comp measurable_id (Measurable.of_discrete (f := ψVX))
  have hH_NV := (shannonEntropyRVReal_prod_eq_add_iff hN1 hV).2 hind_NV
  have hH_XN := (shannonEntropyRVReal_prod_eq_add_iff hX1 hN1).2 hind_NX.symm
  have hH_NVX : shannonEntropyRVReal (fun ωb ↦ ((N_rv ωb.1, erasureChannel X_rv ωb), X_rv ωb.1)) Q =
      shannonEntropyRVReal (fun ωb ↦ N_rv ωb.1) Q +
        shannonEntropyRVReal (fun ωb ↦ (erasureChannel X_rv ωb, X_rv ωb.1)) Q := by
    rw [← shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodAssoc ((hN1.prodMk hV).prodMk hX1),
      show (⇑MeasurableEquiv.prodAssoc ∘ fun ωb : Ω × Bool ↦
          ((N_rv ωb.1, erasureChannel X_rv ωb), X_rv ωb.1)) =
        fun ωb : Ω × Bool ↦ (N_rv ωb.1, (erasureChannel X_rv ωb, X_rv ωb.1)) from rfl,
      (shannonEntropyRVReal_prod_eq_add_iff hN1 (hV.prodMk hX1)).2 hind_NVX]
  let f : N × (Option X × X) → (N × Option X) × (X × N) :=
    fun nvx ↦ ((nvx.1, nvx.2.1), (nvx.2.2, nvx.1))
  let g : (N × Option X) × (X × N) → N × (Option X × X) :=
    fun uxy ↦ (uxy.1.1, (uxy.1.2, uxy.2.1))
  have hH_joint : shannonEntropyRVReal
      (fun ωb ↦ ((N_rv ωb.1, erasureChannel X_rv ωb), (X_rv ωb.1, N_rv ωb.1))) Q =
      shannonEntropyRVReal (fun ωb ↦ N_rv ωb.1) Q +
        shannonEntropyRVReal (fun ωb ↦ (erasureChannel X_rv ωb, X_rv ωb.1)) Q := by
    rw [shannonEntropyRVReal_eq_of_comp_eq ((hN1.prodMk hV).prodMk (hX1.prodMk hN1))
        (hN1.prodMk (hV.prodMk hX1)) (f := f) (g := g) Measurable.of_discrete
        Measurable.of_discrete rfl rfl,
      (shannonEntropyRVReal_prod_eq_add_iff hN1 (hV.prodMk hX1)).2 hind_NVX]
  have h1 := toReal_mutualInfoRV_eq_add_sub_joint (hN1.prodMk hV) hX1
  have h1' := toReal_mutualInfoRV_eq_add_sub_joint (hN1.prodMk hV) (hX1.prodMk hN1)
  have h2 := toReal_mutualInfoRV_eq_add_sub_joint hV hX1
  have h3 := toReal_mutualInfoRV_erasureChannel_self hα₀ hα₁ hX
  have h4 := shannonEntropyRVReal_fst_prod ν hN
  exact ⟨by linarith, by linarith⟩

omit [Fintype N] in
/-- Private leakage of the independent-residual erasure release
$U = (N', \mathrm{erasureChannel}\; X)$ for $X \perp N$: $I(U; X') = \alpha H(X)$. -/
theorem toReal_mutualInfoRV_independent_residual_private [Finite N] {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) {X_rv : Ω → X} {N_rv : Ω → N} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X_rv P) (hN : AEMeasurable N_rv P) (hindep : X_rv ⟂ᵢ[P] N_rv) :
    (mutualInfoRV (fun ωb : Ω × Bool ↦ (N_rv ωb.1, erasureChannel X_rv ωb))
      (fun ωb ↦ X_rv ωb.1)
      (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩))).toReal =
      α * shannonEntropyRVReal X_rv P := by
  let _ : Fintype N := Fintype.ofFinite N
  exact (toReal_mutualInfoRV_independent_residual_pair hα₀ hα₁ hX hN hindep).1

/-- Task information of the independent-residual erasure release
$U = (N', \mathrm{erasureChannel}\; X)$ for $Y = (X, N)$ with $X \perp N$:
$I(U; Y') = H(N) + \alpha H(X)$. -/
theorem toReal_mutualInfoRV_independent_residual_task {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {X_rv : Ω → X} {N_rv : Ω → N} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X_rv P) (hN : AEMeasurable N_rv P) (hindep : X_rv ⟂ᵢ[P] N_rv) :
    (mutualInfoRV (fun ωb : Ω × Bool ↦ (N_rv ωb.1, erasureChannel X_rv ωb))
      (fun ωb ↦ (X_rv ωb.1, N_rv ωb.1))
      (P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩))).toReal =
      shannonEntropyRVReal N_rv P + α * shannonEntropyRVReal X_rv P :=
  (toReal_mutualInfoRV_independent_residual_pair hα₀ hα₁ hX hN hindep).2

/-- Exact transfer achievability for independent-residual tasks $Y = (X, N)$ with $X \perp N$:
$U = (N', \mathrm{erasureChannel}\; X)$ attains $I(U; X') \le \epsilon$ and
$I(U; Y') = \mathsf{h}_\epsilon(X, Y)$. -/
theorem thm_transfer_tight_independent_residual {X_rv : Ω → X} {N_rv : Ω → N} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X_rv P) (hN : AEMeasurable N_rv P)
    (hindep : X_rv ⟂ᵢ[P] N_rv) {ε : ℝ} (hε : 0 ≤ ε) :
    let Y_rv := fun ω ↦ (X_rv ω, N_rv ω)
    let H_X := shannonEntropyRVReal X_rv P
    let α := if H_X = 0 then 1 else min 1 (ε / H_X)
    let Q := P.prod (ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one α))
    let U := fun ωb : Ω × Bool ↦ (N_rv ωb.1, erasureChannel X_rv ωb)
    IsProbabilityMeasure Q ∧
      (mutualInfoRV U (fun ωb ↦ X_rv ωb.1) Q).toReal = min H_X ε ∧
      (mutualInfoRV U (fun ωb ↦ X_rv ωb.1) Q).toReal ≤ ε ∧
      (mutualInfoRV U (fun ωb ↦ Y_rv ωb.1) Q).toReal =
        min (shannonEntropyRVReal Y_rv P) (condEntropyRVReal Y_rv X_rv P + ε) ∧
      (mutualInfoRV U (fun ωb ↦ Y_rv ωb.1) Q).toReal =
        residualInfoCertRV (fun ωb ↦ X_rv ωb.1) (fun ωb ↦ Y_rv ωb.1) Q ε ∧
      (mutualInfoRV U (fun ωb ↦ Y_rv ωb.1) Q).toReal = residualInfoCertRV X_rv Y_rv P ε := by
  intro Y_rv H_X α Q U
  have hHX : 0 ≤ H_X := shannonEntropyReal_nonneg (P.map X_rv)
  have ⟨hα₀, hα₁⟩ := erasureWeight_mem_Icc hHX hε
  have hQ : Q = P.prod (ProbabilityTheory.bernoulliMeasure true false ⟨α, hα₀, hα₁⟩) := by
    dsimp only [Q]; congr 2; exact Set.projIcc_of_mem zero_le_one ⟨hα₀, hα₁⟩
  have hmul : α * H_X = min H_X ε := erasureWeight_mul_eq_min hHX hε
  have hIX : (mutualInfoRV U (fun ωb ↦ X_rv ωb.1) Q).toReal = min H_X ε := by
    rw [hQ, toReal_mutualInfoRV_independent_residual_private hα₀ hα₁ hX hN hindep, hmul]
  have hIY : (mutualInfoRV U (fun ωb ↦ Y_rv ωb.1) Q).toReal = residualInfoCertRV X_rv Y_rv P ε := by
    rw [hQ, toReal_mutualInfoRV_independent_residual_task hα₀ hα₁ hX hN hindep, hmul,
      residualInfoCertRV_def, prop_obstruction_shannonEntropy_eq hX hN hindep,
      prop_obstruction_condEntropy_eq hX hN hindep, add_comm H_X, ← min_add_add_left]
  refine ⟨inferInstance, hIX, hIX.trans_le (min_le_right _ _),
    hIY.trans (residualInfoCertRV_def _ _ _ _), ?_, hIY⟩
  rw [residualInfoCertRV_fst_prod _ hX (hX.prodMk hN), hIY]

/-- Blocklength-$n$ transfer achievability for i.i.d. deterministic tasks $Y_i = f(X_i)$: erasing
$Y^n$ attains $I(U; (X^n)') \le \epsilon_n$ and $I(U; (Y^n)') = \min\{n H(Y), \epsilon_n\}$. -/
theorem thm_transfer_tight_block_deterministic {n : ℕ} {X_seq : Fin n → Ω → X} {P : Measure Ω}
    [IsProbabilityMeasure P] {P_X : Measure X} (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P)
    (hX_iid : IsIIDSample X_seq P P_X) (f : X → Y) {ε_n : ℝ} (hε : 0 ≤ ε_n) :
    let Y_seq : Fin n → Ω → Y := fun i ω ↦ f (X_seq i ω)
    let H_Yn := (n : ℝ) * shannonEntropyReal (P_X.map f)
    let α_n := if H_Yn = 0 then 1 else min 1 (ε_n / H_Yn)
    let Q := P.prod (ProbabilityTheory.bernoulliMeasure true false
      (Set.projIcc 0 1 zero_le_one α_n))
    let U := erasureChannel (fun ω i ↦ Y_seq i ω)
    IsProbabilityMeasure Q ∧
      IsSelectivelyPrivate U (fun ωb i ↦ X_seq i ωb.1) Q ε_n ∧
      (mutualInfoRV U (fun ωb i ↦ Y_seq i ωb.1) Q).toReal = min H_Yn ε_n ∧
      (mutualInfoRV U (fun ωb i ↦ Y_seq i ωb.1) Q).toReal =
        residualInfoCertRV (fun ω i ↦ X_seq i ω) (fun ω i ↦ Y_seq i ω) P ε_n := by
  intro Y_seq H_Yn α_n Q U
  have hf : Measurable f := Measurable.of_discrete
  have hY : ∀ i : Fin n, AEMeasurable (Y_seq i) P := fun i ↦ hf.comp_aemeasurable (hX i)
  have hY_iid : IsIIDSample Y_seq P (P_X.map f) := hX_iid.comp hX hf
  have hX_ae : AEMeasurable (fun ω i ↦ X_seq i ω) P := AEMeasurable.of_eval hX
  let F : (Fin n → X) → (Fin n → Y) := fun x i ↦ f (x i)
  have hHYn_eq : shannonEntropyRVReal (F ∘ fun ω i ↦ X_seq i ω) P = H_Yn :=
    shannonEntropyRVReal_iid_single_eq hY hY_iid
  have hdet := thm_transfer_tight_deterministic hX_ae F hε
  dsimp only at hdet; rw [hHYn_eq] at hdet
  exact ⟨hdet.1, isSelectivelyPrivate_of_finite hdet.2.2.1, hdet.2.2.2.1, hdet.2.2.2.2.2⟩

/-- Blocklength-$n$ transfer achievability for i.i.d. independent-residual pairs $(X_i, N_i)$:
$U = (N^n, \mathrm{erasureChannel}\; X^n)$ attains
$I(U; (Y^n)') = \mathsf{h}_{\epsilon_n}(X^n, Y^n)$. -/
theorem thm_transfer_tight_block_independent_residual {n : ℕ} {X_seq : Fin n → Ω → X}
    {N_seq : Fin n → Ω → N} {P : Measure Ω} [IsProbabilityMeasure P] {P_X : Measure X}
    {P_N : Measure N} [IsProbabilityMeasure P_X] [IsProbabilityMeasure P_N]
    (hX : ∀ i : Fin n, AEMeasurable (X_seq i) P) (hN : ∀ i : Fin n, AEMeasurable (N_seq i) P)
    (hXN : IsIIDSample (fun i ω ↦ (X_seq i ω, N_seq i ω)) P (P_X.prod P_N))
    {ε_n : ℝ} (hε : 0 ≤ ε_n) :
    let H_Xn := (n : ℝ) * shannonEntropyReal P_X
    let α_n := if H_Xn = 0 then 1 else min 1 (ε_n / H_Xn)
    let Q := P.prod (ProbabilityTheory.bernoulliMeasure true false
      (Set.projIcc 0 1 zero_le_one α_n))
    let U := fun ωb : Ω × Bool ↦ (fun i ↦ N_seq i ωb.1, erasureChannel (fun ω i ↦ X_seq i ω) ωb)
    IsProbabilityMeasure Q ∧
      IsSelectivelyPrivate U (fun ωb i ↦ X_seq i ωb.1) Q ε_n ∧
      (mutualInfoRV U (fun ωb i ↦ (X_seq i ωb.1, N_seq i ωb.1)) Q).toReal =
        min ((n : ℝ) * shannonEntropyReal (P_X.prod P_N))
          ((n : ℝ) * shannonEntropyReal P_N + ε_n) ∧
      (mutualInfoRV U (fun ωb i ↦ (X_seq i ωb.1, N_seq i ωb.1)) Q).toReal =
        residualInfoCertRV (fun ω i ↦ X_seq i ω) (fun ω i ↦ (X_seq i ω, N_seq i ω)) P ε_n := by
  intro H_Xn α_n Q U
  have hX_ae := AEMeasurable.of_eval hX
  have hN_ae := AEMeasurable.of_eval hN
  have hXN_ae := aemeasurable_pair_eval hX hN
  have hX_iid : IsIIDSample X_seq P P_X := by
    simpa only [Measure.fst_prod] using hXN.fst fun i ↦ (hX i).prodMk (hN i)
  have hHXn_eq : shannonEntropyRVReal (fun ω i ↦ X_seq i ω) P = H_Xn :=
    shannonEntropyRVReal_iid_single_eq hX hX_iid
  have hres := thm_transfer_tight_independent_residual hX_ae hN_ae
    (indepFun_block_of_isIIDSample_prod hX hN hXN) hε
  dsimp only at hres; rw [hHXn_eq] at hres
  let e := (piProdMeasurableEquiv n X N).symm
  have hqmp := Measure.quasiMeasurePreserving_fst (μ := P)
    (ν := ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one α_n))
  have hX1 : AEMeasurable (fun ωb : Ω × Bool ↦ fun i ↦ X_seq i ωb.1) Q :=
    hX_ae.comp_quasiMeasurePreserving hqmp
  have hN1 : AEMeasurable (fun ωb : Ω × Bool ↦ fun i ↦ N_seq i ωb.1) Q :=
    hN_ae.comp_quasiMeasurePreserving hqmp
  have hXN1 : AEMeasurable (fun ωb : Ω × Bool ↦ fun i ↦ (X_seq i ωb.1, N_seq i ωb.1)) Q :=
    hXN_ae.comp_quasiMeasurePreserving hqmp
  have hU_ae : AEMeasurable U Q := hN1.prodMk (aemeasurable_erasureChannel hX_ae)
  have hmi_eq : (mutualInfoRV U (fun ωb i ↦ (X_seq i ωb.1, N_seq i ωb.1)) Q).toReal =
      (mutualInfoRV U (fun ωb ↦ (fun i ↦ X_seq i ωb.1, fun i ↦ N_seq i ωb.1)) Q).toReal := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU_ae hXN1,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU_ae (hX1.prodMk hN1)]
    have he := condEntropyRVReal_comp_equiv_right e hU_ae (hX1.prodMk hN1)
    dsimp only [Function.comp_def, e, piProdMeasurableEquiv_symm_apply] at he; linarith
  have hcert_eq : residualInfoCertRV (fun ω i ↦ X_seq i ω)
      (fun ω ↦ (fun i ↦ X_seq i ω, fun i ↦ N_seq i ω)) P ε_n =
      residualInfoCertRV (fun ω i ↦ X_seq i ω) (fun ω i ↦ (X_seq i ω, N_seq i ω)) P ε_n := by
    have he1 := shannonEntropyRVReal_comp_equiv e (hX_ae.prodMk hN_ae)
    have he2 := condEntropyRVReal_comp_equiv_left e (hX_ae.prodMk hN_ae) hX_ae
    dsimp only [Function.comp_def, e, piProdMeasurableEquiv_symm_apply] at he1 he2
    rw [residualInfoCertRV_def, residualInfoCertRV_def, he1, he2]
  have hcert_val : residualInfoCertRV (fun ω i ↦ X_seq i ω) (fun ω i ↦ (X_seq i ω, N_seq i ω)) P
      ε_n = min ((n : ℝ) * shannonEntropyReal (P_X.prod P_N))
        ((n : ℝ) * shannonEntropyReal P_N + ε_n) := by
    rw [residualInfoCertRV_def,
      shannonEntropyRVReal_iid_single_eq (fun i ↦ (hX i).prodMk (hN i)) hXN,
      (prop_obstruction_task_info_eq hX hN hXN).2]
  refine ⟨hres.1, isSelectivelyPrivate_of_finite hres.2.2.1, ?_, ?_⟩
  · rw [hmi_eq, hres.2.2.2.2.2, hcert_eq, hcert_val]
  · rw [hmi_eq, hres.2.2.2.2.2, hcert_eq]

end TransferAchievability

end Papers.arxiv_2610_15847

end
