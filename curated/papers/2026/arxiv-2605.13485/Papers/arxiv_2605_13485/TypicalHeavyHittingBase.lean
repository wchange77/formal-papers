module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmehdi Jafari Fesharaki, Mohammadamin
   Rami, Aslan Tchamkerten, "Effective Context in Transformers: An Analysis of Fragmentation and
   Tokenization", arXiv:2605.13485 (v1), https://arxiv.org/abs/2605.13485. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13485.Defs
public import Papers.arxiv_2605_13485.GreedyVocab
public import Papers.arxiv_2605_13485.GreedyTokenizer
public import Papers.arxiv_2605_13485.PredictorTransferBase

import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Countable

/-!
# Markov Transition Kernels, $\delta$-Positivity, $p_{\max}$, and Stationary Binary Markov Source

Provides the foundational Markov-source setup for Appendix B of `arXiv:2605.13485v1` (*Effective
Context in
Transformers: An Analysis of Fragmentation and Tokenization*), together with the concrete
stationary 1st-order $\delta$-positive binary Markov process (`boolMarkovKernel`, `boolMarkovLaw`)
used to prove joint non-vacuity.

## Main declarations

- `Papers.arxiv_2605_13485.HasKthOrderMarkovKernel`,
  `Papers.arxiv_2605_13485.IsDeltaPositiveKernel`,
  `Papers.arxiv_2605_13485.IsDeltaPositiveKernel.le_one_div_card`,
  `Papers.arxiv_2605_13485.wordTransitionProb`,
  `Papers.arxiv_2605_13485.wordTransitionProb_append_singleton`,
  `Papers.arxiv_2605_13485.pMax`,
  `Papers.arxiv_2605_13485.pow_le_pMax_of_isDeltaPositive`,
  `Papers.arxiv_2605_13485.le_pMax_append_singleton`.
- `Papers.arxiv_2605_13485.boolMarkovKernel`,
  `Papers.arxiv_2605_13485.boolMarkovKernel_isDeltaPositive`,
  `Papers.arxiv_2605_13485.boolMarkovKernel_non_iid`,
  `Papers.arxiv_2605_13485.boolMarkovLaw`,
  `Papers.arxiv_2605_13485.isProbabilityMeasure_boolMarkovLaw`,
  `Papers.arxiv_2605_13485.isTwoSidedStationary_boolMarkovLaw`,
  `Papers.arxiv_2605_13485.isKthOrderMarkov_boolMarkovLaw`,
  `Papers.arxiv_2605_13485.hasKthOrderMarkovKernel_boolMarkovLaw`.

## Source correspondence

In `main.tex` (Appendix B, lines 2158–2216):
- Assumption 1 (`main.tex:2170-2176`): `HasKthOrderMarkovKernel`, `IsDeltaPositiveKernel`.
- Eq. (6) (`main.tex:2209-2212`): `wordTransitionProb`, `pMax`, `pow_le_pMax_of_isDeltaPositive`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace Papers.arxiv_2605_13485

/-! ### 1. Markov Transition Kernels, $\delta$-Positivity, and $p_{\max}$ -/

section SetupAndPMax

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hfs (hfa.trans (hfg a (Finset.mem_insert_self a s)))

/-- A two-sided process `Y : ℤ → Ω → 𝒴` under `μ` has $k$-th order Markov transition kernel
`P : ContextPredictor k 𝒴` if it is $k$-th order Markov and its one-step cylinder probabilities
factor via `(P c y).toReal` (`assump:hh-delta-positive`). -/
def HasKthOrderMarkovKernel {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (k : ℕ) (P : ContextPredictor k 𝒴) : Prop :=
  IsKthOrderMarkov Y μ k ∧
    ∀ (i : ℤ) (c : Fin k → 𝒴) (y : 𝒴),
      μ.real {ω | pastWindow Y i k ω = c ∧ Y i ω = y} =
        μ.real {ω | pastWindow Y i k ω = c} * (P c y).toReal

/-- Definitional unfolding of `HasKthOrderMarkovKernel`. -/
lemma hasKthOrderMarkovKernel_def {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    (Y : ℤ → Ω → 𝒴) (μ : Measure Ω) (k : ℕ) (P : ContextPredictor k 𝒴) :
    HasKthOrderMarkovKernel Y μ k P = (IsKthOrderMarkov Y μ k ∧
      ∀ (i : ℤ) (c : Fin k → 𝒴) (y : 𝒴),
        μ.real {ω | pastWindow Y i k ω = c ∧ Y i ω = y} =
          μ.real {ω | pastWindow Y i k ω = c} * (P c y).toReal) := by rfl

@[simp, grind =]
lemma hasKthOrderMarkovKernel_iff {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} {k : ℕ} {P : ContextPredictor k 𝒴} :
    HasKthOrderMarkovKernel Y μ k P ↔ IsKthOrderMarkov Y μ k ∧
      ∀ (i : ℤ) (c : Fin k → 𝒴) (y : 𝒴),
        μ.real {ω | pastWindow Y i k ω = c ∧ Y i ω = y} =
          μ.real {ω | pastWindow Y i k ω = c} * (P c y).toReal := by exact Iff.rfl

lemma HasKthOrderMarkovKernel.isKthOrderMarkov {Ω 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] {Y : ℤ → Ω → 𝒴} {μ : Measure Ω} {k : ℕ}
    {P : ContextPredictor k 𝒴} (h : HasKthOrderMarkovKernel Y μ k P) :
    IsKthOrderMarkov Y μ k := h.1

/-- Assumption 1 ($\delta$-positive $k$-th order Markov kernel):
`0 < δ` and every transition probability `(P c y).toReal` is at least `δ`. -/
def IsDeltaPositiveKernel {𝒴 : Type*} {k : ℕ} (P : ContextPredictor k 𝒴) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ (c : Fin k → 𝒴) (y : 𝒴), δ ≤ (P c y).toReal

/-- Definitional unfolding of `IsDeltaPositiveKernel`. -/
lemma isDeltaPositiveKernel_def {𝒴 : Type*} {k : ℕ} (P : ContextPredictor k 𝒴) (δ : ℝ) :
    IsDeltaPositiveKernel P δ = (0 < δ ∧ ∀ (c : Fin k → 𝒴) (y : 𝒴), δ ≤ (P c y).toReal) := by
  rfl

@[simp, grind =]
lemma isDeltaPositiveKernel_iff {𝒴 : Type*} {k : ℕ} {P : ContextPredictor k 𝒴} {δ : ℝ} :
    IsDeltaPositiveKernel P δ ↔ (0 < δ ∧ ∀ (c : Fin k → 𝒴) (y : 𝒴), δ ≤ (P c y).toReal) := by
  exact Iff.rfl

lemma IsDeltaPositiveKernel.pos {𝒴 : Type*} {k : ℕ} {P : ContextPredictor k 𝒴} {δ : ℝ}
    (hP : IsDeltaPositiveKernel P δ) : 0 < δ := hP.1

lemma IsDeltaPositiveKernel.le_toReal {𝒴 : Type*} {k : ℕ} {P : ContextPredictor k 𝒴} {δ : ℝ}
    (hP : IsDeltaPositiveKernel P δ) (c : Fin k → 𝒴) (y : 𝒴) : δ ≤ (P c y).toReal :=
  hP.2 c y

lemma IsDeltaPositiveKernel.mul_card_le_one {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {k : ℕ}
    {P : ContextPredictor k 𝒴} {δ : ℝ} (hP : IsDeltaPositiveKernel P δ) :
    δ * Fintype.card 𝒴 ≤ 1 := by
  let c₀ : Fin k → 𝒴 := fun _ ↦ Classical.arbitrary 𝒴
  have hts : ∑ y : 𝒴, P c₀ y = 1 := (tsum_fintype (P c₀)).symm.trans (PMF.tsum_coe (P c₀))
  have hsum : ∑ y : 𝒴, (P c₀ y).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, hts, ENNReal.toReal_one]
  calc δ * (Fintype.card 𝒴 : ℝ)
      = ∑ _y : 𝒴, δ := by simp [mul_comm]
    _ ≤ ∑ y : 𝒴, (P c₀ y).toReal := Finset.sum_le_sum fun y _ ↦ hP.2 c₀ y
    _ = 1 := hsum

/-- On any nonempty finite alphabet, a $\delta$-positive kernel satisfies `δ ≤ 1 / |𝒴|`. -/
lemma IsDeltaPositiveKernel.le_one_div_card {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {k : ℕ}
    {P : ContextPredictor k 𝒴} {δ : ℝ} (hP : IsDeltaPositiveKernel P δ) :
    δ ≤ 1 / Fintype.card 𝒴 :=
  (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr hP.mul_card_le_one

lemma IsDeltaPositiveKernel.lt_one {𝒴 : Type*} [Fintype 𝒴] {k : ℕ}
    {P : ContextPredictor k 𝒴} {δ : ℝ} (hP : IsDeltaPositiveKernel P δ)
    (hcard : 2 ≤ Fintype.card 𝒴) : δ < 1 := by
  have _ : Nonempty 𝒴 := Fintype.card_pos_iff.mp (by omega)
  have hle : δ ≤ 1 / (Fintype.card 𝒴 : ℝ) := hP.le_one_div_card
  have hc : (2 : ℝ) ≤ Fintype.card 𝒴 := by exact_mod_cast hcard
  have hdiv : (1 : ℝ) / Fintype.card 𝒴 ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hc
  linarith

lemma IsDeltaPositiveKernel.logb_one_div_pos {𝒴 : Type*} [Fintype 𝒴] {k : ℕ}
    {P : ContextPredictor k 𝒴} {δ : ℝ} (hP : IsDeltaPositiveKernel P δ)
    (hcard : 2 ≤ Fintype.card 𝒴) : 0 < Real.logb 2 (1 / δ) :=
  Real.logb_pos (by norm_num) (one_lt_one_div hP.pos (hP.lt_one hcard))

/-- Sequential word transition probability `P(t ∣ c)` induced by $k$-th order kernel `P`. -/
def wordTransitionProb {𝒴 : Type*} {k : ℕ} (P : ContextPredictor k 𝒴) (t : List 𝒴)
    (c : Fin k → 𝒴) : ℝ :=
  (seqProb P c t).toReal

/-- Definitional unfolding of `wordTransitionProb`. -/
lemma wordTransitionProb_def {𝒴 : Type*} {k : ℕ} (P : ContextPredictor k 𝒴) (t : List 𝒴)
    (c : Fin k → 𝒴) : wordTransitionProb P t c = (seqProb P c t).toReal := by rfl

@[simp]
lemma wordTransitionProb_nil {𝒴 : Type*} {k : ℕ} (P : ContextPredictor k 𝒴) (c : Fin k → 𝒴) :
    wordTransitionProb P [] c = 1 := by
  simp [wordTransitionProb_def]

lemma wordTransitionProb_nonneg {𝒴 : Type*} {k : ℕ} (P : ContextPredictor k 𝒴) (t : List 𝒴)
    (c : Fin k → 𝒴) : 0 ≤ wordTransitionProb P t c :=
  ENNReal.toReal_nonneg

lemma wordTransitionProb_le_one {𝒴 : Type*} {k : ℕ} (P : ContextPredictor k 𝒴) (t : List 𝒴)
    (c : Fin k → 𝒴) : wordTransitionProb P t c ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using seqProb_le_one P c t)

lemma wordTransitionProb_append_singleton {𝒴 : Type*} {k : ℕ} (P : ContextPredictor k 𝒴)
    (t : List 𝒴) (a : 𝒴) (c : Fin k → 𝒴) :
    wordTransitionProb P (t ++ [a]) c =
      wordTransitionProb P t c * (P (sufWindow k (List.ofFn c ++ t) (by simp)) a).toReal := by
  rw [wordTransitionProb_def, seqProb_append_singleton, ENNReal.toReal_mul, wordTransitionProb_def]

/-- Maximum context transition probability `p_max(t) := max_{c ∈ 𝒴^k} P(t ∣ c)`. -/
def pMax {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {k : ℕ} (P : ContextPredictor k 𝒴)
    (t : List 𝒴) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun c ↦ wordTransitionProb P t c

/-- Definitional unfolding of `pMax`. -/
lemma pMax_def {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {k : ℕ} (P : ContextPredictor k 𝒴)
    (t : List 𝒴) :
    pMax P t = Finset.univ.sup' Finset.univ_nonempty fun c ↦ wordTransitionProb P t c := by rfl

lemma wordTransitionProb_le_pMax {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {k : ℕ}
    (P : ContextPredictor k 𝒴) (t : List 𝒴) (c : Fin k → 𝒴) :
    wordTransitionProb P t c ≤ pMax P t :=
  Finset.le_sup' (fun c' ↦ wordTransitionProb P t c') (Finset.mem_univ c)

lemma pMax_nonneg {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {k : ℕ} (P : ContextPredictor k 𝒴)
    (t : List 𝒴) : 0 ≤ pMax P t :=
  (wordTransitionProb_nonneg P t (fun _ ↦ Classical.arbitrary 𝒴)).trans
    (wordTransitionProb_le_pMax P t _)

lemma pMax_le_one {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {k : ℕ} (P : ContextPredictor k 𝒴)
    (t : List 𝒴) : pMax P t ≤ 1 :=
  Finset.sup'_le _ _ fun c _ ↦ wordTransitionProb_le_one P t c

/-- Lower bound (Eq. (6)): under `IsDeltaPositiveKernel P δ`, every string
`t` satisfies `δ ^ t.length ≤ pMax P t`. -/
theorem pow_le_pMax_of_isDeltaPositive {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {k : ℕ}
    {P : ContextPredictor k 𝒴} {δ : ℝ} (hP : IsDeltaPositiveKernel P δ) (t : List 𝒴) :
    δ ^ t.length ≤ pMax P t := by
  let c₀ : Fin k → 𝒴 := fun _ ↦ Classical.arbitrary 𝒴
  have hprod : δ ^ t.length ≤ wordTransitionProb P t c₀ := by
    rw [wordTransitionProb_def, seqProb_def, ENNReal.toReal_prod]
    calc δ ^ t.length
        = ∏ _j : Fin t.length, δ := by simp
      _ ≤ ∏ j : Fin t.length, (P _ _).toReal :=
          prod_le_prod_nonneg Finset.univ (fun _ _ ↦ hP.pos.le) fun j _ ↦ hP.2 _ _
  exact hprod.trans (wordTransitionProb_le_pMax P t c₀)

/-- One-step monotonicity under $\delta$-positivity: `δ * pMax P t ≤ pMax P (t ++ [a])`. -/
lemma le_pMax_append_singleton {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {k : ℕ}
    {P : ContextPredictor k 𝒴} {δ : ℝ} (hP : IsDeltaPositiveKernel P δ) (t : List 𝒴)
    (a : 𝒴) : δ * pMax P t ≤ pMax P (t ++ [a]) := by
  obtain ⟨c, -, hc⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun c ↦ wordTransitionProb P t c
  have hstep : δ * wordTransitionProb P t c ≤ wordTransitionProb P (t ++ [a]) c := by
    rw [wordTransitionProb_append_singleton, mul_comm δ _]
    exact mul_le_mul_of_nonneg_left (hP.2 _ a) (wordTransitionProb_nonneg P t c)
  rw [pMax_def, hc]
  exact hstep.trans (wordTransitionProb_le_pMax P (t ++ [a]) c)

end SetupAndPMax

/-! ### 2. Stationary First-Order $\delta$-Positive Binary Markov Source -/

section BoolMarkovSource

/-- Symmetric 2-state 1st-order Markov transition kernel on `Bool` with `P(0 ∣ 0) = P(1 ∣ 1) = 2/3`
and `P(1 ∣ 0) = P(0 ∣ 1) = 1/3` (`δ = 1/3`, strictly non-i.i.d.). -/
def boolMarkovKernel : ContextPredictor 1 Bool := fun c ↦
  PMF.ofFintype
    (fun y : Bool ↦ ENNReal.ofReal (if y = c 0 then (2 / 3 : ℝ) else (1 / 3 : ℝ)))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ by split_ifs <;> norm_num, Fintype.sum_bool]
      cases c 0 <;> simp <;> norm_num)

lemma boolMarkovKernel_apply (c : Fin 1 → Bool) (y : Bool) :
    boolMarkovKernel c y = ENNReal.ofReal (if y = c 0 then (2 / 3 : ℝ) else (1 / 3 : ℝ)) := by rfl

lemma boolMarkovKernel_toReal (c : Fin 1 → Bool) (y : Bool) :
    (boolMarkovKernel c y).toReal = if y = c 0 then (2 / 3 : ℝ) else (1 / 3 : ℝ) := by
  rw [boolMarkovKernel_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]

theorem boolMarkovKernel_isDeltaPositive : IsDeltaPositiveKernel boolMarkovKernel (1 / 3) := by
  refine ⟨by norm_num, fun c y ↦ ?_⟩
  rw [boolMarkovKernel_toReal]
  split_ifs <;> norm_num

theorem boolMarkovKernel_non_iid :
    boolMarkovKernel (fun _ ↦ false) false ≠ boolMarkovKernel (fun _ ↦ true) false := by
  intro h
  have h1 := congrArg ENNReal.toReal h
  rw [boolMarkovKernel_toReal, boolMarkovKernel_toReal] at h1
  norm_num at h1

lemma boolMarkovKernel_toReal_le (c : Fin 1 → Bool) (y : Bool) :
    (boolMarkovKernel c y).toReal ≤ 2 / 3 := by
  rw [boolMarkovKernel_toReal]
  split_ifs <;> norm_num

private lemma boolMarkovKernel_stationary (y : Bool) :
    ∑ x : Bool, PMF.uniformFintype Bool x * boolMarkovKernel (fun _ ↦ x) y =
      PMF.uniformFintype Bool y := by
  have hunif : ∀ b : Bool, PMF.uniformFintype Bool b = ENNReal.ofReal (1 / 2 : ℝ) := fun b ↦ by
    rw [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  simp_rw [hunif, boolMarkovKernel_apply, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (by norm_num)
      (by split_ifs <;> norm_num),
    Fintype.sum_bool]
  congr 1
  cases y <;> simp <;> norm_num

private def markovBlockPMF : (n : ℕ) → PMF (Fin n → Bool)
  | 0 => PMF.pure Fin.elim0
  | m + 1 =>
    (PMF.uniformFintype Bool).bind fun x₀ ↦
      (seqExtendPMF boolMarkovKernel (fun _ ↦ x₀) m).map (Fin.cons x₀)

private lemma markovBlockPMF_zero (v : Fin 0 → Bool) : markovBlockPMF 0 v = 1 := by
  have hv : v = Fin.elim0 := Subsingleton.elim _ _
  subst hv
  simp [markovBlockPMF]

private lemma markovBlockPMF_succ (m : ℕ) (v : Fin (m + 1) → Bool) :
    markovBlockPMF (m + 1) v =
      (2 : ℝ≥0∞)⁻¹ * seqProb boolMarkovKernel (fun _ ↦ v 0) (List.ofFn (Fin.tail v)) := by
  rw [markovBlockPMF, PMF.bind_apply, tsum_fintype]
  have hterm : ∀ x₀ : Bool,
      ((seqExtendPMF boolMarkovKernel (fun _ ↦ x₀) m).map (Fin.cons x₀)) v =
        if x₀ = v 0 then seqProb boolMarkovKernel (fun _ ↦ v 0) (List.ofFn (Fin.tail v))
        else 0 := fun x₀ ↦ by
    rw [PMF.map_apply]
    by_cases hx : x₀ = v 0
    · subst hx
      simp only [↓reduceIte]
      have hts := tsum_ite_eq (Fin.tail v)
        (fun u : Fin m → Bool ↦ seqExtendPMF boolMarkovKernel (fun _ ↦ v 0) m u)
      refine (tsum_congr fun u ↦ ?_).trans (hts.trans (seqExtendPMF_apply _ _ m (Fin.tail v)))
      by_cases hu : u = Fin.tail v
      · subst hu; simp [Fin.cons_self_tail]
      · have hne : v ≠ Fin.cons (v 0) u := fun h ↦ hu (by rw [h, Fin.tail_cons])
        simp [hu, hne]
    · have hzero : ∀ u : Fin m → Bool, v ≠ Fin.cons x₀ u := fun u h ↦
        hx (by have := congrFun h 0; simpa using this.symm)
      simp [hx, hzero]
  simp only [hterm, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]

private lemma list_ofFn_tail_snoc {m : ℕ} (v : Fin (m + 1) → Bool) (a : Bool) :
    List.ofFn (Fin.tail (Fin.snoc (α := fun _ ↦ Bool) v a)) = List.ofFn (Fin.tail v) ++ [a] := by
  refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
  have hj : j < m + 1 := by simp at hj1; omega
  by_cases hjm : j < m
  · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hjm]), List.getElem_ofFn]
    change (Fin.snoc (α := fun _ ↦ Bool) v a) (Fin.succ ⟨j, hj⟩) = v (Fin.succ ⟨j, hjm⟩)
    rw [show (Fin.succ ⟨j, hj⟩ : Fin (m + 2)) = (Fin.succ ⟨j, hjm⟩ : Fin (m + 1)).castSucc from
      rfl, Fin.snoc_castSucc]
  · have hj_eq : j = m := by omega
    rw [List.getElem_ofFn, List.getElem_append_right (by simp; omega)]
    have hidx : j - (List.ofFn (Fin.tail v)).length = 0 := by simp; omega
    simp only [hidx, List.getElem_cons_zero]
    change (Fin.snoc (α := fun _ ↦ Bool) v a) (Fin.succ ⟨j, hj⟩) = a
    rw [show (Fin.succ ⟨j, hj⟩ : Fin (m + 2)) = Fin.last (m + 1) from Fin.ext (by simp; omega),
      Fin.snoc_last]

private lemma sufWindow_one_cons_tail {m : ℕ} (v : Fin (m + 1) → Bool) :
    sufWindow 1 (List.ofFn (fun _ : Fin 1 ↦ v 0) ++ List.ofFn (Fin.tail v)) (by simp) =
      fun _ ↦ v (Fin.last m) := by
  ext j
  have hj0 : j = 0 := Fin.eq_zero j
  subst hj0
  have h1 : List.ofFn (fun _ : Fin 1 ↦ v 0) = [v 0] := List.ofFn_succ
  have hlist : List.ofFn (fun _ : Fin 1 ↦ v 0) ++ List.ofFn (Fin.tail v) = List.ofFn v := by
    rw [h1, List.singleton_append]
    exact List.ofFn_succ.symm
  rw [sufWindow_apply]
  simp_rw [hlist, List.length_ofFn, List.getElem_ofFn]
  congr 1

private lemma markovBlockPMF_snoc (m : ℕ) (v : Fin (m + 1) → Bool) (a : Bool) :
    markovBlockPMF (m + 2) (Fin.snoc (α := fun _ ↦ Bool) v a) =
      markovBlockPMF (m + 1) v * boolMarkovKernel (fun _ ↦ v (Fin.last m)) a := by
  have h0 : Fin.snoc (α := fun _ ↦ Bool) v a 0 = v 0 := by
    change Fin.snoc (α := fun _ ↦ Bool) v a (0 : Fin (m + 1)).castSucc = _
    simp
  rw [markovBlockPMF_succ (m + 1), markovBlockPMF_succ m, h0, list_ofFn_tail_snoc,
    seqProb_append_singleton, sufWindow_one_cons_tail, mul_assoc]

private lemma sum_markovBlockPMF_snoc (n : ℕ) (v : Fin n → Bool) :
    ∑ a : Bool, markovBlockPMF (n + 1) (Fin.snoc (α := fun _ ↦ Bool) v a) =
      markovBlockPMF n v := by
  cases n with
  | zero =>
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    subst hv
    simp_rw [markovBlockPMF_succ 0, List.ofFn_zero, seqProb_nil, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    rw [markovBlockPMF_zero, Nat.cast_ofNat, ENNReal.mul_inv_cancel (by simp) (by simp)]
  | succ m =>
    simp_rw [markovBlockPMF_snoc m v, ← Finset.mul_sum]
    have hsum : ∑ a : Bool, boolMarkovKernel (fun _ ↦ v (Fin.last m)) a = 1 :=
      (tsum_fintype _).symm.trans (PMF.tsum_coe _)
    rw [hsum, mul_one]

private lemma sum_markovBlockPMF_cons (n : ℕ) (v : Fin n → Bool) :
    ∑ a : Bool, markovBlockPMF (n + 1) (Fin.cons a v) = markovBlockPMF n v := by
  cases n with
  | zero =>
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    subst hv
    simp_rw [markovBlockPMF_succ 0, List.ofFn_zero, seqProb_nil, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    rw [markovBlockPMF_zero, Nat.cast_ofNat, ENNReal.mul_inv_cancel (by simp) (by simp)]
  | succ m =>
    have hlist : List.ofFn v = v 0 :: List.ofFn (Fin.tail v) := List.ofFn_succ
    have hpush : ∀ a : Bool, pushWindow (fun _ : Fin 1 ↦ a) (v 0) = fun _ ↦ v 0 := fun a ↦ by
      ext j
      rw [pushWindow_def, Fin.eq_zero j]
      simp
    have hcons : ∀ a : Bool, markovBlockPMF (m + 2) (Fin.cons a v) =
        (PMF.uniformFintype Bool a * boolMarkovKernel (fun _ ↦ a) (v 0)) *
          seqProb boolMarkovKernel (fun _ ↦ v 0) (List.ofFn (Fin.tail v)) := fun a ↦ by
      rw [markovBlockPMF_succ (m + 1), Fin.cons_zero, Fin.tail_cons, hlist, seqProb_cons, hpush,
        PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, mul_assoc]
    simp_rw [hcons, ← Finset.sum_mul, boolMarkovKernel_stationary (v 0),
      PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, markovBlockPMF_succ m]

private lemma map_init_markovBlockPMF (n : ℕ) :
    (markovBlockPMF (n + 1)).toMeasure.map Fin.init = (markovBlockPMF n).toMeasure := by
  refine Measure.ext_of_singleton fun v ↦ ?_
  rw [Measure.map_apply (Measurable.of_discrete (f := Fin.init)) (measurableSet_singleton v)]
  let S : Finset (Fin (n + 1) → Bool) :=
    Finset.univ.image fun a : Bool ↦ Fin.snoc (α := fun _ ↦ Bool) v a
  have hpre : Fin.init ⁻¹' ({v} : Set (Fin n → Bool)) = (S : Set (Fin (n + 1) → Bool)) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, S, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun hu ↦ ⟨u (Fin.last n), by rw [← hu, Fin.snoc_init_self]⟩,
      fun ⟨a, ha⟩ ↦ by rw [← ha, Fin.init_snoc]⟩
  rw [hpre, ← sum_measure_singleton]
  have hinj : Function.Injective (fun a : Bool ↦ Fin.snoc (α := fun _ ↦ Bool) v a) :=
    fun a₁ a₂ h ↦ by simpa using congrFun h (Fin.last n)
  dsimp only [S]
  rw [Finset.sum_image fun a _ b _ h ↦ hinj h]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact sum_markovBlockPMF_snoc n v

private lemma map_tail_markovBlockPMF (n : ℕ) :
    (markovBlockPMF (n + 1)).toMeasure.map Fin.tail = (markovBlockPMF n).toMeasure := by
  refine Measure.ext_of_singleton fun v ↦ ?_
  rw [Measure.map_apply (Measurable.of_discrete (f := Fin.tail)) (measurableSet_singleton v)]
  let S : Finset (Fin (n + 1) → Bool) :=
    Finset.univ.image fun a : Bool ↦ Fin.cons (α := fun _ ↦ Bool) a v
  have hpre : Fin.tail ⁻¹' ({v} : Set (Fin n → Bool)) = (S : Set (Fin (n + 1) → Bool)) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, S, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun hu ↦ ⟨u 0, by rw [← hu, Fin.cons_self_tail]⟩,
      fun ⟨a, ha⟩ ↦ by rw [← ha, Fin.tail_cons]⟩
  rw [hpre, ← sum_measure_singleton]
  have hinj : Function.Injective (fun a : Bool ↦ Fin.cons (α := fun _ ↦ Bool) a v) :=
    fun a₁ a₂ h ↦ by simpa using congrFun h 0
  dsimp only [S]
  rw [Finset.sum_image fun a _ b _ h ↦ hinj h]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact sum_markovBlockPMF_cons n v

private def castFin {n m : ℕ} (h : n = m) (u : Fin n → Bool) : Fin m → Bool :=
  fun j ↦ u ⟨j.1, by omega⟩

private lemma map_castFin_markovBlockPMF {n m : ℕ} (h : n = m) :
    (markovBlockPMF n).toMeasure.map (castFin h) = (markovBlockPMF m).toMeasure := by
  subst h
  have hid : castFin (rfl : n = n) = id := rfl
  rw [hid, Measure.map_id]

private def sliceFin (p n r : ℕ) (u : Fin (p + n + r) → Bool) : Fin n → Bool :=
  fun j ↦ u ⟨p + j.1, by omega⟩

private lemma map_sliceFin_markovBlockPMF (p n r : ℕ) :
    (markovBlockPMF (p + n + r)).toMeasure.map (sliceFin p n r) =
      (markovBlockPMF n).toMeasure := by
  induction p with
  | zero =>
    induction r with
    | zero =>
      have h0n : 0 + n + 0 = n := by omega
      have hid : sliceFin 0 n 0 = castFin h0n := by ext u j; simp [sliceFin, castFin]
      rw [hid, map_castFin_markovBlockPMF h0n]
    | succ r ih =>
      have hcong : 0 + n + (r + 1) = (0 + n + r) + 1 := by omega
      have hcomp : sliceFin 0 n (r + 1) = (sliceFin 0 n r ∘ Fin.init) ∘ castFin hcong := by
        ext u j; simp [sliceFin, Fin.init, castFin]
      rw [hcomp, ← Measure.map_map (Measurable.of_discrete (f := sliceFin 0 n r ∘ Fin.init))
          (Measurable.of_discrete (f := castFin hcong)), map_castFin_markovBlockPMF hcong,
        ← Measure.map_map (Measurable.of_discrete (f := sliceFin 0 n r))
          (Measurable.of_discrete (f := Fin.init)), map_init_markovBlockPMF, ih]
  | succ p ih =>
    have hcong : p + 1 + n + r = (p + n + r) + 1 := by omega
    have htail_eq : sliceFin (p + 1) n r = (sliceFin p n r ∘ Fin.tail) ∘ castFin hcong := by
      ext u j
      simp only [Function.comp_apply, sliceFin, Fin.tail, castFin]
      congr 1; ext; simp; omega
    rw [htail_eq, ← Measure.map_map (Measurable.of_discrete (f := sliceFin p n r ∘ Fin.tail))
        (Measurable.of_discrete (f := castFin hcong)), map_castFin_markovBlockPMF hcong,
      ← Measure.map_map (Measurable.of_discrete (f := sliceFin p n r))
        (Measurable.of_discrete (f := Fin.tail)), map_tail_markovBlockPMF, ih]

private def blockStart (I : Finset ℤ) : ℤ :=
  if h : I.Nonempty then I.min' h else 0

private def blockLen (I : Finset ℤ) : ℕ :=
  if h : I.Nonempty then (I.max' h + 1 - I.min' h).toNat else 0

private lemma blockStart_le_and_lt (I : Finset ℤ) (i : ℤ) (hi : i ∈ I) :
    blockStart I ≤ i ∧ i < blockStart I + blockLen I := by
  have hne : I.Nonempty := ⟨i, hi⟩
  simp only [blockStart, blockLen, hne, ↓reduceDIte]
  have hmin := I.min'_le i hi
  have hmax := I.le_max' i hi
  omega

private def embedBlock (I : Finset ℤ) (a : ℤ) (n : ℕ) (hcov : ∀ i ∈ I, a ≤ i ∧ i < a + n)
    (u : Fin n → Bool) (i : I) : Bool :=
  u ⟨(i.1 - a).toNat, by have := hcov i.1 i.2; omega⟩

private def markovFinLaw (I : Finset ℤ) : Measure (↥I → Bool) :=
  (markovBlockPMF (blockLen I)).toMeasure.map
    (embedBlock I (blockStart I) (blockLen I) (blockStart_le_and_lt I))

private instance isProbabilityMeasure_markovFinLaw (I : Finset ℤ) :
    IsProbabilityMeasure (markovFinLaw I) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance

private lemma map_embedBlock_markovBlockPMF (I : Finset ℤ) (a : ℤ) (n : ℕ)
    (hcov : ∀ i ∈ I, a ≤ i ∧ i < a + n) :
    (markovBlockPMF n).toMeasure.map (embedBlock I a n hcov) = markovFinLaw I := by
  by_cases hI : I.Nonempty
  · let a₀ := blockStart I
    let n₀ := blockLen I
    have hmin_mem := I.min'_mem hI
    have hmax_mem := I.max'_mem hI
    have ha_le : a ≤ a₀ := by
      have h1 := (hcov _ hmin_mem).1
      simpa only [a₀, blockStart, hI, ↓reduceDIte] using h1
    have hb_le : a₀ + n₀ ≤ a + n := by
      have h1 := (hcov _ hmax_mem).2
      have h2 := I.min'_le _ hmax_mem
      simp only [a₀, n₀, blockStart, blockLen, hI, ↓reduceDIte]
      omega
    let p := (a₀ - a).toNat
    let r := (a + n - (a₀ + n₀)).toNat
    have hpnr : n = p + n₀ + r := by omega
    have hcomp : embedBlock I a n hcov =
        (embedBlock I a₀ n₀ (blockStart_le_and_lt I) ∘ sliceFin p n₀ r) ∘ castFin hpnr := by
      ext u ⟨i, hi⟩
      have hi' := blockStart_le_and_lt I i hi
      simp only [Function.comp_apply, embedBlock, sliceFin, castFin]
      congr 1; ext; dsimp only [p, a₀]; omega
    rw [hcomp, ← Measure.map_map (Measurable.of_discrete)
        (Measurable.of_discrete (f := castFin hpnr)),
      map_castFin_markovBlockPMF hpnr,
      ← Measure.map_map (Measurable.of_discrete) (Measurable.of_discrete (f := sliceFin p n₀ r)),
      map_sliceFin_markovBlockPMF]
    rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    subst hI
    have _ : Subsingleton (↥(∅ : Finset ℤ) → Bool) :=
      ⟨fun _ _ ↦ funext fun i ↦ False.elim (Finset.notMem_empty _ i.2)⟩
    have _ : IsProbabilityMeasure
        ((markovBlockPMF n).toMeasure.map (embedBlock ∅ a n hcov)) :=
      (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance
    refine Measure.ext_of_singleton fun v ↦ ?_
    have huniv : ({v} : Set (↥(∅ : Finset ℤ) → Bool)) = Set.univ :=
      Subsingleton.eq_univ_of_nonempty (Set.singleton_nonempty v)
    rw [huniv, measure_univ, measure_univ]

private lemma isProjectiveMeasureFamily_markovFinLaw :
    IsProjectiveMeasureFamily (α := fun _ : ℤ ↦ Bool) markovFinLaw := by
  intro I J hJI
  have hcovJ : ∀ i ∈ J, blockStart I ≤ i ∧ i < blockStart I + blockLen I := fun i hi ↦
    blockStart_le_and_lt I i (hJI hi)
  have hcomp : Finset.restrict₂ (π := fun _ : ℤ ↦ Bool) hJI ∘
      embedBlock I (blockStart I) (blockLen I) (blockStart_le_and_lt I) =
      embedBlock J (blockStart I) (blockLen I) hcovJ := rfl
  change markovFinLaw J = (markovFinLaw I).map (Finset.restrict₂ (π := fun _ : ℤ ↦ Bool) hJI)
  rw [markovFinLaw, markovFinLaw,
    Measure.map_map (Measurable.of_discrete (f := Finset.restrict₂ (π := fun _ : ℤ ↦ Bool) hJI))
      (Measurable.of_discrete
        (f := embedBlock I (blockStart I) (blockLen I) (blockStart_le_and_lt I))),
    hcomp, map_embedBlock_markovBlockPMF J (blockStart I) (blockLen I) hcovJ]
  rfl

/-- Two-sided stationary 1st-order Markov law on `ℤ → Bool` generated by `boolMarkovKernel` and
its uniform stationary distribution `PMF.uniformFintype Bool`. -/
def boolMarkovLaw : Measure (ℤ → Bool) :=
  Classical.choose (TauCeti.Measure.exists_isProjectiveLimit_of_countable
    (X := fun _ : ℤ ↦ Bool) markovFinLaw isProjectiveMeasureFamily_markovFinLaw)

private lemma isProjectiveLimit_boolMarkovLaw :
    IsProjectiveLimit boolMarkovLaw markovFinLaw :=
  (Classical.choose_spec (TauCeti.Measure.exists_isProjectiveLimit_of_countable
    (X := fun _ : ℤ ↦ Bool) markovFinLaw isProjectiveMeasureFamily_markovFinLaw)).2

instance isProbabilityMeasure_boolMarkovLaw : IsProbabilityMeasure boolMarkovLaw :=
  (Classical.choose_spec (TauCeti.Measure.exists_isProjectiveLimit_of_countable
    (X := fun _ : ℤ ↦ Bool) markovFinLaw isProjectiveMeasureFamily_markovFinLaw)).1

private lemma boolMarkovLaw_map_interval (a : ℤ) (n : ℕ) :
    boolMarkovLaw.map (fun (ω : ℤ → Bool) (j : Fin n) ↦ ω (a + j.1)) =
      (markovBlockPMF n).toMeasure := by
  let I : Finset ℤ := (Finset.range n).image fun j : ℕ ↦ a + (j : ℤ)
  have hcov : ∀ i ∈ I, a ≤ i ∧ i < a + n := fun i hi ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range] at hj
    omega
  let e : (↥I → Bool) → (Fin n → Bool) := fun u j ↦
    u ⟨a + j.1, Finset.mem_image.mpr ⟨j.1, Finset.mem_range.mpr j.isLt, rfl⟩⟩
  have hcomp1 : (fun (ω : ℤ → Bool) (j : Fin n) ↦ ω (a + j.1)) = e ∘ I.restrict := rfl
  have hcomp2 : e ∘ embedBlock I a n hcov = id := by
    ext u j
    simp [e, embedBlock]
  rw [hcomp1, ← Measure.map_map (Measurable.of_discrete (f := e)) (Finset.measurable_restrict I),
    isProjectiveLimit_boolMarkovLaw I, ← map_embedBlock_markovBlockPMF I a n hcov,
    Measure.map_map (Measurable.of_discrete (f := e)) (Measurable.of_discrete), hcomp2,
    Measure.map_id]

theorem isTwoSidedStationary_boolMarkovLaw :
    IsTwoSidedStationary (fun (i : ℤ) (ω : ℤ → Bool) ↦ ω i) boolMarkovLaw := by
  refine isTwoSidedStationary_iff.mpr
    ⟨fun i ↦ (measurable_pi_apply i).aemeasurable, measurable_shiftInt 1, ?_⟩
  have hpath : pathLawZ boolMarkovLaw (fun (i : ℤ) (ω : ℤ → Bool) ↦ ω i) = boolMarkovLaw := by
    rw [pathLawZ_def]; exact Measure.map_id
  rw [hpath]
  refine IsProjectiveLimit.unique (P := markovFinLaw) (fun I ↦ ?_)
    isProjectiveLimit_boolMarkovLaw
  let I' : Finset ℤ := I.map (addRightEmbedding 1)
  have hcov : ∀ i ∈ I', blockStart I + 1 ≤ i ∧ i < blockStart I + 1 + blockLen I := fun i hi ↦ by
    obtain ⟨j, hj, hij⟩ := Finset.mem_map.mp hi
    have hj' := blockStart_le_and_lt I j hj
    have heq : j + 1 = i := hij
    omega
  let unshift : (↥I' → Bool) → (↥I → Bool) := fun u i ↦
    u ⟨i.1 + 1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
  have hcomp1 : I.restrict ∘ shiftInt Bool 1 = unshift ∘ I'.restrict := by
    funext ω ⟨j, hj⟩
    simp [Finset.restrict_def, shiftInt_apply, unshift]
  have hcomp2 : unshift ∘ embedBlock I' (blockStart I + 1) (blockLen I) hcov =
      embedBlock I (blockStart I) (blockLen I) (blockStart_le_and_lt I) := by
    ext u ⟨i, hi⟩
    simp only [Function.comp_apply, unshift, embedBlock]
    congr 1; ext; dsimp only; omega
  rw [Measure.map_map (Finset.measurable_restrict I) (measurable_shiftInt 1), hcomp1,
    ← Measure.map_map (Measurable.of_discrete (f := unshift)) (Finset.measurable_restrict I'),
    isProjectiveLimit_boolMarkovLaw I',
    ← map_embedBlock_markovBlockPMF I' (blockStart I + 1) (blockLen I) hcov,
    Measure.map_map (Measurable.of_discrete (f := unshift)) (Measurable.of_discrete), hcomp2]
  rfl

private lemma boolMarkovLaw_cylinder_real (a : ℤ) (n : ℕ) (v : Fin n → Bool) :
    boolMarkovLaw.real {ω : ℤ → Bool | ∀ j : Fin n, ω (a + j.1) = v j} =
      (markovBlockPMF n v).toReal := by
  let eval : (ℤ → Bool) → Fin n → Bool := fun ω j ↦ ω (a + j.1)
  have heval : Measurable eval := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (a + j.1)
  have hpre : {ω : ℤ → Bool | ∀ j : Fin n, ω (a + j.1) = v j} = eval ⁻¹' {v} := by
    ext ω; simp [eval, funext_iff]
  rw [Measure.real, hpre, ← Measure.map_apply heval (measurableSet_singleton v),
    boolMarkovLaw_map_interval a n,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v)]

private lemma setIntegral_biUnion_finset_eq {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Set Ω} (hdisj : Set.PairwiseDisjoint (↑s : Set ι) f)
    (hm : ∀ i ∈ s, MeasurableSet (f i)) {φ : Ω → ℝ} (hφ : Integrable φ μ) :
    ∫ ω in ⋃ i ∈ s, f i, φ ω ∂μ = ∑ i ∈ s, ∫ ω in f i, φ ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj_a : Disjoint (f a) (⋃ x ∈ s, f x) :=
      Set.disjoint_iUnion_right.mpr fun b ↦ Set.disjoint_iUnion_right.mpr fun hb ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb))
          (fun heq ↦ ha (heq ▸ hb))
    have hm_s : MeasurableSet (⋃ x ∈ s, f x) :=
      Finset.measurableSet_biUnion s fun b hb ↦ hm b (Finset.mem_insert_of_mem hb)
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      setIntegral_union hdisj_a hm_s hφ.integrableOn hφ.integrableOn,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        fun b hb ↦ hm b (Finset.mem_insert_of_mem hb)]

private lemma measureReal_biUnion_finset_eq {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Finset ι) {f : ι → Set Ω}
    (hdisj : Set.PairwiseDisjoint (↑s : Set ι) f) (hm : ∀ i ∈ s, MeasurableSet (f i)) :
    μ.real (⋃ i ∈ s, f i) = ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj_a : Disjoint (f a) (⋃ x ∈ s, f x) :=
      Set.disjoint_iUnion_right.mpr fun b ↦ Set.disjoint_iUnion_right.mpr fun hb ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb))
          (fun heq ↦ ha (heq ▸ hb))
    have hm_s : MeasurableSet (⋃ x ∈ s, f x) :=
      Finset.measurableSet_biUnion s fun b hb ↦ hm b (Finset.mem_insert_of_mem hb)
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      measureReal_union hdisj_a hm_s (measure_ne_top μ _) (measure_ne_top μ _),
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        fun b hb ↦ hm b (Finset.mem_insert_of_mem hb)]

theorem isKthOrderMarkov_boolMarkovLaw :
    IsKthOrderMarkov (fun (i : ℤ) (ω : ℤ → Bool) ↦ ω i) boolMarkovLaw 1 := by
  classical
  let Y : ℤ → (ℤ → Bool) → Bool := fun i ω ↦ ω i
  have hYm : ∀ t : ℤ, Measurable (Y t) := fun t ↦ measurable_pi_apply t
  rw [isKthOrderMarkov_iff]
  intro i
  rw [show Set.Ico (i - (1 : ℕ)) i = {i - 1} by ext j; simp; omega, blockCondIndep_iff,
    subsigmaCondIndep_iff_condExp_indicator_eq
      (blockSigma_le _ fun t _ ↦ hYm t) (blockSigma_le _ fun t _ ↦ hYm t)
      (blockSigma_le _ fun t _ ↦ hYm t)]
  have hsub : blockSigma Y ({i - 1} : Set ℤ) ≤ blockSigma Y (Set.Iio i) :=
    blockSigma_mono fun t ht ↦ by
      simp only [Set.mem_singleton_iff] at ht
      change t < i; omega
  rw [sup_of_le_left hsub]
  intro t₁ ht₁
  have hsig_i : blockSigma Y ({i} : Set ℤ) = MeasurableSpace.comap (Y i) inferInstance := by
    rw [blockSigma_def, iSup_singleton]
  rw [hsig_i] at ht₁
  obtain ⟨B, -, rfl⟩ := ht₁
  let S_B : Finset Bool := Finset.univ.filter (· ∈ B)
  have hmem_B : ∀ y : Bool, y ∈ B ↔ y ∈ S_B := fun y ↦ by simp [S_B]
  let f : (ℤ → Bool) → ℝ := (Y i ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))
  let h : Bool → ℝ := fun x ↦ ∑ y ∈ S_B, (boolMarkovKernel (fun _ ↦ x) y).toReal
  let g : (ℤ → Bool) → ℝ := fun ω ↦ h (Y (i - 1) ω)
  have hg_sm1 : StronglyMeasurable[blockSigma Y ({i - 1} : Set ℤ)] g :=
    (Measurable.of_discrete (f := h)).stronglyMeasurable.comp_measurable
      (measurable_blockSigma_of_mem (Set.mem_singleton (i - 1)))
  have hg_smI : StronglyMeasurable[blockSigma Y (Set.Iio i)] g := hg_sm1.mono hsub
  have hf_int : Integrable f boolMarkovLaw :=
    (integrable_const (1 : ℝ)).indicator ((hYm i) (Set.toFinite B).measurableSet)
  have hg_int : Integrable g boolMarkovLaw := by
    refine Integrable.of_bound (hg_sm1.mono (blockSigma_le _ fun t _ ↦ hYm t)).aestronglyMeasurable
      2 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun y _ ↦ ENNReal.toReal_nonneg)]
    calc ∑ y ∈ S_B, (boolMarkovKernel (fun _ ↦ Y (i - 1) ω) y).toReal
        ≤ ∑ _y ∈ S_B, (1 : ℝ) := Finset.sum_le_sum fun y _ ↦
            ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ y)
      _ = (S_B.card : ℝ) := by simp
      _ ≤ 2 := by
          have hc : S_B.card ≤ Fintype.card Bool := Finset.card_le_univ S_B
          rw [Fintype.card_bool] at hc
          exact_mod_cast hc
  let 𝒞 : Set (Set (ℤ → Bool)) :=
    {s | ∃ n : ℕ, 1 ≤ n ∧ MeasurableSet[blockSigma Y ((Finset.Ico (i - n) i : Finset ℤ) : Set ℤ)] s}
  have h𝒞_pi : IsPiSystem 𝒞 := by
    rintro s₁ ⟨n₁, hn₁, hs₁⟩ s₂ ⟨n₂, hn₂, hs₂⟩ _
    refine ⟨max n₁ n₂, le_trans hn₁ (le_max_left _ _), ?_⟩
    have hsub1 : (Finset.Ico (i - (n₁ : ℤ)) i : Set ℤ) ⊆
        (Finset.Ico (i - (max n₁ n₂ : ℕ)) i : Set ℤ) := by
      intro t ht; simp only [Finset.mem_coe, Finset.mem_Ico] at ht ⊢; omega
    have hsub2 : (Finset.Ico (i - (n₂ : ℤ)) i : Set ℤ) ⊆
        (Finset.Ico (i - (max n₁ n₂ : ℕ)) i : Set ℤ) := by
      intro t ht; simp only [Finset.mem_coe, Finset.mem_Ico] at ht ⊢; omega
    exact (blockSigma_mono hsub1 _ hs₁).inter (blockSigma_mono hsub2 _ hs₂)
  have hgen : blockSigma Y (Set.Iio i) = MeasurableSpace.generateFrom 𝒞 := by
    refine le_antisymm ?_ ?_
    · rw [blockSigma_le_iff]
      intro t ht
      have hti : t < i := ht
      let n : ℕ := (i - t).toNat
      have hn1 : 1 ≤ n := by dsimp [n]; omega
      have hmemI : t ∈ (Finset.Ico (i - n) i : Set ℤ) := by
        simp only [Finset.mem_coe, Finset.mem_Ico]; dsimp [n]; omega
      intro U hU
      exact MeasurableSpace.measurableSet_generateFrom ⟨n, hn1,
        measurable_blockSigma_of_mem hmemI hU⟩
    · refine MeasurableSpace.generateFrom_le fun s ⟨n, _, hs⟩ ↦ ?_
      exact blockSigma_mono (fun t ht ↦ by
        simp only [Finset.mem_coe, Finset.mem_Ico] at ht; exact ht.2) _ hs
  have hbasic : ∀ s ∈ 𝒞,
      ∫ ω in s, g ω ∂boolMarkovLaw = ∫ ω in s, f ω ∂boolMarkovLaw := by
    rintro s ⟨n, hn, hs_n⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let I : Finset ℤ := Finset.Ico (i - ((m + 1 : ℕ) : ℤ)) i
    have hcomap := blockSigma_coe_eq_comap_finset_restrict Y I
    rw [hcomap] at hs_n
    obtain ⟨A, -, rfl⟩ := hs_n
    let toFin : (↥I → Bool) → Fin (m + 1) → Bool := fun u j ↦
      u ⟨(i - ((m + 1 : ℕ) : ℤ)) + j.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    let S_A : Finset (Fin (m + 1) → Bool) := Finset.univ.filter fun v ↦ ∃ u ∈ A, toFin u = v
    let C : (Fin (m + 1) → Bool) → Set (ℤ → Bool) := fun v ↦
      {ω | ∀ j : Fin (m + 1), ω ((i - ((m + 1 : ℕ) : ℤ)) + j.1) = v j}
    have hpre_eq : (fun ω ↦ I.restrict fun t ↦ Y t ω) ⁻¹' A = ⋃ v ∈ S_A, C v := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, S_A, Finset.mem_filter,
        Finset.mem_univ, true_and, C, Set.mem_ofPred_eq]
      constructor
      · intro hω
        refine ⟨fun j ↦ ω ((i - ((m + 1 : ℕ) : ℤ)) + j.1), ⟨_, hω, ?_⟩, fun _ ↦ rfl⟩
        ext j; rfl
      · rintro ⟨v, ⟨u, huA, huv⟩, hω⟩
        have heq_u : I.restrict (fun t ↦ Y t ω) = u := by
          ext ⟨t, ht⟩
          have ht' := Finset.mem_Ico.mp ht
          let j : Fin (m + 1) := ⟨(t - (i - ((m + 1 : ℕ) : ℤ))).toNat, by omega⟩
          have hj_eq : (i - ((m + 1 : ℕ) : ℤ)) + j.1 = t := by dsimp [j]; omega
          have h1 := hω j
          have h2 := congrFun huv j
          dsimp [toFin] at h2
          have hu_eq : u ⟨t, ht⟩ = u ⟨(i - ((m + 1 : ℕ) : ℤ)) + j.1,
              Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩ :=
            congrArg u (Subtype.ext hj_eq.symm)
          push_cast at h2 hu_eq hj_eq
          change Y t ω = u ⟨t, ht⟩
          rw [hu_eq, h2, ← h1]
          dsimp [Y]
          rw [hj_eq]
        exact heq_u ▸ huA
    have hC_meas : ∀ v : Fin (m + 1) → Bool, MeasurableSet (C v) := fun v ↦ by
      rw [show C v = ⋂ j : Fin (m + 1), Y ((i - ((m + 1 : ℕ) : ℤ)) + j.1) ⁻¹' {v j} by
        ext ω; simp [C, Y]]
      exact MeasurableSet.iInter fun j ↦ (hYm _) (measurableSet_singleton _)
    have hC_disj : Set.PairwiseDisjoint (↑S_A : Set (Fin (m + 1) → Bool)) C :=
      fun v₁ _ v₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
        hne (funext fun j ↦ (h1 j).symm.trans (h2 j))
    rw [hpre_eq, setIntegral_biUnion_finset_eq S_A hC_disj (fun v _ ↦ hC_meas v) hg_int,
      setIntegral_biUnion_finset_eq S_A hC_disj (fun v _ ↦ hC_meas v) hf_int]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hg_const : ∀ ω ∈ C v, g ω = h (v (Fin.last m)) := fun ω hω ↦ by
      have hlast := hω (Fin.last m)
      have hidx : (i - ((m + 1 : ℕ) : ℤ)) + (Fin.last m).1 = i - 1 := by simp; omega
      rw [hidx] at hlast
      dsimp [g, Y]
      rw [hlast]
    rw [setIntegral_congr_fun (hC_meas v) hg_const, setIntegral_const, smul_eq_mul,
      boolMarkovLaw_cylinder_real]
    have h_lhs : (markovBlockPMF (m + 1) v).toReal * h (v (Fin.last m)) =
        ∑ y ∈ S_B, (markovBlockPMF (m + 2) (Fin.snoc (α := fun _ ↦ Bool) v y)).toReal := by
      dsimp [h]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [markovBlockPMF_snoc, ENNReal.toReal_mul]
    rw [h_lhs]
    have hf_eq : ∫ ω in C v, f ω ∂boolMarkovLaw = boolMarkovLaw.real (C v ∩ Y i ⁻¹' B) := by
      rw [setIntegral_indicator ((hYm i) (Set.toFinite B).measurableSet),
        setIntegral_const, smul_eq_mul, mul_one]
    let D : Bool → Set (ℤ → Bool) := fun y ↦
      {ω | ∀ j : Fin (m + 2),
        ω ((i - ((m + 1 : ℕ) : ℤ)) + j.1) = Fin.snoc (α := fun _ ↦ Bool) v y j}
    have hinter_eq : C v ∩ Y i ⁻¹' B = ⋃ y ∈ S_B, D y := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, hmem_B, Set.mem_iUnion,
        C, D, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hωC, hωB⟩
        refine ⟨Y i ω, hωB, fun j ↦ ?_⟩
        induction j using Fin.lastCases with
        | last => rw [Fin.snoc_last]; simp [Y]
        | cast k => rw [Fin.snoc_castSucc]; exact hωC k
      · rintro ⟨y, hyB, hωD⟩
        refine ⟨fun j ↦ ?_, ?_⟩
        · have h1 := hωD j.castSucc
          simpa only [Fin.val_castSucc, Fin.snoc_castSucc] using h1
        · have h1 := hωD (Fin.last (m + 1))
          rw [Fin.snoc_last] at h1
          have hidx : (i - ((m + 1 : ℕ) : ℤ)) + (Fin.last (m + 1)).1 = i := by simp
          rw [hidx] at h1
          change ω i ∈ S_B
          rwa [h1]
    have hD_meas : ∀ y : Bool, MeasurableSet (D y) := fun y ↦ by
      rw [show D y = ⋂ j : Fin (m + 2),
          Y ((i - ((m + 1 : ℕ) : ℤ)) + j.1) ⁻¹' {Fin.snoc (α := fun _ ↦ Bool) v y j} by
        ext ω; simp [D, Y]]
      exact MeasurableSet.iInter fun j ↦ (hYm _) (measurableSet_singleton _)
    have hD_disj : Set.PairwiseDisjoint (↑S_B : Set Bool) D :=
      fun y₁ _ y₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        have a1 := h1 (Fin.last (m + 1))
        have a2 := h2 (Fin.last (m + 1))
        rw [Fin.snoc_last] at a1 a2
        exact hne (a1.symm.trans a2)
    rw [hf_eq, hinter_eq,
      measureReal_biUnion_finset_eq boolMarkovLaw S_B hD_disj fun y _ ↦ hD_meas y]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact (boolMarkovLaw_cylinder_real (i - ((m + 1 : ℕ) : ℤ)) (m + 2)
      (Fin.snoc (α := fun _ ↦ Bool) v y)).symm
  have hint_eq : ∀ s : Set (ℤ → Bool), MeasurableSet[blockSigma Y (Set.Iio i)] s →
      ∫ ω in s, g ω ∂boolMarkovLaw = ∫ ω in s, f ω ∂boolMarkovLaw := by
    have hm_le := blockSigma_le (Z := Y) (Set.Iio i) fun t _ ↦ hYm t
    intro s hs
    refine MeasurableSpace.induction_on_inter (C := fun s _ ↦
        ∫ ω in s, g ω ∂boolMarkovLaw = ∫ ω in s, f ω ∂boolMarkovLaw)
      hgen h𝒞_pi (by simp) hbasic ?_ ?_ s hs
    · intro t htm hit
      have huniv : ∫ ω, g ω ∂boolMarkovLaw = ∫ ω, f ω ∂boolMarkovLaw := by
        rw [← setIntegral_univ (f := g), ← setIntegral_univ (f := f)]
        exact hbasic Set.univ ⟨1, le_rfl, MeasurableSet.univ⟩
      have htm0 : NullMeasurableSet t boolMarkovLaw := (hm_le _ htm).nullMeasurableSet
      linarith [integral_add_compl₀ htm0 hg_int, integral_add_compl₀ htm0 hf_int]
    · intro ts hdisj htm hi
      exact (hasSum_integral_iUnion (fun k ↦ hm_le _ (htm k)) hdisj hg_int.integrableOn).unique
        ((funext hi : (fun k ↦ ∫ ω in ts k, g ω ∂boolMarkovLaw) =
            fun k ↦ ∫ ω in ts k, f ω ∂boolMarkovLaw) ▸
          hasSum_integral_iUnion (fun k ↦ hm_le _ (htm k)) hdisj hf_int.integrableOn)
  have heq1 : g =ᵐ[boolMarkovLaw] boolMarkovLaw[f | blockSigma Y (Set.Iio i)] :=
    ae_eq_condExp_of_forall_setIntegral_eq (blockSigma_le _ fun t _ ↦ hYm t) hf_int
      (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ hint_eq s hs) hg_smI.aestronglyMeasurable
  have heq2 : g =ᵐ[boolMarkovLaw] boolMarkovLaw[f | blockSigma Y ({i - 1} : Set ℤ)] :=
    ae_eq_condExp_of_forall_setIntegral_eq (blockSigma_le _ fun t _ ↦ hYm t) hf_int
      (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ hint_eq s (hsub s hs))
      hg_sm1.aestronglyMeasurable
  exact heq1.symm.trans heq2

theorem hasKthOrderMarkovKernel_boolMarkovLaw :
    HasKthOrderMarkovKernel (fun (i : ℤ) (ω : ℤ → Bool) ↦ ω i) boolMarkovLaw 1
      boolMarkovKernel := by
  refine ⟨isKthOrderMarkov_boolMarkovLaw, fun i c y ↦ ?_⟩
  have h1 : {ω : ℤ → Bool | pastWindow (fun (t : ℤ) (ω' : ℤ → Bool) ↦ ω' t) i 1 ω = c} =
      {ω : ℤ → Bool | ∀ j : Fin 1, ω ((i - 1) + j.1) = c j} := by
    ext ω
    simp [funext_iff, pastWindow_apply]
  have h2 : {ω : ℤ → Bool | pastWindow (fun (t : ℤ) (ω' : ℤ → Bool) ↦ ω' t) i 1 ω = c ∧
        ω i = y} =
      {ω : ℤ → Bool | ∀ j : Fin 2,
        ω ((i - 1) + j.1) = Fin.snoc (α := fun _ ↦ Bool) c y j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, funext_iff, pastWindow_apply]
    constructor
    · rintro ⟨hc, hy⟩ j
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        simpa using hy
      | cast k =>
        have hk0 : k = 0 := Fin.eq_zero k
        subst hk0
        simpa [Fin.snoc_castSucc] using hc 0
    · intro h
      refine ⟨fun k ↦ ?_, ?_⟩
      · have hk0 : k = 0 := Fin.eq_zero k
        subst hk0
        simpa [Fin.snoc_castSucc] using h (0 : Fin 1).castSucc
      · have h1' := h (Fin.last 1)
        rw [Fin.snoc_last] at h1'
        simpa using h1'
  rw [h1, h2, boolMarkovLaw_cylinder_real (i - 1) 1 c,
    boolMarkovLaw_cylinder_real (i - 1) 2 (Fin.snoc (α := fun _ ↦ Bool) c y),
    markovBlockPMF_snoc 0 c y, ENNReal.toReal_mul]
  congr 2

end BoolMarkovSource

end Papers.arxiv_2605_13485
