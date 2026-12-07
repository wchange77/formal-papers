module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Seyyed Ali Hashemi, Marco Mondelli, Arman
Fazeli, Alexander Vardy, John Cioffi, and Andrea Goldsmith, "Parallelism versus Latency in
Simplified Successive-Cancellation Decoding of Polar Codes", arXiv:2012.13378 (v1),
https://arxiv.org/abs/2012.13378v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2012_13378.ArikanBounds

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Step Polarized Synthetic Channels and the Bhattacharyya Process

Formalization of $n$-step polarized synthetic channels $W_n^{(b)}$, $n$-step symmetric capacity
conservation, prefix bit-path composition, multi-step Bhattacharyya doubling bounds, and the
uniform random Bhattacharyya process $Z_n = Z(W_n)$ over arbitrary measurable output alphabets
`[MeasurableSpace Y]` via `ProbabilityTheory.Kernel Bool Y` from Section II-A (`\eqref{eq:eqBMSC}`)
of Hashemi, Mondelli, Fazeli, Vardy, Cioffi, and Goldsmith, *Parallelism versus Latency in
Simplified Successive-Cancellation Decoding of Polar Codes* (`arXiv:2012.13378v1`).

## Main declarations

- `Papers.arxiv_2012_13378.PolarStepOutput`, `Papers.arxiv_2012_13378.polarChannelStep`,
  `Papers.arxiv_2012_13378.IsBMSChannel.polarChannelStep`.
- `Papers.arxiv_2012_13378.PolarOutput`, `Papers.arxiv_2012_13378.polarSyntheticChannel`,
  `Papers.arxiv_2012_13378.IsBMSChannel.polarSyntheticChannel`,
  `Papers.arxiv_2012_13378.sum_symmetricCapacity_polarSyntheticChannel`.
- `Papers.arxiv_2012_13378.polarBhattacharyya`,
  `Papers.arxiv_2012_13378.polarBhattacharyya_succ_of_last_eq_true`,
  `Papers.arxiv_2012_13378.le_polarBhattacharyya_succ_of_last_eq_false`,
  `Papers.arxiv_2012_13378.polarBhattacharyya_succ_le_of_last_eq_false`.
- `Papers.arxiv_2012_13378.appendBits`,
  `Papers.arxiv_2012_13378.polarBhattacharyya_appendBits`,
  `Papers.arxiv_2012_13378.symmetricCapacity_polarSyntheticChannel_appendBits`,
  `Papers.arxiv_2012_13378.polarBhattacharyya_le_two_pow_mul`,
  `Papers.arxiv_2012_13378.one_sub_polarBhattacharyya_le_two_pow_mul`.
- `Papers.arxiv_2012_13378.polarBhattacharyyaPMF`,
  `Papers.arxiv_2012_13378.polarBhattacharyyaProb`,
  `Papers.arxiv_2012_13378.polarBhattacharyyaProb_eq_card_div`.

## Source correspondence

In `main.tex`:
- `\eqref{eq:mapch}` (iterated $n$ times): `PolarStepOutput`, `polarChannelStep`, `PolarOutput`,
  `polarSyntheticChannel`, `IsBMSChannel.polarSyntheticChannel`,
  `sum_symmetricCapacity_polarSyntheticChannel`, `appendBits`,
  `symmetricCapacity_polarSyntheticChannel_appendBits`.
- `\eqref{eq:eqBMSC}`: `polarBhattacharyya`, `polarBhattacharyya_succ_of_last_eq_true`,
  `le_polarBhattacharyya_succ_of_last_eq_false`, `polarBhattacharyya_succ_le_of_last_eq_false`,
  `polarBhattacharyya_appendBits`, `polarBhattacharyya_le_two_pow_mul`,
  `one_sub_polarBhattacharyya_le_two_pow_mul`, `polarBhattacharyyaPMF`,
  `polarBhattacharyyaProb`, `polarBhattacharyyaProb_eq_card_div`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_13378

open scoped BigOperators ENNReal NNReal
open Finset Set InformationTheory MeasureTheory ProbabilityTheory

universe u

/-! ### Single-step indexed output alphabet and recursive $n$-step synthetic channels -/

/-- Single-step polarized output alphabet for step bit `a : Bool`: `Y × Y` when `a = false`
and `Y × Y × Bool` when `a = true`. Kept strictly in universe `u` so nested synthetic channels
remain in the same universe. -/
@[expose] def PolarStepOutput (Y : Type u) (a : Bool) : Type u :=
  match a with | false => Y × Y | true => Y × Y × Bool

/-- Measurable space instance for `PolarStepOutput Y a`. -/
scoped instance instMeasurableSpacePolarStepOutput (Y : Type u) [MeasurableSpace Y] (a : Bool) :
    MeasurableSpace (PolarStepOutput Y a) :=
  match a with
  | false => inferInstanceAs (MeasurableSpace (Y × Y))
  | true => inferInstanceAs (MeasurableSpace (Y × Y × Bool))

/-- Finite output-alphabet instance for `PolarStepOutput Y a`. -/
scoped instance instFintypePolarStepOutput (Y : Type u) [Fintype Y] (a : Bool) :
    Fintype (PolarStepOutput Y a) := by
  cases a <;> dsimp [PolarStepOutput] <;> infer_instance

/-- Single-step polarized synthetic channel $W^a$ for `a : Bool`: `polarChannelMinus W` when
`a = false` and `polarChannelPlus W` when `a = true`. -/
def polarChannelStep {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) (a : Bool) :
    Kernel Bool (PolarStepOutput Y a) :=
  match a with | false => polarChannelMinus W | true => polarChannelPlus W

/-- Definitional unfolding of `polarChannelStep`. -/
theorem polarChannelStep_def {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) (a : Bool) :
    polarChannelStep W a =
      match a with | false => polarChannelMinus W | true => polarChannelPlus W := by rfl

@[simp, grind =]
theorem polarChannelStep_false {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) :
    polarChannelStep W false = polarChannelMinus W := by rfl

@[simp, grind =]
theorem polarChannelStep_true {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) :
    polarChannelStep W true = polarChannelPlus W := by rfl

/-- `polarChannelStep W a` is a Markov kernel whenever `W` is a Markov kernel. -/
scoped instance instIsMarkovKernelPolarChannelStep {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] (a : Bool) :
    IsMarkovKernel (polarChannelStep W a) := by
  cases a
  · exact instIsMarkovKernelPolarChannelMinus W
  · exact instIsMarkovKernelPolarChannelPlus W

/-- Single-step channel polarization preserves `IsBMSChannel`. -/
theorem IsBMSChannel.polarChannelStep {Y : Type u} [MeasurableSpace Y] {W : Kernel Bool Y}
    [IsMarkovKernel W] (hW : IsBMSChannel W) (a : Bool) :
    IsBMSChannel (polarChannelStep W a) := by
  cases a
  · exact hW.polarChannelMinus
  · exact hW.polarChannelPlus

/-- Output alphabet of the $n$-step polarized synthetic channel $W_n^{(b)}$ along bit-path
`b : Fin n → Bool`, constructed recursively via `PolarStepOutput` on `Fin.init b` and
`b (Fin.last n)` in the same universe `u`. -/
@[expose] def PolarOutput (Y : Type u) : ∀ {n : ℕ}, (Fin n → Bool) → Type u
  | 0, _ => Y
  | n + 1, b => PolarStepOutput (PolarOutput Y (Fin.init b)) (b (Fin.last n))

/-- Measurable space instance for the $n$-step synthetic channel output `PolarOutput Y b`. -/
scoped instance instMeasurableSpacePolarOutput (Y : Type u) [MeasurableSpace Y] :
    ∀ {n : ℕ} (b : Fin n → Bool), MeasurableSpace (PolarOutput Y b)
  | 0, _ => inferInstanceAs (MeasurableSpace Y)
  | n + 1, b =>
      @instMeasurableSpacePolarStepOutput (PolarOutput Y (Fin.init b))
        (instMeasurableSpacePolarOutput Y (Fin.init b)) (b (Fin.last n))

/-- Finite output-alphabet instance for the $n$-step synthetic channel output `PolarOutput Y b`. -/
scoped instance instFintypePolarOutput (Y : Type u) [Fintype Y] :
    ∀ {n : ℕ} (b : Fin n → Bool), Fintype (PolarOutput Y b)
  | 0, _ => inferInstanceAs (Fintype Y)
  | n + 1, b =>
      @instFintypePolarStepOutput (PolarOutput Y (Fin.init b))
        (instFintypePolarOutput Y (Fin.init b)) (b (Fin.last n))

/-- The $n$-step polarized synthetic channel $W_n^{(b)} = (((W^{b_0})^{b_1})\cdots)^{b_{n-1}}$
associated with channel `W : Kernel Bool Y` and bit-path `b : Fin n → Bool`. -/
def polarSyntheticChannel {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) :
    ∀ {n : ℕ} (b : Fin n → Bool), Kernel Bool (PolarOutput Y b)
  | 0, _ => W
  | n + 1, b => polarChannelStep (polarSyntheticChannel W (Fin.init b)) (b (Fin.last n))

@[simp, grind =]
theorem polarSyntheticChannel_zero {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    (b : Fin 0 → Bool) : polarSyntheticChannel W b = W := by rfl

/-- Recursive step unfolding of `polarSyntheticChannel`. -/
theorem polarSyntheticChannel_succ {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    {n : ℕ} (b : Fin (n + 1) → Bool) :
    polarSyntheticChannel W b =
      polarChannelStep (polarSyntheticChannel W (Fin.init b)) (b (Fin.last n)) := by rfl

/-- `polarSyntheticChannel W b` is a Markov kernel whenever `W` is a Markov kernel. -/
scoped instance instIsMarkovKernelPolarSyntheticChannel {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] :
    ∀ {n : ℕ} (b : Fin n → Bool), IsMarkovKernel (polarSyntheticChannel W b)
  | 0, b => by
      change IsMarkovKernel W
      infer_instance
  | n + 1, b =>
      @instIsMarkovKernelPolarChannelStep (PolarOutput Y (Fin.init b))
        (instMeasurableSpacePolarOutput Y (Fin.init b)) (polarSyntheticChannel W (Fin.init b))
        (instIsMarkovKernelPolarSyntheticChannel W (Fin.init b)) (b (Fin.last n))

/-- Every $n$-step polarized synthetic channel $W_n^{(b)}$ of a BMS channel `W` is a BMS channel. -/
theorem IsBMSChannel.polarSyntheticChannel {Y : Type u} [MeasurableSpace Y] {W : Kernel Bool Y}
    [IsMarkovKernel W] (hW : IsBMSChannel W) :
    ∀ {n : ℕ} (b : Fin n → Bool), IsBMSChannel (polarSyntheticChannel W b)
  | 0, b => by rw [polarSyntheticChannel_zero]; exact hW
  | n + 1, b => by
      rw [polarSyntheticChannel_succ]
      exact (hW.polarSyntheticChannel (Fin.init b)).polarChannelStep (b (Fin.last n))

/-! ### Output-alphabet equivalences, capacity conservation, and prefix composition -/

private def ChannelOutputEquiv {Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (W₁ : Kernel Bool Y₁) (W₂ : Kernel Bool Y₂) : Prop :=
  ∃ e : Y₁ ≃ᵐ Y₂, ∀ x : Bool, (W₁ x).map e = W₂ x

private lemma ChannelOutputEquiv.trans {Y₁ Y₂ Y₃ : Type*} [MeasurableSpace Y₁]
    [MeasurableSpace Y₂] [MeasurableSpace Y₃]
    {W₁ : Kernel Bool Y₁} {W₂ : Kernel Bool Y₂} {W₃ : Kernel Bool Y₃}
    (h12 : ChannelOutputEquiv W₁ W₂) (h23 : ChannelOutputEquiv W₂ W₃) :
    ChannelOutputEquiv W₁ W₃ := by
  rcases h12 with ⟨e₁, he₁⟩
  rcases h23 with ⟨e₂, he₂⟩
  refine ⟨e₁.trans e₂, fun x ↦ ?_⟩
  change (W₁ x).map (e₂ ∘ e₁) = W₃ x
  rw [← Measure.map_map e₂.measurable e₁.measurable, he₁ x, he₂ x]

private lemma bhattacharyyaParam_eq_of_channelOutputEquiv {Y₁ Y₂ : Type*} [MeasurableSpace Y₁]
    [MeasurableSpace Y₂] {W₁ : Kernel Bool Y₁} {W₂ : Kernel Bool Y₂}
    [IsMarkovKernel W₁] [IsMarkovKernel W₂] (h : ChannelOutputEquiv W₁ W₂) :
    bhattacharyyaParam W₁ = bhattacharyyaParam W₂ := by
  rcases h with ⟨e, he⟩
  exact bhattacharyyaParam_eq_of_map_equiv e he

private lemma symmetricCapacity_eq_of_channelOutputEquiv {Y₁ Y₂ : Type*} [MeasurableSpace Y₁]
    [MeasurableSpace Y₂] {W₁ : Kernel Bool Y₁} {W₂ : Kernel Bool Y₂}
    [IsMarkovKernel W₁] [IsMarkovKernel W₂] (h : ChannelOutputEquiv W₁ W₂) :
    symmetricCapacity W₁ = symmetricCapacity W₂ := by
  rcases h with ⟨e, he⟩
  exact symmetricCapacity_eq_of_map_equiv e he

private def tagOutStep (Y : Type*) (b : Bool) : Y × Y → Y × Y × Bool :=
  fun z ↦ (z.1, z.2, b)

private lemma measurable_tagOutStep {Y : Type*} [MeasurableSpace Y] (b : Bool) :
    Measurable (tagOutStep Y b) :=
  measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

private lemma channelOutputEquiv_polarChannelStep {Y₁ Y₂ : Type*} [MeasurableSpace Y₁]
    [MeasurableSpace Y₂] {W₁ : Kernel Bool Y₁} {W₂ : Kernel Bool Y₂} [IsMarkovKernel W₁]
    (h : ChannelOutputEquiv W₁ W₂) {a₁ a₂ : Bool} (ha : a₁ = a₂) :
    ChannelOutputEquiv (polarChannelStep W₁ a₁) (polarChannelStep W₂ a₂) := by
  subst ha
  rcases h with ⟨e, he⟩
  cases a₁
  · let e' : (Y₁ × Y₁) ≃ᵐ (Y₂ × Y₂) := MeasurableEquiv.prodCongr e e
    have hmap : ∀ x₁ : Bool, (polarChannelMinus W₁ x₁).map e' = polarChannelMinus W₂ x₁ :=
      fun x₁ ↦ by
        rw [polarChannelMinus_apply, polarChannelMinus_apply,
          Measure.map_add _ _ e'.measurable,
          Measure.map_smul _ e'.measurable.aemeasurable,
          Measure.map_smul _ e'.measurable.aemeasurable]
        have hprod : ∀ c d : Bool,
            ((W₁ c).prod (W₁ d)).map e' = (W₂ c).prod (W₂ d) := fun c d ↦ by
          change ((W₁ c).prod (W₁ d)).map (Prod.map e e) = (W₂ c).prod (W₂ d)
          rw [← Measure.map_prod_map (W₁ c) (W₁ d) e.measurable e.measurable, he c, he d]
        rw [hprod (xor x₁ false) false, hprod (xor x₁ true) true]
    exact ⟨e', hmap⟩
  · let e' : (Y₁ × Y₁ × Bool) ≃ᵐ (Y₂ × Y₂ × Bool) :=
      MeasurableEquiv.prodCongr e (MeasurableEquiv.prodCongr e (MeasurableEquiv.refl Bool))
    have hmap : ∀ x₂ : Bool, (polarChannelPlus W₁ x₂).map e' = polarChannelPlus W₂ x₂ :=
      fun x₂ ↦ by
        rw [polarChannelPlus_apply, polarChannelPlus_apply,
          Measure.map_add _ _ e'.measurable,
          Measure.map_smul _ e'.measurable.aemeasurable,
          Measure.map_smul _ e'.measurable.aemeasurable]
        have hterm : ∀ b : Bool,
            (((W₁ (xor b x₂)).prod (W₁ x₂)).map (tagOutStep Y₁ b)).map e' =
              ((W₂ (xor b x₂)).prod (W₂ x₂)).map (tagOutStep Y₂ b) := fun b ↦ by
          rw [Measure.map_map e'.measurable (measurable_tagOutStep b)]
          have hcomp : (⇑e' ∘ tagOutStep Y₁ b) = tagOutStep Y₂ b ∘ Prod.map e e := rfl
          rw [hcomp,
            ← Measure.map_map (measurable_tagOutStep b) (e.measurable.prodMap e.measurable),
            ← Measure.map_prod_map _ _ e.measurable e.measurable, he (xor b x₂), he x₂]
        change (2⁻¹ : ℝ≥0∞) •
              ((((W₁ (xor false x₂)).prod (W₁ x₂)).map (tagOutStep Y₁ false)).map e') +
            (2⁻¹ : ℝ≥0∞) •
              ((((W₁ (xor true x₂)).prod (W₁ x₂)).map (tagOutStep Y₁ true)).map e') =
          (2⁻¹ : ℝ≥0∞) • (((W₂ (xor false x₂)).prod (W₂ x₂)).map (tagOutStep Y₂ false)) +
            (2⁻¹ : ℝ≥0∞) • (((W₂ (xor true x₂)).prod (W₂ x₂)).map (tagOutStep Y₂ true))
        rw [hterm false, hterm true]
    exact ⟨e', hmap⟩

private lemma channelOutputEquiv_polarSyntheticChannel {Y₁ : Type u} {Y₂ : Type u}
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] {W₁ : Kernel Bool Y₁} {W₂ : Kernel Bool Y₂}
    [IsMarkovKernel W₁] (hW : ChannelOutputEquiv W₁ W₂) :
    ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (b₁ : Fin n₁ → Bool) (b₂ : Fin n₂ → Bool)
      (_hb : ∀ i : Fin n₁, b₁ i = b₂ (Fin.cast hn i)),
      ChannelOutputEquiv (polarSyntheticChannel W₁ b₁) (polarSyntheticChannel W₂ b₂)
  | 0, 0, _, _, _, _ => hW
  | n₁ + 1, n₂ + 1, hn, b₁, b₂, hb => by
      have hn' : n₁ = n₂ := Nat.succ.inj hn
      rw [polarSyntheticChannel_succ, polarSyntheticChannel_succ]
      exact channelOutputEquiv_polarChannelStep
        (channelOutputEquiv_polarSyntheticChannel hW hn' (Fin.init b₁) (Fin.init b₂)
          fun i ↦ hb i.castSucc)
        ((hb (Fin.last n₁)).trans (congrArg b₂ (Fin.ext hn')))

private def snocBoolEquiv (n : ℕ) : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) where
  toFun p := @Fin.snoc n (fun _ ↦ Bool) p.1 p.2
  invFun b := (Fin.init b, b (Fin.last n))
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv _ := by simp

/-- **$n$-step symmetric capacity conservation**:
for every binary-input Markov kernel `W : Kernel Bool Y` over an arbitrary measurable space `Y`
and depth $n \in \mathbb{N}$, $\sum_{b \in \{0, 1\}^n} I(W_n^{(b)}) = 2^n I(W)$. -/
theorem sum_symmetricCapacity_polarSyntheticChannel {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] :
    ∀ n : ℕ,
      (∑ b : Fin n → Bool, symmetricCapacity (polarSyntheticChannel W b)) =
        (2 : ℝ) ^ n * symmetricCapacity W
  | 0 => by
      rw [Finset.univ_unique, Finset.sum_singleton, polarSyntheticChannel_zero, pow_zero, one_mul]
      congr 1
  | n + 1 => by
      rw [← Equiv.sum_comp (snocBoolEquiv n), Fintype.sum_prod_type]
      have hpair : ∀ b' : Fin n → Bool,
          (∑ a : Bool, symmetricCapacity (polarSyntheticChannel W (snocBoolEquiv n (b', a)))) =
            2 * symmetricCapacity (polarSyntheticChannel W b') := fun b' ↦ by
        have hstep : ∀ a : Bool,
            symmetricCapacity (polarSyntheticChannel W (snocBoolEquiv n (b', a))) =
              symmetricCapacity (polarChannelStep (polarSyntheticChannel W b') a) := fun a ↦ by
          refine symmetricCapacity_eq_of_channelOutputEquiv ?_
          dsimp [snocBoolEquiv]
          rw [polarSyntheticChannel_succ]
          exact channelOutputEquiv_polarChannelStep
            (channelOutputEquiv_polarSyntheticChannel
              ⟨MeasurableEquiv.refl Y, fun _ ↦ Measure.map_id⟩ rfl
              (Fin.init (@Fin.snoc n (fun _ ↦ Bool) b' a)) b' fun i ↦ by simp)
            (@Fin.snoc_last n (fun _ ↦ Bool) a b')
        rw [Fintype.sum_bool, hstep true, hstep false, polarChannelStep_true,
          polarChannelStep_false, add_comm]
        exact symmetricCapacity_polarChannelMinus_add_plus (polarSyntheticChannel W b')
      simp_rw [hpair, ← Finset.mul_sum, sum_symmetricCapacity_polarSyntheticChannel W n,
        pow_succ']
      ring

/-! ### $n$-step Bhattacharyya parameters, step recursions, and doubling bounds -/

/-- The **Bhattacharyya parameter** $Z(W_n^{(b)})$ of the $n$-step polarized synthetic channel
along bit-path `b : Fin n → Bool`. -/
def polarBhattacharyya {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    {n : ℕ} (b : Fin n → Bool) : ℝ :=
  bhattacharyyaParam (polarSyntheticChannel W b)

/-- Definitional unfolding of `polarBhattacharyya`. -/
theorem polarBhattacharyya_def {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    {n : ℕ} (b : Fin n → Bool) :
    polarBhattacharyya W b = bhattacharyyaParam (polarSyntheticChannel W b) := by rfl

@[simp, grind =]
theorem polarBhattacharyya_zero {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    (b : Fin 0 → Bool) : polarBhattacharyya W b = bhattacharyyaParam W := by rfl

/-- Every $n$-step polarized Bhattacharyya parameter `polarBhattacharyya W b` is nonnegative. -/
theorem polarBhattacharyya_nonneg {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    {n : ℕ} (b : Fin n → Bool) : 0 ≤ polarBhattacharyya W b :=
  bhattacharyyaParam_nonneg (polarSyntheticChannel W b)

/-- Every $n$-step polarized Bhattacharyya parameter `polarBhattacharyya W b` is at most `1`. -/
theorem polarBhattacharyya_le_one {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    [IsMarkovKernel W] {n : ℕ} (b : Fin n → Bool) : polarBhattacharyya W b ≤ 1 :=
  bhattacharyyaParam_le_one (polarSyntheticChannel W b)

private lemma bhattacharyyaParam_polarChannelStep_of_true {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] :
    ∀ {a : Bool}, a = true → bhattacharyyaParam (polarChannelStep W a) = bhattacharyyaParam W ^ 2
  | true, _ => by rw [polarChannelStep_true]; exact bhattacharyyaParam_polarChannelPlus W

private lemma le_bhattacharyyaParam_polarChannelStep_of_false {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] :
    ∀ {a : Bool}, a = false →
      bhattacharyyaParam W * Real.sqrt (2 - bhattacharyyaParam W ^ 2) ≤
        bhattacharyyaParam (polarChannelStep W a)
  | false, _ => by rw [polarChannelStep_false]; exact le_bhattacharyyaParam_polarChannelMinus W

private lemma bhattacharyyaParam_polarChannelStep_le_of_false {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] :
    ∀ {a : Bool}, a = false →
      bhattacharyyaParam (polarChannelStep W a) ≤
        2 * bhattacharyyaParam W - bhattacharyyaParam W ^ 2
  | false, _ => by rw [polarChannelStep_false]; exact bhattacharyyaParam_polarChannelMinus_le W

/-- **Step recursion for the Bhattacharyya process on a `true` branch**:
if `b (Fin.last n) = true`, then $Z(W_{n+1}^{(b)}) = Z(W_n^{(\mathrm{init}\,b)})^2$. -/
theorem polarBhattacharyya_succ_of_last_eq_true {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] {n : ℕ} (b : Fin (n + 1) → Bool)
    (hb : b (Fin.last n) = true) :
    polarBhattacharyya W b = polarBhattacharyya W (Fin.init b) ^ 2 := by
  rw [polarBhattacharyya_def, polarSyntheticChannel_succ, polarBhattacharyya_def]
  exact bhattacharyyaParam_polarChannelStep_of_true (polarSyntheticChannel W (Fin.init b)) hb

/-- **Step recursion lower bound for the Bhattacharyya process on a `false` branch**:
if `b (Fin.last n) = false`, then
$Z(W_n^{(\mathrm{init}\,b)}) \sqrt{2 - Z(W_n^{(\mathrm{init}\,b)})^2} \le Z(W_{n+1}^{(b)})$. -/
theorem le_polarBhattacharyya_succ_of_last_eq_false {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] {n : ℕ} (b : Fin (n + 1) → Bool)
    (hb : b (Fin.last n) = false) :
    polarBhattacharyya W (Fin.init b) *
        Real.sqrt (2 - polarBhattacharyya W (Fin.init b) ^ 2) ≤
      polarBhattacharyya W b := by
  rw [polarBhattacharyya_def W b, polarSyntheticChannel_succ,
    polarBhattacharyya_def W (Fin.init b)]
  exact le_bhattacharyyaParam_polarChannelStep_of_false (polarSyntheticChannel W (Fin.init b)) hb

/-- **Step recursion upper bound for the Bhattacharyya process on a `false` branch**:
if `b (Fin.last n) = false`, then
$Z(W_{n+1}^{(b)}) \le 2 Z(W_n^{(\mathrm{init}\,b)}) - Z(W_n^{(\mathrm{init}\,b)})^2$. -/
theorem polarBhattacharyya_succ_le_of_last_eq_false {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] {n : ℕ} (b : Fin (n + 1) → Bool)
    (hb : b (Fin.last n) = false) :
    polarBhattacharyya W b ≤
      2 * polarBhattacharyya W (Fin.init b) - polarBhattacharyya W (Fin.init b) ^ 2 := by
  rw [polarBhattacharyya_def, polarSyntheticChannel_succ, polarBhattacharyya_def]
  exact bhattacharyyaParam_polarChannelStep_le_of_false (polarSyntheticChannel W (Fin.init b)) hb

/-- Concatenation of a prefix bit-path `v : Fin k → Bool` and a suffix bit-path
`u : Fin (n - k) → Bool` (for `k ≤ n`) into a full bit-path `Fin n → Bool`. -/
def appendBits {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool) (u : Fin (n - k) → Bool) :
    Fin n → Bool :=
  fun i : Fin n ↦ if h : (i : ℕ) < k then v ⟨i, h⟩ else u ⟨(i : ℕ) - k, by omega⟩

/-- Definitional unfolding of `appendBits`. -/
theorem appendBits_def {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool) (u : Fin (n - k) → Bool) :
    appendBits hk v u =
      fun i : Fin n ↦ if h : (i : ℕ) < k then v ⟨i, h⟩ else u ⟨(i : ℕ) - k, by omega⟩ := by rfl

@[simp, grind =]
theorem appendBits_apply {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool) (u : Fin (n - k) → Bool)
    (i : Fin n) :
    appendBits hk v u i =
      if h : (i : ℕ) < k then v ⟨i, h⟩ else u ⟨(i : ℕ) - k, by omega⟩ := by rfl

private lemma channelOutputEquiv_appendBits_add {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] {k : ℕ} (v : Fin k → Bool) :
    ∀ (m : ℕ) (u : Fin m → Bool),
      ChannelOutputEquiv
        (polarSyntheticChannel W
          (appendBits (Nat.le_add_right k m) v (u ∘ Fin.cast (Nat.add_sub_cancel_left k m))))
        (polarSyntheticChannel (polarSyntheticChannel W v) u)
  | 0, u =>
      channelOutputEquiv_polarSyntheticChannel ⟨MeasurableEquiv.refl Y, fun _ ↦ Measure.map_id⟩
        rfl _ v fun ⟨i, hi⟩ ↦ by simp [appendBits_apply, hi]
  | m + 1, u => by
      rw [polarSyntheticChannel_succ, polarSyntheticChannel_succ]
      exact channelOutputEquiv_polarChannelStep
        ((channelOutputEquiv_polarSyntheticChannel
          ⟨MeasurableEquiv.refl Y, fun _ ↦ Measure.map_id⟩ rfl _ _
          fun ⟨i, hi⟩ ↦ by
            simp only [Fin.init, appendBits_apply, Fin.val_castSucc, Function.comp_apply,
              Fin.cast_mk]
            split_ifs <;> rfl).trans
          (channelOutputEquiv_appendBits_add W v m (Fin.init u)))
        (by
          rw [appendBits_apply]
          split_ifs with h
          · exfalso; rw [Fin.val_last, Nat.add_eq] at h; omega
          · exact congrArg u (Fin.ext (by simp [Fin.val_last])))

private lemma channelOutputEquiv_appendBits {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool)
    (u : Fin (n - k) → Bool) :
    ChannelOutputEquiv
      (polarSyntheticChannel W (appendBits hk v u))
      (polarSyntheticChannel (polarSyntheticChannel W v) u) := by
  have h1 : ChannelOutputEquiv
      (polarSyntheticChannel W (appendBits hk v u))
      (polarSyntheticChannel W
        (appendBits (Nat.le_add_right k (n - k)) v
          (u ∘ Fin.cast (Nat.add_sub_cancel_left k (n - k))))) :=
    channelOutputEquiv_polarSyntheticChannel ⟨MeasurableEquiv.refl Y, fun _ ↦ Measure.map_id⟩
      (Nat.add_sub_of_le hk).symm _ _ fun ⟨i, hi⟩ ↦ by
        simp only [appendBits_apply, Fin.cast_mk, Function.comp_apply]
  exact h1.trans (channelOutputEquiv_appendBits_add W v (n - k) u)

/-- **Prefix composition law for $n$-step polarized Bhattacharyya parameters**:
$Z(W_n^{(v \mathbin{\Vert} u)}) = Z((W_k^{(v)})_{n-k}^{(u)})$. -/
theorem polarBhattacharyya_appendBits {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    [IsMarkovKernel W] {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool) (u : Fin (n - k) → Bool) :
    polarBhattacharyya W (appendBits hk v u) =
      polarBhattacharyya (polarSyntheticChannel W v) u := by
  rw [polarBhattacharyya_def, polarBhattacharyya_def]
  exact bhattacharyyaParam_eq_of_channelOutputEquiv (channelOutputEquiv_appendBits W hk v u)

/-- **Prefix composition law for $n$-step symmetric capacities**:
$I(W_n^{(v \mathbin{\Vert} u)}) = I((W_k^{(v)})_{n-k}^{(u)})$. -/
theorem symmetricCapacity_polarSyntheticChannel_appendBits {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool)
    (u : Fin (n - k) → Bool) :
    symmetricCapacity (polarSyntheticChannel W (appendBits hk v u)) =
      symmetricCapacity (polarSyntheticChannel (polarSyntheticChannel W v) u) :=
  symmetricCapacity_eq_of_channelOutputEquiv (channelOutputEquiv_appendBits W hk v u)

/-- **Multi-step doubling upper bound on $Z(W_n^{(b)})$**:
for every bit-path `b : Fin n → Bool`, $Z(W_n^{(b)}) \le 2^n Z(W)$. -/
theorem polarBhattacharyya_le_two_pow_mul {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    [IsMarkovKernel W] :
    ∀ {n : ℕ} (b : Fin n → Bool),
      polarBhattacharyya W b ≤ (2 : ℝ) ^ n * bhattacharyyaParam W
  | 0, b => by simp
  | n + 1, b => by
      have hih := polarBhattacharyya_le_two_pow_mul W (Fin.init b)
      have hZ0 := polarBhattacharyya_nonneg W (Fin.init b)
      have hZ1 := polarBhattacharyya_le_one W (Fin.init b)
      have hstep : polarBhattacharyya W b ≤ 2 * polarBhattacharyya W (Fin.init b) := by
        cases hb : b (Fin.last n)
        · linarith [polarBhattacharyya_succ_le_of_last_eq_false W b hb,
            sq_nonneg (polarBhattacharyya W (Fin.init b))]
        · nlinarith [polarBhattacharyya_succ_of_last_eq_true W b hb]
      calc
        polarBhattacharyya W b ≤ 2 * polarBhattacharyya W (Fin.init b) := hstep
        _ ≤ 2 * ((2 : ℝ) ^ n * bhattacharyyaParam W) := by linarith
        _ = (2 : ℝ) ^ (n + 1) * bhattacharyyaParam W := by rw [pow_succ']; ring

/-- **Multi-step doubling upper bound on $1 - Z(W_n^{(b)})$**:
for every bit-path `b : Fin n → Bool`, $1 - Z(W_n^{(b)}) \le 2^n (1 - Z(W))$. -/
theorem one_sub_polarBhattacharyya_le_two_pow_mul {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] :
    ∀ {n : ℕ} (b : Fin n → Bool),
      1 - polarBhattacharyya W b ≤ (2 : ℝ) ^ n * (1 - bhattacharyyaParam W)
  | 0, b => by simp
  | n + 1, b => by
      have hih := one_sub_polarBhattacharyya_le_two_pow_mul W (Fin.init b)
      set Z' := polarBhattacharyya W (Fin.init b)
      have hZ0 : 0 ≤ Z' := polarBhattacharyya_nonneg W (Fin.init b)
      have hZ1 : Z' ≤ 1 := polarBhattacharyya_le_one W (Fin.init b)
      have hstep : 1 - polarBhattacharyya W b ≤ 2 * (1 - Z') := by
        cases hb : b (Fin.last n)
        · have hle := le_polarBhattacharyya_succ_of_last_eq_false W b hb
          have hsqrt : 1 ≤ Real.sqrt (2 - Z' ^ 2) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
          linarith [le_mul_of_one_le_right hZ0 hsqrt]
        · rw [polarBhattacharyya_succ_of_last_eq_true W b hb]; nlinarith
      calc
        1 - polarBhattacharyya W b ≤ 2 * (1 - Z') := hstep
        _ ≤ 2 * ((2 : ℝ) ^ n * (1 - bhattacharyyaParam W)) := by linarith
        _ = (2 : ℝ) ^ (n + 1) * (1 - bhattacharyyaParam W) := by rw [pow_succ']; ring

/-! ### Uniform random Bhattacharyya process $Z_n = Z(W_n)$ -/

/-- Probability mass function of the random $n$-step Bhattacharyya parameter $Z_n = Z(W_n)$
under uniform random bit-path selection $b \sim \mathrm{Unif}(\{0, 1\}^n)$. -/
def polarBhattacharyyaPMF {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) (n : ℕ) :
    PMF ℝ :=
  (PMF.uniformFintype (Fin n → Bool)).map (polarBhattacharyya W)

/-- Definitional unfolding of `polarBhattacharyyaPMF`. -/
theorem polarBhattacharyyaPMF_def {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) (n : ℕ) :
    polarBhattacharyyaPMF W n =
      (PMF.uniformFintype (Fin n → Bool)).map (polarBhattacharyya W) := by rfl

/-- Probability $\mathbb{P}(Z_n \in S)$ that the random $n$-step Bhattacharyya parameter
$Z_n = Z(W_n)$ belongs to $S \subseteq \mathbb{R}$. -/
def polarBhattacharyyaProb {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) (n : ℕ)
    (S : Set ℝ) : ℝ :=
  ((polarBhattacharyyaPMF W n).toMeasure S).toReal

/-- Definitional unfolding of `polarBhattacharyyaProb`. -/
theorem polarBhattacharyyaProb_def {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) (n : ℕ)
    (S : Set ℝ) :
    polarBhattacharyyaProb W n S = ((polarBhattacharyyaPMF W n).toMeasure S).toReal := by rfl

/-- `polarBhattacharyyaProb W n S` is nonnegative. -/
theorem polarBhattacharyyaProb_nonneg {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    (n : ℕ) (S : Set ℝ) : 0 ≤ polarBhattacharyyaProb W n S := by
  rw [polarBhattacharyyaProb_def]; exact ENNReal.toReal_nonneg

/-- `polarBhattacharyyaProb W n S` is monotone in the target set `S`. -/
theorem polarBhattacharyyaProb_mono {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    (n : ℕ) {S₁ S₂ : Set ℝ} (hS : S₁ ⊆ S₂) :
    polarBhattacharyyaProb W n S₁ ≤ polarBhattacharyyaProb W n S₂ := by
  rw [polarBhattacharyyaProb_def, polarBhattacharyyaProb_def]
  exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono hS)

/-- `polarBhattacharyyaProb W n S` is at most `1`. -/
theorem polarBhattacharyyaProb_le_one {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    (n : ℕ) (S : Set ℝ) : polarBhattacharyyaProb W n S ≤ 1 := by
  refine (polarBhattacharyyaProb_mono W n (Set.subset_univ S)).trans_eq ?_
  rw [polarBhattacharyyaProb_def, MeasureTheory.measure_univ, ENNReal.toReal_one]

/-- **Exact finite-counting representation of $\mathbb{P}(Z_n \in S)$**:
the probability `polarBhattacharyyaProb W n S` equals the fraction of bit-paths
`b : Fin n → Bool` whose synthetic Bhattacharyya parameter $Z(W_n^{(b)})$ lies in `S`. -/
theorem polarBhattacharyyaProb_eq_card_div {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y)
    (n : ℕ) (S : Set ℝ) [DecidablePred (· ∈ S)] :
    polarBhattacharyyaProb W n S =
      ((Finset.univ.filter fun b : Fin n → Bool ↦ polarBhattacharyya W b ∈ S).card : ℝ) /
        (2 : ℝ) ^ n := by
  set u := PMF.uniformFintype (Fin n → Bool)
  rw [polarBhattacharyyaProb_def, polarBhattacharyyaPMF_def,
    PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply_fintype]
  have hne_top : ∀ b : Fin n → Bool,
      (polarBhattacharyya W ⁻¹' S).indicator u b ≠ ⊤ := fun b ↦ by
    by_cases hb : polarBhattacharyya W b ∈ S <;> simp [Set.indicator, hb, PMF.apply_ne_top]
  rw [ENNReal.toReal_sum fun b _ ↦ hne_top b]
  have hterm : ∀ b : Fin n → Bool,
      ((polarBhattacharyya W ⁻¹' S).indicator u b).toReal =
        if polarBhattacharyya W b ∈ S then 1 / (2 : ℝ) ^ n else 0 := fun b ↦ by
    by_cases hb : polarBhattacharyya W b ∈ S <;>
      simp [Set.indicator, hb, u, PMF.uniformFintype_apply, one_div]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]

end Papers.arxiv_2012_13378

end
