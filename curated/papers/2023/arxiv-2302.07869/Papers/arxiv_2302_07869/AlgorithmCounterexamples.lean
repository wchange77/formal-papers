module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadyot Bhatnagar, Huan Wang, Caiming Xiong,
   Yu Bai, "Improved Online Conformal Prediction via Strongly Adaptive Online Learning",
   arXiv:2302.07869 (v1), https://arxiv.org/abs/2302.07869. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07869.Defs

/-!
# Coin-Betting Scaling and Denominator Counterexamples (`arXiv:2302.07869v1`)

Constructive counterexamples on canonical real-valued conformal prediction carriers under standard
Lean axioms showing why both coin-outcome normalization and the Krichevsky--Trofimov denominator
shift in SAOCP / CBCE are mathematically required when true radii lie in `[0, D]`:

## Main declarations

- `errataCoinRadius`, `errataCoinRadius_def`, `errataCoinRadius_mem_Icc`: bounded radius sequence
  `S t ∈ [0, 1]` used for the coin-range counterexample.
- `errata_saocp_coin_gt_one`: with unnormalized coin scale `lossScale = D = 1`, `ktShift = 0`,
  `η = 1 / √3`, `g = 4`, and `α = 1 / 10` on `errataCoinRadius`, active expert `i = 2` at round
  `t = 7` observes coin outcome `g_{2, 7} > 1 + 1 / (10 * √3) > 1`.
- `errataWeightRadius`, `errataWeightRadius_def`, `errataWeightRadius_mem_Icc`: bounded radius
  sequence `S t ∈ [0, 1]` used for the betting-fraction counterexample.
- `errata_saocp_weight_gt_one`: with `lossScale = D = 1`, `ktShift = 0`, `η = 1 / √3`, `g = 4`,
  and `α = 1 / 20` on `errataWeightRadius`, active expert `i = 3` at round `t = 3` reaches weight
  `w_{3, 4} = 323 / (180 * √3) > 1`.
- `errata_cbce_kt_denominator_weight_gt_one`: even for unit coins `1, 1, -1 ∈ [-1, 1]`, the
  unshifted denominator `t - i + 1` (`ktShift = 0`) produces `w_{i, i + 1} = 1`,
  `w_{i, i + 2} = 2 > 1`, and zero wealth after the `-1` coin.

## Source correspondence

- `prelim.tex:98-104` (`alg:cbce`, Lines 9--10) in `arXiv:2302.07869v1`.

## Formalization Notes

Documents statement discrepancies in `alg:cbce` (`prelim.tex:98-104`, `arXiv:2302.07869v1`), where
dividing loss differences by `D` (`lossScale = D`) allows SF-OGD iterates in
`[-D / √3, (1 + 1 / √3) * D]` to produce coin outcomes strictly exceeding `1`, and dividing the
betting fraction by `t - i + 1` (`ktShift = 0`) instead of `t - i + 2` (`ktShift = 1`) allows
betting fractions strictly exceeding `1` and nonpositive wealth.
-/

namespace Papers.arxiv_2302_07869

public section

open scoped BigOperators

/-! ### Step-Projection Helpers for Parameterized SAOCP -/

section StepHelpers

private lemma st_zero_pred {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S) :
    (st 0).pred = 0 := by
  subst hst; rfl

private lemma st_one_pred {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S) :
    (st 1).pred = 0 := by
  subst hst; exact saocpPred_one α D η lossScale ktShift g S

private lemma st_pred_succ {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S) (t : ℕ) :
    (st (t + 1)).pred =
      if t + 1 = 1 then 0 else
        ∑ i ∈ activeExperts g (t + 1),
          cbceProbFromWeights g (t + 1)
            (fun j ↦ if j = t + 1 then 0 else (st t).weight j) i *
          (if i = t + 1 then (st t).pred else (st t).expertPred i) := by
  subst hst; rfl

private lemma st_weight_succ {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S)
    {t i : ℕ} (hi : i ∈ activeExperts g (t + 1)) :
    (st (t + 1)).weight i =
      cbceWeightUpdate ktShift i (t + 1) ((st (t + 1)).sumG i) ((st (t + 1)).sumWG i) := by
  subst hst
  change (if i ∈ activeExperts g (t + 1) then _ else _) = _
  rw [ite_eq_left hi]; rfl

private lemma st_expertGradSq_old {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S)
    {t i : ℕ} (hi : i ∈ activeExperts g (t + 1)) (hne : i ≠ t + 1) :
    (st (t + 1)).expertGradSq i =
      (st t).expertGradSq i + (pinballGrad α (S (t + 1)) ((st t).expertPred i)) ^ 2 := by
  subst hst; change (if i ∈ activeExperts g (t + 1) then _ else _) = _
  rw [ite_eq_left hi]; dsimp only; rw [ite_eq_right hne, ite_eq_right hne]

private lemma st_expertGradSq_new {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S)
    (hg : 1 ≤ g) (t : ℕ) :
    (st (t + 1)).expertGradSq (t + 1) = (pinballGrad α (S (t + 1)) (st t).pred) ^ 2 := by
  have hi := self_mem_activeExperts hg (Nat.succ_le_succ (Nat.zero_le t))
  subst hst; change (if t + 1 ∈ activeExperts g (t + 1) then _ else _) = _
  rw [ite_eq_left hi]; dsimp only; rw [ite_eq_left rfl, ite_eq_left rfl, zero_add]

private lemma st_expertPred_old {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S)
    {t i : ℕ} (hi : i ∈ activeExperts g (t + 1)) (hne : i ≠ t + 1) :
    (st (t + 1)).expertPred i =
      let grad := pinballGrad α (S (t + 1)) ((st t).expertPred i)
      let gsq := (st t).expertGradSq i + grad ^ 2
      if gsq = 0 then (st t).expertPred i else (st t).expertPred i - η * grad / Real.sqrt gsq := by
  subst hst
  change (if i ∈ activeExperts g (t + 1) then _ else _) = _
  rw [ite_eq_left hi]; dsimp only; rw [ite_eq_right hne, ite_eq_right hne]

private lemma st_expertPred_new {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S)
    (hg : 1 ≤ g) (t : ℕ) :
    (st (t + 1)).expertPred (t + 1) =
      let grad := pinballGrad α (S (t + 1)) (st t).pred
      let gsq := grad ^ 2
      if gsq = 0 then (st t).pred else (st t).pred - η * grad / Real.sqrt gsq := by
  have hi := self_mem_activeExperts hg (Nat.succ_le_succ (Nat.zero_le t))
  subst hst
  change (if t + 1 ∈ activeExperts g (t + 1) then _ else _) = _
  rw [ite_eq_left hi]; dsimp only; rw [ite_eq_left rfl, ite_eq_left rfl, zero_add]

private lemma st_sumG_succ {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S)
    {t i : ℕ} (hi : i ∈ activeExperts g (t + 1)) :
    (st (t + 1)).sumG i = (if i = t + 1 then 0 else (st t).sumG i) +
      (let w0 := if i = t + 1 then 0 else (st t).weight i
       let s0 := if i = t + 1 then (st t).pred else (st t).expertPred i
       let d := (pinballLoss α (S (t + 1)) (st (t + 1)).pred - pinballLoss α (S (t + 1)) s0) /
         lossScale
       if 0 < w0 then d else max d 0) := by
  subst hst; change (if i ∈ activeExperts g (t + 1) then _ else _) = _; rw [ite_eq_left hi]; rfl

private lemma st_sumWG_succ {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S)
    {t i : ℕ} (hi : i ∈ activeExperts g (t + 1)) :
    (st (t + 1)).sumWG i = (if i = t + 1 then 0 else (st t).sumWG i) +
      (let w0 := if i = t + 1 then 0 else (st t).weight i
       let s0 := if i = t + 1 then (st t).pred else (st t).expertPred i
       let d := (pinballLoss α (S (t + 1)) (st (t + 1)).pred - pinballLoss α (S (t + 1)) s0) /
         lossScale
       w0 * (if 0 < w0 then d else max d 0)) := by
  subst hst; change (if i ∈ activeExperts g (t + 1) then _ else _) = _; rw [ite_eq_left hi]; rfl

private lemma st_sumG_old_nonpos {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S)
    {t i : ℕ} (hi : i ∈ activeExperts g (t + 1)) (hne : i ≠ t + 1) (hw : (st t).weight i ≤ 0) :
    (st (t + 1)).sumG i = (st t).sumG i +
      max ((pinballLoss α (S (t + 1)) (st (t + 1)).pred -
        pinballLoss α (S (t + 1)) ((st t).expertPred i)) / lossScale) 0 := by
  rw [st_sumG_succ hst hi]; dsimp only
  rw [ite_eq_right hne, ite_eq_right hne, ite_eq_right hne, ite_eq_right (not_lt.mpr hw)]

private lemma st_sumG_old_pos {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S)
    {t i : ℕ} (hi : i ∈ activeExperts g (t + 1)) (hne : i ≠ t + 1) (hw : 0 < (st t).weight i) :
    (st (t + 1)).sumG i = (st t).sumG i +
      (pinballLoss α (S (t + 1)) (st (t + 1)).pred -
        pinballLoss α (S (t + 1)) ((st t).expertPred i)) / lossScale := by
  rw [st_sumG_succ hst hi]; dsimp only
  rw [ite_eq_right hne, ite_eq_right hne, ite_eq_right hne, ite_eq_left hw]

private lemma st_sumG_new {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S)
    (hg : 1 ≤ g) (t : ℕ) :
    (st (t + 1)).sumG (t + 1) = max ((pinballLoss α (S (t + 1)) (st (t + 1)).pred -
      pinballLoss α (S (t + 1)) (st t).pred) / lossScale) 0 := by
  rw [st_sumG_succ hst (self_mem_activeExperts hg (Nat.succ_le_succ (Nat.zero_le t)))]; dsimp only
  rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (lt_irrefl 0), zero_add]

private lemma st_sumWG_old_zero {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S)
    {t i : ℕ} (hi : i ∈ activeExperts g (t + 1)) (hne : i ≠ t + 1) (hw : (st t).weight i = 0) :
    (st (t + 1)).sumWG i = (st t).sumWG i := by
  rw [st_sumWG_succ hst hi]; dsimp only
  rw [ite_eq_right hne, ite_eq_right hne, hw, zero_mul, add_zero]

private lemma st_sumWG_old_pos {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S)
    {t i : ℕ} (hi : i ∈ activeExperts g (t + 1)) (hne : i ≠ t + 1) (hw : 0 < (st t).weight i) :
    (st (t + 1)).sumWG i = (st t).sumWG i +
      (st t).weight i * ((pinballLoss α (S (t + 1)) (st (t + 1)).pred -
        pinballLoss α (S (t + 1)) ((st t).expertPred i)) / lossScale) := by
  rw [st_sumWG_succ hst hi]; dsimp only
  rw [ite_eq_right hne, ite_eq_right hne, ite_eq_right hne, ite_eq_left hw]

private lemma st_sumWG_new {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S)
    (hg : 1 ≤ g) (t : ℕ) :
    (st (t + 1)).sumWG (t + 1) = 0 := by
  rw [st_sumWG_succ hst (self_mem_activeExperts hg (Nat.succ_le_succ (Nat.zero_le t)))]
  dsimp only; rw [ite_eq_left rfl, ite_eq_left rfl, zero_mul, add_zero]

private lemma st_weight_new {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S)
    (hg : 1 ≤ g) (t : ℕ) :
    (st (t + 1)).weight (t + 1) =
      cbceWeightUpdate ktShift (t + 1) (t + 1)
        ((st (t + 1)).sumG (t + 1)) ((st (t + 1)).sumWG (t + 1)) :=
  st_weight_succ hst (self_mem_activeExperts hg (Nat.succ_le_succ (Nat.zero_le t)))

private lemma saocpCoin_st_succ {α D η lossScale : ℝ} {ktShift g : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S) (t i : ℕ) :
    saocpCoin α D η lossScale ktShift g S (t + 1) i =
      let w0 := if i = t + 1 then 0 else (st t).weight i
      let s0 := if i = t + 1 then (st t).pred else (st t).expertPred i
      let diff := (pinballLoss α (S (t + 1)) (st (t + 1)).pred -
        pinballLoss α (S (t + 1)) s0) / lossScale
      if 0 < w0 then diff else max diff 0 := by
  subst hst; rfl

private lemma cbceWeightUpdate_eq (ktShift i t : ℕ) (sumG sumWG : ℝ) :
    cbceWeightUpdate ktShift i t sumG sumWG =
      (1 / ((t - i + 1 + ktShift : ℕ) : ℝ)) * sumG * (1 + sumWG) := rfl

private lemma cbceProbFromWeights_eq (g t : ℕ) (w : ℕ → ℝ) (i : ℕ) :
    cbceProbFromWeights g t w i =
      if i ∈ activeExperts g t then
        let active := activeExperts g t
        let unnorm := fun j ↦ cbcePrior j * max (w j) 0
        let Zhat := ∑ j ∈ active, unnorm j
        if 0 < Zhat then unnorm i / Zhat
        else cbcePrior i / (∑ j ∈ active, cbcePrior j)
      else 0 := rfl

private lemma cbcePrior_eq_of_pos {i : ℕ} (hi : i ≠ 0) :
    cbcePrior i = ((i : ℝ) ^ 2 * (1 + (Nat.log 2 i : ℝ)))⁻¹ := by
  change (if i = 0 then (0 : ℝ) else ((i : ℝ) ^ 2 * (1 + (Nat.log 2 i : ℝ)))⁻¹) = _
  rw [ite_eq_right hi]

private lemma lifetime_4_eq :
    lifetime 4 1 = 4 ∧ lifetime 4 2 = 8 ∧ lifetime 4 3 = 4 ∧ lifetime 4 4 = 16 ∧
      lifetime 4 5 = 4 ∧ lifetime 4 6 = 8 ∧ lifetime 4 7 = 4 := by
  have h1 : dyadicScale 1 = 1 := dyadicScale_odd_mul (k := 1) (n := 0) (by decide)
  have h2 : dyadicScale 2 = 2 := dyadicScale_odd_mul (k := 1) (n := 1) (by decide)
  have h3 : dyadicScale 3 = 1 := dyadicScale_odd_mul (k := 3) (n := 0) (by decide)
  have h4 : dyadicScale 4 = 4 := dyadicScale_odd_mul (k := 1) (n := 2) (by decide)
  have h5 : dyadicScale 5 = 1 := dyadicScale_odd_mul (k := 5) (n := 0) (by decide)
  have h6 : dyadicScale 6 = 2 := dyadicScale_odd_mul (k := 3) (n := 1) (by decide)
  have h7 : dyadicScale 7 = 1 := dyadicScale_odd_mul (k := 7) (n := 0) (by decide)
  change 4 * dyadicScale 1 = 4 ∧ 4 * dyadicScale 2 = 8 ∧ 4 * dyadicScale 3 = 4 ∧
    4 * dyadicScale 4 = 16 ∧ 4 * dyadicScale 5 = 4 ∧ 4 * dyadicScale 6 = 8 ∧
    4 * dyadicScale 7 = 4
  omega

private lemma activeExperts_4_2 : activeExperts 4 2 = {1, 2} := by
  have hl := lifetime_4_eq; ext i; rw [mem_activeExperts_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> [rintro ⟨_, _, _⟩; rintro (rfl | rfl)] <;> omega

private lemma activeExperts_4_3 : activeExperts 4 3 = {1, 2, 3} := by
  have hl := lifetime_4_eq; ext i; rw [mem_activeExperts_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> [rintro ⟨_, _, _⟩; rintro (rfl | rfl | rfl)] <;> omega

private lemma activeExperts_4_4 : activeExperts 4 4 = {1, 2, 3, 4} := by
  have hl := lifetime_4_eq; ext i; rw [mem_activeExperts_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> [rintro ⟨_, _, _⟩; rintro (rfl | rfl | rfl | rfl)] <;> omega

private lemma activeExperts_4_5 : activeExperts 4 5 = {2, 3, 4, 5} := by
  have hl := lifetime_4_eq; ext i; rw [mem_activeExperts_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, _⟩
    have hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> omega
  · rintro (rfl | rfl | rfl | rfl) <;> omega

private lemma activeExperts_4_6 : activeExperts 4 6 = {2, 3, 4, 5, 6} := by
  have hl := lifetime_4_eq; ext i; rw [mem_activeExperts_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, _⟩
    have hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> omega

private lemma activeExperts_4_7 : activeExperts 4 7 = {2, 4, 5, 6, 7} := by
  have hl := lifetime_4_eq; ext i; rw [mem_activeExperts_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, _⟩
    have hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> omega

private lemma mem_4_2_1 : 1 ∈ activeExperts 4 2 := by rw [activeExperts_4_2]; decide
private lemma mem_4_3_1 : 1 ∈ activeExperts 4 3 := by rw [activeExperts_4_3]; decide
private lemma mem_4_3_2 : 2 ∈ activeExperts 4 3 := by rw [activeExperts_4_3]; decide
private lemma mem_4_4_1 : 1 ∈ activeExperts 4 4 := by rw [activeExperts_4_4]; decide
private lemma mem_4_4_2 : 2 ∈ activeExperts 4 4 := by rw [activeExperts_4_4]; decide
private lemma mem_4_4_3 : 3 ∈ activeExperts 4 4 := by rw [activeExperts_4_4]; decide
private lemma mem_4_5_2 : 2 ∈ activeExperts 4 5 := by rw [activeExperts_4_5]; decide
private lemma mem_4_5_3 : 3 ∈ activeExperts 4 5 := by rw [activeExperts_4_5]; decide
private lemma mem_4_5_4 : 4 ∈ activeExperts 4 5 := by rw [activeExperts_4_5]; decide
private lemma mem_4_6_2 : 2 ∈ activeExperts 4 6 := by rw [activeExperts_4_6]; decide
private lemma mem_4_6_4 : 4 ∈ activeExperts 4 6 := by rw [activeExperts_4_6]; decide
private lemma mem_4_6_5 : 5 ∈ activeExperts 4 6 := by rw [activeExperts_4_6]; decide
private lemma mem_4_7_2 : 2 ∈ activeExperts 4 7 := by rw [activeExperts_4_7]; decide
private lemma mem_4_7_4 : 4 ∈ activeExperts 4 7 := by rw [activeExperts_4_7]; decide

private lemma cbcePrior_1 : cbcePrior 1 = 1 := by
  rw [cbcePrior_eq_of_pos (by decide)]; norm_num

private lemma cbcePrior_2 : cbcePrior 2 = 1 / 8 := by
  rw [cbcePrior_eq_of_pos (by decide), show Nat.log 2 2 = 1 by decide]; norm_num

private lemma cbcePrior_3 : cbcePrior 3 = 1 / 18 := by
  rw [cbcePrior_eq_of_pos (by decide), show Nat.log 2 3 = 1 by decide]; norm_num

private lemma cbcePrior_4 : cbcePrior 4 = 1 / 48 := by
  rw [cbcePrior_eq_of_pos (by decide), show Nat.log 2 4 = 2 by decide]; norm_num

private lemma sqrt_three_bounds :
    (1732 / 1000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1733 / 1000 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma sqrt_six_bounds :
    (2449 / 1000 : ℝ) < Real.sqrt 6 ∧ Real.sqrt 6 < 2450 / 1000 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma st_pred_unique_pos {α D η lossScale : ℝ} {ktShift g t i₀ : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift g S)
    (ht : t + 1 ≠ 1) (hi₀ : i₀ ∈ activeExperts g (t + 1))
    (hwpos : 0 < if i₀ = t + 1 then (0 : ℝ) else (st t).weight i₀)
    (hother : ∀ j ∈ activeExperts g (t + 1), j ≠ i₀ →
      (if j = t + 1 then (0 : ℝ) else (st t).weight j) ≤ 0) :
    (st (t + 1)).pred = if i₀ = t + 1 then (st t).pred else (st t).expertPred i₀ := by
  set wB : ℕ → ℝ := fun j ↦ if j = t + 1 then 0 else (st t).weight j
  have hi₀_ge1 : 1 ≤ i₀ := (mem_activeExperts_iff.mp hi₀).1
  have hZ : ∑ j ∈ activeExperts g (t + 1), cbcePrior j * max (wB j) 0 = cbcePrior i₀ * wB i₀ := by
    rw [Finset.sum_eq_single i₀]
    · rw [max_eq_left hwpos.le]
    · intro j hj hne; rw [max_eq_right (hother j hj hne), mul_zero]
    · intro hnot; exact False.elim (hnot hi₀)
  have hZpos : 0 < ∑ j ∈ activeExperts g (t + 1), cbcePrior j * max (wB j) 0 := by
    rw [hZ]; exact mul_pos (cbcePrior_pos hi₀_ge1) hwpos
  rw [st_pred_succ hst, ite_eq_right ht, Finset.sum_eq_single i₀]
  · rw [cbceProbFromWeights_eq, ite_eq_left hi₀]; dsimp only
    rw [ite_eq_left hZpos, hZ, max_eq_left hwpos.le,
      div_self (mul_pos (cbcePrior_pos hi₀_ge1) hwpos).ne', one_mul]
  · intro j hj hne
    rw [cbceProbFromWeights_eq, ite_eq_left hj]; dsimp only
    rw [ite_eq_left hZpos, max_eq_right (hother j hj hne), mul_zero, zero_div, zero_mul]
  · intro hnot; exact False.elim (hnot hi₀)

private lemma st_pred_round2_zero_weights {α D η lossScale : ℝ} {ktShift : ℕ} {S : ℕ → ℝ}
    {st : ℕ → SAOCPState} (hst : st = saocpStep α D η lossScale ktShift 4 S)
    (hw1 : (st 1).weight 1 = 0) (hp1 : (st 1).pred = 0) :
    (st 2).pred = (8 / 9 : ℝ) * (st 1).expertPred 1 := by
  rw [st_pred_succ hst, ite_eq_right (by decide : 1 + 1 ≠ 1), activeExperts_4_2,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have hZ0 : ∑ k ∈ activeExperts 4 2,
      cbcePrior k * max (if k = 2 then (0 : ℝ) else (st 1).weight k) 0 = 0 := by
    rw [activeExperts_4_2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; simp [hw1]
  have hp : ∀ j ∈ activeExperts 4 2,
      cbceProbFromWeights 4 2 (fun k ↦ if k = 2 then 0 else (st 1).weight k) j =
        cbcePrior j / (cbcePrior 1 + cbcePrior 2) := by
    intro j hj
    rw [cbceProbFromWeights_eq, ite_eq_left hj]; dsimp only
    rw [hZ0, ite_eq_right (lt_irrefl 0), activeExperts_4_2,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  rw [hp 1 mem_4_2_1, hp 2 (self_mem_activeExperts (by decide) (by decide)),
    ite_eq_right (by decide : (1 : ℕ) ≠ 2), ite_eq_left rfl, hp1, cbcePrior_1, cbcePrior_2]
  ring

end StepHelpers

/-! ### Counterexamples on Coin Scaling and KT Denominator -/

section Counterexample1

/-- Piecewise-constant radius sequence in `[0, 1]` equal to `1` for `t ≤ 3`, `0` for `4 ≤ t ≤ 6`,
and `1` for `t ≥ 7`. -/
noncomputable def errataCoinRadius (t : ℕ) : ℝ :=
  if t ≤ 3 then 1 else if t ≤ 6 then 0 else 1

/-- Definitional expansion of `errataCoinRadius`. -/
theorem errataCoinRadius_def (t : ℕ) :
    errataCoinRadius t = if t ≤ 3 then 1 else if t ≤ 6 then 0 else 1 := by
  rfl

/-- Every value of `errataCoinRadius` lies in the bounded radius interval `[0, 1]`. -/
theorem errataCoinRadius_mem_Icc (t : ℕ) : errataCoinRadius t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [errataCoinRadius_def]
  split_ifs <;> norm_num

private lemma coin_eta_bounds :
    (577 / 1000 : ℝ) < 1 / Real.sqrt 3 ∧ 1 / Real.sqrt 3 < 578 / 1000 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_bnd := sqrt_three_bounds
  exact ⟨by rw [lt_div_iff₀ hs3_pos]; linarith only [hs3_bnd.2],
    by rw [div_lt_iff₀ hs3_pos]; linarith only [hs3_bnd.1]⟩

private lemma inv_sqrt_six_bounds :
    (408 / 1000 : ℝ) < 1 / Real.sqrt 6 ∧ 1 / Real.sqrt 6 < 409 / 1000 := by
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_bnd := sqrt_six_bounds
  exact ⟨by rw [lt_div_iff₀ hs6_pos]; linarith only [hs6_bnd.2],
    by rw [div_lt_iff₀ hs6_pos]; linarith only [hs6_bnd.1]⟩

private lemma step_sqrt_two_nine_tenths :
    (1 / Real.sqrt 3) * (-(1 - 1 / 10 : ℝ)) /
      Real.sqrt (81 / 100 + (-(1 - 1 / 10 : ℝ)) ^ 2) = -(1 / Real.sqrt 6) := by
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [show (81 / 100 : ℝ) + (-(1 - 1 / 10 : ℝ)) ^ 2 = 2 * (9 / 10 : ℝ) ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  field_simp [hs3_ne, hs2_ne, hs6_ne]
  rw [hsq]; ring

private lemma step_sqrt_three_nine_tenths :
    (1 / Real.sqrt 3) * (-(1 - 1 / 10 : ℝ)) /
      Real.sqrt (162 / 100 + (-(1 - 1 / 10 : ℝ)) ^ 2) = -(1 / 3) := by
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [show (162 / 100 : ℝ) + (-(1 - 1 / 10 : ℝ)) ^ 2 = 3 * (9 / 10 : ℝ) ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  field_simp [hs3_ne]
  rw [hs3_sq]; ring

private lemma step_sqrt_two_one_tenth :
    (1 / Real.sqrt 3) * (1 / 10 : ℝ) /
      Real.sqrt (1 / 100 + (1 / 10 : ℝ) ^ 2) = 1 / Real.sqrt 6 := by
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [show (1 / 100 : ℝ) + (1 / 10 : ℝ) ^ 2 = 2 * (1 / 10 : ℝ) ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  field_simp [hs3_ne, hs2_ne, hs6_ne]
  rw [hsq]

private lemma step_sqrt_three_one_tenth :
    (1 / Real.sqrt 3) * (1 / 10 : ℝ) /
      Real.sqrt (2 / 100 + (1 / 10 : ℝ) ^ 2) = 1 / 3 := by
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [show (2 / 100 : ℝ) + (1 / 10 : ℝ) ^ 2 = 3 * (1 / 10 : ℝ) ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  field_simp [hs3_ne]
  rw [hs3_sq]

private lemma step_163_bounds :
    (45 / 1000 : ℝ) < (1 / Real.sqrt 3) * (1 / 10) / Real.sqrt (163 / 100) ∧
      (1 / Real.sqrt 3) * (1 / 10) / Real.sqrt (163 / 100) < 46 / 1000 := by
  have hlo : (127 / 100 : ℝ) < Real.sqrt (163 / 100) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt (163 / 100) < 128 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hη := coin_eta_bounds
  exact ⟨by rw [lt_div_iff₀ (by linarith only [hlo])]; linarith only [hhi, hη.1],
    by rw [div_lt_iff₀ (by linarith only [hlo])]; linarith only [hlo, hη.2]⟩

private lemma step_82_bounds :
    (63 / 1000 : ℝ) < (1 / Real.sqrt 3) * (1 / 10) / Real.sqrt (82 / 100) ∧
      (1 / Real.sqrt 3) * (1 / 10) / Real.sqrt (82 / 100) < 64 / 1000 := by
  have hlo : (905 / 1000 : ℝ) < Real.sqrt (82 / 100) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt (82 / 100) < 906 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hη := coin_eta_bounds
  exact ⟨by rw [lt_div_iff₀ (by linarith only [hlo])]; linarith only [hhi, hη.1],
    by rw [div_lt_iff₀ (by linarith only [hlo])]; linarith only [hlo, hη.2]⟩

private lemma step_164_bounds :
    (44 / 1000 : ℝ) < (1 / Real.sqrt 3) * (1 / 10) / Real.sqrt (164 / 100) ∧
      (1 / Real.sqrt 3) * (1 / 10) / Real.sqrt (164 / 100) < 46 / 1000 := by
  have hlo : (128 / 100 : ℝ) < Real.sqrt (164 / 100) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt (164 / 100) < 129 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hη := coin_eta_bounds
  exact ⟨by rw [lt_div_iff₀ (by linarith only [hlo])]; linarith only [hhi, hη.1],
    by rw [div_lt_iff₀ (by linarith only [hlo])]; linarith only [hlo, hη.2]⟩

private lemma step_83_bounds :
    (61 / 1000 : ℝ) < (1 / Real.sqrt 3) * (1 / 10) / Real.sqrt (83 / 100) ∧
      (1 / Real.sqrt 3) * (1 / 10) / Real.sqrt (83 / 100) < 64 / 1000 := by
  have hlo : (91 / 100 : ℝ) < Real.sqrt (83 / 100) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt (83 / 100) < 92 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hη := coin_eta_bounds
  exact ⟨by rw [lt_div_iff₀ (by linarith only [hlo])]; linarith only [hhi, hη.1],
    by rw [div_lt_iff₀ (by linarith only [hlo])]; linarith only [hlo, hη.2]⟩

private lemma step_165_bounds :
    0 ≤ (1 / Real.sqrt 3) * (1 / 10) / Real.sqrt (165 / 100) ∧
      (1 / Real.sqrt 3) * (1 / 10) / Real.sqrt (165 / 100) < 46 / 1000 := by
  have hlo : (128 / 100 : ℝ) < Real.sqrt (165 / 100) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hη := coin_eta_bounds
  exact ⟨by positivity, by rw [div_lt_iff₀ (by linarith only [hlo])]; linarith only [hlo, hη.2]⟩

private lemma errata_coin_round2 {st : ℕ → SAOCPState}
    (hst : st = saocpStep (1 / 10) 1 (1 / Real.sqrt 3) 1 0 4 errataCoinRadius) :
    let η : ℝ := 1 / Real.sqrt 3
    (st 2).pred = (8 / 9 : ℝ) * η ∧ (st 2).expertGradSq 1 = 162 / 100 ∧
      (st 2).expertPred 1 = η + 1 / Real.sqrt 6 ∧ (st 2).expertGradSq 2 = 81 / 100 ∧
      (st 2).expertPred 2 = η ∧ (st 2).sumG 1 = η / 10 ∧ (st 2).sumWG 1 = 0 ∧
      (st 2).weight 1 = η / 20 ∧ (st 2).sumG 2 = 0 ∧ (st 2).sumWG 2 = 0 ∧
      (st 2).weight 2 = 0 := by
  let η : ℝ := 1 / Real.sqrt 3
  have hη_lo : (577 / 1000 : ℝ) < η := coin_eta_bounds.1
  have hη_hi : η < 578 / 1000 := coin_eta_bounds.2
  have hS1 : errataCoinRadius 1 = 1 := by rw [errataCoinRadius_def]; norm_num
  have hS2 : errataCoinRadius 2 = 1 := by rw [errataCoinRadius_def]; norm_num
  have hst0_pred : (st 0).pred = 0 := st_zero_pred hst
  have hst1_pred : (st 1).pred = 0 := st_one_pred hst
  have hst1_gsq1 : (st 1).expertGradSq 1 = 81 / 100 := by
    rw [st_expertGradSq_new hst (by decide) 0, hst0_pred, hS1,
      pinballGrad_of_lt (by norm_num : (0 : ℝ) < 1)]; norm_num
  have hst1_exp1 : (st 1).expertPred 1 = η := by
    rw [st_expertPred_new hst (by decide) 0]; dsimp only
    rw [hst0_pred, hS1, pinballGrad_of_lt (by norm_num : (0 : ℝ) < 1),
      show (-(1 - 1 / 10 : ℝ)) ^ 2 = (9 / 10 : ℝ) ^ 2 by ring,
      ite_eq_right (by norm_num : (9 / 10 : ℝ) ^ 2 ≠ 0),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]; dsimp only [η]; ring
  have hst1_sg1 : (st 1).sumG 1 = 0 := by
    rw [st_sumG_new hst (by decide) 0, hst0_pred, hst1_pred, sub_self, zero_div, max_self]
  have hst1_swg1 : (st 1).sumWG 1 = 0 := st_sumWG_new hst (by decide) 0
  have hst1_w1 : (st 1).weight 1 = 0 := by
    rw [st_weight_new hst (by decide) 0, cbceWeightUpdate_eq, hst1_sg1, hst1_swg1]; ring
  have hst2_pred : (st 2).pred = (8 / 9 : ℝ) * η := by
    rw [st_pred_round2_zero_weights hst hst1_w1 hst1_pred, hst1_exp1]
  have hst2_gsq1 : (st 2).expertGradSq 1 = 162 / 100 := by
    rw [st_expertGradSq_old hst mem_4_2_1 (by decide), hst1_gsq1, hst1_exp1, hS2,
      pinballGrad_of_lt (by linarith only [hη_hi] : η < 1)]; norm_num
  have hst2_exp1 : (st 2).expertPred 1 = η + 1 / Real.sqrt 6 := by
    rw [st_expertPred_old hst mem_4_2_1 (by decide)]; dsimp only
    rw [hst1_exp1, hst1_gsq1, hS2, pinballGrad_of_lt (by linarith only [hη_hi] : η < 1),
      ite_eq_right (by norm_num : (81 / 100 : ℝ) + (-(1 - 1 / 10 : ℝ)) ^ 2 ≠ 0)]
    dsimp only [η]; rw [step_sqrt_two_nine_tenths]; ring
  have hst2_gsq2 : (st 2).expertGradSq 2 = 81 / 100 := by
    rw [st_expertGradSq_new hst (by decide) 1, hst1_pred, hS2,
      pinballGrad_of_lt (by norm_num : (0 : ℝ) < 1)]; norm_num
  have hst2_exp2 : (st 2).expertPred 2 = η := by
    rw [st_expertPred_new hst (by decide) 1]; dsimp only
    rw [hst1_pred, hS2, pinballGrad_of_lt (by norm_num : (0 : ℝ) < 1),
      show (-(1 - 1 / 10 : ℝ)) ^ 2 = (9 / 10 : ℝ) ^ 2 by ring,
      ite_eq_right (by norm_num : (9 / 10 : ℝ) ^ 2 ≠ 0),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]; dsimp only [η]; ring
  have hst2_sg1 : (st 2).sumG 1 = η / 10 := by
    rw [st_sumG_old_nonpos hst mem_4_2_1 (by decide) hst1_w1.le, hst1_sg1, hst1_exp1, hst2_pred,
      hS2, pinballLoss_of_lt (by linarith only [hη_hi] : (8 / 9 : ℝ) * η < 1),
      pinballLoss_of_lt (by linarith only [hη_hi] : η < 1),
      max_eq_left (by linarith only [hη_lo] :
        (0 : ℝ) ≤ ((1 - 1 / 10) * (1 - 8 / 9 * η) - (1 - 1 / 10) * (1 - η)) / 1)]; ring
  have hst2_swg1 : (st 2).sumWG 1 = 0 := by
    rw [st_sumWG_old_zero hst mem_4_2_1 (by decide) hst1_w1, hst1_swg1]
  have hst2_w1 : (st 2).weight 1 = η / 20 := by
    rw [st_weight_succ hst mem_4_2_1, cbceWeightUpdate_eq, hst2_sg1, hst2_swg1]; norm_num; ring
  have hst2_sg2 : (st 2).sumG 2 = 0 := by
    rw [st_sumG_new hst (by decide) 1, hst1_pred, hst2_pred, hS2,
      pinballLoss_of_lt (by linarith only [hη_hi] : (8 / 9 : ℝ) * η < 1),
      pinballLoss_of_lt (by norm_num : (0 : ℝ) < 1),
      max_eq_right (by linarith only [hη_lo] :
        ((1 - 1 / 10) * (1 - 8 / 9 * η) - (1 - 1 / 10) * (1 - 0)) / 1 ≤ 0)]
  have hst2_swg2 : (st 2).sumWG 2 = 0 := st_sumWG_new hst (by decide) 1
  have hst2_w2 : (st 2).weight 2 = 0 := by
    rw [st_weight_new hst (by decide) 1, cbceWeightUpdate_eq, hst2_sg2, hst2_swg2]; ring
  exact ⟨hst2_pred, hst2_gsq1, hst2_exp1, hst2_gsq2, hst2_exp2,
    hst2_sg1, hst2_swg1, hst2_w1, hst2_sg2, hst2_swg2, hst2_w2⟩

private lemma errata_coin_round3 {st : ℕ → SAOCPState}
    (hst : st = saocpStep (1 / 10) 1 (1 / Real.sqrt 3) 1 0 4 errataCoinRadius) :
    let η : ℝ := 1 / Real.sqrt 3
    (st 3).pred = η + 1 / Real.sqrt 6 ∧ (st 3).expertPred 1 = η + 1 / Real.sqrt 6 + 1 / 3 ∧
      (st 3).expertGradSq 2 = 162 / 100 ∧ (st 3).expertPred 2 = η + 1 / Real.sqrt 6 ∧
      (st 3).expertGradSq 3 = 81 / 100 ∧ (st 3).expertPred 3 = (17 / 9 : ℝ) * η ∧
      (st 3).weight 1 = η / 30 ∧ (st 3).sumG 2 = 0 ∧ (st 3).sumWG 2 = 0 ∧
      (st 3).weight 2 = 0 ∧ (st 3).sumG 3 = 0 ∧ (st 3).sumWG 3 = 0 ∧
      (st 3).weight 3 = 0 := by
  obtain ⟨hst2_pred, hst2_gsq1, hst2_exp1, hst2_gsq2, hst2_exp2,
    hst2_sg1, hst2_swg1, hst2_w1, hst2_sg2, hst2_swg2, hst2_w2⟩ := errata_coin_round2 hst
  let η : ℝ := 1 / Real.sqrt 3
  have hη_lo : (577 / 1000 : ℝ) < η := coin_eta_bounds.1
  have hη_hi : η < 578 / 1000 := coin_eta_bounds.2
  have hinv6_lo : (408 / 1000 : ℝ) < 1 / Real.sqrt 6 := inv_sqrt_six_bounds.1
  have hinv6_hi : 1 / Real.sqrt 6 < 409 / 1000 := inv_sqrt_six_bounds.2
  have hS3 : errataCoinRadius 3 = 1 := by rw [errataCoinRadius_def]; norm_num
  have hst3_pred : (st 3).pred = η + 1 / Real.sqrt 6 := by
    have h := st_pred_unique_pos hst (t := 2) (i₀ := 1) (by decide) mem_4_3_1
      (by rw [ite_eq_right (by decide : (1 : ℕ) ≠ 3), hst2_w1]; linarith only [hη_lo])
      (fun j hj hne1 ↦ by
        rw [activeExperts_4_3] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact False.elim (hne1 rfl)
        · rw [ite_eq_right (by decide : (2 : ℕ) ≠ 3), hst2_w2]
        · rw [ite_eq_left rfl])
    rw [ite_eq_right (by decide : (1 : ℕ) ≠ 3), hst2_exp1] at h; exact h
  have hst3_exp1 : (st 3).expertPred 1 = η + 1 / Real.sqrt 6 + 1 / 3 := by
    rw [st_expertPred_old hst mem_4_3_1 (by decide)]; dsimp only
    rw [hst2_exp1, hst2_gsq1, hS3,
      pinballGrad_of_lt (by linarith only [hη_hi, hinv6_hi] : η + 1 / Real.sqrt 6 < 1),
      ite_eq_right (by norm_num : (162 / 100 : ℝ) + (-(1 - 1 / 10 : ℝ)) ^ 2 ≠ 0)]
    dsimp only [η]; rw [step_sqrt_three_nine_tenths]; ring
  have hst3_gsq2 : (st 3).expertGradSq 2 = 162 / 100 := by
    rw [st_expertGradSq_old hst mem_4_3_2 (by decide), hst2_gsq2, hst2_exp2, hS3,
      pinballGrad_of_lt (by linarith only [hη_hi] : η < 1)]; norm_num
  have hst3_exp2 : (st 3).expertPred 2 = η + 1 / Real.sqrt 6 := by
    rw [st_expertPred_old hst mem_4_3_2 (by decide)]; dsimp only
    rw [hst2_exp2, hst2_gsq2, hS3, pinballGrad_of_lt (by linarith only [hη_hi] : η < 1),
      ite_eq_right (by norm_num : (81 / 100 : ℝ) + (-(1 - 1 / 10 : ℝ)) ^ 2 ≠ 0)]
    dsimp only [η]; rw [step_sqrt_two_nine_tenths]; ring
  have hst3_gsq3 : (st 3).expertGradSq 3 = 81 / 100 := by
    rw [st_expertGradSq_new hst (by decide) 2, hst2_pred, hS3,
      pinballGrad_of_lt (by linarith only [hη_hi] : (8 / 9 : ℝ) * η < 1)]; norm_num
  have hst3_exp3 : (st 3).expertPred 3 = (17 / 9 : ℝ) * η := by
    rw [st_expertPred_new hst (by decide) 2]; dsimp only
    rw [hst2_pred, hS3, pinballGrad_of_lt (by linarith only [hη_hi] : (8 / 9 : ℝ) * η < 1),
      show (-(1 - 1 / 10 : ℝ)) ^ 2 = (9 / 10 : ℝ) ^ 2 by ring,
      ite_eq_right (by norm_num : (9 / 10 : ℝ) ^ 2 ≠ 0),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    dsimp only [η]; ring
  have hw1_pos : 0 < (st 2).weight 1 := by rw [hst2_w1]; linarith only [hη_lo]
  have hst3_sg1 : (st 3).sumG 1 = η / 10 := by
    rw [st_sumG_old_pos hst mem_4_3_1 (by decide) hw1_pos, hst2_sg1, hst2_exp1, hst3_pred,
      sub_self, zero_div, add_zero]
  have hst3_swg1 : (st 3).sumWG 1 = 0 := by
    rw [st_sumWG_old_pos hst mem_4_3_1 (by decide) hw1_pos, hst2_swg1, hst2_exp1, hst3_pred,
      sub_self, zero_div, mul_zero, add_zero]
  have hst3_w1 : (st 3).weight 1 = η / 30 := by
    rw [st_weight_succ hst mem_4_3_1, cbceWeightUpdate_eq, hst3_sg1, hst3_swg1]; norm_num; ring
  have hst3_sg2 : (st 3).sumG 2 = 0 := by
    rw [st_sumG_old_nonpos hst mem_4_3_2 (by decide) hst2_w2.le, hst2_sg2, hst2_exp2, hst3_pred,
      hS3, pinballLoss_of_lt (by linarith only [hη_hi, hinv6_hi] : η + 1 / Real.sqrt 6 < 1),
      pinballLoss_of_lt (by linarith only [hη_hi] : η < 1),
      max_eq_right (by linarith only [hinv6_lo] :
        ((1 - 1 / 10) * (1 - (η + 1 / Real.sqrt 6)) - (1 - 1 / 10) * (1 - η)) / 1 ≤ 0),
      add_zero]
  have hst3_swg2 : (st 3).sumWG 2 = 0 := by
    rw [st_sumWG_old_zero hst mem_4_3_2 (by decide) hst2_w2, hst2_swg2]
  have hst3_w2 : (st 3).weight 2 = 0 := by
    rw [st_weight_succ hst mem_4_3_2, cbceWeightUpdate_eq, hst3_sg2, hst3_swg2]; ring
  have hst3_sg3 : (st 3).sumG 3 = 0 := by
    rw [st_sumG_new hst (by decide) 2, hst2_pred, hst3_pred, hS3,
      pinballLoss_of_lt (by linarith only [hη_hi, hinv6_hi] : η + 1 / Real.sqrt 6 < 1),
      pinballLoss_of_lt (by linarith only [hη_hi] : (8 / 9 : ℝ) * η < 1),
      max_eq_right (by linarith only [hη_lo, hinv6_lo] :
        ((1 - 1 / 10) * (1 - (η + 1 / Real.sqrt 6)) - (1 - 1 / 10) * (1 - 8 / 9 * η)) / 1 ≤ 0)]
  have hst3_swg3 : (st 3).sumWG 3 = 0 := st_sumWG_new hst (by decide) 2
  have hst3_w3 : (st 3).weight 3 = 0 := by
    rw [st_weight_new hst (by decide) 2, cbceWeightUpdate_eq, hst3_sg3, hst3_swg3]; ring
  exact ⟨hst3_pred, hst3_exp1, hst3_gsq2, hst3_exp2, hst3_gsq3, hst3_exp3,
    hst3_w1, hst3_sg2, hst3_swg2, hst3_w2, hst3_sg3, hst3_swg3, hst3_w3⟩

private lemma errata_coin_round4_preds {st : ℕ → SAOCPState}
    (hst : st = saocpStep (1 / 10) 1 (1 / Real.sqrt 3) 1 0 4 errataCoinRadius) :
    let η : ℝ := 1 / Real.sqrt 3
    (st 4).pred = η + 1 / Real.sqrt 6 + 1 / 3 ∧ (st 4).expertGradSq 4 = 1 / 100 ∧
      (st 4).expertPred 4 = 1 / Real.sqrt 6 ∧ (st 4).expertGradSq 2 = 163 / 100 ∧
      (st 4).expertGradSq 3 = 82 / 100 ∧
      ((939 / 1000 : ℝ) < (st 4).expertPred 2 ∧ (st 4).expertPred 2 < 95 / 100) ∧
      ((1025 / 1000 : ℝ) < (st 4).expertPred 3 ∧ (st 4).expertPred 3 < 1029 / 1000) := by
  obtain ⟨hst3_pred, hst3_exp1, hst3_gsq2, hst3_exp2, hst3_gsq3, hst3_exp3,
    hst3_w1, _, _, hst3_w2, _, _, hst3_w3⟩ := errata_coin_round3 hst
  let η : ℝ := 1 / Real.sqrt 3
  have hη := coin_eta_bounds; have hinv6 := inv_sqrt_six_bounds
  have hstep2 := step_163_bounds; have hstep3 := step_82_bounds
  have hS4 : errataCoinRadius 4 = 0 := by rw [errataCoinRadius_def]; norm_num
  have hst4_pred : (st 4).pred = η + 1 / Real.sqrt 6 + 1 / 3 := by
    have h := st_pred_unique_pos hst (t := 3) (i₀ := 1) (by decide) mem_4_4_1
      (by rw [ite_eq_right (by decide : (1 : ℕ) ≠ 4), hst3_w1]; linarith only [hη.1])
      (fun j hj hne1 ↦ by
        rw [activeExperts_4_4] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl
        · exact False.elim (hne1 rfl)
        · rw [ite_eq_right (by decide : (2 : ℕ) ≠ 4), hst3_w2]
        · rw [ite_eq_right (by decide : (3 : ℕ) ≠ 4), hst3_w3]
        · rw [ite_eq_left rfl])
    rw [ite_eq_right (by decide : (1 : ℕ) ≠ 4), hst3_exp1] at h; exact h
  have hst4_gsq4 : (st 4).expertGradSq 4 = 1 / 100 := by
    rw [st_expertGradSq_new hst (by decide) 3, hst3_pred, hS4,
      pinballGrad_of_le (by linarith only [hη.1, hinv6.1] : (0 : ℝ) ≤ η + 1 / Real.sqrt 6)]
    norm_num
  have hst4_exp4 : (st 4).expertPred 4 = 1 / Real.sqrt 6 := by
    rw [st_expertPred_new hst (by decide) 3]; dsimp only
    rw [hst3_pred, hS4,
      pinballGrad_of_le (by linarith only [hη.1, hinv6.1] : (0 : ℝ) ≤ η + 1 / Real.sqrt 6),
      ite_eq_right (by norm_num : (1 / 10 : ℝ) ^ 2 ≠ 0),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]; ring
  have hst4_gsq2 : (st 4).expertGradSq 2 = 163 / 100 := by
    rw [st_expertGradSq_old hst mem_4_4_2 (by decide), hst3_gsq2, hst3_exp2, hS4,
      pinballGrad_of_le (by linarith only [hη.1, hinv6.1] : (0 : ℝ) ≤ η + 1 / Real.sqrt 6)]
    norm_num
  have hst4_exp2 :
      (st 4).expertPred 2 = η + 1 / Real.sqrt 6 - η * (1 / 10) / Real.sqrt (163 / 100) := by
    rw [st_expertPred_old hst mem_4_4_2 (by decide)]; dsimp only
    rw [hst3_exp2, hst3_gsq2, hS4,
      pinballGrad_of_le (by linarith only [hη.1, hinv6.1] : (0 : ℝ) ≤ η + 1 / Real.sqrt 6),
      show (162 / 100 : ℝ) + (1 / 10 : ℝ) ^ 2 = 163 / 100 by norm_num,
      ite_eq_right (by norm_num : (163 / 100 : ℝ) ≠ 0)]
  have hst4_gsq3 : (st 4).expertGradSq 3 = 82 / 100 := by
    rw [st_expertGradSq_old hst mem_4_4_3 (by decide), hst3_gsq3, hst3_exp3, hS4,
      pinballGrad_of_le (by linarith only [hη.1] : (0 : ℝ) ≤ (17 / 9 : ℝ) * η)]; norm_num
  have hst4_exp3 :
      (st 4).expertPred 3 = (17 / 9 : ℝ) * η - η * (1 / 10) / Real.sqrt (82 / 100) := by
    rw [st_expertPred_old hst mem_4_4_3 (by decide)]; dsimp only
    rw [hst3_exp3, hst3_gsq3, hS4,
      pinballGrad_of_le (by linarith only [hη.1] : (0 : ℝ) ≤ (17 / 9 : ℝ) * η),
      show (81 / 100 : ℝ) + (1 / 10 : ℝ) ^ 2 = 82 / 100 by norm_num,
      ite_eq_right (by norm_num : (82 / 100 : ℝ) ≠ 0)]
  have hst4_exp2_bnd :
      (939 / 1000 : ℝ) < (st 4).expertPred 2 ∧ (st 4).expertPred 2 < 95 / 100 := by
    rw [hst4_exp2]
    exact ⟨by linarith only [hη.1, hinv6.1, hstep2.2],
      by linarith only [hη.2, hinv6.2, hstep2.1]⟩
  have hst4_exp3_bnd :
      (1025 / 1000 : ℝ) < (st 4).expertPred 3 ∧ (st 4).expertPred 3 < 1029 / 1000 := by
    rw [hst4_exp3]; exact ⟨by linarith only [hη.1, hstep3.2], by linarith only [hη.2, hstep3.1]⟩
  exact ⟨hst4_pred, hst4_gsq4, hst4_exp4, hst4_gsq2, hst4_gsq3, hst4_exp2_bnd, hst4_exp3_bnd⟩

private lemma errata_coin_round4_weights {st : ℕ → SAOCPState}
    (hst : st = saocpStep (1 / 10) 1 (1 / Real.sqrt 3) 1 0 4 errataCoinRadius) :
    (st 4).sumG 2 = 1 / 30 ∧ (st 4).sumWG 2 = 0 ∧ (st 4).weight 2 = 1 / 90 ∧
      (st 4).sumG 4 = 1 / 30 ∧ (st 4).sumWG 4 = 0 ∧ (st 4).weight 4 = 1 / 30 ∧
      ((227 / 10000 : ℝ) < (st 4).sumG 3 ∧ (st 4).sumG 3 < 230 / 10000) ∧
      (st 4).sumWG 3 = 0 ∧
      ((113 / 10000 : ℝ) < (st 4).weight 3 ∧ (st 4).weight 3 < 115 / 10000) := by
  obtain ⟨hst3_pred, _, _, hst3_exp2, _, hst3_exp3,
    _, hst3_sg2, hst3_swg2, hst3_w2, hst3_sg3, hst3_swg3, hst3_w3⟩ := errata_coin_round3 hst
  obtain ⟨hst4_pred, _, _, _, _, _, _⟩ := errata_coin_round4_preds hst
  let η : ℝ := 1 / Real.sqrt 3
  have hη := coin_eta_bounds; have hinv6 := inv_sqrt_six_bounds
  have hS4 : errataCoinRadius 4 = 0 := by rw [errataCoinRadius_def]; norm_num
  have hpos_p4 : (0 : ℝ) ≤ η + 1 / Real.sqrt 6 + 1 / 3 := by linarith only [hη.1, hinv6.1]
  have hpos_p3 : (0 : ℝ) ≤ η + 1 / Real.sqrt 6 := by linarith only [hη.1, hinv6.1]
  have hst4_sg2 : (st 4).sumG 2 = 1 / 30 := by
    rw [st_sumG_old_nonpos hst mem_4_4_2 (by decide) hst3_w2.le, hst3_sg2, hst3_exp2, hst4_pred,
      hS4, pinballLoss_of_le hpos_p4, pinballLoss_of_le hpos_p3,
      max_eq_left (by norm_num : (0 : ℝ) ≤
        (1 / 10 * (η + 1 / Real.sqrt 6 + 1 / 3 - 0) - 1 / 10 * (η + 1 / Real.sqrt 6 - 0)) / 1)]
    ring
  have hst4_swg2 : (st 4).sumWG 2 = 0 := by
    rw [st_sumWG_old_zero hst mem_4_4_2 (by decide) hst3_w2, hst3_swg2]
  have hst4_w2 : (st 4).weight 2 = 1 / 90 := by
    rw [st_weight_succ hst mem_4_4_2, cbceWeightUpdate_eq, hst4_sg2, hst4_swg2]; norm_num
  have hst4_sg4 : (st 4).sumG 4 = 1 / 30 := by
    rw [st_sumG_new hst (by decide) 3, hst3_pred, hst4_pred, hS4,
      pinballLoss_of_le hpos_p4, pinballLoss_of_le hpos_p3,
      max_eq_left (by norm_num : (0 : ℝ) ≤
        (1 / 10 * (η + 1 / Real.sqrt 6 + 1 / 3 - 0) - 1 / 10 * (η + 1 / Real.sqrt 6 - 0)) / 1)]
    ring
  have hst4_swg4 : (st 4).sumWG 4 = 0 := st_sumWG_new hst (by decide) 3
  have hst4_w4 : (st 4).weight 4 = 1 / 30 := by
    rw [st_weight_new hst (by decide) 3, cbceWeightUpdate_eq, hst4_sg4, hst4_swg4]; norm_num
  have hst4_sg3 : (st 4).sumG 3 = (1 / 10 : ℝ) * (1 / Real.sqrt 6 + 1 / 3 - (8 / 9 : ℝ) * η) := by
    rw [st_sumG_old_nonpos hst mem_4_4_3 (by decide) hst3_w3.le, hst3_sg3, hst3_exp3, hst4_pred,
      hS4, pinballLoss_of_le hpos_p4,
      pinballLoss_of_le (by linarith only [hη.1] : (0 : ℝ) ≤ (17 / 9 : ℝ) * η),
      max_eq_left (by linarith only [hη.2, hinv6.1] : (0 : ℝ) ≤
        (1 / 10 * (η + 1 / Real.sqrt 6 + 1 / 3 - 0) - 1 / 10 * ((17 / 9 : ℝ) * η - 0)) / 1)]
    ring
  have hst4_swg3 : (st 4).sumWG 3 = 0 := by
    rw [st_sumWG_old_zero hst mem_4_4_3 (by decide) hst3_w3, hst3_swg3]
  have hst4_w3 : (st 4).weight 3 = (st 4).sumG 3 / 2 := by
    rw [st_weight_succ hst mem_4_4_3, cbceWeightUpdate_eq, hst4_swg3]; norm_num; ring
  have hst4_sg3_bnd : (227 / 10000 : ℝ) < (st 4).sumG 3 ∧ (st 4).sumG 3 < 230 / 10000 := by
    rw [hst4_sg3]; exact ⟨by linarith only [hinv6.1, hη.2], by linarith only [hinv6.2, hη.1]⟩
  have hst4_w3_bnd : (113 / 10000 : ℝ) < (st 4).weight 3 ∧ (st 4).weight 3 < 115 / 10000 := by
    rw [hst4_w3]; exact ⟨by linarith only [hst4_sg3_bnd.1], by linarith only [hst4_sg3_bnd.2]⟩
  exact ⟨hst4_sg2, hst4_swg2, hst4_w2, hst4_sg4, hst4_swg4, hst4_w4,
    hst4_sg3_bnd, hst4_swg3, hst4_w3_bnd⟩

private lemma errata_coin_round5_preds {st : ℕ → SAOCPState}
    (hst : st = saocpStep (1 / 10) 1 (1 / Real.sqrt 3) 1 0 4 errataCoinRadius) :
    ((819 / 1000 : ℝ) < (st 5).pred ∧ (st 5).pred < 835 / 1000) ∧
      (st 5).expertGradSq 4 = 2 / 100 ∧ (st 5).expertPred 4 = 0 ∧
      (st 5).expertGradSq 2 = 164 / 100 ∧
      ((893 / 1000 : ℝ) < (st 5).expertPred 2 ∧ (st 5).expertPred 2 < 91 / 100) ∧
      ((96 / 100 : ℝ) < (st 5).expertPred 3 ∧ (st 5).expertPred 3 < 97 / 100) ∧
      (70 / 100 : ℝ) < (st 5).expertPred 5 := by
  obtain ⟨hst4_pred, hst4_gsq4, hst4_exp4, hst4_gsq2, hst4_gsq3, hst4_exp2_bnd, hst4_exp3_bnd⟩ :=
    errata_coin_round4_preds hst
  obtain ⟨_, _, hst4_w2, _, _, hst4_w4, _, _, hst4_w3_bnd⟩ := errata_coin_round4_weights hst
  let η : ℝ := 1 / Real.sqrt 3
  have hη := coin_eta_bounds
  have hinv6 := inv_sqrt_six_bounds
  have hstep2 := step_164_bounds
  have hstep3 := step_83_bounds
  have hS5 : errataCoinRadius 5 = 0 := by rw [errataCoinRadius_def]; norm_num
  have hst5_pred_bnd : (819 / 1000 : ℝ) < (st 5).pred ∧ (st 5).pred < 835 / 1000 := by
    let u2 : ℝ := (1 / 8 : ℝ) * (1 / 90)
    let u3 : ℝ := (1 / 18 : ℝ) * (st 4).weight 3
    let u4 : ℝ := (1 / 48 : ℝ) * (1 / 30)
    have hZ5 : ∑ j ∈ activeExperts 4 5,
        cbcePrior j * max (if j = 5 then (0 : ℝ) else (st 4).weight j) 0 = u2 + u3 + u4 := by
      rw [activeExperts_4_5, Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
        Finset.sum_pair (by decide : (4 : ℕ) ≠ 5)]
      simp only [(by decide : (2 : ℕ) ≠ 5), (by decide : (3 : ℕ) ≠ 5),
        (by decide : (4 : ℕ) ≠ 5), ↓reduceIte, hst4_w2, hst4_w4,
        cbcePrior_2, cbcePrior_3, cbcePrior_4]
      rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 90),
        max_eq_left (by linarith only [hst4_w3_bnd.1] : 0 ≤ (st 4).weight 3),
        max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 30), max_self]
      dsimp only [u2, u3, u4]; ring
    have hZ5_pos : 0 < u2 + u3 + u4 := by dsimp only [u2, u3, u4]; linarith only [hst4_w3_bnd.1]
    have hst5_eq : (st 5).pred =
        (u2 * (st 4).expertPred 2 + u3 * (st 4).expertPred 3 + u4 * (1 / Real.sqrt 6)) /
          (u2 + u3 + u4) := by
      rw [st_pred_succ hst, ite_eq_right (by decide : 4 + 1 ≠ 1)]
      have hterm : ∀ j ∈ activeExperts 4 5,
          cbceProbFromWeights 4 5 (fun i ↦ if i = 5 then 0 else (st 4).weight i) j *
            (if j = 5 then (st 4).pred else (st 4).expertPred j) =
            (cbcePrior j * max (if j = 5 then (0 : ℝ) else (st 4).weight j) 0 / (u2 + u3 + u4)) *
              (if j = 5 then (st 4).pred else (st 4).expertPred j) := by
        intro j hj; rw [cbceProbFromWeights_eq, ite_eq_left hj]; dsimp only
        rw [hZ5, ite_eq_left hZ5_pos]
      rw [Finset.sum_congr rfl hterm, activeExperts_4_5,
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
        Finset.sum_pair (by decide : (4 : ℕ) ≠ 5)]
      simp only [(by decide : (2 : ℕ) ≠ 5), (by decide : (3 : ℕ) ≠ 5),
        (by decide : (4 : ℕ) ≠ 5), ↓reduceIte, hst4_w2, hst4_w4, hst4_exp4,
        cbcePrior_2, cbcePrior_3, cbcePrior_4]
      rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 90),
        max_eq_left (by linarith only [hst4_w3_bnd.1] : 0 ≤ (st 4).weight 3),
        max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 30), max_self]
      dsimp only [u2, u3, u4]; ring
    rw [hst5_eq]
    have hu3_lo : (113 / 180000 : ℝ) < u3 := by dsimp only [u3]; linarith only [hst4_w3_bnd.1]
    have hu3_hi : u3 < 115 / 180000 := by dsimp only [u3]; linarith only [hst4_w3_bnd.2]
    have hu3_nn : 0 ≤ u3 := by linarith only [hu3_lo]
    have hm_lo : u3 * (1025 / 1000) ≤ u3 * (st 4).expertPred 3 :=
      mul_le_mul_of_nonneg_left hst4_exp3_bnd.1.le hu3_nn
    have hm_hi : u3 * (st 4).expertPred 3 ≤ u3 * (1029 / 1000) :=
      mul_le_mul_of_nonneg_left hst4_exp3_bnd.2.le hu3_nn
    constructor
    · rw [lt_div_iff₀ hZ5_pos]; dsimp only [u2, u4]
      linarith only [hst4_exp2_bnd.1, hinv6.1, hu3_lo, hu3_hi, hm_lo]
    · rw [div_lt_iff₀ hZ5_pos]; dsimp only [u2, u4]
      linarith only [hst4_exp2_bnd.2, hinv6.2, hu3_lo, hu3_hi, hm_hi]
  have hst5_gsq4 : (st 5).expertGradSq 4 = 2 / 100 := by
    rw [st_expertGradSq_old hst mem_4_5_4 (by decide), hst4_gsq4, hst4_exp4, hS5,
      pinballGrad_of_le (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 6)]; norm_num
  have hst5_exp4 : (st 5).expertPred 4 = 0 := by
    rw [st_expertPred_old hst mem_4_5_4 (by decide)]; dsimp only
    rw [hst4_exp4, hst4_gsq4, hS5, pinballGrad_of_le (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 6),
      ite_eq_right (by norm_num : (1 / 100 : ℝ) + (1 / 10 : ℝ) ^ 2 ≠ 0),
      step_sqrt_two_one_tenth]
    ring
  have hst5_gsq2 : (st 5).expertGradSq 2 = 164 / 100 := by
    rw [st_expertGradSq_old hst mem_4_5_2 (by decide), hst4_gsq2, hS5,
      pinballGrad_of_le (by linarith only [hst4_exp2_bnd.1] : (0 : ℝ) ≤ (st 4).expertPred 2)]
    norm_num
  have hst5_exp2 :
      (st 5).expertPred 2 = (st 4).expertPred 2 - η * (1 / 10) / Real.sqrt (164 / 100) := by
    rw [st_expertPred_old hst mem_4_5_2 (by decide)]; dsimp only
    rw [hst4_gsq2, hS5,
      pinballGrad_of_le (by linarith only [hst4_exp2_bnd.1] : (0 : ℝ) ≤ (st 4).expertPred 2),
      show (163 / 100 : ℝ) + (1 / 10 : ℝ) ^ 2 = 164 / 100 by norm_num,
      ite_eq_right (by norm_num : (164 / 100 : ℝ) ≠ 0)]
  have hst5_exp3 :
      (st 5).expertPred 3 = (st 4).expertPred 3 - η * (1 / 10) / Real.sqrt (83 / 100) := by
    rw [st_expertPred_old hst mem_4_5_3 (by decide)]; dsimp only
    rw [hst4_gsq3, hS5,
      pinballGrad_of_le (by linarith only [hst4_exp3_bnd.1] : (0 : ℝ) ≤ (st 4).expertPred 3),
      show (82 / 100 : ℝ) + (1 / 10 : ℝ) ^ 2 = 83 / 100 by norm_num,
      ite_eq_right (by norm_num : (83 / 100 : ℝ) ≠ 0)]
  have hst5_exp2_bnd :
      (893 / 1000 : ℝ) < (st 5).expertPred 2 ∧ (st 5).expertPred 2 < 91 / 100 := by
    rw [hst5_exp2]
    exact ⟨by linarith only [hst4_exp2_bnd.1, hstep2.2],
      by linarith only [hst4_exp2_bnd.2, hstep2.1]⟩
  have hst5_exp3_bnd :
      (96 / 100 : ℝ) < (st 5).expertPred 3 ∧ (st 5).expertPred 3 < 97 / 100 := by
    rw [hst5_exp3]
    exact ⟨by linarith only [hst4_exp3_bnd.1, hstep3.2],
      by linarith only [hst4_exp3_bnd.2, hstep3.1]⟩
  have hst5_exp5_gt : (70 / 100 : ℝ) < (st 5).expertPred 5 := by
    rw [st_expertPred_new hst (by decide) 4]; dsimp only
    rw [hst4_pred, hS5,
      pinballGrad_of_le (by linarith only [hη.1, hinv6.1] :
        (0 : ℝ) ≤ η + 1 / Real.sqrt 6 + 1 / 3),
      ite_eq_right (by norm_num : (1 / 10 : ℝ) ^ 2 ≠ 0),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    linarith only [hη.1, hinv6.1]
  exact ⟨hst5_pred_bnd, hst5_gsq4, hst5_exp4, hst5_gsq2,
    hst5_exp2_bnd, hst5_exp3_bnd, hst5_exp5_gt⟩

private lemma errata_coin_round5_w23 {st : ℕ → SAOCPState}
    (hst : st = saocpStep (1 / 10) 1 (1 / Real.sqrt 3) 1 0 4 errataCoinRadius) :
    (st 5).sumG 2 = 1 / 30 + (1 / 10 : ℝ) * ((st 5).pred - (st 4).expertPred 2) ∧
      (st 5).sumWG 2 = (1 / 90 : ℝ) * ((1 / 10 : ℝ) * ((st 5).pred - (st 4).expertPred 2)) ∧
      ((4 / 1000 : ℝ) < (st 5).weight 2 ∧ (st 5).weight 2 < 7 / 1000) ∧
      ((0 : ℝ) ≤ (st 5).weight 3 ∧ (st 5).weight 3 < 3 / 1000) := by
  obtain ⟨_, _, _, _, _, hst4_exp2_bnd, hst4_exp3_bnd⟩ := errata_coin_round4_preds hst
  obtain ⟨hst4_sg2, hst4_swg2, hst4_w2, _, _, _,
    hst4_sg3_bnd, hst4_swg3, hst4_w3_bnd⟩ := errata_coin_round4_weights hst
  obtain ⟨hst5_pred_bnd, _, _, _, _, _, _⟩ := errata_coin_round5_preds hst
  have hS5 : errataCoinRadius 5 = 0 := by rw [errataCoinRadius_def]; norm_num
  have hw2_pos : 0 < (st 4).weight 2 := by rw [hst4_w2]; norm_num
  have hw3_pos : 0 < (st 4).weight 3 := by linarith only [hst4_w3_bnd.1]
  have hp5_nn : (0 : ℝ) ≤ (st 5).pred := by linarith only [hst5_pred_bnd.1]
  have he4_2_nn : (0 : ℝ) ≤ (st 4).expertPred 2 := by linarith only [hst4_exp2_bnd.1]
  have he4_3_nn : (0 : ℝ) ≤ (st 4).expertPred 3 := by linarith only [hst4_exp3_bnd.1]
  have hst5_sg2 : (st 5).sumG 2 = 1 / 30 + (1 / 10 : ℝ) * ((st 5).pred - (st 4).expertPred 2) := by
    rw [st_sumG_old_pos hst mem_4_5_2 (by decide) hw2_pos, hst4_sg2, hS5,
      pinballLoss_of_le hp5_nn, pinballLoss_of_le he4_2_nn]; ring
  have hst5_swg2 : (st 5).sumWG 2 =
      (1 / 90 : ℝ) * ((1 / 10 : ℝ) * ((st 5).pred - (st 4).expertPred 2)) := by
    rw [st_sumWG_old_pos hst mem_4_5_2 (by decide) hw2_pos, hst4_swg2, hst4_w2, hS5,
      pinballLoss_of_le hp5_nn, pinballLoss_of_le he4_2_nn]; ring
  have hst5_w2_bnd : (4 / 1000 : ℝ) < (st 5).weight 2 ∧ (st 5).weight 2 < 7 / 1000 := by
    have hsg_lo : (19 / 1000 : ℝ) < (st 5).sumG 2 := by
      rw [hst5_sg2]; linarith only [hst5_pred_bnd.1, hst4_exp2_bnd.2]
    have hsg_hi : (st 5).sumG 2 < 24 / 1000 := by
      rw [hst5_sg2]; linarith only [hst5_pred_bnd.2, hst4_exp2_bnd.1]
    have hwg_lo : (99 / 100 : ℝ) < 1 + (st 5).sumWG 2 := by
      rw [hst5_swg2]; linarith only [hst5_pred_bnd.1, hst4_exp2_bnd.2]
    have hwg_hi : 1 + (st 5).sumWG 2 < 1 := by
      rw [hst5_swg2]; linarith only [hst5_pred_bnd.2, hst4_exp2_bnd.1]
    have hmul_lo : (19 / 1000 : ℝ) * (99 / 100) < (st 5).sumG 2 * (1 + (st 5).sumWG 2) :=
      mul_lt_mul'' hsg_lo hwg_lo (by norm_num) (by norm_num)
    have hmul_hi : (st 5).sumG 2 * (1 + (st 5).sumWG 2) < (24 / 1000) * 1 :=
      mul_lt_mul'' hsg_hi hwg_hi (by linarith only [hsg_lo]) (by linarith only [hwg_lo])
    rw [st_weight_succ hst mem_4_5_2, cbceWeightUpdate_eq]; norm_num
    exact ⟨by linarith only [hmul_lo], by linarith only [hmul_hi]⟩
  have hst5_sg3 : (st 5).sumG 3 =
      (st 4).sumG 3 + (1 / 10 : ℝ) * ((st 5).pred - (st 4).expertPred 3) := by
    rw [st_sumG_old_pos hst mem_4_5_3 (by decide) hw3_pos, hS5,
      pinballLoss_of_le hp5_nn, pinballLoss_of_le he4_3_nn]; ring
  have hst5_swg3 : (st 5).sumWG 3 =
      (st 4).weight 3 * ((1 / 10 : ℝ) * ((st 5).pred - (st 4).expertPred 3)) := by
    rw [st_sumWG_old_pos hst mem_4_5_3 (by decide) hw3_pos, hst4_swg3, hS5,
      pinballLoss_of_le hp5_nn, pinballLoss_of_le he4_3_nn]; ring
  have hst5_w3_bnd : (0 : ℝ) ≤ (st 5).weight 3 ∧ (st 5).weight 3 < 3 / 1000 := by
    have hsg_lo : 0 < (st 5).sumG 3 := by
      rw [hst5_sg3]; linarith only [hst4_sg3_bnd.1, hst5_pred_bnd.1, hst4_exp3_bnd.2]
    have hsg_hi : (st 5).sumG 3 < 4 / 1000 := by
      rw [hst5_sg3]; linarith only [hst4_sg3_bnd.2, hst5_pred_bnd.2, hst4_exp3_bnd.1]
    have hd_lo : -(1 : ℝ) ≤ (1 / 10 : ℝ) * ((st 5).pred - (st 4).expertPred 3) := by
      linarith only [hst5_pred_bnd.1, hst4_exp3_bnd.2]
    have hd_hi : (1 / 10 : ℝ) * ((st 5).pred - (st 4).expertPred 3) ≤ 0 := by
      linarith only [hst5_pred_bnd.2, hst4_exp3_bnd.1]
    have hwg_lo : (st 4).weight 3 * (-1) ≤ (st 5).sumWG 3 := by
      rw [hst5_swg3]; exact mul_le_mul_of_nonneg_left hd_lo hw3_pos.le
    have hwg_hi : (st 5).sumWG 3 ≤ 0 := by
      rw [hst5_swg3]; exact mul_nonpos_of_nonneg_of_nonpos hw3_pos.le hd_hi
    have h1wg_pos : 0 < 1 + (st 5).sumWG 3 := by linarith only [hwg_lo, hst4_w3_bnd.2]
    have h1wg_le1 : 1 + (st 5).sumWG 3 ≤ 1 := by linarith only [hwg_hi]
    have hmul_hi : (st 5).sumG 3 * (1 + (st 5).sumWG 3) < (4 / 1000) * 1 :=
      mul_lt_mul hsg_hi h1wg_le1 h1wg_pos (by norm_num)
    rw [st_weight_succ hst mem_4_5_3, cbceWeightUpdate_eq]; norm_num
    exact ⟨mul_nonneg (by linarith only [hsg_lo]) h1wg_pos.le, by linarith only [hmul_hi]⟩
  exact ⟨hst5_sg2, hst5_swg2, hst5_w2_bnd, hst5_w3_bnd⟩

private lemma errata_coin_round5_w45 {st : ℕ → SAOCPState}
    (hst : st = saocpStep (1 / 10) 1 (1 / Real.sqrt 3) 1 0 4 errataCoinRadius) :
    (st 5).sumG 4 = 1 / 30 + (1 / 10 : ℝ) * ((st 5).pred - 1 / Real.sqrt 6) ∧
      (st 5).sumWG 4 = (1 / 30 : ℝ) * ((1 / 10 : ℝ) * ((st 5).pred - 1 / Real.sqrt 6)) ∧
      ((35 / 1000 : ℝ) < (st 5).weight 4 ∧ (st 5).weight 4 < 40 / 1000) ∧
      (st 5).sumG 5 = 0 ∧
      (st 5).weight 5 = 0 := by
  obtain ⟨hst4_pred, _, hst4_exp4, _, _, _, _⟩ := errata_coin_round4_preds hst
  obtain ⟨_, _, _, hst4_sg4, hst4_swg4, hst4_w4, _, _, _⟩ := errata_coin_round4_weights hst
  obtain ⟨hst5_pred_bnd, _, _, _, _, _, _⟩ := errata_coin_round5_preds hst
  have hη := coin_eta_bounds
  have hinv6 := inv_sqrt_six_bounds
  have hS5 : errataCoinRadius 5 = 0 := by rw [errataCoinRadius_def]; norm_num
  have hw4_pos : 0 < (st 4).weight 4 := by rw [hst4_w4]; norm_num
  have hp5_nn : (0 : ℝ) ≤ (st 5).pred := by linarith only [hst5_pred_bnd.1]
  have hst5_sg4 : (st 5).sumG 4 = 1 / 30 + (1 / 10 : ℝ) * ((st 5).pred - 1 / Real.sqrt 6) := by
    rw [st_sumG_old_pos hst mem_4_5_4 (by decide) hw4_pos, hst4_sg4, hst4_exp4, hS5,
      pinballLoss_of_le hp5_nn, pinballLoss_of_le (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 6)]
    ring
  have hst5_swg4 : (st 5).sumWG 4 =
      (1 / 30 : ℝ) * ((1 / 10 : ℝ) * ((st 5).pred - 1 / Real.sqrt 6)) := by
    rw [st_sumWG_old_pos hst mem_4_5_4 (by decide) hw4_pos, hst4_swg4, hst4_w4, hst4_exp4, hS5,
      pinballLoss_of_le hp5_nn, pinballLoss_of_le (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 6)]
    ring
  have hst5_w4_bnd : (35 / 1000 : ℝ) < (st 5).weight 4 ∧ (st 5).weight 4 < 40 / 1000 := by
    have hsg_lo : (74 / 1000 : ℝ) < (st 5).sumG 4 := by
      rw [hst5_sg4]; linarith only [hst5_pred_bnd.1, hinv6.2]
    have hsg_hi : (st 5).sumG 4 < 77 / 1000 := by
      rw [hst5_sg4]; linarith only [hst5_pred_bnd.2, hinv6.1]
    have hwg_lo : 1 < 1 + (st 5).sumWG 4 := by
      rw [hst5_swg4]; linarith only [hst5_pred_bnd.1, hinv6.2]
    have hwg_hi : 1 + (st 5).sumWG 4 < 101 / 100 := by
      rw [hst5_swg4]; linarith only [hst5_pred_bnd.2, hinv6.1]
    have hmul_lo : (74 / 1000 : ℝ) * 1 < (st 5).sumG 4 * (1 + (st 5).sumWG 4) :=
      mul_lt_mul'' hsg_lo hwg_lo (by norm_num) (by norm_num)
    have hmul_hi : (st 5).sumG 4 * (1 + (st 5).sumWG 4) < (77 / 1000) * (101 / 100) :=
      mul_lt_mul'' hsg_hi hwg_hi (by linarith only [hsg_lo]) (by linarith only [hwg_lo])
    rw [st_weight_succ hst mem_4_5_4, cbceWeightUpdate_eq]; norm_num
    exact ⟨by linarith only [hmul_lo], by linarith only [hmul_hi]⟩
  have hst5_sg5 : (st 5).sumG 5 = 0 := by
    rw [st_sumG_new hst (by decide) 4, hst4_pred, hS5, pinballLoss_of_le hp5_nn,
      pinballLoss_of_le (by linarith only [hη.1, hinv6.1] :
        (0 : ℝ) ≤ 1 / Real.sqrt 3 + 1 / Real.sqrt 6 + 1 / 3),
      max_eq_right (by linarith only [hst5_pred_bnd.2, hη.1, hinv6.1] :
        (1 / 10 * ((st 5).pred - 0) -
          1 / 10 * (1 / Real.sqrt 3 + 1 / Real.sqrt 6 + 1 / 3 - 0)) / 1 ≤ 0)]
  have hst5_swg5 : (st 5).sumWG 5 = 0 := st_sumWG_new hst (by decide) 4
  have hst5_w5 : (st 5).weight 5 = 0 := by
    rw [st_weight_new hst (by decide) 4, cbceWeightUpdate_eq, hst5_sg5, hst5_swg5]; ring
  exact ⟨hst5_sg4, hst5_swg4, hst5_w4_bnd, hst5_sg5, hst5_w5⟩

private lemma errata_coin_round6_preds {st : ℕ → SAOCPState}
    (hst : st = saocpStep (1 / 10) 1 (1 / Real.sqrt 3) 1 0 4 errataCoinRadius) :
    ((0 : ℝ) ≤ (st 6).pred ∧ (st 6).pred < 55 / 100) ∧
      (st 6).expertPred 4 = -(1 / 3 : ℝ) ∧
      (847 / 1000 : ℝ) < (st 6).expertPred 2 ∧
      (st 6).expertPred 2 < 1 := by
  obtain ⟨_, hst5_gsq4, hst5_exp4, hst5_gsq2, hst5_exp2_bnd, hst5_exp3_bnd, _⟩ :=
    errata_coin_round5_preds hst
  obtain ⟨_, _, hst5_w2_bnd, hst5_w3_bnd⟩ := errata_coin_round5_w23 hst
  obtain ⟨_, _, hst5_w4_bnd, _, hst5_w5⟩ := errata_coin_round5_w45 hst
  have hstep2 := step_165_bounds
  have hS6 : errataCoinRadius 6 = 0 := by rw [errataCoinRadius_def]; norm_num
  have hst6_pred_bnd : (0 : ℝ) ≤ (st 6).pred ∧ (st 6).pred < 55 / 100 := by
    let u2 : ℝ := (1 / 8 : ℝ) * (st 5).weight 2
    let u3 : ℝ := (1 / 18 : ℝ) * (st 5).weight 3
    let u4 : ℝ := (1 / 48 : ℝ) * (st 5).weight 4
    have hZ6 : ∑ j ∈ activeExperts 4 6,
        cbcePrior j * max (if j = 6 then (0 : ℝ) else (st 5).weight j) 0 = u2 + u3 + u4 := by
      rw [activeExperts_4_6, Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6} : Finset ℕ)),
        Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6} : Finset ℕ)),
        Finset.sum_pair (by decide : (5 : ℕ) ≠ 6)]
      simp only [(by decide : (2 : ℕ) ≠ 6), (by decide : (3 : ℕ) ≠ 6),
        (by decide : (4 : ℕ) ≠ 6), (by decide : (5 : ℕ) ≠ 6), ↓reduceIte,
        hst5_w5, cbcePrior_2, cbcePrior_3, cbcePrior_4]
      rw [max_eq_left (by linarith only [hst5_w2_bnd.1] : 0 ≤ (st 5).weight 2),
        max_eq_left hst5_w3_bnd.1,
        max_eq_left (by linarith only [hst5_w4_bnd.1] : 0 ≤ (st 5).weight 4), max_self]
      dsimp only [u2, u3, u4]; ring
    have hZ6_pos : 0 < u2 + u3 + u4 := by
      dsimp only [u2, u3, u4]
      linarith only [hst5_w2_bnd.1, hst5_w3_bnd.1, hst5_w4_bnd.1]
    have hst6_eq : (st 6).pred =
        (u2 * (st 5).expertPred 2 + u3 * (st 5).expertPred 3) / (u2 + u3 + u4) := by
      rw [st_pred_succ hst, ite_eq_right (by decide : 5 + 1 ≠ 1)]
      have hterm : ∀ j ∈ activeExperts 4 6,
          cbceProbFromWeights 4 6 (fun i ↦ if i = 6 then 0 else (st 5).weight i) j *
            (if j = 6 then (st 5).pred else (st 5).expertPred j) =
            (cbcePrior j * max (if j = 6 then (0 : ℝ) else (st 5).weight j) 0 / (u2 + u3 + u4)) *
              (if j = 6 then (st 5).pred else (st 5).expertPred j) := by
        intro j hj; rw [cbceProbFromWeights_eq, ite_eq_left hj]; dsimp only
        rw [hZ6, ite_eq_left hZ6_pos]
      rw [Finset.sum_congr rfl hterm, activeExperts_4_6,
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6} : Finset ℕ)),
        Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6} : Finset ℕ)),
        Finset.sum_pair (by decide : (5 : ℕ) ≠ 6)]
      simp only [(by decide : (2 : ℕ) ≠ 6), (by decide : (3 : ℕ) ≠ 6),
        (by decide : (4 : ℕ) ≠ 6), (by decide : (5 : ℕ) ≠ 6), ↓reduceIte,
        hst5_w5, hst5_exp4, cbcePrior_2, cbcePrior_3, cbcePrior_4]
      rw [max_eq_left (by linarith only [hst5_w2_bnd.1] : 0 ≤ (st 5).weight 2),
        max_eq_left hst5_w3_bnd.1,
        max_eq_left (by linarith only [hst5_w4_bnd.1] : 0 ≤ (st 5).weight 4), max_self]
      dsimp only [u2, u3, u4]; ring
    rw [hst6_eq]
    have hu2_nn : 0 ≤ u2 := by dsimp only [u2]; linarith only [hst5_w2_bnd.1]
    have hu3_nn : 0 ≤ u3 := by dsimp only [u3]; linarith only [hst5_w3_bnd.1]
    have hm2 : u2 * (st 5).expertPred 2 ≤ u2 * (91 / 100) :=
      mul_le_mul_of_nonneg_left hst5_exp2_bnd.2.le hu2_nn
    have hm3 : u3 * (st 5).expertPred 3 ≤ u3 * (97 / 100) :=
      mul_le_mul_of_nonneg_left hst5_exp3_bnd.2.le hu3_nn
    constructor
    · refine div_nonneg (add_nonneg ?_ ?_) hZ6_pos.le
      · exact mul_nonneg hu2_nn (by linarith only [hst5_exp2_bnd.1])
      · exact mul_nonneg hu3_nn (by linarith only [hst5_exp3_bnd.1])
    · rw [div_lt_iff₀ hZ6_pos]
      have hu2_hi : u2 < 7 / 8000 := by dsimp only [u2]; linarith only [hst5_w2_bnd.2]
      have hu3_hi : u3 < 3 / 18000 := by dsimp only [u3]; linarith only [hst5_w3_bnd.2]
      have hu4_lo : 35 / 48000 < u4 := by dsimp only [u4]; linarith only [hst5_w4_bnd.1]
      linarith only [hm2, hm3, hu2_hi, hu3_hi, hu4_lo]
  have hst6_exp4 : (st 6).expertPred 4 = -(1 / 3 : ℝ) := by
    rw [st_expertPred_old hst mem_4_6_4 (by decide)]; dsimp only
    rw [hst5_exp4, hst5_gsq4, hS6, pinballGrad_of_le (le_refl (0 : ℝ)),
      ite_eq_right (by norm_num : (2 / 100 : ℝ) + (1 / 10 : ℝ) ^ 2 ≠ 0),
      step_sqrt_three_one_tenth]; ring
  have hst6_exp2_eq : (st 6).expertPred 2 =
      (st 5).expertPred 2 - (1 / Real.sqrt 3) * (1 / 10) / Real.sqrt (165 / 100) := by
    rw [st_expertPred_old hst mem_4_6_2 (by decide)]; dsimp only
    rw [hst5_gsq2, hS6,
      pinballGrad_of_le (by linarith only [hst5_exp2_bnd.1] : (0 : ℝ) ≤ (st 5).expertPred 2),
      show (164 / 100 : ℝ) + (1 / 10 : ℝ) ^ 2 = 165 / 100 by norm_num,
      ite_eq_right (by norm_num : (165 / 100 : ℝ) ≠ 0)]
  exact ⟨hst6_pred_bnd, hst6_exp4,
    by rw [hst6_exp2_eq]; linarith only [hst5_exp2_bnd.1, hstep2.2],
    by rw [hst6_exp2_eq]; linarith only [hst5_exp2_bnd.2, hstep2.1]⟩

private lemma errata_coin_round6_weights {st : ℕ → SAOCPState}
    (hst : st = saocpStep (1 / 10) 1 (1 / Real.sqrt 3) 1 0 4 errataCoinRadius) :
    (st 6).weight 2 ≤ 0 ∧ 0 < (st 6).weight 4 ∧
      (st 6).weight 5 = 0 ∧ (st 6).weight 6 = 0 := by
  obtain ⟨_, _, _, _, _, hst4_exp2_bnd, _⟩ := errata_coin_round4_preds hst
  obtain ⟨hst5_pred_bnd, _, hst5_exp4, _, hst5_exp2_bnd, _, hst5_exp5_gt⟩ :=
    errata_coin_round5_preds hst
  obtain ⟨hst5_sg2, hst5_swg2, hst5_w2_bnd, _⟩ := errata_coin_round5_w23 hst
  obtain ⟨hst5_sg4, hst5_swg4, hst5_w4_bnd, hst5_sg5, hst5_w5⟩ := errata_coin_round5_w45 hst
  obtain ⟨hst6_pred_bnd, _, _, _⟩ := errata_coin_round6_preds hst
  have hinv6 := inv_sqrt_six_bounds
  have hS6 : errataCoinRadius 6 = 0 := by rw [errataCoinRadius_def]; norm_num
  have hw2_pos : 0 < (st 5).weight 2 := by linarith only [hst5_w2_bnd.1]
  have hw4_pos : 0 < (st 5).weight 4 := by linarith only [hst5_w4_bnd.1]
  have he5_2_nn : (0 : ℝ) ≤ (st 5).expertPred 2 := by linarith only [hst5_exp2_bnd.1]
  have hst6_w2_le : (st 6).weight 2 ≤ 0 := by
    have hsg6_2 : (st 6).sumG 2 =
        (st 5).sumG 2 + (1 / 10 : ℝ) * ((st 6).pred - (st 5).expertPred 2) := by
      rw [st_sumG_old_pos hst mem_4_6_2 (by decide) hw2_pos, hS6,
        pinballLoss_of_le hst6_pred_bnd.1, pinballLoss_of_le he5_2_nn]; ring
    have hswg6_2 : (st 6).sumWG 2 = (st 5).sumWG 2 +
        (st 5).weight 2 * ((1 / 10 : ℝ) * ((st 6).pred - (st 5).expertPred 2)) := by
      rw [st_sumWG_old_pos hst mem_4_6_2 (by decide) hw2_pos, hS6,
        pinballLoss_of_le hst6_pred_bnd.1, pinballLoss_of_le he5_2_nn]; ring
    have hsg_neg : (st 6).sumG 2 ≤ 0 := by
      rw [hsg6_2, hst5_sg2]
      linarith only [hst5_pred_bnd.2, hst4_exp2_bnd.1, hst6_pred_bnd.2, hst5_exp2_bnd.1]
    have hd_ge : -(1 : ℝ) ≤ (1 / 10 : ℝ) * ((st 6).pred - (st 5).expertPred 2) := by
      linarith only [hst6_pred_bnd.1, hst5_exp2_bnd.2]
    have hterm_ge : (st 5).weight 2 * (-1) ≤
        (st 5).weight 2 * ((1 / 10 : ℝ) * ((st 6).pred - (st 5).expertPred 2)) :=
      mul_le_mul_of_nonneg_left hd_ge hw2_pos.le
    have h1wg_nn : 0 ≤ 1 + (st 6).sumWG 2 := by
      rw [hswg6_2, hst5_swg2]
      linarith only [hst5_pred_bnd.1, hst4_exp2_bnd.2, hst5_w2_bnd.2, hterm_ge]
    rw [st_weight_succ hst mem_4_6_2, cbceWeightUpdate_eq]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hsg_neg) h1wg_nn
  have hst6_w4_pos : 0 < (st 6).weight 4 := by
    have hsg6_4 : (st 6).sumG 4 = (st 5).sumG 4 + (1 / 10 : ℝ) * (st 6).pred := by
      rw [st_sumG_old_pos hst mem_4_6_4 (by decide) hw4_pos, hst5_exp4, hS6,
        pinballLoss_of_le hst6_pred_bnd.1, pinballLoss_self]; ring
    have hswg6_4 : (st 6).sumWG 4 =
        (st 5).sumWG 4 + (st 5).weight 4 * ((1 / 10 : ℝ) * (st 6).pred) := by
      rw [st_sumWG_old_pos hst mem_4_6_4 (by decide) hw4_pos, hst5_exp4, hS6,
        pinballLoss_of_le hst6_pred_bnd.1, pinballLoss_self]; ring
    have hsg_pos : 0 < (st 6).sumG 4 := by
      rw [hsg6_4, hst5_sg4]; linarith only [hst5_pred_bnd.1, hinv6.2, hst6_pred_bnd.1]
    have hterm_nn : 0 ≤ (st 5).weight 4 * ((1 / 10 : ℝ) * (st 6).pred) :=
      mul_nonneg hw4_pos.le (by linarith only [hst6_pred_bnd.1])
    have h1wg_pos : 0 < 1 + (st 6).sumWG 4 := by
      rw [hswg6_4, hst5_swg4]; linarith only [hst5_pred_bnd.1, hinv6.2, hterm_nn]
    rw [st_weight_succ hst mem_4_6_4, cbceWeightUpdate_eq]
    exact mul_pos (mul_pos (by norm_num) hsg_pos) h1wg_pos
  have hst6_w5 : (st 6).weight 5 = 0 := by
    have hsg6_5 : (st 6).sumG 5 = 0 := by
      rw [st_sumG_old_nonpos hst mem_4_6_5 (by decide) hst5_w5.le, hst5_sg5, hS6,
        pinballLoss_of_le hst6_pred_bnd.1,
        pinballLoss_of_le (by linarith only [hst5_exp5_gt] : (0 : ℝ) ≤ (st 5).expertPred 5),
        max_eq_right (by linarith only [hst6_pred_bnd.2, hst5_exp5_gt] :
          (1 / 10 * ((st 6).pred - 0) - 1 / 10 * ((st 5).expertPred 5 - 0)) / 1 ≤ 0), add_zero]
    rw [st_weight_succ hst mem_4_6_5, cbceWeightUpdate_eq, hsg6_5]; ring
  have hst6_w6 : (st 6).weight 6 = 0 := by
    have hsg6_6 : (st 6).sumG 6 = 0 := by
      rw [st_sumG_new hst (by decide) 5, hS6, pinballLoss_of_le hst6_pred_bnd.1,
        pinballLoss_of_le (by linarith only [hst5_pred_bnd.1] : (0 : ℝ) ≤ (st 5).pred),
        max_eq_right (by linarith only [hst6_pred_bnd.2, hst5_pred_bnd.1] :
          (1 / 10 * ((st 6).pred - 0) - 1 / 10 * ((st 5).pred - 0)) / 1 ≤ 0)]
    have hswg6_6 : (st 6).sumWG 6 = 0 := st_sumWG_new hst (by decide) 5
    rw [st_weight_new hst (by decide) 5, cbceWeightUpdate_eq, hsg6_6, hswg6_6]; ring
  exact ⟨hst6_w2_le, hst6_w4_pos, hst6_w5, hst6_w6⟩

private lemma errata_coin_round7 {st : ℕ → SAOCPState}
    (hst : st = saocpStep (1 / 10) 1 (1 / Real.sqrt 3) 1 0 4 errataCoinRadius) :
    2 ∈ activeExperts 4 7 ∧
      1 + 1 / (10 * Real.sqrt 3) <
        saocpCoin (1 / 10) 1 (1 / Real.sqrt 3) 1 0 4 errataCoinRadius 7 2 ∧
      (1 : ℝ) < saocpCoin (1 / 10) 1 (1 / Real.sqrt 3) 1 0 4 errataCoinRadius 7 2 := by
  obtain ⟨_, hst6_exp4, hst6_exp2_gt, hst6_exp2_lt⟩ := errata_coin_round6_preds hst
  obtain ⟨hst6_w2_le, hst6_w4_pos, hst6_w5, hst6_w6⟩ := errata_coin_round6_weights hst
  have hη_hi : 1 / Real.sqrt 3 < 578 / 1000 := coin_eta_bounds.2
  have hS7 : errataCoinRadius 7 = 1 := by rw [errataCoinRadius_def]; norm_num
  have hst7_pred : (st 7).pred = -(1 / 3 : ℝ) := by
    have h := st_pred_unique_pos hst (t := 6) (i₀ := 4) (by decide) mem_4_7_4
      (by rw [ite_eq_right (by decide : (4 : ℕ) ≠ 7)]; exact hst6_w4_pos)
      (fun j hj hne4 ↦ by
        rw [activeExperts_4_7] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl
        · rw [ite_eq_right (by decide : (2 : ℕ) ≠ 7)]; exact hst6_w2_le
        · exact False.elim (hne4 rfl)
        · rw [ite_eq_right (by decide : (5 : ℕ) ≠ 7), hst6_w5]
        · rw [ite_eq_right (by decide : (6 : ℕ) ≠ 7), hst6_w6]
        · rw [ite_eq_left rfl])
    rw [ite_eq_right (by decide : (4 : ℕ) ≠ 7), hst6_exp4] at h; exact h
  have hcoin7_2 :
      saocpCoin (1 / 10) 1 (1 / Real.sqrt 3) 1 0 4 errataCoinRadius 7 2 =
        (9 / 10 : ℝ) * ((st 6).expertPred 2 + 1 / 3) := by
    rw [saocpCoin_st_succ hst]; dsimp only
    rw [ite_eq_right (by decide : (2 : ℕ) ≠ 7), ite_eq_right (by decide : (2 : ℕ) ≠ 7),
      hS7, hst7_pred, ite_eq_right (not_lt.mpr hst6_w2_le),
      pinballLoss_of_lt (by norm_num : -(1 / 3 : ℝ) < 1), pinballLoss_of_lt hst6_exp2_lt,
      max_eq_left (by linarith only [hst6_exp2_gt] :
        (0 : ℝ) ≤ ((1 - 1 / 10) * (1 - -(1 / 3)) -
          (1 - 1 / 10) * (1 - (st 6).expertPred 2)) / 1)]; ring
  have h1_lt :
      1 + 1 / (10 * Real.sqrt 3) <
        saocpCoin (1 / 10) 1 (1 / Real.sqrt 3) 1 0 4 errataCoinRadius 7 2 := by
    rw [hcoin7_2]; have hinv : 1 / (10 * Real.sqrt 3) = (1 / Real.sqrt 3) / 10 := by ring
    linarith only [hinv, hst6_exp2_gt, hη_hi]
  have hpos : 0 < 1 / (10 * Real.sqrt 3) := by positivity
  exact ⟨mem_4_7_2, h1_lt, by linarith only [h1_lt, hpos]⟩

/-- Under unnormalized coin scaling `lossScale = D = 1`, `ktShift = 0`, `η = 1 / √3`, `g = 4`,
and `α = 1 / 10` on `errataCoinRadius`, active expert `i = 2` at round `t = 7` observes coin
outcome strictly greater than `1 + 1 / (10 * √3) > 1`, outside `[-1, 1]`. -/
theorem errata_saocp_coin_gt_one :
    2 ∈ activeExperts 4 7 ∧
      1 + 1 / (10 * Real.sqrt 3) <
        saocpCoin (1 / 10) 1 (1 / Real.sqrt 3) 1 0 4 errataCoinRadius 7 2 ∧
      (1 : ℝ) < saocpCoin (1 / 10) 1 (1 / Real.sqrt 3) 1 0 4 errataCoinRadius 7 2 :=
  errata_coin_round7 rfl

/-- Piecewise-constant radius sequence in `[0, 1]` equal to `0` at `t = 2` and `1` otherwise. -/
noncomputable def errataWeightRadius (t : ℕ) : ℝ :=
  if t = 2 then 0 else 1

/-- Definitional expansion of `errataWeightRadius`. -/
theorem errataWeightRadius_def (t : ℕ) :
    errataWeightRadius t = if t = 2 then 0 else 1 := by
  rfl

/-- Every value of `errataWeightRadius` lies in the bounded radius interval `[0, 1]`. -/
theorem errataWeightRadius_mem_Icc (t : ℕ) : errataWeightRadius t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [errataWeightRadius_def]
  split_ifs <;> norm_num

private lemma errata_weight_round3 {st : ℕ → SAOCPState}
    (hst : st = saocpStep (1 / 20) 1 (1 / Real.sqrt 3) 1 0 4 errataWeightRadius) :
    (st 3).weight 3 = 323 / (180 * Real.sqrt 3) ∧ (1 : ℝ) < (st 3).weight 3 := by
  let η : ℝ := 1 / Real.sqrt 3
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_bnd := sqrt_three_bounds
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_lt1 : η < 1 := by dsimp only [η]; rw [div_lt_one hs3_pos]; linarith only [hs3_bnd.1]
  have hS1 : errataWeightRadius 1 = 1 := by rw [errataWeightRadius_def]; norm_num
  have hS2 : errataWeightRadius 2 = 0 := by rw [errataWeightRadius_def]; norm_num
  have hS3 : errataWeightRadius 3 = 1 := by rw [errataWeightRadius_def]; norm_num
  have hst0_pred : (st 0).pred = 0 := st_zero_pred hst
  have hst1_pred : (st 1).pred = 0 := st_one_pred hst
  have hst1_exp1 : (st 1).expertPred 1 = η := by
    rw [st_expertPred_new hst (by decide) 0]; dsimp only
    rw [hst0_pred, hS1, pinballGrad_of_lt (by norm_num : (0 : ℝ) < 1),
      show (-(1 - 1 / 20 : ℝ)) ^ 2 = (19 / 20 : ℝ) ^ 2 by ring,
      ite_eq_right (by norm_num : (19 / 20 : ℝ) ^ 2 ≠ 0),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 20)]
    dsimp only [η]; ring
  have hst1_sg1 : (st 1).sumG 1 = 0 := by
    rw [st_sumG_new hst (by decide) 0, hst0_pred, hst1_pred, sub_self, zero_div, max_self]
  have hst1_swg1 : (st 1).sumWG 1 = 0 := st_sumWG_new hst (by decide) 0
  have hst1_w1 : (st 1).weight 1 = 0 := by
    rw [st_weight_new hst (by decide) 0, cbceWeightUpdate_eq, hst1_sg1, hst1_swg1]; ring
  have hst2_pred : (st 2).pred = (8 / 9 : ℝ) * η := by
    rw [st_pred_round2_zero_weights hst hst1_w1 hst1_pred, hst1_exp1]
  have hst2_exp2 : (st 2).expertPred 2 = -η := by
    rw [st_expertPred_new hst (by decide) 1]; dsimp only
    rw [hst1_pred, hS2, pinballGrad_of_le (le_refl (0 : ℝ)),
      ite_eq_right (by norm_num : (1 / 20 : ℝ) ^ 2 ≠ 0),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    dsimp only [η]; ring
  have hst2_sg1 : (st 2).sumG 1 = 0 := by
    rw [st_sumG_old_nonpos hst mem_4_2_1 (by decide) hst1_w1.le, hst1_sg1, hst1_exp1, hst2_pred,
      hS2, pinballLoss_of_le (by linarith only [hη_pos] : (0 : ℝ) ≤ (8 / 9 : ℝ) * η),
      pinballLoss_of_le hη_pos.le,
      max_eq_right (by linarith only [hη_pos] :
        (1 / 20 * (8 / 9 * η - 0) - 1 / 20 * (η - 0)) / 1 ≤ 0),
      add_zero]
  have hst2_w1 : (st 2).weight 1 = 0 := by
    rw [st_weight_succ hst mem_4_2_1, cbceWeightUpdate_eq, hst2_sg1]; ring
  have hst2_sg2 : (st 2).sumG 2 = (2 / 45 : ℝ) * η := by
    rw [st_sumG_new hst (by decide) 1, hst1_pred, hst2_pred, hS2,
      pinballLoss_of_le (by linarith only [hη_pos] : (0 : ℝ) ≤ (8 / 9 : ℝ) * η),
      pinballLoss_self,
      max_eq_left (by linarith only [hη_pos] : (0 : ℝ) ≤ (1 / 20 * (8 / 9 * η - 0) - 0) / 1)]
    ring
  have hst2_swg2 : (st 2).sumWG 2 = 0 := st_sumWG_new hst (by decide) 1
  have hst2_w2 : (st 2).weight 2 = (2 / 45 : ℝ) * η := by
    rw [st_weight_new hst (by decide) 1, cbceWeightUpdate_eq, hst2_sg2, hst2_swg2]; norm_num
  have hst3_pred : (st 3).pred = -η := by
    have h := st_pred_unique_pos hst (t := 2) (i₀ := 2) (by decide) mem_4_3_2
      (by rw [ite_eq_right (by decide : (2 : ℕ) ≠ 3), hst2_w2]; linarith only [hη_pos])
      (fun j hj hne2 ↦ by
        rw [activeExperts_4_3] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · rw [ite_eq_right (by decide : (1 : ℕ) ≠ 3), hst2_w1]
        · exact False.elim (hne2 rfl)
        · rw [ite_eq_left rfl])
    rw [ite_eq_right (by decide : (2 : ℕ) ≠ 3), hst2_exp2] at h; exact h
  have hst3_sg3 : (st 3).sumG 3 = 323 / (180 * Real.sqrt 3) := by
    rw [st_sumG_new hst (by decide) 2, hst2_pred, hst3_pred, hS3,
      pinballLoss_of_lt (by linarith only [hη_pos] : -η < 1),
      pinballLoss_of_lt (by linarith only [hη_pos, hη_lt1] : (8 / 9 : ℝ) * η < 1),
      max_eq_left (by linarith only [hη_pos] :
        (0 : ℝ) ≤ ((1 - 1 / 20) * (1 - -η) - (1 - 1 / 20) * (1 - 8 / 9 * η)) / 1)]
    dsimp only [η]; ring
  have hst3_swg3 : (st 3).sumWG 3 = 0 := st_sumWG_new hst (by decide) 2
  have hw3 : (st 3).weight 3 = 323 / (180 * Real.sqrt 3) := by
    rw [st_weight_new hst (by decide) 2, cbceWeightUpdate_eq, hst3_sg3, hst3_swg3]; norm_num
  refine ⟨hw3, ?_⟩
  rw [hw3, lt_div_iff₀ (by positivity)]
  linarith only [hs3_bnd.2]

/-- Under unnormalized coin scaling `lossScale = D = 1`, `ktShift = 0`, `η = 1 / √3`, `g = 4`,
and `α = 1 / 20` on `errataWeightRadius`, active expert `i = 3` at round `t = 3` reaches betting
fraction `w_{3, 4} = 323 / (180 * √3) > 1`. -/
theorem errata_saocp_weight_gt_one :
    (saocpStep (1 / 20) 1 (1 / Real.sqrt 3) 1 0 4 errataWeightRadius 3).weight 3 =
        323 / (180 * Real.sqrt 3) ∧
      (1 : ℝ) < (saocpStep (1 / 20) 1 (1 / Real.sqrt 3) 1 0 4 errataWeightRadius 3).weight 3 :=
  errata_weight_round3 rfl

/-- For unit coin outcomes `1, 1, -1 ∈ [-1, 1]`, the unshifted denominator `t - i + 1`
(`ktShift = 0`) produces `w_{i, i + 1} = 1`, `w_{i, i + 2} = 2 > 1`, and reduces cumulative wealth
`1 + sumWG` to `0` after the `-1` coin. -/
theorem errata_cbce_kt_denominator_weight_gt_one (i : ℕ) :
    let w1 := cbceWeightUpdate 0 i i 1 0
    let w2 := cbceWeightUpdate 0 i (i + 1) (1 + 1) (0 + w1 * 1)
    w1 = 1 ∧ w2 = 2 ∧ (1 : ℝ) < w2 ∧ 1 + (0 + w1 * 1 + w2 * (-1)) = 0 := by
  dsimp only
  rw [cbceWeightUpdate_eq, cbceWeightUpdate_eq]
  have h1 : i - i + 1 + 0 = 1 := by omega
  have h2 : i + 1 - i + 1 + 0 = 2 := by omega
  rw [h1, h2]
  norm_num

end Counterexample1

end

end Papers.arxiv_2302_07869
