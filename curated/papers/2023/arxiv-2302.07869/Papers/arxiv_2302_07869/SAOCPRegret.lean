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
public import Papers.arxiv_2302_07869.SFOGD
public import Papers.arxiv_2302_07869.CoinBetting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Strongly Adaptive Regret for SAOCP (`arXiv:2302.07869v1`, Section 3.1 & Appendix B.1)

Formalizes the coin-betting invariants and strongly adaptive regret guarantee of the normalized
SAOCP algorithm (`saocpNormPred`, with `η = D / √3`, `lossScale = (1 + 1 / √3) * D`, `ktShift = 1`,
`g ≥ 1`) from Section 3.1 and Appendix B.1 (`theory.tex`, `proofs.tex`):

1. **Bounded iterates and KT coin-betting invariants**:
   - `saocpPred_mem_Icc`: every SAOCP prediction and active expert iterate stays in
     `[-(D / √3), D + D / √3]` when `S_t ∈ [0, D]`.
   - `saocpCoin_mem_Icc`: normalized coin outcomes lie in `[-1, 1]`.
   - Exact correspondence between each active expert's weight/wealth trajectory and `ktBet` /
     `ktWealth` (`CoinBetting.lean`), prior-weighted wealth conservation (`Jun et al. 2017,
     Lemma 1`), `∑_{i=1}^T cbcePrior i ≤ 2`, and the prefix meta-vs-expert loss bound.
2. **Strongly adaptive regret (`prop:saregret`, `eq:cbce_saregret`, `proofs.tex:11-16`)**:
   - `prop_saregret_norm`: `stronglyAdaptiveRegret α S (saocpNormPred α D g S) T k ≤
     15 * D * √(k * (log T + 1))` for all `T ≥ 1` and `1 ≤ k ≤ T` (and `22` corollary).

Dynamic regret (`prop:cbce_dynamic_regret`) and coverage instantiation live in
`SAOCPDynamicRegret.lean`. All declarations live strictly in `namespace Papers.arxiv_2302_07869`.
-/

namespace Papers.arxiv_2302_07869

public section

open scoped BigOperators

/-! ### 1. SAOCP Step Unfolding, Expert Trajectory, and Bounded Iterates -/

section BoundedIterates

private lemma saocpPred_eq (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ) (t : ℕ) :
    saocpPred α D η lossScale ktShift g S t = (saocpStep α D η lossScale ktShift g S t).pred := rfl

private lemma saocpNormPred_eq (α D : ℝ) (g : ℕ) (S : ℕ → ℝ) (t : ℕ) :
    saocpNormPred α D g S t =
      saocpPred α D (D / Real.sqrt 3) ((1 + 1 / Real.sqrt 3) * D) 1 g S t := rfl

private lemma saocpExpertPredBefore_succ (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ)
    (t i : ℕ) :
    saocpExpertPredBefore α D η lossScale ktShift g S (t + 1) i =
      if i = t + 1 then saocpPred α D η lossScale ktShift g S t
      else (saocpStep α D η lossScale ktShift g S t).expertPred i := rfl

private lemma saocpWeightBefore_succ (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ)
    (t i : ℕ) :
    saocpWeightBefore α D η lossScale ktShift g S (t + 1) i =
      if i = t + 1 then 0 else (saocpStep α D η lossScale ktShift g S t).weight i := rfl

private lemma saocpCoin_eq (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ) (t i : ℕ) :
    saocpCoin α D η lossScale ktShift g S t i =
      let w := saocpWeightBefore α D η lossScale ktShift g S t i
      let diff := (pinballLoss α (S t) (saocpPred α D η lossScale ktShift g S t) -
        pinballLoss α (S t) (saocpExpertPredBefore α D η lossScale ktShift g S t i)) / lossScale
      if 0 < w then diff else max diff 0 := rfl

private lemma cbcePrior_eq (i : ℕ) :
    cbcePrior i = if i = 0 then 0 else ((i : ℝ) ^ 2 * (1 + (Nat.log 2 i : ℝ)))⁻¹ := rfl

private lemma cbceProbFromWeights_eq (g t : ℕ) (w : ℕ → ℝ) (i : ℕ) :
    cbceProbFromWeights g t w i =
      if i ∈ activeExperts g t then
        let active := activeExperts g t
        let unnorm := fun j ↦ cbcePrior j * max (w j) 0
        let Zhat := ∑ j ∈ active, unnorm j
        if 0 < Zhat then unnorm i / Zhat else cbcePrior i / (∑ j ∈ active, cbcePrior j)
      else 0 := rfl

private lemma saocpProb_succ (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ) (t i : ℕ) :
    saocpProb α D η lossScale ktShift g S (t + 1) i =
      cbceProbFromWeights g (t + 1)
        (saocpWeightBefore α D η lossScale ktShift g S (t + 1)) i := rfl

private lemma saocpStep_expert_succ (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ)
    {t i : ℕ} (hi : i ∈ activeExperts g (t + 1)) :
    let sBefore := saocpExpertPredBefore α D η lossScale ktShift g S (t + 1) i
    let gsqBefore := if i = t + 1 then 0
      else (saocpStep α D η lossScale ktShift g S t).expertGradSq i
    let grad := pinballGrad α (S (t + 1)) sBefore
    let gsqNew := gsqBefore + grad ^ 2
    (saocpStep α D η lossScale ktShift g S (t + 1)).expertPred i =
      (if gsqNew = 0 then sBefore else sBefore - η * grad / Real.sqrt gsqNew) ∧
    (saocpStep α D η lossScale ktShift g S (t + 1)).expertGradSq i = gsqNew := by
  have h1 : (saocpStep α D η lossScale ktShift g S (t + 1)).expertPred i =
      if i ∈ activeExperts g (t + 1) then
        let sBefore := saocpExpertPredBefore α D η lossScale ktShift g S (t + 1) i
        let gsqBefore := if i = t + 1 then 0
          else (saocpStep α D η lossScale ktShift g S t).expertGradSq i
        let grad := pinballGrad α (S (t + 1)) sBefore
        let gsqNew := gsqBefore + grad ^ 2
        if gsqNew = 0 then sBefore else sBefore - η * grad / Real.sqrt gsqNew
      else saocpExpertPredBefore α D η lossScale ktShift g S (t + 1) i := rfl
  have h2 : (saocpStep α D η lossScale ktShift g S (t + 1)).expertGradSq i =
      if i ∈ activeExperts g (t + 1) then
        (if i = t + 1 then 0 else (saocpStep α D η lossScale ktShift g S t).expertGradSq i) +
          (pinballGrad α (S (t + 1))
            (saocpExpertPredBefore α D η lossScale ktShift g S (t + 1) i)) ^ 2
      else if i = t + 1 then 0
        else (saocpStep α D η lossScale ktShift g S t).expertGradSq i := rfl
  rw [h1, h2, ite_eq_left hi, ite_eq_left hi]; exact ⟨rfl, rfl⟩

private lemma saocpStep_coin_succ (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ)
    {t i : ℕ} (hi : i ∈ activeExperts g (t + 1)) :
    let sumGBefore := if i = t + 1 then 0 else (saocpStep α D η lossScale ktShift g S t).sumG i
    let sumWGBefore := if i = t + 1 then 0 else (saocpStep α D η lossScale ktShift g S t).sumWG i
    let c := saocpCoin α D η lossScale ktShift g S (t + 1) i
    let wBefore := saocpWeightBefore α D η lossScale ktShift g S (t + 1) i
    (saocpStep α D η lossScale ktShift g S (t + 1)).sumG i = sumGBefore + c ∧
    (saocpStep α D η lossScale ktShift g S (t + 1)).sumWG i = sumWGBefore + wBefore * c ∧
    (saocpStep α D η lossScale ktShift g S (t + 1)).weight i =
      cbceWeightUpdate ktShift i (t + 1) (sumGBefore + c) (sumWGBefore + wBefore * c) := by
  have hG : (saocpStep α D η lossScale ktShift g S (t + 1)).sumG i =
      if i ∈ activeExperts g (t + 1) then
        (if i = t + 1 then 0 else (saocpStep α D η lossScale ktShift g S t).sumG i) +
          saocpCoin α D η lossScale ktShift g S (t + 1) i
      else if i = t + 1 then 0 else (saocpStep α D η lossScale ktShift g S t).sumG i := rfl
  have hWG : (saocpStep α D η lossScale ktShift g S (t + 1)).sumWG i =
      if i ∈ activeExperts g (t + 1) then
        (if i = t + 1 then 0 else (saocpStep α D η lossScale ktShift g S t).sumWG i) +
          saocpWeightBefore α D η lossScale ktShift g S (t + 1) i *
            saocpCoin α D η lossScale ktShift g S (t + 1) i
      else if i = t + 1 then 0 else (saocpStep α D η lossScale ktShift g S t).sumWG i := rfl
  have hW : (saocpStep α D η lossScale ktShift g S (t + 1)).weight i =
      if i ∈ activeExperts g (t + 1) then
        cbceWeightUpdate ktShift i (t + 1)
          ((saocpStep α D η lossScale ktShift g S (t + 1)).sumG i)
          ((saocpStep α D η lossScale ktShift g S (t + 1)).sumWG i)
      else saocpWeightBefore α D η lossScale ktShift g S (t + 1) i := rfl
  rw [hW, ite_eq_left hi, hG, hWG, ite_eq_left hi, ite_eq_left hi]
  exact ⟨rfl, rfl, rfl⟩

private lemma mem_activeExperts_of_le {g i t₁ t₂ : ℕ} (hi : i ≤ t₁) (h12 : t₁ ≤ t₂)
    (hact : i ∈ activeExperts g t₂) : i ∈ activeExperts g t₁ := by
  have hm := mem_activeExperts_iff.mp hact
  exact mem_activeExperts_iff.mpr ⟨hm.1, hi, by omega⟩

private lemma Icc_eq_map_range (i m : ℕ) (hm : 1 ≤ m) :
    Finset.Icc i (i + m - 1) = (Finset.range m).map ⟨(i + ·), add_right_injective i⟩ := by
  ext t
  simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨t - i, by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega⟩

/-- While expert `i` stays active through round `i + m`, its prediction before round `i + m`
matches `sfogdPredRel` initialized at `saocpPred ... (i - 1)`, and its after-round state tracks
`sfogdPredRel` and `sfogdGradSqRel` at step `m + 1`. -/
theorem saocpExpertPredBefore_eq_sfogdPredRel (α D η lossScale : ℝ) (ktShift g : ℕ)
    (S : ℕ → ℝ) {i m : ℕ} (hact : i ∈ activeExperts g (i + m)) :
    let sInit := saocpPred α D η lossScale ktShift g S (i - 1)
    saocpExpertPredBefore α D η lossScale ktShift g S (i + m) i =
      sfogdPredRel α η sInit S i m ∧
    (saocpStep α D η lossScale ktShift g S (i + m)).expertPred i =
      sfogdPredRel α η sInit S i (m + 1) ∧
    (saocpStep α D η lossScale ktShift g S (i + m)).expertGradSq i =
      sfogdGradSqRel α η sInit S i (m + 1) := by
  have hi1 : 1 ≤ i := (mem_activeExperts_iff.mp hact).1
  induction m with
  | zero =>
    have hact0 : i ∈ activeExperts g ((i - 1) + 1) := by rwa [show (i - 1) + 1 = i by omega]
    have hstep := saocpStep_expert_succ α D η lossScale ktShift g S hact0
    have hbef : saocpExpertPredBefore α D η lossScale ktShift g S i i =
        saocpPred α D η lossScale ktShift g S (i - 1) := by
      have hsub := saocpExpertPredBefore_succ α D η lossScale ktShift g S (i - 1) i
      rw [show (i - 1) + 1 = i by omega] at hsub; simpa using hsub
    simp only [Nat.add_zero, sfogdPredRel_zero]
    refine ⟨hbef, ?_, ?_⟩
    · have h1 := hstep.1
      rw [show (i - 1) + 1 = i by omega] at h1
      rw [h1, hbef, sfogdPredRel_succ, sfogdGradSqRel_succ]; simp
    · have h2 := hstep.2
      rw [show (i - 1) + 1 = i by omega] at h2
      rw [h2, hbef, sfogdGradSqRel_succ]; simp
  | succ k ih =>
    have hact_k : i ∈ activeExperts g (i + k) :=
      mem_activeExperts_of_le (by omega) (by omega) hact
    obtain ⟨_, hpred_k, hgsq_k⟩ := ih hact_k
    have hact_s : i ∈ activeExperts g ((i + k) + 1) := by
      rwa [show (i + k) + 1 = i + (k + 1) by omega]
    have hne : i ≠ (i + k) + 1 := by omega
    have hbef : saocpExpertPredBefore α D η lossScale ktShift g S (i + (k + 1)) i =
        sfogdPredRel α η (saocpPred α D η lossScale ktShift g S (i - 1)) S i (k + 1) := by
      rw [show i + (k + 1) = (i + k) + 1 by omega, saocpExpertPredBefore_succ, ite_eq_right hne,
        hpred_k]
    have hstep := saocpStep_expert_succ α D η lossScale ktShift g S hact_s
    refine ⟨hbef, ?_, ?_⟩
    · have h1 := hstep.1
      rw [show (i + k) + 1 = i + (k + 1) by omega] at h1
      rw [h1, hbef, ite_eq_right (by omega : i ≠ i + (k + 1)), hgsq_k]
      rw [sfogdPredRel_succ α η _ S i (k + 1), sfogdGradSqRel_succ α η _ S i (k + 1)]
    · have h2 := hstep.2
      rw [show (i + k) + 1 = i + (k + 1) by omega] at h2
      rw [h2, hbef, ite_eq_right (by omega : i ≠ i + (k + 1)), hgsq_k]
      rw [sfogdGradSqRel_succ α η _ S i (k + 1)]

private lemma convex_sum_mem_Icc {ι : Type*} (s : Finset ι) {p x : ι → ℝ} {a b : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    (hx : ∀ i ∈ s, x i ∈ Set.Icc a b) :
    ∑ i ∈ s, p i * x i ∈ Set.Icc a b := by
  constructor
  · calc a = (∑ i ∈ s, p i) * a := by rw [hsum, one_mul]
      _ = ∑ i ∈ s, p i * a := Finset.sum_mul s p a
      _ ≤ ∑ i ∈ s, p i * x i := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (hx i hi).1 (hp i hi)
  · calc ∑ i ∈ s, p i * x i ≤ ∑ i ∈ s, p i * b := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (hx i hi).2 (hp i hi)
      _ = (∑ i ∈ s, p i) * b := (Finset.sum_mul s p b).symm
      _ = b := by rw [hsum, one_mul]

/-- **Bounded SAOCP iterates**: for `α ∈ [0, 1]`, `D ≥ 0`, `η > 0`, `g ≥ 1`, and `S t ∈ [0, D]`
for `1 ≤ t ≤ T`, every prediction `saocpPred ... t` (`0 ≤ t ≤ T`) lies in `[-η, D + η]`. -/
theorem saocpPred_mem_Icc_general {α D η lossScale : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hD : 0 ≤ D) (hη : 0 < η) {ktShift g : ℕ} (hg : 1 ≤ g) {S : ℕ → ℝ} {T : ℕ}
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D) :
    ∀ t ≤ T, saocpPred α D η lossScale ktShift g S t ∈ Set.Icc (-η) (D + η) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro htT
    rcases t with _ | _ | k
    · simp only [saocpPred_zero, Set.mem_Icc]; constructor <;> linarith
    · rw [show (0 : ℕ) + 1 = 1 from rfl, saocpPred_one]; constructor <;> linarith
    · rw [saocpPred_succ (by omega : 1 ≤ k + 1)]
      refine convex_sum_mem_Icc (activeExperts g (k + 2))
        (fun i _ ↦ saocpProb_nonneg _ _ _ _ _ _ _ _ _)
        (sum_saocpProb_active hg (by omega)) (fun i hi ↦ ?_)
      have hm := mem_activeExperts_iff.mp hi
      have hrew : k + 2 = i + (k + 2 - i) := by omega
      have hact' : i ∈ activeExperts g (i + (k + 2 - i)) := hrew ▸ hi
      rw [hrew, (saocpExpertPredBefore_eq_sfogdPredRel α D η lossScale ktShift g S hact').1]
      refine sfogdPredRel_mem_Icc hα0 hα1 hη (fun j hj ↦ hS (i + j) ?_) ?_
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · exact ih (i - 1) (by omega) (by omega)

/-- **Bounded iterates for `saocpNormPred`**: `saocpNormPred α D g S t ∈ [-(D/√3), D + D/√3]`
for `1 ≤ t ≤ T` whenever `α ∈ [0, 1]`, `0 < D`, `1 ≤ g`, and `S t ∈ [0, D]` on `[1, T]`. -/
theorem saocpPred_mem_Icc {α D : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hD : 0 < D)
    {g : ℕ} (hg : 1 ≤ g) {S : ℕ → ℝ} {T : ℕ}
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    saocpNormPred α D g S t ∈ Set.Icc (-(D / Real.sqrt 3)) (D + D / Real.sqrt 3) := by
  have hη : 0 < D / Real.sqrt 3 := div_pos hD (Real.sqrt_pos.mpr (by norm_num))
  rw [saocpNormPred_eq]
  exact saocpPred_mem_Icc_general hα0 hα1 hD.le hη hg hS t (Finset.mem_Icc.mp ht).2

/-- Every active expert prediction before round `t ∈ [1, T]` also stays in `[-η, D + η]`. -/
theorem saocpExpertPredBefore_mem_Icc {α D η lossScale : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hD : 0 ≤ D) (hη : 0 < η) {ktShift g : ℕ} (hg : 1 ≤ g) {S : ℕ → ℝ} {T : ℕ}
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D) {t i : ℕ}
    (ht : t ∈ Finset.Icc 1 T) (hi : i ∈ activeExperts g t) :
    saocpExpertPredBefore α D η lossScale ktShift g S t i ∈ Set.Icc (-η) (D + η) := by
  have hm := mem_activeExperts_iff.mp hi
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  have hrew : t = i + (t - i) := by omega
  have hact' : i ∈ activeExperts g (i + (t - i)) := hrew ▸ hi
  rw [hrew, (saocpExpertPredBefore_eq_sfogdPredRel α D η lossScale ktShift g S hact').1]
  refine sfogdPredRel_mem_Icc hα0 hα1 hη (fun j hj ↦ hS (i + j) ?_) ?_
  · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · exact saocpPred_mem_Icc_general hα0 hα1 hD hη hg hS (i - 1) (by omega)

/-- **Coin range invariant (`saocpCoin_mem_Icc`)**: with `η = D / √3` and
`lossScale = (1 + 1 / √3) * D`, every active coin `g_{i, t}` lies in `[-1, 1]`. -/
theorem saocpCoin_mem_Icc {α D : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hD : 0 < D)
    {g : ℕ} (hg : 1 ≤ g) {S : ℕ → ℝ} {T : ℕ}
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D) {t i : ℕ}
    (ht : t ∈ Finset.Icc 1 T) (hi : i ∈ activeExperts g t) :
    saocpCoin α D (D / Real.sqrt 3) ((1 + 1 / Real.sqrt 3) * D) 1 g S t i ∈
      Set.Icc (-1 : ℝ) 1 := by
  set η : ℝ := D / Real.sqrt 3
  set B : ℝ := (1 + 1 / Real.sqrt 3) * D
  have hη : 0 < η := div_pos hD (Real.sqrt_pos.mpr (by norm_num))
  have hB : 0 < B := by positivity
  have hBeq : D + η = B := by dsimp [η, B]; ring
  have hSt := hS t ht
  have hmeta := saocpPred_mem_Icc_general (lossScale := B) (ktShift := 1)
    hα0 hα1 hD.le hη hg hS t (Finset.mem_Icc.mp ht).2
  have hexp := saocpExpertPredBefore_mem_Icc (lossScale := B) (ktShift := 1)
    hα0 hα1 hD.le hη hg hS ht hi
  have hS_B : S t ∈ Set.Icc 0 B := ⟨hSt.1, by linarith [hSt.2, hη]⟩
  have hloss_meta : pinballLoss α (S t) (saocpPred α D η B 1 g S t) ≤ B :=
    pinballLoss_le_of_bounds hα0 hα1 hS_B
      (abs_le.mpr ⟨by linarith [hmeta.1, hSt.2, hBeq], by linarith [hmeta.2, hSt.1, hBeq]⟩)
  have hloss_exp : pinballLoss α (S t) (saocpExpertPredBefore α D η B 1 g S t i) ≤ B :=
    pinballLoss_le_of_bounds hα0 hα1 hS_B
      (abs_le.mpr ⟨by linarith [hexp.1, hSt.2, hBeq], by linarith [hexp.2, hSt.1, hBeq]⟩)
  have hnn_meta := pinballLoss_nonneg hα0 hα1 (S t) (saocpPred α D η B 1 g S t)
  have hnn_exp := pinballLoss_nonneg hα0 hα1 (S t) (saocpExpertPredBefore α D η B 1 g S t i)
  have hdiff_lo : -1 ≤ (pinballLoss α (S t) (saocpPred α D η B 1 g S t) -
      pinballLoss α (S t) (saocpExpertPredBefore α D η B 1 g S t i)) / B := by
    rw [le_div_iff₀ hB]; linarith
  have hdiff_hi : (pinballLoss α (S t) (saocpPred α D η B 1 g S t) -
      pinballLoss α (S t) (saocpExpertPredBefore α D η B 1 g S t i)) / B ≤ 1 := by
    rw [div_le_iff₀ hB]; linarith
  rw [saocpCoin_eq]; dsimp only
  split_ifs
  · exact ⟨hdiff_lo, hdiff_hi⟩
  · exact ⟨by linarith [le_max_right ((pinballLoss α (S t) (saocpPred α D η B 1 g S t) -
      pinballLoss α (S t) (saocpExpertPredBefore α D η B 1 g S t i)) / B) 0],
      max_le hdiff_hi zero_le_one⟩

end BoundedIterates

/-! ### 2. KT Wealth Correspondence and Prior-Weighted Wealth Conservation -/

section KTWealthConservation

/-- Shifted coin sequence observed by expert `i` starting at round `i`: `j ↦ g_{i, i + j}`. -/
noncomputable def saocpExpertCoin (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ)
    (i j : ℕ) : ℝ :=
  saocpCoin α D η lossScale ktShift g S (i + j) i

theorem saocpExpertCoin_def (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ) (i j : ℕ) :
    saocpExpertCoin α D η lossScale ktShift g S i j =
      saocpCoin α D η lossScale ktShift g S (i + j) i := by rfl

/-- Wealth of expert `i` after completing round `t` (equal to `1 + sumWG i`). -/
noncomputable def saocpExpertWealthAfter (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ)
    (t i : ℕ) : ℝ :=
  1 + (saocpStep α D η lossScale ktShift g S t).sumWG i

theorem saocpExpertWealthAfter_def (α D η lossScale : ℝ) (ktShift g : ℕ) (S : ℕ → ℝ) (t i : ℕ) :
    saocpExpertWealthAfter α D η lossScale ktShift g S t i =
      1 + (saocpStep α D η lossScale ktShift g S t).sumWG i := by rfl

/-- Exact match between SAOCP (`ktShift = 1`) expert state `(w_{i, i+m}, sumG, sumWG)` and the
linear KT coin-betting recursion `(ktBet, ktSumG, ktWealth - 1)` on `saocpExpertCoin`. -/
theorem saocp_kt_correspondence (α D η lossScale : ℝ) (g : ℕ) (S : ℕ → ℝ) {i m : ℕ}
    (hact : i ∈ activeExperts g (i + m)) :
    let c := saocpExpertCoin α D η lossScale 1 g S i
    saocpWeightBefore α D η lossScale 1 g S (i + m) i = ktBet c m ∧
    (saocpStep α D η lossScale 1 g S (i + m)).sumG i = ktSumG c (m + 1) ∧
    (saocpStep α D η lossScale 1 g S (i + m)).sumWG i = ktWealth c (m + 1) - 1 ∧
    (saocpStep α D η lossScale 1 g S (i + m)).weight i = ktBet c (m + 1) := by
  have hi1 : 1 ≤ i := (mem_activeExperts_iff.mp hact).1
  let c := saocpExpertCoin α D η lossScale 1 g S i
  induction m with
  | zero =>
    have hact0 : i ∈ activeExperts g ((i - 1) + 1) := by rwa [show (i - 1) + 1 = i by omega]
    have hwb : saocpWeightBefore α D η lossScale 1 g S i i = 0 := by
      have h := saocpWeightBefore_succ α D η lossScale 1 g S (i - 1) i
      rw [show (i - 1) + 1 = i by omega] at h; simpa using h
    have hstep := saocpStep_coin_succ α D η lossScale 1 g S hact0
    rw [show (i - 1) + 1 = i by omega] at hstep
    simp only [↓reduceIte, zero_add, hwb, zero_mul] at hstep
    have hc0 : saocpCoin α D η lossScale 1 g S i i = c 0 := by simp [c, saocpExpertCoin_def]
    refine ⟨by simpa using hwb, ?_, ?_, ?_⟩
    · rw [Nat.add_zero, hstep.1, hc0, ktSumG_succ, ktSumG_zero, zero_add]
    · rw [Nat.add_zero, hstep.2.1, ktWealth_succ_eq_add, ktWealth_zero, ktBet_zero]; ring
    · rw [Nat.add_zero, hstep.2.2, hc0, ktBet_succ_eq_cbceWeightUpdate c i 0]
      simp [ktSumG_succ, ktSumG_zero, ktBet_zero]
  | succ k ih =>
    have hact_k : i ∈ activeExperts g (i + k) :=
      mem_activeExperts_of_le (by omega) (by omega) hact
    obtain ⟨_, hG_k, hWG_k, hW_k⟩ := ih hact_k
    have hact_s : i ∈ activeExperts g ((i + k) + 1) := by
      rwa [show (i + k) + 1 = i + (k + 1) by omega]
    have hne : i ≠ (i + k) + 1 := by omega
    have hwb : saocpWeightBefore α D η lossScale 1 g S (i + (k + 1)) i = ktBet c (k + 1) := by
      rw [show i + (k + 1) = (i + k) + 1 by omega, saocpWeightBefore_succ, ite_eq_right hne, hW_k]
    have hstep := saocpStep_coin_succ α D η lossScale 1 g S hact_s
    rw [show (i + k) + 1 = i + (k + 1) by omega] at hstep
    simp only [ite_eq_right (by omega : i ≠ i + (k + 1)), hG_k, hWG_k, hwb] at hstep
    have hck : saocpCoin α D η lossScale 1 g S (i + (k + 1)) i = c (k + 1) := rfl
    have hsum_wg_eq : ∑ j ∈ Finset.range (k + 2), ktBet c j * c j = ktWealth c (k + 2) - 1 := by
      rw [ktWealth_eq_one_add_sum]; ring
    have hwg_next : ktWealth c (k + 1) - 1 + ktBet c (k + 1) * c (k + 1) =
        ktWealth c (k + 2) - 1 := by
      rw [show k + 2 = (k + 1) + 1 by omega, ktWealth_succ_eq_add c (k + 1)]; ring
    refine ⟨hwb, ?_, ?_, ?_⟩
    · rw [hstep.1, hck, show ktSumG c (k + 1) + c (k + 1) = ktSumG c (k + 2) from
        (ktSumG_succ c (k + 1)).symm]
    · rw [hstep.2.1, hck]; exact hwg_next
    · rw [hstep.2.2, hck, show ktSumG c (k + 1) + c (k + 1) = ktSumG c (k + 2) from
        (ktSumG_succ c (k + 1)).symm, hwg_next, ← hsum_wg_eq,
        ktBet_succ_eq_cbceWeightUpdate c i (k + 1)]

private lemma pinballLoss_convex_comb_le {α S : ℝ} {ι : Type*} (s : Finset ι) {p x : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) :
    pinballLoss α S (∑ i ∈ s, p i * x i) ≤ ∑ i ∈ s, p i * pinballLoss α S (x i) := by
  have hsub : ∀ i ∈ s,
      p i * (pinballLoss α S (∑ j ∈ s, p j * x j) - pinballLoss α S (x i)) ≤
        p i * (pinballGrad α S (∑ j ∈ s, p j * x j) * ((∑ j ∈ s, p j * x j) - x i)) :=
    fun i hi ↦ mul_le_mul_of_nonneg_left (pinballLoss_sub_le_pinballGrad_mul α S _ _) (hp i hi)
  have hsum_le := Finset.sum_le_sum hsub
  have hlhs : ∑ i ∈ s, p i * (pinballLoss α S (∑ j ∈ s, p j * x j) - pinballLoss α S (x i)) =
      pinballLoss α S (∑ j ∈ s, p j * x j) - ∑ i ∈ s, p i * pinballLoss α S (x i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hrhs : ∑ i ∈ s, p i * (pinballGrad α S (∑ j ∈ s, p j * x j) *
      ((∑ j ∈ s, p j * x j) - x i)) = 0 := by
    calc ∑ i ∈ s, p i * (pinballGrad α S (∑ j ∈ s, p j * x j) *
          ((∑ j ∈ s, p j * x j) - x i))
        = pinballGrad α S (∑ j ∈ s, p j * x j) *
            ∑ i ∈ s, (p i * (∑ j ∈ s, p j * x j) - p i * x i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = pinballGrad α S (∑ j ∈ s, p j * x j) *
            ((∑ i ∈ s, p i) * (∑ j ∈ s, p j * x j) - ∑ i ∈ s, p i * x i) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = 0 := by rw [hsum, one_mul, sub_self, mul_zero]
  linarith

/-- One-round non-positivity of prior-weighted coin gains (`Jun et al. 2017, Lemma 1` core step):
`∑_{i ∈ Active(t)} π_i * w_{i, t} * g_{i, t} ≤ 0` for every round `t ≥ 1` and `lossScale > 0`. -/
private lemma sum_prior_mul_weight_mul_coin_le_zero {α D η lossScale : ℝ}
    (hL : 0 < lossScale) {ktShift g : ℕ} (hg : 1 ≤ g) (S : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ∑ i ∈ activeExperts g t,
      cbcePrior i * saocpWeightBefore α D η lossScale ktShift g S t i *
        saocpCoin α D η lossScale ktShift g S t i ≤ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rcases k with _ | k
  · have hact1 : activeExperts g 1 = {1} := by
      ext i; simp only [mem_activeExperts_iff, Finset.mem_singleton]
      constructor
      · intro ⟨h1, h2, _⟩; omega
      · rintro rfl; exact ⟨le_rfl, le_rfl, Nat.lt_add_of_pos_right (lifetime_pos hg le_rfl)⟩
    have hw1 : saocpWeightBefore α D η lossScale ktShift g S 1 1 = 0 := by
      simpa using saocpWeightBefore_succ α D η lossScale ktShift g S 0 1
    rw [hact1, Finset.sum_singleton, hw1, mul_zero, zero_mul]
  · set act := activeExperts g (k + 2)
    set w := saocpWeightBefore α D η lossScale ktShift g S (k + 2)
    set Z := ∑ j ∈ act, cbcePrior j * max (w j) 0
    have hterm_le : ∀ i ∈ act,
        cbcePrior i * w i * saocpCoin α D η lossScale ktShift g S (k + 2) i ≤
          cbcePrior i * max (w i) 0 *
            ((pinballLoss α (S (k + 2)) (saocpPred α D η lossScale ktShift g S (k + 2)) -
              pinballLoss α (S (k + 2))
                (saocpExpertPredBefore α D η lossScale ktShift g S (k + 2) i)) / lossScale) := by
      intro i _; rw [saocpCoin_eq]; dsimp only
      by_cases hw : 0 < w i
      · rw [ite_eq_left hw, max_eq_left hw.le]
      · rw [ite_eq_right hw, max_eq_right (not_lt.mp hw), mul_zero, zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (cbcePrior_nonneg i) (not_lt.mp hw))
          (le_max_right _ _)
    refine (Finset.sum_le_sum hterm_le).trans ?_
    by_cases hZ : 0 < Z
    · have hprob : ∀ i ∈ act,
          cbcePrior i * max (w i) 0 =
            Z * saocpProb α D η lossScale ktShift g S (k + 2) i := by
        intro i hi; rw [saocpProb_succ, cbceProbFromWeights_eq, ite_eq_left hi]; dsimp only
        change cbcePrior i * max (w i) 0 =
          Z * (if 0 < Z then cbcePrior i * max (w i) 0 / Z
            else cbcePrior i / ∑ j ∈ act, cbcePrior j)
        rw [ite_eq_left hZ, mul_div_cancel₀ _ hZ.ne']
      have hconv := pinballLoss_convex_comb_le (α := α) (S := S (k + 2)) act
        (fun i _ ↦ saocpProb_nonneg α D η lossScale ktShift g S (k + 2) i)
        (sum_saocpProb_active hg (by omega))
        (x := saocpExpertPredBefore α D η lossScale ktShift g S (k + 2))
      rw [← saocpPred_succ (by omega : 1 ≤ k + 1)] at hconv
      have hrew : ∑ i ∈ act, cbcePrior i * max (w i) 0 *
            ((pinballLoss α (S (k + 2)) (saocpPred α D η lossScale ktShift g S (k + 2)) -
              pinballLoss α (S (k + 2))
                (saocpExpertPredBefore α D η lossScale ktShift g S (k + 2) i)) / lossScale) =
          (Z / lossScale) * (pinballLoss α (S (k + 2))
              (saocpPred α D η lossScale ktShift g S (k + 2)) -
            ∑ i ∈ act, saocpProb α D η lossScale ktShift g S (k + 2) i *
              pinballLoss α (S (k + 2))
                (saocpExpertPredBefore α D η lossScale ktShift g S (k + 2) i)) := by
        calc ∑ i ∈ act, cbcePrior i * max (w i) 0 *
              ((pinballLoss α (S (k + 2)) (saocpPred α D η lossScale ktShift g S (k + 2)) -
                pinballLoss α (S (k + 2))
                  (saocpExpertPredBefore α D η lossScale ktShift g S (k + 2) i)) / lossScale)
            = ∑ i ∈ act, (Z / lossScale) *
                (saocpProb α D η lossScale ktShift g S (k + 2) i *
                  pinballLoss α (S (k + 2)) (saocpPred α D η lossScale ktShift g S (k + 2)) -
                saocpProb α D η lossScale ktShift g S (k + 2) i *
                  pinballLoss α (S (k + 2))
                    (saocpExpertPredBefore α D η lossScale ktShift g S (k + 2) i)) :=
              Finset.sum_congr rfl fun i hi ↦ by rw [hprob i hi]; ring
          _ = (Z / lossScale) * (∑ i ∈ act,
                saocpProb α D η lossScale ktShift g S (k + 2) i *
                  pinballLoss α (S (k + 2)) (saocpPred α D η lossScale ktShift g S (k + 2)) -
              ∑ i ∈ act, saocpProb α D η lossScale ktShift g S (k + 2) i *
                  pinballLoss α (S (k + 2))
                    (saocpExpertPredBefore α D η lossScale ktShift g S (k + 2) i)) := by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib]
          _ = _ := by rw [← Finset.sum_mul, sum_saocpProb_active hg (by omega), one_mul]
      rw [hrew]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hZ.le hL.le) (sub_nonpos.mpr hconv)
    · have hZ0 : Z = 0 := le_antisymm (not_lt.mp hZ)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (cbcePrior_nonneg j) (le_max_right _ _))
      have hall0 : ∀ i ∈ act, cbcePrior i * max (w i) 0 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ ↦ mul_nonneg (cbcePrior_nonneg j) (le_max_right _ _))).mp hZ0
      have hsum0 : ∑ i ∈ act, cbcePrior i * max (w i) 0 *
          ((pinballLoss α (S (k + 2)) (saocpPred α D η lossScale ktShift g S (k + 2)) -
            pinballLoss α (S (k + 2))
              (saocpExpertPredBefore α D η lossScale ktShift g S (k + 2) i)) / lossScale) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hall0 i hi, zero_mul]
      linarith

/-- One-step prior-weighted active wealth conservation (`Jun et al. 2017, Lemma 1`):
`∑_{i ∈ Active(t+1)} π_i * W_{i, t+1} ≤ ∑_{i ∈ Active(t)} π_i * W_{i, t} + π_{t+1}`
provided all coins on `[1, t]` lie in `[-1, 1]`. -/
theorem active_wealth_step_le {α D η lossScale : ℝ} (hL : 0 < lossScale) {g : ℕ} (hg : 1 ≤ g)
    {S : ℕ → ℝ} {t : ℕ}
    (hcoin : ∀ r ∈ Finset.Icc 1 t, ∀ i ∈ activeExperts g r,
      saocpCoin α D η lossScale 1 g S r i ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ i ∈ activeExperts g (t + 1),
      cbcePrior i * saocpExpertWealthAfter α D η lossScale 1 g S (t + 1) i ≤
    ∑ i ∈ activeExperts g t, cbcePrior i * saocpExpertWealthAfter α D η lossScale 1 g S t i +
      cbcePrior (t + 1) := by
  set actNext := activeExperts g (t + 1)
  set actPrev := activeExperts g t
  have hmem_self : t + 1 ∈ actNext := self_mem_activeExperts hg (by omega)
  have hsub_erase : actNext.erase (t + 1) ⊆ actPrev := by
    intro i hi
    have hne := (Finset.mem_erase.mp hi).1
    have hm := mem_activeExperts_iff.mp (Finset.mem_erase.mp hi).2
    exact mem_activeExperts_iff.mpr ⟨hm.1, by omega, by omega⟩
  have hwealth_nn : ∀ i ∈ actPrev, 0 ≤ saocpExpertWealthAfter α D η lossScale 1 g S t i := by
    intro i hi
    have hm := mem_activeExperts_iff.mp hi
    have hrew : t = i + (t - i) := by omega
    have hi_act : i ∈ activeExperts g (i + (t - i)) := hrew ▸ (hi : i ∈ activeExperts g t)
    have hkt := (saocp_kt_correspondence α D η lossScale g S hi_act).2.2.1
    rw [saocpExpertWealthAfter_def, hrew, hkt]
    have hpos : 0 < ktWealth (saocpExpertCoin α D η lossScale 1 g S i) (t - i + 1) :=
      ktWealth_pos fun j hj ↦ by
        rw [saocpExpertCoin_def]
        exact hcoin (i + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) i
          (mem_activeExperts_of_le (by omega) (by omega) hi)
    linarith
  have hsplit_next :
      ∑ i ∈ actNext, cbcePrior i * saocpExpertWealthAfter α D η lossScale 1 g S (t + 1) i =
      ∑ i ∈ actNext,
        (cbcePrior i * (if i = t + 1 then 1 else saocpExpertWealthAfter α D η lossScale 1 g S t i) +
          cbcePrior i * saocpWeightBefore α D η lossScale 1 g S (t + 1) i *
            saocpCoin α D η lossScale 1 g S (t + 1) i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hst := (saocpStep_coin_succ α D η lossScale 1 g S hi).2.1
    rw [saocpExpertWealthAfter_def, hst]
    by_cases heq : i = t + 1
    · simp only [heq, ↓reduceIte]; ring
    · simp only [heq, ↓reduceIte, saocpExpertWealthAfter_def]; ring
  rw [hsplit_next, Finset.sum_add_distrib]
  have hgain_le := sum_prior_mul_weight_mul_coin_le_zero (α := α) (D := D) (η := η) hL
    (ktShift := 1) hg S (by omega : 1 ≤ t + 1)
  have hfirst_eq :
      ∑ i ∈ actNext,
        cbcePrior i * (if i = t + 1 then 1 else saocpExpertWealthAfter α D η lossScale 1 g S t i) =
      cbcePrior (t + 1) +
        ∑ i ∈ actNext.erase (t + 1),
          cbcePrior i * saocpExpertWealthAfter α D η lossScale 1 g S t i := by
    rw [← Finset.add_sum_erase _ _ hmem_self, ite_eq_left rfl, mul_one]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_right (Finset.mem_erase.mp hi).1]
  have hsub_le :
      ∑ i ∈ actNext.erase (t + 1), cbcePrior i * saocpExpertWealthAfter α D η lossScale 1 g S t i ≤
      ∑ i ∈ actPrev, cbcePrior i * saocpExpertWealthAfter α D η lossScale 1 g S t i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_erase fun i hi _ ↦
      mul_nonneg (cbcePrior_nonneg i) (hwealth_nn i hi)
  linarith

/-- Cumulative prior-weighted active wealth bound:
`∑_{i ∈ Active(t)} π_i * W_{i, t} ≤ ∑_{r=1}^t π_r`. -/
theorem sum_active_wealth_le_sum_prior {α D η lossScale : ℝ} (hL : 0 < lossScale) {g : ℕ}
    (hg : 1 ≤ g) {S : ℕ → ℝ} {t : ℕ}
    (hcoin : ∀ r ∈ Finset.Icc 1 t, ∀ i ∈ activeExperts g r,
      saocpCoin α D η lossScale 1 g S r i ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ i ∈ activeExperts g t, cbcePrior i * saocpExpertWealthAfter α D η lossScale 1 g S t i ≤
      ∑ r ∈ Finset.Icc 1 t, cbcePrior r := by
  induction t with
  | zero =>
    have hact0 : activeExperts g 0 = ∅ := by
      ext i; simp only [mem_activeExperts_iff, Finset.notMem_empty, iff_false]; omega
    simp [hact0]
  | succ k ih =>
    have hcoin_k : ∀ r ∈ Finset.Icc 1 k, ∀ i ∈ activeExperts g r,
        saocpCoin α D η lossScale 1 g S r i ∈ Set.Icc (-1 : ℝ) 1 :=
      fun r hr ↦ hcoin r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
        (Finset.mem_Icc.mp hr).2.trans (Nat.le_succ k)⟩)
    have hstep := active_wealth_step_le hL hg hcoin_k
    have hih := ih hcoin_k
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    linarith

private lemma sum_inv_sq_le_two_sub_inv : ∀ T : ℕ, 1 ≤ T →
    ∑ i ∈ Finset.Icc 1 T, (1 : ℝ) / (i : ℝ) ^ 2 ≤ 2 - 1 / (T : ℝ) := by
  intro T hT
  induction T, hT using Nat.le_induction with
  | base => simp; norm_num
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have htel : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
      have hdiff : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
        field_simp [hk_pos.ne', hk1_pos.ne']; ring
      rw [hdiff]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos hk_pos hk1_pos) (by nlinarith)
    push_cast; linarith

/-- Prior mass bound `∑_{i=1}^T cbcePrior i ≤ 2` for every `T : ℕ`. -/
theorem sum_cbcePrior_le_two (T : ℕ) : ∑ i ∈ Finset.Icc 1 T, cbcePrior i ≤ 2 := by
  rcases eq_or_ne T 0 with rfl | hT0
  · simp
  · have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr hT0
    have hle_sq : ∀ i ∈ Finset.Icc 1 T, cbcePrior i ≤ (1 : ℝ) / (i : ℝ) ^ 2 := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [cbcePrior_eq, ite_eq_right (by omega : i ≠ 0), one_div]
      refine inv_anti₀ (by positivity) ?_
      have hlog : (1 : ℝ) ≤ 1 + (Nat.log 2 i : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 i)]
      nlinarith [sq_nonneg (i : ℝ)]
    have hinv_nn : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
    linarith [Finset.sum_le_sum hle_sq, sum_inv_sq_le_two_sub_inv T hT1]

/-- Individual active expert wealth upper bound `ktWealth c m ≤ 2 / cbcePrior i` for any active
prefix `[i, i + m - 1] ⊆ [1, T]` (`m ≥ 1`). -/
theorem ktWealth_le_two_div_cbcePrior {α D : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hD : 0 < D)
    {g : ℕ} (hg : 1 ≤ g) {S : ℕ → ℝ} {T i m : ℕ}
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D)
    (hm : 1 ≤ m) (hact : i ∈ activeExperts g (i + m - 1)) (hleT : i + m - 1 ≤ T) :
    ktWealth (saocpExpertCoin α D (D / Real.sqrt 3) ((1 + 1 / Real.sqrt 3) * D) 1 g S i) m ≤
      2 / cbcePrior i := by
  set η : ℝ := D / Real.sqrt 3
  set B : ℝ := (1 + 1 / Real.sqrt 3) * D
  have hB : 0 < B := by positivity
  set tEnd := i + m - 1
  have hrew : tEnd = i + (m - 1) := by omega
  have hcoin : ∀ r ∈ Finset.Icc 1 tEnd, ∀ j ∈ activeExperts g r,
      saocpCoin α D η B 1 g S r j ∈ Set.Icc (-1 : ℝ) 1 := fun r hr j hj ↦
    saocpCoin_mem_Icc hα0 hα1 hD hg hS
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans hleT⟩) hj
  have hsum_w := (sum_active_wealth_le_sum_prior hB hg hcoin).trans (sum_cbcePrior_le_two tEnd)
  have hall_nn : ∀ j ∈ activeExperts g tEnd,
      0 ≤ cbcePrior j * saocpExpertWealthAfter α D η B 1 g S tEnd j := by
    intro j hj
    have hjm := mem_activeExperts_iff.mp hj
    have hjr : tEnd = j + (tEnd - j) := by omega
    have hktj := (saocp_kt_correspondence α D η B g S (hjr ▸ hj)).2.2.1
    refine mul_nonneg (cbcePrior_nonneg j) ?_
    rw [saocpExpertWealthAfter_def, hjr, hktj]
    have hpos : 0 < ktWealth (saocpExpertCoin α D η B 1 g S j) (tEnd - j + 1) :=
      ktWealth_pos fun k hk ↦ by
        rw [saocpExpertCoin_def]
        exact hcoin (j + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) j
          (mem_activeExperts_of_le (by omega) (by omega) hj)
    linarith
  have hsingle : cbcePrior i * saocpExpertWealthAfter α D η B 1 g S tEnd i ≤ 2 :=
    (Finset.single_le_sum hall_nn hact).trans hsum_w
  have hkti := (saocp_kt_correspondence α D η B g S (hrew ▸ hact)).2.2.1
  have hw_eq : saocpExpertWealthAfter α D η B 1 g S tEnd i =
      ktWealth (saocpExpertCoin α D η B 1 g S i) m := by
    rw [saocpExpertWealthAfter_def, hrew, hkti, show m - 1 + 1 = m by omega]; ring
  rw [hw_eq] at hsingle
  have hpi : 0 < cbcePrior i := cbcePrior_pos (mem_activeExperts_iff.mp hact).1
  rw [le_div_iff₀ hpi]; linarith

/-- **Meta-vs-expert prefix regret bound**: on any active prefix `[i, i + m - 1] ⊆ [1, T]`
(`m ≥ 1`), the meta-algorithm's excess loss over expert `i` is bounded by
`(1 + 1 / √3) * D * √(2 * m * log (4 * π * m * (2 / cbcePrior i)))`. -/
theorem meta_vs_expert_prefix_le {α D : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hD : 0 < D)
    {g : ℕ} (hg : 1 ≤ g) {S : ℕ → ℝ} {T i m : ℕ}
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D)
    (hm : 1 ≤ m) (hact : i ∈ activeExperts g (i + m - 1)) (hleT : i + m - 1 ≤ T) :
    ∑ t ∈ Finset.Icc i (i + m - 1),
      (pinballLoss α (S t) (saocpNormPred α D g S t) -
        pinballLoss α (S t)
          (saocpExpertPredBefore α D (D / Real.sqrt 3) ((1 + 1 / Real.sqrt 3) * D) 1 g S t i)) ≤
      (1 + 1 / Real.sqrt 3) * D *
        Real.sqrt (2 * (m : ℝ) * Real.log (4 * Real.pi * (m : ℝ) * (2 / cbcePrior i))) := by
  set η : ℝ := D / Real.sqrt 3
  set B : ℝ := (1 + 1 / Real.sqrt 3) * D
  have hB : 0 < B := by positivity
  set c := saocpExpertCoin α D η B 1 g S i
  have hc_mem : ∀ j < m, c j ∈ Set.Icc (-1 : ℝ) 1 := fun j hj ↦
    saocpCoin_mem_Icc hα0 hα1 hD hg hS
      (Finset.mem_Icc.mpr ⟨by have := (mem_activeExperts_iff.mp hact).1; omega, by omega⟩)
      (mem_activeExperts_of_le (by omega) (by omega) hact)
  have hdiff_le_coin : ∀ j < m,
      (pinballLoss α (S (i + j)) (saocpNormPred α D g S (i + j)) -
        pinballLoss α (S (i + j)) (saocpExpertPredBefore α D η B 1 g S (i + j) i)) / B ≤ c j := by
    intro j _
    change _ ≤ saocpExpertCoin α D η B 1 g S i j
    rw [saocpExpertCoin_def, saocpCoin_eq, saocpNormPred_eq]; dsimp only
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  have hsum_le_B_kt :
      ∑ t ∈ Finset.Icc i (i + m - 1),
        (pinballLoss α (S t) (saocpNormPred α D g S t) -
          pinballLoss α (S t) (saocpExpertPredBefore α D η B 1 g S t i)) ≤
      B * ktSumG c m := by
    rw [Icc_eq_map_range i m hm, Finset.sum_map, ktSumG_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    simp only [Function.Embedding.coeFn_mk]
    have h1 := hdiff_le_coin j (Finset.mem_range.mp hj)
    rw [div_le_iff₀ hB] at h1; linarith
  have hkt := ktSumG_le_sqrt_log hc_mem
    (ktWealth_le_two_div_cbcePrior hα0 hα1 hD hg hS hm hact hleT)
  exact hsum_le_B_kt.trans (mul_le_mul_of_nonneg_left hkt hB.le)

end KTWealthConservation

/-! ### 3. Strongly Adaptive Regret (`prop:saregret`, `eq:cbce_saregret`, `proofs.tex:11-16`) -/

section StronglyAdaptiveRegret

private lemma natLog_add_one_le (i : ℕ) (hi : 1 ≤ i) :
    1 + (Nat.log 2 i : ℝ) ≤ (i : ℝ) := by
  have hpow : 2 ^ Nat.log 2 i ≤ i := Nat.pow_log_le_self 2 (by omega)
  have hlin : Nat.log 2 i + 1 ≤ 2 ^ Nat.log 2 i := by
    generalize Nat.log 2 i = n
    induction n with
    | zero => simp
    | succ k ih => have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ]; omega
  exact_mod_cast (by omega : 1 + Nat.log 2 i ≤ i)

/-- Numeric constant bound for the large-`T` (`T ≥ 55`) strongly adaptive regret regime. -/
private lemma sa_largeT_const_le {T : ℕ} (hT : 55 ≤ T) :
    Real.sqrt (4 + 2 * Real.sqrt 2) *
      ((1 + 1 / Real.sqrt 3) * Real.sqrt (2 * Real.log (8 * Real.pi * (T : ℝ) ^ 4)) +
        (Real.sqrt 3 + 1)) ≤
    15 * Real.sqrt (Real.log (T : ℝ) + 1) := by
  have h55 : (55 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have he1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he4_lt55 : Real.exp 4 < (55 : ℝ) := by
    rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
    have hlt := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
    linarith [show ((2.72 : ℝ) ^ 4) < 55 by norm_num]
  have hlogT_ge4 : (4 : ℝ) ≤ Real.log (T : ℝ) := by
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) (he4_lt55.le.trans h55)
  have h8pi_le_e4 : 8 * Real.pi ≤ Real.exp 4 := by
    have he1_gt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he4_gt : (2.71 : ℝ) ^ 4 < Real.exp 4 := by
      rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num : 4 ≠ 0)
    have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
    linarith [show 8 * (3.15 : ℝ) ≤ (2.71 : ℝ) ^ 4 by norm_num]
  have hlog_bound :
      2 * Real.log (8 * Real.pi * (T : ℝ) ^ 4) ≤ 8 * (Real.log (T : ℝ) + 1) := by
    have h1 := Real.log_le_log (by positivity : 0 < 8 * Real.pi * (T : ℝ) ^ 4)
      (mul_le_mul_of_nonneg_right h8pi_le_e4 (by positivity))
    rw [Real.log_mul (Real.exp_pos 4).ne' (by positivity), Real.log_exp, Real.log_pow] at h1
    push_cast at h1; linarith
  have hsqrt_log :
      Real.sqrt (2 * Real.log (8 * Real.pi * (T : ℝ) ^ 4)) ≤
        Real.sqrt 8 * Real.sqrt (Real.log (T : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hlog_bound
  have hsqrt_5 : Real.sqrt 5 ≤ Real.sqrt (Real.log (T : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have hs2_lt : Real.sqrt 2 < (1.415 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_gt : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_lt : Real.sqrt 3 < (1.733 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs5_gt : (2.236 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs8_lt : Real.sqrt 8 < (2.829 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hdyad_lt : Real.sqrt (4 + 2 * Real.sqrt 2) < (2.614 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hinv3_lt : 1 / Real.sqrt 3 < (0.5774 : ℝ) := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
  have h15_bound :
      Real.sqrt (4 + 2 * Real.sqrt 2) *
        ((1 + 1 / Real.sqrt 3) * Real.sqrt 8 + (Real.sqrt 3 + 1) / Real.sqrt 5) ≤ 15 := by
    have hdiv5 : (Real.sqrt 3 + 1) / Real.sqrt 5 < (2.733 : ℝ) / 2.236 :=
      (div_lt_div_of_pos_right (by linarith) (Real.sqrt_pos.mpr (by norm_num))).trans
        (div_lt_div_of_pos_left (by norm_num) (by norm_num) hs5_gt)
    have hprod : (1 + 1 / Real.sqrt 3) * Real.sqrt 8 < (1.5774 : ℝ) * 2.829 := by
      nlinarith [Real.sqrt_nonneg 8, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    have hinner : (1 + 1 / Real.sqrt 3) * Real.sqrt 8 + (Real.sqrt 3 + 1) / Real.sqrt 5 <
        (5.7 : ℝ) := by linarith
    have hinner_nn : 0 ≤ (1 + 1 / Real.sqrt 3) * Real.sqrt 8 +
        (Real.sqrt 3 + 1) / Real.sqrt 5 := by positivity
    nlinarith [Real.sqrt_nonneg (4 + 2 * Real.sqrt 2)]
  have hcomb :
      (1 + 1 / Real.sqrt 3) * Real.sqrt (2 * Real.log (8 * Real.pi * (T : ℝ) ^ 4)) +
        (Real.sqrt 3 + 1) ≤
      ((1 + 1 / Real.sqrt 3) * Real.sqrt 8 + (Real.sqrt 3 + 1) / Real.sqrt 5) *
        Real.sqrt (Real.log (T : ℝ) + 1) := by
    have hterm1 : (1 + 1 / Real.sqrt 3) * Real.sqrt (2 * Real.log (8 * Real.pi * (T : ℝ) ^ 4)) ≤
        (1 + 1 / Real.sqrt 3) * Real.sqrt 8 * Real.sqrt (Real.log (T : ℝ) + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_log (by positivity : (0 : ℝ) ≤ 1 + 1 / Real.sqrt 3)
      linarith
    have hterm2 : Real.sqrt 3 + 1 ≤
        ((Real.sqrt 3 + 1) / Real.sqrt 5) * Real.sqrt (Real.log (T : ℝ) + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      exact mul_le_mul_of_nonneg_left hsqrt_5 (by positivity)
    linarith
  calc Real.sqrt (4 + 2 * Real.sqrt 2) *
        ((1 + 1 / Real.sqrt 3) * Real.sqrt (2 * Real.log (8 * Real.pi * (T : ℝ) ^ 4)) +
          (Real.sqrt 3 + 1))
      ≤ Real.sqrt (4 + 2 * Real.sqrt 2) *
          (((1 + 1 / Real.sqrt 3) * Real.sqrt 8 + (Real.sqrt 3 + 1) / Real.sqrt 5) *
            Real.sqrt (Real.log (T : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hcomb (Real.sqrt_nonneg _)
    _ = (Real.sqrt (4 + 2 * Real.sqrt 2) *
          ((1 + 1 / Real.sqrt 3) * Real.sqrt 8 + (Real.sqrt 3 + 1) / Real.sqrt 5)) *
        Real.sqrt (Real.log (T : ℝ) + 1) := by ring
    _ ≤ 15 * Real.sqrt (Real.log (T : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right h15_bound (Real.sqrt_nonneg _)

/-- Per-interval regret bound for `saocpNormPred` on `[τ, τ + k - 1] ⊆ [1, T]` against any
comparator `sStar : ℝ`, matching `15 * D * √(k * (log T + 1))` for all `T ≥ 1`. -/
theorem intervalRegret_saocpNorm_le {α D : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hD : 0 < D)
    {g : ℕ} (hg : 1 ≤ g) {S : ℕ → ℝ} {T τ k : ℕ}
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D)
    (hτ : 1 ≤ τ) (hk : 1 ≤ k) (hend : τ + k - 1 ≤ T) (sStar : ℝ) :
    intervalRegret α S (saocpNormPred α D g S) τ k sStar ≤
      15 * D * Real.sqrt ((k : ℝ) * (Real.log (T : ℝ) + 1)) := by
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT_ge1
  set η : ℝ := D / Real.sqrt 3
  set B : ℝ := (1 + 1 / Real.sqrt 3) * D
  have hη : 0 < η := div_pos hD (Real.sqrt_pos.mpr (by norm_num))
  by_cases hT55 : T < 55
  · have hT_le : (T : ℝ) ≤ 54 := by exact_mod_cast (by omega : T ≤ 54)
    have hk_le_T : (k : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : k ≤ T)
    have hterm_le : ∀ t ∈ Finset.Icc τ (τ + k - 1),
        pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) sStar ≤ B := by
      intro t ht
      have ht_icc := Finset.mem_Icc.mp ht
      have htT : t ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hSt := hS t htT
      have hpred := saocpPred_mem_Icc hα0 hα1 hD hg hS htT
      have hBeq : D + η = B := by dsimp [η, B]; ring
      have hloss : pinballLoss α (S t) (saocpNormPred α D g S t) ≤ B :=
        pinballLoss_le_of_bounds hα0 hα1 ⟨hSt.1, by linarith [hSt.2, hη]⟩
          (abs_le.mpr ⟨by linarith [hpred.1, hSt.2, hBeq], by linarith [hpred.2, hSt.1, hBeq]⟩)
      linarith [pinballLoss_nonneg hα0 hα1 (S t) sStar]
    have hsum_le : intervalRegret α S (saocpNormPred α D g S) τ k sStar ≤ (k : ℝ) * B := by
      rw [intervalRegret_def]
      calc ∑ t ∈ Finset.Icc τ (τ + k - 1),
            (pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) sStar)
          ≤ ∑ _t ∈ Finset.Icc τ (τ + k - 1), B := Finset.sum_le_sum hterm_le
        _ = (k : ℝ) * B := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show τ + k - 1 + 1 - τ = k by omega]
    have hconst : (1 + 1 / Real.sqrt 3) * Real.sqrt (k : ℝ) ≤ 15 := by
      have hs3_gt : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hinv3 : 1 / Real.sqrt 3 < (0.578 : ℝ) := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
      have hsk_le : Real.sqrt (k : ℝ) ≤ (7.4 : ℝ) := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      nlinarith [Real.sqrt_nonneg (k : ℝ), Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    have hkB_eq : (k : ℝ) * B =
        ((1 + 1 / Real.sqrt 3) * Real.sqrt (k : ℝ)) * D * Real.sqrt (k : ℝ) := by
      calc (k : ℝ) * B = (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * ((1 + 1 / Real.sqrt 3) * D) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg k)]
        _ = ((1 + 1 / Real.sqrt 3) * Real.sqrt (k : ℝ)) * D * Real.sqrt (k : ℝ) := by ring
    have hsqrt_mono : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) * (Real.log (T : ℝ) + 1)) :=
      Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    calc intervalRegret α S (saocpNormPred α D g S) τ k sStar
        ≤ (k : ℝ) * B := hsum_le
      _ = ((1 + 1 / Real.sqrt 3) * Real.sqrt (k : ℝ)) * D * Real.sqrt (k : ℝ) := hkB_eq
      _ ≤ 15 * D * Real.sqrt (k : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hD.le) (Real.sqrt_nonneg _)
      _ ≤ 15 * D * Real.sqrt ((k : ℝ) * (Real.log (T : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsqrt_mono (by positivity)
  · have hT_ge55 : 55 ≤ T := Nat.le_of_not_lt hT55
    rw [intervalRegret_def, sum_Icc_eq_dyadicCover _ hτ hk]
    set L_log : ℝ := Real.sqrt (2 * Real.log (8 * Real.pi * (T : ℝ) ^ 4))
    set C_blk : ℝ := D * ((1 + 1 / Real.sqrt 3) * L_log + (Real.sqrt 3 + 1))
    have hblock_le : ∀ p ∈ dyadicCover τ k,
        ∑ t ∈ Finset.Icc p.1 p.2,
          (pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) sStar) ≤
        C_blk * Real.sqrt ((Finset.Icc p.1 p.2).card : ℝ) := by
      intro p hp
      have hb := mem_dyadicCover_bounds hτ hk hp
      set i := p.1
      set m := (Finset.Icc p.1 p.2).card
      have hm_eq : m = p.2 + 1 - p.1 := Nat.card_Icc p.1 p.2
      have hm1 : 1 ≤ m := by omega
      have hp2_eq : p.2 = i + m - 1 := by omega
      have hi1 : 1 ≤ i := by omega
      have hact_end : i ∈ activeExperts g (i + m - 1) := by
        rw [← hp2_eq]
        exact activeExperts_of_mem_dyadicCover hg hτ hk hp (Finset.mem_Icc.mpr ⟨hb.2.1, le_rfl⟩)
      have hdecomp :
          ∑ t ∈ Finset.Icc p.1 p.2,
            (pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) sStar) =
          (∑ t ∈ Finset.Icc i (i + m - 1),
            (pinballLoss α (S t) (saocpNormPred α D g S t) -
              pinballLoss α (S t) (saocpExpertPredBefore α D η B 1 g S t i))) +
          (∑ t ∈ Finset.Icc i (i + m - 1),
            (pinballLoss α (S t) (saocpExpertPredBefore α D η B 1 g S t i) -
              pinballLoss α (S t) sStar)) := by
        rw [← Finset.sum_add_distrib, ← hp2_eq]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hdecomp]
      have hmeta_raw := meta_vs_expert_prefix_le hα0 hα1 hD hg hS hm1 hact_end (by omega)
      have harg_le : 4 * Real.pi * (m : ℝ) * (2 / cbcePrior i) ≤ 8 * Real.pi * (T : ℝ) ^ 4 := by
        have hprior_inv : 1 / cbcePrior i = (i : ℝ) ^ 2 * (1 + (Nat.log 2 i : ℝ)) := by
          rw [cbcePrior_eq, ite_eq_right (by omega : i ≠ 0), one_div, inv_inv]
        rw [div_eq_mul_one_div, hprior_inv]
        have hm_le : (m : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : m ≤ T)
        have hi_le : (i : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : i ≤ T)
        have hi3 : (i : ℝ) ^ 2 * (1 + (Nat.log 2 i : ℝ)) ≤ (T : ℝ) ^ 3 :=
          ((mul_le_mul_of_nonneg_left (natLog_add_one_le i hi1) (sq_nonneg _)).trans_eq
            (by ring)).trans (pow_le_pow_left₀ (Nat.cast_nonneg i) hi_le 3)
        have hmt : (m : ℝ) * ((i : ℝ) ^ 2 * (1 + (Nat.log 2 i : ℝ))) ≤ (T : ℝ) ^ 4 :=
          (mul_le_mul hm_le hi3 (by positivity) (by positivity)).trans_eq (by ring)
        nlinarith [Real.pi_pos]
      have harg_pos : 0 < 4 * Real.pi * (m : ℝ) * (2 / cbcePrior i) :=
        mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by exact_mod_cast hm1))
          (div_pos two_pos (cbcePrior_pos hi1))
      have hmeta_le :
          ∑ t ∈ Finset.Icc i (i + m - 1),
            (pinballLoss α (S t) (saocpNormPred α D g S t) -
              pinballLoss α (S t) (saocpExpertPredBefore α D η B 1 g S t i)) ≤
          D * ((1 + 1 / Real.sqrt 3) * L_log) * Real.sqrt (m : ℝ) := by
        have hlog_le := Real.log_le_log harg_pos harg_le
        have hT4_ge1 : (1 : ℝ) ≤ 8 * Real.pi * (T : ℝ) ^ 4 := by
          nlinarith [one_le_pow₀ (n := 4) hT_ge1, Real.pi_gt_three]
        have hsqrt_le :
            Real.sqrt (2 * (m : ℝ) * Real.log (4 * Real.pi * (m : ℝ) * (2 / cbcePrior i))) ≤
            L_log * Real.sqrt (m : ℝ) := by
          dsimp [L_log]
          rw [← Real.sqrt_mul (mul_nonneg zero_le_two (Real.log_nonneg hT4_ge1))]
          exact Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
        calc ∑ t ∈ Finset.Icc i (i + m - 1),
              (pinballLoss α (S t) (saocpNormPred α D g S t) -
                pinballLoss α (S t) (saocpExpertPredBefore α D η B 1 g S t i))
            ≤ (1 + 1 / Real.sqrt 3) * D *
                Real.sqrt (2 * (m : ℝ) * Real.log (4 * Real.pi * (m : ℝ) * (2 / cbcePrior i))) :=
              hmeta_raw
          _ ≤ (1 + 1 / Real.sqrt 3) * D * (L_log * Real.sqrt (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
          _ = D * ((1 + 1 / Real.sqrt 3) * L_log) * Real.sqrt (m : ℝ) := by ring
      have hexp_sum_eq :
          ∑ t ∈ Finset.Icc i (i + m - 1),
            (pinballLoss α (S t) (saocpExpertPredBefore α D η B 1 g S t i) -
              pinballLoss α (S t) sStar) =
          ∑ j ∈ Finset.range m,
            (pinballLoss α (S (i + j))
              (sfogdPredRel α η (saocpPred α D η B 1 g S (i - 1)) S i j) -
              pinballLoss α (S (i + j)) sStar) := by
        rw [Icc_eq_map_range i m hm1, Finset.sum_map]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Function.Embedding.coeFn_mk]
        have hact_j : i ∈ activeExperts g (i + j) :=
          mem_activeExperts_of_le (by omega) (by have := Finset.mem_range.mp hj; omega) hact_end
        rw [(saocpExpertPredBefore_eq_sfogdPredRel α D η B 1 g S hact_j).1]
      have hS_rel : ∀ j < m, S (i + j) ∈ Set.Icc 0 D := fun j hj ↦
        hS (i + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hInit : saocpPred α D η B 1 g S (i - 1) ∈
          Set.Icc (-(D / Real.sqrt 3)) (D + D / Real.sqrt 3) :=
        saocpPred_mem_Icc_general hα0 hα1 hD.le hη hg hS (i - 1) (by omega)
      have hogd := prop_ogd_regret_rel hα0 hα1 hD hS_rel hInit sStar
      have hGsq_le : sfogdGradSqRel α η (saocpPred α D η B 1 g S (i - 1)) S i m ≤ (m : ℝ) := by
        rw [sfogdGradSqRel_eq_sum]
        calc ∑ j ∈ Finset.range m,
              (pinballGrad α (S (i + j))
                (sfogdPredRel α η (saocpPred α D η B 1 g S (i - 1)) S i j)) ^ 2
            ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              rw [← sq_abs]
              simpa only [one_pow] using
                pow_le_pow_left₀ (abs_nonneg _) (abs_pinballGrad_le_one hα0 hα1 _ _) 2
          _ = (m : ℝ) := by simp
      have hexp_le :
          ∑ t ∈ Finset.Icc i (i + m - 1),
            (pinballLoss α (S t) (saocpExpertPredBefore α D η B 1 g S t i) -
              pinballLoss α (S t) sStar) ≤
          (Real.sqrt 3 + 1) * D * Real.sqrt (m : ℝ) := by
        rw [hexp_sum_eq]
        exact hogd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hGsq_le) (by positivity))
      have halg : D * ((1 + 1 / Real.sqrt 3) * L_log) * Real.sqrt (m : ℝ) +
          (Real.sqrt 3 + 1) * D * Real.sqrt (m : ℝ) = C_blk * Real.sqrt (m : ℝ) := by
        dsimp [C_blk]; ring
      linarith
    have hlist_le : ∀ L : List (ℕ × ℕ),
        (∀ p ∈ L,
          ∑ t ∈ Finset.Icc p.1 p.2,
            (pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) sStar) ≤
          C_blk * Real.sqrt ((Finset.Icc p.1 p.2).card : ℝ)) →
        (L.map fun p ↦ ∑ t ∈ Finset.Icc p.1 p.2,
          (pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) sStar)).sum ≤
        C_blk * (L.map fun p ↦ Real.sqrt ((Finset.Icc p.1 p.2).card : ℝ)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons hd tl ih =>
        intro h
        simp only [List.map_cons, List.sum_cons, mul_add]
        exact add_le_add (h hd List.mem_cons_self)
          (ih fun p hp ↦ h p (List.mem_cons_of_mem hd hp))
    have hC_nn : 0 ≤ C_blk := by dsimp [C_blk, L_log]; positivity
    have hdyad := dyadicCover_sum_sqrt_card_le hτ hk
    have hconst := sa_largeT_const_le hT_ge55
    calc ((dyadicCover τ k).map fun p ↦ ∑ t ∈ Finset.Icc p.1 p.2,
            (pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) sStar)).sum
        ≤ C_blk * ((dyadicCover τ k).map fun p ↦
            Real.sqrt ((Finset.Icc p.1 p.2).card : ℝ)).sum := hlist_le _ hblock_le
      _ ≤ C_blk * (Real.sqrt (4 + 2 * Real.sqrt 2) * Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hdyad hC_nn
      _ = D * (Real.sqrt (4 + 2 * Real.sqrt 2) *
            ((1 + 1 / Real.sqrt 3) * L_log + (Real.sqrt 3 + 1))) * Real.sqrt (k : ℝ) := by
          dsimp [C_blk]; ring
      _ ≤ D * (15 * Real.sqrt (Real.log (T : ℝ) + 1)) * Real.sqrt (k : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hconst hD.le) (Real.sqrt_nonneg _)
      _ = 15 * D * Real.sqrt ((k : ℝ) * (Real.log (T : ℝ) + 1)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg k)]; ring

/-- **Proposition (`prop:saregret`, `eq:cbce_saregret`, `theory.tex:11-18`, `proofs.tex:11-16`)**:
For all `1 ≤ g`, `α ∈ [0, 1]`, `0 < D`, `1 ≤ k ≤ T`, and `S t ∈ [0, D]` on `[1, T]`,
normalized SAOCP (`saocpNormPred`) achieves the literal strongly adaptive regret bound
`SAReg(T, k) ≤ 15 * D * √(k * (log T + 1))` simultaneously for all `k ∈ [1, T]`. -/
theorem prop_saregret_norm {α D : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hD : 0 < D)
    {g : ℕ} (hg : 1 ≤ g) {S : ℕ → ℝ} {T k : ℕ}
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D) (hk1 : 1 ≤ k) (hkT : k ≤ T) :
    stronglyAdaptiveRegret α S (saocpNormPred α D g S) T k ≤
      15 * D * Real.sqrt ((k : ℝ) * (Real.log (T : ℝ) + 1)) := by
  rw [stronglyAdaptiveRegret_def, dite_eq_left (⟨hk1, hkT⟩ : 1 ≤ k ∧ k ≤ T)]
  refine Finset.sup'_le _ _ fun τ hτ ↦ ?_
  have hτm := Finset.mem_Icc.mp hτ
  exact ciSup_le fun sStar ↦
    intervalRegret_saocpNorm_le hα0 hα1 hD hg hS hτm.1 hk1 (by omega) sStar

/-- Companion form of `prop_saregret_norm` with constant `22` (corollary of the `15` bound). -/
theorem prop_saregret_norm_22 {α D : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hD : 0 < D)
    {g : ℕ} (hg : 1 ≤ g) {S : ℕ → ℝ} {T k : ℕ}
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D) (hk1 : 1 ≤ k) (hkT : k ≤ T) :
    stronglyAdaptiveRegret α S (saocpNormPred α D g S) T k ≤
      22 * D * Real.sqrt ((k : ℝ) * (Real.log (T : ℝ) + 1)) := by
  refine (prop_saregret_norm hα0 hα1 hD hg hS hk1 hkT).trans ?_
  have hnn : 0 ≤ D * Real.sqrt ((k : ℝ) * (Real.log (T : ℝ) + 1)) := by positivity
  nlinarith

end StronglyAdaptiveRegret

end

end Papers.arxiv_2302_07869
