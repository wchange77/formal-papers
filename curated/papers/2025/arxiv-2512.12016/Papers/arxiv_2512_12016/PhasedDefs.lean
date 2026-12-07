module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Kamiar Asgari, Michael
   J. Neely, "Bandit-Based Rate Adaptation for a Single-Server Queue", arXiv:2512.12016 (v2),
   https://arxiv.org/abs/2512.12016. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12016.Defs
import Mathlib.Tactic

/-!
# Phased Uniform-Mesh UCB Policy for Unknown Capacity Slack

This module defines the phase schedule `(T_l, d_l, T^sum_l, a(t), b, T̃_l)`, the intra-phase UCB
arm-selection and empirical-mean update subroutines, the resulting queue process `phasedQueue`,
and basic measurability and history-factorization APIs for Section II of Mevan Wijewardena,
Kamiar Asgari, and Michael J. Neely, *Bandit-Based Rate Adaptation for a Single-Server Queue*
(`arXiv:2512.12016v2`).

## Main declarations

* `Papers.«arxiv-2512.12016».phaseLength`: Phase duration `T_l = 2^(l + 2)`.
* `Papers.«arxiv-2512.12016».phaseMeshSize`: Discretization size `d_l = ⌈C T_l^(1/2 - δ)⌉`.
* `Papers.«arxiv-2512.12016».phaseTimeSum`: Cumulative pre-phase horizon `T^sum_l`.
* `Papers.«arxiv-2512.12016».slotPhase`: Phase index `a(t)` containing overall slot `t`.
* `Papers.«arxiv-2512.12016».stablePhase`: First stable phase `b = min {l ≥ 1 : d_l ≥ γ / ε}`.
* `Papers.«arxiv-2512.12016».phasedPullCount`: Arm pull count `N_{l,k}(u)` in phase `l`.
* `Papers.«arxiv-2512.12016».phasedEmpMean`: Empirical mean `μ̄_{l,k}(u)` in phase `l`.
* `Papers.«arxiv-2512.12016».phasedUCB`: Upper confidence bound `UCB_{l,k}(u)` in phase `l`.
* `Papers.«arxiv-2512.12016».phasedSelectedArm`: Chosen rate level `K_l(u)` in phase `l`.
* `Papers.«arxiv-2512.12016».phasedQueue`: Queue backlog `Q(t)` under the phased UCB policy.
* `Papers.«arxiv-2512.12016».phasedGoodEvent`: Concentration event `𝒢_l(u)` in phase `l`.

## Source correspondence

* Equations `\label{eqn:t_l}`–`\label{eq:ucb}` (`main.tex:213-263`) -> `phaseLength`,
  `rateLevels`, `phaseMeshSize`, `phaseTimeSum`, `slotPhase`, `phaseArmService`, `phaseArmMean`,
  `phasedPullCount`, `phasedEmpMean`, `phasedUCB`
* Algorithms `\label{algo:UCB_mesh}` and `\label{alg:Update}` (`main.tex:267-303`) ->
  `phasedSelectedArm`, `phasedRate`, `phasedQueue`
* Equations `\label{eqn:b_def}`, `\label{eqn:good_event}`, `\label{eqn:til_t}` (`main.tex:344-506`)
  -> `stablePhase`, `phasedGoodEvent`, `truncPhaseLen`
-/

public section

namespace Papers.arxiv_2512_12016

open MeasureTheory ProbabilityTheory Finset

/-- Duration `T_l = 2^(l + 2)` of phase `l`. -/
def phaseLength (l : ℕ) : ℕ := 2 ^ (l + 2)

@[simp]
lemma phaseLength_apply (l : ℕ) : phaseLength l = 2 ^ (l + 2) := by rfl

lemma phaseLength_pos (l : ℕ) : 0 < phaseLength l := by
  unfold phaseLength
  positivity

lemma phaseLength_ge_eight {l : ℕ} (hl : 1 ≤ l) : 8 ≤ phaseLength l := by
  unfold phaseLength
  have : 2 ^ 3 ≤ 2 ^ (l + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma phaseLength_mono {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) : phaseLength l₁ ≤ phaseLength l₂ :=
  Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right h 2)

/-- Number of discretized rate levels `d_l = ⌈C T_l^(1/2 - δ)⌉` in phase `l`. -/
noncomputable def phaseMeshSize (C δ : ℝ) (l : ℕ) : ℕ :=
  Nat.ceil (C * (phaseLength l : ℝ) ^ ((1 : ℝ) / 2 - δ))

lemma phaseMeshSize_def (C δ : ℝ) (l : ℕ) :
    phaseMeshSize C δ l = Nat.ceil (C * (phaseLength l : ℝ) ^ ((1 : ℝ) / 2 - δ)) := by rfl

lemma phaseMeshSize_pos {C : ℝ} (hC : 0 < C) (δ : ℝ) (l : ℕ) :
    1 ≤ phaseMeshSize C δ l := by
  unfold phaseMeshSize
  refine Nat.one_le_iff_ne_zero.mpr ?_
  rw [ne_eq, Nat.ceil_eq_zero, not_le]
  have hT : (0 : ℝ) < (phaseLength l : ℝ) := by exact_mod_cast phaseLength_pos l
  exact mul_pos hC (Real.rpow_pos_of_pos hT _)

lemma phaseMeshSize_mono {C δ : ℝ} (hC : 0 ≤ C) (hδ : δ ≤ 1 / 2) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    phaseMeshSize C δ l₁ ≤ phaseMeshSize C δ l₂ := by
  unfold phaseMeshSize
  refine Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ hC)
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast phaseLength_mono h) (by linarith)

/-- Set of discrete rate levels `𝒦_l = {1, ..., d_l}` used in phase `l`. -/
noncomputable def rateLevels (C δ : ℝ) (l : ℕ) : Finset ℕ :=
  Icc 1 (phaseMeshSize C δ l)

lemma rateLevels_def (C δ : ℝ) (l : ℕ) :
    rateLevels C δ l = Icc 1 (phaseMeshSize C δ l) := by rfl

/-- Cumulative number of time slots `T^sum_l = ∑_{i=1}^{l-1} T_i` preceding phase `l`. -/
def phaseTimeSum (l : ℕ) : ℕ :=
  ∑ i ∈ Icc 1 (l - 1), phaseLength i

lemma phaseTimeSum_def (l : ℕ) : phaseTimeSum l = ∑ i ∈ Icc 1 (l - 1), phaseLength i := by rfl

@[simp]
lemma phaseTimeSum_one : phaseTimeSum 1 = 0 := by
  simp [phaseTimeSum]

lemma phaseTimeSum_succ {l : ℕ} (hl : 1 ≤ l) :
    phaseTimeSum (l + 1) = phaseTimeSum l + phaseLength l := by
  unfold phaseTimeSum
  have heq : l + 1 - 1 = (l - 1) + 1 := by omega
  rw [heq, Finset.sum_Icc_succ_top (by omega)]
  have hl' : l - 1 + 1 = l := by omega
  rw [hl']

lemma phaseTimeSum_strictMono {l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁) (h : l₁ < l₂) :
    phaseTimeSum l₁ < phaseTimeSum l₂ := by
  induction l₂, h using Nat.le_induction with
  | base =>
    rw [phaseTimeSum_succ hl₁]
    have := phaseLength_pos l₁
    omega
  | succ k hk ih =>
    rw [phaseTimeSum_succ (by omega)]
    have := phaseLength_pos k
    omega

lemma phaseTimeSum_mono {l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁) (h : l₁ ≤ l₂) :
    phaseTimeSum l₁ ≤ phaseTimeSum l₂ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (phaseTimeSum_strictMono hl₁ hlt).le

private lemma exists_phaseTimeSum_ge (t : ℕ) : ∃ l, 1 ≤ l ∧ t ≤ phaseTimeSum l := by
  refine ⟨t + 1, by omega, ?_⟩
  induction t with
  | zero => simp
  | succ n ih =>
    rw [phaseTimeSum_succ (by omega)]
    have h8 : 8 ≤ phaseLength (n + 1) := phaseLength_ge_eight (by omega)
    omega

/-- Phase index `a(t) = min {l ≥ 1 : T^sum_l ≥ t} - 1` containing overall time slot `t`. -/
noncomputable def slotPhase (t : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_phaseTimeSum_ge t) - 1

lemma slotPhase_pos {t : ℕ} (ht : 1 ≤ t) : 1 ≤ slotPhase t := by
  classical
  unfold slotPhase
  have hspec := Nat.find_spec (exists_phaseTimeSum_ge t)
  by_contra hlt
  have hfind1 : Nat.find (exists_phaseTimeSum_ge t) = 1 := by omega
  have : t ≤ phaseTimeSum 1 := hfind1 ▸ hspec.2
  simp only [phaseTimeSum_one] at this
  omega

lemma phaseTimeSum_slotPhase_lt {t : ℕ} (ht : 1 ≤ t) :
    phaseTimeSum (slotPhase t) < t := by
  classical
  have hpos : 1 ≤ slotPhase t := slotPhase_pos ht
  have hlt : slotPhase t < Nat.find (exists_phaseTimeSum_ge t) := by
    unfold slotPhase
    have := (Nat.find_spec (exists_phaseTimeSum_ge t)).1
    omega
  have hnot := Nat.find_min (exists_phaseTimeSum_ge t) hlt
  push Not at hnot
  exact hnot hpos

lemma le_phaseTimeSum_slotPhase_succ {t : ℕ} (ht : 1 ≤ t) :
    t ≤ phaseTimeSum (slotPhase t + 1) := by
  classical
  have hspec := Nat.find_spec (exists_phaseTimeSum_ge t)
  have heq : slotPhase t + 1 = Nat.find (exists_phaseTimeSum_ge t) := by
    unfold slotPhase
    have hgt : 2 ≤ Nat.find (exists_phaseTimeSum_ge t) := by
      by_contra hc
      have h1 : Nat.find (exists_phaseTimeSum_ge t) = 1 := by omega
      have : t ≤ phaseTimeSum 1 := h1 ▸ hspec.2
      simp only [phaseTimeSum_one] at this
      omega
    omega
  exact heq ▸ hspec.2

lemma slotPhase_phaseTimeSum_add {l u : ℕ} (hl : 1 ≤ l) (hu1 : 1 ≤ u) (hu2 : u ≤ phaseLength l) :
    slotPhase (phaseTimeSum l + u) = l := by
  have ht : 1 ≤ phaseTimeSum l + u := by omega
  have h1 := phaseTimeSum_slotPhase_lt ht
  have h2 := le_phaseTimeSum_slotPhase_succ ht
  have ha_pos := slotPhase_pos ht
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : phaseTimeSum (slotPhase (phaseTimeSum l + u) + 1) ≤ phaseTimeSum l :=
      phaseTimeSum_mono (by omega) (by omega)
    omega
  · have hle : phaseTimeSum (l + 1) ≤ phaseTimeSum (slotPhase (phaseTimeSum l + u)) :=
      phaseTimeSum_mono (by omega) (by omega)
    rw [phaseTimeSum_succ hl] at hle
    omega

private lemma exists_phaseMeshSize_ge {C δ : ℝ} (γ ε : ℝ) (hC : 0 < C) (hδ : δ < 1 / 2) :
    ∃ l, 1 ≤ l ∧ γ / ε ≤ (phaseMeshSize C δ l : ℝ) := by
  by_cases hpos : γ / ε ≤ 0
  · exact ⟨1, le_rfl, hpos.trans (Nat.cast_nonneg _)⟩
  · push Not at hpos
    have hexp : 0 < (1 : ℝ) / 2 - δ := by linarith
    obtain ⟨M, hM⟩ := exists_nat_gt ((γ / ε / C) ^ (1 / ((1 : ℝ) / 2 - δ)))
    refine ⟨M + 1, by omega, ?_⟩
    have h2M : (M : ℝ) < (phaseLength (M + 1) : ℝ) := by
      have : M < 2 ^ (M + 3) := by
        calc M < 2 ^ M := Nat.lt_two_pow_self
          _ ≤ 2 ^ (M + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hbase_nn : 0 ≤ (γ / ε / C) ^ (1 / ((1 : ℝ) / 2 - δ)) :=
      Real.rpow_nonneg (div_nonneg hpos.le hC.le) _
    have hlt_T : (γ / ε / C) ^ (1 / ((1 : ℝ) / 2 - δ)) < (phaseLength (M + 1) : ℝ) :=
      hM.trans h2M
    have hrpow :
        γ / ε / C ≤ (phaseLength (M + 1) : ℝ) ^ ((1 : ℝ) / 2 - δ) := by
      calc γ / ε / C
          = ((γ / ε / C) ^ (1 / ((1 : ℝ) / 2 - δ))) ^ ((1 : ℝ) / 2 - δ) := by
            rw [← Real.rpow_mul (div_nonneg hpos.le hC.le), one_div_mul_cancel hexp.ne',
              Real.rpow_one]
        _ ≤ (phaseLength (M + 1) : ℝ) ^ ((1 : ℝ) / 2 - δ) :=
            Real.rpow_le_rpow hbase_nn hlt_T.le hexp.le
    have hmul : γ / ε ≤ C * (phaseLength (M + 1) : ℝ) ^ ((1 : ℝ) / 2 - δ) := by
      have := mul_le_mul_of_nonneg_left hrpow hC.le
      rwa [mul_div_cancel₀ _ hC.ne'] at this
    exact hmul.trans (Nat.le_ceil _)

/-- First phase `b = min {l ≥ 1 : d_l ≥ γ / ε}` whose mesh resolution exceeds `γ / ε`. -/
noncomputable def stablePhase (C δ γ ε : ℝ) : ℕ := by
  classical
  exact if h : 0 < C ∧ δ < 1 / 2 then Nat.find (exists_phaseMeshSize_ge γ ε h.1 h.2) else 1

lemma stablePhase_pos (C δ γ ε : ℝ) : 1 ≤ stablePhase C δ γ ε := by
  classical
  unfold stablePhase
  split_ifs with h
  · exact (Nat.find_spec (exists_phaseMeshSize_ge γ ε h.1 h.2)).1
  · exact le_rfl

lemma le_phaseMeshSize_of_stablePhase {C δ γ ε : ℝ} (hC : 0 < C) (hδ : δ < 1 / 2)
    {l : ℕ} (hl : stablePhase C δ γ ε ≤ l) :
    γ / ε ≤ (phaseMeshSize C δ l : ℝ) := by
  classical
  have hb_spec : γ / ε ≤ (phaseMeshSize C δ (stablePhase C δ γ ε) : ℝ) := by
    have hcond : 0 < C ∧ δ < 1 / 2 := ⟨hC, hδ⟩
    have heq : stablePhase C δ γ ε = Nat.find (exists_phaseMeshSize_ge γ ε hC hδ) := by
      unfold stablePhase
      split_ifs with h
      · rfl
      · exact absurd hcond h
    rw [heq]
    exact (Nat.find_spec (exists_phaseMeshSize_ge γ ε hC hδ)).2
  exact hb_spec.trans (by exact_mod_cast phaseMeshSize_mono hC.le hδ.le hl)

lemma phaseMeshSize_lt_of_lt_stablePhase {C δ γ ε : ℝ} (hC : 0 < C) (hδ : δ < 1 / 2)
    {l : ℕ} (hl1 : 1 ≤ l) (hlt : l < stablePhase C δ γ ε) :
    (phaseMeshSize C δ l : ℝ) < γ / ε := by
  classical
  have hcond : 0 < C ∧ δ < 1 / 2 := ⟨hC, hδ⟩
  have heq : stablePhase C δ γ ε = Nat.find (exists_phaseMeshSize_ge γ ε hC hδ) := by
    unfold stablePhase
    split_ifs with h
    · rfl
    · exact absurd hcond h
  have hlt' : l < Nat.find (exists_phaseMeshSize_ge γ ε hC hδ) := heq ▸ hlt
  have hmin := Nat.find_min (exists_phaseMeshSize_ge γ ε hC hδ) hlt'
  push Not at hmin
  exact hmin hl1

/-- Number of slots `T̃_l` belonging to phase `l` among the first `I` slots (`T_l` for
`l < a(I)` and `I - T^sum_{a(I)}` for `l = a(I)`). -/
noncomputable def truncPhaseLen (I l : ℕ) : ℕ :=
  if l = slotPhase I then I - phaseTimeSum (slotPhase I) else phaseLength l

lemma truncPhaseLen_def (I l : ℕ) :
    truncPhaseLen I l =
      if l = slotPhase I then I - phaseTimeSum (slotPhase I) else phaseLength l := by rfl

/-- Realized service `S_{l,k}(u) = (k / d_l) 1{k / d_l ≤ C(T^sum_l + u)}` of rate level `k`
at intra-phase slot `u` of phase `l`. -/
noncomputable def phaseArmService {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ)
    (l k u : ℕ) (ω : Ω) : ℝ :=
  channelService ((k : ℝ) / (phaseMeshSize C_param δ l : ℝ)) (C (phaseTimeSum l + u) ω)

lemma phaseArmService_def {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ)
    (l k u : ℕ) (ω : Ω) :
    phaseArmService C_param δ C l k u ω =
      channelService ((k : ℝ) / (phaseMeshSize C_param δ l : ℝ))
        (C (phaseTimeSum l + u) ω) := by rfl

/-- Mean service rate `μ_{l,k} = g(k / d_l)` of rate level `k` in phase `l`. -/
noncomputable def phaseArmMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C_param δ : ℝ) (C : ℕ → Ω → ℝ) (l k : ℕ) : ℝ :=
  meanService P C ((k : ℝ) / (phaseMeshSize C_param δ l : ℝ))

lemma phaseArmMean_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C_param δ : ℝ) (C : ℕ → Ω → ℝ) (l k : ℕ) :
    phaseArmMean P C_param δ C l k =
      meanService P C ((k : ℝ) / (phaseMeshSize C_param δ l : ℝ)) := by rfl

/-- Exploration bonus `√((7 - 2δ) log(T_l) / (4 max(1, n)))` in phase `l`. -/
noncomputable def phasedBonus (δ : ℝ) (l n : ℕ) : ℝ :=
  Real.sqrt (((7 - 2 * δ) * Real.log (phaseLength l : ℝ)) / (4 * (max 1 n : ℝ)))

lemma phasedBonus_def (δ : ℝ) (l n : ℕ) :
    phasedBonus δ l n =
      Real.sqrt (((7 - 2 * δ) * Real.log (phaseLength l : ℝ)) / (4 * (max 1 n : ℝ))) := by rfl

/-- Intra-phase state `(N_{l,·}(u), R_{l,·}(u))` tracking pull counts and cumulative rewards
for each rate level after `u` intra-phase slots of phase `l`. -/
noncomputable def phasedEpisodeState {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ)
    (l : ℕ) : ℕ → Ω → (ℕ → ℕ) × (ℕ → ℝ)
  | 0, _ => (fun _ ↦ 0, fun _ ↦ 0)
  | u + 1, ω =>
      let prev := phasedEpisodeState C_param δ C l u ω
      let ucb : ℕ → ℝ := fun k ↦
        (if prev.1 k = 0 then 0 else prev.2 k / (prev.1 k : ℝ)) + phasedBonus δ l (prev.1 k)
      let chosen := selectMaxArm (phaseMeshSize C_param δ l) ucb
      let rew := phaseArmService C_param δ C l chosen (u + 1) ω
      (fun k ↦ prev.1 k + if chosen = k then 1 else 0,
       fun k ↦ prev.2 k + if chosen = k then rew else 0)

/-- Pull count `N_{l,k}(u)` of rate level `k` after `u` slots of phase `l`. -/
noncomputable def phasedPullCount {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ)
    (l k u : ℕ) (ω : Ω) : ℕ :=
  (phasedEpisodeState C_param δ C l u ω).1 k

/-- Empirical mean service `μ̄_{l,k}(u)` of rate level `k` after `u` slots of phase `l`. -/
noncomputable def phasedEmpMean {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ)
    (l k u : ℕ) (ω : Ω) : ℝ :=
  let st := phasedEpisodeState C_param δ C l u ω
  if st.1 k = 0 then 0 else st.2 k / (st.1 k : ℝ)

/-- Upper confidence index `UCB_{l,k}(u)` of rate level `k` after `u` slots of phase `l`. -/
noncomputable def phasedUCB {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ)
    (l k u : ℕ) (ω : Ω) : ℝ :=
  phasedEmpMean C_param δ C l k u ω + phasedBonus δ l (phasedPullCount C_param δ C l k u ω)

/-- Selected rate level `K_l(u) ∈ 𝒦_l` at intra-phase slot `u ≥ 1` of phase `l`. -/
noncomputable def phasedSelectedArm {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ)
    (l u : ℕ) (ω : Ω) : ℕ :=
  if u = 0 then 0
  else selectMaxArm (phaseMeshSize C_param δ l) (fun k ↦ phasedUCB C_param δ C l k (u - 1) ω)

@[simp]
lemma phasedPullCount_zero {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ) (l k : ℕ) (ω : Ω) :
    phasedPullCount C_param δ C l k 0 ω = 0 := by rfl

@[simp]
lemma phasedEmpMean_zero {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ) (l k : ℕ) (ω : Ω) :
    phasedEmpMean C_param δ C l k 0 ω = 0 := by rfl

lemma phasedEmpMean_of_pullCount_eq_zero {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ)
    {l k u : ℕ} {ω : Ω} (h : phasedPullCount C_param δ C l k u ω = 0) :
    phasedEmpMean C_param δ C l k u ω = 0 := by
  unfold phasedEmpMean phasedPullCount at *
  simp [h]

@[simp]
lemma phasedUCB_zero {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ) (l k : ℕ) (ω : Ω) :
    phasedUCB C_param δ C l k 0 ω = phasedBonus δ l 0 := by
  simp [phasedUCB]

lemma phasedUCB_def {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ) (l k u : ℕ) (ω : Ω) :
    phasedUCB C_param δ C l k u ω =
      phasedEmpMean C_param δ C l k u ω +
        phasedBonus δ l (phasedPullCount C_param δ C l k u ω) := by rfl

lemma phasedSelectedArm_succ {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ) (l u : ℕ) (ω : Ω) :
    phasedSelectedArm C_param δ C l (u + 1) ω =
      selectMaxArm (phaseMeshSize C_param δ l) (fun k ↦ phasedUCB C_param δ C l k u ω) := by
  simp [phasedSelectedArm]

lemma phasedSelectedArm_mem_rateLevels {Ω : Type*} {C_param : ℝ} (hC : 0 < C_param) (δ : ℝ)
    (C : ℕ → Ω → ℝ) (l : ℕ) {u : ℕ} (hu : 1 ≤ u) (ω : Ω) :
    phasedSelectedArm C_param δ C l u ω ∈ rateLevels C_param δ l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hu
  rw [phasedSelectedArm_succ, rateLevels_def]
  exact selectMaxArm_mem_Icc (phaseMeshSize_pos hC δ l) _

lemma le_phasedUCB_selectedArm {Ω : Type*} {C_param : ℝ} (hC : 0 < C_param) (δ : ℝ)
    (C : ℕ → Ω → ℝ) (l : ℕ) {u k : ℕ} (hu : 1 ≤ u) (hk : k ∈ rateLevels C_param δ l) (ω : Ω) :
    phasedUCB C_param δ C l k (u - 1) ω ≤
      phasedUCB C_param δ C l (phasedSelectedArm C_param δ C l u ω) (u - 1) ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hu
  rw [rateLevels_def] at hk
  simpa [phasedSelectedArm_succ] using
    le_score_selectMaxArm (phaseMeshSize_pos hC δ l) (fun j ↦ phasedUCB C_param δ C l j m ω) hk

lemma phasedPullCount_succ {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ) (l k u : ℕ) (ω : Ω) :
    phasedPullCount C_param δ C l k (u + 1) ω =
      phasedPullCount C_param δ C l k u ω +
        if phasedSelectedArm C_param δ C l (u + 1) ω = k then 1 else 0 := by rfl

lemma phasedPullCount_eq_sum {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ) (l k u : ℕ) (ω : Ω) :
    phasedPullCount C_param δ C l k u ω =
      ∑ τ ∈ Icc 1 u, if phasedSelectedArm C_param δ C l τ ω = k then 1 else 0 := by
  induction u with
  | zero => simp
  | succ n ih =>
    rw [phasedPullCount_succ, ih, Finset.sum_Icc_succ_top (by omega)]

private lemma phasedEpisodeState_snd_eq_sum {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ)
    (l k u : ℕ) (ω : Ω) :
    (phasedEpisodeState C_param δ C l u ω).2 k =
      ∑ τ ∈ Icc 1 u,
        if phasedSelectedArm C_param δ C l τ ω = k then
          phaseArmService C_param δ C l k τ ω else 0 := by
  induction u with
  | zero => simp [phasedEpisodeState]
  | succ n ih =>
    have htop :
        ∑ τ ∈ Icc 1 (n + 1),
            (if phasedSelectedArm C_param δ C l τ ω = k then
              phaseArmService C_param δ C l k τ ω else 0) =
          (∑ τ ∈ Icc 1 n,
            if phasedSelectedArm C_param δ C l τ ω = k then
              phaseArmService C_param δ C l k τ ω else 0) +
          (if phasedSelectedArm C_param δ C l (n + 1) ω = k then
            phaseArmService C_param δ C l k (n + 1) ω else 0) :=
      Finset.sum_Icc_succ_top (by omega) _
    rw [htop, ← ih]
    change (phasedEpisodeState C_param δ C l n ω).2 k +
      (if phasedSelectedArm C_param δ C l (n + 1) ω = k then
        phaseArmService C_param δ C l (phasedSelectedArm C_param δ C l (n + 1) ω) (n + 1) ω
      else 0) = _
    congr 1
    split_ifs with heq
    · rw [heq]
    · rfl

lemma phasedEmpMean_mul_pullCount {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ)
    (l k u : ℕ) (ω : Ω) :
    phasedEmpMean C_param δ C l k u ω * (phasedPullCount C_param δ C l k u ω : ℝ) =
      ∑ τ ∈ Icc 1 u,
        if phasedSelectedArm C_param δ C l τ ω = k then
          phaseArmService C_param δ C l k τ ω else 0 := by
  have hrew := phasedEpisodeState_snd_eq_sum C_param δ C l k u ω
  unfold phasedEmpMean phasedPullCount
  dsimp only
  by_cases h0 : (phasedEpisodeState C_param δ C l u ω).1 k = 0
  · simp only [h0, ↓reduceIte, Nat.cast_zero, mul_zero]
    have hcnt : ∑ τ ∈ Icc 1 u,
        (if phasedSelectedArm C_param δ C l τ ω = k then 1 else 0) = 0 := by
      rw [← phasedPullCount_eq_sum]
      exact h0
    rw [Finset.sum_eq_zero]
    intro τ hτ
    have hτ0 : (if phasedSelectedArm C_param δ C l τ ω = k then 1 else 0) = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hτ).trans hcnt.le)
    split_ifs with heq
    · simp [heq] at hτ0
    · rfl
  · simp only [h0, ↓reduceIte]
    have hpos : ((phasedEpisodeState C_param δ C l u ω).1 k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    rw [div_mul_cancel₀ _ hpos, hrew]

lemma phasedEpisodeState_congr {Ω₁ Ω₂ : Type*} (C_param δ : ℝ)
    {C₁ : ℕ → Ω₁ → ℝ} {C₂ : ℕ → Ω₂ → ℝ} (l u : ℕ) {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hC : ∀ τ ∈ Icc 1 u, C₁ (phaseTimeSum l + τ) ω₁ = C₂ (phaseTimeSum l + τ) ω₂) :
    phasedEpisodeState C_param δ C₁ l u ω₁ = phasedEpisodeState C_param δ C₂ l u ω₂ := by
  induction u with
  | zero => rfl
  | succ n ih =>
    have hprev := ih fun τ hτ ↦ by
      obtain ⟨hτ1, hτ2⟩ := mem_Icc.mp hτ
      exact hC τ (mem_Icc.mpr ⟨hτ1, by omega⟩)
    have hcurr := hC (n + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    simp only [phasedEpisodeState, phaseArmService, hprev, hcurr]

lemma measurable_phasedPullCount_and_empMean {Ω : Type*} [MeasurableSpace Ω]
    (C_param δ : ℝ) {C : ℕ → Ω → ℝ} (l u : ℕ)
    (hC : ∀ τ ∈ Icc 1 u, Measurable (C (phaseTimeSum l + τ))) :
    (∀ k, Measurable (phasedPullCount C_param δ C l k u)) ∧
      (∀ k, Measurable (phasedEmpMean C_param δ C l k u)) := by
  induction u with
  | zero =>
    exact ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const⟩
  | succ n ih =>
    obtain ⟨hN, hM⟩ := ih fun τ hτ ↦ by
      obtain ⟨hτ1, hτ2⟩ := mem_Icc.mp hτ
      exact hC τ (mem_Icc.mpr ⟨hτ1, by omega⟩)
    have hUCB : ∀ k, Measurable (phasedUCB C_param δ C l k n) := fun k ↦ by
      refine (hM k).add ?_
      have : Measurable (fun a : ℕ ↦ phasedBonus δ l a) := measurable_from_nat
      exact this.comp (hN k)
    have hArm : Measurable (phasedSelectedArm C_param δ C l (n + 1)) := by
      have heq : phasedSelectedArm C_param δ C l (n + 1) =
          fun ω ↦ selectMaxArm (phaseMeshSize C_param δ l)
            (fun k ↦ phasedUCB C_param δ C l k n ω) := by
        ext ω
        exact phasedSelectedArm_succ C_param δ C l n ω
      rw [heq]
      exact measurable_selectMaxArm _ fun k _ ↦ hUCB k
    have hN_succ : ∀ k, Measurable (phasedPullCount C_param δ C l k (n + 1)) := fun k ↦ by
      have heq : phasedPullCount C_param δ C l k (n + 1) =
          fun ω ↦ phasedPullCount C_param δ C l k n ω +
            if phasedSelectedArm C_param δ C l (n + 1) ω = k then 1 else 0 := by
        ext ω
        exact phasedPullCount_succ C_param δ C l k n ω
      rw [heq]
      exact (hN k).add (Measurable.ite (hArm (measurableSet_singleton k))
        measurable_const measurable_const)
    refine ⟨hN_succ, fun k ↦ ?_⟩
    have hCn1 := hC (n + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hsum_meas : Measurable (fun ω ↦ ∑ τ ∈ Icc 1 (n + 1),
        if phasedSelectedArm C_param δ C l τ ω = k then
          phaseArmService C_param δ C l k τ ω else 0) := by
      have heq : (fun ω ↦ ∑ τ ∈ Icc 1 (n + 1),
          if phasedSelectedArm C_param δ C l τ ω = k then
            phaseArmService C_param δ C l k τ ω else 0) =
          fun ω ↦ phasedEmpMean C_param δ C l k n ω * (phasedPullCount C_param δ C l k n ω : ℝ) +
            if phasedSelectedArm C_param δ C l (n + 1) ω = k then
              phaseArmService C_param δ C l k (n + 1) ω else 0 := by
        ext ω
        rw [Finset.sum_Icc_succ_top (by omega), ← phasedEmpMean_mul_pullCount]
      rw [heq]
      refine ((hM k).mul (measurable_of_countable _ |>.comp (hN k))).add ?_
      exact Measurable.ite (hArm (measurableSet_singleton k))
        (measurable_channelService measurable_const hCn1) measurable_const
    have heq_mean : phasedEmpMean C_param δ C l k (n + 1) =
        fun ω ↦ if phasedPullCount C_param δ C l k (n + 1) ω = 0 then 0
          else (∑ τ ∈ Icc 1 (n + 1),
            if phasedSelectedArm C_param δ C l τ ω = k then
              phaseArmService C_param δ C l k τ ω else 0) /
            (phasedPullCount C_param δ C l k (n + 1) ω : ℝ) := by
      ext ω
      by_cases h0 : phasedPullCount C_param δ C l k (n + 1) ω = 0
      · simp only [h0, ↓reduceIte]
        unfold phasedEmpMean phasedPullCount at *
        simp [h0]
      · simp only [h0, ↓reduceIte, ← phasedEmpMean_mul_pullCount]
        have hne : (phasedPullCount C_param δ C l k (n + 1) ω : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr h0
        exact (mul_div_cancel_right₀ _ hne).symm
    rw [heq_mean]
    exact Measurable.ite (hN_succ k (measurableSet_singleton 0)) measurable_const
      (hsum_meas.div (measurable_of_countable _ |>.comp (hN_succ k)))

/-- Rate `V(t) = K_{a(t)}(t - T^sum_{a(t)}) / d_{a(t)}` attempted at overall slot `t ≥ 1`
under the phased mesh UCB algorithm. -/
noncomputable def phasedRate {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  if t = 0 then 0
  else
    let l := slotPhase t
    let u := t - phaseTimeSum l
    (phasedSelectedArm C_param δ C l u ω : ℝ) / (phaseMeshSize C_param δ l : ℝ)

lemma phasedRate_nonneg {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ phasedRate C_param δ C t ω := by
  unfold phasedRate
  split_ifs
  · exact le_rfl
  · positivity

lemma phasedRate_phaseTimeSum_add {Ω : Type*} (C_param δ : ℝ) (C : ℕ → Ω → ℝ)
    {l u : ℕ} (hl : 1 ≤ l) (hu1 : 1 ≤ u) (hu2 : u ≤ phaseLength l) (ω : Ω) :
    phasedRate C_param δ C (phaseTimeSum l + u) ω =
      (phasedSelectedArm C_param δ C l u ω : ℝ) / (phaseMeshSize C_param δ l : ℝ) := by
  have ht0 : phaseTimeSum l + u ≠ 0 := by omega
  simp only [phasedRate, ht0, ↓reduceIte]
  rw [slotPhase_phaseTimeSum_add hl hu1 hu2, Nat.add_sub_cancel_left]

/-- Queue backlog `Q(t)` under the phased uniform-mesh UCB algorithm with parameters `(C, δ)`. -/
noncomputable def phasedQueue {Ω : Type*} (C_param δ : ℝ) (A C : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  queueBacklog A (phasedRate C_param δ C) C

lemma phasedQueue_def {Ω : Type*} (C_param δ : ℝ) (A C : ℕ → Ω → ℝ) :
    phasedQueue C_param δ A C = queueBacklog A (phasedRate C_param δ C) C := by rfl

@[simp]
lemma phasedQueue_one {Ω : Type*} (C_param δ : ℝ) (A C : ℕ → Ω → ℝ) (ω : Ω) :
    phasedQueue C_param δ A C 1 ω = 0 :=
  queueBacklog_one A _ C ω

lemma phasedQueue_nonneg {Ω : Type*} (C_param δ : ℝ) (A C : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ phasedQueue C_param δ A C t ω :=
  queueBacklog_nonneg A _ C t ω

lemma phasedQueue_phase_succ {Ω : Type*} (C_param δ : ℝ) (A C : ℕ → Ω → ℝ)
    {l u : ℕ} (hl : 1 ≤ l) (hu1 : 1 ≤ u) (hu2 : u ≤ phaseLength l) (ω : Ω) :
    phasedQueue C_param δ A C (phaseTimeSum l + u + 1) ω =
      posPart (phasedQueue C_param δ A C (phaseTimeSum l + u) ω +
        A (phaseTimeSum l + u) ω -
        phaseArmService C_param δ C l (phasedSelectedArm C_param δ C l u ω) u ω) := by
  rw [phasedQueue_def, queueBacklog_succ A _ C (by omega),
    phasedRate_phaseTimeSum_add C_param δ C hl hu1 hu2, phaseArmService_def]

/-- Phase-`l` good concentration event `𝒢_l(u)` at intra-phase slot `u`. -/
def phasedGoodEvent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C_param δ : ℝ) (C : ℕ → Ω → ℝ) (l u : ℕ) : Set Ω :=
  {ω | ∀ k ∈ rateLevels C_param δ l,
    phasedUCB C_param δ C l k u ω -
      2 * phasedBonus δ l (phasedPullCount C_param δ C l k u ω) ≤
        phaseArmMean P C_param δ C l k ∧
      phaseArmMean P C_param δ C l k ≤ phasedUCB C_param δ C l k u ω}

lemma mem_phasedGoodEvent_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C_param δ : ℝ) (C : ℕ → Ω → ℝ) (l u : ℕ) (ω : Ω) :
    ω ∈ phasedGoodEvent P C_param δ C l u ↔
      ∀ k ∈ rateLevels C_param δ l,
        phasedUCB C_param δ C l k u ω -
          2 * phasedBonus δ l (phasedPullCount C_param δ C l k u ω) ≤
            phaseArmMean P C_param δ C l k ∧
          phaseArmMean P C_param δ C l k ≤ phasedUCB C_param δ C l k u ω := by rfl

lemma measurableSet_phasedGoodEvent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C_param δ : ℝ) {C : ℕ → Ω → ℝ} (l u : ℕ)
    (hC : ∀ τ ∈ Icc 1 u, Measurable (C (phaseTimeSum l + τ))) :
    MeasurableSet (phasedGoodEvent P C_param δ C l u) := by
  obtain ⟨hN, hM⟩ := measurable_phasedPullCount_and_empMean C_param δ l u hC
  have hUCB : ∀ k, Measurable (phasedUCB C_param δ C l k u) := fun k ↦
    (hM k).add ((measurable_from_nat (f := fun a ↦ phasedBonus δ l a)).comp (hN k))
  have hBon : ∀ k, Measurable (fun ω ↦ 2 * phasedBonus δ l (phasedPullCount C_param δ C l k u ω)) :=
    fun k ↦
      measurable_const.mul ((measurable_from_nat (f := fun a ↦ phasedBonus δ l a)).comp (hN k))
  have heq : phasedGoodEvent P C_param δ C l u =
      ⋂ k ∈ rateLevels C_param δ l,
        {ω | phasedUCB C_param δ C l k u ω -
          2 * phasedBonus δ l (phasedPullCount C_param δ C l k u ω) ≤
            phaseArmMean P C_param δ C l k} ∩
        {ω | phaseArmMean P C_param δ C l k ≤ phasedUCB C_param δ C l k u ω} := by
    ext ω
    simp [phasedGoodEvent]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun k _ ↦ MeasurableSet.inter ?_ ?_
  · exact measurableSet_le ((hUCB k).sub (hBon k)) measurable_const
  · exact measurableSet_le measurable_const (hUCB k)

end Papers.arxiv_2512_12016
