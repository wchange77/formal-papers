module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangyu Li, Xin Sun, Tianwei Hou, Anna Li,
   Yuanwei Liu, Arumugam Nallanathan, "Rate Maximization for Multi-Waveguide PASS: A
   Hierarchical User Scheduling and Joint Optimization Framework", arXiv:2605.29627 (v1),
   https://arxiv.org/abs/2605.29627v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29627.PositionGridSearch
public import Papers.arxiv_2605_29627.FractionalPowerSCA
public import Papers.arxiv_2605_29627.InSlotSelectionSCA
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Optimization Bridges and Composite SCA Tightness

This module bridges the multi-waveguide PASS physical signal model, hierarchical user scheduling
(HUS) algorithms, and fractional-programming SCA power allocation, and establishes composite
first-order Fréchet derivative tightness for the Section III-C.2 power-allocation SCA subproblem
of Li, Sun, Hou, Li, Liu, and Nallanathan (*Rate Maximization for Multi-Waveguide PASS: A
Hierarchical User Scheduling and Joint Optimization Framework*, `arXiv:2605.29627v1`).

## Main declarations

- `passChannelMatrix`, `scheduledActiveUser`, `userSignalPower_eq_activeSigPow`,
  `userInterfPower_add_eq_activeInterfPlusNoise`, `jointSumRate_eq_powerSumRate`,
  `isJointFeasible_iff_powerConstraints`: Exact equivalence between the multi-waveguide physical
  system model and the power-allocation SCA formulation.
- `passWaveguideDistMatrix`, `passUserDist2D`, `husPairing_relaxation_le`,
  `husSlotSelection_sca_converges`, `husSlotSelection_sca_stationary_limit`: Geometric distance
  matrices and HUS scheduling convergence (including stationary-point limit convergence).
- `powerScaTotalSurrogate`, `powerScaTotalSurrogate_self`, `powerScaTotalSurrogate_le`,
  `hasFDerivAt_powerScaTotalSurrogate_eq`, `hasFDerivAt_surrogateMinRate_eq`: Composite
  multi-variable first-order Fréchet derivative tightness for the power-allocation SCA subproblem.

## Source correspondence (`arXiv:2605.29627v1`)

- Section III-A and Section III-C.2: physical-to-SCA equivalence
  (`isJointFeasible_iff_powerConstraints`) and composite Fréchet derivative tightness
  (`hasFDerivAt_powerScaTotalSurrogate_eq`, `hasFDerivAt_surrogateMinRate_eq`).
- Section III-B: HUS distance-matrix relaxation and slot-selection SCA convergence bridges
  (`husPairing_relaxation_le`, `husSlotSelection_sca_converges`,
  `husSlotSelection_sca_stationary_limit`).
-/

@[expose] public section

namespace Papers.arxiv_2605_29627

open scoped Topology

/-! ### Physical System and Power-Allocation SCA Bridge -/

/-- Effective waveguide-to-user channel matrix `H_{k,m} = \mathbf{h}_{m,k}^T \mathbf{g}_m`
built from `passEffectiveChannel` and `effectiveWaveguideGain`. -/
noncomputable def passChannelMatrix (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ)
    (γ_g : ℂ) (paX : Fin g.M → Fin g.N → ℝ) : Fin g.numUsers → Fin g.M → ℂ :=
  passEffectiveChannel g g.numUsers (fun k => userXY k 0) (fun k => userXY k 1) paX
    (fun m n => effectiveWaveguideGain g γ_g (paX m) (g.paLength m) n)

/-- Entrywise equivalence between `passChannelMatrix` and `channelInner`. -/
@[simp, grind =]
theorem passChannelMatrix_apply (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ)
    (γ_g : ℂ) (paX : Fin g.M → Fin g.N → ℝ) (k : Fin g.numUsers) (m : Fin g.M) :
    passChannelMatrix g userXY γ_g paX k m = channelInner g userXY γ_g paX m k := by
  rw [passChannelMatrix, passEffectiveChannel_apply, channelInner_apply]

/-- Active user `u` scheduled on waveguide `m` in time slot `t` under `(\delta_M, \delta_T)`. -/
noncomputable def scheduledActiveUser (g : PassGeometry) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ) (m : Fin g.M) (t : Fin g.T) : Fin g.numUsers :=
  if h : ∃ k : Fin g.numUsers, δM k m = 1 ∧ δT k t = 1 then Classical.choose h
  else ⟨0, g.numUsers_pos⟩

/-- Definitional unfolding lemma for `scheduledActiveUser`. -/
theorem scheduledActiveUser_def (g : PassGeometry) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ) (m : Fin g.M) (t : Fin g.T) :
    scheduledActiveUser g δM δT m t =
      if h : ∃ k : Fin g.numUsers, δM k m = 1 ∧ δT k t = 1 then Classical.choose h
      else ⟨0, g.numUsers_pos⟩ := rfl

private lemma exists_unique_one_of_binary {α : Type*} [Fintype α] (f : α → ℝ)
    (h01 : ∀ a, f a = 0 ∨ f a = 1) (hsum : ∑ a, f a = 1) : ∃ a, f a = 1 := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ a, f a = 0 := fun a => (h01 a).resolve_right (hnone a)
  have : (∑ a, f a) = 0 := Finset.sum_eq_zero fun a _ => hzero a
  linarith

/-- Under `IsBinaryBipartiteAssign`, `δM k (scheduledWaveguide g.hM δM k) = 1` for every user. -/
theorem scheduledWaveguide_spec {g : PassGeometry} {δM : Fin g.numUsers → Fin g.M → ℝ}
    (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM) (k : Fin g.numUsers) :
    δM k (scheduledWaveguide g.hM δM k) = 1 := by
  have hM' := (isBinaryBipartiteAssign_def g.numUsers g.M g.T δM).mp hδM
  have hex : ∃ m : Fin g.M, δM k m = 1 := exists_unique_one_of_binary (δM k) (hM'.1 k) (hM'.2.1 k)
  rw [scheduledWaveguide_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Under `IsBinarySlotAssign`, `δT k (scheduledSlot g.hT δT k) = 1` for every user. -/
theorem scheduledSlot_spec {g : PassGeometry} {δT : Fin g.numUsers → Fin g.T → ℝ}
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT) (k : Fin g.numUsers) :
    δT k (scheduledSlot g.hT δT k) = 1 := by
  have hT' := (isBinaryBipartiteAssign_def g.numUsers g.T g.M δT).mp
    ((isBinarySlotAssign_iff_bipartite g.numUsers g.M g.T δT).mp hδT)
  have hex : ∃ t : Fin g.T, δT k t = 1 := exists_unique_one_of_binary (δT k) (hT'.1 k) (hT'.2.1 k)
  rw [scheduledSlot_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Under an orthogonal binary schedule, `scheduledActiveUser` agrees with `passScheduleEquiv`. -/
theorem scheduledActiveUser_eq_equiv (g : PassGeometry) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ)
    (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1)
    (m : Fin g.M) (t : Fin g.T) :
    scheduledActiveUser g δM δT m t = passScheduleEquiv g δM δT hδM hδT horth (m, t) := by
  have hex : ∃ k : Fin g.numUsers, δM k m = 1 ∧ δT k t = 1 :=
    ⟨passScheduleEquiv g δM δT hδM hδT horth (m, t),
      passScheduleEquiv_spec g δM δT hδM hδT horth m t⟩
  rw [scheduledActiveUser_def, dite_eq_left hex]
  exact ((passScheduleEquiv_eq_iff g δM δT hδM hδT horth m t _).mpr
    (Classical.choose_spec hex)).symm

/-- Cancellation identity `scheduledActiveUser g δM δT (scheduledWaveguide k) (scheduledSlot k) = k`
for every user `k`. -/
theorem scheduledActiveUser_scheduled (g : PassGeometry) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ)
    (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1)
    (k : Fin g.numUsers) :
    scheduledActiveUser g δM δT
      (scheduledWaveguide g.hM δM k) (scheduledSlot g.hT δT k) = k := by
  rw [scheduledActiveUser_eq_equiv g δM δT hδM hδT horth]
  exact (passScheduleEquiv_eq_iff g δM δT hδM hδT horth _ _ k).mpr
    ⟨scheduledWaveguide_spec hδM k, scheduledSlot_spec hδT k⟩

/-- Consistency between `scheduledWaveguide`/`scheduledSlot` and `scheduledActiveUser`. -/
theorem scheduled_of_scheduledActiveUser (g : PassGeometry) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ)
    (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1)
    (m : Fin g.M) (t : Fin g.T) :
    scheduledWaveguide g.hM δM (scheduledActiveUser g δM δT m t) = m ∧
      scheduledSlot g.hT δT (scheduledActiveUser g δM δT m t) = t := by
  rw [scheduledActiveUser_eq_equiv g δM δT hδM hδT horth m t]
  set u := passScheduleEquiv g δM δT hδM hδT horth (m, t)
  have hspec := passScheduleEquiv_spec g δM δT hδM hδT horth m t
  have hM' := (isBinaryBipartiteAssign_def g.numUsers g.M g.T δM).mp hδM
  have hT' := (isBinaryBipartiteAssign_def g.numUsers g.T g.M δT).mp
    ((isBinarySlotAssign_iff_bipartite g.numUsers g.M g.T δT).mp hδT)
  have huniq : ∀ {B : Type} [Fintype B] (f : B → ℝ), (∀ b, f b = 0 ∨ f b = 1) →
      ∑ b, f b = 1 → ∀ b₁ b₂, f b₁ = 1 → f b₂ = 1 → b₁ = b₂ := by
    intro B _ f h01 hsum b₁ b₂ hb₁ hb₂; by_contra hne
    have hnn : ∀ b, 0 ≤ f b := fun b => by rcases h01 b with h0 | h1 <;> linarith
    linarith [Finset.add_le_sum (fun b _ => hnn b)
      (Finset.mem_univ b₁) (Finset.mem_univ b₂) hne]
  exact ⟨huniq (δM u) (hM'.1 u) (hM'.2.1 u) _ _ (scheduledWaveguide_spec hδM u) hspec.1,
    huniq (δT u) (hT'.1 u) (hT'.2.1 u) _ _ (scheduledSlot_spec hδT u) hspec.2⟩

/-- Exact equality between physical desired signal power and `activeSigPow`. -/
theorem userSignalPower_eq_activeSigPow (g : PassGeometry)
    (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ) (paX : Fin g.M → Fin g.N → ℝ)
    (w : Fin g.numUsers → Fin g.M → ℂ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ)
    (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1)
    (k : Fin g.numUsers) :
    userSignalPower g userXY γ_g paX w δM δT
        (scheduledWaveguide g.hM δM k) (k : Fin g.numUsers) (scheduledSlot g.hT δT k) =
      activeSigPow (passChannelMatrix g userXY γ_g paX)
        (scheduledWaveguide g.hM δM) w k := by
  rw [userSignalPower_eq, activeSlotSignal_eq_activeUser g w δM δT hδM hδT horth]
  rw [← scheduledActiveUser_eq_equiv g δM δT hδM hδT horth,
    scheduledActiveUser_scheduled g δM δT hδM hδT horth k,
    activeSigPow_def, passChannelMatrix_apply]

/-- Exact equality between physical interference-plus-noise power and `activeInterfPlusNoise`. -/
theorem userInterfPower_add_eq_activeInterfPlusNoise (g : PassGeometry)
    (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ) (paX : Fin g.M → Fin g.N → ℝ)
    (σSq : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ)
    (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1)
    (k : Fin g.numUsers) :
    userInterfPower g userXY γ_g paX w δM δT
        (scheduledWaveguide g.hM δM k) k (scheduledSlot g.hT δT k) + σSq =
      activeInterfPlusNoise (passChannelMatrix g userXY γ_g paX)
        (scheduledWaveguide g.hM δM) (scheduledSlot g.hT δT)
        (scheduledActiveUser g δM δT) σSq w k := by
  rw [userInterfPower_eq, activeInterfPlusNoise_def]
  simp_rw [activeSlotSignal_eq_activeUser g w δM δT hδM hδT horth,
    ← scheduledActiveUser_eq_equiv g δM δT hδM hδT horth, passChannelMatrix_apply]

/-- Equivalence between `userSinr` and the ratio `activeSigPow / activeInterfPlusNoise`. -/
theorem userSinr_eq_activeDiv (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ)
    (γ_g : ℂ) (paX : Fin g.M → Fin g.N → ℝ) (σSq : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1)
    (k : Fin g.numUsers) :
    userSinr g userXY γ_g paX σSq w δM δT
        (scheduledWaveguide g.hM δM k) k (scheduledSlot g.hT δT k) =
      activeSigPow (passChannelMatrix g userXY γ_g paX) (scheduledWaveguide g.hM δM) w k /
        activeInterfPlusNoise (passChannelMatrix g userXY γ_g paX)
          (scheduledWaveguide g.hM δM) (scheduledSlot g.hT δT)
          (scheduledActiveUser g δM δT) σSq w k := by
  rw [userSinr_def, userSignalPower_eq_activeSigPow g userXY γ_g paX w δM δT hδM hδT horth k,
    userInterfPower_add_eq_activeInterfPlusNoise g userXY γ_g paX σSq w δM δT hδM hδT horth k]

/-- Exact equality between physical `jointSumRate` and `powerSumRate`. -/
theorem jointSumRate_eq_powerSumRate (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ)
    (γ_g : ℂ) (paX : Fin g.M → Fin g.N → ℝ) (σSq : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1) :
    jointSumRate g userXY γ_g paX σSq w δM δT =
      powerSumRate (passChannelMatrix g userXY γ_g paX)
        (scheduledWaveguide g.hM δM) (scheduledSlot g.hT δT)
        (scheduledActiveUser g δM δT) σSq w := by
  rw [jointSumRate_def, sumRate_def, powerSumRate_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [userRate_def, powerUserRate_def,
    userSinr_eq_activeDiv g userXY γ_g paX σSq w δM δT hδM hδT horth k]

/-- Equivalence between `IsMinRateFeasible` and `paMinRateFeasible` (`C2`). -/
theorem isMinRateFeasible_iff_paMinRateFeasible (g : PassGeometry)
    (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ) (paX : Fin g.M → Fin g.N → ℝ)
    (σSq R_min : ℝ) (w : Fin g.numUsers → Fin g.M → ℂ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ)
    (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1) :
    IsMinRateFeasible (passChannelMatrix g userXY γ_g paX)
        (scheduledWaveguide g.hM δM) (scheduledSlot g.hT δT)
        (scheduledActiveUser g δM δT) σSq R_min w ↔
      paMinRateFeasible g userXY γ_g σSq R_min w δM δT paX := by
  rw [isMinRateFeasible_def, paMinRateFeasible_def]
  refine forall_congr' fun k => ?_
  rw [userRate_def, powerUserRate_def,
    userSinr_eq_activeDiv g userXY γ_g paX σSq w δM δT hδM hδT horth k]

/-- Under an orthogonal binary schedule, per-slot power `powerBudgetLeft` collapses to
`\sum_m \|w_{\kappa(m,t), m}\|^2`. -/
theorem powerBudgetLeft_eq_active (g : PassGeometry) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ)
    (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1)
    (t : Fin g.T) :
    powerBudgetLeft g.numUsers g.M g.T w δM δT t =
      ∑ m : Fin g.M, ‖w (scheduledActiveUser g δM δT m t) m‖ ^ 2 := by
  rw [powerBudgetLeft_def]
  refine Finset.sum_congr rfl fun m _ => ?_
  set u₀ := scheduledActiveUser g δM δT m t
  have hu₀_eq : u₀ = passScheduleEquiv g δM δT hδM hδT horth (m, t) :=
    scheduledActiveUser_eq_equiv g δM δT hδM hδT horth m t
  have hspec := passScheduleEquiv_spec g δM δT hδM hδT horth m t
  rw [← hu₀_eq] at hspec
  have hM01 := ((isBinaryBipartiteAssign_def g.numUsers g.M g.T δM).mp hδM).1
  have hT01 := ((isBinaryBipartiteAssign_def g.numUsers g.T g.M δT).mp
    ((isBinarySlotAssign_iff_bipartite g.numUsers g.M g.T δT).mp hδT)).1
  rw [Finset.sum_eq_single u₀]
  · rw [precodingVec_apply, hspec.1, hspec.2]; simp
  · intro u _ hne
    have hnot : ¬ (δM u m = 1 ∧ δT u t = 1) := fun hu => by
      apply hne
      rw [hu₀_eq]
      exact ((passScheduleEquiv_eq_iff g δM δT hδM hδT horth m t u).mpr hu).symm
    rw [precodingVec_apply]
    rcases hM01 u m with h0 | h1
    · rw [h0]; simp
    · rcases hT01 u t with h0' | h1'
      · rw [h0']; simp
      · exact False.elim (hnot ⟨h1, h1'⟩)
  · exact fun hmem => False.elim (hmem (Finset.mem_univ _))

/-- Equivalence between `IsPowerBudgetFeasible` and constraint `C3` in `IsJointFeasible`. -/
theorem isPowerBudgetFeasible_iff_powerBudgetLeft (g : PassGeometry)
    (w : Fin g.numUsers → Fin g.M → ℂ) (δM : Fin g.numUsers → Fin g.M → ℝ)
    (δT : Fin g.numUsers → Fin g.T → ℝ)
    (hδM : IsBinaryBipartiteAssign g.numUsers g.M g.T δM)
    (hδT : IsBinarySlotAssign g.numUsers g.M g.T δT)
    (horth : ∀ m : Fin g.M, ∀ t : Fin g.T, (∑ u : Fin g.numUsers, δM u m * δT u t) ≤ 1)
    (P : ℝ) :
    IsPowerBudgetFeasible (scheduledActiveUser g δM δT) P w ↔
      ∀ t : Fin g.T, powerBudgetLeft g.numUsers g.M g.T w δM δT t ≤ P := by
  rw [isPowerBudgetFeasible_def]
  refine forall_congr' fun t => ?_
  rw [powerBudgetLeft_eq_active g w δM δT hδM hδT horth t]

/-- Full characterization of `IsJointFeasible` in terms of sequential PA positions (`C1`),
`IsMinRateFeasible` (`C2`), `IsPowerBudgetFeasible` (`C3`), and orthogonal binary scheduling. -/
theorem isJointFeasible_iff_powerConstraints (g : PassGeometry)
    (userXY : Fin g.numUsers → Fin 2 → ℝ) (γ_g : ℂ) (σSq P R_min : ℝ)
    (paX : Fin g.M → Fin g.N → ℝ) (w : Fin g.numUsers → Fin g.M → ℂ)
    (δM : Fin g.numUsers → Fin g.M → ℝ) (δT : Fin g.numUsers → Fin g.T → ℝ) :
    IsJointFeasible g userXY γ_g σSq P R_min paX w δM δT ↔
      (∀ m : Fin g.M, IsSeqPositions g.N (g.paLength m) g.D (paX m)) ∧
      IsBinaryBipartiteAssign g.numUsers g.M g.T δM ∧
      IsBinarySlotAssign g.numUsers g.M g.T δT ∧
      (∀ m : Fin g.M, ∀ t : Fin g.T, ∑ k : Fin g.numUsers, δM k m * δT k t = 1) ∧
      IsMinRateFeasible (passChannelMatrix g userXY γ_g paX)
        (scheduledWaveguide g.hM δM) (scheduledSlot g.hT δT)
        (scheduledActiveUser g δM δT) σSq R_min w ∧
      IsPowerBudgetFeasible (scheduledActiveUser g δM δT) P w := by
  rw [isJointFeasible_def]
  constructor
  · rintro ⟨hC1, hC2, hC3, hδM, hδT, horth⟩
    have horth_le : ∀ m t, (∑ k : Fin g.numUsers, δM k m * δT k t) ≤ 1 := fun m t => (horth m t).le
    refine ⟨hC1, hδM, hδT, horth, ?_, ?_⟩
    · exact (isMinRateFeasible_iff_paMinRateFeasible g userXY γ_g paX σSq R_min w δM δT
        hδM hδT horth_le).mpr fun k => hC2 k
    · exact (isPowerBudgetFeasible_iff_powerBudgetLeft g w δM δT hδM hδT horth_le P).mpr hC3
  · rintro ⟨hC1, hδM, hδT, horth, hmin, hpow⟩
    have horth_le : ∀ m t, (∑ k : Fin g.numUsers, δM k m * δT k t) ≤ 1 := fun m t => (horth m t).le
    have hC2 := (isMinRateFeasible_iff_paMinRateFeasible g userXY γ_g paX σSq R_min w δM δT
      hδM hδT horth_le).mp hmin
    have hC3 := (isPowerBudgetFeasible_iff_powerBudgetLeft g w δM δT hδM hδT horth_le P).mp hpow
    exact ⟨hC1, (paMinRateFeasible_def g userXY γ_g σSq R_min w δM δT paX).mp hC2,
      hC3, hδM, hδT, horth⟩

/-! ### Geometric Distance Bridge to Hierarchical User Scheduling -/

/-- Matrix of user-to-waveguide Euclidean distances `d_{k,m}` for waveguide-user pairing and
in-slot user selection. -/
noncomputable def passWaveguideDistMatrix (g : PassGeometry)
    (userXY : Fin g.numUsers → Fin 2 → ℝ) (k : Fin g.numUsers) (m : Fin g.M) : ℝ :=
  userWaveguideDist g (userXY k 0) (userXY k 1) m

/-- Definitional simplification for `passWaveguideDistMatrix`. -/
@[simp, grind =]
theorem passWaveguideDistMatrix_apply (g : PassGeometry)
    (userXY : Fin g.numUsers → Fin 2 → ℝ) (k : Fin g.numUsers) (m : Fin g.M) :
    passWaveguideDistMatrix g userXY k m = userWaveguideDist g (userXY k 0) (userXY k 1) m := rfl

/-- Euclidean distance `d_{i,k}` between users `i` and `k` on the `x`-`y` ground plane. -/
noncomputable def passUserDist2D {K : ℕ} (userXY : Fin K → Fin 2 → ℝ) (i k : Fin K) : ℝ :=
  dist ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (userXY i))
    ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (userXY k))

/-- Definitional simplification for `passUserDist2D`. -/
@[simp, grind =]
theorem passUserDist2D_apply {K : ℕ} (userXY : Fin K → Fin 2 → ℝ) (i k : Fin K) :
    passUserDist2D userXY i k =
      dist ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (userXY i))
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (userXY k)) := rfl

/-- Strict positivity of every user-to-waveguide distance `passWaveguideDistMatrix g userXY k m`. -/
theorem passWaveguideDistMatrix_pos (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ)
    (k : Fin g.numUsers) (m : Fin g.M) : 0 < passWaveguideDistMatrix g userXY k m := by
  rw [passWaveguideDistMatrix_apply]
  obtain ⟨x_mn, _, hx⟩ := exists_paPos_dist_eq_userWaveguideDist g (userXY k 0) (userXY k 1) m
  rw [← hx]
  exact userPaDist_pos g (userXY k 0) (userXY k 1) m x_mn

/-- Strict positivity of inter-user distance `passUserDist2D userXY i k` whenever users `i` and
`k` occupy distinct ground locations. -/
theorem passUserDist2D_pos_of_ne {K : ℕ} (userXY : Fin K → Fin 2 → ℝ)
    {i k : Fin K} (hxy : userXY i ≠ userXY k) : 0 < passUserDist2D userXY i k := by
  rw [passUserDist2D_apply, dist_pos]
  intro hEq
  exact hxy ((WithLp.equiv 2 (Fin 2 → ℝ)).symm.injective hEq)

/-- Waveguide-user pairing relaxation bridge: any optimal relaxed solution `δ'` for the squared
physical distance matrix `d_{k,m}^2` lower-bounds every binary pairing `δ`, while
`waveguidePairingAlg` yields a feasible binary pairing. -/
theorem husPairing_relaxation_le (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ)
    {δ' : Fin g.numUsers → Fin g.M → ℝ}
    (hmin : ∀ η, IsRelaxedBipartiteAssign g.numUsers g.M g.T η →
      pairingObj (fun k m => (passWaveguideDistMatrix g userXY k m) ^ 2) δ' ≤
        pairingObj (fun k m => (passWaveguideDistMatrix g userXY k m) ^ 2) η)
    {δ : Fin g.numUsers → Fin g.M → ℝ}
    (hδ : IsBinaryBipartiteAssign g.numUsers g.M g.T δ) :
    pairingObj (fun k m => (passWaveguideDistMatrix g userXY k m) ^ 2) δ' ≤
      pairingObj (fun k m => (passWaveguideDistMatrix g userXY k m) ^ 2) δ ∧
      IsBinaryBipartiteAssign g.numUsers g.M g.T
        (waveguidePairingAlg g.numUsers g.M g.T δ') :=
  ⟨pairingObj_relaxation_le _ hmin hδ,
    isBinaryBipartiteAssign_waveguidePairingAlg g.numUsers_def g.hM δ'⟩

/-- In-slot user selection SCA convergence bridge on physical PASS distances: whenever all users
occupy distinct ground positions and noise `0 < \sigma^2`, the SCA iterates for any waveguide
pairing `m_of` converge monotonically to a finite limit and round to a feasible binary slot
assignment via `inSlotSelectionAlg`. -/
theorem husSlotSelection_sca_converges (g : PassGeometry) (userXY : Fin g.numUsers → Fin 2 → ℝ)
    (hdistinct : Pairwise fun i k => userXY i ≠ userXY k) (m_of : Fin g.numUsers → Fin g.M)
    {σSq : ℝ} (hσ : 0 < σSq) (δSeq : ℕ → Fin g.numUsers → Fin g.T → ℝ)
    (hfeas : ∀ n, IsRelaxedSlotAssign g.numUsers g.M g.T (δSeq n))
    (hstep : ∀ n,
      let dWg := fun k => passWaveguideDistMatrix g userXY k (m_of k)
      let dUser := passUserDist2D userXY
      slotSumSurrogateObj g.T dWg dUser σSq (δSeq n) (δSeq n) ≤
        slotSumSurrogateObj g.T dWg dUser σSq (δSeq (n + 1)) (δSeq n)) :
    let dWg := fun k => passWaveguideDistMatrix g userXY k (m_of k)
    let dUser := passUserDist2D userXY
    Monotone (fun n => slotSumObj g.T dWg dUser σSq (δSeq n)) ∧
    (∃ L : ℝ, Filter.Tendsto (fun n => slotSumObj g.T dWg dUser σSq (δSeq n))
      Filter.atTop (nhds L)) ∧
    ∀ n, IsBinarySlotAssign g.numUsers g.M g.T
      (inSlotSelectionAlg g.numUsers g.M g.T (δSeq n)) := by
  dsimp only
  let dWg := fun k => passWaveguideDistMatrix g userXY k (m_of k)
  let dUser := passUserDist2D userXY
  have hdWg : ∀ k, 0 < dWg k := fun k => passWaveguideDistMatrix_pos g userXY k (m_of k)
  have hdUser : ∀ i k, i ≠ k → 0 < dUser i k := fun i k hik =>
    passUserDist2D_pos_of_ne userXY (hdistinct hik)
  refine ⟨slotSumObj_sca_monotone g.T dWg dUser σSq δSeq hdWg hσ hdUser hfeas hstep,
    slotSumObj_sca_converges g.T g.hT dWg dUser σSq δSeq hdWg hσ hdUser hfeas hstep,
    fun n => isBinarySlotAssign_inSlotSelectionAlg g.numUsers_def g.hT (δSeq n)⟩

/-- Stationary-point convergence of Algorithm 2 on physical PASS distances: whenever all users
occupy distinct ground positions, `0 < \sigma^2`, and each SCA iterate maximizes the concave
surrogate `slotSumSurrogateObj` over `IsRelaxedSlotAssign`, the objective ascends monotonically to
a finite limit `L`, a convergent subsequence exists in the compact relaxed polytope, and every
cluster point `\delta^*` satisfies the first-order stationarity inequality
`∀ η, IsRelaxedSlotAssign ... η → fderiv ℝ (slotSumObj ...) δ* (η - δ*) ≤ 0`. -/
theorem husSlotSelection_sca_stationary_limit (g : PassGeometry)
    (userXY : Fin g.numUsers → Fin 2 → ℝ)
    (hdistinct : Pairwise fun i k => userXY i ≠ userXY k) (m_of : Fin g.numUsers → Fin g.M)
    {σSq : ℝ} (hσ : 0 < σSq) (δSeq : ℕ → Fin g.numUsers → Fin g.T → ℝ)
    (hfeas : ∀ n, IsRelaxedSlotAssign g.numUsers g.M g.T (δSeq n))
    (hmax : ∀ n η, IsRelaxedSlotAssign g.numUsers g.M g.T η →
      let dWg := fun k => passWaveguideDistMatrix g userXY k (m_of k)
      let dUser := passUserDist2D userXY
      slotSumSurrogateObj g.T dWg dUser σSq η (δSeq n) ≤
        slotSumSurrogateObj g.T dWg dUser σSq (δSeq (n + 1)) (δSeq n)) :
    let dWg := fun k => passWaveguideDistMatrix g userXY k (m_of k)
    let dUser := passUserDist2D userXY
    Monotone (fun n => slotSumObj g.T dWg dUser σSq (δSeq n)) ∧
    (∃ L : ℝ, Filter.Tendsto (fun n => slotSumObj g.T dWg dUser σSq (δSeq n))
      Filter.atTop (nhds L) ∧
      (∃ δStar : Fin g.numUsers → Fin g.T → ℝ,
        IsRelaxedSlotAssign g.numUsers g.M g.T δStar ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Filter.Tendsto (δSeq ∘ φ) Filter.atTop (nhds δStar)) ∧
      ∀ δStar : Fin g.numUsers → Fin g.T → ℝ, MapClusterPt δStar Filter.atTop δSeq →
        IsRelaxedSlotAssign g.numUsers g.M g.T δStar ∧
        slotSumObj g.T dWg dUser σSq δStar = L ∧
        (∀ η, IsRelaxedSlotAssign g.numUsers g.M g.T η →
          slotSumSurrogateObj g.T dWg dUser σSq η δStar ≤
            slotSumSurrogateObj g.T dWg dUser σSq δStar δStar) ∧
        (∀ η, IsRelaxedSlotAssign g.numUsers g.M g.T η →
          fderiv ℝ (fun δ' => slotSumObj g.T dWg dUser σSq δ') δStar (η - δStar) ≤ 0)) :=
  slotSumObj_sca_stationary_limit g.T g.hT
    (fun k => passWaveguideDistMatrix g userXY k (m_of k)) (passUserDist2D userXY) σSq δSeq
    (fun k => passWaveguideDistMatrix_pos g userXY k (m_of k)) hσ
    (fun _ _ hik => passUserDist2D_pos_of_ne userXY (hdistinct hik)) hfeas hmax

/-! ### Composite Power-Allocation Surrogate Tightness (Section III-C.2) -/

/-- Full SCA power-allocation surrogate objective (including the Lagrangian dual constant offset at
`w₀`) so that `powerScaTotalSurrogate ... w₀ w₀ = powerSumRate ... w₀`. -/
noncomputable def powerScaTotalSurrogate {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq : ℝ) (w w₀ : Fin K → Fin M → ℂ) : ℝ :=
  (∑ k : Fin K,
    ((1 / (T : ℝ)) * Real.logb 2 (1 + activeSigPow H m_of w₀ k /
        activeInterfPlusNoise H m_of t_of κ σSq w₀ k) -
      (activeSigPow H m_of w₀ k / activeInterfPlusNoise H m_of t_of κ σSq w₀ k) /
        ((T : ℝ) * Real.log 2))) +
    powerScaObj H m_of t_of κ σSq w w₀
      (fun k => activeSigPow H m_of w₀ k / activeInterfPlusNoise H m_of t_of κ σSq w₀ k)
      (fun k => Real.sqrt (activeSigPow H m_of w₀ k) /
        (activeSigPow H m_of w₀ k + activeInterfPlusNoise H m_of t_of κ σSq w₀ k))

/-- Definitional unfolding lemma for `powerScaTotalSurrogate`. -/
theorem powerScaTotalSurrogate_def {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq : ℝ) (w w₀ : Fin K → Fin M → ℂ) :
    powerScaTotalSurrogate H m_of t_of κ σSq w w₀ =
      (∑ k : Fin K,
        ((1 / (T : ℝ)) * Real.logb 2 (1 + activeSigPow H m_of w₀ k /
            activeInterfPlusNoise H m_of t_of κ σSq w₀ k) -
          (activeSigPow H m_of w₀ k / activeInterfPlusNoise H m_of t_of κ σSq w₀ k) /
            ((T : ℝ) * Real.log 2))) +
        powerScaObj H m_of t_of κ σSq w w₀
          (fun k => activeSigPow H m_of w₀ k / activeInterfPlusNoise H m_of t_of κ σSq w₀ k)
          (fun k => Real.sqrt (activeSigPow H m_of w₀ k) /
            (activeSigPow H m_of w₀ k + activeInterfPlusNoise H m_of t_of κ σSq w₀ k)) := rfl

private lemma activeSigPow_nonneg_ao {K M : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (w : Fin K → Fin M → ℂ) (k : Fin K) :
    0 ≤ activeSigPow H m_of w k := by
  rw [activeSigPow_def]; exact sq_nonneg _

private lemma activeInterfPlusNoise_pos_ao {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    {σSq : ℝ} (hσ : 0 < σSq) (w : Fin K → Fin M → ℂ) (k : Fin K) :
    0 < activeInterfPlusNoise H m_of t_of κ σSq w k := by
  rw [activeInterfPlusNoise_def]
  linarith [sq_nonneg ‖∑ i ∈ Finset.univ.erase (m_of k), H k i * w (κ i (t_of k)) i‖]

/-- Value tightness: at `w = w₀`, `powerScaTotalSurrogate` equals `powerSumRate`. -/
@[simp]
theorem powerScaTotalSurrogate_self {K M T : ℕ} (hT : 0 < T) (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    {σSq : ℝ} (hσ : 0 < σSq) (w₀ : Fin K → Fin M → ℂ) :
    powerScaTotalSurrogate H m_of t_of κ σSq w₀ w₀ =
      powerSumRate H m_of t_of κ σSq w₀ := by
  rw [powerScaTotalSurrogate_def, powerSumRate_def, powerScaObj_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [powerUserRate_def, sqrtPowerSurrogate_self]
  set a := activeSigPow H m_of w₀ k
  set b := activeInterfPlusNoise H m_of t_of κ σSq w₀ k
  have ha : 0 ≤ a := activeSigPow_nonneg_ao H m_of w₀ k
  have hb : 0 < b := activeInterfPlusNoise_pos_ao H m_of t_of κ hσ w₀ k
  have hquad : 2 * (Real.sqrt a / (a + b)) * Real.sqrt a -
      (Real.sqrt a / (a + b)) ^ 2 * (a + b) = a / (a + b) :=
    (theorem2_quadratic_transform_eq ha hb rfl).symm
  have hsig : sigPow (H k (m_of k)) (w₀ k (m_of k)) = a := rfl
  have hdual := theorem1_dual_transform_eq (K := 1) hT (fun _ => ha) (fun _ => hb)
    (a := fun _ => a) (b := fun _ => b) (ν := fun _ => a / b) (fun _ => rfl)
  simp only [Fin.sum_univ_one, dualTransformSum_def, dualTransformTerm_def] at hdual
  rw [hsig, hquad, div_mul_div_comm]
  linear_combination -hdual

/-- Global lower-bound property: `powerScaTotalSurrogate` minorizes `powerSumRate` for all `w`. -/
theorem powerScaTotalSurrogate_le {K M T : ℕ} (hT : 0 < T) (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (hH : ∀ k, H k (m_of k) ≠ 0) {σSq : ℝ} (hσ : 0 < σSq) (w w₀ : Fin K → Fin M → ℂ)
    (hw₀ : ∀ k, w₀ k (m_of k) ≠ 0) :
    powerScaTotalSurrogate H m_of t_of κ σSq w w₀ ≤
      powerSumRate H m_of t_of κ σSq w := by
  rw [powerScaTotalSurrogate_def, powerSumRate_def, powerScaObj_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  set a₀ := activeSigPow H m_of w₀ k
  set b₀ := activeInterfPlusNoise H m_of t_of κ σSq w₀ k
  set a := activeSigPow H m_of w k
  set b := activeInterfPlusNoise H m_of t_of κ σSq w k
  set ν := a₀ / b₀
  set y := Real.sqrt a₀ / (a₀ + b₀)
  have ha₀ : 0 ≤ a₀ := activeSigPow_nonneg_ao H m_of w₀ k
  have hb₀ : 0 < b₀ := activeInterfPlusNoise_pos_ao H m_of t_of κ hσ w₀ k
  have ha : 0 ≤ a := activeSigPow_nonneg_ao H m_of w k
  have hb : 0 < b := activeInterfPlusNoise_pos_ao H m_of t_of κ hσ w k
  have hν_nn : 0 ≤ ν := div_nonneg ha₀ hb₀.le
  have hy_nn : 0 ≤ y := div_nonneg (Real.sqrt_nonneg _) (add_pos_of_nonneg_of_pos ha₀ hb₀).le
  have hden : 0 < (T : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.mpr hT) (Real.log_pos (by norm_num))
  have hsqrt_le : sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k)) ≤
      Real.sqrt a := sqrtPowerSurrogate_le (hH k) (hw₀ k) (w k (m_of k))
  have hquad_le : 2 * y * sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k)) -
      y ^ 2 * (a + b) ≤ a / (a + b) := by
    calc 2 * y * sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k)) -
          y ^ 2 * (a + b)
        ≤ 2 * y * Real.sqrt a - y ^ 2 * (a + b) := by gcongr
      _ ≤ a / (a + b) := theorem2_quadratic_transform_le ha hb y
  have hdual_le := theorem1_dual_transform_le hT ha hb (by linarith : -1 < ν)
  rw [dualTransformTerm_def] at hdual_le
  rw [powerUserRate_def]
  calc (1 / (T : ℝ) * Real.logb 2 (1 + ν) - ν / ((T : ℝ) * Real.log 2)) +
        (1 + ν) / ((T : ℝ) * Real.log 2) *
          (2 * y * sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k)) -
            y ^ 2 * (a + b))
      ≤ (1 / (T : ℝ) * Real.logb 2 (1 + ν) - ν / ((T : ℝ) * Real.log 2)) +
          (1 + ν) / ((T : ℝ) * Real.log 2) * (a / (a + b)) := by gcongr
    _ = 1 / (T : ℝ) * Real.logb 2 (1 + ν) - ν / ((T : ℝ) * Real.log 2) +
          (1 + ν) * a / ((T : ℝ) * Real.log 2 * (a + b)) := by rw [← div_mul_div_comm]
    _ ≤ 1 / (T : ℝ) * Real.logb 2 (1 + a / b) := hdual_le

private noncomputable def coordCLM {K M : ℕ} (k : Fin K) (m : Fin M) :
    (Fin K → Fin M → ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℂ) m).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => Fin M → ℂ) k)

private noncomputable def activeInterfCLM {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (k : Fin K) : (Fin K → Fin M → ℂ) →L[ℝ] ℂ where
  toFun w := ∑ i ∈ Finset.univ.erase (m_of k), H k i * w (κ i (t_of k)) i
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  cont := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact (continuous_apply i).comp (continuous_apply (κ i (t_of k)))

private lemma hasFDerivAt_comp_clm {E F G : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    {g : F → G} {g' : F →L[ℝ] G} (L : E →L[ℝ] F) {x : E}
    (hg : HasFDerivAt g g' (L x)) :
    HasFDerivAt (fun w => g (L w)) (g'.comp L) x := by
  refine HasFDerivAt.of_isLittleOTVS ?_
  have h1 := (hg.isLittleOTVS.comp_tendsto L.continuous.continuousAt.tendsto).congr
    (fun x' : E => show g (L x') - g (L x) - g' (L x' - L x) =
        g (L x') - g (L x) - (g'.comp L) (x' - x) by simp [L.map_sub])
    (fun x' : E => show L x' - L x = L (x' - x) by rw [L.map_sub])
  exact h1.trans_isBigOTVS
    (L.isBigOTVS_fun_comp (l := 𝓝 x) (f := fun x' : E => x' - x))

private lemma hasDerivAt_logb2_pos_ao {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.logb 2) (1 / (Real.log 2 * x)) x := by
  have hfun : Real.logb 2 = fun y => (Real.log 2)⁻¹ * Real.log y :=
    funext fun y => by simp [Real.logb, div_eq_inv_mul]
  rw [hfun]
  convert (Real.hasDerivAt_log hx.ne').const_mul (Real.log 2)⁻¹ using 1
  ring

private lemma hasFDerivAt_activeSigPow_and_surr {K M : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (w₀ : Fin K → Fin M → ℂ) (k : Fin K)
    (hc : H k (m_of k) ≠ 0) (hw : w₀ k (m_of k) ≠ 0) :
    ∃ (da : (Fin K → Fin M → ℂ) →L[ℝ] ℝ),
      HasFDerivAt (fun w => activeSigPow H m_of w k) da w₀ ∧
      HasFDerivAt (fun w => powerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k))) da w₀ ∧
      HasFDerivAt (fun w => Real.sqrt (activeSigPow H m_of w k))
        ((1 / (2 * Real.sqrt (activeSigPow H m_of w₀ k))) • da) w₀ ∧
      HasFDerivAt (fun w => sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k)))
        ((1 / (2 * Real.sqrt (activeSigPow H m_of w₀ k))) • da) w₀ := by
  obtain ⟨fa, hfa_sig, hfa_pow⟩ := hasFDerivAt_power_eq (H k (m_of k)) (w₀ k (m_of k))
  obtain ⟨fs, hfs_sig, hfs_surr⟩ := hasFDerivAt_sqrtPower_eq hc hw
  have ha_pos : 0 < sigPow (H k (m_of k)) (w₀ k (m_of k)) := sigPow_pos hc hw
  have hfs_eq : fs = (1 / (2 * Real.sqrt (sigPow (H k (m_of k)) (w₀ k (m_of k))))) • fa := by
    have hsqrt := hfa_sig.sqrt ha_pos.ne'
    have huniq := hfs_sig.unique hsqrt
    simpa [one_div] using huniq
  let L := coordCLM k (m_of k)
  have hL_eval : ∀ w, L w = w k (m_of k) := fun _ => rfl
  have ha_eq : activeSigPow H m_of w₀ k = sigPow (H k (m_of k)) (w₀ k (m_of k)) := by
    rw [activeSigPow_def, sigPow_def]
  have hfun_sig : (fun w => activeSigPow H m_of w k) =
      fun w => sigPow (H k (m_of k)) (L w) := by
    ext w; rw [activeSigPow_def, sigPow_def, hL_eval]
  have hfun_sqrt : (fun w => Real.sqrt (activeSigPow H m_of w k)) =
      fun w => Real.sqrt (sigPow (H k (m_of k)) (L w)) := by
    ext w; rw [activeSigPow_def, sigPow_def, hL_eval]
  refine ⟨fa.comp L, ?_, ?_, ?_, ?_⟩
  · rw [hfun_sig]; exact hasFDerivAt_comp_clm L hfa_sig
  · exact hasFDerivAt_comp_clm L hfa_pow
  · rw [ha_eq, ← ContinuousLinearMap.smul_comp, ← hfs_eq, hfun_sqrt]
    exact hasFDerivAt_comp_clm L hfs_sig
  · rw [ha_eq, ← ContinuousLinearMap.smul_comp, ← hfs_eq]
    exact hasFDerivAt_comp_clm L hfs_surr

private lemma hasFDerivAt_activeInterf {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq : ℝ) (w₀ : Fin K → Fin M → ℂ) (k : Fin K) :
    ∃ db : (Fin K → Fin M → ℂ) →L[ℝ] ℝ,
      HasFDerivAt (fun w => activeInterfPlusNoise H m_of t_of κ σSq w k) db w₀ := by
  let L := activeInterfCLM H m_of t_of κ k
  obtain ⟨f', hf', _⟩ := hasFDerivAt_power_eq 1 (L w₀)
  refine ⟨f'.comp L, ?_⟩
  have hfun : (fun w => activeInterfPlusNoise H m_of t_of κ σSq w k) =
      fun w => sigPow 1 (L w) + σSq := by
    ext w
    simp [activeInterfPlusNoise_def, sigPow_def, L, activeInterfCLM]
  rw [hfun]
  exact (hasFDerivAt_comp_clm L hf').add_const σSq

/-- Composite first-order local tightness for the power-allocation SCA subproblem: at any
operating point `w₀` with nonvanishing channels `H k (m_of k) ≠ 0`, nonvanishing active weights
`w₀ k (m_of k) ≠ 0`, `0 < T`, and `0 < \sigma^2`, `powerSumRate` and `powerScaTotalSurrogate`
share the exact same real Fréchet derivative at `w₀`. -/
theorem hasFDerivAt_powerScaTotalSurrogate_eq {K M T : ℕ} (hT : 0 < T) (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (hH : ∀ k, H k (m_of k) ≠ 0) {σSq : ℝ} (hσ : 0 < σSq) (w₀ : Fin K → Fin M → ℂ)
    (hw₀ : ∀ k, w₀ k (m_of k) ≠ 0) :
    ∃ f' : (Fin K → Fin M → ℂ) →L[ℝ] ℝ,
      HasFDerivAt (fun w => powerSumRate H m_of t_of κ σSq w) f' w₀ ∧
      HasFDerivAt (fun w => powerScaTotalSurrogate H m_of t_of κ σSq w w₀) f' w₀ := by
  choose da hda using fun k =>
    hasFDerivAt_activeSigPow_and_surr H m_of w₀ k (hH k) (hw₀ k)
  choose db hdb using fun k => hasFDerivAt_activeInterf H m_of t_of κ σSq w₀ k
  have hterm : ∀ k : Fin K, ∃ fk : (Fin K → Fin M → ℂ) →L[ℝ] ℝ,
      HasFDerivAt (fun w => powerUserRate T (activeSigPow H m_of w k)
        (activeInterfPlusNoise H m_of t_of κ σSq w k)) fk w₀ ∧
      HasFDerivAt (fun w => ((1 + activeSigPow H m_of w₀ k /
          activeInterfPlusNoise H m_of t_of κ σSq w₀ k) / ((T : ℝ) * Real.log 2)) *
        (2 * (Real.sqrt (activeSigPow H m_of w₀ k) /
          (activeSigPow H m_of w₀ k + activeInterfPlusNoise H m_of t_of κ σSq w₀ k)) *
          sqrtPowerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k)) -
        (Real.sqrt (activeSigPow H m_of w₀ k) /
          (activeSigPow H m_of w₀ k + activeInterfPlusNoise H m_of t_of κ σSq w₀ k)) ^ 2 *
          (activeSigPow H m_of w k + activeInterfPlusNoise H m_of t_of κ σSq w k))) fk w₀ := by
    intro k
    set a₀ := activeSigPow H m_of w₀ k
    set b₀ := activeInterfPlusNoise H m_of t_of κ σSq w₀ k
    set ν := a₀ / b₀
    set y := Real.sqrt a₀ / (a₀ + b₀)
    have ha₀_pos : 0 < a₀ := by
      dsimp only [a₀]
      rw [activeSigPow_def]
      exact sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (hH k) (hw₀ k)))
    have hb₀_pos : 0 < b₀ := activeInterfPlusNoise_pos_ao H m_of t_of κ hσ w₀ k
    have hab₀_pos : 0 < a₀ + b₀ := add_pos ha₀_pos hb₀_pos
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    let ca : ℝ := 1 / ((T : ℝ) * Real.log 2 * (a₀ + b₀))
    let cb : ℝ := -a₀ / ((T : ℝ) * Real.log 2 * b₀ * (a₀ + b₀))
    refine ⟨ca • da k + cb • db k, ?_, ?_⟩
    · have ha_f := (hda k).1
      have hb_f := hdb k
      have hlog1 := (hasDerivAt_logb2_pos_ao hab₀_pos).comp_hasFDerivAt w₀ (ha_f.add hb_f)
      have hlog2d := (hasDerivAt_logb2_pos_ao hb₀_pos).comp_hasFDerivAt w₀ hb_f
      have hrate := (hlog1.sub hlog2d).const_mul (1 / (T : ℝ))
      have hnhds : ∀ᶠ w in 𝓝 w₀, 0 < activeInterfPlusNoise H m_of t_of κ σSq w k :=
        Filter.Eventually.of_forall fun _ => activeInterfPlusNoise_pos_ao H m_of t_of κ hσ _ k
      have hcongr : (fun w => powerUserRate T (activeSigPow H m_of w k)
          (activeInterfPlusNoise H m_of t_of κ σSq w k)) =ᶠ[𝓝 w₀]
          fun w => (1 / (T : ℝ)) *
            (Real.logb 2 (activeSigPow H m_of w k + activeInterfPlusNoise H m_of t_of κ σSq w k) -
              Real.logb 2 (activeInterfPlusNoise H m_of t_of κ σSq w k)) := by
        filter_upwards [hnhds] with w hw
        have ha_nn : 0 ≤ activeSigPow H m_of w k := activeSigPow_nonneg_ao H m_of w k
        have h1 : 1 + activeSigPow H m_of w k / activeInterfPlusNoise H m_of t_of κ σSq w k =
            (activeSigPow H m_of w k + activeInterfPlusNoise H m_of t_of κ σSq w k) /
              activeInterfPlusNoise H m_of t_of κ σSq w k := by field_simp [hw.ne']; ring
        rw [powerUserRate_def, h1, Real.logb_div (add_pos_of_nonneg_of_pos ha_nn hw).ne' hw.ne']
      have hf_eq : (1 / (T : ℝ)) •
          ((1 / (Real.log 2 * (a₀ + b₀))) • (da k + db k) -
            (1 / (Real.log 2 * b₀)) • db k) = ca • da k + cb • db k := by
        ext v
        simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, ca, cb]
        field_simp [hT_ne, hlog2, hb₀_pos.ne', hab₀_pos.ne']
        ring
      rw [← hf_eq]
      exact hrate.congr_of_eventuallyEq hcongr
    · have hs_f := (hda k).2.2.2
      have ha_f := (hda k).1
      have hb_f := hdb k
      have hcomb := ((hs_f.const_mul (2 * y)).sub ((ha_f.add hb_f).const_mul (y ^ 2))).const_mul
        ((1 + ν) / ((T : ℝ) * Real.log 2))
      have hf_eq : ((1 + ν) / ((T : ℝ) * Real.log 2)) •
          ((2 * y) • ((1 / (2 * Real.sqrt a₀)) • da k) - (y ^ 2) • (da k + db k)) =
          ca • da k + cb • db k := by
        ext v
        simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, ca, cb, ν, y]
        have hsq : Real.sqrt a₀ ^ 2 = a₀ := Real.sq_sqrt ha₀_pos.le
        have hsqrt_ne : Real.sqrt a₀ ≠ 0 := (Real.sqrt_pos.mpr ha₀_pos).ne'
        field_simp [hT_ne, hlog2, hb₀_pos.ne', hab₀_pos.ne', hsqrt_ne]
        simp only [hsq]
        ring
      rw [← hf_eq]
      exact hcomb
  choose fk hfk using hterm
  refine ⟨∑ k : Fin K, fk k, ?_, ?_⟩
  · simpa only [powerSumRate_def] using
      HasFDerivAt.fun_sum fun k _ => (hfk k).1
  · have hobj := (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => (hfk k).2).const_add
      (∑ k : Fin K,
        ((1 / (T : ℝ)) * Real.logb 2 (1 + activeSigPow H m_of w₀ k /
            activeInterfPlusNoise H m_of t_of κ σSq w₀ k) -
          (activeSigPow H m_of w₀ k / activeInterfPlusNoise H m_of t_of κ σSq w₀ k) /
            ((T : ℝ) * Real.log 2)))
    simpa only [powerScaTotalSurrogate_def, powerScaObj_def] using hobj

/-- Equality of `fderiv` at `w₀` between `powerSumRate` and `powerScaTotalSurrogate`. -/
theorem fderiv_powerScaTotalSurrogate_eq {K M T : ℕ} (hT : 0 < T) (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (hH : ∀ k, H k (m_of k) ≠ 0) {σSq : ℝ} (hσ : 0 < σSq) (w₀ : Fin K → Fin M → ℂ)
    (hw₀ : ∀ k, w₀ k (m_of k) ≠ 0) :
    fderiv ℝ (fun w => powerSumRate H m_of t_of κ σSq w) w₀ =
      fderiv ℝ (fun w => powerScaTotalSurrogate H m_of t_of κ σSq w w₀) w₀ := by
  obtain ⟨f', h1, h2⟩ := hasFDerivAt_powerScaTotalSurrogate_eq hT H m_of t_of κ hH hσ w₀ hw₀
  rw [h1.fderiv, h2.fderiv]

/-- Composite first-order local tightness for the minimum-rate constraint (`\overline{C2}'`):
at any operating point `w₀`, the polynomial minimum-rate residual and its SCA convex surrogate
coincide in value and share the same real Fréchet derivative at `w₀`. -/
theorem hasFDerivAt_surrogateMinRate_eq {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq R_min : ℝ) (w₀ : Fin K → Fin M → ℂ) (k : Fin K) :
    (activeInterfPlusNoise H m_of t_of κ σSq w₀ k * (2 ^ ((T : ℝ) * R_min) - 1) -
        powerSurrogate (H k (m_of k)) (w₀ k (m_of k)) (w₀ k (m_of k)) =
      activeInterfPlusNoise H m_of t_of κ σSq w₀ k * (2 ^ ((T : ℝ) * R_min) - 1) -
        activeSigPow H m_of w₀ k) ∧
    ∃ f' : (Fin K → Fin M → ℂ) →L[ℝ] ℝ,
      HasFDerivAt (fun w => activeInterfPlusNoise H m_of t_of κ σSq w k *
        (2 ^ ((T : ℝ) * R_min) - 1) - activeSigPow H m_of w k) f' w₀ ∧
      HasFDerivAt (fun w => activeInterfPlusNoise H m_of t_of κ σSq w k *
        (2 ^ ((T : ℝ) * R_min) - 1) -
          powerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k))) f' w₀ := by
  refine ⟨by rw [powerSurrogate_self, activeSigPow_def, sigPow_def], ?_⟩
  obtain ⟨fa, hfa_sig, hfa_pow⟩ := hasFDerivAt_power_eq (H k (m_of k)) (w₀ k (m_of k))
  obtain ⟨db, hdb⟩ := hasFDerivAt_activeInterf H m_of t_of κ σSq w₀ k
  let L := coordCLM k (m_of k)
  have hL_eval : ∀ w, L w = w k (m_of k) := fun _ => rfl
  have hfun_sig : (fun w => activeSigPow H m_of w k) =
      fun w => sigPow (H k (m_of k)) (L w) := by
    ext w; rw [activeSigPow_def, sigPow_def, hL_eval]
  have ha1 : HasFDerivAt (fun w => activeSigPow H m_of w k) (fa.comp L) w₀ := by
    rw [hfun_sig]; exact hasFDerivAt_comp_clm L hfa_sig
  have ha2 : HasFDerivAt
      (fun w => powerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k))) (fa.comp L) w₀ :=
    hasFDerivAt_comp_clm L hfa_pow
  exact ⟨(2 ^ ((T : ℝ) * R_min) - 1) • db - fa.comp L,
    (hdb.mul_const (2 ^ ((T : ℝ) * R_min) - 1)).sub ha1,
    (hdb.mul_const (2 ^ ((T : ℝ) * R_min) - 1)).sub ha2⟩

/-- Equality of `fderiv` at `w₀` for the minimum-rate constraint `C2'` and surrogate
`\overline{C2}'`. -/
theorem fderiv_surrogateMinRate_eq {K M T : ℕ} (H : Fin K → Fin M → ℂ)
    (m_of : Fin K → Fin M) (t_of : Fin K → Fin T) (κ : Fin M → Fin T → Fin K)
    (σSq R_min : ℝ) (w₀ : Fin K → Fin M → ℂ) (k : Fin K) :
    fderiv ℝ (fun w => activeInterfPlusNoise H m_of t_of κ σSq w k *
        (2 ^ ((T : ℝ) * R_min) - 1) - activeSigPow H m_of w k) w₀ =
      fderiv ℝ (fun w => activeInterfPlusNoise H m_of t_of κ σSq w k *
        (2 ^ ((T : ℝ) * R_min) - 1) -
          powerSurrogate (H k (m_of k)) (w k (m_of k)) (w₀ k (m_of k))) w₀ := by
  obtain ⟨_, f', h1, h2⟩ := hasFDerivAt_surrogateMinRate_eq H m_of t_of κ σSq R_min w₀ k
  rw [h1.fderiv, h2.fderiv]

end Papers.arxiv_2605_29627
