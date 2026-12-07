module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Solanki, Nikolaus Vertovec, Yannik
   Schnitzer, Jasper Van Beers, Coen de Visser, Alessandro Abate, "Certified Approximate
   Reachability (CARe): Formal Error Bounds on Deep Learning of Reachable Sets",
   arXiv:2503.23912 (v1), https://arxiv.org/abs/2503.23912. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23912.ValueFunction

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bellman Optimality Principle, Autonomous Monotonicity, and Lipschitz Continuity

Formalization of the dynamic programming properties of the perturbed differential game value
functions `valueFun`, `valueFunStar`, `upperValueFun`, and `lowerValueFun`:

1. The Bellman optimality principle (`bellmanOptimality`, `bellmanOptimality_mul`) relating
   `valueFun f U D g c t T x` to the optimal short-horizon stopping/continuation game on
   `[t, t + σ]`.
2. Time monotonicity `valueFun f U D g c t T x ≤ valueFun f U D g c (t + σ) T x` under autonomous
   game dynamics `IsAutonomousGame f` (`valueFun_mono_time_of_autonomous` and
   `upperValueFun_le_shift_add_of_autonomous`).
3. Global Lipschitz continuity and joint continuity of `valueFun`, `valueFunStar`, `upperValueFun`,
   and `lowerValueFun` on `[t₀, T] × ℝ^m` (`abs_valueFun_sub_le`, `lipschitz_valueFun`,
   `continuousOn_valueFun`, `continuousOn_valueFunStar`, `continuousOn_upperValueFun`,
   `continuousOn_lowerValueFun`).

## Main declarations

* `Papers.«arxiv-2503.23912».bellmanOptimality`: Bellman optimality principle for `valueFun`.
* `Papers.«arxiv-2503.23912».valueFun_mono_time_of_autonomous`,
  `Papers.«arxiv-2503.23912».upperValueFun_le_shift_add_of_autonomous`: time monotonicity under
  autonomous dynamics.
* `Papers.«arxiv-2503.23912».abs_valueFun_sub_le`,
  `Papers.«arxiv-2503.23912».continuousOn_valueFun`: global Lipschitz continuity and space-time
  continuity of `valueFun`.

## Source correspondence

* `appedix.tex` (`\label{theorem_belman_optimality}`): `bellmanOptimality`.
* `appedix.tex` (`\label{lemma_value_func_monotonic}`): `valueFun_mono_time_of_autonomous`,
  `upperValueFun_le_shift_add_of_autonomous`.
* `appedix.tex` (`\label{lemma_lipschitz_value_fnc}`): `abs_valueFun_sub_le`,
  `continuousOn_valueFun`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Set intervalIntegral
open scoped Gradient Nat NNReal Topology

namespace Papers.arxiv_2503_23912

/-! ### Section 1: Bellman Optimality Helpers and Main Theorem -/

section Helpers

private lemma ae_restrict_Icc_ite_left {α : Type*} {a s c : ℝ} {f₁ f₂ : ℝ → α}
    (hsc : s ≤ c) :
    (fun τ ↦ if τ < c then f₁ τ else f₂ τ) =ᵐ[volume.restrict (Icc a s)] f₁ := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  have hne : ∀ᵐ τ : ℝ, τ ≠ c := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with τ hτne hτ
  have hlt : τ < c := lt_of_le_of_ne (hτ.2.trans hsc) hτne
  simp [hlt]

private lemma ae_restrict_Icc_ite_right {α : Type*} {c a b : ℝ} {f₁ f₂ : ℝ → α}
    (hca : c ≤ a) :
    (fun τ ↦ if τ < c then f₁ τ else f₂ τ) =ᵐ[volume.restrict (Icc a b)] f₂ := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
  have hnot : ¬ τ < c := not_lt.mpr (hca.trans hτ.1)
  simp [hnot]

private lemma ae_restrict_Icc_shift_sub' {α : Type*} {a s σ : ℝ} {f₁ f₂ : ℝ → α}
    (h : f₁ =ᵐ[volume.restrict (Icc a s)] f₂) :
    (fun r ↦ f₁ (r - σ)) =ᵐ[volume.restrict (Icc (a + σ) (s + σ))] (fun r ↦ f₂ (r - σ)) := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at h ⊢
  have hmp : MeasurePreserving (fun r : ℝ ↦ r - σ) volume volume := by
    simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-σ)
  filter_upwards [hmp.quasiMeasurePreserving.ae h] with r hr hrs
  exact hr ⟨by linarith [hrs.1], by linarith [hrs.2]⟩

private lemma playerCost_split {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) {t σ : ℝ} (ht : t ∈ Icc t₀ T) (hσ : 0 ≤ σ) (htσ : t + σ ≤ T)
    (x : EuclideanSpace ℝ (Fin m))
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {d : ℝ → EuclideanSpace ℝ (Fin l)}
    (hu : IsControlOn U t T u) (hd : IsDisturbanceOn D t T d) :
    playerCost f g c t T x u d =
      min
        (c * σ + playerCost f g c (t + σ) T (caratheodoryTraj f t x u d T (t + σ)) u d)
        (playerCost f g c t (t + σ) x u d) := by
  have htT : t ≤ T := by linarith
  have ht_le_tσ : t ≤ t + σ := by linarith
  have htσ_mem : t + σ ∈ Icc t₀ T := ⟨by linarith [ht.1], htσ⟩
  have hf_tT : IsGameDynamics f U D t T C₁ C₂ :=
    hf.mono_interval ht (right_mem_Icc.mpr hf.le_time) htT
  let y : EuclideanSpace ℝ (Fin m) := caratheodoryTraj f t x u d T (t + σ)
  have hcongr_left : ∀ τ ∈ Icc t (t + σ),
      trajCost f g c t (t + σ) x u d τ = trajCost f g c t T x u d τ := fun τ hτ ↦ by
    rw [trajCost_def, trajCost_def,
      caratheodoryTraj_congr_end hf_tT ht_le_tσ htσ hu hd x hτ]
  have hcongr_right : ∀ τ ∈ Icc (t + σ) T,
      trajCost f g c t T x u d τ = c * σ + trajCost f g c (t + σ) T y u d τ := fun τ hτ ↦ by
    rw [trajCost_def, trajCost_def,
      caratheodoryTraj_semigroup hf_tT ht_le_tσ hτ.1 hτ.2 hu hd x]
    change c * (τ - t) + g (caratheodoryTraj f (t + σ) y u d T τ) =
      c * σ + (c * (τ - (t + σ)) + g (caratheodoryTraj f (t + σ) y u d T τ))
    ring
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · rw [← sub_le_iff_le_add', playerCost_def, playerCost_def]
      refine le_csInf (Set.Nonempty.image _ ⟨t + σ, left_mem_Icc.mpr htσ⟩) ?_
      rintro _ ⟨τ, hτ, rfl⟩
      have hτ_tT : τ ∈ Icc t T := ⟨ht_le_tσ.trans hτ.1, hτ.2⟩
      have hle := csInf_le (bddBelow_trajCost_image f hg c t T x u d) ⟨τ, hτ_tT, rfl⟩
      linarith [hcongr_right τ hτ]
    · rw [playerCost_def, playerCost_def]
      refine le_csInf (Set.Nonempty.image _ ⟨t, left_mem_Icc.mpr ht_le_tσ⟩) ?_
      rintro _ ⟨τ, hτ, rfl⟩
      have hτ_tT : τ ∈ Icc t T := ⟨hτ.1, hτ.2.trans htσ⟩
      rw [hcongr_left τ hτ]
      exact csInf_le (bddBelow_trajCost_image f hg c t T x u d) ⟨τ, hτ_tT, rfl⟩
  · rw [playerCost_def f g c t T x u d]
    refine le_csInf (Set.Nonempty.image (trajCost f g c t T x u d) ⟨t, left_mem_Icc.mpr htT⟩) ?_
    rintro _ ⟨τ, hτ, rfl⟩
    rcases le_or_gt τ (t + σ) with hle | hgt
    · have hτ_left : τ ∈ Icc t (t + σ) := ⟨hτ.1, hle⟩
      refine (min_le_right _ _).trans ?_
      rw [playerCost_def, ← hcongr_left τ hτ_left]
      exact csInf_le (bddBelow_trajCost_image f hg c t (t + σ) x u d) ⟨τ, hτ_left, rfl⟩
    · have hτ_right : τ ∈ Icc (t + σ) T := ⟨hgt.le, hτ.2⟩
      refine (min_le_left _ _).trans ?_
      rw [playerCost_def, hcongr_right τ hτ_right]
      linarith [csInf_le (bddBelow_trajCost_image f hg c (t + σ) T y u d) ⟨τ, hτ_right, rfl⟩]

end Helpers

/-- Bellman optimality principle for the perturbed differential game value function `V_c` on
`[t, t + σ] ⊆ [t₀, T]` (`\label{theorem_belman_optimality}`). -/
theorem bellmanOptimality {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) {t σ : ℝ} (ht : t ∈ Icc t₀ T) (hσ : 0 ≤ σ) (htσ : t + σ ≤ T)
    (x : EuclideanSpace ℝ (Fin m)) :
    valueFun f U D g c t T x =
      sInf {r | ∃ β, IsNonanticipative U D t (t + σ) β ∧
        r = sSup {q | ∃ u, IsControlOn U t (t + σ) u ∧
          q = min
            (valueFun f U D g c (t + σ) T
                (caratheodoryTraj f t x u (β u) (t + σ) (t + σ)) +
              ∫ _ in t..(t + σ), c)
            (sInf (trajCost f g c t (t + σ) x u (β u) '' Icc t (t + σ)))}} := by
  have htT : t ≤ T := by linarith
  have ht_le_tσ : t ≤ t + σ := by linarith
  have htσ_mem : t + σ ∈ Icc t₀ T := ⟨by linarith [ht.1], htσ⟩
  have hf_tT : IsGameDynamics f U D t T C₁ C₂ :=
    hf.mono_interval ht (right_mem_Icc.mpr hf.le_time) htT
  have hf_left : IsGameDynamics f U D t (t + σ) C₁ C₂ :=
    hf.mono_interval ht htσ_mem ht_le_tσ
  have hint_c : ∫ _ in t..(t + σ), c = c * σ := by
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm]
  let stepQ : ((ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))) →
      (ℝ → EuclideanSpace ℝ (Fin k)) → ℝ := fun β u ↦
    min
      (valueFun f U D g c (t + σ) T (caratheodoryTraj f t x u (β u) (t + σ) (t + σ)) +
        ∫ _ in t..(t + σ), c)
      (sInf (trajCost f g c t (t + σ) x u (β u) '' Icc t (t + σ)))
  let W_u : ((ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l))) → Set ℝ :=
    fun β ↦ {q | ∃ u, IsControlOn U t (t + σ) u ∧ q = stepQ β u}
  let W_set : Set ℝ := {r | ∃ β, IsNonanticipative U D t (t + σ) β ∧ r = sSup (W_u β)}
  let W : ℝ := sInf W_set
  change valueFun f U D g c t T x = W
  have hstep_bd : ∀ β u, |stepQ β u| ≤ |c| * (T - t) + C_g := fun β u ↦ by
    have h1 : |valueFun f U D g c (t + σ) T
        (caratheodoryTraj f t x u (β u) (t + σ) (t + σ)) + ∫ _ in t..(t + σ), c| ≤
        |c| * (T - t) + C_g := by
      rw [hint_c]
      have hv := abs_valueFun_le hf hg c htσ (caratheodoryTraj f t x u (β u) (t + σ) (t + σ))
      have hcσ : |c * σ| ≤ |c| * σ := by rw [abs_mul, abs_of_nonneg hσ]
      calc |valueFun f U D g c (t + σ) T _ + c * σ|
          ≤ |valueFun f U D g c (t + σ) T _| + |c * σ| := abs_add_le _ _
        _ ≤ (|c| * (T - (t + σ)) + C_g) + |c| * σ := add_le_add hv hcσ
        _ = |c| * (T - t) + C_g := by ring
    have h2 : |sInf (trajCost f g c t (t + σ) x u (β u) '' Icc t (t + σ))| ≤
        |c| * (T - t) + C_g := by
      rw [← playerCost_def]
      have hpc := abs_playerCost_le f hg c ht_le_tσ x u (β u)
      have hsub : |c| * (t + σ - t) + C_g ≤ |c| * (T - t) + C_g := by
        have h1 : t + σ - t ≤ T - t := by linarith
        linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg c)]
      exact hpc.trans hsub
    rw [abs_le] at h1 h2 ⊢
    exact ⟨le_min h1.1 h2.1, (min_le_left _ _).trans h1.2⟩
  have hWu_ne : ∀ β, (W_u β).Nonempty := fun β ↦ by
    obtain ⟨u₀, hu₀⟩ := hf.nonempty_U
    exact ⟨_, _, isControlOn_const hu₀, rfl⟩
  have hWu_above : ∀ β, BddAbove (W_u β) := fun β ↦ by
    refine ⟨|c| * (T - t) + C_g, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    exact (abs_le.mp (hstep_bd β u)).2
  have hW_ne : W_set.Nonempty := by
    obtain ⟨d₀, hd₀⟩ := hf.nonempty_D
    exact ⟨_, _, isNonanticipative_const hd₀, rfl⟩
  have hW_below : BddBelow W_set := by
    refine ⟨-(|c| * (T - t) + C_g), ?_⟩
    rintro _ ⟨β, _, rfl⟩
    obtain ⟨u₀, hu₀⟩ := hf.nonempty_U
    have h1 := (abs_le.mp (hstep_bd β (fun _ ↦ u₀))).1
    exact h1.trans (le_csSup (hWu_above β) ⟨_, isControlOn_const hu₀, rfl⟩)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
    rw [← sub_le_iff_le_add]
    refine le_csInf hW_ne ?_
    rintro _ ⟨β₁, hβ₁, rfl⟩
    rw [sub_le_iff_le_add]
    have hβ₂_exists : ∀ y : EuclideanSpace ℝ (Fin m), ∃ β₂,
        IsNonanticipative U D (t + σ) T β₂ ∧
        strategyPayoff f U g c (t + σ) T y β₂ ≤ valueFun f U D g c (t + σ) T y + γ := fun y ↦ by
      have hlt : valueFun f U D g c (t + σ) T y < valueFun f U D g c (t + σ) T y + γ := by
        linarith
      rw [valueFun_def] at hlt
      obtain ⟨r, ⟨β₂, hβ₂, rfl⟩, hr⟩ :=
        (csInf_lt_iff (bddBelow_strategyPayoff_set f hf.nonempty_U D hg c htσ y)
          (nonempty_strategyPayoff_set f U hf.nonempty_D g c (t + σ) T y)).mp hlt
      rw [← valueFun_def] at hr
      exact ⟨β₂, hβ₂, hr.le⟩
    classical
    let endState : (ℝ → EuclideanSpace ℝ (Fin k)) → EuclideanSpace ℝ (Fin m) :=
      fun u ↦ caratheodoryTraj f t x u (β₁ u) (t + σ) (t + σ)
    let β₂_of : EuclideanSpace ℝ (Fin m) →
        (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l)) :=
      fun y ↦ Classical.choose (hβ₂_exists y)
    have hβ₂_spec : ∀ y, IsNonanticipative U D (t + σ) T (β₂_of y) ∧
        strategyPayoff f U g c (t + σ) T y (β₂_of y) ≤ valueFun f U D g c (t + σ) T y + γ :=
      fun y ↦ Classical.choose_spec (hβ₂_exists y)
    let β : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l)) :=
      fun u s ↦ if s < t + σ then β₁ u s else β₂_of (endState u) u s
    have hprefix : ∀ u₁ u₂, IsControlOn U t (t + σ) u₁ → IsControlOn U t (t + σ) u₂ →
        u₁ =ᵐ[volume.restrict (Icc t (t + σ))] u₂ →
        ∀ w, IsControlOn U (t + σ) T w →
          β₂_of (endState u₁) w =ᵐ[volume.restrict (Icc (t + σ) T)] β₂_of (endState u₂) w := by
      intro u₁ u₂ hu₁ hu₂ hae _ _
      have hd_ae : β₁ u₁ =ᵐ[volume.restrict (Icc t (t + σ))] β₁ u₂ :=
        (isNonanticipative_iff.mp hβ₁).2 (t + σ) (right_mem_Icc.mpr ht_le_tσ)
          u₁ u₂ hu₁ hu₂ hae
      have heq_y : endState u₁ = endState u₂ :=
        caratheodoryTraj_congr_ae hf_left hu₁ hu₂
          ((isNonanticipative_iff.mp hβ₁).1 u₁ hu₁)
          ((isNonanticipative_iff.mp hβ₁).1 u₂ hu₂) hae hd_ae x (right_mem_Icc.mpr ht_le_tσ)
      rw [heq_y]
    have hβ : IsNonanticipative U D t T β :=
      isNonanticipative_piecewise_of_prefix ht_le_tσ htσ hβ₁
        (fun u _ ↦ (hβ₂_spec (endState u)).1) hprefix
    have hV_le : valueFun f U D g c t T x ≤ strategyPayoff f U g c t T x β := by
      rw [valueFun_def]
      exact csInf_le (bddBelow_strategyPayoff_set f hf.nonempty_U D hg c htT x) ⟨β, hβ, rfl⟩
    refine hV_le.trans ?_
    rw [strategyPayoff_def]
    refine csSup_le (nonempty_playerCost_set f hf.nonempty_U g c t T x β) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu₁ : IsControlOn U t (t + σ) u := isControlOn_mono hu (Icc_subset_Icc_right htσ)
    have hu₂ : IsControlOn U (t + σ) T u := isControlOn_mono hu (Icc_subset_Icc_left ht_le_tσ)
    have hd : IsDisturbanceOn D t T (β u) := (isNonanticipative_iff.mp hβ).1 u hu
    have hd_left : IsDisturbanceOn D t (t + σ) (β u) :=
      isDisturbanceOn_mono hd (Icc_subset_Icc_right htσ)
    have hd_right : IsDisturbanceOn D (t + σ) T (β u) :=
      isDisturbanceOn_mono hd (Icc_subset_Icc_left ht_le_tσ)
    have hβ₁_dist : IsDisturbanceOn D t (t + σ) (β₁ u) :=
      (isNonanticipative_iff.mp hβ₁).1 u hu₁
    have hβ₂_dist : IsDisturbanceOn D (t + σ) T (β₂_of (endState u) u) :=
      ((isNonanticipative_iff.mp (hβ₂_spec (endState u)).1).1 u hu₂)
    have hae_left : β u =ᵐ[volume.restrict (Icc t (t + σ))] β₁ u :=
      ae_restrict_Icc_ite_left le_rfl
    have hae_right : β u =ᵐ[volume.restrict (Icc (t + σ) T)] β₂_of (endState u) u :=
      ae_restrict_Icc_ite_right le_rfl
    have hy_eq : caratheodoryTraj f t x u (β u) T (t + σ) = endState u := by
      rw [← caratheodoryTraj_congr_end hf_tT ht_le_tσ htσ hu hd x (right_mem_Icc.mpr ht_le_tσ)]
      exact caratheodoryTraj_congr_ae hf_left hu₁ hu₁ hd_left hβ₁_dist
        EventuallyEq.rfl hae_left x (right_mem_Icc.mpr ht_le_tσ)
    have hpc_left : playerCost f g c t (t + σ) x u (β u) =
        playerCost f g c t (t + σ) x u (β₁ u) := by
      rw [playerCost_def, playerCost_def]
      congr 1
      ext r
      simp only [Set.mem_image]
      constructor <;> rintro ⟨τ, hτ, rfl⟩ <;> refine ⟨τ, hτ, ?_⟩
      · rw [trajCost_def, trajCost_def,
          caratheodoryTraj_congr_ae hf_left hu₁ hu₁ hd_left hβ₁_dist EventuallyEq.rfl hae_left x hτ]
      · rw [trajCost_def, trajCost_def,
          caratheodoryTraj_congr_ae hf_left hu₁ hu₁ hd_left hβ₁_dist EventuallyEq.rfl hae_left x hτ]
    have hpc_right : playerCost f g c (t + σ) T (endState u) u (β u) =
        playerCost f g c (t + σ) T (endState u) u (β₂_of (endState u) u) := by
      have hf_right : IsGameDynamics f U D (t + σ) T C₁ C₂ :=
        hf.mono_interval htσ_mem (right_mem_Icc.mpr hf.le_time) htσ
      rw [playerCost_def, playerCost_def]
      congr 1
      ext r
      simp only [Set.mem_image]
      constructor <;> rintro ⟨τ, hτ, rfl⟩ <;> refine ⟨τ, hτ, ?_⟩
      · rw [trajCost_def, trajCost_def,
          caratheodoryTraj_congr_ae hf_right hu₂ hu₂ hd_right hβ₂_dist
            EventuallyEq.rfl hae_right (endState u) hτ]
      · rw [trajCost_def, trajCost_def,
          caratheodoryTraj_congr_ae hf_right hu₂ hu₂ hd_right hβ₂_dist
            EventuallyEq.rfl hae_right (endState u) hτ]
    have hpc_split := playerCost_split hf hg c ht hσ htσ x hu hd
    rw [hy_eq, hpc_left, hpc_right] at hpc_split
    have hpc₂_le : playerCost f g c (t + σ) T (endState u) u (β₂_of (endState u) u) ≤
        valueFun f U D g c (t + σ) T (endState u) + γ := by
      have hsp : playerCost f g c (t + σ) T (endState u) u (β₂_of (endState u) u) ≤
          strategyPayoff f U g c (t + σ) T (endState u) (β₂_of (endState u)) := by
        rw [strategyPayoff_def]
        exact le_csSup (bddAbove_playerCost_set f U hg c htσ (endState u) _) ⟨u, hu₂, rfl⟩
      exact hsp.trans (hβ₂_spec (endState u)).2
    have hmin_le : min
        (c * σ + playerCost f g c (t + σ) T (endState u) u (β₂_of (endState u) u))
        (playerCost f g c t (t + σ) x u (β₁ u)) ≤
        stepQ β₁ u + γ := by
      dsimp only [stepQ]
      rw [hint_c, ← playerCost_def]
      have hle_a : c * σ + playerCost f g c (t + σ) T (endState u) u (β₂_of (endState u) u) ≤
          (valueFun f U D g c (t + σ) T (endState u) + c * σ) + γ := by
        linarith
      have hle_b : playerCost f g c t (t + σ) x u (β₁ u) ≤
          playerCost f g c t (t + σ) x u (β₁ u) + γ := by
        linarith
      have h1 := min_le_min hle_a hle_b
      linarith [min_add_add_right (valueFun f U D g c (t + σ) T (endState u) + c * σ)
        (playerCost f g c t (t + σ) x u (β₁ u)) γ]
    have hstep_le : stepQ β₁ u ≤ sSup (W_u β₁) :=
      le_csSup (hWu_above β₁) ⟨u, hu₁, rfl⟩
    linarith [hpc_split, hmin_le, hstep_le]
  · refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
    have hlt_V : valueFun f U D g c t T x < valueFun f U D g c t T x + γ / 3 := by linarith
    rw [valueFun_def] at hlt_V
    obtain ⟨r, ⟨β, hβ, rfl⟩, hr_V⟩ :=
      (csInf_lt_iff (bddBelow_strategyPayoff_set f hf.nonempty_U D hg c htT x)
        (nonempty_strategyPayoff_set f U hf.nonempty_D g c t T x)).mp hlt_V
    rw [← valueFun_def] at hr_V
    obtain ⟨u₀, hu₀⟩ := hf.nonempty_U
    let β₁ : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l)) :=
      fun u₁ ↦ β (fun s ↦ if s < t + σ then u₁ s else u₀)
    have hβ₁ : IsNonanticipative U D t (t + σ) β₁ :=
      isNonanticipative_restrict_left hβ htσ (isControlOn_const hu₀)
    have hW_le : W ≤ sSup (W_u β₁) := csInf_le hW_below ⟨β₁, hβ₁, rfl⟩
    have hlt_W : sSup (W_u β₁) - γ / 3 < sSup (W_u β₁) := by linarith
    obtain ⟨q, ⟨u₁, hu₁, rfl⟩, hq_W⟩ := (lt_csSup_iff (hWu_above β₁) (hWu_ne β₁)).mp hlt_W
    let y : EuclideanSpace ℝ (Fin m) := caratheodoryTraj f t x u₁ (β₁ u₁) (t + σ) (t + σ)
    let β₂ : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l)) :=
      fun u₂ ↦ β (fun s ↦ if s < t + σ then u₁ s else u₂ s)
    have hβ₂ : IsNonanticipative U D (t + σ) T β₂ :=
      isNonanticipative_restrict_right hβ ht_le_tσ hu₁
    have hVy_le : valueFun f U D g c (t + σ) T y ≤ strategyPayoff f U g c (t + σ) T y β₂ := by
      rw [valueFun_def]
      exact csInf_le (bddBelow_strategyPayoff_set f hf.nonempty_U D hg c htσ y) ⟨β₂, hβ₂, rfl⟩
    have hlt_Vy : strategyPayoff f U g c (t + σ) T y β₂ - γ / 3 <
        strategyPayoff f U g c (t + σ) T y β₂ := by linarith
    rw [strategyPayoff_def] at hlt_Vy
    obtain ⟨p, ⟨u₂, hu₂, rfl⟩, hp_Vy⟩ :=
      (lt_csSup_iff (bddAbove_playerCost_set f U hg c htσ y β₂)
        (nonempty_playerCost_set f hf.nonempty_U g c (t + σ) T y β₂)).mp hlt_Vy
    rw [← strategyPayoff_def] at hp_Vy
    let u : ℝ → EuclideanSpace ℝ (Fin k) := fun s ↦ if s < t + σ then u₁ s else u₂ s
    have hu : IsControlOn U t T u := isControlOn_ite hu₁ hu₂
    have hd : IsDisturbanceOn D t T (β u) := (isNonanticipative_iff.mp hβ).1 u hu
    have hβ_eq : β u = β₂ u₂ := rfl
    have hu_ae_left : u =ᵐ[volume.restrict (Icc t (t + σ))]
        (fun s ↦ if s < t + σ then u₁ s else u₀) := by
      have ha : u =ᵐ[volume.restrict (Icc t (t + σ))] u₁ := ae_restrict_Icc_ite_left le_rfl
      have hb : (fun s ↦ if s < t + σ then u₁ s else u₀) =ᵐ[volume.restrict (Icc t (t + σ))]
          u₁ := ae_restrict_Icc_ite_left le_rfl
      exact ha.trans hb.symm
    have hd_ae_left : β u =ᵐ[volume.restrict (Icc t (t + σ))] β₁ u₁ :=
      (isNonanticipative_iff.mp hβ).2 (t + σ) ⟨ht_le_tσ, htσ⟩ u _ hu
        (isControlOn_ite hu₁ (isControlOn_const hu₀)) hu_ae_left
    have hu_ae_left' : u =ᵐ[volume.restrict (Icc t (t + σ))] u₁ :=
      ae_restrict_Icc_ite_left le_rfl
    have hd_left : IsDisturbanceOn D t (t + σ) (β u) :=
      isDisturbanceOn_mono hd (Icc_subset_Icc_right htσ)
    have hβ₁_dist : IsDisturbanceOn D t (t + σ) (β₁ u₁) :=
      (isNonanticipative_iff.mp hβ₁).1 u₁ hu₁
    have hu_left : IsControlOn U t (t + σ) u :=
      isControlOn_mono hu (Icc_subset_Icc_right htσ)
    have hy_eq : caratheodoryTraj f t x u (β u) T (t + σ) = y := by
      rw [← caratheodoryTraj_congr_end hf_tT ht_le_tσ htσ hu hd x (right_mem_Icc.mpr ht_le_tσ)]
      exact caratheodoryTraj_congr_ae hf_left hu_left hu₁ hd_left hβ₁_dist
        hu_ae_left' hd_ae_left x (right_mem_Icc.mpr ht_le_tσ)
    have hpc_left : playerCost f g c t (t + σ) x u (β u) =
        playerCost f g c t (t + σ) x u₁ (β₁ u₁) := by
      rw [playerCost_def, playerCost_def]
      congr 1
      ext s
      simp only [Set.mem_image]
      constructor <;> rintro ⟨τ, hτ, rfl⟩ <;> refine ⟨τ, hτ, ?_⟩
      · rw [trajCost_def, trajCost_def,
          caratheodoryTraj_congr_ae hf_left hu_left hu₁ hd_left hβ₁_dist
            hu_ae_left' hd_ae_left x hτ]
      · rw [trajCost_def, trajCost_def,
          caratheodoryTraj_congr_ae hf_left hu_left hu₁ hd_left hβ₁_dist
            hu_ae_left' hd_ae_left x hτ]
    have hpc_right : playerCost f g c (t + σ) T y u (β u) =
        playerCost f g c (t + σ) T y u₂ (β₂ u₂) := by
      have hf_right : IsGameDynamics f U D (t + σ) T C₁ C₂ :=
        hf.mono_interval htσ_mem (right_mem_Icc.mpr hf.le_time) htσ
      have hu_right : IsControlOn U (t + σ) T u :=
        isControlOn_mono hu (Icc_subset_Icc_left ht_le_tσ)
      have hd_right : IsDisturbanceOn D (t + σ) T (β u) :=
        isDisturbanceOn_mono hd (Icc_subset_Icc_left ht_le_tσ)
      have hβ₂_dist : IsDisturbanceOn D (t + σ) T (β₂ u₂) :=
        (isNonanticipative_iff.mp hβ₂).1 u₂ hu₂
      have hu_ae_right : u =ᵐ[volume.restrict (Icc (t + σ) T)] u₂ :=
        ae_restrict_Icc_ite_right le_rfl
      have hd_ae_right : β u =ᵐ[volume.restrict (Icc (t + σ) T)] β₂ u₂ := by
        rw [hβ_eq]
      rw [playerCost_def, playerCost_def]
      congr 1
      ext s
      simp only [Set.mem_image]
      constructor <;> rintro ⟨τ, hτ, rfl⟩ <;> refine ⟨τ, hτ, ?_⟩
      · rw [trajCost_def, trajCost_def,
          caratheodoryTraj_congr_ae hf_right hu_right hu₂ hd_right hβ₂_dist
            hu_ae_right hd_ae_right y hτ]
      · rw [trajCost_def, trajCost_def,
          caratheodoryTraj_congr_ae hf_right hu_right hu₂ hd_right hβ₂_dist
            hu_ae_right hd_ae_right y hτ]
    have hpc_split := playerCost_split hf hg c ht hσ htσ x hu hd
    rw [hy_eq, hpc_left, hpc_right] at hpc_split
    have hpc_le_sp : playerCost f g c t T x u (β u) ≤ strategyPayoff f U g c t T x β := by
      rw [strategyPayoff_def]
      exact le_csSup (bddAbove_playerCost_set f U hg c htT x β) ⟨u, hu, rfl⟩
    have hmin_gt : stepQ β₁ u₁ - γ / 3 ≤
        min (c * σ + playerCost f g c (t + σ) T y u₂ (β₂ u₂))
          (playerCost f g c t (t + σ) x u₁ (β₁ u₁)) := by
      dsimp only [stepQ]
      rw [hint_c, ← playerCost_def]
      have hle_a : (valueFun f U D g c (t + σ) T y + c * σ) - γ / 3 ≤
          c * σ + playerCost f g c (t + σ) T y u₂ (β₂ u₂) := by
        linarith
      have hle_b : playerCost f g c t (t + σ) x u₁ (β₁ u₁) - γ / 3 ≤
          playerCost f g c t (t + σ) x u₁ (β₁ u₁) := by
        linarith
      have h1 := min_le_min hle_a hle_b
      linarith [min_sub_sub_right (valueFun f U D g c (t + σ) T y + c * σ)
        (playerCost f g c t (t + σ) x u₁ (β₁ u₁)) (γ / 3)]
    linarith

/-- Multiplicative form of the Bellman optimality principle with `∫ _ in t..(t + σ), c`
simplified to `c * σ`. -/
theorem bellmanOptimality_mul {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) {t σ : ℝ} (ht : t ∈ Icc t₀ T) (hσ : 0 ≤ σ) (htσ : t + σ ≤ T)
    (x : EuclideanSpace ℝ (Fin m)) :
    valueFun f U D g c t T x =
      sInf {r | ∃ β, IsNonanticipative U D t (t + σ) β ∧
        r = sSup {q | ∃ u, IsControlOn U t (t + σ) u ∧
          q = min
            (valueFun f U D g c (t + σ) T
                (caratheodoryTraj f t x u (β u) (t + σ) (t + σ)) +
              c * σ)
            (playerCost f g c t (t + σ) x u (β u))}} := by
  have hint : ∫ _ in t..(t + σ), c = c * σ := by
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm]
  simpa only [hint, ← playerCost_def] using bellmanOptimality hf hg c ht hσ htσ x

/-! ### Section 2: Time Monotonicity under Autonomous Game Dynamics -/

/-- Under autonomous dynamics `IsAutonomousGame f`, the perturbed value function `V_c(t, x)` is
nondecreasing in backward time: `V_c(t, x) ≤ V_c(t + σ, x)` for all `c : ℝ`, `σ ≥ 0`, and
`t + σ ≤ T`. -/
theorem valueFun_mono_time_of_autonomous {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) {t σ : ℝ} (ht : t ∈ Icc t₀ T) (hσ : 0 ≤ σ) (htσ : t + σ ≤ T)
    (x : EuclideanSpace ℝ (Fin m)) :
    valueFun f U D g c t T x ≤ valueFun f U D g c (t + σ) T x := by
  have htT : t ≤ T := by linarith
  have ht_le_Tσ : t ≤ T - σ := by linarith
  have hTσ_le_T : T - σ ≤ T := by linarith
  have htσ_mem : t + σ ∈ Icc t₀ T := ⟨by linarith [ht.1], htσ⟩
  have hTσ_mem : T - σ ∈ Icc t₀ T := ⟨by linarith [ht.1], hTσ_le_T⟩
  have hf_tT : IsGameDynamics f U D t T C₁ C₂ :=
    hf.mono_interval ht (right_mem_Icc.mpr hf.le_time) htT
  have hf_tTσ : IsGameDynamics f U D t (T - σ) C₁ C₂ :=
    hf.mono_interval ht hTσ_mem ht_le_Tσ
  have hf_right : IsGameDynamics f U D (t + σ) T C₁ C₂ :=
    hf.mono_interval htσ_mem (right_mem_Icc.mpr hf.le_time) htσ
  refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
  have hlt : valueFun f U D g c (t + σ) T x < valueFun f U D g c (t + σ) T x + γ := by linarith
  rw [valueFun_def] at hlt
  obtain ⟨r, ⟨β₂, hβ₂, rfl⟩, hr⟩ :=
    (csInf_lt_iff (bddBelow_strategyPayoff_set f hf.nonempty_U D hg c htσ x)
      (nonempty_strategyPayoff_set f U hf.nonempty_D g c (t + σ) T x)).mp hlt
  rw [← valueFun_def] at hr
  obtain ⟨d₀, hd₀⟩ := hf.nonempty_D
  let β₁_shift : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l)) :=
    fun u s ↦ β₂ (fun r ↦ u (r - σ)) (s + σ)
  have hβ₁_shift : IsNonanticipative U D t (T - σ) β₁_shift := by
    rw [isNonanticipative_shift]
    simpa [sub_add_cancel] using hβ₂
  let β₁ : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l)) :=
    fun u s ↦ if s < T - σ then β₁_shift u s else d₀
  have hβ₁ : IsNonanticipative U D t T β₁ :=
    isNonanticipative_piecewise_of_prefix ht_le_Tσ hTσ_le_T hβ₁_shift
      (fun _ _ ↦ isNonanticipative_const hd₀)
      (fun _ _ _ _ _ _ _ ↦ EventuallyEq.rfl)
  have hV_le : valueFun f U D g c t T x ≤ strategyPayoff f U g c t T x β₁ := by
    rw [valueFun_def]
    exact csInf_le (bddBelow_strategyPayoff_set f hf.nonempty_U D hg c htT x) ⟨β₁, hβ₁, rfl⟩
  refine hV_le.trans ?_
  refine le_trans ?_ hr.le
  rw [strategyPayoff_def, strategyPayoff_def]
  refine csSup_le (nonempty_playerCost_set f hf.nonempty_U g c t T x β₁) ?_
  rintro _ ⟨u₁, hu₁, rfl⟩
  let u₂ : ℝ → EuclideanSpace ℝ (Fin k) := fun r ↦ u₁ (r - σ)
  have hu₁_sub : IsControlOn U t (T - σ) u₁ :=
    isControlOn_mono hu₁ (Icc_subset_Icc_right hTσ_le_T)
  have hu₂ : IsControlOn U (t + σ) T u₂ := by
    have h : IsControlOn U (t + σ) (T - σ + σ) (fun s ↦ u₁ (s - σ)) :=
      (isControlOn_shift_sub (σ := σ)).mpr hu₁_sub
    simpa [u₂, sub_add_cancel] using h
  have hd₁ : IsDisturbanceOn D t T (β₁ u₁) := (isNonanticipative_iff.mp hβ₁).1 u₁ hu₁
  have hd₁_sub : IsDisturbanceOn D t (T - σ) (β₁ u₁) :=
    isDisturbanceOn_mono hd₁ (Icc_subset_Icc_right hTσ_le_T)
  have hd_shift : IsDisturbanceOn D t (T - σ) (β₁_shift u₁) :=
    (isNonanticipative_iff.mp hβ₁_shift).1 u₁ hu₁_sub
  have hd₂ : IsDisturbanceOn D (t + σ) T (β₂ u₂) :=
    (isNonanticipative_iff.mp hβ₂).1 u₂ hu₂
  have hae_d : β₁ u₁ =ᵐ[volume.restrict (Icc t (T - σ))] β₁_shift u₁ :=
    ae_restrict_Icc_ite_left le_rfl
  refine le_trans ?_ (le_csSup (bddAbove_playerCost_set f U hg c htσ x β₂) ⟨u₂, hu₂, rfl⟩)
  rw [playerCost_def, playerCost_def]
  refine le_csInf (Set.Nonempty.image _ ⟨t + σ, left_mem_Icc.mpr htσ⟩) ?_
  rintro _ ⟨τ', hτ', rfl⟩
  let τ : ℝ := τ' - σ
  have hτ_sub : τ ∈ Icc t (T - σ) := ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
  have hτ_tT : τ ∈ Icc t T := ⟨hτ_sub.1, hτ_sub.2.trans hTσ_le_T⟩
  have htraj_eq : caratheodoryTraj f t x u₁ (β₁ u₁) T τ =
      caratheodoryTraj f (t + σ) x u₂ (β₂ u₂) T τ' := by
    rw [← caratheodoryTraj_congr_end hf_tT ht_le_Tσ hTσ_le_T hu₁ hd₁ x hτ_sub,
      caratheodoryTraj_congr_ae hf_tTσ hu₁_sub hu₁_sub hd₁_sub hd_shift
        EventuallyEq.rfl hae_d x hτ_sub]
    have hshift := caratheodoryTraj_shift (a := t) (b := T - σ) (σ := σ)
      (by simpa [sub_add_cancel] using hf_right) haut
      (by simpa [sub_add_cancel] using hu₂) (by simpa [sub_add_cancel] using hd₂) x hτ_sub
    have hu_eq : (fun s ↦ u₂ (s + σ)) = u₁ := by
      ext s
      simp [u₂]
    have hd_eq : (fun s ↦ β₂ u₂ (s + σ)) = β₁_shift u₁ := rfl
    rw [hu_eq, hd_eq] at hshift
    simpa [τ, sub_add_cancel] using hshift
  have hcost_eq : trajCost f g c t T x u₁ (β₁ u₁) τ =
      trajCost f g c (t + σ) T x u₂ (β₂ u₂) τ' := by
    rw [trajCost_def, trajCost_def, htraj_eq]
    have htime : τ - t = τ' - (t + σ) := by dsimp only [τ]; ring
    rw [htime]
  rw [← hcost_eq]
  exact csInf_le (bddBelow_trajCost_image f hg c t T x u₁ (β₁ u₁)) ⟨τ, hτ_tT, rfl⟩

/-- Time monotonicity inequality for `upperValueFun` matching `\label{lemma_value_func_monotonic}`
under autonomous dynamics `IsAutonomousGame f`. -/
theorem upperValueFun_le_shift_add_of_autonomous {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (haut : IsAutonomousGame f)
    (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    {ε₂ : ℝ} (hε₂ : 0 ≤ ε₂) {t σ : ℝ} (ht : t ∈ Icc t₀ T) (hσ : 0 ≤ σ) (htσ : t + σ ≤ T)
    (x : EuclideanSpace ℝ (Fin m)) :
    upperValueFun f U D g ε₂ t T x ≤
      upperValueFun f U D g ε₂ (t + σ) T x + ∫ _ in t..(t + σ), ε₂ := by
  rw [upperValueFun_def, upperValueFun_def, intervalIntegral.integral_const, smul_eq_mul,
    add_sub_cancel_left]
  linarith [valueFun_mono_time_of_autonomous haut hf hg ε₂ ht hσ htσ x, mul_nonneg hσ hε₂]

/-! ### Section 3: Global Lipschitz Continuity and Continuity on `[t₀, T] × ℝ^m` -/

section LipschitzHelpers

private lemma valueFun_sub_le_of_le {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc t₀ T) (ht₂ : t₂ ∈ Icc t₀ T) (ht₁₂ : t₁ ≤ t₂)
    (x₁ x₂ : EuclideanSpace ℝ (Fin m)) :
    |valueFun f U D g c t₁ T x₁ - valueFun f U D g c t₂ T x₂| ≤
      (|c| + C_g * C₁ * Real.exp (C₂ * (T - t₀))) * |t₁ - t₂| +
        C_g * Real.exp (C₂ * (T - t₀)) * ‖x₁ - x₂‖ := by
  have hE_ge_one : 1 ≤ Real.exp (C₂ * (T - t₀)) :=
    Real.one_le_exp (mul_nonneg hf.nonneg_lip (sub_nonneg.mpr hf.le_time))
  have hE_nn : 0 ≤ Real.exp (C₂ * (T - t₀)) := (Real.exp_pos _).le
  have ht₂_sub : t₂ - t₁ = |t₁ - t₂| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht₁₂)]
  have hf_t₁T : IsGameDynamics f U D t₁ T C₁ C₂ :=
    hf.mono_interval ht₁ (right_mem_Icc.mpr hf.le_time) ht₁.2
  have hf_t₂T : IsGameDynamics f U D t₂ T C₁ C₂ :=
    hf.mono_interval ht₂ (right_mem_Icc.mpr hf.le_time) ht₂.2
  have hf_t₁t₂ : IsGameDynamics f U D t₁ t₂ C₁ C₂ := hf.mono_interval ht₁ ht₂ ht₁₂
  let M : ℝ := (|c| + C_g * C₁ * Real.exp (C₂ * (T - t₀))) * |t₁ - t₂| +
    C_g * Real.exp (C₂ * (T - t₀)) * ‖x₁ - x₂‖
  have hexp_mono : ∀ τ ∈ Icc t₂ T, Real.exp (C₂ * (τ - t₂)) ≤ Real.exp (C₂ * (T - t₀)) :=
    fun τ hτ ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by linarith [hτ.2, ht₂.1]) hf.nonneg_lip)
  have htraj_est : ∀ u₁ u₂ d₁ d₂,
      IsControlOn U t₁ T u₁ → IsControlOn U t₂ T u₂ →
      u₁ =ᵐ[volume.restrict (Icc t₂ T)] u₂ →
      IsDisturbanceOn D t₁ T d₁ → IsDisturbanceOn D t₂ T d₂ →
      d₁ =ᵐ[volume.restrict (Icc t₂ T)] d₂ →
      ∀ τ ∈ Icc t₂ T,
        ‖caratheodoryTraj f t₁ x₁ u₁ d₁ T τ - caratheodoryTraj f t₂ x₂ u₂ d₂ T τ‖ ≤
          (C₁ * |t₁ - t₂| + ‖x₁ - x₂‖) * Real.exp (C₂ * (T - t₀)) := by
    intro u₁ u₂ d₁ d₂ hu₁ hu₂ hu_ae hd₁ hd₂ hd_ae τ hτ
    have hsemi := caratheodoryTraj_semigroup hf_t₁T ht₁₂ hτ.1 hτ.2 hu₁ hd₁ x₁
    let y₁ := caratheodoryTraj f t₁ x₁ u₁ d₁ T t₂
    have hy₁_dist : ‖y₁ - x₁‖ ≤ C₁ * |t₁ - t₂| := by
      rw [← ht₂_sub]
      exact norm_caratheodoryTraj_sub_init_le hf_t₁T hu₁ hd₁ x₁ ⟨ht₁₂, ht₂.2⟩
    have hy₁_x₂ : ‖y₁ - x₂‖ ≤ C₁ * |t₁ - t₂| + ‖x₁ - x₂‖ :=
      calc ‖y₁ - x₂‖ = ‖(y₁ - x₁) + (x₁ - x₂)‖ := by congr 1; abel
        _ ≤ ‖y₁ - x₁‖ + ‖x₁ - x₂‖ := norm_add_le _ _
        _ ≤ C₁ * |t₁ - t₂| + ‖x₁ - x₂‖ := by linarith
    have hcongr_u : caratheodoryTraj f t₂ y₁ u₁ d₁ T τ = caratheodoryTraj f t₂ y₁ u₂ d₁ T τ :=
      caratheodoryTraj_congr_ae hf_t₂T (isControlOn_mono hu₁ (Icc_subset_Icc_left ht₁₂)) hu₂
        (isDisturbanceOn_mono hd₁ (Icc_subset_Icc_left ht₁₂))
        (isDisturbanceOn_mono hd₁ (Icc_subset_Icc_left ht₁₂)) hu_ae EventuallyEq.rfl y₁ hτ
    have hgron : ‖caratheodoryTraj f t₂ y₁ u₂ d₁ T τ - caratheodoryTraj f t₂ x₂ u₂ d₂ T τ‖ ≤
        ‖y₁ - x₂‖ * Real.exp (C₂ * (τ - t₂)) :=
      norm_caratheodoryTraj_sub_le hf_t₂T hu₂
        (isDisturbanceOn_mono hd₁ (Icc_subset_Icc_left ht₁₂)) hd₂ hd_ae y₁ x₂ hτ
    rw [hsemi, hcongr_u]
    refine hgron.trans ?_
    exact mul_le_mul hy₁_x₂ (hexp_mono τ hτ) (Real.exp_pos _).le
      (by linarith [mul_nonneg hf.nonneg_bound (abs_nonneg (t₁ - t₂)), norm_nonneg (x₁ - x₂)])
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
    have hlt : valueFun f U D g c t₂ T x₂ < valueFun f U D g c t₂ T x₂ + γ / 3 := by linarith
    rw [valueFun_def] at hlt
    obtain ⟨r, ⟨β₂, hβ₂, rfl⟩, hr⟩ :=
      (csInf_lt_iff (bddBelow_strategyPayoff_set f hf.nonempty_U D hg c ht₂.2 x₂)
        (nonempty_strategyPayoff_set f U hf.nonempty_D g c t₂ T x₂)).mp hlt
    rw [← valueFun_def] at hr
    obtain ⟨d₀, hd₀⟩ := hf.nonempty_D
    let β₁ : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l)) :=
      fun u s ↦ if s < t₂ then d₀ else β₂ u s
    have hβ₁ : IsNonanticipative U D t₁ T β₁ :=
      isNonanticipative_ite ht₁₂ ht₂.2 (isNonanticipative_const hd₀) hβ₂
    have hV₁_le : valueFun f U D g c t₁ T x₁ ≤ strategyPayoff f U g c t₁ T x₁ β₁ := by
      rw [valueFun_def]
      exact csInf_le (bddBelow_strategyPayoff_set f hf.nonempty_U D hg c ht₁.2 x₁) ⟨β₁, hβ₁, rfl⟩
    have hlt₁ : strategyPayoff f U g c t₁ T x₁ β₁ - γ / 3 <
        strategyPayoff f U g c t₁ T x₁ β₁ := by linarith
    rw [strategyPayoff_def] at hlt₁
    obtain ⟨p, ⟨u₁, hu₁, rfl⟩, hp₁⟩ :=
      (lt_csSup_iff (bddAbove_playerCost_set f U hg c ht₁.2 x₁ β₁)
        (nonempty_playerCost_set f hf.nonempty_U g c t₁ T x₁ β₁)).mp hlt₁
    rw [← strategyPayoff_def] at hp₁
    have hpc₂_lt : playerCost f g c t₂ T x₂ u₁ (β₂ u₁) < valueFun f U D g c t₂ T x₂ + γ / 3 := by
      have h1 : playerCost f g c t₂ T x₂ u₁ (β₂ u₁) ≤
          strategyPayoff f U g c t₂ T x₂ β₂ := by
        rw [strategyPayoff_def]
        exact le_csSup (bddAbove_playerCost_set f U hg c ht₂.2 x₂ β₂)
          ⟨u₁, isControlOn_mono hu₁ (Icc_subset_Icc_left ht₁₂), rfl⟩
      exact h1.trans_lt hr
    rw [playerCost_def] at hpc₂_lt
    obtain ⟨q, ⟨τ, hτ, rfl⟩, hq₂⟩ :=
      (csInf_lt_iff (bddBelow_trajCost_image f hg c t₂ T x₂ u₁ (β₂ u₁))
        (Set.Nonempty.image _ ⟨t₂, left_mem_Icc.mpr ht₂.2⟩)).mp hpc₂_lt
    have hτ_t₁T : τ ∈ Icc t₁ T := ⟨ht₁₂.trans hτ.1, hτ.2⟩
    have hpc₁_le : playerCost f g c t₁ T x₁ u₁ (β₁ u₁) ≤
        trajCost f g c t₁ T x₁ u₁ (β₁ u₁) τ := by
      rw [playerCost_def]
      exact csInf_le (bddBelow_trajCost_image f hg c t₁ T x₁ u₁ (β₁ u₁)) ⟨τ, hτ_t₁T, rfl⟩
    have hd₁ : IsDisturbanceOn D t₁ T (β₁ u₁) := (isNonanticipative_iff.mp hβ₁).1 u₁ hu₁
    have hd₂ : IsDisturbanceOn D t₂ T (β₂ u₁) :=
      (isNonanticipative_iff.mp hβ₂).1 u₁ (isControlOn_mono hu₁ (Icc_subset_Icc_left ht₁₂))
    have hae_d : β₁ u₁ =ᵐ[volume.restrict (Icc t₂ T)] β₂ u₁ := ae_restrict_Icc_ite_right le_rfl
    have htraj := htraj_est u₁ u₁ (β₁ u₁) (β₂ u₁) hu₁
      (isControlOn_mono hu₁ (Icc_subset_Icc_left ht₁₂)) EventuallyEq.rfl hd₁ hd₂ hae_d τ hτ
    have hg_diff : g (caratheodoryTraj f t₁ x₁ u₁ (β₁ u₁) T τ) -
        g (caratheodoryTraj f t₂ x₂ u₁ (β₂ u₁) T τ) ≤
        C_g * ((C₁ * |t₁ - t₂| + ‖x₁ - x₂‖) * Real.exp (C₂ * (T - t₀))) := by
      refine (le_abs_self _).trans ((hg.lip_le _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left htraj hg.nonneg
    have hc_diff : c * (τ - t₁) - c * (τ - t₂) ≤ |c| * |t₁ - t₂| := by
      have heq : c * (τ - t₁) - c * (τ - t₂) = c * (t₂ - t₁) := by ring
      rw [heq, ht₂_sub]
      exact (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg (abs_nonneg _)])
    have hcost_diff : trajCost f g c t₁ T x₁ u₁ (β₁ u₁) τ -
        trajCost f g c t₂ T x₂ u₁ (β₂ u₁) τ ≤ M := by
      rw [trajCost_def, trajCost_def]
      dsimp only [M]
      linarith
    dsimp only [M] at hcost_diff
    linarith
  · refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
    have hlt : valueFun f U D g c t₁ T x₁ < valueFun f U D g c t₁ T x₁ + γ / 3 := by linarith
    rw [valueFun_def] at hlt
    obtain ⟨r, ⟨β₁, hβ₁, rfl⟩, hr⟩ :=
      (csInf_lt_iff (bddBelow_strategyPayoff_set f hf.nonempty_U D hg c ht₁.2 x₁)
        (nonempty_strategyPayoff_set f U hf.nonempty_D g c t₁ T x₁)).mp hlt
    rw [← valueFun_def] at hr
    obtain ⟨u₀, hu₀⟩ := hf.nonempty_U
    let β₂ : (ℝ → EuclideanSpace ℝ (Fin k)) → (ℝ → EuclideanSpace ℝ (Fin l)) :=
      fun u₂ ↦ β₁ (fun s ↦ if s < t₂ then u₀ else u₂ s)
    have hβ₂ : IsNonanticipative U D t₂ T β₂ :=
      isNonanticipative_restrict_right hβ₁ ht₁₂ (isControlOn_const hu₀)
    have hV₂_le : valueFun f U D g c t₂ T x₂ ≤ strategyPayoff f U g c t₂ T x₂ β₂ := by
      rw [valueFun_def]
      exact csInf_le (bddBelow_strategyPayoff_set f hf.nonempty_U D hg c ht₂.2 x₂) ⟨β₂, hβ₂, rfl⟩
    have hlt₂ : strategyPayoff f U g c t₂ T x₂ β₂ - γ / 3 <
        strategyPayoff f U g c t₂ T x₂ β₂ := by linarith
    rw [strategyPayoff_def] at hlt₂
    obtain ⟨p, ⟨u₂, hu₂, rfl⟩, hp₂⟩ :=
      (lt_csSup_iff (bddAbove_playerCost_set f U hg c ht₂.2 x₂ β₂)
        (nonempty_playerCost_set f hf.nonempty_U g c t₂ T x₂ β₂)).mp hlt₂
    rw [← strategyPayoff_def] at hp₂
    let u₁ : ℝ → EuclideanSpace ℝ (Fin k) := fun s ↦ if s < t₂ then u₀ else u₂ s
    have hu₁ : IsControlOn U t₁ T u₁ := isControlOn_ite (isControlOn_const hu₀) hu₂
    have hβ₂_eq : β₂ u₂ = β₁ u₁ := rfl
    have hpc₁_lt : playerCost f g c t₁ T x₁ u₁ (β₁ u₁) < valueFun f U D g c t₁ T x₁ + γ / 3 := by
      have h1 : playerCost f g c t₁ T x₁ u₁ (β₁ u₁) ≤
          strategyPayoff f U g c t₁ T x₁ β₁ := by
        rw [strategyPayoff_def]
        exact le_csSup (bddAbove_playerCost_set f U hg c ht₁.2 x₁ β₁) ⟨u₁, hu₁, rfl⟩
      exact h1.trans_lt hr
    rw [playerCost_def] at hpc₁_lt
    obtain ⟨q, ⟨τ, hτ, rfl⟩, hq₁⟩ :=
      (csInf_lt_iff (bddBelow_trajCost_image f hg c t₁ T x₁ u₁ (β₁ u₁))
        (Set.Nonempty.image _ ⟨t₁, left_mem_Icc.mpr ht₁.2⟩)).mp hpc₁_lt
    rcases le_or_gt τ t₂ with hτ₂ | hτ₂
    · have hpc₂_le : playerCost f g c t₂ T x₂ u₂ (β₂ u₂) ≤ g x₂ := by
        rw [playerCost_def]
        refine (csInf_le (bddBelow_trajCost_image f hg c t₂ T x₂ u₂ (β₂ u₂))
          ⟨t₂, left_mem_Icc.mpr ht₂.2, rfl⟩).trans ?_
        rw [trajCost_def, sub_self, mul_zero, zero_add,
          caratheodoryTraj_init hf_t₂T hu₂ ((isNonanticipative_iff.mp hβ₂).1 u₂ hu₂) x₂]
      have hd₁ : IsDisturbanceOn D t₁ T (β₁ u₁) := (isNonanticipative_iff.mp hβ₁).1 u₁ hu₁
      have htraj_t₁τ : ‖caratheodoryTraj f t₁ x₁ u₁ (β₁ u₁) T τ - x₁‖ ≤ C₁ * |t₁ - t₂| := by
        have h1 := norm_caratheodoryTraj_sub_init_le hf_t₁T hu₁ hd₁ x₁ hτ
        have h2 : C₁ * (τ - t₁) ≤ C₁ * (t₂ - t₁) :=
          mul_le_mul_of_nonneg_left (by linarith) hf.nonneg_bound
        rw [ht₂_sub] at h2
        linarith
      have hx₂_traj : ‖x₂ - caratheodoryTraj f t₁ x₁ u₁ (β₁ u₁) T τ‖ ≤
          (C₁ * |t₁ - t₂| + ‖x₁ - x₂‖) * Real.exp (C₂ * (T - t₀)) := by
        have h1 : ‖x₂ - caratheodoryTraj f t₁ x₁ u₁ (β₁ u₁) T τ‖ ≤
            ‖x₂ - x₁‖ + ‖x₁ - caratheodoryTraj f t₁ x₁ u₁ (β₁ u₁) T τ‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        rw [norm_sub_rev x₂ x₁, norm_sub_rev x₁ (caratheodoryTraj f t₁ x₁ u₁ (β₁ u₁) T τ)] at h1
        have h2 : C₁ * |t₁ - t₂| + ‖x₁ - x₂‖ ≤
            (C₁ * |t₁ - t₂| + ‖x₁ - x₂‖) * Real.exp (C₂ * (T - t₀)) :=
          le_mul_of_one_le_right
            (add_nonneg (mul_nonneg hf.nonneg_bound (abs_nonneg _)) (norm_nonneg _)) hE_ge_one
        linarith
      have hg_diff : g x₂ - g (caratheodoryTraj f t₁ x₁ u₁ (β₁ u₁) T τ) ≤
          C_g * ((C₁ * |t₁ - t₂| + ‖x₁ - x₂‖) * Real.exp (C₂ * (T - t₀))) :=
        (le_abs_self _).trans ((hg.lip_le _ _).trans (mul_le_mul_of_nonneg_left hx₂_traj hg.nonneg))
      have hc_diff : -(c * (τ - t₁)) ≤ |c| * |t₁ - t₂| := by
        have h1 : |-(c * (τ - t₁))| = |c| * (τ - t₁) := by
          rw [abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
        have h2 : |c| * (τ - t₁) ≤ |c| * |t₁ - t₂| := by
          rw [← ht₂_sub]
          exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
        exact (le_abs_self _).trans (h1.trans_le h2)
      have hcost_diff : g x₂ - trajCost f g c t₁ T x₁ u₁ (β₁ u₁) τ ≤ M := by
        rw [trajCost_def]
        dsimp only [M]
        linarith
      dsimp only [M] at hcost_diff
      linarith
    · have hτ_t₂T : τ ∈ Icc t₂ T := ⟨hτ₂.le, hτ.2⟩
      have hpc₂_le : playerCost f g c t₂ T x₂ u₂ (β₂ u₂) ≤
          trajCost f g c t₂ T x₂ u₂ (β₂ u₂) τ := by
        rw [playerCost_def]
        exact csInf_le (bddBelow_trajCost_image f hg c t₂ T x₂ u₂ (β₂ u₂)) ⟨τ, hτ_t₂T, rfl⟩
      have hd₁ : IsDisturbanceOn D t₁ T (β₁ u₁) := (isNonanticipative_iff.mp hβ₁).1 u₁ hu₁
      have hd₂ : IsDisturbanceOn D t₂ T (β₂ u₂) := (isNonanticipative_iff.mp hβ₂).1 u₂ hu₂
      have hae_u : u₁ =ᵐ[volume.restrict (Icc t₂ T)] u₂ := ae_restrict_Icc_ite_right le_rfl
      have hae_d : β₁ u₁ =ᵐ[volume.restrict (Icc t₂ T)] β₂ u₂ := by rw [hβ₂_eq]
      have htraj := htraj_est u₁ u₂ (β₁ u₁) (β₂ u₂) hu₁ hu₂ hae_u hd₁ hd₂ hae_d τ hτ_t₂T
      have hg_diff : g (caratheodoryTraj f t₂ x₂ u₂ (β₂ u₂) T τ) -
          g (caratheodoryTraj f t₁ x₁ u₁ (β₁ u₁) T τ) ≤
          C_g * ((C₁ * |t₁ - t₂| + ‖x₁ - x₂‖) * Real.exp (C₂ * (T - t₀))) := by
        rw [norm_sub_rev] at htraj
        exact (le_abs_self _).trans ((hg.lip_le _ _).trans
          (mul_le_mul_of_nonneg_left htraj hg.nonneg))
      have hc_diff : c * (τ - t₂) - c * (τ - t₁) ≤ |c| * |t₁ - t₂| := by
        have heq : c * (τ - t₂) - c * (τ - t₁) = (-c) * (t₂ - t₁) := by ring
        rw [heq, ht₂_sub]
        exact (le_abs_self _).trans (by rw [abs_mul, abs_neg, abs_of_nonneg (abs_nonneg _)])
      have hcost_diff : trajCost f g c t₂ T x₂ u₂ (β₂ u₂) τ -
          trajCost f g c t₁ T x₁ u₁ (β₁ u₁) τ ≤ M := by
        rw [trajCost_def, trajCost_def]
        dsimp only [M]
        linarith
      dsimp only [M] at hcost_diff
      linarith

end LipschitzHelpers

/-- Global Lipschitz bound for `valueFun` on `[t₀, T] × ℝ^m` (`\label{lemma_lipschitz_value_fnc}`).
-/
theorem abs_valueFun_sub_le {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc t₀ T) (ht₂ : t₂ ∈ Icc t₀ T)
    (x₁ x₂ : EuclideanSpace ℝ (Fin m)) :
    |valueFun f U D g c t₁ T x₁ - valueFun f U D g c t₂ T x₂| ≤
      (|c| + C_g * C₁ * Real.exp (C₂ * (T - t₀))) * |t₁ - t₂| +
        C_g * Real.exp (C₂ * (T - t₀)) * ‖x₁ - x₂‖ := by
  rcases le_total t₁ t₂ with hle | hle
  · exact valueFun_sub_le_of_le hf hg c ht₁ ht₂ hle x₁ x₂
  · rw [abs_sub_comm (valueFun f U D g c t₁ T x₁), abs_sub_comm t₁ t₂, norm_sub_rev x₁ x₂]
    exact valueFun_sub_le_of_le hf hg c ht₂ ht₁ hle x₂ x₁

/-- Joint continuity of `valueFun` on `[t₀, T] × ℝ^m`. -/
theorem continuousOn_valueFun {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (c : ℝ) :
    ContinuousOn (Function.uncurry (fun t x ↦ valueFun f U D g c t T x))
      (Icc t₀ T ×ˢ Set.univ) := by
  let L : ℝ := max (|c| + C_g * C₁ * Real.exp (C₂ * (T - t₀)))
    (C_g * Real.exp (C₂ * (T - t₀)))
  have hL_nn : 0 ≤ L := le_max_of_le_right (mul_nonneg hg.nonneg (Real.exp_pos _).le)
  have hLip : LipschitzOnWith (2 * L).toNNReal
      (Function.uncurry (fun t x ↦ valueFun f U D g c t T x)) (Icc t₀ T ×ˢ Set.univ) := by
    refine LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have hbd := abs_valueFun_sub_le hf hg c hq₁.1 hq₂.1 q₁.2 q₂.2
    have hdt : |q₁.1 - q₂.1| ≤ dist q₁ q₂ := by
      rw [← Real.dist_eq]
      exact (le_max_left _ _).trans (le_rfl : dist q₁ q₂ ≤ dist q₁ q₂)
    have hdx : ‖q₁.2 - q₂.2‖ ≤ dist q₁ q₂ := by
      rw [← dist_eq_norm]
      exact (le_max_right _ _).trans (le_rfl : dist q₁ q₂ ≤ dist q₁ q₂)
    calc |valueFun f U D g c q₁.1 T q₁.2 - valueFun f U D g c q₂.1 T q₂.2|
        ≤ L * |q₁.1 - q₂.1| + L * ‖q₁.2 - q₂.2‖ := by
          refine hbd.trans (add_le_add ?_ ?_)
          · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ ≤ L * dist q₁ q₂ + L * dist q₁ q₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hdt hL_nn) (mul_le_mul_of_nonneg_left hdx hL_nn)
      _ = (2 * L) * dist q₁ q₂ := by ring
  exact hLip.continuousOn

/-- Joint continuity of `valueFunStar` on `[t₀, T] × ℝ^m`. -/
theorem continuousOn_valueFunStar {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g) :
    ContinuousOn (Function.uncurry (fun t x ↦ valueFunStar f U D g t T x))
      (Icc t₀ T ×ˢ Set.univ) := by
  have heq : (Function.uncurry fun t x ↦ valueFunStar f U D g t T x) =
      Function.uncurry (fun t x ↦ valueFun f U D g 0 t T x) := by
    ext ⟨t, x⟩
    exact valueFunStar_def f U D g t T x
  rw [heq]
  exact continuousOn_valueFun hf hg 0

/-- Joint continuity of `upperValueFun` on `[t₀, T] × ℝ^m`. -/
theorem continuousOn_upperValueFun {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (ε₂ : ℝ) :
    ContinuousOn (Function.uncurry (fun t x ↦ upperValueFun f U D g ε₂ t T x))
      (Icc t₀ T ×ˢ Set.univ) := by
  have heq : (Function.uncurry fun t x ↦ upperValueFun f U D g ε₂ t T x) =
      Function.uncurry (fun t x ↦ valueFun f U D g ε₂ t T x) := by
    ext ⟨t, x⟩
    exact upperValueFun_def f U D g ε₂ t T x
  rw [heq]
  exact continuousOn_valueFun hf hg ε₂

/-- Joint continuity of `lowerValueFun` on `[t₀, T] × ℝ^m`. -/
theorem continuousOn_lowerValueFun {m k l : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {D : Set (EuclideanSpace ℝ (Fin l))}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {t₀ T C₁ C₂ C_g : ℝ} (hf : IsGameDynamics f U D t₀ T C₁ C₂) (hg : IsTargetCost g C_g)
    (ε₂ : ℝ) :
    ContinuousOn (Function.uncurry (fun t x ↦ lowerValueFun f U D g ε₂ t T x))
      (Icc t₀ T ×ˢ Set.univ) := by
  have heq : (Function.uncurry fun t x ↦ lowerValueFun f U D g ε₂ t T x) =
      Function.uncurry (fun t x ↦ valueFun f U D g (-ε₂) t T x) := by
    ext ⟨t, x⟩
    exact lowerValueFun_def f U D g ε₂ t T x
  rw [heq]
  exact continuousOn_valueFun hf hg (-ε₂)

end Papers.arxiv_2503_23912
