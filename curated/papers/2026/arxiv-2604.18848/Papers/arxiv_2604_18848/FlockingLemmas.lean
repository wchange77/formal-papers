module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Jan Haskovec, Cristina
   Pignotti, "Consensus and flocking with transmission and reaction delays", arXiv:2604.18848,
   https://arxiv.org/abs/2604.18848, DOI: https://doi.org/10.1016/j.nonrwa.2026.104776. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2604_18848.Auxiliary
public import Papers.arxiv_2604_18848.BlockOscillation
public import Papers.arxiv_2604_18848.Halanay

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4 Velocity and Position Estimates for Delayed Cucker--Smale Systems

Formalization of the Section 4 Lyapunov--Krasovskii and delayed-separation estimates
(Lemmas 4.1--4.5) and the Section 4.1 delayed position no-escape barrier estimate in
`arXiv:2604.18848`, together with their nonmonotone-influence extensions.

## Main declarations

* `Papers.arxiv_2604_18848.ae_deriv_lkFunctional_vel_le`: Lemma 4.1 (`\label{lem:Gder}`,
  `\eqref{G:noextratermCS}`).
* `Papers.arxiv_2604_18848.lkFunctional_vel_le_calZSeq`: Lemma 4.2 (`\label{lem:GBound}`,
  `\eqref{eq:GBound}`).
* `Papers.arxiv_2604_18848.norm_vel_sub_delayed_le`: Lemma 4.3 (`\label{lem:est_vi_vj}`,
  `\eqref{est_vi_vj}`).
* `Papers.arxiv_2604_18848.norm_pos_sub_delayed_le`: Lemma 4.4 (`\label{lem:CS:xi_xj}`,
  `\eqref{CS:xi_xj}`).
* `Papers.arxiv_2604_18848.norm_pos_sub_delayed_at_two_tau_le`: Lemma 4.5
  (`\label{lem:CS:bndxtau}`, `\eqref{CS:bndxtau}`).
* `Papers.arxiv_2604_18848.flocking_no_escape`: Section 4.1
  delayed position no-escape barrier estimate on `[2τ, ∞)`.

## Source correspondence

* `TransReactDelay_April_20_2026.tex`: Section 4 (`\label{lem:Gder}` through
  `\label{lem:CS:bndxtau}`) and Section 4.1 (`\label{subsec:flocking}` no-escape barrier).
-/

public section

namespace Papers.arxiv_2604_18848

open Filter MeasureTheory PaperLib Set Topology

/-! ### 1. Section 4 Velocity Lyapunov--Krasovskii Estimates (Lemmas 4.1--4.3) -/

section VelocityLemmas

variable {N : ℕ} [NeZero N] {E : Type*}

omit [NeZero N] in
/-- Embedding of a second-order delayed Cucker--Smale solution with a continuous positive
influence function bounded by `1` (without monotonicity) into `IsDelayedInteractionSol` for the
velocities `v`. -/
theorem toDelayedInteractionSol_of_nonmonotone (hN : 2 ≤ N)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Set.Ici 0))
    (hpos : ∀ u ≥ 0, 0 < ψ u) (hle : ∀ u ≥ 0, ψ u ≤ 1)
    {σ τ : ℝ} {x0 v0 x v : Fin N → ℝ → E}
    (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v) :
    IsDelayedInteractionSol N (commRate N ψ x σ τ) σ τ v
      (fun i t ↦ ∑ j ∈ Finset.univ.erase i,
        commRate N ψ x σ τ i j t • (v j (t - τ) - v i (t - σ))) := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcont_sum : ∀ (s : Finset (Fin N)) (f : Fin N → ℝ → E) (S : Set ℝ),
      (∀ j ∈ s, ContinuousOn (f j) S) → ContinuousOn (fun t ↦ ∑ j ∈ s, f j t) S := by
    classical
    intro s f S hf
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  have ha_cont : ∀ i j, ContinuousOn (commRate N ψ x σ τ i j) (Set.Ici 0) := by
    intro i j
    have heq : commRate N ψ x σ τ i j =
        fun t ↦ (1 / ((N : ℝ) - 1)) * ψ ‖x i (t - σ) - x j (t - τ)‖ := by
      ext t; exact commRate_def N ψ x σ τ i j t
    rw [heq]
    refine continuousOn_const.mul (hcont.comp ?_ fun t _ ↦ norm_nonneg _)
    refine ((hcs.continuousOn_pos i).comp (continuousOn_id.sub continuousOn_const)
      fun t ht ↦ ?_).sub
      ((hcs.continuousOn_pos j).comp (continuousOn_id.sub continuousOn_const)
      fun t ht ↦ ?_) |>.norm
    · exact show -τ ≤ t - σ by linarith [show 0 ≤ t from ht, hcs.sigma_le_tau]
    · exact show -τ ≤ t - τ by linarith [show 0 ≤ t from ht]
  rw [isDelayedInteractionSol_iff]
  refine ⟨hcs.sigma_nonneg, hcs.sigma_le_tau, hcs.continuousOn_vel, ?_, ?_,
    fun i t ht ↦ hcs.hasDerivAt_vel i ht, fun _ _ _ ↦ rfl⟩
  · intro i
    refine hcont_sum _ _ _ fun j _ ↦ (ha_cont i j).smul ?_
    refine ((hcs.continuousOn_vel j).comp (continuousOn_id.sub continuousOn_const)
      fun t ht ↦ ?_).sub
      ((hcs.continuousOn_vel i).comp (continuousOn_id.sub continuousOn_const)
      fun t ht ↦ ?_)
    · exact show -τ ≤ t - τ by linarith [show 0 ≤ t from ht]
    · exact show -τ ≤ t - σ by linarith [show 0 ≤ t from ht, hcs.sigma_le_tau]
  · intro i j t _
    rw [commRate_def]
    refine ⟨mul_nonneg (one_div_pos.mpr hN1_pos).le (hpos _ (norm_nonneg _)).le, ?_⟩
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hle _ (norm_nonneg _)) (one_div_pos.mpr hN1_pos).le

/-- **Lemma 4.1** (`\label{lem:Gder}`, `\eqref{G:noextratermCS}`): differential inequality for the
velocity Lyapunov--Krasovskii functional `lkFunctional v β τ` on `(2τ, ∞)`. -/
theorem ae_deriv_lkFunctional_vel_le (hN : 2 ≤ N)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → ℝ} (hψ : IsInfluenceFn ψ) {σ τ β : ℝ}
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v)
    (hβ : 0 < β) (hβτ : 2 * β * Real.exp (-2 * τ) - 4 * τ - β ≥ 0) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi (2 * τ)),
      deriv (lkFunctional v β τ) t ≤
        4 * (∫ s in (t - τ)..t, lkFunctional v β τ (s - τ)) -
        ((N : ℝ) - 1) * minCommRate N ψ x σ τ t * lkFunctional v β τ t +
        β * (1 - Real.exp (-2 * τ)) * lkFunctional v β τ (t - τ) := by
  simpa only [minCommRate_def, minWeight_def] using
    ae_deriv_lkFunctional_le hN (hcs.toDelayedInteractionSol hN hψ) hβ hβτ

/-- **Lemma 4.2** (`\label{lem:GBound}`, `\eqref{eq:GBound}`): initial-window bound for the
velocity Lyapunov--Krasovskii functional on `[0, 2τ]`. -/
theorem lkFunctional_vel_le_calZSeq (hN : 2 ≤ N)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → ℝ} (hψ : IsInfluenceFn ψ) {σ τ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v)
    (K : ℕ) (hK : 2 * τ ≤ (K : ℝ) * σ) {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * τ)) :
    lkFunctional v β τ t ≤ calZSeq σ β τ K * Dynamics.windowDiam v0 τ 0 := by
  have hwd : Dynamics.windowDiam v τ 0 = Dynamics.windowDiam v0 τ 0 :=
    windowDiam_zero_eq_of_eqOn fun i s hs ↦ (hcs.eqOn_init i hs).2
  rw [← hwd]
  exact lkFunctional_le_calZSeq hN (hcs.toDelayedInteractionSol hN hψ) hσ hβ K hK ht

/-- **Lemma 4.3** (`\label{lem:est_vi_vj}`, `\eqref{est_vi_vj}`): delayed velocity difference
estimate for all `i, j` and `t ≥ 2τ`. -/
theorem norm_vel_sub_delayed_le (hN : 2 ≤ N)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → ℝ} (hψ : IsInfluenceFn ψ) {σ τ β : ℝ} (hβ : 0 < β)
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v)
    (i j : Fin N) {t : ℝ} (ht : 2 * τ ≤ t) :
    ‖v j (t - τ) - v i (t - σ)‖ ≤
      Dynamics.configDiam v (t - τ) +
        (∫ s in (t - τ)..(t - σ), Dynamics.configDiam v (s - τ)) +
        β⁻¹ * Real.exp (2 * τ) * lkFunctional v β τ (t - σ) :=
  norm_sub_delayed_le hN (hcs.toDelayedInteractionSol hN hψ) hβ i j ht

end VelocityLemmas

/-! ### 2. Delayed Position Estimates (Lemmas 4.4 and 4.5) -/

section PositionLemmas

variable {N : ℕ} [NeZero N] {E : Type*}

/-- Nonmonotone-influence version of Lemma 4.4 (`\label{lem:CS:xi_xj}`, `\eqref{CS:xi_xj}`):
delayed position separation estimate on `[2τ, ∞)` in terms of `lkFunctional v β τ`. -/
theorem norm_pos_sub_delayed_le_aux (hN : 2 ≤ N)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Set.Ici 0))
    (hpos : ∀ u ≥ 0, 0 < ψ u) (hle : ∀ u ≥ 0, ψ u ≤ 1)
    {σ τ β : ℝ} (hβ : 0 < β) {x0 v0 x v : Fin N → ℝ → E}
    (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v) (i j : Fin N)
    {t : ℝ} (ht : 2 * τ ≤ t) :
    ‖x j (t - τ) - x i (t - σ)‖ ≤
      ‖x j τ - x i (2 * τ - σ)‖ +
        ∫ s in (2 * τ)..t, (lkFunctional v β τ (s - τ) +
          β⁻¹ * Real.exp (2 * τ) * lkFunctional v β τ (s - σ) +
          ∫ r in (s - τ)..(s - σ), lkFunctional v β τ (r - τ)) := by
  have hz := toDelayedInteractionSol_of_nonmonotone hN hcont hpos hle hcs
  have hσ : 0 ≤ σ := hcs.sigma_nonneg
  have hστ : σ ≤ τ := hcs.sigma_le_tau
  have hτ : 0 ≤ τ := hσ.trans hστ
  let φ : ℝ → E := fun s ↦ x j (s - τ) - x i (s - σ)
  let dφ : ℝ → E := fun s ↦ v j (s - τ) - v i (s - σ)
  let G : ℝ → ℝ := lkFunctional v β τ
  have hφ_cont : ContinuousOn φ (Set.Icc (2 * τ) t) :=
    ((hcs.continuousOn_pos j).comp (continuousOn_id.sub continuousOn_const) fun s hs ↦ by
      change -τ ≤ s - τ; linarith [hs.1, hτ]).sub
      ((hcs.continuousOn_pos i).comp (continuousOn_id.sub continuousOn_const) fun s hs ↦ by
        change -τ ≤ s - σ; linarith [hs.1, hστ, hτ])
  have hdφ_cont : ContinuousOn dφ (Set.Icc (2 * τ) t) :=
    ((hcs.continuousOn_vel j).comp (continuousOn_id.sub continuousOn_const) fun s hs ↦ by
      change -τ ≤ s - τ; linarith [hs.1, hτ]).sub
      ((hcs.continuousOn_vel i).comp (continuousOn_id.sub continuousOn_const) fun s hs ↦ by
        change -τ ≤ s - σ; linarith [hs.1, hστ, hτ])
  have hdφ_int : IntervalIntegrable dφ volume (2 * τ) t := hdφ_cont.intervalIntegrable_of_Icc ht
  have hφ_deriv : ∀ s ∈ Set.Ioo (2 * τ) t, HasDerivAt φ (dφ s) s := fun s hs ↦ by
    have hs1 : 0 < s - τ := by linarith [hs.1, hτ]
    have hs2 : 0 < s - σ := by linarith [hs.1, hστ]
    have h1 : HasDerivAt (fun u ↦ x j (u - τ)) (v j (s - τ)) s := by
      simpa only [Function.comp_def, one_smul] using
        (hcs.hasDerivAt_pos j hs1).scomp s ((hasDerivAt_id' s).sub_const τ)
    have h2 : HasDerivAt (fun u ↦ x i (u - σ)) (v i (s - σ)) s := by
      simpa only [Function.comp_def, one_smul] using
        (hcs.hasDerivAt_pos i hs2).scomp s ((hasDerivAt_id' s).sub_const σ)
    exact h1.sub h2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hφ_cont hφ_deriv hdφ_int
  have hφ_sub : x j (t - τ) - x i (t - σ) =
      (x j τ - x i (2 * τ - σ)) + ∫ s in (2 * τ)..t, dφ s := by
    have h2τ : φ (2 * τ) = x j τ - x i (2 * τ - σ) := by
      dsimp only [φ]; congr 2; ring
    have ht_eq : φ t = x j (t - τ) - x i (t - σ) := rfl
    rw [← h2τ, ← ht_eq, hftc]; abel
  have hnorm_split : ‖x j (t - τ) - x i (t - σ)‖ ≤
      ‖x j τ - x i (2 * τ - σ)‖ + ∫ s in (2 * τ)..t, ‖dφ s‖ := by
    rw [hφ_sub]
    exact (norm_add_le _ _).trans (by
      gcongr; exact intervalIntegral.norm_integral_le_integral_norm ht)
  have hG_cont : ContinuousOn G (Set.Ici 0) := (hz.locallyAC_lkFunctional β).continuousOn
  have hG_tau_int : IntervalIntegrable (fun s ↦ G (s - τ)) volume (2 * τ) t :=
    (hG_cont.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦ by
      change 0 ≤ s - τ; linarith [hs.1, hτ]).intervalIntegrable_of_Icc ht
  have hG_sig_int : IntervalIntegrable (fun s ↦ β⁻¹ * Real.exp (2 * τ) * G (s - σ))
      volume (2 * τ) t :=
    (continuousOn_const.mul (hG_cont.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦ by
      change 0 ≤ s - σ; linarith [hs.1, hστ])).intervalIntegrable_of_Icc ht
  have hG_double_cont : ContinuousOn (fun s ↦ ∫ r in (s - τ)..(s - σ), G (r - τ))
      (Set.Icc (2 * τ) t) := by
    have hcongr : EqOn (fun s ↦ ∫ r in (s - τ)..(s - σ), G (r - τ))
        (fun s ↦ ∫ u in (s - 2 * τ)..(s - σ - τ), G u) (Set.Icc (2 * τ) t) := fun s _ ↦ by
      dsimp only
      rw [intervalIntegral.integral_comp_sub_right G τ]
      congr 1; ring
    refine ContinuousOn.congr ?_ hcongr
    exact continuousOn_integral_endpoints hG_cont (by fun_prop) (by fun_prop)
      (fun s hs ↦ by linarith [hs.1])
      (fun s hs ↦ by linarith [hs.1, hστ])
  have hint_mono : ∫ s in (2 * τ)..t, ‖dφ s‖ ≤
      ∫ s in (2 * τ)..t, (G (s - τ) + β⁻¹ * Real.exp (2 * τ) * G (s - σ) +
        ∫ r in (s - τ)..(s - σ), G (r - τ)) := by
    refine intervalIntegral.integral_mono_on ht hdφ_int.norm
      ((hG_tau_int.add hG_sig_int).add (hG_double_cont.intervalIntegrable_of_Icc ht))
      fun s hs ↦ ?_
    have hs2τ : 2 * τ ≤ s := hs.1
    have hvel := norm_sub_delayed_le hN hz hβ i j hs2τ
    have h1 : Dynamics.configDiam v (s - τ) ≤ G (s - τ) :=
      hz.configDiam_le_lkFunctional hβ.le (by linarith [hs2τ, hτ])
    have h2 : ∫ r in (s - τ)..(s - σ), Dynamics.configDiam v (r - τ) ≤
        ∫ r in (s - τ)..(s - σ), G (r - τ) := by
      refine intervalIntegral.integral_mono_on (sub_le_sub_left hστ s)
        (hz.intervalIntegrable_configDiam_sub (by linarith [hs2τ, hτ]) (sub_le_sub_left hστ s))
        ((hG_cont.comp (continuousOn_id.sub continuousOn_const) fun r hr ↦ by
          change 0 ≤ r - τ; linarith [hs2τ, hr.1]).intervalIntegrable_of_Icc
          (sub_le_sub_left hστ s))
        fun r hr ↦ hz.configDiam_le_lkFunctional hβ.le (by linarith [hs2τ, hr.1])
    dsimp only [dφ]
    linarith
  linarith

/-- **Lemma 4.4** (`\label{lem:CS:xi_xj}`, `\eqref{CS:xi_xj}`): delayed position separation
estimate on `[2τ, ∞)` in terms of `lkFunctional v β τ`. -/
theorem norm_pos_sub_delayed_le (hN : 2 ≤ N)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → ℝ} (hψ : IsInfluenceFn ψ) {σ τ β : ℝ} (hβ : 0 < β)
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v)
    (i j : Fin N) {t : ℝ} (ht : 2 * τ ≤ t) :
    ‖x j (t - τ) - x i (t - σ)‖ ≤
      ‖x j τ - x i (2 * τ - σ)‖ +
        ∫ s in (2 * τ)..t, (lkFunctional v β τ (s - τ) +
          β⁻¹ * Real.exp (2 * τ) * lkFunctional v β τ (s - σ) +
          ∫ r in (s - τ)..(s - σ), lkFunctional v β τ (r - τ)) :=
  norm_pos_sub_delayed_le_aux hN hψ.continuousOn (fun _ hu ↦ hψ.pos hu)
    (fun _ hu ↦ hψ.le_one hu) hβ hcs i j ht

/-- Nonmonotone-influence version of Lemma 4.5 (`\label{lem:CS:bndxtau}`, `\eqref{CS:bndxtau}`):
bound on `‖x j τ - x i (2 * τ - σ)‖` in terms of `Dynamics.windowDiam x0 τ 0`, `calWSeq σ K`,
and `Dynamics.windowDiam v0 τ 0`. -/
theorem norm_pos_sub_delayed_at_two_tau_le_aux (hN : 2 ≤ N)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Set.Ici 0))
    (hpos : ∀ u ≥ 0, 0 < ψ u) (hle : ∀ u ≥ 0, ψ u ≤ 1)
    {σ τ : ℝ} (hσ : 0 < σ) {x0 v0 x v : Fin N → ℝ → E}
    (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v) (i j : Fin N)
    {K : ℕ} (hK1 : 1 ≤ K) (hK : 2 * τ ≤ (K : ℝ) * σ) :
    ‖x j τ - x i (2 * τ - σ)‖ ≤
      Dynamics.windowDiam x0 τ 0 + calWSeq σ K * Dynamics.windowDiam v0 τ 0 := by
  have hz := toDelayedInteractionSol_of_nonmonotone hN hcont hpos hle hcs
  have hστ : σ ≤ τ := hcs.sigma_le_tau
  have hτ : 0 ≤ τ := hσ.le.trans hστ
  let φ : ℝ → E := fun s ↦ x j (s - τ + σ) - x i s
  let dφ : ℝ → E := fun s ↦ v j (s - τ + σ) - v i s
  have h0_le_τσ : 0 ≤ τ - σ := sub_nonneg.mpr hστ
  have hτσ_le_2τσ : τ - σ ≤ 2 * τ - σ := by linarith
  have h0_le_2τσ : 0 ≤ 2 * τ - σ := h0_le_τσ.trans hτσ_le_2τσ
  have hφ_cont1 : ContinuousOn φ (Set.Icc 0 (τ - σ)) :=
    ((hcs.continuousOn_pos j).comp
      ((continuousOn_id.sub continuousOn_const).add continuousOn_const)
      fun s hs ↦ by change -τ ≤ s - τ + σ; linarith [hs.1, hσ]).sub
      ((hcs.continuousOn_pos i).mono fun s hs ↦ by change -τ ≤ s; linarith [hs.1, hτ])
  have hφ_cont2 : ContinuousOn φ (Set.Icc (τ - σ) (2 * τ - σ)) :=
    ((hcs.continuousOn_pos j).comp
      ((continuousOn_id.sub continuousOn_const).add continuousOn_const)
      fun s hs ↦ by change -τ ≤ s - τ + σ; linarith [hs.1, hτ]).sub
      ((hcs.continuousOn_pos i).mono fun s hs ↦ by change -τ ≤ s; linarith [hs.1, h0_le_τσ, hτ])
  have hdφ_cont : ContinuousOn dφ (Set.Icc 0 (2 * τ - σ)) :=
    ((hcs.continuousOn_vel j).comp
      ((continuousOn_id.sub continuousOn_const).add continuousOn_const)
      fun s hs ↦ by change -τ ≤ s - τ + σ; linarith [hs.1, hσ]).sub
      ((hcs.continuousOn_vel i).mono fun s hs ↦ by change -τ ≤ s; linarith [hs.1, hτ])
  have hdφ_int1 : IntervalIntegrable dφ volume 0 (τ - σ) :=
    (hdφ_cont.mono (Set.Icc_subset_Icc_right hτσ_le_2τσ)).intervalIntegrable_of_Icc h0_le_τσ
  have hdφ_int2 : IntervalIntegrable dφ volume (τ - σ) (2 * τ - σ) :=
    (hdφ_cont.mono (Set.Icc_subset_Icc_left h0_le_τσ)).intervalIntegrable_of_Icc hτσ_le_2τσ
  have hφ_deriv1 : ∀ s ∈ Set.Ioo 0 (τ - σ), HasDerivAt φ (dφ s) s := fun s hs ↦ by
    have hu_mem : s - τ + σ ∈ Set.Ioo (-τ) 0 := ⟨by linarith [hs.1, hσ], by linarith [hs.2]⟩
    have hx_ev : x j =ᶠ[𝓝 (s - τ + σ)] x0 j := by
      refine Filter.mem_of_superset (Ioo_mem_nhds hu_mem.1 hu_mem.2) fun r hr ↦ ?_
      exact (hcs.eqOn_init j ⟨hr.1.le, hr.2.le⟩).1
    have hx0_deriv : HasDerivAt (x0 j) (v0 j (s - τ + σ)) (s - τ + σ) :=
      (hcs.hasDerivWithinAt_init j ⟨hu_mem.1.le, hu_mem.2.le⟩).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds hu_mem.1 hu_mem.2) fun _ hr ↦ ⟨hr.1.le, hr.2.le⟩)
    have hxj_deriv : HasDerivAt (x j) (v j (s - τ + σ)) (s - τ + σ) := by
      rw [(hcs.eqOn_init j ⟨hu_mem.1.le, hu_mem.2.le⟩).2]
      exact hx0_deriv.congr_of_eventuallyEq hx_ev
    have h1 : HasDerivAt (fun u ↦ x j (u - τ + σ)) (v j (s - τ + σ)) s := by
      simpa only [Function.comp_def, one_smul] using
        hxj_deriv.scomp s (((hasDerivAt_id' s).sub_const τ).add_const σ)
    have h2 : HasDerivAt (x i) (v i s) s := hcs.hasDerivAt_pos i hs.1
    exact h1.sub h2
  have hφ_deriv2 : ∀ s ∈ Set.Ioo (τ - σ) (2 * τ - σ), HasDerivAt φ (dφ s) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun u ↦ x j (u - τ + σ)) (v j (s - τ + σ)) s := by
      simpa only [Function.comp_def, one_smul] using
        (hcs.hasDerivAt_pos j (by linarith [hs.1])).scomp s
          (((hasDerivAt_id' s).sub_const τ).add_const σ)
    have h2 : HasDerivAt (x i) (v i s) s := hcs.hasDerivAt_pos i (by linarith [h0_le_τσ, hs.1])
    exact h1.sub h2
  have hftc1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0_le_τσ hφ_cont1 hφ_deriv1 hdφ_int1
  have hftc2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτσ_le_2τσ hφ_cont2 hφ_deriv2 hdφ_int2
  have hftc_all : ∫ s in 0..(2 * τ - σ), dφ s =
      (x j τ - x i (2 * τ - σ)) - (x j (-τ + σ) - x i 0) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hdφ_int1 hdφ_int2, hftc1, hftc2]
    dsimp only [φ]
    have hτ_eq : (2 * τ - σ) - τ + σ = τ := by ring
    have h0_eq : 0 - τ + σ = -τ + σ := by ring
    rw [hτ_eq, h0_eq]
    abel
  have hsplit_norm : ‖x j τ - x i (2 * τ - σ)‖ ≤
      ‖x j (-τ + σ) - x i 0‖ + ∫ s in 0..(2 * τ - σ), ‖dφ s‖ := by
    have heq : x j τ - x i (2 * τ - σ) =
        (x j (-τ + σ) - x i 0) + ∫ s in 0..(2 * τ - σ), dφ s := by
      rw [hftc_all]; abel
    rw [heq]
    exact (norm_add_le _ _).trans (by
      gcongr; exact intervalIntegral.norm_integral_le_integral_norm h0_le_2τσ)
  have hinit_bound : ‖x j (-τ + σ) - x i 0‖ ≤ Dynamics.windowDiam x0 τ 0 := by
    have h1 : (-τ + σ) ∈ Set.Icc (-τ) 0 := ⟨by linarith, by linarith⟩
    have h2 : (0 : ℝ) ∈ Set.Icc (-τ) 0 := ⟨by linarith, le_rfl⟩
    rw [(hcs.eqOn_init j h1).1, (hcs.eqOn_init i h2).1]
    exact Dynamics.norm_sub_le_windowDiam_of_mem (τ := τ) (n := 0)
      (fun l ↦ (hcs.continuousOn_pos_init l).mono fun s hs ↦ by
        simp only [Nat.cast_zero, zero_mul, zero_sub] at hs; exact hs)
      j i (by simp only [Nat.cast_zero, zero_mul, zero_sub]; exact h1)
      (by simp only [Nat.cast_zero, zero_mul, zero_sub]; exact h2)
  have hK_bound : 2 * τ - σ ≤ ((K - 1 : ℕ) : ℝ) * σ := by
    rw [Nat.cast_sub hK1, Nat.cast_one]
    linarith
  have hdφ_big : ContinuousOn dφ (Set.Icc 0 (((K - 1 : ℕ) : ℝ) * σ)) :=
    ((hcs.continuousOn_vel j).comp
      ((continuousOn_id.sub continuousOn_const).add continuousOn_const)
      fun s hs ↦ by change -τ ≤ s - τ + σ; linarith [hs.1, hσ]).sub
      ((hcs.continuousOn_vel i).mono fun s hs ↦ by change -τ ≤ s; linarith [hs.1, hτ])
  have hint_enlarge : ∫ s in 0..(2 * τ - σ), ‖dφ s‖ ≤
      ∫ s in 0..(((K - 1 : ℕ) : ℝ) * σ), ‖dφ s‖ :=
    integral_le_integral_sub_of_nonneg
      (hdφ_big.norm.intervalIntegrable_of_Icc (mul_nonneg (Nat.cast_nonneg _) hσ.le))
      h0_le_2τσ hK_bound fun _ _ ↦ norm_nonneg _
  have hsum_blocks : ∀ n : ℕ, ∫ s in 0..((n : ℝ) * σ), ‖dφ s‖ ≤
      (σ * ∑ m ∈ Finset.range n, ZSeq σ (m + 1)) * Dynamics.windowDiam v0 τ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hn0 : 0 ≤ (n : ℝ) * σ := mul_nonneg (Nat.cast_nonneg n) hσ.le
        have hn1 : (n : ℝ) * σ ≤ ((n + 1 : ℕ) : ℝ) * σ := by push_cast; nlinarith
        have h1 : IntervalIntegrable (fun s ↦ ‖dφ s‖) volume 0 ((n : ℝ) * σ) :=
          (((hcs.continuousOn_vel j).comp
            ((continuousOn_id.sub continuousOn_const).add continuousOn_const)
            fun s hs ↦ by change -τ ≤ s - τ + σ; linarith [hs.1, hσ]).sub
            ((hcs.continuousOn_vel i).mono fun s hs ↦ by
              change -τ ≤ s; linarith [hs.1, hτ])).norm.intervalIntegrable_of_Icc hn0
        have h2 : IntervalIntegrable (fun s ↦ ‖dφ s‖) volume ((n : ℝ) * σ)
            (((n + 1 : ℕ) : ℝ) * σ) :=
          (((hcs.continuousOn_vel j).comp
            ((continuousOn_id.sub continuousOn_const).add continuousOn_const)
            fun s hs ↦ by
              change -τ ≤ s - τ + σ
              linarith [hs.1, hn0, hσ]).sub
            ((hcs.continuousOn_vel i).mono fun s hs ↦ by
              change -τ ≤ s
              linarith [hs.1, hn0, hτ])).norm.intervalIntegrable_of_Icc hn1
        have hstep : ∫ s in ((n : ℝ) * σ)..(((n + 1 : ℕ) : ℝ) * σ), ‖dφ s‖ ≤
            σ * (ZSeq σ (n + 1) * Dynamics.windowDiam v0 τ 0) := by
          calc
            ∫ s in ((n : ℝ) * σ)..(((n + 1 : ℕ) : ℝ) * σ), ‖dφ s‖
              ≤ ∫ _s in ((n : ℝ) * σ)..(((n + 1 : ℕ) : ℝ) * σ),
                  (ZSeq σ (n + 1) * Dynamics.windowDiam v0 τ 0) := by
                refine intervalIntegral.integral_mono_on hn1 h2 intervalIntegrable_const
                  fun s hs ↦ ?_
                have hosc : ‖dφ s‖ ≤ blockOsc v σ τ (n + 1) :=
                  norm_sub_le_blockOsc_succ hσ.le hτ hcs.continuousOn_vel n j i
                    ⟨by linarith [hs.1, hn0, hσ], by linarith [hs.2, hστ]⟩ hs
                have hZ := blockOsc_le_ZSeq_mul hN hz (n + 1)
                have hwd : Dynamics.windowDiam v τ 0 = Dynamics.windowDiam v0 τ 0 :=
                  windowDiam_zero_eq_of_eqOn fun l r hr ↦ (hcs.eqOn_init l hr).2
                rw [hwd] at hZ
                exact hosc.trans hZ
            _ = σ * (ZSeq σ (n + 1) * Dynamics.windowDiam v0 τ 0) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                have hlen : (((n + 1 : ℕ) : ℝ) * σ) - ((n : ℝ) * σ) = σ := by push_cast; ring
                rw [hlen]
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, Finset.sum_range_succ]
        linarith
  have hshift_sum : ∑ m ∈ Finset.range (K - 1), ZSeq σ (m + 1) =
      ∑ k ∈ Finset.Ico 1 K, ZSeq σ k := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [Nat.add_comm]
  have hW : (σ * ∑ m ∈ Finset.range (K - 1), ZSeq σ (m + 1)) * Dynamics.windowDiam v0 τ 0 =
      calWSeq σ K * Dynamics.windowDiam v0 τ 0 := by
    rw [hshift_sum, calWSeq_eq_sigma_sum σ hK1]
  linarith [hsum_blocks (K - 1)]

/-- **Lemma 4.5** (`\label{lem:CS:bndxtau}`, `\eqref{CS:bndxtau}`): bound on
`‖x j τ - x i (2 * τ - σ)‖` in terms of `Dynamics.windowDiam x0 τ 0`, `calWSeq σ K`, and
`Dynamics.windowDiam v0 τ 0`. -/
theorem norm_pos_sub_delayed_at_two_tau_le (hN : 2 ≤ N)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → ℝ} (hψ : IsInfluenceFn ψ) {σ τ : ℝ} (hσ : 0 < σ)
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v)
    (i j : Fin N) {K : ℕ} (hK1 : 1 ≤ K) (hK : 2 * τ ≤ (K : ℝ) * σ) :
    ‖x j τ - x i (2 * τ - σ)‖ ≤
      Dynamics.windowDiam x0 τ 0 + calWSeq σ K * Dynamics.windowDiam v0 τ 0 :=
  norm_pos_sub_delayed_at_two_tau_le_aux hN hψ.continuousOn (fun _ hu ↦ hψ.pos hu)
    (fun _ hu ↦ hψ.le_one hu) hσ hcs i j hK1 hK

end PositionLemmas

/-! ### 3. Delayed Position No-Escape Estimate (Section 4.1) -/

section NoEscapeLemmas

variable {N : ℕ} [NeZero N] {E : Type*}

omit [NeZero N] in
private lemma integral_exp_neg_mul_sub {C c a b : ℝ} (hC : C ≠ 0) :
    ∫ s in a..b, Real.exp (-C * (s - c)) =
      (Real.exp (-C * (a - c)) - Real.exp (-C * (b - c))) / C := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun u ↦ -Real.exp (-C * (u - c)) / C) (Real.exp (-C * (s - c))) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ -C * (u - c)) (-C) s := by
      simpa using ((hasDerivAt_id' s).sub_const c).const_mul (-C)
    exact ((h1.exp.neg).div_const C).congr_deriv (by field_simp [hC])
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s ↦ Real.exp (-C * (s - c))).intervalIntegrable a b)
  rw [heval]
  ring

omit [NeZero N] in
private lemma flocking_delayed_int_bound {G : ℝ → ℝ} (hG_cont : ContinuousOn G (Set.Ici 0))
    {σ τ β C M T : ℝ} (hσ : 0 ≤ σ) (hστ : σ ≤ τ) (hβ : 0 < β) (hC : 0 < C)
    (hM : 0 < M) (hT : 2 * τ < T)
    (hG_all : ∀ u ∈ Set.Icc 0 T, G u ≤ M * Real.exp (-C * (u - 2 * τ))) :
    ∫ s in (2 * τ)..T, (G (s - τ) + β⁻¹ * Real.exp (2 * τ) * G (s - σ) +
        ∫ r in (s - τ)..(s - σ), G (r - τ)) <
      (Real.exp (C * τ) / C) * (1 + β⁻¹ * Real.exp (2 * τ + C * σ) +
        Real.exp (C * τ) * (τ - σ)) * M := by
  have hτ : 0 ≤ τ := hσ.trans hστ
  have hG_tau_int : IntervalIntegrable (fun s ↦ G (s - τ)) volume (2 * τ) T :=
    (hG_cont.comp (continuousOn_id.sub continuousOn_const) fun s hs ↦ by
      change 0 ≤ s - τ; linarith [hs.1, hτ]).intervalIntegrable_of_Icc hT.le
  have hG_sig0_int : IntervalIntegrable (fun s ↦ G (s - σ)) volume (2 * τ) T :=
    (hG_cont.comp (by fun_prop : ContinuousOn (fun s ↦ s - σ) (Set.Icc (2 * τ) T))
      fun s hs ↦ by change 0 ≤ s - σ; linarith [hs.1, hστ]).intervalIntegrable_of_Icc hT.le
  have hG_sig_int : IntervalIntegrable (fun s ↦ β⁻¹ * Real.exp (2 * τ) * G (s - σ))
      volume (2 * τ) T := hG_sig0_int.const_mul (β⁻¹ * Real.exp (2 * τ))
  have hG_dbl_cont : ContinuousOn (fun s ↦ ∫ r in (s - τ)..(s - σ), G (r - τ))
      (Set.Icc (2 * τ) T) := by
    have hcongr : EqOn (fun s ↦ ∫ r in (s - τ)..(s - σ), G (r - τ))
        (fun s ↦ ∫ u in (s - 2 * τ)..(s - σ - τ), G u) (Set.Icc (2 * τ) T) := fun s _ ↦ by
      dsimp only; rw [intervalIntegral.integral_comp_sub_right G τ]; congr 1; ring
    exact ContinuousOn.congr (continuousOn_integral_endpoints hG_cont (by fun_prop) (by fun_prop)
      (fun s hs ↦ by linarith [hs.1]) (fun s hs ↦ by linarith [hs.1, hστ])) hcongr
  have hG_dbl_int : IntervalIntegrable (fun s ↦ ∫ r in (s - τ)..(s - σ), G (r - τ))
      volume (2 * τ) T := hG_dbl_cont.intervalIntegrable_of_Icc hT.le
  have h_tau : ∫ s in (2 * τ)..T, G (s - τ) < (Real.exp (C * τ) / C) * M := by
    have h_mono : ∫ s in (2 * τ)..T, G (s - τ) ≤
        ∫ s in (2 * τ)..T, M * Real.exp (-C * (s - 3 * τ)) :=
      intervalIntegral.integral_mono_on hT.le hG_tau_int
        ((by fun_prop : Continuous fun s ↦ M * Real.exp (-C * (s - 3 * τ))).intervalIntegrable
          _ _) fun s hs ↦ by
          have h := hG_all (s - τ) ⟨by linarith [hs.1, hτ], by linarith [hs.2, hτ]⟩
          rwa [show s - τ - 2 * τ = s - 3 * τ by ring] at h
    have h_eq : ∫ s in (2 * τ)..T, M * Real.exp (-C * (s - 3 * τ)) =
        M * (Real.exp (C * τ) / C) -
          M * (Real.exp (C * τ) * Real.exp (-C * (T - 2 * τ)) / C) := by
      rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_sub hC.ne']
      have h1 : Real.exp (-C * (2 * τ - 3 * τ)) = Real.exp (C * τ) := by congr 1; ring
      have h2 : Real.exp (-C * (T - 3 * τ)) =
          Real.exp (C * τ) * Real.exp (-C * (T - 2 * τ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1, h2, sub_div]; ring
    have hrem : 0 < M * (Real.exp (C * τ) * Real.exp (-C * (T - 2 * τ)) / C) :=
      mul_pos hM (div_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hC)
    linarith
  have h_sig : ∫ s in (2 * τ)..T, β⁻¹ * Real.exp (2 * τ) * G (s - σ) ≤
      (Real.exp (C * τ) / C) * (β⁻¹ * Real.exp (2 * τ + C * σ)) * M := by
    have h_mono : ∫ s in (2 * τ)..T, G (s - σ) ≤
        ∫ s in (2 * τ)..T, M * Real.exp (-C * (s - (σ + 2 * τ))) :=
      intervalIntegral.integral_mono_on hT.le hG_sig0_int
        ((by fun_prop :
          Continuous fun s ↦ M * Real.exp (-C * (s - (σ + 2 * τ)))).intervalIntegrable _ _)
        fun s hs ↦ by
          have h := hG_all (s - σ) ⟨by linarith [hs.1, hστ], by linarith [hs.2, hσ]⟩
          rwa [show s - σ - 2 * τ = s - (σ + 2 * τ) by ring] at h
    have h_eq : ∫ s in (2 * τ)..T, M * Real.exp (-C * (s - (σ + 2 * τ))) =
        M * (Real.exp (C * σ) / C) -
          M * (Real.exp (C * σ) * Real.exp (-C * (T - 2 * τ)) / C) := by
      rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_sub hC.ne']
      have h1 : Real.exp (-C * (2 * τ - (σ + 2 * τ))) = Real.exp (C * σ) := by congr 1; ring
      have h2 : Real.exp (-C * (T - (σ + 2 * τ))) =
          Real.exp (C * σ) * Real.exp (-C * (T - 2 * τ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1, h2, sub_div]; ring
    have hrem : 0 ≤ M * (Real.exp (C * σ) * Real.exp (-C * (T - 2 * τ)) / C) :=
      mul_nonneg hM.le (div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hC.le)
    have h_raw : ∫ s in (2 * τ)..T, G (s - σ) ≤ M * (Real.exp (C * σ) / C) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h_raw
      (mul_nonneg (inv_nonneg.mpr hβ.le) (Real.exp_pos (2 * τ)).le)
    have h_exp1 : Real.exp (2 * τ) * Real.exp (C * σ) = Real.exp (2 * τ + C * σ) :=
      (Real.exp_add _ _).symm
    have h_eq1 : β⁻¹ * Real.exp (2 * τ) * (M * (Real.exp (C * σ) / C)) =
        (1 / C) * (β⁻¹ * Real.exp (2 * τ + C * σ) * M) := by
      calc
        β⁻¹ * Real.exp (2 * τ) * (M * (Real.exp (C * σ) / C))
          = (1 / C) * (β⁻¹ * (Real.exp (2 * τ) * Real.exp (C * σ)) * M) := by ring
        _ = (1 / C) * (β⁻¹ * Real.exp (2 * τ + C * σ) * M) := by rw [h_exp1]
    have h1_le : 1 / C ≤ Real.exp (C * τ) / C :=
      div_le_div_of_nonneg_right (Real.one_le_exp (mul_nonneg hC.le hτ)) hC.le
    have h2 : (1 / C) * (β⁻¹ * Real.exp (2 * τ + C * σ) * M) ≤
        (Real.exp (C * τ) / C) * (β⁻¹ * Real.exp (2 * τ + C * σ) * M) :=
      mul_le_mul_of_nonneg_right h1_le
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr hβ.le) (Real.exp_pos _).le) hM.le)
    rw [intervalIntegral.integral_const_mul]
    linarith
  have h_dbl : ∫ s in (2 * τ)..T, ∫ r in (s - τ)..(s - σ), G (r - τ) ≤
      (Real.exp (C * τ) / C) * (Real.exp (C * τ) * (τ - σ)) * M := by
    have hpt : ∀ s ∈ Set.Icc (2 * τ) T, ∫ r in (s - τ)..(s - σ), G (r - τ) ≤
        M * (τ - σ) * Real.exp (2 * C * τ) * Real.exp (-C * (s - 2 * τ)) := fun s hs ↦ by
      have hint_G : IntervalIntegrable (fun r ↦ G (r - τ)) volume (s - τ) (s - σ) :=
        (hG_cont.comp (continuousOn_id.sub continuousOn_const) fun r hr ↦ by
          change 0 ≤ r - τ; linarith [hs.1, hr.1]).intervalIntegrable_of_Icc
          (sub_le_sub_left hστ s)
      calc
        ∫ r in (s - τ)..(s - σ), G (r - τ)
          ≤ ∫ _r in (s - τ)..(s - σ),
              (M * Real.exp (2 * C * τ) * Real.exp (-C * (s - 2 * τ))) := by
            refine intervalIntegral.integral_mono_on (sub_le_sub_left hστ s) hint_G
              intervalIntegrable_const fun r hr ↦ ?_
            have hGu := hG_all (r - τ) ⟨by linarith [hs.1, hr.1],
              by linarith [hs.2, hr.2, hσ, hτ]⟩
            have harg : -C * ((r - τ) - 2 * τ) ≤ 2 * C * τ + -C * (s - 2 * τ) := by
              have h_le : s - τ ≤ r := hr.1
              have hmul : C * (s - τ) ≤ C * r := mul_le_mul_of_nonneg_left h_le hC.le
              linarith
            have hexp_mono : Real.exp (-C * ((r - τ) - 2 * τ)) ≤
                Real.exp (2 * C * τ) * Real.exp (-C * (s - 2 * τ)) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr harg
            have hmul := mul_le_mul_of_nonneg_left hexp_mono hM.le
            linarith
        _ = (τ - σ) * (M * Real.exp (2 * C * τ) * Real.exp (-C * (s - 2 * τ))) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring_nf
        _ = M * (τ - σ) * Real.exp (2 * C * τ) * Real.exp (-C * (s - 2 * τ)) := by ring
    have h_mono := intervalIntegral.integral_mono_on hT.le hG_dbl_int
      ((by fun_prop : Continuous fun s ↦
        M * (τ - σ) * Real.exp (2 * C * τ) * Real.exp (-C * (s - 2 * τ))).intervalIntegrable _ _)
      hpt
    have h_eq : ∫ s in (2 * τ)..T,
          M * (τ - σ) * Real.exp (2 * C * τ) * Real.exp (-C * (s - 2 * τ)) =
        M * (τ - σ) * Real.exp (2 * C * τ) * ((1 - Real.exp (-C * (T - 2 * τ))) / C) := by
      rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_sub hC.ne']
      simp only [sub_self, mul_zero, Real.exp_zero]
    have h_exp_le : (1 - Real.exp (-C * (T - 2 * τ))) / C ≤ 1 / C :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-C * (T - 2 * τ))]) hC.le
    have hfac : 0 ≤ M * (τ - σ) * Real.exp (2 * C * τ) :=
      mul_nonneg (mul_nonneg hM.le (sub_nonneg.mpr hστ)) (Real.exp_pos _).le
    have hexp_sq : Real.exp (2 * C * τ) = Real.exp (C * τ) * Real.exp (C * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      ∫ s in (2 * τ)..T, ∫ r in (s - τ)..(s - σ), G (r - τ)
        ≤ M * (τ - σ) * Real.exp (2 * C * τ) * ((1 - Real.exp (-C * (T - 2 * τ))) / C) :=
          h_mono.trans_eq h_eq
      _ ≤ M * (τ - σ) * Real.exp (2 * C * τ) * (1 / C) :=
          mul_le_mul_of_nonneg_left h_exp_le hfac
      _ = (Real.exp (C * τ) / C) * (Real.exp (C * τ) * (τ - σ)) * M := by
          rw [hexp_sq]; ring
  rw [intervalIntegral.integral_add (hG_tau_int.add hG_sig_int) hG_dbl_int,
    intervalIntegral.integral_add hG_tau_int hG_sig_int]
  linarith

/-- **Section 4.1**: delayed position no-escape barrier estimate.
Under the Halanay decay hypotheses on `lkFunctional v β τ` and the conditional communication lower
bound `η ≤ ((N : ℝ) - 1) * minCommRate N ψ x σ τ t` whenever all delayed separations are at most
`B`, every delayed position separation `‖x j (t - τ) - x i (t - σ)‖` remains strictly below `B`
for all `t ≥ 2τ`. -/
theorem flocking_no_escape (hN : 2 ≤ N)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Set.Ici 0))
    (hpos : ∀ u ≥ 0, 0 < ψ u) (hle : ∀ u ≥ 0, ψ u ≤ 1)
    {σ τ β C W₀ M B η α γ : ℝ} (hσ : 0 < σ) (hστ : σ ≤ τ) (hβ : 0 < β) (hC : 0 < C)
    (hM_pos : 0 < M) (hW₀_lt : W₀ < B) (hα_nonneg : 0 ≤ α) (hγ_pos : 0 < γ)
    (hαγ_lt : α + γ < η) (hC_le_Γ : C ≤ distHalanayRate τ α γ η)
    (hB_eq : B = W₀ + (Real.exp (C * τ) / C) * (1 + β⁻¹ * Real.exp (2 * τ + C * σ) +
      Real.exp (C * τ) * (τ - σ)) * M)
    {x0 v0 x v : Fin N → ℝ → E} (hcs : IsSecondOrderDelaySol N ψ σ τ x0 v0 x v)
    (hz : IsDelayedInteractionSol N (commRate N ψ x σ τ) σ τ v
      (fun i t ↦ ∑ j ∈ Finset.univ.erase i,
        commRate N ψ x σ τ i j t • (v j (t - τ) - v i (t - σ))))
    (hpos_2τ : ∀ i j : Fin N, ‖x j τ - x i (2 * τ - σ)‖ ≤ W₀)
    (hG_init : ∀ s ∈ Set.Icc 0 (2 * τ), lkFunctional v β τ s ≤ M)
    (hG_ae : ∀ᵐ t ∂volume.restrict (Set.Ioi (2 * τ)),
      deriv (lkFunctional v β τ) t ≤
        (α / τ) * (∫ s in (t - τ)..t, lkFunctional v β τ (s - τ)) -
          ((N : ℝ) - 1) * minCommRate N ψ x σ τ t * lkFunctional v β τ t +
          γ * lkFunctional v β τ (t - τ))
    (hη_lower : ∀ t ≥ 2 * τ,
      (∀ i j : Fin N, ‖x i (t - σ) - x j (t - τ)‖ ≤ B) →
      η ≤ ((N : ℝ) - 1) * minCommRate N ψ x σ τ t) :
    ∀ t ≥ 2 * τ, ∀ i j : Fin N, ‖x j (t - τ) - x i (t - σ)‖ < B := by
  have hτ : 0 < τ := hσ.trans_le hστ
  let Dx : ℝ → ℝ := fun t ↦
    (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
      fun p : Fin N × Fin N ↦ ‖x p.2 (t - τ) - x p.1 (t - σ)‖
  have hDx_cont : ContinuousOn Dx (Set.Ici (2 * τ)) :=
    ContinuousOn.finset_sup'_apply (Finset.univ_nonempty.product Finset.univ_nonempty)
      fun p _ ↦ (((hcs.continuousOn_pos p.2).comp (continuousOn_id.sub continuousOn_const)
        fun s hs ↦ by change -τ ≤ s - τ; linarith [show 2 * τ ≤ s from hs, hτ]).sub
        ((hcs.continuousOn_pos p.1).comp (continuousOn_id.sub continuousOn_const)
          fun s hs ↦ by change -τ ≤ s - σ; linarith [show 2 * τ ≤ s from hs, hστ, hτ])).norm
  have hDx_2tau : Dx (2 * τ) < B := by
    have hle_W : Dx (2 * τ) ≤ W₀ := Finset.sup'_le _ _ fun p _ ↦ by
      simpa only [show 2 * τ - τ = τ by ring] using hpos_2τ p.1 p.2
    linarith
  have hDx_all : ∀ t ≥ 2 * τ, Dx t < B := by
    by_contra! hnot
    obtain ⟨t₀, ht₀, hB_le_t₀⟩ := hnot
    let S : Set ℝ := {t : ℝ | 2 * τ ≤ t ∧ B ≤ Dx t}
    have hS_ne : S.Nonempty := ⟨t₀, ht₀, hB_le_t₀⟩
    have hS_bdd : BddBelow S := ⟨2 * τ, fun _ ht ↦ ht.1⟩
    let T : ℝ := sInf S
    have hT_ge : 2 * τ ≤ T := le_csInf hS_ne fun _ ht ↦ ht.1
    have hDx_lt_Ico : ∀ t ∈ Set.Ico (2 * τ) T, Dx t < B := fun t ht ↦ by
      by_contra! hleB
      exact not_le_of_gt ht.2 (csInf_le hS_bdd ⟨ht.1, hleB⟩)
    have hT_gt : 2 * τ < T := by
      refine lt_of_le_of_ne hT_ge fun heq ↦ ?_
      have hev : ∀ᶠ t in 𝓝[Set.Ici (2 * τ)] (2 * τ), Dx t < B :=
        (hDx_cont (2 * τ) le_rfl).eventually (gt_mem_nhds hDx_2tau)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
      obtain ⟨y, hyS, hylt⟩ :=
        exists_lt_of_csInf_lt hS_ne (by change T < 2 * τ + δ; linarith [heq])
      have hy_ball : y ∈ Metric.ball (2 * τ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyS.1)]
        linarith
      exact not_le_of_gt (hball ⟨hy_ball, hyS.1⟩) hyS.2
    have hB_le_T : B ≤ Dx T := by
      by_contra! hlt
      have hev : ∀ᶠ t in 𝓝[Set.Ici (2 * τ)] T, Dx t < B :=
        (hDx_cont T hT_ge).eventually (gt_mem_nhds hlt)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
      obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right T hδ)
      have hy_ball : y ∈ Metric.ball T δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd hyS))]
        linarith
      exact not_le_of_gt (hball ⟨hy_ball, hyS.1⟩) hyS.2
    have hDx_le_Icc : ∀ t ∈ Set.Icc (2 * τ) T, Dx t ≤ B := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have htend : Tendsto Dx (𝓝[<] T) (𝓝 (Dx T)) :=
          (hDx_cont T hT_ge).mono_left (nhdsWithin_le_iff.mpr <|
            mem_of_superset (Ioo_mem_nhdsLT hT_gt) fun s hs ↦ hs.1.le)
        refine le_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsLT hT_gt] with s hs
        exact (hDx_lt_Ico s ⟨hs.1.le, hs.2⟩).le
      · exact (hDx_lt_Ico t ⟨ht.1, hlt⟩).le
    have hae_T : ∀ᵐ t ∂volume.restrict (Set.Ioo (2 * τ) T),
        deriv (lkFunctional v β τ) t ≤
          (α / τ) * (∫ s in (t - τ)..t, lkFunctional v β τ (s - τ)) +
            γ * lkFunctional v β τ (t - τ) - η * lkFunctional v β τ t := by
      have hsub := ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioi_self : Set.Ioo (2 * τ) T ⊆ Set.Ioi (2 * τ)) hG_ae
      rw [ae_restrict_iff' measurableSet_Ioo] at hsub ⊢
      filter_upwards [hsub] with t ht ht_mem
      have h1 := ht ht_mem
      have hbound_t : ∀ i j : Fin N, ‖x i (t - σ) - x j (t - τ)‖ ≤ B := fun i j ↦ by
        rw [norm_sub_rev]
        have hle_sup : ‖x j (t - τ) - x i (t - σ)‖ ≤ Dx t := by
          dsimp only [Dx]
          exact Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖x p.2 (t - τ) - x p.1 (t - σ)‖)
            ((Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩) :
              (i, j) ∈ Finset.univ ×ˢ Finset.univ)
        exact hle_sup.trans (hDx_le_Icc t ⟨ht_mem.1.le, ht_mem.2.le⟩)
      have hη_t := hη_lower t ht_mem.1.le hbound_t
      have hG_nonneg : 0 ≤ lkFunctional v β τ t :=
        (Dynamics.configDiam_nonneg v t).trans
          (hz.configDiam_le_lkFunctional hβ.le (by linarith [ht_mem.1, hτ]))
      have hmul : η * lkFunctional v β τ t ≤
          ((N : ℝ) - 1) * minCommRate N ψ x σ τ t * lkFunctional v β τ t :=
        mul_le_mul_of_nonneg_right hη_t hG_nonneg
      linarith
    have h_hal := halanay_distributed_Icc hτ hα_nonneg hγ_pos hαγ_lt hT_gt.le hM_pos.le
      ((hz.locallyAC_lkFunctional β).continuousOn.mono fun _ h ↦ h.1)
      hG_init ((hz.locallyAC_lkFunctional β) (by linarith) hT_gt.le) hae_T
    have hG_all : ∀ u ∈ Set.Icc 0 T,
        lkFunctional v β τ u ≤ M * Real.exp (-C * (u - 2 * τ)) := by
      intro u hu
      rcases le_total u (2 * τ) with hu2 | h2u
      · have hexp1 : 1 ≤ Real.exp (-C * (u - 2 * τ)) :=
          Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hC.le)
            (sub_nonpos.mpr hu2))
        calc
          lkFunctional v β τ u ≤ M := hG_init u ⟨hu.1, hu2⟩
          _ = M * 1 := (mul_one M).symm
          _ ≤ M * Real.exp (-C * (u - 2 * τ)) := mul_le_mul_of_nonneg_left hexp1 hM_pos.le
      · have hexp_le : Real.exp (-distHalanayRate τ α γ η * (u - 2 * τ)) ≤
            Real.exp (-C * (u - 2 * τ)) :=
          Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (neg_le_neg hC_le_Γ) (sub_nonneg.mpr h2u))
        exact (h_hal u ⟨h2u, hu.2⟩).trans (mul_le_mul_of_nonneg_left hexp_le hM_pos.le)
    obtain ⟨p, -, hp_eq⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty.product Finset.univ_nonempty :
        (Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)).Nonempty)
      (fun p : Fin N × Fin N ↦ ‖x p.2 (T - τ) - x p.1 (T - σ)‖)
    have hpos_T := norm_pos_sub_delayed_le_aux hN hcont hpos hle hβ hcs p.1 p.2 hT_gt.le
    have h_int := flocking_delayed_int_bound (hz.locallyAC_lkFunctional β).continuousOn
      hσ.le hστ hβ hC hM_pos hT_gt hG_all
    have hDx_T_lt : Dx T < B := by
      change (Finset.univ ×ˢ Finset.univ).sup' _ _ < B
      rw [hp_eq]
      linarith [hpos_2τ p.1 p.2]
    exact not_lt_of_ge hB_le_T hDx_T_lt
  intro t ht i j
  have hle_sup : ‖x j (t - τ) - x i (t - σ)‖ ≤ Dx t := by
    dsimp only [Dx]
    exact Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖x p.2 (t - τ) - x p.1 (t - σ)‖)
      ((Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩) :
        (i, j) ∈ Finset.univ ×ˢ Finset.univ)
  exact hle_sup.trans_lt (hDx_all t ht)

end NoEscapeLemmas

end Papers.arxiv_2604_18848
