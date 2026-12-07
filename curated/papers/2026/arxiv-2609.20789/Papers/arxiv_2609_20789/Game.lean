module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zachary Robertson, "Mutual Evaluation and Supervision without Peers", arXiv:2609.20789 (v1),
https://arxiv.org/abs/2609.20789v1. Original paper copyright (c) 2026 Zachary Robertson, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2609_20789.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Mutual Evaluation Games, Critic Envelopes, and Equilibrium Transfer

This module formalizes the two-worker mutual evaluation game framework (`Section 2`), value
decomposition and committed-loss identities (`Section 6`), and critic timing and equilibrium
transfer (`Section 7.1`) from Zachary Robertson, *Mutual Evaluation and Supervision without Peers*
(`arXiv:2609.20789v1`).

## Main declarations

* `Papers.arxiv_2609_20789.reportedChannel_truth`,
  `Papers.arxiv_2609_20789.garbleKernel_truth_left`,
  `Papers.arxiv_2609_20789.garbleKernel_truth_right`,
  `Papers.arxiv_2609_20789.reportedChannel_garbleKernel`,
  `Papers.arxiv_2609_20789.outcomeLaw_apply`,
  `Papers.arxiv_2609_20789.garbleLawOne_outcomeLaw`,
  `Papers.arxiv_2609_20789.garbleLawTwo_outcomeLaw`,
  `Papers.arxiv_2609_20789.outcomeLaw_eq_garbleLaw`: channel composition and garbling identities
  for four-return outcome laws (`Section 2`).
* `Papers.arxiv_2609_20789.criticEnvelope`, `Papers.arxiv_2609_20789.criticRegret`: supremal
  game valuation $V(\rho) = \sup_{c \in \mathcal{C}} u(c, \rho)$ and critic regret
  $r(c, \rho) = V(\rho) - u(c, \rho)$.
* `Papers.arxiv_2609_20789.payoff_eq_criticEnvelope_sub_criticRegret`,
  `Papers.arxiv_2609_20789.criticRegret_nonneg`,
  `Papers.arxiv_2609_20789.criticRegret_eq_zero_iff`,
  `Papers.arxiv_2609_20789.exists_criticRegret_eq_zero`: value decomposition and regret attainment.
* `Papers.arxiv_2609_20789.committed_loss`,
  `Papers.arxiv_2609_20789.committed_loss_of_garbleOne`,
  `Papers.arxiv_2609_20789.committed_loss_of_garbleTwo`: committed-loss identities.
* `Papers.arxiv_2609_20789.caScore`, `Papers.arxiv_2609_20789.vppScore`,
  `Papers.arxiv_2609_20789.vppScore_sub_caScore_eq_criticRegret`,
  `Papers.arxiv_2609_20789.IsWeaklyRobustOne`, `Papers.arxiv_2609_20789.IsWeaklyRobustTwo`,
  `Papers.arxiv_2609_20789.IsWeaklyRobust`, `Papers.arxiv_2609_20789.IsTruthfulMaximal`,
  `Papers.arxiv_2609_20789.truthful_maximal_of_isWeaklyRobust`,
  `Papers.arxiv_2609_20789.equilibrium_transfer_global`,
  `Papers.arxiv_2609_20789.equilibrium_transfer_nash_workerOne`,
  `Papers.arxiv_2609_20789.equilibrium_transfer_nash_workerTwo`,
  `Papers.arxiv_2609_20789.equilibrium_transfer_nash_critic`: critic commitment vs. reoptimization
  (`Section 7.1`) and equilibrium transfer.
* `Papers.arxiv_2609_20789.agreementBitGame`,
  `Papers.arxiv_2609_20789.exists_mutualEvalGame_witness`: concrete non-degenerate game
  instantiation on `Bool`.

## Source correspondence

* Section 2 (`\label{sec:framework}`, `sections/framework.tex` lines 30–66):
  `reportedChannel_truth`, `garbleKernel_truth_left`, `garbleKernel_truth_right`,
  `reportedChannel_garbleKernel`, `outcomeLaw_apply`, `garbleLawOne_outcomeLaw`,
  `garbleLawTwo_outcomeLaw`, `outcomeLaw_eq_garbleLaw`, `criticEnvelope`,
  `IsWeaklyRobustOne`, `IsWeaklyRobustTwo`, `IsWeaklyRobust`.
* Section 6 (`\label{sec:value-regret}`, `sections/value-and-regret.tex` lines 9–46):
  `criticRegret`, `payoff_eq_criticEnvelope_sub_criticRegret`, `criticRegret_nonneg`,
  `criticRegret_eq_zero_iff`, `exists_criticRegret_eq_zero`, `committed_loss`,
  `committed_loss_of_garbleOne`, `committed_loss_of_garbleTwo`.
* Section 7.1 (`\label{sec:critic-timing}`,
  `sections/peer-prediction.tex` lines 14–51): `caScore`, `vppScore`,
  `vppScore_sub_caScore_eq_criticRegret`, `IsTruthfulMaximal`,
  `truthful_maximal_of_isWeaklyRobust`, `equilibrium_transfer_global`,
  `equilibrium_transfer_nash_workerOne`, `equilibrium_transfer_nash_workerTwo`,
  `equilibrium_transfer_nash_critic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_20789

open scoped BigOperators ENNReal

section ChannelIdentities

variable {X R S : Type*}

/-- Truthful reporting leaves the raw worker channel unchanged. -/
@[simp, grind =]
theorem reportedChannel_truth (w : X → PMF R) (x : X) :
    reportedChannel w (truthKernel R) x = w x := by
  rw [reportedChannel_def, truthKernel_def, PMF.bind_pure]

/-- Garbling `truthKernel` on the left yields `τ`. -/
@[simp, grind =]
theorem garbleKernel_truth_left (τ : R → PMF R) :
    garbleKernel (truthKernel R) τ = τ := by
  ext y a
  rw [garbleKernel_def, truthKernel_def, PMF.pure_bind]

/-- Garbling `truthKernel` on the right yields `σ`. -/
@[simp, grind =]
theorem garbleKernel_truth_right (σ : R → PMF R) :
    garbleKernel σ (truthKernel R) = σ := by
  ext y a
  rw [garbleKernel_def, truthKernel_def, PMF.bind_pure]

/-- Post-processing a reported channel equals reporting through the garbled kernel. -/
@[simp, grind =]
theorem reportedChannel_garbleKernel (w : X → PMF R) (σ τ : R → PMF R) (x : X) :
    reportedChannel w (garbleKernel σ τ) x = PMF.bind (reportedChannel w σ x) τ := by
  rw [reportedChannel_def, reportedChannel_def, PMF.bind_bind]
  rfl

/-- Pointwise probability mass evaluation of `outcomeLaw` on finite alphabets. -/
theorem outcomeLaw_apply [Fintype X] [Finite R]
    (G : MutualEvalGame X R S) (σOne σTwo : R → PMF R) (r₁₁ r₁₂ r₂₁ r₂₂ : R) :
    outcomeLaw G σOne σTwo ((r₁₁, r₁₂), (r₂₁, r₂₂)) =
      ∑ x : X, G.prior x *
        (reportedChannel G.workerOne σOne x r₁₁ * reportedChannel G.workerOne σOne x r₁₂ *
         reportedChannel G.workerTwo σTwo x r₂₁ * reportedChannel G.workerTwo σTwo x r₂₂) := by
  classical
  let _ := Fintype.ofFinite R
  simp only [outcomeLaw_def, PMF.bind_apply, PMF.pure_apply,
    tsum_fintype (L := SummationFilter.unconditional _)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  simp only [Prod.mk.injEq, and_assoc]
  rw [Finset.sum_eq_single r₁₁ _ (by simp)]
  · rw [Finset.sum_eq_single r₁₂ _ (by simp)]
    · rw [Finset.sum_eq_single r₂₁ _ (by simp)]
      · rw [Finset.sum_eq_single r₂₂ _ (by simp)]
        · simp [mul_assoc]
        · intro b _ hb; simp [hb.symm]
      · intro b _ hb; simp [hb.symm]
    · intro b _ hb; simp [hb.symm]
  · intro b _ hb; simp [hb.symm]

private lemma bind_const_bind_comm {α β γ : Type*} (p : PMF α) (q : PMF β)
    (f : α → β → PMF γ) :
    PMF.bind p (fun a ↦ PMF.bind q fun b ↦ f a b) =
      PMF.bind q (fun b ↦ PMF.bind p fun a ↦ f a b) := by
  ext c
  simp only [PMF.bind_apply]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ tsum_congr fun b ↦ ?_
  ring

private lemma bind_const_bind₂ {α β γ δ : Type*} (p : PMF α) (q : PMF β) (r : PMF γ)
    (f : α → β → γ → PMF δ) :
    PMF.bind p (fun a ↦ PMF.bind q fun b ↦ PMF.bind r fun c ↦ f a b c) =
      PMF.bind r (fun c ↦ PMF.bind p fun a ↦ PMF.bind q fun b ↦ f a b c) := by
  ext d
  simp only [PMF.bind_apply]
  simp_rw [← ENNReal.tsum_mul_left]
  have hbc : ∀ a : α,
      (∑' b : β, ∑' c : γ, p a * (q b * (r c * f a b c d))) =
        ∑' c : γ, ∑' b : β, p a * (q b * (r c * f a b c d)) := fun _ ↦ tsum_comm
  simp_rw [hbc]
  rw [tsum_comm]
  refine tsum_congr fun c ↦ tsum_congr fun a ↦ tsum_congr fun b ↦ ?_
  ring

private lemma bind_four_pure_fst {α : Type*} (p q u v : PMF α) (τ : α → PMF α) :
    PMF.bind
      (PMF.bind p fun r₁₁ ↦ PMF.bind q fun r₁₂ ↦ PMF.bind u fun r₂₁ ↦
        PMF.bind v fun r₂₂ ↦ PMF.pure ((r₁₁, r₁₂), (r₂₁, r₂₂)))
      (fun w ↦ PMF.bind (τ w.1.1) fun s₁₁ ↦ PMF.bind (τ w.1.2) fun s₁₂ ↦
        PMF.pure ((s₁₁, s₁₂), w.2)) =
    PMF.bind (PMF.bind p τ) fun s₁₁ ↦
      PMF.bind (PMF.bind q τ) fun s₁₂ ↦
      PMF.bind u fun r₂₁ ↦
      PMF.bind v fun r₂₂ ↦
      PMF.pure ((s₁₁, s₁₂), (r₂₁, r₂₂)) := by
  simp_rw [PMF.bind_bind, PMF.pure_bind]
  congr 1; funext r₁₁
  have h1 : ∀ r₁₂ : α,
      (u.bind fun r₂₁ ↦ v.bind fun r₂₂ ↦ (τ r₁₁).bind fun s₁₁ ↦ (τ r₁₂).bind fun s₁₂ ↦
        PMF.pure ((s₁₁, s₁₂), (r₂₁, r₂₂))) =
      (τ r₁₁).bind fun s₁₁ ↦ u.bind fun r₂₁ ↦ v.bind fun r₂₂ ↦ (τ r₁₂).bind fun s₁₂ ↦
        PMF.pure ((s₁₁, s₁₂), (r₂₁, r₂₂)) := fun r₁₂ ↦
    bind_const_bind₂ u v (τ r₁₁) _
  simp_rw [h1]
  rw [bind_const_bind_comm q (τ r₁₁)]
  congr 1; funext s₁₁
  congr 1; funext r₁₂
  exact bind_const_bind₂ u v (τ r₁₂) _

private lemma bind_four_pure_snd {α : Type*} (p q u v : PMF α) (τ : α → PMF α) :
    PMF.bind
      (PMF.bind p fun r₁₁ ↦ PMF.bind q fun r₁₂ ↦ PMF.bind u fun r₂₁ ↦
        PMF.bind v fun r₂₂ ↦ PMF.pure ((r₁₁, r₁₂), (r₂₁, r₂₂)))
      (fun w ↦ PMF.bind (τ w.2.1) fun s₂₁ ↦ PMF.bind (τ w.2.2) fun s₂₂ ↦
        PMF.pure (w.1, (s₂₁, s₂₂))) =
    PMF.bind p fun r₁₁ ↦
      PMF.bind q fun r₁₂ ↦
      PMF.bind (PMF.bind u τ) fun s₂₁ ↦
      PMF.bind (PMF.bind v τ) fun s₂₂ ↦
      PMF.pure ((r₁₁, r₁₂), (s₂₁, s₂₂)) := by
  simp_rw [PMF.bind_bind, PMF.pure_bind]
  congr 1; funext r₁₁
  congr 1; funext r₁₂
  congr 1; funext r₂₁
  exact bind_const_bind_comm v (τ r₂₁) _

/-- Garbling worker 1's returns in `outcomeLaw G σOne σTwo` matches post-processing `σOne`. -/
@[simp, grind =]
theorem garbleLawOne_outcomeLaw (G : MutualEvalGame X R S) (σOne σTwo τ : R → PMF R) :
    garbleLawOne (outcomeLaw G σOne σTwo) τ = outcomeLaw G (garbleKernel σOne τ) σTwo := by
  rw [garbleLawOne_def, outcomeLaw_def, outcomeLaw_def, PMF.bind_bind]
  congr 1; funext x
  rw [reportedChannel_garbleKernel]
  exact bind_four_pure_fst _ _ _ _ τ

/-- Garbling worker 2's returns in `outcomeLaw G σOne σTwo` matches post-processing `σTwo`. -/
@[simp, grind =]
theorem garbleLawTwo_outcomeLaw (G : MutualEvalGame X R S) (σOne σTwo τ : R → PMF R) :
    garbleLawTwo (outcomeLaw G σOne σTwo) τ = outcomeLaw G σOne (garbleKernel σTwo τ) := by
  rw [garbleLawTwo_def, outcomeLaw_def, outcomeLaw_def, PMF.bind_bind]
  congr 1; funext x
  rw [reportedChannel_garbleKernel]
  exact bind_four_pure_snd _ _ _ _ τ

/-- Any strategy profile's outcome law arises by garbling both workers from the truthful law. -/
theorem outcomeLaw_eq_garbleLaw (G : MutualEvalGame X R S) (σOne σTwo : R → PMF R) :
    outcomeLaw G σOne σTwo =
      garbleLawTwo (garbleLawOne (outcomeLaw G (truthKernel R) (truthKernel R)) σOne) σTwo := by
  simp [garbleLawOne_outcomeLaw, garbleLawTwo_outcomeLaw]

end ChannelIdentities

section EnvelopeAndRegret

variable {X R S : Type*}

/-- Supremal game valuation (critic envelope) `V(ρ) = sup_{c ∈ C} u(c, ρ)` over critic rules. -/
noncomputable def criticEnvelope (G : MutualEvalGame X R S)
    (ρ : PMF ((R × R) × (R × R))) : ℝ :=
  ⨆ c : R × R → S, G.payoff c ρ

/-- Definitional unfolding of `criticEnvelope`. -/
theorem criticEnvelope_def (G : MutualEvalGame X R S) (ρ : PMF ((R × R) × (R × R))) :
    criticEnvelope G ρ = ⨆ c : R × R → S, G.payoff c ρ :=
  rfl

/-- Every critic rule achieves at most the critic envelope when `R` and `S` are finite. -/
theorem payoff_le_criticEnvelope [Finite R] [Finite S] (G : MutualEvalGame X R S)
    (c : R × R → S) (ρ : PMF ((R × R) × (R × R))) :
    G.payoff c ρ ≤ criticEnvelope G ρ :=
  le_ciSup (f := fun c ↦ G.payoff c ρ) (Set.Finite.bddAbove (Set.finite_range _)) c

/-- Because the critic rule set is finite and nonempty, the critic envelope is attained. -/
theorem exists_payoff_eq_criticEnvelope [Finite R] [Finite S] [Nonempty S]
    (G : MutualEvalGame X R S) (ρ : PMF ((R × R) × (R × R))) :
    ∃ c : R × R → S, G.payoff c ρ = criticEnvelope G ρ := by
  classical
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite S
  obtain ⟨c, _, hc⟩ := (Finset.univ : Finset (R × R → S)).exists_mem_eq_sup'
    Finset.univ_nonempty (fun c ↦ G.payoff c ρ)
  refine ⟨c, le_antisymm (payoff_le_criticEnvelope G c ρ) ?_⟩
  refine ciSup_le fun d ↦ ?_
  rw [← hc]
  exact Finset.le_sup' (fun c ↦ G.payoff c ρ) (Finset.mem_univ d)

/-- Upper-bound characterization of `criticEnvelope`: if every critic achieves at most `M`, then
`V(ρ) ≤ M`. -/
theorem criticEnvelope_le [Nonempty S] (G : MutualEvalGame X R S)
    (ρ : PMF ((R × R) × (R × R))) {M : ℝ} (hM : ∀ c : R × R → S, G.payoff c ρ ≤ M) :
    criticEnvelope G ρ ≤ M :=
  ciSup_le hM

/-- Critic regret `r(c, ρ) := V(ρ) - u(c, ρ)` relative to the unrestricted critic envelope. -/
noncomputable def criticRegret (G : MutualEvalGame X R S) (c : R × R → S)
    (ρ : PMF ((R × R) × (R × R))) : ℝ :=
  criticEnvelope G ρ - G.payoff c ρ

/-- Definitional unfolding of `criticRegret`. -/
theorem criticRegret_def (G : MutualEvalGame X R S) (c : R × R → S)
    (ρ : PMF ((R × R) × (R × R))) :
    criticRegret G c ρ = criticEnvelope G ρ - G.payoff c ρ :=
  rfl

/-- Value decomposition: `u(c, ρ) = V(ρ) - r(c, ρ)`. -/
theorem payoff_eq_criticEnvelope_sub_criticRegret (G : MutualEvalGame X R S) (c : R × R → S)
    (ρ : PMF ((R × R) × (R × R))) :
    G.payoff c ρ = criticEnvelope G ρ - criticRegret G c ρ := by
  rw [criticRegret_def]
  ring

/-- Critic regret is always nonnegative when `R` and `S` are finite. -/
theorem criticRegret_nonneg [Finite R] [Finite S] (G : MutualEvalGame X R S) (c : R × R → S)
    (ρ : PMF ((R × R) × (R × R))) :
    0 ≤ criticRegret G c ρ :=
  sub_nonneg.mpr (payoff_le_criticEnvelope G c ρ)

/-- Critic regret vanishes if and only if the critic attains the critic envelope. -/
@[simp, grind =]
theorem criticRegret_eq_zero_iff (G : MutualEvalGame X R S) (c : R × R → S)
    (ρ : PMF ((R × R) × (R × R))) :
    criticRegret G c ρ = 0 ↔ G.payoff c ρ = criticEnvelope G ρ := by
  rw [criticRegret_def, sub_eq_zero, eq_comm]

/-- At every outcome law `ρ`, some critic has zero regret when `R`, `S` are finite and `S` is
nonempty. -/
theorem exists_criticRegret_eq_zero [Finite R] [Finite S] [Nonempty S]
    (G : MutualEvalGame X R S) (ρ : PMF ((R × R) × (R × R))) :
    ∃ c : R × R → S, criticRegret G c ρ = 0 := by
  obtain ⟨c, hc⟩ := exists_payoff_eq_criticEnvelope G ρ
  exact ⟨c, (criticRegret_eq_zero_iff G c ρ).mpr hc⟩

/-- Committed-loss identity: if critic `c` is optimal at `ρ`,
its payoff loss when the law shifts to `ν` is `V(ρ) - V(ν) + r(c, ν)`. -/
theorem committed_loss (G : MutualEvalGame X R S) {c : R × R → S}
    {ρ : PMF ((R × R) × (R × R))} (hc : criticRegret G c ρ = 0)
    (ν : PMF ((R × R) × (R × R))) :
    G.payoff c ρ - G.payoff c ν =
      criticEnvelope G ρ - criticEnvelope G ν + criticRegret G c ν := by
  have hopt : G.payoff c ρ = criticEnvelope G ρ := (criticRegret_eq_zero_iff G c ρ).mp hc
  rw [hopt, criticRegret_def]
  ring

/-- Weak robustness for the first worker: post-processing worker 1's reported returns cannot
increase the supremal game valuation. -/
def IsWeaklyRobustOne (G : MutualEvalGame X R S) : Prop :=
  ∀ (ρ : PMF ((R × R) × (R × R))) (τ : R → PMF R),
    criticEnvelope G (garbleLawOne ρ τ) ≤ criticEnvelope G ρ

/-- Definitional unfolding of `IsWeaklyRobustOne`. -/
theorem isWeaklyRobustOne_iff (G : MutualEvalGame X R S) :
    IsWeaklyRobustOne G ↔
      ∀ (ρ : PMF ((R × R) × (R × R))) (τ : R → PMF R),
        criticEnvelope G (garbleLawOne ρ τ) ≤ criticEnvelope G ρ :=
  Iff.rfl

/-- Weak robustness for the second worker: post-processing worker 2's reported returns cannot
increase the supremal game valuation. -/
def IsWeaklyRobustTwo (G : MutualEvalGame X R S) : Prop :=
  ∀ (ρ : PMF ((R × R) × (R × R))) (τ : R → PMF R),
    criticEnvelope G (garbleLawTwo ρ τ) ≤ criticEnvelope G ρ

/-- Definitional unfolding of `IsWeaklyRobustTwo`. -/
theorem isWeaklyRobustTwo_iff (G : MutualEvalGame X R S) :
    IsWeaklyRobustTwo G ↔
      ∀ (ρ : PMF ((R × R) × (R × R))) (τ : R → PMF R),
        criticEnvelope G (garbleLawTwo ρ τ) ≤ criticEnvelope G ρ :=
  Iff.rfl

/-- Weak robustness of a mutual evaluation game: post-processing either worker's reported returns
cannot increase the supremal game valuation. -/
def IsWeaklyRobust (G : MutualEvalGame X R S) : Prop :=
  IsWeaklyRobustOne G ∧ IsWeaklyRobustTwo G

/-- Under weak robustness for worker 1, a committed optimal critic's payoff loss under worker-1
garbling is at least the resulting new-law regret. -/
theorem committed_loss_of_garbleOne (G : MutualEvalGame X R S) (hrob : IsWeaklyRobustOne G)
    {c : R × R → S} {ρ : PMF ((R × R) × (R × R))} (hc : criticRegret G c ρ = 0)
    (τ : R → PMF R) :
    criticRegret G c (garbleLawOne ρ τ) ≤ G.payoff c ρ - G.payoff c (garbleLawOne ρ τ) := by
  rw [committed_loss G hc (garbleLawOne ρ τ)]
  linarith [hrob ρ τ]

/-- Under weak robustness for worker 2, a committed optimal critic's payoff loss under worker-2
garbling is at least the resulting new-law regret. -/
theorem committed_loss_of_garbleTwo (G : MutualEvalGame X R S) (hrob : IsWeaklyRobustTwo G)
    {c : R × R → S} {ρ : PMF ((R × R) × (R × R))} (hc : criticRegret G c ρ = 0)
    (τ : R → PMF R) :
    criticRegret G c (garbleLawTwo ρ τ) ≤ G.payoff c ρ - G.payoff c (garbleLawTwo ρ τ) := by
  rw [committed_loss G hc (garbleLawTwo ρ τ)]
  linarith [hrob ρ τ]

/-- Committed-critic (CA timing) evaluation score `U_CA(ν) := u(c_*, ν)`. -/
noncomputable def caScore (G : MutualEvalGame X R S) (cStar : R × R → S)
    (ν : PMF ((R × R) × (R × R))) : ℝ :=
  G.payoff cStar ν

/-- Definitional unfolding of `caScore`. -/
theorem caScore_def (G : MutualEvalGame X R S) (cStar : R × R → S)
    (ν : PMF ((R × R) × (R × R))) :
    caScore G cStar ν = G.payoff cStar ν :=
  rfl

/-- Reoptimized (VPP timing) evaluation score `U_VPP(ν) := V(ν)`. -/
noncomputable def vppScore (G : MutualEvalGame X R S)
    (ν : PMF ((R × R) × (R × R))) : ℝ :=
  criticEnvelope G ν

/-- Definitional unfolding of `vppScore`. -/
theorem vppScore_def (G : MutualEvalGame X R S)
    (ν : PMF ((R × R) × (R × R))) :
    vppScore G ν = criticEnvelope G ν :=
  rfl

/-- Timing gap identity (`Section 7.1`): `U_VPP(ν) - U_CA(ν) = r(c_*, ν)`. -/
theorem vppScore_sub_caScore_eq_criticRegret (G : MutualEvalGame X R S) (cStar : R × R → S)
    (ν : PMF ((R × R) × (R × R))) :
    vppScore G ν - caScore G cStar ν = criticRegret G cStar ν :=
  rfl

/-- At the truthful outcome law `ρ_*`, CA and VPP scores coincide whenever `c_*` is optimal at
`ρ_*`. -/
theorem vppScore_eq_caScore_at_truth (G : MutualEvalGame X R S) {cStar : R × R → S}
    (hcStar : G.payoff cStar (outcomeLaw G (truthKernel R) (truthKernel R)) =
      criticEnvelope G (outcomeLaw G (truthKernel R) (truthKernel R))) :
    caScore G cStar (outcomeLaw G (truthKernel R) (truthKernel R)) =
      vppScore G (outcomeLaw G (truthKernel R) (truthKernel R)) :=
  hcStar

/-- Truthful maximality: no strategy profile achieves a higher critic envelope than truthful
reporting `truthKernel`. -/
def IsTruthfulMaximal (G : MutualEvalGame X R S) : Prop :=
  ∀ (σOne σTwo : R → PMF R),
    criticEnvelope G (outcomeLaw G σOne σTwo) ≤
      criticEnvelope G (outcomeLaw G (truthKernel R) (truthKernel R))

/-- Definitional unfolding of `IsTruthfulMaximal`. -/
theorem isTruthfulMaximal_iff (G : MutualEvalGame X R S) :
    IsTruthfulMaximal G ↔
      ∀ (σOne σTwo : R → PMF R),
        criticEnvelope G (outcomeLaw G σOne σTwo) ≤
          criticEnvelope G (outcomeLaw G (truthKernel R) (truthKernel R)) :=
  Iff.rfl

/-- Weak robustness for both workers implies truthful maximality. -/
theorem truthful_maximal_of_isWeaklyRobust (G : MutualEvalGame X R S)
    (hrob : IsWeaklyRobust G) :
    IsTruthfulMaximal G := by
  intro σOne σTwo
  rw [outcomeLaw_eq_garbleLaw G σOne σTwo]
  exact (hrob.2 _ σTwo).trans (hrob.1 _ σOne)

/-- Equilibrium transfer, global optimality: if truthful
reporting maximizes the critic envelope and `c_*` is optimal at truth, then `(truth, c_*)`
maximizes the common payoff over all critic rules and worker strategy profiles. -/
theorem equilibrium_transfer_global [Finite R] [Finite S] (G : MutualEvalGame X R S)
    (hmax : IsTruthfulMaximal G) {cStar : R × R → S}
    (hcStar : G.payoff cStar (outcomeLaw G (truthKernel R) (truthKernel R)) =
      criticEnvelope G (outcomeLaw G (truthKernel R) (truthKernel R)))
    (d : R × R → S) (σOne σTwo : R → PMF R) :
    G.payoff d (outcomeLaw G σOne σTwo) ≤
      G.payoff cStar (outcomeLaw G (truthKernel R) (truthKernel R)) := by
  calc G.payoff d (outcomeLaw G σOne σTwo)
      ≤ criticEnvelope G (outcomeLaw G σOne σTwo) := payoff_le_criticEnvelope G d _
    _ ≤ criticEnvelope G (outcomeLaw G (truthKernel R) (truthKernel R)) := hmax σOne σTwo
    _ = G.payoff cStar (outcomeLaw G (truthKernel R) (truthKernel R)) := hcStar.symm

/-- Equilibrium transfer, first worker Nash condition: no
unilateral deviation `σOne` by worker 1 improves payoff against `(truthKernel, c_*)`. -/
theorem equilibrium_transfer_nash_workerOne [Finite R] [Finite S] (G : MutualEvalGame X R S)
    (hmax : IsTruthfulMaximal G) {cStar : R × R → S}
    (hcStar : G.payoff cStar (outcomeLaw G (truthKernel R) (truthKernel R)) =
      criticEnvelope G (outcomeLaw G (truthKernel R) (truthKernel R)))
    (σOne : R → PMF R) :
    G.payoff cStar (outcomeLaw G σOne (truthKernel R)) ≤
      G.payoff cStar (outcomeLaw G (truthKernel R) (truthKernel R)) :=
  equilibrium_transfer_global G hmax hcStar cStar σOne (truthKernel R)

/-- Equilibrium transfer, second worker Nash condition: no
unilateral deviation `σTwo` by worker 2 improves payoff against `(truthKernel, c_*)`. -/
theorem equilibrium_transfer_nash_workerTwo [Finite R] [Finite S] (G : MutualEvalGame X R S)
    (hmax : IsTruthfulMaximal G) {cStar : R × R → S}
    (hcStar : G.payoff cStar (outcomeLaw G (truthKernel R) (truthKernel R)) =
      criticEnvelope G (outcomeLaw G (truthKernel R) (truthKernel R)))
    (σTwo : R → PMF R) :
    G.payoff cStar (outcomeLaw G (truthKernel R) σTwo) ≤
      G.payoff cStar (outcomeLaw G (truthKernel R) (truthKernel R)) :=
  equilibrium_transfer_global G hmax hcStar cStar (truthKernel R) σTwo

/-- Equilibrium transfer, critic Nash condition: no
unilateral deviation `d` by the critic improves payoff against truthful reporting. -/
theorem equilibrium_transfer_nash_critic [Finite R] [Finite S] (G : MutualEvalGame X R S)
    {cStar : R × R → S}
    (hcStar : G.payoff cStar (outcomeLaw G (truthKernel R) (truthKernel R)) =
      criticEnvelope G (outcomeLaw G (truthKernel R) (truthKernel R)))
    (d : R × R → S) :
    G.payoff d (outcomeLaw G (truthKernel R) (truthKernel R)) ≤
      G.payoff cStar (outcomeLaw G (truthKernel R) (truthKernel R)) := by
  rw [hcStar]
  exact payoff_le_criticEnvelope G d _

end EnvelopeAndRegret

section ConcreteWitness

/-- Concrete non-degenerate mutual evaluation game on `Bool`: uniform bit prior, truthful raw
channels, and cross-worker agreement indicator payoff. -/
noncomputable def agreementBitGame : MutualEvalGame Bool Bool Bool where
  prior := PMF.uniformFintype Bool
  workerOne := PMF.pure
  workerTwo := PMF.pure
  payoff c ρ := ∑ q : (Bool × Bool) × (Bool × Bool),
    (ρ q).toReal * if c (q.1.1, q.2.2) then 1 else 0

/-- Joint satisfiability and non-degeneracy witness for `MutualEvalGame`, `criticEnvelope`, and
`criticRegret` on `agreementBitGame`. -/
theorem exists_mutualEvalGame_witness :
    ∃ (G : MutualEvalGame Bool Bool Bool) (c : Bool × Bool → Bool),
      let ρ := outcomeLaw G (truthKernel Bool) (truthKernel Bool)
      G.payoff c ρ = 1 ∧ criticEnvelope G ρ = 1 ∧ criticRegret G c ρ = 0 := by
  let c : Bool × Bool → Bool := fun p ↦ decide (p.1 = p.2)
  refine ⟨agreementBitGame, c, ?_⟩
  dsimp only
  set ρ := outcomeLaw agreementBitGame (truthKernel Bool) (truthKernel Bool)
  have hle : ∀ d : Bool × Bool → Bool, agreementBitGame.payoff d ρ ≤ 1 := by
    intro d
    calc agreementBitGame.payoff d ρ
        = ∑ q : (Bool × Bool) × (Bool × Bool),
            (ρ q).toReal * if d (q.1.1, q.2.2) then 1 else 0 := rfl
      _ ≤ ∑ q : (Bool × Bool) × (Bool × Bool), (ρ q).toReal := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          split_ifs
          · rw [mul_one]
          · rw [mul_zero]; exact ENNReal.toReal_nonneg
      _ = 1 := by
          rw [← ENNReal.toReal_sum (fun q _ ↦ ρ.apply_ne_top q),
            ← tsum_fintype (L := SummationFilter.unconditional _),
            ρ.tsum_coe, ENNReal.toReal_one]
  have hc_val : agreementBitGame.payoff c ρ = 1 := by
    have hsupport : ∀ q : (Bool × Bool) × (Bool × Bool),
        ρ q ≠ 0 → c (q.1.1, q.2.2) = true := by
      rintro ⟨⟨r₁₁, r₁₂⟩, ⟨r₂₁, r₂₂⟩⟩ hq
      have hq' := hq
      rw [outcomeLaw_apply] at hq'
      simp only [agreementBitGame, reportedChannel_truth, PMF.pure_apply,
        Fintype.sum_bool] at hq'
      have : r₁₁ = r₂₂ := by
        by_cases h1 : true = r₁₁ <;> by_cases h2 : true = r₂₂ <;>
          by_cases h3 : false = r₁₁ <;> by_cases h4 : false = r₂₂ <;>
          simp_all
      simp [c, this]
    have hsum : agreementBitGame.payoff c ρ =
        ∑ q : (Bool × Bool) × (Bool × Bool), (ρ q).toReal := by
      dsimp [agreementBitGame]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : ρ q = 0
      · simp [hq]
      · simp [hsupport q hq]
    rw [hsum, ← ENNReal.toReal_sum (fun q _ ↦ ρ.apply_ne_top q),
      ← tsum_fintype (L := SummationFilter.unconditional _),
      ρ.tsum_coe, ENNReal.toReal_one]
  have henv : criticEnvelope agreementBitGame ρ = 1 :=
    le_antisymm (criticEnvelope_le agreementBitGame ρ hle)
      (hc_val ▸ payoff_le_criticEnvelope agreementBitGame c ρ)
  exact ⟨hc_val, henv, (criticRegret_eq_zero_iff agreementBitGame c ρ).mpr (hc_val.trans henv.symm)⟩

end ConcreteWitness

end Papers.arxiv_2609_20789
