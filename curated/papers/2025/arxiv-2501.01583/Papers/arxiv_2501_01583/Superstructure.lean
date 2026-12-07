module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keziban Saloglu, Ehsan Taheri,
   "Classification and Feasibility Assessment of Infinitely Many Iso-Impulse Three-Dimensional
   Trajectories", arXiv:2501.01583 (v1), https://arxiv.org/abs/2501.01583v1. Original paper
   copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01583.ImpulseAllocation
public import Papers.arxiv_2501_01583.FeasibleSpace
public import Papers.arxiv_2501_01583.SolutionEnvelope

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# End-to-End Four-Tier Synthesis and Non-Coplanar 3D Multi-Anchor Realization

Synthesis module unifying all four conceptual tiers of Keziban Saloglu and Ehsan Taheri,
*"Classification and Feasibility Assessment of Infinitely Many Iso-Impulse Three-Dimensional
Trajectories"* (`arXiv:2501.01583v1`), under standard Lean axioms.

## Main declarations

- `IsMonotoneAnchorChain` (`isMonotoneAnchorChain_def`, `isMonotoneAnchorChain_iff`),
  `familyRevOrder` (`familyRevOrder_def`, `familyRevOrder_of_prograde`,
  `familyRevOrder_of_not_prograde`, `IsBoundKeplerChain.familyRevOrder_of_retrograde`): signed
  prograde/retrograde classification across all impulse anchors and period-matching inversion bridge
  between `FeasibleSpace`, `SolutionEnvelope`, and `ImpulseAllocation`.
- `synthesizeTimeFixedFamilyTrajectory_of_validPeriods`, `multiAP_four_tier_synthesis`: end-to-end
  4-tier synthesis theorem establishing finite feasible revolution-sum sets, $K = \prod 2^{M_i-1}$
  solution families, convex compact 2D solution envelopes, and continuum families of distinct
  genuine 3D time-fixed iso-impulse rendezvous trajectories.
- `benchmark3DMissionDuration`, `benchmark3DChain_verified`,
  `benchmark3D_four_tier_infinitely_many_solutions`: concrete non-coplanar three-dimensional
  3-impulse inclined bi-elliptic benchmark (`inc = π / 4`, $T_0 < T_f$) simultaneously splitting
  impulses across all three anchors and exhibiting an explicit uncountable curve of valid
  non-coplanar 3D iso-impulse rendezvous trajectories achieving exact optimal base $\Delta v$.

## Source correspondence

From `arXiv:2501.01583v1`:
- `Methods.tex` Sec. III Fig. `\ref{fig:vis_abs}` (Fig. 6), and `Conclusion.tex` lines 9–11
  (four-tier hierarchy combining base selection, feasible solution spaces, solution families,
  solution envelopes, and synthesized 3D rendezvous trajectories): `IsMonotoneAnchorChain`,
  `synthesizeTimeFixedFamilyTrajectory_of_validPeriods`, `multiAP_four_tier_synthesis`.
- `Results.tex` Sec. IV.A–IV.B (non-coplanar three-anchor trajectory realization at $T_0 < T_f$):
  `benchmark3DMissionDuration`, `benchmark3DChain_verified`,
  `benchmark3D_four_tier_infinitely_many_solutions`.

## Formalization notes

None (discrepancies from `arXiv:2501.01583v1` are isolated and verified in `ImpulseAllocation`,
`FeasibleSpace`, `SolutionEnvelope`, and documented in `Papers/arxiv_2501_01583/README.md`).
-/

public section

namespace Papers.arxiv_2501_01583

open scoped InnerProductSpace BigOperators

/-! ### Four-tier signed-anchor classification and trajectory synthesis bridge -/

/-- Anchor-wise prograde or retrograde classification across a bound multi-anchor chain. Every
anchor is classified either prograde (`IsProgradeAnchor`) or retrograde (`IsRetrogradeAnchor`). -/
def IsMonotoneAnchorChain {n_i : ℕ} (chain : BaseAnchorChain n_i) : Prop :=
  ∀ i : Fin n_i, IsProgradeAnchor chain i ∨ IsRetrogradeAnchor chain i

lemma isMonotoneAnchorChain_def {n_i : ℕ} (chain : BaseAnchorChain n_i) :
    IsMonotoneAnchorChain chain =
      (∀ i : Fin n_i, IsProgradeAnchor chain i ∨ IsRetrogradeAnchor chain i) := by rfl

@[simp, grind =] lemma isMonotoneAnchorChain_iff {n_i : ℕ} {chain : BaseAnchorChain n_i} :
    IsMonotoneAnchorChain chain ↔
      ∀ i : Fin n_i, IsProgradeAnchor chain i ∨ IsRetrogradeAnchor chain i := by rfl

/-- Anchor-dependent revolution multiplicity ordering `N i` matching `c.revCount i` on prograde
anchors and `c.revCount i ∘ Fin.rev` on retrograde anchors so that strictly increasing periods map
to strictly increasing `α`. -/
noncomputable def familyRevOrder {n_i : ℕ} {chain : BaseAnchorChain n_i} {M : Fin n_i → ℕ}
    (c : MultiAPFamily M) (i : Fin n_i) (k : Fin (c.numPhasing i)) : ℕ :=
  @ite ℕ (IsProgradeAnchor chain i) (Classical.propDecidable _) (c.revCount i k)
    (c.revCount i k.rev)

lemma familyRevOrder_def {n_i : ℕ} {chain : BaseAnchorChain n_i} {M : Fin n_i → ℕ}
    (c : MultiAPFamily M) (i : Fin n_i) (k : Fin (c.numPhasing i)) :
    familyRevOrder (chain := chain) c i k =
      @ite ℕ (IsProgradeAnchor chain i) (Classical.propDecidable _) (c.revCount i k)
        (c.revCount i k.rev) := by rfl

lemma familyRevOrder_of_prograde {n_i : ℕ} {chain : BaseAnchorChain n_i}
    {M : Fin n_i → ℕ} (c : MultiAPFamily M) {i : Fin n_i} (hp : IsProgradeAnchor chain i)
    (k : Fin (c.numPhasing i)) :
    familyRevOrder (chain := chain) c i k = c.revCount i k := by
  rw [familyRevOrder_def]
  exact (@ite_eq_left_iff ℕ (IsProgradeAnchor chain i) (Classical.propDecidable _)
    (c.revCount i k) (c.revCount i k.rev)).mpr fun h ↦ absurd hp h

lemma familyRevOrder_of_not_prograde {n_i : ℕ} {chain : BaseAnchorChain n_i}
    {M : Fin n_i → ℕ} (c : MultiAPFamily M) {i : Fin n_i} (hnp : ¬ IsProgradeAnchor chain i)
    (k : Fin (c.numPhasing i)) :
    familyRevOrder (chain := chain) c i k = c.revCount i k.rev := by
  rw [familyRevOrder_def]
  exact (@ite_eq_right_iff ℕ (IsProgradeAnchor chain i) (Classical.propDecidable _)
    (c.revCount i k) (c.revCount i k.rev)).mpr fun h ↦ absurd h hnp

lemma IsBoundKeplerChain.familyRevOrder_of_retrograde {mu : ℝ} {n_i : ℕ}
    {chain : BaseAnchorChain n_i} (hb : IsBoundKeplerChain mu chain) {M : Fin n_i → ℕ}
    (c : MultiAPFamily M) {i : Fin n_i} (hr : IsRetrogradeAnchor chain i)
    (k : Fin (c.numPhasing i)) :
    familyRevOrder (chain := chain) c i k = c.revCount i k.rev := by
  refine familyRevOrder_of_not_prograde c (fun hp ↦ ?_) k
  have h1 := hb.anchorPeriodZero_lt_anchorPeriodOne_of_prograde hp
  have h2 := hb.anchorPeriodOne_lt_anchorPeriodZero_of_retrograde hr
  linarith

private lemma sum_familyRevOrder_mul {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (hb : IsBoundKeplerChain mu chain) (hm : IsMonotoneAnchorChain chain) {M : Fin n_i → ℕ}
    (c : MultiAPFamily M) {T : (i : Fin n_i) → Fin (c.numPhasing i) → ℝ}
    (hTmono : ∀ i, StrictMono (T i))
    (hTmem : ∀ i k, T i k ∈ Set.Ioo (chain.anchorPeriodMin mu i) (chain.anchorPeriodMax mu i)) :
    ∃! α : (i : Fin n_i) → Fin (c.numPhasing i) → ℝ,
      (∀ i, IsValidAlphaChain (α i)) ∧
        (∀ i k, (IsProgradeAnchor chain i → chain.anchorPeriodAt mu i (α i k) = T i k) ∧
          (IsRetrogradeAnchor chain i → chain.anchorPeriodAt mu i (α i k) = T i k.rev)) := by
  have huniq : ∀ i : Fin n_i, ∃! αi : Fin (c.numPhasing i) → ℝ,
      IsValidAlphaChain αi ∧
        ∀ k, (IsProgradeAnchor chain i → chain.anchorPeriodAt mu i (αi k) = T i k) ∧
          (IsRetrogradeAnchor chain i → chain.anchorPeriodAt mu i (αi k) = T i k.rev) := by
    intro i
    rcases hm i with hp | hr
    · have hnr : ¬ IsRetrogradeAnchor chain i := fun hr ↦ by
        have h1 := hb.anchorPeriodZero_lt_anchorPeriodOne_of_prograde hp
        have h2 := hb.anchorPeriodOne_lt_anchorPeriodZero_of_retrograde hr
        linarith
      have hmem' : ∀ k, T i k ∈ Set.Ioo (chain.anchorPeriodZero mu i)
          (chain.anchorPeriodOne mu i) := fun k ↦ by
        rw [← hb.anchorPeriodMin_eq_of_prograde hp, ← hb.anchorPeriodMax_eq_of_prograde hp]
        exact hTmem i k
      obtain ⟨αi, ⟨hαi, hTi⟩, huniq_i⟩ :=
        hb.existsUnique_validAlphaChain_of_prograde hp (c.numPhasing i) (hTmono i) hmem'
      refine ⟨αi, ⟨hαi, fun k ↦ ⟨fun _ ↦ hTi k, fun hr ↦ absurd hr hnr⟩⟩,
        fun α' ⟨hα', hT'⟩ ↦ huniq_i α' ⟨hα', fun k ↦ (hT' k).1 hp⟩⟩
    · have hnp : ¬ IsProgradeAnchor chain i := fun hp ↦ by
        have h1 := hb.anchorPeriodZero_lt_anchorPeriodOne_of_prograde hp
        have h2 := hb.anchorPeriodOne_lt_anchorPeriodZero_of_retrograde hr
        linarith
      have hmem' : ∀ k, T i k ∈ Set.Ioo (chain.anchorPeriodOne mu i)
          (chain.anchorPeriodZero mu i) := fun k ↦ by
        rw [← hb.anchorPeriodMin_eq_of_retrograde hr, ← hb.anchorPeriodMax_eq_of_retrograde hr]
        exact hTmem i k
      obtain ⟨αi, ⟨hαi, hTi⟩, huniq_i⟩ :=
        hb.existsUnique_validAlphaChain_of_retrograde hr (c.numPhasing i) (hTmono i) hmem'
      refine ⟨αi, ⟨hαi, fun k ↦ ⟨fun hp ↦ absurd hp hnp, fun _ ↦ hTi k⟩⟩,
        fun α' ⟨hα', hT'⟩ ↦ huniq_i α' ⟨hα', fun k ↦ (hT' k).2 hr⟩⟩
  refine ⟨fun i ↦ Classical.choose (huniq i).exists,
    ⟨fun i ↦ (Classical.choose_spec (huniq i).exists).1,
      fun i k ↦ (Classical.choose_spec (huniq i).exists).2 k⟩,
    fun α' ⟨hα', hT'⟩ ↦ funext fun i ↦
      (huniq i).unique ⟨hα' i, hT' i⟩ (Classical.choose_spec (huniq i).exists)⟩

/-- **Valid Period Assignment to 3D Time-Fixed Rendezvous Trajectory**: given any bound
non-opposing monotone-anchor base chain matching initial and target orbits `(r₀, t₀)` and
`(r_f, t_f)`, any solution family `c : MultiAPFamily M`, and any valid period vector `T` for `c`
with phasing time `tofP = chain.phasingAvailableTOF mu (t_f - t₀) extraRevs`, period inversion
uniquely determines valid simplex ratios `α` whose synthesized 3D trajectory satisfies
`IsTimeFixedRendezvous` with exact `totalImpulse = chain.chainTotalImpulse`. -/
theorem synthesizeTimeFixedFamilyTrajectory_of_validPeriods {mu : ℝ} {n_i : ℕ}
    {chain : BaseAnchorChain n_i} (hb : IsBoundKeplerChain mu chain)
    (hm : IsMonotoneAnchorChain chain) (hopp : ∀ i, IsNonOpposingAnchor chain i)
    {r₀ r_f : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t_f : ℝ} (extraRevs : Fin (n_i + 1) → ℕ)
    (hr₀ : chain.baseArcs 0 0 = r₀ t₀) (hv₀ : deriv (chain.baseArcs 0) 0 = deriv r₀ t₀)
    (hrf : chain.baseArcs (Fin.last n_i) (chain.segDurations (Fin.last n_i)) = r_f t_f)
    (hvf : deriv (chain.baseArcs (Fin.last n_i)) (chain.segDurations (Fin.last n_i)) =
      deriv r_f t_f)
    {M : Fin n_i → ℕ} (c : MultiAPFamily M) {T : (i : Fin n_i) → Fin (c.numPhasing i) → ℝ}
    (hT : IsValidFamilyPeriods (chain.anchorPeriodMin mu) (chain.anchorPeriodMax mu) c
      (chain.phasingAvailableTOF mu (t_f - t₀) extraRevs) T) :
    ∃ α : (i : Fin n_i) → Fin (c.numPhasing i) → ℝ,
      (∀ i, IsValidAlphaChain (α i)) ∧
        (∀ i k, (IsProgradeAnchor chain i → chain.anchorPeriodAt mu i (α i k) = T i k) ∧
          (IsRetrogradeAnchor chain i → chain.anchorPeriodAt mu i (α i k) = T i k.rev)) ∧
        let traj := synthesizeMultiAPTrajectory mu t₀ chain extraRevs c.numPhasing
          (familyRevOrder (chain := chain) c) α
        IsTimeFixedRendezvous mu r₀ r_f t₀ t_f traj ∧
          traj.totalImpulse = chain.chainTotalImpulse := by
  rw [isValidFamilyPeriods_iff] at hT
  obtain ⟨hTmono, hTmem, hTsum⟩ := hT
  obtain ⟨α, ⟨hα, hper⟩, _⟩ := sum_familyRevOrder_mul hb hm c hTmono hTmem
  have hsum_i : ∀ i : Fin n_i,
      ∑ k : Fin (c.numPhasing i),
        (familyRevOrder (chain := chain) c i k : ℝ) * chain.anchorPeriodAt mu i (α i k) =
        ∑ k : Fin (c.numPhasing i), (c.revCount i k : ℝ) * T i k := fun i ↦ by
    rcases hm i with hp | hr
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [familyRevOrder_of_prograde c hp, (hper i k).1 hp]
    · rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (familyRevOrder (chain := chain) c i k.rev : ℝ) *
          chain.anchorPeriodAt mu i (α i k.rev) = (c.revCount i k : ℝ) * T i k
      rw [hb.familyRevOrder_of_retrograde c hr, (hper i k.rev).2 hr, Fin.rev_rev]
  have htof : (∑ s : Fin (n_i + 1), (extraRevs s : ℝ) * chain.segPeriod mu s) +
      (∑ i : Fin n_i, ∑ k : Fin (c.numPhasing i),
        (familyRevOrder (chain := chain) c i k : ℝ) * chain.anchorPeriodAt mu i (α i k)) =
      chain.availableTOF (t_f - t₀) := by
    have hsum_all : (∑ i : Fin n_i, ∑ k : Fin (c.numPhasing i),
        (familyRevOrder (chain := chain) c i k : ℝ) * chain.anchorPeriodAt mu i (α i k)) =
        chain.phasingAvailableTOF mu (t_f - t₀) extraRevs := by
      simp_rw [hsum_i]; exact hTsum
    rw [hsum_all, phasingAvailableTOF_def]; ring
  refine ⟨α, hα, hper, ?_, ?_⟩
  · exact isTimeFixedRendezvous_synthesizeMultiAPTrajectory hb extraRevs (fun i _ ↦ hopp i)
      (familyRevOrder (chain := chain) c) hα htof hr₀ hv₀ hrf hvf
  · exact totalImpulse_synthesizeMultiAPTrajectory t₀ hb extraRevs (fun i _ ↦ hopp i)
      (familyRevOrder (chain := chain) c) hα

/-- **End-to-End Four-Tier Iso-Impulse Multi-Anchor Synthesis Theorem**: starting from a bound
3D non-opposing monotone-anchor base chain matching `(r₀, t₀)` and `(r_f, t_f)` with nonzero
impulses `chain.anchorDeltaV i ≠ 0` and any open-feasible integer revolution-sum vector
`M ∈ feasibleRevSumSet (anchorPeriodMin mu) (anchorPeriodMax mu) tofP`:
1. (**Feasible Solution Space**) `feasibleRevSumSet` is finite and `M` satisfies the open
   multi-anchor revolution-sum criterion;
2. (**Solution Families**) there are exactly $K = \prod_{i=1}^{n_i} 2^{M_i - 1}$ solution families
   `c : MultiAPFamily M`;
3. (**Solution Envelopes**) every family `c` induces a nonempty convex compact LP polytope
   `EnvelopePolytope` and convex compact 2D envelopes `SolutionEnvelope2D`;
4. (**Infinitely Many 3D Iso-Impulse Trajectories**) whenever $\sum_i n_{p,i} \ge 2$, `c` yields an
   injective continuum family `γ : (0, δ) → ImpulsiveKeplerTrajectory (n_i + ∑ i, n_{p,i})` of
   distinct physical time-fixed 3D rendezvous solutions all achieving exact optimal impulse
   `chain.chainTotalImpulse`. -/
theorem multiAP_four_tier_synthesis {mu : ℝ} {n_i : ℕ} {chain : BaseAnchorChain n_i}
    (hb : IsBoundKeplerChain mu chain) (hm : IsMonotoneAnchorChain chain)
    (hopp : ∀ i, IsNonOpposingAnchor chain i) (hdv : ∀ i, chain.anchorDeltaV i ≠ 0)
    {r₀ r_f : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t_f : ℝ} (extraRevs : Fin (n_i + 1) → ℕ)
    (hr₀ : chain.baseArcs 0 0 = r₀ t₀) (hv₀ : deriv (chain.baseArcs 0) 0 = deriv r₀ t₀)
    (hrf : chain.baseArcs (Fin.last n_i) (chain.segDurations (Fin.last n_i)) = r_f t_f)
    (hvf : deriv (chain.baseArcs (Fin.last n_i)) (chain.segDurations (Fin.last n_i)) =
      deriv r_f t_f)
    {M : Fin n_i → ℕ} (hM : M ∈ feasibleRevSumSet (chain.anchorPeriodMin mu)
      (chain.anchorPeriodMax mu) (chain.phasingAvailableTOF mu (t_f - t₀) extraRevs)) :
    let L := chain.anchorPeriodMin mu
    let U := chain.anchorPeriodMax mu
    let tofP := chain.phasingAvailableTOF mu (t_f - t₀) extraRevs
    (feasibleRevSumSet L U tofP).Finite ∧
      Fintype.card (MultiAPFamily M) = ∏ i : Fin n_i, 2 ^ (M i - 1) ∧
      ∀ c : MultiAPFamily M,
        (EnvelopePolytope L U c.numPhasing c.revCount tofP).Nonempty ∧
          Convex ℝ (EnvelopePolytope L U c.numPhasing c.revCount tofP) ∧
          IsCompact (EnvelopePolytope L U c.numPhasing c.revCount tofP) ∧
          (∀ i₀ k₀ i k,
            Convex ℝ (SolutionEnvelope2D L U c.numPhasing c.revCount tofP i₀ k₀ i k) ∧
            IsCompact (SolutionEnvelope2D L U c.numPhasing c.revCount tofP i₀ k₀ i k)) ∧
          (2 ≤ ∑ i : Fin n_i, c.numPhasing i →
            ∃ δ > 0, ∃ Γ : ℝ → ImpulsiveKeplerTrajectory (n_i + ∑ i : Fin n_i, c.numPhasing i),
              Set.InjOn Γ (Set.Ioo 0 δ) ∧
                ∀ s ∈ Set.Ioo 0 δ,
                  IsTimeFixedRendezvous mu r₀ r_f t₀ t_f (Γ s) ∧
                    (Γ s).totalImpulse = chain.chainTotalImpulse) := by
  classical
  intro L U tofP
  have hLpos : ∀ i : Fin n_i, 0 < L i := fun i ↦ by
    dsimp [L]; rw [anchorPeriodMin_def]
    exact lt_min
      (by simpa only [anchorPeriodAt_zero] using hb.anchorPeriodAt_pos i ⟨le_rfl, zero_le_one⟩)
      (by simpa only [anchorPeriodAt_one] using hb.anchorPeriodAt_pos i ⟨zero_le_one, le_rfl⟩)
  refine ⟨finite_feasibleRevSumSet hLpos tofP, card_multiAPFamily M, fun c ↦ ?_⟩
  have hfeas : IsOpenRevSumFeasible L U M tofP := (mem_feasibleRevSumSet_iff).mp hM
  obtain ⟨T₀, hT₀⟩ := exists_validFamilyPeriods_of_isOpenRevSumFeasible hfeas c
  rw [isValidFamilyPeriods_iff] at hT₀
  have hpoly_ne : (EnvelopePolytope L U c.numPhasing c.revCount tofP).Nonempty :=
    ⟨T₀, (mem_envelopePolytope_iff).mpr ⟨fun i ↦ (hT₀.1 i).monotone,
      fun i k ↦ Set.Ioo_subset_Icc_self (hT₀.2.1 i k), hT₀.2.2⟩⟩
  refine ⟨hpoly_ne, convex_envelopePolytope L U c.numPhasing c.revCount tofP,
    isCompact_envelopePolytope L U c.numPhasing c.revCount tofP, fun i₀ k₀ i k ↦
      ⟨convex_solutionEnvelope2D L U c.numPhasing c.revCount tofP i₀ k₀ i k,
        isCompact_solutionEnvelope2D L U c.numPhasing c.revCount tofP i₀ k₀ i k⟩, fun hsum ↦ ?_⟩
  obtain ⟨δ, hδ, γ, hinj_γ, hvalid_γ⟩ :=
    exists_injOn_Ioo_validFamilyPeriods_of_two_le_sum hfeas hsum
  let N := familyRevOrder (chain := chain) c
  have hex : ∀ s : ℝ, s ∈ Set.Ioo 0 δ →
      ∃ α : (i : Fin n_i) → Fin (c.numPhasing i) → ℝ,
        (∀ i, IsValidAlphaChain (α i)) ∧
          (∀ i k, (IsProgradeAnchor chain i → chain.anchorPeriodAt mu i (α i k) = γ s i k) ∧
            (IsRetrogradeAnchor chain i → chain.anchorPeriodAt mu i (α i k) = γ s i k.rev)) ∧
          let traj := synthesizeMultiAPTrajectory mu t₀ chain extraRevs c.numPhasing N α
          IsTimeFixedRendezvous mu r₀ r_f t₀ t_f traj ∧
            traj.totalImpulse = chain.chainTotalImpulse := fun s hs ↦
    synthesizeTimeFixedFamilyTrajectory_of_validPeriods hb hm hopp extraRevs hr₀ hv₀ hrf hvf c
      (hvalid_γ s hs)
  let αOf : ℝ → (i : Fin n_i) → Fin (c.numPhasing i) → ℝ := fun s ↦
    if hs : s ∈ Set.Ioo 0 δ then Classical.choose (hex s hs) else fun _ _ ↦ 1 / 2
  let Γ : ℝ → ImpulsiveKeplerTrajectory (n_i + ∑ i : Fin n_i, c.numPhasing i) := fun s ↦
    synthesizeMultiAPTrajectory mu t₀ chain extraRevs c.numPhasing N (αOf s)
  refine ⟨δ, hδ, Γ, fun s₁ hs₁ s₂ hs₂ hΓ ↦ ?_, fun s hs ↦ ?_⟩
  · have hspec₁ := Classical.choose_spec (hex s₁ hs₁)
    have hspec₂ := Classical.choose_spec (hex s₂ hs₂)
    have hαOf₁ : αOf s₁ = Classical.choose (hex s₁ hs₁) := dite_eq_left hs₁
    have hαOf₂ : αOf s₂ = Classical.choose (hex s₂ hs₂) := dite_eq_left hs₂
    have hα₁ : ∀ i, IsValidAlphaChain (αOf s₁ i) := hαOf₁ ▸ hspec₁.1
    have hα₂ : ∀ i, IsValidAlphaChain (αOf s₂ i) := hαOf₂ ▸ hspec₂.1
    have hα_eq : αOf s₁ = αOf s₂ :=
      injOn_synthesizeMultiAPTrajectory t₀ hb extraRevs (fun i _ ↦ hopp i)
        (fun i _ ↦ hdv i) N hα₁ hα₂ hΓ
    have hγ_eq : γ s₁ = γ s₂ := by
      funext i k
      rcases hm i with hp | hr
      · have h1 := (hspec₁.2.1 i k).1 hp; have h2 := (hspec₂.2.1 i k).1 hp
        rw [← h1, ← h2, ← hαOf₁, ← hαOf₂, hα_eq]
      · have h1 := (hspec₁.2.1 i k.rev).2 hr; have h2 := (hspec₂.2.1 i k.rev).2 hr
        rw [Fin.rev_rev] at h1 h2
        rw [← h1, ← h2, ← hαOf₁, ← hαOf₂, hα_eq]
    exact hinj_γ hs₁ hs₂ hγ_eq
  · have hspec := Classical.choose_spec (hex s hs)
    have hαOf : αOf s = Classical.choose (hex s hs) := dite_eq_left hs
    change IsTimeFixedRendezvous mu r₀ r_f t₀ t_f
        (synthesizeMultiAPTrajectory mu t₀ chain extraRevs c.numPhasing N (αOf s)) ∧
      (synthesizeMultiAPTrajectory mu t₀ chain extraRevs c.numPhasing N (αOf s)).totalImpulse =
        chain.chainTotalImpulse
    rw [hαOf]; exact hspec.2.2

/-! ### Non-coplanar 3D three-impulse benchmark synthesis at $T_0 < T_f$ -/

/-- Target arrival epoch `benchmark3DMissionDuration` for the non-coplanar three-anchor benchmark
chain `biEllipticInclinedChain3D 1 1 4 8 (π / 4)` (`extraRevs = 0`), allocating an interior phasing
time budget inside the $(2, 2, 1)$ open-feasibility window. -/
noncomputable def benchmark3DMissionDuration : ℝ :=
  let c := biEllipticInclinedChain3D 1 1 4 8 (Real.pi / 4)
  c.baseCoastTime + (2 * (c.anchorPeriodMin 1 0 + c.anchorPeriodMax 1 0) / 2) +
    (2 * (c.anchorPeriodMin 1 1 + c.anchorPeriodMax 1 1) / 2) +
    (c.anchorPeriodMin 1 2 + c.anchorPeriodMax 1 2) / 2

lemma benchmark3DMissionDuration_def :
    benchmark3DMissionDuration =
      let c := biEllipticInclinedChain3D 1 1 4 8 (Real.pi / 4)
      c.baseCoastTime + (2 * (c.anchorPeriodMin 1 0 + c.anchorPeriodMax 1 0) / 2) +
        (2 * (c.anchorPeriodMin 1 1 + c.anchorPeriodMax 1 1) / 2) +
        (c.anchorPeriodMin 1 2 + c.anchorPeriodMax 1 2) / 2 := by rfl

/-- Kinematic, period-ordering, prograde/retrograde, non-opposing, and genuine 3D non-coplanar
orbital-plane verification of `biEllipticInclinedChain3D 1 1 4 8 (π / 4)`. -/
theorem benchmark3DChain_verified :
    let c := biEllipticInclinedChain3D 1 1 4 8 (Real.pi / 4)
    IsBoundKeplerChain 1 c ∧
      c.initialPeriod 1 < c.targetPeriod 1 ∧
      IsMonotoneAnchorChain c ∧
      (∀ i : Fin 3, IsNonOpposingAnchor c i) ∧
      (∀ i : Fin 3, c.anchorDeltaV i ≠ 0) ∧
      LinearIndependent ℝ ![Dynamics.keplerAngularMomentum3D (c.baseArcs 0 0)
          (deriv (c.baseArcs 0) 0),
        Dynamics.keplerAngularMomentum3D (c.baseArcs 3 0) (deriv (c.baseArcs 3) 0)] := by
  intro c
  have hb := isBoundKeplerChain_biEllipticInclinedChain3D (mu := 1) (r₀ := 1) (r_f := 4) (r_b := 8)
    zero_lt_one zero_lt_one (by norm_num) (by norm_num) (Real.pi / 4)
  obtain ⟨hp0, _, _, hp3⟩ := segPeriod_biEllipticInclinedChain3D (mu := 1) (r₀ := 1) (r_f := 4)
    (r_b := 8) zero_lt_one zero_lt_one (by norm_num) (by norm_num) (Real.pi / 4)
  have hprog₁ : Real.sqrt (2 * (1 : ℝ) / (1 + 8)) ≤
      Real.sqrt (2 * 4 / (4 + 8)) * Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    have hsq_le : (2 * (1 : ℝ) / (1 + 8)) ≤ (2 * 4 / (4 + 8)) * (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    refine (sq_le_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) zero_le_two))).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; exact hsq_le
  obtain ⟨⟨hdv0, hin0⟩, ⟨hdv1, hin1⟩, ⟨hdv2, hout2⟩⟩ :=
    anchorSigns_biEllipticInclinedChain3D (mu := 1) (r₀ := 1) (r_f := 4) (r_b := 8)
      zero_lt_one zero_lt_one (by norm_num) (by norm_num) hprog₁
  obtain ⟨hnn, _, _, hli⟩ := orbitalPlanes_biEllipticInclinedChain3D (mu := 1) (r₀ := 1) (r_f := 4)
    (r_b := 8) zero_lt_one zero_lt_one (by norm_num) (by norm_num)
    (by rw [Real.cos_pi_div_four]; positivity)
  refine ⟨hb, ?_, fun i ↦ ?_, fun i ↦ hb.isNonOpposingAnchor_of_inner_nonneg (hnn i),
    fun i ↦ ?_, hli (by rw [Real.sin_pi_div_four]; positivity)⟩
  · rw [initialPeriod_def, targetPeriod_def]; change c.segPeriod 1 0 < c.segPeriod 1 3
    rw [hp0, hp3, Dynamics.keplerPeriodOfSma_def, Dynamics.keplerPeriodOfSma_def]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      (mul_pos two_pos Real.pi_pos)
  · fin_cases i
    · exact Or.inl ((isProgradeAnchor_iff).mpr ⟨hdv0, hin0⟩)
    · exact Or.inl ((isProgradeAnchor_iff).mpr ⟨hdv1, hin1⟩)
    · exact Or.inr ((isRetrogradeAnchor_iff).mpr ⟨hdv2, hout2⟩)
  · fin_cases i; exacts [hdv0, hdv1, hdv2]

/-- **Concrete Non-Coplanar 3D Four-Tier Synthesis**: for the `π / 4`-inclined three-impulse
bi-elliptic chain `c = biEllipticInclinedChain3D 1 1 4 8 (π / 4)` (`T_0 < T_f`), every solution
family `fam : MultiAPFamily ![2, 2, 1]` with `∑ i, fam.numPhasing i ≥ 2` (and there are `4` such
families in `MultiAPFamily ![2, 2, 1]`) admits an open curve
`Γ : (0, δ) → ImpulsiveKeplerTrajectory` of distinct genuine non-coplanar 3D time-fixed rendezvous
trajectories achieving exact optimal total impulse `c.chainTotalImpulse` over
`t ∈ [0, benchmark3DMissionDuration]`. -/
theorem benchmark3D_four_tier_infinitely_many_solutions :
    let c := biEllipticInclinedChain3D 1 1 4 8 (Real.pi / 4)
    let M : Fin 3 → ℕ := ![2, 2, 1]
    let t_f := benchmark3DMissionDuration
    IsBoundKeplerChain 1 c ∧ c.initialPeriod 1 < c.targetPeriod 1 ∧
      LinearIndependent ℝ ![Dynamics.keplerAngularMomentum3D (c.baseArcs 0 0)
          (deriv (c.baseArcs 0) 0),
        Dynamics.keplerAngularMomentum3D (c.baseArcs 3 0) (deriv (c.baseArcs 3) 0)] ∧
      M ∈ feasibleRevSumSet (c.anchorPeriodMin 1) (c.anchorPeriodMax 1)
        (c.phasingAvailableTOF 1 (t_f - 0) 0) ∧
      Fintype.card (MultiAPFamily M) = 4 ∧
      ∀ fam : MultiAPFamily M, 2 ≤ ∑ i : Fin 3, fam.numPhasing i →
        ∃ δ > 0, ∃ Γ : ℝ → ImpulsiveKeplerTrajectory (3 + ∑ i : Fin 3, fam.numPhasing i),
          Set.InjOn Γ (Set.Ioo 0 δ) ∧
            ∀ s ∈ Set.Ioo 0 δ,
              IsTimeFixedRendezvous 1 (c.baseArcs 0) (fun t ↦ c.baseArcs 3 (t - t_f)) 0 t_f
                  (Γ s) ∧
                (Γ s).totalImpulse = c.chainTotalImpulse := by
  classical
  intro c M t_f
  obtain ⟨hb, htf, hm, hopp, hdv, hli⟩ := benchmark3DChain_verified
  obtain ⟨hlt0, hlt1, hlt2⟩ := anchorPeriod_lt_biEllipticInclinedChain3D (mu := 1) (r₀ := 1)
    (r_f := 4) (r_b := 8) zero_lt_one zero_lt_one (by norm_num) (by norm_num) (Real.pi / 4)
  obtain ⟨_, _, hseg3_zero, _⟩ := orbitalPlanes_biEllipticInclinedChain3D (mu := 1) (r₀ := 1)
    (r_f := 4) (r_b := 8) zero_lt_one zero_lt_one (by norm_num) (by norm_num)
    (by rw [Real.cos_pi_div_four]; positivity)
  have hLU : ∀ i : Fin 3, c.anchorPeriodMin 1 i < c.anchorPeriodMax 1 i := fun i ↦ by
    rw [anchorPeriodMin_def, anchorPeriodMax_def, min_lt_max]
    fin_cases i; exacts [hlt0.ne, hlt1.ne, hlt2.ne']
  have htofP : c.phasingAvailableTOF 1 (t_f - 0) 0 =
      2 * ((c.anchorPeriodMin 1 0 + c.anchorPeriodMax 1 0) / 2) +
        2 * ((c.anchorPeriodMin 1 1 + c.anchorPeriodMax 1 1) / 2) +
        1 * ((c.anchorPeriodMin 1 2 + c.anchorPeriodMax 1 2) / 2) := by
    rw [phasingAvailableTOF_def, availableTOF_def, sub_zero]
    simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, sub_zero,
      t_f, benchmark3DMissionDuration_def]
    ring
  have hM : M ∈ feasibleRevSumSet (c.anchorPeriodMin 1) (c.anchorPeriodMax 1)
      (c.phasingAvailableTOF 1 (t_f - 0) 0) := by
    rw [mem_feasibleRevSumSet_iff, isOpenRevSumFeasible_iff]
    refine ⟨hLU, fun i ↦ by fin_cases i <;> decide, ?_, ?_⟩
    · rw [Fin.sum_univ_three, htofP]
      have hM0 : (M 0 : ℝ) = 2 := by simp [M]
      have hM1 : (M 1 : ℝ) = 2 := by simp [M]
      have hM2 : (M 2 : ℝ) = 1 := by simp [M]
      rw [hM0, hM1, hM2]; linarith [hLU 0, hLU 1, hLU 2]
    · rw [Fin.sum_univ_three, htofP]
      have hM0 : (M 0 : ℝ) = 2 := by simp [M]
      have hM1 : (M 1 : ℝ) = 2 := by simp [M]
      have hM2 : (M 2 : ℝ) = 1 := by simp [M]
      rw [hM0, hM1, hM2]; linarith [hLU 0, hLU 1, hLU 2]
  have ⟨_, hcard, hfam⟩ := multiAP_four_tier_synthesis hb hm hopp hdv (0 : Fin 4 → ℕ)
    (r₀ := c.baseArcs 0) (r_f := fun t ↦ c.baseArcs 3 (t - t_f)) (t₀ := 0) (t_f := t_f)
    rfl rfl (by
      change c.baseArcs 3 (c.segDurations 3) = c.baseArcs 3 (t_f - t_f)
      rw [hseg3_zero, sub_self])
    (by
      change deriv (c.baseArcs 3) (c.segDurations 3) = deriv (fun t ↦ c.baseArcs 3 (t - t_f)) t_f
      rw [hseg3_zero, show (fun t : ℝ ↦ c.baseArcs 3 (t - t_f)) =
        fun t ↦ c.baseArcs 3 (t + -t_f) from funext fun t ↦ congrArg _ (sub_eq_add_neg t t_f),
        deriv_comp_add_const, add_neg_cancel]) hM
  refine ⟨hb, htf, hli, hM, by rw [hcard, Fin.prod_univ_three]; decide, fun fam hsum ↦ ?_⟩
  exact (hfam fam).2.2.2.2 hsum

end Papers.arxiv_2501_01583
