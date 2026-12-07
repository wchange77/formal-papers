module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Maxwell Fitzsimmons, Jun
   Liu, "Safe and Robust Domains of Attraction for Discrete-Time Systems: A Set-Based
   Characterization and Certifiable Neural Network Estimation", arXiv:2603.03082 (v1),
   https://arxiv.org/abs/2603.03082v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.InferentialModel.Basic
public import Papers.arxiv_2603_03082.Stability

/-!
# Topological Properties and Exact Equivalence of the Safe Robust DOA and DOUA

This module formalizes Section IV of Serry, Fitzsimmons, and Liu (`arXiv:2603.03082v1`) in Lean
under standard Lean axioms: openness of the safe robust domain of uniform attraction (DOUA),
existence of uniform ball-enlargement margins, uniform attraction and forward invariance of
compact subsets of the DOUA, viable sets for discrete-time multifunctions, and the exact
equivalence $\mathcal{D}_{\mathcal{A}}^{\mathcal{X}} =
\tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}}$ between the safe robust DOA and DOUA, together
with the verification-domain sublevel and shell sets built on `ProbabilityTheory.sublevelSet`
from `PaperLib.Statistics.InferentialModel.Basic`.

## Main declarations

- `Papers.arxiv_2603_03082.isOpen_safeRobustDOUA`,
  `exists_ptBallEnlarge_reachableSetRaw_of_mem_safeRobustDOUA`: openness of
  $\tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}}$ and existence of a uniform closed-ball margin
  around each state in $\tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}}$.
- `Papers.arxiv_2603_03082.reachableSet_subset_and_tendsto_of_mem_compactSubsets_safeRobustDOUA`,
  `setMap_mem_compactSubsets_safeRobustDOUA`, `reachableSet_mem_compactSubsets_safeRobustDOUA`:
  uniform attraction and forward invariance of
  $\mathcal{K}(\tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}})$.
- `Papers.arxiv_2603_03082.preimageExists`, `preimageForall`, `IsViableSet`,
  `isViableSet_iff_exists_trajectory`, `safeRobustDOA_eq_safeRobustDOUA`, `isOpen_safeRobustDOA`:
  viable sets and exact equality $\mathcal{D}_{\mathcal{A}}^{\mathcal{X}} =
  \tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}}$.
- `Papers.arxiv_2603_03082.verifSublevelSet`, `verifShellSet`,
  `IsInitialSublevelROA`: verification-domain sublevel and shell sets, and the standing initial
  safe robust sublevel ROA condition.

## Source correspondence

- `\label{lem:DOAOpen}`: `isOpen_safeRobustDOUA`.
- `\label{lem:delta-margin}`: `exists_ptBallEnlarge_reachableSetRaw_of_mem_safeRobustDOUA`.
- `\label{lem:CompactSubsetsOfDOUA}`:
  `reachableSetRaw_subset_and_tendsto_of_mem_compactSubsets_safeRobustDOUA`,
  `reachableSet_subset_and_tendsto_of_mem_compactSubsets_safeRobustDOUA`.
- `\label{lem:compDOA_inv}`: `setMap_mem_compactSubsets_safeRobustDOUA`,
  `reachableSet_mem_compactSubsets_safeRobustDOUA`.
- `\label{sec:DOUAProperties}` (DOA = DOUA theorem): `preimageExists`, `preimageForall`,
  `IsViableSet`, `isViableSet_iff_exists_trajectory`, `safeRobustDOA_eq_safeRobustDOUA`,
  `isOpen_safeRobustDOA`.
- `\label{assumption:InitialROA}`: `ProbabilityTheory.sublevelSet`, `verifSublevelSet`,
  `verifShellSet`, `IsInitialSublevelROA`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Metric Filter
open scoped Pointwise Topology

namespace Papers.arxiv_2603_03082

/-! ### Openness, Margin, Compact Subsets, Invariance, and DOA = DOUA Equivalence -/

section DOUAPropertiesAndEquivalence

private lemma infDist_le_directedHausdorffDist_of_isBounded {E : Type*} [PseudoMetricSpace E]
    {C D : Set E} (hC : Bornology.IsBounded C) {x : E} (hx : x ∈ C) :
    Metric.infDist x D ≤ Metric.directedHausdorffDist C D := by
  by_cases hD : D.Nonempty
  · rw [Metric.directedHausdorffDist_def]
    obtain ⟨y₀, hy₀⟩ := hD
    obtain ⟨R, hR⟩ := hC.subset_closedBall y₀
    refine le_csSup ⟨R, ?_⟩ ⟨x, hx, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hy₀).trans (Metric.mem_closedBall.mp (hR hz))
  · rw [Set.not_nonempty_iff_eq_empty.mp hD]
    simp

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]

private lemma isBounded_ballEnlarge_of_isCompact {K : Set E} (hK : IsCompact K) {δ : ℝ}
    (hδ : 0 < δ) : Bornology.IsBounded (ballEnlarge K δ) := by
  rw [Metric.isBounded_iff]
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hK.isBounded
  refine ⟨C + 2 * δ, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  obtain ⟨x₁, hx₁, hzx₁⟩ := (mem_ballEnlarge_iff hδ).mp hz₁
  obtain ⟨x₂, hx₂, hzx₂⟩ := (mem_ballEnlarge_iff hδ).mp hz₂
  have hx₁₂ : dist x₁ x₂ ≤ C := hC hx₁ hx₂
  have h1 : dist z₁ x₂ ≤ dist z₁ x₁ + dist x₁ x₂ := dist_triangle z₁ x₁ x₂
  have h2 : dist z₁ z₂ ≤ dist z₁ x₂ + dist x₂ z₂ := dist_triangle z₁ x₂ z₂
  rw [dist_comm x₂ z₂] at h2
  linarith

/-- Core neighborhood-margin estimate around any point `x₀ ∈ safeRobustDOUA f W Xcal A`:
there exists `δ > 0` such that the closed ball `ptBallEnlarge x₀ δ` has all reachable sets inside
`Xcal`, is bounded at every step, converges to `A` in `Metric.directedHausdorffDist`, and is wholly
contained in `safeRobustDOUA f W Xcal A`. -/
private theorem exists_ptBallEnlarge_margin_of_mem_safeRobustDOUA {f : E × F → E}
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) {Xcal : Set E}
    (hXopen : IsOpen Xcal) {A : TopologicalSpace.NonemptyCompacts E}
    (hAX : A ∈ compactSubsets Xcal) {p : ℝ}
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p) {x₀ : E}
    (hx₀ : x₀ ∈ safeRobustDOUA f (W : Set F) Xcal (A : Set E)) :
    ∃ δ > 0,
      (∀ k : ℕ, reachableSetRaw f (W : Set F) (ptBallEnlarge x₀ δ) k ⊆ Xcal) ∧
      (∀ k : ℕ, Bornology.IsBounded (reachableSetRaw f (W : Set F) (ptBallEnlarge x₀ δ) k)) ∧
      Filter.Tendsto
        (fun k : ℕ ↦
          Metric.directedHausdorffDist (reachableSetRaw f (W : Set F) (ptBallEnlarge x₀ δ) k)
            (A : Set E))
        Filter.atTop (𝓝 0) ∧
      ptBallEnlarge x₀ δ ⊆ safeRobustDOUA f (W : Set F) Xcal (A : Set E) := by
  obtain ⟨r, hr_pos, M, hM_ge, rate, hrate, hdist_traj⟩ :=
    (isUniformlyLocallyLpStable_def f (W : Set F) Xcal (A : Set E) p).mp hstab
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  obtain ⟨θ, hθ_pos, hθ_sub⟩ := exists_ballEnlarge_subset_open hXopen hAX
  let rTilde : ℝ := min (θ / M) r
  have hrTilde_pos : 0 < rTilde := lt_min (div_pos hθ_pos hM_pos) hr_pos
  have hrTilde_le_r : rTilde ≤ r := min_le_right _ _
  have hrTilde_mem : rTilde ∈ Set.Icc 0 r := ⟨hrTilde_pos.le, hrTilde_le_r⟩
  have hMrTilde_le_θ : M * rTilde ≤ θ := by
    have : rTilde ≤ θ / M := min_le_left _ _
    exact (le_div_iff₀' hM_pos).mp this
  rw [mem_safeRobustDOUA] at hx₀
  obtain ⟨hsafe₀, htend₀⟩ := hx₀
  have h_ev : ∀ᶠ k : ℕ in Filter.atTop,
      Metric.directedHausdorffDist (reachableSetRaw f (W : Set F) {x₀} k) (A : Set E) <
        rTilde / 2 :=
    htend₀.eventually (gt_mem_nhds (half_pos hrTilde_pos))
  obtain ⟨N, hN⟩ := h_ev.exists
  have hN_sub :
      (reachableSet f hf W (singletonCompact x₀) N : Set E) ⊆
        ballEnlarge (A : Set E) (rTilde / 2) := by
    rw [subset_ballEnlarge_iff_directedHausdorffDist_le (half_pos hrTilde_pos), coe_reachableSet,
      coe_singletonCompact]
    exact hN.le
  have hR₀_mem : ∀ j : ℕ, reachableSet f hf W (singletonCompact x₀) j ∈ compactSubsets Xcal := by
    intro j
    rw [mem_compactSubsets, coe_reachableSet, coe_singletonCompact]
    exact hsafe₀ j
  have hρ_ex : ∀ j : ℕ, ∃ ρ > 0,
      ballEnlarge (reachableSet f hf W (singletonCompact x₀) j : Set E) ρ ⊆ Xcal :=
    fun j ↦ exists_ballEnlarge_subset_open hXopen (hR₀_mem j)
  choose ρ hρ_pos hρ_sub using hρ_ex
  have hcont_R : ∀ j : ℕ,
      Continuous (fun x : E ↦ reachableSet f hf W (singletonCompact x) j) :=
    fun j ↦ (continuous_reachableSet f hf W j).comp continuous_singletonCompact
  have hδ₁_ex : ∀ j : ℕ, ∃ δ₁ > 0, ∀ x : E, dist x x₀ < δ₁ →
      dist (reachableSet f hf W (singletonCompact x) j)
        (reachableSet f hf W (singletonCompact x₀) j) < ρ j :=
    fun j ↦ Metric.continuousAt_iff.mp (hcont_R j).continuousAt (ρ j) (hρ_pos j)
  choose δ₁ hδ₁_pos hδ₁_dist using hδ₁_ex
  obtain ⟨δ₂, hδ₂_pos, hδ₂_dist⟩ :=
    Metric.continuousAt_iff.mp (hcont_R N).continuousAt (rTilde / 2) (half_pos hrTilde_pos)
  let S : Finset ℝ := insert (δ₂ / 2) ((Finset.range N).image (fun j ↦ δ₁ j / 2))
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := S.min' hS_ne
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact half_pos hδ₂_pos
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy'
      exact half_pos (hδ₁_pos j)
  have hδ_lt_δ₂ : δ < δ₂ :=
    (Finset.min'_le S (δ₂ / 2) (Finset.mem_insert_self _ _)).trans_lt (half_lt_self hδ₂_pos)
  have hδ_lt_δ₁ : ∀ j < N, δ < δ₁ j := by
    intro j hj
    have hmem : δ₁ j / 2 ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))
    exact (Finset.min'_le S (δ₁ j / 2) hmem).trans_lt (half_lt_self (hδ₁_pos j))
  have hx_lt : ∀ x ∈ ptBallEnlarge x₀ δ, ∀ j < N,
      (reachableSet f hf W (singletonCompact x) j : Set E) ⊆
        ballEnlarge (reachableSet f hf W (singletonCompact x₀) j : Set E) (ρ j) := by
    intro x hx j hj
    rw [ptBallEnlarge_eq_closedBall x₀ hδ_pos, Metric.mem_closedBall] at hx
    rw [subset_ballEnlarge_iff_directedHausdorffDist_le (hρ_pos j)]
    exact (directedHausdorffDist_le_dist _ _).trans
      (hδ₁_dist j x (hx.trans_lt (hδ_lt_δ₁ j hj))).le
  have hx_N : ∀ x ∈ ptBallEnlarge x₀ δ,
      Metric.directedHausdorffDist
        (reachableSet f hf W (singletonCompact x) N : Set E) (A : Set E) ≤ rTilde := by
    intro x hx
    rw [ptBallEnlarge_eq_closedBall x₀ hδ_pos, Metric.mem_closedBall] at hx
    rw [← subset_ballEnlarge_iff_directedHausdorffDist_le hrTilde_pos]
    have h1 : (reachableSet f hf W (singletonCompact x) N : Set E) ⊆
        ballEnlarge (reachableSet f hf W (singletonCompact x₀) N : Set E) (rTilde / 2) := by
      rw [subset_ballEnlarge_iff_directedHausdorffDist_le (half_pos hrTilde_pos)]
      exact (directedHausdorffDist_le_dist _ _).trans (hδ₂_dist (hx.trans_lt hδ_lt_δ₂)).le
    have h2 : ballEnlarge (reachableSet f hf W (singletonCompact x₀) N : Set E) (rTilde / 2) ⊆
        ballEnlarge (ballEnlarge (A : Set E) (rTilde / 2)) (rTilde / 2) :=
      ballEnlarge_mono hN_sub (half_pos hrTilde_pos) le_rfl
    rw [ballEnlarge_ballEnlarge (A : Set E) (half_pos hrTilde_pos) (half_pos hrTilde_pos),
      add_halves] at h2
    exact h1.trans h2
  have hx_ge : ∀ x ∈ ptBallEnlarge x₀ δ, ∀ k : ℕ,
      Metric.directedHausdorffDist (reachableSet f hf W (singletonCompact x) (N + k) : Set E)
          (A : Set E) ≤
        M * rate rTilde k := by
    intro x hx k
    have hN_sub_Xcal : (reachableSet f hf W (singletonCompact x) N : Set E) ⊆ Xcal := by
      have hsubA : (reachableSet f hf W (singletonCompact x) N : Set E) ⊆
          ballEnlarge (A : Set E) rTilde :=
        (subset_ballEnlarge_iff_directedHausdorffDist_le hrTilde_pos).mpr (hx_N x hx)
      have hle_θ : rTilde ≤ θ :=
        (le_mul_of_one_le_left hrTilde_pos.le hM_ge).trans hMrTilde_le_θ
      exact hsubA.trans ((ballEnlarge_mono Subset.rfl hrTilde_pos hle_θ).trans hθ_sub)
    have hdN_le_r :
        Metric.directedHausdorffDist (reachableSet f hf W (singletonCompact x) N : Set E)
          (A : Set E) ≤ r :=
      (hx_N x hx).trans hrTilde_le_r
    have hdN_mem :
        Metric.directedHausdorffDist (reachableSet f hf W (singletonCompact x) N : Set E)
            (A : Set E) ∈
          Set.Icc 0 r :=
      ⟨Metric.directedHausdorffDist_nonneg, hdN_le_r⟩
    rw [reachableSet_add]
    calc
      Metric.directedHausdorffDist
          (reachableSet f hf W (reachableSet f hf W (singletonCompact x) N) k : Set E) (A : Set E)
        ≤ M * rate
            (Metric.directedHausdorffDist (reachableSet f hf W (singletonCompact x) N : Set E)
              (A : Set E)) k :=
          hrate.directedHausdorffDist_reachableSet_le hf W hM_pos.le hdist_traj hN_sub_Xcal
            hdN_le_r k
      _ ≤ M * rate rTilde k :=
          mul_le_mul_of_nonneg_left
            (hrate.monotoneOn_rate k hdN_mem hrTilde_mem (hx_N x hx)) hM_pos.le
  have hx_ge_sub : ∀ x ∈ ptBallEnlarge x₀ δ, ∀ k : ℕ,
      (reachableSet f hf W (singletonCompact x) (N + k) : Set E) ⊆
        ballEnlarge (A : Set E) θ := by
    intro x hx k
    rw [subset_ballEnlarge_iff_directedHausdorffDist_le hθ_pos]
    calc
      Metric.directedHausdorffDist (reachableSet f hf W (singletonCompact x) (N + k) : Set E)
          (A : Set E)
        ≤ M * rate rTilde k := hx_ge x hx k
      _ ≤ M * rTilde :=
          mul_le_mul_of_nonneg_left (hrate.rate_le_self hrTilde_mem k) hM_pos.le
      _ ≤ θ := hMrTilde_le_θ
  have hball_sub_enlarge : ∀ j : ℕ,
      (∃ K : Set E, IsCompact K ∧ ∃ R > 0,
        reachableSetRaw f (W : Set F) (ptBallEnlarge x₀ δ) j ⊆ ballEnlarge K R ∧
        ballEnlarge K R ⊆ Xcal) := by
    intro j
    by_cases hj : j < N
    · refine ⟨(reachableSet f hf W (singletonCompact x₀) j : Set E),
        (reachableSet f hf W (singletonCompact x₀) j).isCompact, ρ j, hρ_pos j, ?_, hρ_sub j⟩
      intro y hy
      obtain ⟨x, hx, π, hπ, rfl⟩ := mem_reachableSetRaw.mp hy
      have hmem : trajectory f x π j ∈ (reachableSet f hf W (singletonCompact x) j : Set E) := by
        rw [coe_reachableSet, coe_singletonCompact]
        exact mem_reachableSetRaw.mpr ⟨x, Set.mem_singleton x, π, hπ, rfl⟩
      exact hx_lt x hx j hj hmem
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hj)
      refine ⟨(A : Set E), A.isCompact, θ, hθ_pos, ?_, hθ_sub⟩
      intro y hy
      obtain ⟨x, hx, π, hπ, rfl⟩ := mem_reachableSetRaw.mp hy
      have hmem :
          trajectory f x π (N + k) ∈
            (reachableSet f hf W (singletonCompact x) (N + k) : Set E) := by
        rw [coe_reachableSet, coe_singletonCompact]
        exact mem_reachableSetRaw.mpr ⟨x, Set.mem_singleton x, π, hπ, rfl⟩
      exact hx_ge_sub x hx k hmem
  have hball_safe : ∀ j : ℕ, reachableSetRaw f (W : Set F) (ptBallEnlarge x₀ δ) j ⊆ Xcal := by
    intro j
    obtain ⟨K, _, R, _, h1, h2⟩ := hball_sub_enlarge j
    exact h1.trans h2
  have hball_bdd : ∀ j : ℕ,
      Bornology.IsBounded (reachableSetRaw f (W : Set F) (ptBallEnlarge x₀ δ) j) := by
    intro j
    obtain ⟨K, hK, R, hR_pos, h1, _⟩ := hball_sub_enlarge j
    exact (isBounded_ballEnlarge_of_isCompact hK hR_pos).subset h1
  have hball_rate : ∀ k : ℕ,
      Metric.directedHausdorffDist (reachableSetRaw f (W : Set F) (ptBallEnlarge x₀ δ) (N + k))
          (A : Set E) ≤
        M * rate rTilde k := by
    intro k
    refine directedHausdorffDist_le_of_forall_infDist_le
      (mul_nonneg hM_pos.le (hrate.rate_nonneg rTilde hrTilde_mem k)) ?_
    intro y hy
    obtain ⟨x, hx, π, hπ, rfl⟩ := mem_reachableSetRaw.mp hy
    have hmem :
        trajectory f x π (N + k) ∈
          (reachableSet f hf W (singletonCompact x) (N + k) : Set E) := by
      rw [coe_reachableSet, coe_singletonCompact]
      exact mem_reachableSetRaw.mpr ⟨x, Set.mem_singleton x, π, hπ, rfl⟩
    exact (Metric.infDist_le_directedHausdorffDist
      (reachableSet f hf W (singletonCompact x) (N + k)).isCompact hmem).trans
      (hx_ge x hx k)
  have htend_rate :
      Filter.Tendsto (fun k : ℕ ↦ M * rate rTilde k) Filter.atTop (𝓝 0) := by
    simpa using (hrate.tendsto_rate_zero hrTilde_mem).const_mul M
  have hball_tendsto :
      Filter.Tendsto
        (fun j : ℕ ↦
          Metric.directedHausdorffDist (reachableSetRaw f (W : Set F) (ptBallEnlarge x₀ δ) j)
            (A : Set E))
        Filter.atTop (𝓝 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat N]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rate
      (fun _ ↦ Metric.directedHausdorffDist_nonneg) fun k ↦ ?_
    simpa only [Nat.add_comm k N] using hball_rate k
  refine ⟨δ, hδ_pos, hball_safe, hball_bdd, hball_tendsto, ?_⟩
  intro x hx
  rw [mem_safeRobustDOUA]
  have hsub_pt : ({x} : Set E) ⊆ ptBallEnlarge x₀ δ := Set.singleton_subset_iff.mpr hx
  refine ⟨fun k ↦ (reachableSetRaw_mono f (W : Set F) hsub_pt k).trans (hball_safe k), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hball_tendsto
    (fun _ ↦ Metric.directedHausdorffDist_nonneg) fun k ↦ ?_
  exact Metric.directedHausdorffDist_mono_left (hball_bdd k)
    (reachableSetRaw_mono f (W : Set F) hsub_pt k)

/-- The safe robust domain of uniform attraction `safeRobustDOUA f W Xcal A` is open in `E`. -/
theorem isOpen_safeRobustDOUA {f : E × F → E} (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) {Xcal : Set E} (hXopen : IsOpen Xcal)
    {A : TopologicalSpace.NonemptyCompacts E} (hAX : A ∈ compactSubsets Xcal) {p : ℝ}
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p) :
    IsOpen (safeRobustDOUA f (W : Set F) Xcal (A : Set E)) := by
  rw [Metric.isOpen_iff]
  intro x₀ hx₀
  obtain ⟨δ, hδ_pos, _, _, _, hsub⟩ :=
    exists_ptBallEnlarge_margin_of_mem_safeRobustDOUA hf W hXopen hAX hstab hx₀
  refine ⟨δ, hδ_pos, ?_⟩
  rw [ptBallEnlarge_eq_closedBall x₀ hδ_pos] at hsub
  exact Metric.ball_subset_closedBall.trans hsub

/-- For every `x ∈ safeRobustDOUA f W Xcal A`, there exists a positive margin `δ > 0` such that
`reachableSetRaw f W (ptBallEnlarge x δ) k ⊆ Xcal` for all `k : ℕ` and
`Metric.directedHausdorffDist (reachableSetRaw f W (ptBallEnlarge x δ) k) A → 0` as `k → ∞`. -/
theorem exists_ptBallEnlarge_reachableSetRaw_of_mem_safeRobustDOUA {f : E × F → E}
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) {Xcal : Set E}
    (hXopen : IsOpen Xcal) {A : TopologicalSpace.NonemptyCompacts E}
    (hAX : A ∈ compactSubsets Xcal) {p : ℝ}
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p) {x : E}
    (hx : x ∈ safeRobustDOUA f (W : Set F) Xcal (A : Set E)) :
    ∃ δ > 0,
      (∀ k : ℕ, reachableSetRaw f (W : Set F) (ptBallEnlarge x δ) k ⊆ Xcal) ∧
      Filter.Tendsto
        (fun k : ℕ ↦
          Metric.directedHausdorffDist (reachableSetRaw f (W : Set F) (ptBallEnlarge x δ) k)
            (A : Set E))
        Filter.atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hsafe, _, htend, _⟩ :=
    exists_ptBallEnlarge_margin_of_mem_safeRobustDOUA hf W hXopen hAX hstab hx
  exact ⟨δ, hδ_pos, hsafe, htend⟩

/-- For any nonempty compact subset `X ∈ compactSubsets (safeRobustDOUA f W Xcal A)`, all raw
reachable sets `reachableSetRaw f W X k` remain in `Xcal` and converge to `A` in directed
Hausdorff distance as `k → ∞`. -/
theorem reachableSetRaw_subset_and_tendsto_of_mem_compactSubsets_safeRobustDOUA {f : E × F → E}
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) {Xcal : Set E}
    (hXopen : IsOpen Xcal) {A : TopologicalSpace.NonemptyCompacts E}
    (hAX : A ∈ compactSubsets Xcal) {p : ℝ}
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) :
    (∀ k : ℕ, reachableSetRaw f (W : Set F) (X : Set E) k ⊆ Xcal) ∧
      Filter.Tendsto
        (fun k : ℕ ↦
          Metric.directedHausdorffDist (reachableSetRaw f (W : Set F) (X : Set E) k) (A : Set E))
        Filter.atTop (𝓝 0) := by
  rw [mem_compactSubsets] at hX
  have hloc : ∀ x : ↥(X : Set E), ∃ δ > 0,
      (∀ k : ℕ, reachableSetRaw f (W : Set F) (ptBallEnlarge x.1 δ) k ⊆ Xcal) ∧
      (∀ k : ℕ, Bornology.IsBounded (reachableSetRaw f (W : Set F) (ptBallEnlarge x.1 δ) k)) ∧
      Filter.Tendsto
        (fun k : ℕ ↦
          Metric.directedHausdorffDist (reachableSetRaw f (W : Set F) (ptBallEnlarge x.1 δ) k)
            (A : Set E))
        Filter.atTop (𝓝 0) := by
    intro x
    obtain ⟨δ, hδ, hsafe, hbdd, htend, _⟩ :=
      exists_ptBallEnlarge_margin_of_mem_safeRobustDOUA hf W hXopen hAX hstab (hX x.2)
    exact ⟨δ, hδ, hsafe, hbdd, htend⟩
  choose δ hδ_pos hsafe hbdd htend using hloc
  obtain ⟨s, hs⟩ := X.isCompact.elim_finite_subcover
    (fun x : ↥(X : Set E) ↦ Metric.ball x.1 (δ x))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ_pos ⟨x, hx⟩)⟩)
  have hX_sub : (X : Set E) ⊆ ⋃ x ∈ s, ptBallEnlarge x.1 (δ x) := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (hs hy)
    refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    rw [ptBallEnlarge_eq_closedBall x.1 (hδ_pos x)]
    exact Metric.ball_subset_closedBall hyx
  refine ⟨fun k ↦ ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, π, hπ, rfl⟩ := mem_reachableSetRaw.mp hy
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (hX_sub hz)
    exact hsafe x k (mem_reachableSetRaw.mpr ⟨z, hzx, π, hπ, rfl⟩)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hev : ∀ x ∈ s, ∀ᶠ k : ℕ in Filter.atTop,
        Metric.directedHausdorffDist (reachableSetRaw f (W : Set F) (ptBallEnlarge x.1 (δ x)) k)
          (A : Set E) ≤ ε / 2 :=
      fun x _ ↦ (htend x).eventually (ge_mem_nhds (half_pos hε))
    have hev_all : ∀ᶠ k : ℕ in Filter.atTop, ∀ x ∈ s,
        Metric.directedHausdorffDist (reachableSetRaw f (W : Set F) (ptBallEnlarge x.1 (δ x)) k)
          (A : Set E) ≤ ε / 2 :=
      (Filter.eventually_all_finset s).mpr hev
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev_all
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.directedHausdorffDist_nonneg]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    refine directedHausdorffDist_le_of_forall_infDist_le (half_pos hε).le ?_
    intro y hy
    obtain ⟨z, hz, π, hπ, rfl⟩ := mem_reachableSetRaw.mp hy
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (hX_sub hz)
    have hy_mem :
        trajectory f z π k ∈ reachableSetRaw f (W : Set F) (ptBallEnlarge x.1 (δ x)) k :=
      mem_reachableSetRaw.mpr ⟨z, hzx, π, hπ, rfl⟩
    exact (infDist_le_directedHausdorffDist_of_isBounded (hbdd x k) hy_mem).trans (hK k hk x hx)

/-- For any nonempty compact subset `X ∈ compactSubsets (safeRobustDOUA f W Xcal A)`, all compact
reachable sets `reachableSet f hf W X k` belong to `compactSubsets Xcal` and converge to `A` in
directed Hausdorff distance as `k → ∞`. -/
theorem reachableSet_subset_and_tendsto_of_mem_compactSubsets_safeRobustDOUA {f : E × F → E}
    (hf : Continuous f) (W : TopologicalSpace.NonemptyCompacts F) {Xcal : Set E}
    (hXopen : IsOpen Xcal) {A : TopologicalSpace.NonemptyCompacts E}
    (hAX : A ∈ compactSubsets Xcal) {p : ℝ}
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) :
    (∀ k : ℕ, reachableSet f hf W X k ∈ compactSubsets Xcal) ∧
      Filter.Tendsto
        (fun k : ℕ ↦
          Metric.directedHausdorffDist (reachableSet f hf W X k : Set E) (A : Set E))
        Filter.atTop (𝓝 0) := by
  simpa only [mem_compactSubsets, coe_reachableSet] using
    reachableSetRaw_subset_and_tendsto_of_mem_compactSubsets_safeRobustDOUA
      hf W hXopen hAX hstab hX

/-- Invariance of `compactSubsets (safeRobustDOUA f W Xcal A)` under the one-step set map
`setMap f hf W`. -/
theorem setMap_mem_compactSubsets_safeRobustDOUA {f : E × F → E} (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) {Xcal : Set E} (hXopen : IsOpen Xcal)
    {A : TopologicalSpace.NonemptyCompacts E} (hAX : A ∈ compactSubsets Xcal) {p : ℝ}
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) :
    setMap f hf W X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)) := by
  obtain ⟨hsafe, htend⟩ :=
    reachableSet_subset_and_tendsto_of_mem_compactSubsets_safeRobustDOUA
      hf W hXopen hAX hstab hX
  rw [mem_compactSubsets]
  intro y hy
  rw [mem_safeRobustDOUA]
  have hsub :
      ∀ k : ℕ,
        reachableSetRaw f (W : Set F) {y} k ⊆ (reachableSet f hf W X (k + 1) : Set E) := by
    intro k
    rw [reachableSet_succ', coe_reachableSet]
    exact reachableSetRaw_mono f (W : Set F) (Set.singleton_subset_iff.mpr hy) k
  refine ⟨fun k ↦ (hsub k).trans (mem_compactSubsets.mp (hsafe (k + 1))), ?_⟩
  have htend1 :
      Filter.Tendsto
        (fun k : ℕ ↦
          Metric.directedHausdorffDist (reachableSet f hf W X (k + 1) : Set E) (A : Set E))
        Filter.atTop (𝓝 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr htend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend1
    (fun _ ↦ Metric.directedHausdorffDist_nonneg) fun k ↦ ?_
  exact Metric.directedHausdorffDist_mono_left (reachableSet f hf W X (k + 1)).isCompact.isBounded
    (hsub k)

/-- Invariance of `compactSubsets (safeRobustDOUA f W Xcal A)` under `reachableSet f hf W · k`
for all `k : ℕ`. -/
theorem reachableSet_mem_compactSubsets_safeRobustDOUA {f : E × F → E} (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) {Xcal : Set E} (hXopen : IsOpen Xcal)
    {A : TopologicalSpace.NonemptyCompacts E} (hAX : A ∈ compactSubsets Xcal) {p : ℝ}
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    {X : TopologicalSpace.NonemptyCompacts E}
    (hX : X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) (k : ℕ) :
    reachableSet f hf W X k ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E)) := by
  induction k with
  | zero => simpa only [reachableSet_zero] using hX
  | succ k ih =>
    rw [reachableSet_succ]
    exact setMap_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab ih

/-- Lower (existential) preimage
$\hat{F}^-(V) = \{x \in \mathcal{X} : f(x, W) \cap V \neq \emptyset\}$
of a set `V` under the multifunction `x ↦ f(x, W)` restricted to `Xcal`. -/
def preimageExists {E F : Type*} (f : E × F → E) (W : Set F) (Xcal : Set E) (V : Set E) : Set E :=
  {x ∈ Xcal | ((fun w ↦ f (x, w)) '' W ∩ V).Nonempty}

theorem preimageExists_def {E F : Type*} (f : E × F → E) (W : Set F) (Xcal : Set E) (V : Set E) :
    preimageExists f W Xcal V = {x ∈ Xcal | ((fun w ↦ f (x, w)) '' W ∩ V).Nonempty} := by
  exact rfl

@[simp, grind =]
theorem mem_preimageExists {E F : Type*} {f : E × F → E} {W : Set F} {Xcal V : Set E} {x : E} :
    x ∈ preimageExists f W Xcal V ↔ x ∈ Xcal ∧ ∃ w ∈ W, f (x, w) ∈ V := by
  simp only [preimageExists, Set.mem_sep_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_image]
  constructor
  · rintro ⟨hx, _, ⟨w, hw, rfl⟩, hV⟩
    exact ⟨hx, w, hw, hV⟩
  · rintro ⟨hx, w, hw, hV⟩
    exact ⟨hx, f (x, w), ⟨w, hw, rfl⟩, hV⟩

/-- Upper (universal) preimage $\hat{F}^+(V) = \{x \in \mathcal{X} : f(x, W) \subseteq V\}$ of a
set `V` under the multifunction `x ↦ f(x, W)` restricted to `Xcal`. -/
def preimageForall {E F : Type*} (f : E × F → E) (W : Set F) (Xcal : Set E) (V : Set E) : Set E :=
  {x ∈ Xcal | (fun w ↦ f (x, w)) '' W ⊆ V}

theorem preimageForall_def {E F : Type*} (f : E × F → E) (W : Set F) (Xcal : Set E) (V : Set E) :
    preimageForall f W Xcal V = {x ∈ Xcal | (fun w ↦ f (x, w)) '' W ⊆ V} := by
  exact rfl

@[simp, grind =]
theorem mem_preimageForall {E F : Type*} {f : E × F → E} {W : Set F} {Xcal V : Set E} {x : E} :
    x ∈ preimageForall f W Xcal V ↔ x ∈ Xcal ∧ ∀ w ∈ W, f (x, w) ∈ V := by
  simp only [preimageForall, Set.mem_sep_iff, Set.image_subset_iff]
  rfl

/-- A set `B` is viable within `Xcal` under the multifunction `x ↦ f(x, W)` if
`B ⊆ preimageExists f W Xcal B`. -/
def IsViableSet {E F : Type*} (f : E × F → E) (W : Set F) (Xcal : Set E) (B : Set E) : Prop :=
  B ⊆ preimageExists f W Xcal B

theorem isViableSet_def {E F : Type*} (f : E × F → E) (W : Set F) (Xcal : Set E) (B : Set E) :
    IsViableSet f W Xcal B ↔ B ⊆ preimageExists f W Xcal B := by
  exact Iff.rfl

/-- From every initial state `x ∈ B` of a viable set `B`, there exists an admissible disturbance
sequence `π` such that `trajectory f x π k ∈ B` for all `k : ℕ`. -/
theorem IsViableSet.exists_trajectory {E F : Type*} {f : E × F → E} {W : Set F} {Xcal B : Set E}
    (hB : IsViableSet f W Xcal B) {x : E} (hx : x ∈ B) :
    ∃ π : ℕ → F, IsAdmissibleDisturbance W π ∧ ∀ k : ℕ, trajectory f x π k ∈ B := by
  rw [isViableSet_def] at hB
  have hstep : ∀ z : ↥B, ∃ w ∈ W, f (z.1, w) ∈ B := fun z ↦
    (mem_preimageExists.mp (hB z.2)).2
  choose w hw hfw using hstep
  let next : ↥B → ↥B := fun z ↦ ⟨f (z.1, w z), hfw z⟩
  let z₀ : ↥B := ⟨x, hx⟩
  let π : ℕ → F := fun k ↦ w (next^[k] z₀)
  have htraj : ∀ k : ℕ, trajectory f x π k = (next^[k] z₀).1 := by
    intro k
    induction k with
    | zero => simp [z₀]
    | succ k ih =>
      rw [trajectory_succ, ih, Function.iterate_succ_apply']
  refine ⟨π, (isAdmissibleDisturbance_def W π).mpr (fun k ↦ hw (next^[k] z₀)), fun k ↦ ?_⟩
  rw [htraj k]
  exact (next^[k] z₀).2

/-- A subset `B ⊆ Xcal` is viable if and only if from every `x ∈ B` there exists an admissible
disturbance sequence `π` keeping the trajectory `trajectory f x π` inside `B` for all time. -/
theorem isViableSet_iff_exists_trajectory {E F : Type*} {f : E × F → E} {W : Set F}
    {Xcal B : Set E} (hBX : B ⊆ Xcal) :
    IsViableSet f W Xcal B ↔
      ∀ x ∈ B, ∃ π : ℕ → F, IsAdmissibleDisturbance W π ∧ ∀ k : ℕ, trajectory f x π k ∈ B := by
  constructor
  · exact fun hB x hx ↦ hB.exists_trajectory hx
  · intro hex
    rw [isViableSet_def]
    intro x hx
    rw [mem_preimageExists]
    obtain ⟨π, hπ, hmem⟩ := hex x hx
    have h1 : f (x, π 0) ∈ B := by
      simpa only [trajectory_succ, trajectory_zero] using hmem 1
    exact ⟨hBX hx, π 0, (isAdmissibleDisturbance_def W π).mp hπ 0, h1⟩

/-- Exact equivalence $\mathcal{D}_{\mathcal{A}}^{\mathcal{X}} =
\tilde{\mathcal{D}}_{\mathcal{A}}^{\mathcal{X}}$ between the safe robust domain of attraction and
the safe robust domain of uniform attraction. -/
theorem safeRobustDOA_eq_safeRobustDOUA {f : E × F → E} (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) {Xcal : Set E} (hXopen : IsOpen Xcal)
    {A : TopologicalSpace.NonemptyCompacts E}
    (hA : IsRobustInvariantSet f (W : Set F) Xcal A) {p : ℝ}
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p) :
    safeRobustDOA f (W : Set F) Xcal (A : Set E) =
      safeRobustDOUA f (W : Set F) Xcal (A : Set E) := by
  refine Set.Subset.antisymm ?_ (safeRobustDOUA_subset_safeRobustDOA hf W)
  let DOA : Set E := safeRobustDOA f (W : Set F) Xcal (A : Set E)
  let DOUA : Set E := safeRobustDOUA f (W : Set F) Xcal (A : Set E)
  let Ω : Set E := DOA \ DOUA
  have hviable : IsViableSet f (W : Set F) Xcal Ω := by
    rw [isViableSet_def]
    intro x ⟨hx_doa, hx_not_doua⟩
    have hx_safe : x ∈ Xcal := safeRobustDOA_subset_safeSet W.nonempty hx_doa
    rw [mem_preimageExists]
    refine ⟨hx_safe, ?_⟩
    by_contra! hnot
    have hF_sub : setMap f hf W (singletonCompact x) ∈ compactSubsets DOUA := by
      rw [mem_compactSubsets]
      rintro y hy
      rw [mem_setMap, coe_singletonCompact] at hy
      obtain ⟨z, hz, w, hw, rfl⟩ := hy
      rw [Set.mem_singleton_iff] at hz
      subst hz
      have hdoa : f (z, w) ∈ DOA := mapsTo_safeRobustDOA hx_doa hw
      by_contra hnot_doua
      exact hnot w hw ⟨hdoa, hnot_doua⟩
    obtain ⟨hsafe_F, htend_F⟩ :=
      reachableSetRaw_subset_and_tendsto_of_mem_compactSubsets_safeRobustDOUA
        hf W hXopen hA.mem_compactSubsets hstab hF_sub
    have hstep_eq : ∀ k : ℕ,
        reachableSetRaw f (W : Set F) (setMap f hf W (singletonCompact x) : Set E) k =
          reachableSetRaw f (W : Set F) {x} (k + 1) := by
      intro k
      rw [coe_setMap, coe_singletonCompact, ← reachableSetRaw_succ' f W.nonempty {x} k]
    have hx_doua : x ∈ DOUA := by
      rw [mem_safeRobustDOUA]
      refine ⟨fun k ↦ ?_, ?_⟩
      · cases k with
        | zero =>
          rw [reachableSetRaw_zero W.nonempty]
          exact Set.singleton_subset_iff.mpr hx_safe
        | succ k =>
          rw [← hstep_eq k]
          exact hsafe_F k
      · rw [← Filter.tendsto_add_atTop_iff_nat 1]
        simpa only [hstep_eq] using htend_F
    exact hx_not_doua hx_doua
  have hA_doua : A ∈ compactSubsets DOUA :=
    mem_compactSubsets.mpr (subset_safeRobustDOUA_of_isRobustInvariantSet hA)
  have hDOUA_open : IsOpen DOUA :=
    isOpen_safeRobustDOUA hf W hXopen hA.mem_compactSubsets hstab
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := exists_ballEnlarge_subset_open hDOUA_open hA_doua
  have hΩ_dist : ∀ y ∈ Ω, δ < Metric.infDist y (A : Set E) := by
    intro y ⟨_, hy_not_doua⟩
    by_contra! hle
    obtain ⟨a, ha, hya⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty y
    have hy_ball : y ∈ ballEnlarge (A : Set E) δ :=
      (mem_ballEnlarge_iff hδ_pos).mpr ⟨a, ha, hya ▸ hle⟩
    exact hy_not_doua (hδ_sub hy_ball)
  intro x hx_doa
  by_contra hx_not_doua
  have hx_Ω : x ∈ Ω := ⟨hx_doa, hx_not_doua⟩
  obtain ⟨π, hπ, htraj_Ω⟩ := hviable.exists_trajectory hx_Ω
  have htend_zero :
      Filter.Tendsto (fun k : ℕ ↦ Metric.infDist (trajectory f x π k) (A : Set E))
        Filter.atTop (𝓝 0) :=
    (mem_safeRobustDOA.mp hx_doa π hπ).2
  have hev_lt :
      ∀ᶠ k : ℕ in Filter.atTop, Metric.infDist (trajectory f x π k) (A : Set E) < δ :=
    htend_zero.eventually (gt_mem_nhds hδ_pos)
  obtain ⟨k, hk⟩ := hev_lt.exists
  exact (hΩ_dist (trajectory f x π k) (htraj_Ω k)).not_gt hk

/-- Under uniform local $\ell_p$ stability, the safe robust domain of attraction
`safeRobustDOA f W Xcal A` is open in `E`. -/
theorem isOpen_safeRobustDOA {f : E × F → E} (hf : Continuous f)
    (W : TopologicalSpace.NonemptyCompacts F) {Xcal : Set E} (hXopen : IsOpen Xcal)
    {A : TopologicalSpace.NonemptyCompacts E}
    (hA : IsRobustInvariantSet f (W : Set F) Xcal A) {p : ℝ}
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p) :
    IsOpen (safeRobustDOA f (W : Set F) Xcal (A : Set E)) := by
  rw [safeRobustDOA_eq_safeRobustDOUA hf W hXopen hA hstab]
  exact isOpen_safeRobustDOUA hf W hXopen hA.mem_compactSubsets hstab

end DOUAPropertiesAndEquivalence

/-! ### Sublevel Sets, Verification Shells, and Initial Sublevel ROA Predicate -/

section SublevelSetsAndInitialROA

/-- Verification-domain sublevel set `{x ∈ Xv | ν x ≤ c}`. -/
def verifSublevelSet {E : Type*} (Xv : Set E) (ν : E → ℝ) (c : ℝ) : Set E :=
  {x ∈ Xv | ν x ≤ c}

theorem verifSublevelSet_def {E : Type*} (Xv : Set E) (ν : E → ℝ) (c : ℝ) :
    verifSublevelSet Xv ν c = {x ∈ Xv | ν x ≤ c} := by
  exact rfl

@[simp, grind =]
theorem mem_verifSublevelSet {E : Type*} {Xv : Set E} {ν : E → ℝ} {c : ℝ} {x : E} :
    x ∈ verifSublevelSet Xv ν c ↔ x ∈ Xv ∧ ν x ≤ c := by
  exact Iff.rfl

theorem verifSublevelSet_eq_inter {E : Type*} (Xv : Set E) (ν : E → ℝ) (c : ℝ) :
    verifSublevelSet Xv ν c = Xv ∩ ProbabilityTheory.sublevelSet ν c := by
  ext x
  simp [ProbabilityTheory.mem_sublevelSet_iff]

theorem verifSublevelSet_subset_verif {E : Type*} (Xv : Set E) (ν : E → ℝ) (c : ℝ) :
    verifSublevelSet Xv ν c ⊆ Xv := by
  intro _ hx
  exact (mem_verifSublevelSet.mp hx).1

theorem verifSublevelSet_subset_sublevelSet {E : Type*} (Xv : Set E) (ν : E → ℝ) (c : ℝ) :
    verifSublevelSet Xv ν c ⊆ ProbabilityTheory.sublevelSet ν c := by
  intro _ hx
  exact ProbabilityTheory.mem_sublevelSet_iff.mpr (mem_verifSublevelSet.mp hx).2

theorem verifSublevelSet_mono {E : Type*} (Xv : Set E) (ν : E → ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    verifSublevelSet Xv ν c₁ ⊆ verifSublevelSet Xv ν c₂ := by
  intro _ hx
  obtain ⟨hxXv, hxc₁⟩ := mem_verifSublevelSet.mp hx
  exact mem_verifSublevelSet.mpr ⟨hxXv, hxc₁.trans hc⟩

/-- Verification shell set `{x ∈ Xv | c₁ < ν x ∧ ν x ≤ c₂}`. -/
def verifShellSet {E : Type*} (Xv : Set E) (ν : E → ℝ) (c₁ c₂ : ℝ) : Set E :=
  {x ∈ Xv | c₁ < ν x ∧ ν x ≤ c₂}

theorem verifShellSet_def {E : Type*} (Xv : Set E) (ν : E → ℝ) (c₁ c₂ : ℝ) :
    verifShellSet Xv ν c₁ c₂ = {x ∈ Xv | c₁ < ν x ∧ ν x ≤ c₂} := by
  exact rfl

@[simp, grind =]
theorem mem_verifShellSet {E : Type*} {Xv : Set E} {ν : E → ℝ} {c₁ c₂ : ℝ} {x : E} :
    x ∈ verifShellSet Xv ν c₁ c₂ ↔ x ∈ Xv ∧ c₁ < ν x ∧ ν x ≤ c₂ := by
  exact Iff.rfl

/-- Decomposition `verifSublevelSet Xv ν c₁ ∪ verifShellSet Xv ν c₁ c₂ = verifSublevelSet Xv ν c₂`
when `c₁ ≤ c₂`. -/
theorem verifSublevelSet_union_verifShellSet {E : Type*} (Xv : Set E) (ν : E → ℝ) {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) :
    verifSublevelSet Xv ν c₁ ∪ verifShellSet Xv ν c₁ c₂ = verifSublevelSet Xv ν c₂ := by
  ext x
  simp only [Set.mem_union, mem_verifSublevelSet, mem_verifShellSet]
  constructor
  · rintro (⟨hx, hle⟩ | ⟨hx, _, hle⟩)
    · exact ⟨hx, hle.trans hc⟩
    · exact ⟨hx, hle⟩
  · rintro ⟨hx, hle⟩
    rcases le_or_gt (ν x) c₁ with hle₁ | hgt₁
    · exact Or.inl ⟨hx, hle₁⟩
    · exact Or.inr ⟨hx, hgt₁, hle⟩

/-- Standing initial safe robust ROA assumption: the sublevel set
$\mathbb{E}_{c_1} = \{x : \nu(x) \le c_1\}$ is contained in $\mathcal{X} \cap \mathbb{X}_v$ and is
a safe robust ROA to `A` within `Xcal`. -/
def IsInitialSublevelROA {E F : Type*} [PseudoMetricSpace E] (f : E × F → E) (W : Set F)
    (Xcal Xv A : Set E) (ν : E → ℝ) (c₁ : ℝ) : Prop :=
  ProbabilityTheory.sublevelSet ν c₁ ⊆ Xcal ∩ Xv ∧
    IsSafeRobustROA f W Xcal A (ProbabilityTheory.sublevelSet ν c₁)

theorem isInitialSublevelROA_def {E F : Type*} [PseudoMetricSpace E] (f : E × F → E) (W : Set F)
    (Xcal Xv A : Set E) (ν : E → ℝ) (c₁ : ℝ) :
    IsInitialSublevelROA f W Xcal Xv A ν c₁ ↔
      ProbabilityTheory.sublevelSet ν c₁ ⊆ Xcal ∩ Xv ∧
        IsSafeRobustROA f W Xcal A (ProbabilityTheory.sublevelSet ν c₁) := by
  exact Iff.rfl

namespace IsInitialSublevelROA

variable {E F : Type*} [PseudoMetricSpace E] {f : E × F → E} {W : Set F} {Xcal Xv A : Set E}
  {ν : E → ℝ} {c₁ : ℝ}

theorem subset_safe_inter_verif (h : IsInitialSublevelROA f W Xcal Xv A ν c₁) :
    ProbabilityTheory.sublevelSet ν c₁ ⊆ Xcal ∩ Xv := by
  exact h.1

theorem isSafeRobustROA (h : IsInitialSublevelROA f W Xcal Xv A ν c₁) :
    IsSafeRobustROA f W Xcal A (ProbabilityTheory.sublevelSet ν c₁) := by
  exact h.2

theorem subset_safeSet (h : IsInitialSublevelROA f W Xcal Xv A ν c₁) :
    ProbabilityTheory.sublevelSet ν c₁ ⊆ Xcal := by
  exact fun _ hx ↦ (h.subset_safe_inter_verif hx).1

theorem subset_verif (h : IsInitialSublevelROA f W Xcal Xv A ν c₁) :
    ProbabilityTheory.sublevelSet ν c₁ ⊆ Xv := by
  exact fun _ hx ↦ (h.subset_safe_inter_verif hx).2

/-- Because `ProbabilityTheory.sublevelSet ν c₁ ⊆ Xv`,
`ProbabilityTheory.sublevelSet ν c₁ = verifSublevelSet Xv ν c₁`. -/
theorem sublevelSet_eq_verifSublevelSet (h : IsInitialSublevelROA f W Xcal Xv A ν c₁) :
    ProbabilityTheory.sublevelSet ν c₁ = verifSublevelSet Xv ν c₁ := by
  ext x
  simp only [ProbabilityTheory.mem_sublevelSet_iff, mem_verifSublevelSet]
  exact ⟨fun hx ↦ ⟨h.subset_verif (ProbabilityTheory.mem_sublevelSet_iff.mpr hx), hx⟩,
    fun hx ↦ hx.2⟩

theorem subset_safeRobustDOA (h : IsInitialSublevelROA f W Xcal Xv A ν c₁) :
    ProbabilityTheory.sublevelSet ν c₁ ⊆ safeRobustDOA f W Xcal A := by
  exact (isSafeRobustROA_def f W Xcal A (ProbabilityTheory.sublevelSet ν c₁)).mp
    h.isSafeRobustROA |>.1

theorem target_subset (h : IsInitialSublevelROA f W Xcal Xv A ν c₁) :
    A ⊆ ProbabilityTheory.sublevelSet ν c₁ := by
  exact (isSafeRobustROA_def f W Xcal A (ProbabilityTheory.sublevelSet ν c₁)).mp
    h.isSafeRobustROA |>.2.1

theorem mapsTo (h : IsInitialSublevelROA f W Xcal Xv A ν c₁) {x : E}
    (hx : x ∈ ProbabilityTheory.sublevelSet ν c₁) {w : F} (hw : w ∈ W) :
    f (x, w) ∈ ProbabilityTheory.sublevelSet ν c₁ := by
  exact (isSafeRobustROA_def f W Xcal A (ProbabilityTheory.sublevelSet ν c₁)).mp
    h.isSafeRobustROA |>.2.2 x hx w hw

end IsInitialSublevelROA

end SublevelSetsAndInitialROA

end Papers.arxiv_2603_03082

end
