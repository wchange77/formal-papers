module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anika Singh, Aayush Dhaulakhandi, Varun
   Chopade, Likhith Malipati, David Martinez, Kevin Zhu, "Mitigating Forgetting in Continual
   Learning with Selective Gradient Projection", arXiv:2603.26671 (v1),
   https://arxiv.org/abs/2603.26671v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2603_26671.Interference

import Mathlib.Data.Finset.Card

/-!
# Selective Gradient Projection, Similarity Gating, and Monte Carlo Conservativeness

Formalization of Sections 3.1–3.3 and Appendix B.1–B.3 of Singh et al.,
"Mitigating Forgetting in Continual Learning with Selective Gradient Projection"
(`arXiv:2603.26671v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_26671.cosineSim`, `sampledMaxCosine`: Euclidean cosine alignment and
  sampled maximum cosine alignment over a finite subset `C` of buffered gradients, with
  Cauchy–Schwarz bounds in `[-1, 1]` and attainment on nonempty buffers.
* `Papers.arxiv_2603_26671.sfaoDirection`, `sfaoSgdStep`, `sfaoMomentumUpdate`,
  `sfaoMomentumParamStep`, `sfaoLayerDirection`, `sfaoLayerSgdStep`: single-layer and per-layer
  similarity-gated update rules, orthonormal-basis projector representation `I - Q Qᵀ`, and
  SGD/momentum parameter updates.
* `Papers.arxiv_2603_26671.sfaoDirection_empty_buffer`,
  `sfaoDirection_sgd_of_gt_neg_one`, `sfaoDirection_sgd`,
  `exists_sfaoDirection_sgd_ne_of_all_antiAligned`,
  `sfaoDirection_alwaysProject`, `sfaoDirection_alwaysProject_of_gt_neg_one`,
  `sfaoDirection_hardReject`: special-case recoveries
  (empty-buffer SGD, SGD at `lamAccept = -1`, always-project OGD, hard reject) together with
  the anti-aligned boundary counterexample at `s_t = -1`.
* `Papers.arxiv_2603_26671.interferenceRisk_sfaoDirection_project_eq_zero`,
  `interferenceRisk_sfaoDirection_discard_eq_zero`,
  `exists_sfaoDirection_accept_positive_interferenceRisk`,
  `interferenceRisk_sfaoDirection_accept_eq_zero_of_forall_pos`: interference-risk suppression
  in the project and discard regions, concrete `ℝ^2` counterexample showing positive sampled
  interference risk in the accept region, and repaired non-negative alignment guarantees.
* `Papers.arxiv_2603_26671.sampledMaxCosine_le_of_subset`, `mcExpectedMaxCosine`,
  `mcExpectedMaxCosine_le_full`, `mcExpectedMaxCosine_mono_card`, `mcSubsampleLeProb`,
  `mcProjectOrDiscardCount_anti`: deterministic subsampling conservativeness, downward bias of
  without-replacement Monte Carlo expectation, and monotone increase in projection/discard
  probability as subsample size `k` decreases.
* `Papers.arxiv_2603_26671.exists_sfao_joint_witness_fin2`,
  `exists_sfao_nontrivial_proj_witness_fin3`: concrete multi-regime witnesses in `ℝ^2` and `ℝ^3`.

## Source correspondence

* Section 3.1 (`acl_latex.tex:428-487`) & Appendix B.1 (`acl_latex.tex:1064-1081`):
  `cosineSim`, `sampledMaxCosine`, `sfaoDirection`, `sfaoSgdStep`, `sfaoMomentumUpdate`,
  `sfaoMomentumParamStep`, `orthComplProj_eq_one_sub_mul_transpose`, and special-case recoveries.
* Section 3.2 (`acl_latex.tex:488-494`): `mcExpectedMaxCosine`, `mcExpectedMaxCosine_le_full`,
  `mcExpectedMaxCosine_lt_full_of_exists_lt`, `mcExpectedMaxCosine_mono_card`.
* Section 3.3 (`acl_latex.tex:550-600`) & Figure 2 (`acl_latex.tex:1084-1091`):
  project/discard/accept interference-risk analysis, `mcSubsampleLeProb`, and
  `mcProjectOrDiscardCount_anti`.
* Appendix B.3 (`acl_latex.tex:1092-1109`): `sfaoLayerDirection`, `sfaoLayerSgdStep`,
  `sfaoLayerDirection_project_or_discard_safety`.

## Formalization Notes

* Section 3.1 (`acl_latex.tex:478`): on a nonempty buffer `B` with nonempty subsample `C`,
  `λ_accept = -1` (SGD recovery) requires `-1 < s_t`; when every sampled gradient is strictly
  anti-aligned with `g_t ≠ 0` so `s_t = -1`, strict inequality `-1 < s_t` fails and
  `λ_proj = λ_accept = -1` discards (`u_t = 0 ≠ g_t`); see
  `exists_sfaoDirection_sgd_ne_of_all_antiAligned` and `README.md#formalization-notes`.
* Section 3.3 (`acl_latex.tex:578-584`): `ŝ_t > λ_accept ≥ 0` bounds the *maximum* cosine
  alignment over `C`, not the minimum; while the maximizing element `g* ∈ C` satisfies
  `0 ≤ ⟪g*, g_t⟫_ℝ`, other elements of `C` can still have negative inner product with `g_t`,
  producing positive sampled interference risk
  (`exists_sfaoDirection_accept_positive_interferenceRisk`).
-/

public section

namespace Papers.arxiv_2603_26671

open scoped InnerProductSpace Matrix

/-! ### Cosine Similarity and Sampled Maximum Alignment (Section 3.1 & Appendix B.1) -/

section CosineAlignment

variable {d : ℕ}

/-- Cosine similarity `⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)` in `EuclideanSpace ℝ (Fin d)` (vanishing when
either vector is `0`). -/
noncomputable def cosineSim (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)

/-- Definitional expansion of `cosineSim`. -/
theorem cosineSim_def (u v : EuclideanSpace ℝ (Fin d)) :
    cosineSim u v = ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) := by rfl

@[simp, grind =]
theorem cosineSim_zero_left (v : EuclideanSpace ℝ (Fin d)) :
    cosineSim (0 : EuclideanSpace ℝ (Fin d)) v = 0 := by
  simp [cosineSim_def]

@[simp, grind =]
theorem cosineSim_zero_right (u : EuclideanSpace ℝ (Fin d)) :
    cosineSim u (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [cosineSim_def]

/-- Cosine similarity is symmetric. -/
theorem cosineSim_comm (u v : EuclideanSpace ℝ (Fin d)) :
    cosineSim u v = cosineSim v u := by
  rw [cosineSim_def, cosineSim_def, real_inner_comm, mul_comm]

/-- Self cosine similarity of a nonzero vector equals `1`. -/
theorem cosineSim_self {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    cosineSim u u = 1 := by
  have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  rw [cosineSim_def, real_inner_self_eq_norm_sq, sq, div_self (mul_ne_zero hnorm hnorm)]

/-- Negating the right argument negates cosine similarity. -/
theorem cosineSim_neg_right (u v : EuclideanSpace ℝ (Fin d)) :
    cosineSim u (-v) = -cosineSim u v := by
  rw [cosineSim_def, cosineSim_def, inner_neg_right, norm_neg, neg_div]

/-- Cosine similarity of a nonzero vector with its negation equals `-1`. -/
theorem cosineSim_neg_self {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    cosineSim u (-u) = -1 := by
  rw [cosineSim_neg_right, cosineSim_self hu]

/-- Cauchy–Schwarz bound `|cosineSim u v| ≤ 1`. -/
theorem abs_cosineSim_le_one (u v : EuclideanSpace ℝ (Fin d)) :
    |cosineSim u v| ≤ 1 := by
  by_cases hu : u = 0
  · subst hu
    simp
  · by_cases hv : v = 0
    · subst hv
      simp
    · have hpos : 0 < ‖u‖ * ‖v‖ :=
        mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
      rw [cosineSim_def, abs_div, abs_of_pos hpos, div_le_one hpos]
      exact abs_real_inner_le_norm u v

/-- Cosine similarity always lies in `[-1, 1]`. -/
theorem cosineSim_mem_Icc (u v : EuclideanSpace ℝ (Fin d)) :
    cosineSim u v ∈ Set.Icc (-1) 1 :=
  abs_le.mp (abs_cosineSim_le_one u v)

/-- Recovery of the inner product `⟪u, v⟫_ℝ = cosineSim u v * (‖u‖ * ‖v‖)` for nonzero vectors. -/
theorem inner_eq_cosineSim_mul_norms {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    ⟪u, v⟫_ℝ = cosineSim u v * (‖u‖ * ‖v‖) := by
  rw [cosineSim_def, div_mul_cancel₀ _
    (mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv))]

/-- Nonnegativity of cosine similarity is unconditionally equivalent to nonnegativity of the
inner product (including when either vector is `0`). -/
theorem cosineSim_nonneg_iff {u v : EuclideanSpace ℝ (Fin d)} :
    0 ≤ cosineSim u v ↔ 0 ≤ ⟪u, v⟫_ℝ := by
  constructor
  · intro h
    by_cases hu : u = 0
    · subst hu
      simp
    · by_cases hv : v = 0
      · subst hv
        simp
      · rw [inner_eq_cosineSim_mul_norms hu hv]
        exact mul_nonneg h (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  · intro h
    rw [cosineSim_def]
    exact div_nonneg h (mul_nonneg (norm_nonneg u) (norm_nonneg v))

/-- Sampled maximum cosine alignment `s_t = max_{g ∈ C} cosineSim g_t g` over a finite set `C`
of stored gradients, defaulting to `-1` when `C` is empty. -/
noncomputable def sampledMaxCosine (g_t : EuclideanSpace ℝ (Fin d))
    (C : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  if hC : C.Nonempty then C.sup' hC (fun g ↦ cosineSim g_t g) else -1

/-- Definitional expansion of `sampledMaxCosine`. -/
theorem sampledMaxCosine_def (g_t : EuclideanSpace ℝ (Fin d))
    (C : Finset (EuclideanSpace ℝ (Fin d))) :
    sampledMaxCosine g_t C =
      if hC : C.Nonempty then C.sup' hC (fun g ↦ cosineSim g_t g) else -1 := by rfl

@[simp, grind =]
theorem sampledMaxCosine_empty (g_t : EuclideanSpace ℝ (Fin d)) :
    sampledMaxCosine g_t ∅ = -1 := by
  simp [sampledMaxCosine_def]

/-- Explicit `Finset.sup'` expression for `sampledMaxCosine` on nonempty subsets. -/
theorem sampledMaxCosine_of_nonempty (g_t : EuclideanSpace ℝ (Fin d))
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC : C.Nonempty) :
    sampledMaxCosine g_t C = C.sup' hC (fun g ↦ cosineSim g_t g) := by
  rw [sampledMaxCosine_def]
  split_ifs
  rfl

@[simp, grind =]
theorem sampledMaxCosine_singleton (g_t g : EuclideanSpace ℝ (Fin d)) :
    sampledMaxCosine g_t {g} = cosineSim g_t g := by
  rw [sampledMaxCosine_of_nonempty g_t (Finset.singleton_nonempty g), Finset.sup'_singleton]

/-- Every element `g ∈ C` provides a lower bound on `sampledMaxCosine g_t C`. -/
theorem le_sampledMaxCosine_of_mem (g_t : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d)} {C : Finset (EuclideanSpace ℝ (Fin d))} (hg : g ∈ C) :
    cosineSim g_t g ≤ sampledMaxCosine g_t C := by
  rw [sampledMaxCosine_of_nonempty g_t ⟨g, hg⟩]
  exact Finset.le_sup' (fun g ↦ cosineSim g_t g) hg

/-- Upper-bound characterization of `sampledMaxCosine` on nonempty subsets. -/
theorem sampledMaxCosine_le_iff (g_t : EuclideanSpace ℝ (Fin d))
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC : C.Nonempty) (r : ℝ) :
    sampledMaxCosine g_t C ≤ r ↔ ∀ g ∈ C, cosineSim g_t g ≤ r := by
  rw [sampledMaxCosine_of_nonempty g_t hC, Finset.sup'_le_iff]

/-- `sampledMaxCosine g_t C` always lies in `[-1, 1]`. -/
theorem sampledMaxCosine_mem_Icc (g_t : EuclideanSpace ℝ (Fin d))
    (C : Finset (EuclideanSpace ℝ (Fin d))) :
    sampledMaxCosine g_t C ∈ Set.Icc (-1) 1 := by
  by_cases hC : C.Nonempty
  · rw [sampledMaxCosine_of_nonempty g_t hC]
    obtain ⟨g₀, hg₀⟩ := hC
    refine ⟨le_trans (cosineSim_mem_Icc g_t g₀).1
      (Finset.le_sup' (fun g ↦ cosineSim g_t g) hg₀), ?_⟩
    exact Finset.sup'_le ⟨g₀, hg₀⟩ _ fun g _ ↦ (cosineSim_mem_Icc g_t g).2
  · simp [sampledMaxCosine_def, hC]

/-- On any nonempty subset `C`, `sampledMaxCosine g_t C` is attained at some `gStar ∈ C`. -/
theorem exists_eq_sampledMaxCosine (g_t : EuclideanSpace ℝ (Fin d))
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC : C.Nonempty) :
    ∃ gStar ∈ C, cosineSim g_t gStar = sampledMaxCosine g_t C := by
  rw [sampledMaxCosine_of_nonempty g_t hC]
  obtain ⟨gStar, hgStar, heq⟩ := Finset.exists_mem_eq_sup' hC (fun g ↦ cosineSim g_t g)
  exact ⟨gStar, hgStar, heq.symm⟩

end CosineAlignment

/-! ### SFAO Similarity-Gated Update, Orthonormal Projector, & Optimizer Steps
(Section 3.1 & Appendix B.1, B.3) -/

section GatedUpdate

variable {d : ℕ}

/-- SFAO similarity-gated direction `u_t` (`acl_latex.tex:460-468`, `478`, and Algorithm 1):
returns `g_t` unconditionally when the buffer `B` is empty (recovering SGD); when `B` is
nonempty, accepts `g_t` if `lamAccept < s_t`, projects `g_t` onto `(span B)ᗮ` if
`lamProj < s_t ≤ lamAccept`, and discards (`0`) otherwise. -/
noncomputable def sfaoDirection (B C : Finset (EuclideanSpace ℝ (Fin d)))
    (lamProj lamAccept : ℝ) (g_t : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if B.Nonempty then
    let s := sampledMaxCosine g_t C
    if lamAccept < s then g_t
    else if lamProj < s then
      orthComplProj (Submodule.span ℝ (B : Set (EuclideanSpace ℝ (Fin d)))) g_t
    else 0
  else g_t

/-- Definitional expansion of `sfaoDirection`. -/
theorem sfaoDirection_def (B C : Finset (EuclideanSpace ℝ (Fin d)))
    (lamProj lamAccept : ℝ) (g_t : EuclideanSpace ℝ (Fin d)) :
    sfaoDirection B C lamProj lamAccept g_t =
      if B.Nonempty then
        if lamAccept < sampledMaxCosine g_t C then g_t
        else if lamProj < sampledMaxCosine g_t C then
          orthComplProj (Submodule.span ℝ (B : Set (EuclideanSpace ℝ (Fin d)))) g_t
        else 0
      else g_t := by rfl

/-- When the buffer `B` is empty (`acl_latex.tex:478`), `sfaoDirection` unconditionally recovers
the unprojected SGD direction `g_t`. -/
@[simp, grind =]
theorem sfaoDirection_empty_buffer (C : Finset (EuclideanSpace ℝ (Fin d)))
    (lamProj lamAccept : ℝ) (g_t : EuclideanSpace ℝ (Fin d)) :
    sfaoDirection ∅ C lamProj lamAccept g_t = g_t := by
  simp [sfaoDirection_def]

/-- In the accept region `lamAccept < sampledMaxCosine g_t C`, `sfaoDirection` returns `g_t`. -/
theorem sfaoDirection_of_accept {B C : Finset (EuclideanSpace ℝ (Fin d))}
    {lamProj lamAccept : ℝ} {g_t : EuclideanSpace ℝ (Fin d)}
    (hacc : lamAccept < sampledMaxCosine g_t C) :
    sfaoDirection B C lamProj lamAccept g_t = g_t := by
  rw [sfaoDirection_def]
  by_cases hB : B.Nonempty <;> simp [hB, hacc]

/-- In the project region `lamProj < sampledMaxCosine g_t C ≤ lamAccept`, `sfaoDirection`
returns the orthogonal complement projection `(I - P_S) g_t` with `S = span B`. -/
theorem sfaoDirection_of_project {B C : Finset (EuclideanSpace ℝ (Fin d))}
    {lamProj lamAccept : ℝ} {g_t : EuclideanSpace ℝ (Fin d)}
    (hproj : lamProj < sampledMaxCosine g_t C)
    (hacc : sampledMaxCosine g_t C ≤ lamAccept) :
    sfaoDirection B C lamProj lamAccept g_t =
      orthComplProj (Submodule.span ℝ (B : Set (EuclideanSpace ℝ (Fin d)))) g_t := by
  rw [sfaoDirection_def]
  by_cases hB : B.Nonempty
  · have hnot_acc : ¬ lamAccept < sampledMaxCosine g_t C := not_lt.mpr hacc
    simp [hB, hnot_acc, hproj]
  · simp only [Finset.not_nonempty_iff_eq_empty] at hB
    subst hB
    simp [orthComplProj_apply]

/-- In the discard region `sampledMaxCosine g_t C ≤ lamProj` with nonempty buffer `B` and ordered
thresholds `lamProj ≤ lamAccept`, `sfaoDirection` returns `0`. -/
theorem sfaoDirection_of_discard {B C : Finset (EuclideanSpace ℝ (Fin d))}
    {lamProj lamAccept : ℝ} {g_t : EuclideanSpace ℝ (Fin d)} (hB : B.Nonempty)
    (hlam : lamProj ≤ lamAccept) (hdisc : sampledMaxCosine g_t C ≤ lamProj) :
    sfaoDirection B C lamProj lamAccept g_t = 0 := by
  have hnot_acc : ¬ lamAccept < sampledMaxCosine g_t C := not_lt.mpr (le_trans hdisc hlam)
  have hnot_proj : ¬ lamProj < sampledMaxCosine g_t C := not_lt.mpr hdisc
  simp [sfaoDirection_def, hB, hnot_acc, hnot_proj]

/-- Orthonormal basis representation `orthComplProj S g_t = (1 - Q * Qᵀ) g_t`
(`acl_latex.tex:434`): when `Q : Matrix (Fin d) (Fin r) ℝ` has orthonormal columns (`Qᵀ * Q = 1`)
and column span `S`, `orthComplProj S` coincides with `(1 - Q * Qᵀ).toEuclideanLin`. -/
theorem orthComplProj_eq_one_sub_mul_transpose {r : ℕ}
    {Q : Matrix (Fin d) (Fin r) ℝ} (hQ : Q.transpose * Q = 1)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hS : LinearMap.range Q.toEuclideanLin = S) (g_t : EuclideanSpace ℝ (Fin d)) :
    orthComplProj S g_t = (1 - Q * Q.transpose).toEuclideanLin g_t := by
  subst hS
  let S₀ := LinearMap.range Q.toEuclideanLin
  let p : EuclideanSpace ℝ (Fin d) := (Q * Q.transpose).toEuclideanLin g_t
  have hp_mem : p ∈ S₀ := by
    refine ⟨Q.transpose.toEuclideanLin g_t, ?_⟩
    simp [p]
  have hperp : g_t - p ∈ S₀ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro w ⟨x, rfl⟩
    have hker : Q.transpose *ᵥ (g_t - p).ofLp = 0 := by
      have hp_val : p.ofLp = (Q * Q.transpose) *ᵥ g_t.ofLp := rfl
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub, hp_val, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, hQ, Matrix.one_mul, sub_self]
    have hadj : ⟪Q.toEuclideanLin x, g_t - p⟫_ℝ =
        (Q.transpose *ᵥ (g_t - p).ofLp) ⬝ᵥ x.ofLp := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [hadj, hker, zero_dotProduct]
  have hproj : S₀.starProjection g_t = p := by
    have hsplit : g_t = p + (g_t - p) := by abel
    have hstar : S₀.starProjection g_t = S₀.starProjection p + S₀.starProjection (g_t - p) := by
      conv_lhs => rw [hsplit, map_add]
    have hker_proj : g_t - p ∈ S₀.starProjection.ker := by
      rw [S₀.ker_starProjection]
      exact hperp
    have hzero : S₀.starProjection (g_t - p) = 0 := hker_proj
    rw [hstar, Submodule.starProjection_eq_self_iff.mpr hp_mem, hzero, add_zero]
  rw [orthComplProj_apply, hproj, map_sub, LinearMap.sub_apply, Matrix.toLpLin_one,
    LinearMap.id_apply]

/-- SGD-style SFAO parameter update `θ_{t+1} = θ_t - η • u_t` (Eq. (7) in `acl_latex.tex:470`). -/
noncomputable def sfaoSgdStep (θ u : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  θ - η • u

/-- Definitional expansion of `sfaoSgdStep`. -/
theorem sfaoSgdStep_def (θ u : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    sfaoSgdStep θ u η = θ - η • u := by rfl

@[simp, grind =]
theorem sfaoSgdStep_zero_dir (θ : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    sfaoSgdStep θ 0 η = θ := by
  simp [sfaoSgdStep_def]

@[simp, grind =]
theorem sfaoSgdStep_zero_lr (θ u : EuclideanSpace ℝ (Fin d)) :
    sfaoSgdStep θ u 0 = θ := by
  simp [sfaoSgdStep_def]

/-- SFAO momentum state update `m_t = β • m_{t-1} + (1 - β) • u_t` (`acl_latex.tex:484`). -/
noncomputable def sfaoMomentumUpdate (m u : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  β • m + (1 - β) • u

/-- Definitional expansion of `sfaoMomentumUpdate`. -/
theorem sfaoMomentumUpdate_def (m u : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    sfaoMomentumUpdate m u β = β • m + (1 - β) • u := by rfl

/-- SFAO parameter step with momentum `m_t` and weight decay `lam`:
`θ_{t+1} = (1 - η * lam) • θ_t - η • m_t` (Eq. (8) in `acl_latex.tex:486`). -/
noncomputable def sfaoMomentumParamStep (θ m : EuclideanSpace ℝ (Fin d)) (η lam : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (1 - η * lam) • θ - η • m

/-- Definitional expansion of `sfaoMomentumParamStep`. -/
theorem sfaoMomentumParamStep_def (θ m : EuclideanSpace ℝ (Fin d)) (η lam : ℝ) :
    sfaoMomentumParamStep θ m η lam = (1 - η * lam) • θ - η • m := by rfl

/-- At `β = 0` (no momentum) and `lam = 0` (no weight decay), the momentum parameter step
reduces identically to the SGD step `sfaoSgdStep`. -/
@[simp, grind =]
theorem sfaoMomentumParamStep_zero_beta_zero_wd (θ m u : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    sfaoMomentumParamStep θ (sfaoMomentumUpdate m u 0) η 0 = sfaoSgdStep θ u η := by
  simp [sfaoMomentumParamStep_def, sfaoMomentumUpdate_def, sfaoSgdStep_def]

/-- When the previous momentum `m` lies in `(span B)ᗮ` and SFAO projects or discards
(`sampledMaxCosine g_t C ≤ lamAccept` with `lamProj ≤ lamAccept`), the updated momentum
`sfaoMomentumUpdate m u_t β` remains in `(span B)ᗮ` and has zero interference risk on `B`. -/
theorem sfaoMomentumUpdate_mem_orthogonal_of_le_accept
    {B C : Finset (EuclideanSpace ℝ (Fin d))} {lamProj lamAccept : ℝ}
    {m g_t : EuclideanSpace ℝ (Fin d)} (β : ℝ)
    (hm : m ∈ (Submodule.span ℝ (B : Set (EuclideanSpace ℝ (Fin d))))ᗮ)
    (hlam : lamProj ≤ lamAccept) (hle : sampledMaxCosine g_t C ≤ lamAccept) :
    let u := sfaoDirection B C lamProj lamAccept g_t
    sfaoMomentumUpdate m u β ∈ (Submodule.span ℝ (B : Set (EuclideanSpace ℝ (Fin d))))ᗮ ∧
      interferenceRisk (sfaoMomentumUpdate m u β) B = 0 := by
  intro u
  let S := Submodule.span ℝ (B : Set (EuclideanSpace ℝ (Fin d)))
  have hu_mem : u ∈ Sᗮ := by
    by_cases hB : B.Nonempty
    · by_cases hproj : lamProj < sampledMaxCosine g_t C
      · have hu_eq : u = orthComplProj S g_t := sfaoDirection_of_project hproj hle
        rw [hu_eq]
        exact orthComplProj_mem_orthogonal S g_t
      · have hu_eq : u = 0 := sfaoDirection_of_discard hB hlam (not_lt.mp hproj)
        rw [hu_eq]
        exact Sᗮ.zero_mem
    · simp only [Finset.not_nonempty_iff_eq_empty] at hB
      have hu_eq : u = g_t := by simp [u, hB]
      have hS_bot : S = ⊥ := by simp [S, hB]
      rw [hu_eq, hS_bot]
      simp
  have hm_new : sfaoMomentumUpdate m u β ∈ Sᗮ := by
    rw [sfaoMomentumUpdate_def]
    exact Sᗮ.add_mem (Sᗮ.smul_mem β hm) (Sᗮ.smul_mem (1 - β) hu_mem)
  refine ⟨hm_new, interferenceRisk_eq_zero_iff.mpr fun g hg ↦ ?_⟩
  have hzero : ⟪g, sfaoMomentumUpdate m u β⟫_ℝ = 0 :=
    (S.mem_orthogonal _).mp hm_new g (Submodule.subset_span hg)
  linarith

/-- Per-layer SFAO gated direction `U^(l)(g_t^(l))` across `L` layers of dimensions `dims l`
(Appendix B.3, `acl_latex.tex:1092-1109`). -/
noncomputable def sfaoLayerDirection {L : ℕ} {dims : Fin L → ℕ}
    (B C : ∀ l : Fin L, Finset (EuclideanSpace ℝ (Fin (dims l))))
    (lamProj lamAccept : Fin L → ℝ)
    (g_t : ∀ l : Fin L, EuclideanSpace ℝ (Fin (dims l))) :
    ∀ l : Fin L, EuclideanSpace ℝ (Fin (dims l)) :=
  fun l ↦ sfaoDirection (B l) (C l) (lamProj l) (lamAccept l) (g_t l)

/-- Definitional expansion of `sfaoLayerDirection`. -/
theorem sfaoLayerDirection_def {L : ℕ} {dims : Fin L → ℕ}
    (B C : ∀ l : Fin L, Finset (EuclideanSpace ℝ (Fin (dims l))))
    (lamProj lamAccept : Fin L → ℝ)
    (g_t : ∀ l : Fin L, EuclideanSpace ℝ (Fin (dims l))) :
    sfaoLayerDirection B C lamProj lamAccept g_t =
      fun l ↦ sfaoDirection (B l) (C l) (lamProj l) (lamAccept l) (g_t l) := by rfl

@[simp, grind =]
theorem sfaoLayerDirection_apply {L : ℕ} {dims : Fin L → ℕ}
    (B C : ∀ l : Fin L, Finset (EuclideanSpace ℝ (Fin (dims l))))
    (lamProj lamAccept : Fin L → ℝ)
    (g_t : ∀ l : Fin L, EuclideanSpace ℝ (Fin (dims l))) (l : Fin L) :
    sfaoLayerDirection B C lamProj lamAccept g_t l =
      sfaoDirection (B l) (C l) (lamProj l) (lamAccept l) (g_t l) := by rfl

/-- Per-layer SGD parameter update `θ ← θ - η • u_t` (`acl_latex.tex:1109`). -/
noncomputable def sfaoLayerSgdStep {L : ℕ} {dims : Fin L → ℕ}
    (θ u : ∀ l : Fin L, EuclideanSpace ℝ (Fin (dims l))) (η : ℝ) :
    ∀ l : Fin L, EuclideanSpace ℝ (Fin (dims l)) :=
  fun l ↦ sfaoSgdStep (θ l) (u l) η

/-- Definitional expansion of `sfaoLayerSgdStep`. -/
theorem sfaoLayerSgdStep_def {L : ℕ} {dims : Fin L → ℕ}
    (θ u : ∀ l : Fin L, EuclideanSpace ℝ (Fin (dims l))) (η : ℝ) :
    sfaoLayerSgdStep θ u η = fun l ↦ sfaoSgdStep (θ l) (u l) η := by rfl

@[simp, grind =]
theorem sfaoLayerSgdStep_apply {L : ℕ} {dims : Fin L → ℕ}
    (θ u : ∀ l : Fin L, EuclideanSpace ℝ (Fin (dims l))) (η : ℝ) (l : Fin L) :
    sfaoLayerSgdStep θ u η l = sfaoSgdStep (θ l) (u l) η := by rfl

/-- Per-layer orthogonality and zero interference risk on every layer `l` that projects or
discards (`sampledMaxCosine (g_t l) (C l) ≤ lamAccept l` with `lamProj l ≤ lamAccept l`). -/
theorem sfaoLayerDirection_project_or_discard_safety {L : ℕ} {dims : Fin L → ℕ}
    (B C : ∀ l : Fin L, Finset (EuclideanSpace ℝ (Fin (dims l))))
    (lamProj lamAccept : Fin L → ℝ)
    (g_t : ∀ l : Fin L, EuclideanSpace ℝ (Fin (dims l))) (l : Fin L)
    (hCB : C l ⊆ B l) (hlam : lamProj l ≤ lamAccept l)
    (hle : sampledMaxCosine (g_t l) (C l) ≤ lamAccept l) :
    let u_l := sfaoLayerDirection B C lamProj lamAccept g_t l
    (∀ g ∈ Submodule.span ℝ (B l : Set (EuclideanSpace ℝ (Fin (dims l)))), ⟪g, u_l⟫_ℝ = 0) ∧
      interferenceRisk u_l (B l) = 0 ∧
      interferenceRisk u_l (C l) = 0 := by
  intro u_l
  let S_l := Submodule.span ℝ (B l : Set (EuclideanSpace ℝ (Fin (dims l))))
  have horth : ∀ g ∈ S_l, ⟪g, u_l⟫_ℝ = 0 := by
    intro g hg
    dsimp only [u_l]
    rw [sfaoLayerDirection_apply]
    by_cases hB : (B l).Nonempty
    · by_cases hproj : lamProj l < sampledMaxCosine (g_t l) (C l)
      · rw [sfaoDirection_of_project hproj hle]
        exact inner_orthComplProj_eq_zero hg (g_t l)
      · rw [sfaoDirection_of_discard hB hlam (not_lt.mp hproj), inner_zero_right]
    · simp only [Finset.not_nonempty_iff_eq_empty] at hB
      have hS_bot : S_l = ⊥ := by simp [S_l, hB]
      rw [hS_bot] at hg
      simp only [Submodule.mem_bot] at hg
      simp [hg]
  have hB : interferenceRisk u_l (B l) = 0 :=
    interferenceRisk_eq_zero_iff.mpr fun g hg ↦ le_of_eq (horth g (Submodule.subset_span hg)).symm
  have hC : interferenceRisk u_l (C l) = 0 :=
    le_antisymm (hB ▸ interferenceRisk_mono u_l hCB) (interferenceRisk_nonneg u_l (C l))
  exact ⟨horth, hB, hC⟩

end GatedUpdate

/-! ### Special-Case Recoveries and Anti-Aligned Counterexample (`acl_latex.tex:476-481`) -/

section SpecialCases

variable {d : ℕ}

/-- SGD recovery (`acl_latex.tex:478`): when `lamAccept = -1` and `-1 < sampledMaxCosine g_t C`
(for example whenever `C` contains at least one direction not strictly anti-aligned with `g_t`),
`sfaoDirection` accepts `g_t`. -/
theorem sfaoDirection_sgd_of_gt_neg_one (B C : Finset (EuclideanSpace ℝ (Fin d)))
    (lamProj : ℝ) {g_t : EuclideanSpace ℝ (Fin d)} (hs : -1 < sampledMaxCosine g_t C) :
    sfaoDirection B C lamProj (-1) g_t = g_t :=
  sfaoDirection_of_accept hs

/-- Full SGD recovery (`acl_latex.tex:478`): when the buffer `B` is empty or
`-1 < sampledMaxCosine g_t C`, setting `lamAccept = -1` recovers `u_t = g_t`. -/
theorem sfaoDirection_sgd (B C : Finset (EuclideanSpace ℝ (Fin d)))
    (lamProj : ℝ) {g_t : EuclideanSpace ℝ (Fin d)}
    (h : B = ∅ ∨ -1 < sampledMaxCosine g_t C) :
    sfaoDirection B C lamProj (-1) g_t = g_t := by
  rcases h with rfl | hs
  · exact sfaoDirection_empty_buffer C lamProj (-1) g_t
  · exact sfaoDirection_of_accept hs

/-- Legacy corollary of `sfaoDirection_empty_buffer`: when `B` is empty and
`lamProj < sampledMaxCosine g_t C`, `sfaoDirection` recovers `g_t`. -/
theorem sfaoDirection_empty_buffer_of_gt_proj (C : Finset (EuclideanSpace ℝ (Fin d)))
    {lamProj lamAccept : ℝ} {g_t : EuclideanSpace ℝ (Fin d)}
    (_ : lamProj < sampledMaxCosine g_t C) :
    sfaoDirection ∅ C lamProj lamAccept g_t = g_t :=
  sfaoDirection_empty_buffer C lamProj lamAccept g_t

/-- Counterexample in `ℝ^2` to unconditional SGD recovery at `lamAccept = -1` on a nonempty
buffer (`acl_latex.tex:478`): taking `g_t = e_0 ≠ 0` and `B = C = {-e_0}` yields
`sampledMaxCosine g_t C = -1`, so at `lamProj = lamAccept = -1`,
`sfaoDirection B C (-1) (-1) g_t = 0 ≠ g_t`. -/
theorem exists_sfaoDirection_sgd_ne_of_all_antiAligned :
    ∃ (B C : Finset (EuclideanSpace ℝ (Fin 2))) (g_t : EuclideanSpace ℝ (Fin 2)),
      C.Nonempty ∧ C ⊆ B ∧ g_t ≠ 0 ∧
        sampledMaxCosine g_t C = -1 ∧
        sfaoDirection B C (-1) (-1) g_t = 0 ∧
        sfaoDirection B C (-1) (-1) g_t ≠ g_t := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e0] at h0
  refine ⟨{-e0}, {-e0}, e0, Finset.singleton_nonempty _, Finset.Subset.refl _, he0_ne, ?_, ?_, ?_⟩
  · rw [sampledMaxCosine_singleton, cosineSim_neg_self he0_ne]
  · refine sfaoDirection_of_discard (Finset.singleton_nonempty _) le_rfl ?_
    rw [sampledMaxCosine_singleton, cosineSim_neg_self he0_ne]
  · rw [sfaoDirection_of_discard (Finset.singleton_nonempty _) le_rfl (by
      rw [sampledMaxCosine_singleton, cosineSim_neg_self he0_ne])]
    exact he0_ne.symm

/-- Always-project / OGD recovery when `-1 < sampledMaxCosine g_t C` (`acl_latex.tex:479`):
without assuming `C ⊆ B`, `-1 < sampledMaxCosine g_t C` suffices for `sfaoDirection B C (-1) 1`
to equal `orthComplProj (span B) g_t`. -/
theorem sfaoDirection_alwaysProject_of_gt_neg_one (B C : Finset (EuclideanSpace ℝ (Fin d)))
    {g_t : EuclideanSpace ℝ (Fin d)} (hs : -1 < sampledMaxCosine g_t C) :
    sfaoDirection B C (-1) 1 g_t =
      orthComplProj (Submodule.span ℝ (B : Set (EuclideanSpace ℝ (Fin d)))) g_t :=
  sfaoDirection_of_project hs (sampledMaxCosine_mem_Icc g_t C).2

/-- Always-project / OGD recovery (`acl_latex.tex:479`): when `lamProj = -1`, `lamAccept = 1`,
`C ⊆ B`, and `C` is nonempty whenever `B` is nonempty, `sfaoDirection` equals
`orthComplProj (span B) g_t` unconditionally (even when `sampledMaxCosine g_t C = -1`, since
anti-alignment forces `g_t ∈ span C ⊆ span B`, making both sides `0`). -/
theorem sfaoDirection_alwaysProject (B C : Finset (EuclideanSpace ℝ (Fin d)))
    (hCB : C ⊆ B) (hC : B.Nonempty → C.Nonempty) (g_t : EuclideanSpace ℝ (Fin d)) :
    sfaoDirection B C (-1) 1 g_t =
      orthComplProj (Submodule.span ℝ (B : Set (EuclideanSpace ℝ (Fin d)))) g_t := by
  by_cases hB : B.Nonempty
  · by_cases hs : -1 < sampledMaxCosine g_t C
    · exact sfaoDirection_alwaysProject_of_gt_neg_one B C hs
    · have hs_eq : sampledMaxCosine g_t C = -1 :=
        le_antisymm (not_lt.mp hs) (sampledMaxCosine_mem_Icc g_t C).1
      have hdisc : sfaoDirection B C (-1) 1 g_t = 0 :=
        sfaoDirection_of_discard hB (by norm_num) (le_of_eq hs_eq)
      obtain ⟨gStar, hgStar, hcos⟩ := exists_eq_sampledMaxCosine g_t (hC hB)
      have hcos_eq : cosineSim g_t gStar = -1 := hcos.trans hs_eq
      have hgt_ne : g_t ≠ 0 := by
        intro h0
        rw [h0, cosineSim_zero_left] at hcos_eq
        norm_num at hcos_eq
      have hgStar_ne : gStar ≠ 0 := by
        intro h0
        rw [h0, cosineSim_zero_right] at hcos_eq
        norm_num at hcos_eq
      have hnorm_gStar : ‖gStar‖ ≠ 0 := norm_ne_zero_iff.mpr hgStar_ne
      have hinner : ⟪g_t, gStar⟫_ℝ = -(‖g_t‖ * ‖gStar‖) := by
        rw [inner_eq_cosineSim_mul_norms hgt_ne hgStar_ne, hcos_eq]
        ring
      have hinner' : ⟪gStar, g_t⟫_ℝ = -(‖g_t‖ * ‖gStar‖) := by
        rw [real_inner_comm, hinner]
      let c : ℝ := ‖g_t‖ / ‖gStar‖
      have hcomb : ‖g_t + c • gStar‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          hinner, hinner']
        have hc : c * ‖gStar‖ = ‖g_t‖ := div_mul_cancel₀ _ hnorm_gStar
        nlinarith [sq_nonneg ‖g_t‖, hc]
      have hzero_vec : g_t + c • gStar = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hcomb)
      have hgt_eq : g_t = (-c) • gStar := by
        rw [neg_smul, eq_neg_iff_add_eq_zero]
        exact hzero_vec
      have hgt_mem : g_t ∈ Submodule.span ℝ (B : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [hgt_eq]
        exact Submodule.smul_mem _ (-c) (Submodule.subset_span (hCB hgStar))
      have hproj_eq :
          (Submodule.span ℝ (B : Set (EuclideanSpace ℝ (Fin d)))).starProjection g_t = g_t :=
        Submodule.starProjection_eq_self_iff.mpr hgt_mem
      rw [hdisc, orthComplProj_apply, hproj_eq, sub_self]
  · simp only [Finset.not_nonempty_iff_eq_empty] at hB
    subst hB
    simp [orthComplProj_apply]

/-- Hard-reject recovery (`acl_latex.tex:480`): on a nonempty buffer `B`, whenever `1 ≤ lamProj`
and `1 ≤ lamAccept` (in particular at `lamProj = lamAccept = 1`), `sfaoDirection` discards all
updates (`u_t = 0`). -/
theorem sfaoDirection_hardReject (B C : Finset (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty)
    {lamProj lamAccept : ℝ} (hproj : 1 ≤ lamProj) (hacc : 1 ≤ lamAccept)
    (g_t : EuclideanSpace ℝ (Fin d)) :
    sfaoDirection B C lamProj lamAccept g_t = 0 := by
  have hs1 : sampledMaxCosine g_t C ≤ 1 := (sampledMaxCosine_mem_Icc g_t C).2
  have hnot_acc : ¬ lamAccept < sampledMaxCosine g_t C := not_lt.mpr (le_trans hs1 hacc)
  have hnot_proj : ¬ lamProj < sampledMaxCosine g_t C := not_lt.mpr (le_trans hs1 hproj)
  simp [sfaoDirection_def, hB, hnot_acc, hnot_proj]

@[simp, grind =]
theorem sfaoDirection_one_one (B C : Finset (EuclideanSpace ℝ (Fin d))) (hB : B.Nonempty)
    (g_t : EuclideanSpace ℝ (Fin d)) :
    sfaoDirection B C 1 1 g_t = 0 :=
  sfaoDirection_hardReject B C hB le_rfl le_rfl g_t

end SpecialCases

/-! ### Interference-Risk Suppression and Accept-Region Analysis (Section 3.3) -/

section InterferenceSuppression

variable {d : ℕ}

/-- Project-region guarantee (`acl_latex.tex:573-576`): when `C ⊆ B` and
`lamProj < sampledMaxCosine g_t C ≤ lamAccept`, `sfaoDirection` equals `orthComplProj (span B) g_t`
and eliminates interference risk on both `B` and `C`. -/
theorem interferenceRisk_sfaoDirection_project_eq_zero
    {B C : Finset (EuclideanSpace ℝ (Fin d))} {lamProj lamAccept : ℝ}
    {g_t : EuclideanSpace ℝ (Fin d)} (hCB : C ⊆ B)
    (hproj : lamProj < sampledMaxCosine g_t C) (hacc : sampledMaxCosine g_t C ≤ lamAccept) :
    sfaoDirection B C lamProj lamAccept g_t =
        orthComplProj (Submodule.span ℝ (B : Set (EuclideanSpace ℝ (Fin d)))) g_t ∧
      interferenceRisk (sfaoDirection B C lamProj lamAccept g_t) B = 0 ∧
      interferenceRisk (sfaoDirection B C lamProj lamAccept g_t) C = 0 := by
  have hdir := sfaoDirection_of_project (B := B) hproj hacc
  have hB : interferenceRisk (sfaoDirection B C lamProj lamAccept g_t) B = 0 := by
    rw [hdir]
    exact interferenceRisk_orthComplProj_eq_zero B g_t
  have hC : interferenceRisk (sfaoDirection B C lamProj lamAccept g_t) C = 0 :=
    le_antisymm (hB ▸ interferenceRisk_mono _ hCB) (interferenceRisk_nonneg _ C)
  exact ⟨hdir, hB, hC⟩

/-- First-order task-loss safety of the SFAO SGD step in the project region
(`acl_latex.tex:575-576`): for every `C^2` past task loss `L_i` whose gradient `g_i` at `θ`
belongs to `span B`, `L_i (sfaoSgdStep θ u_t η) - L_i θ = O(η ^ 2)` as `η → 0`. -/
theorem first_order_safety_sfaoDirection_project
    {B C : Finset (EuclideanSpace ℝ (Fin d))} {lamProj lamAccept : ℝ}
    {g_t : EuclideanSpace ℝ (Fin d)}
    (hproj : lamProj < sampledMaxCosine g_t C) (hacc : sampledMaxCosine g_t C ≤ lamAccept)
    {L_i : EuclideanSpace ℝ (Fin d) → ℝ} {θ g_i : EuclideanSpace ℝ (Fin d)}
    (hL : ContDiffAt ℝ 2 L_i θ) (hgrad : HasGradientAt L_i g_i θ)
    (hg_mem : g_i ∈ Submodule.span ℝ (B : Set (EuclideanSpace ℝ (Fin d)))) :
    let u_t := sfaoDirection B C lamProj lamAccept g_t
    (fun η : ℝ ↦ L_i (sfaoSgdStep θ u_t η) - L_i θ) =O[nhds 0] (fun η : ℝ ↦ η ^ 2) := by
  intro u_t
  have hdir : u_t = orthComplProj (Submodule.span ℝ (B : Set (EuclideanSpace ℝ (Fin d)))) g_t :=
    sfaoDirection_of_project hproj hacc
  simp only [sfaoSgdStep_def, hdir]
  exact ((first_order_safety_orthComplProj g_t).2 hL hgrad hg_mem).1

/-- Discard-region guarantee (`acl_latex.tex:586-587`): on a nonempty buffer `B`, when
`lamProj ≤ lamAccept` and `sampledMaxCosine g_t C ≤ lamProj`, `sfaoDirection` equals `0` and has
zero interference risk on both `B` and `C`. -/
theorem interferenceRisk_sfaoDirection_discard_eq_zero
    {B C : Finset (EuclideanSpace ℝ (Fin d))} {lamProj lamAccept : ℝ}
    {g_t : EuclideanSpace ℝ (Fin d)} (hB : B.Nonempty) (hlam : lamProj ≤ lamAccept)
    (hdisc : sampledMaxCosine g_t C ≤ lamProj) :
    sfaoDirection B C lamProj lamAccept g_t = 0 ∧
      interferenceRisk (sfaoDirection B C lamProj lamAccept g_t) B = 0 ∧
      interferenceRisk (sfaoDirection B C lamProj lamAccept g_t) C = 0 := by
  have hdir := sfaoDirection_of_discard hB hlam hdisc
  refine ⟨hdir, ?_, ?_⟩ <;> simp [hdir]

/-- Counterexample in `ℝ^2` to zero sampled interference risk in the accept region
(`acl_latex.tex:578-584`): with `B = C = {e_0, -e_1}`, `g_t = e_0 + (1 / 2) • e_1`,
`lamProj = 0`, and `lamAccept = 1 / 2`, we have `sampledMaxCosine g_t C = 2 / √5 > 1 / 2 ≥ 0`,
so `sfaoDirection` accepts `g_t`, yet `⟪-e_1, g_t⟫_ℝ = -1 / 2 < 0` and
`interferenceRisk (sfaoDirection B C 0 (1 / 2) g_t) C = 1 / 2 > 0`. -/
theorem exists_sfaoDirection_accept_positive_interferenceRisk :
    ∃ (B C : Finset (EuclideanSpace ℝ (Fin 2))) (g_t : EuclideanSpace ℝ (Fin 2))
      (lamProj lamAccept : ℝ),
      C.Nonempty ∧ C ⊆ B ∧
        -1 ≤ lamProj ∧ lamProj ≤ lamAccept ∧ lamAccept ≤ 1 ∧
        0 ≤ lamAccept ∧ lamAccept < sampledMaxCosine g_t C ∧
        sfaoDirection B C lamProj lamAccept g_t = g_t ∧
        interferenceRisk (sfaoDirection B C lamProj lamAccept g_t) C = 1 / 2 ∧
        0 < interferenceRisk (sfaoDirection B C lamProj lamAccept g_t) C := by
  classical
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let C : Finset (EuclideanSpace ℝ (Fin 2)) := {e0, -e1}
  let g_t : EuclideanSpace ℝ (Fin 2) := e0 + (1 / 2 : ℝ) • e1
  have he01 : ⟪e0, e1⟫_ℝ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have he10 : ⟪e1, e0⟫_ℝ = 0 := by rw [real_inner_comm, he01]
  have he00 : ⟪e0, e0⟫_ℝ = 1 := by simp [e0]
  have he11 : ⟪e1, e1⟫_ℝ = 1 := by simp [e1]
  have hnorm_e0 : ‖e0‖ = 1 := by simp [e0]
  have hnorm_sq : ‖g_t‖ ^ 2 = 5 / 4 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [g_t, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, he00, he01, he10, he11]
    norm_num
  have hnorm_pos : 0 < ‖g_t‖ := by
    by_contra hle
    have h0 : ‖g_t‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg g_t)
    rw [h0] at hnorm_sq
    norm_num at hnorm_sq
  have hnorm_lt_two : ‖g_t‖ < 2 := by
    by_contra hge
    have h2 : 2 ≤ ‖g_t‖ := not_lt.mp hge
    nlinarith [hnorm_sq]
  have hcos_e0 : (1 / 2 : ℝ) < cosineSim g_t e0 := by
    have hin : ⟪g_t, e0⟫_ℝ = 1 := by
      simp only [g_t, inner_add_left, inner_smul_left, RCLike.conj_to_real, he00, he10]
      norm_num
    rw [cosineSim_def, hin, hnorm_e0, mul_one]
    exact one_div_lt_one_div_of_lt hnorm_pos hnorm_lt_two
  have hs_gt : (1 / 2 : ℝ) < sampledMaxCosine g_t C :=
    lt_of_lt_of_le hcos_e0 (le_sampledMaxCosine_of_mem g_t (by simp [C]))
  have hdir : sfaoDirection C C 0 (1 / 2) g_t = g_t := sfaoDirection_of_accept hs_gt
  have hrisk : interferenceRisk g_t C = 1 / 2 := by
    have hin_e0 : ⟪e0, g_t⟫_ℝ = 1 := by
      simp only [g_t, inner_add_right, inner_smul_right, he00, he01]
      norm_num
    have hin_ne1 : ⟪-e1, g_t⟫_ℝ = -(1 / 2) := by
      simp only [g_t, inner_neg_left, inner_add_right, inner_smul_right, he10, he11]
      norm_num
    refine le_antisymm ?_ ?_
    · rw [interferenceRisk_le_iff (by norm_num)]
      intro g hg
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> linarith
    · have hle := le_interferenceRisk_of_mem (u := g_t) (G := C) (g := -e1) (by simp [C])
      have hmax : max (-⟪-e1, g_t⟫_ℝ) 0 = 1 / 2 := by
        rw [hin_ne1]
        norm_num
      linarith
  refine ⟨C, C, g_t, 0, 1 / 2, ⟨e0, by simp [C]⟩, Finset.Subset.refl C,
    by norm_num, by norm_num, by norm_num, by norm_num, hs_gt, hdir, ?_, ?_⟩
  · rw [hdir, hrisk]
  · rw [hdir, hrisk]
    norm_num

/-- Valid sub-claim in `acl_latex.tex:581-582`: when `C` is nonempty and
`0 ≤ sampledMaxCosine g_t C` (in particular when `0 ≤ lamAccept < sampledMaxCosine g_t C`), the
sampled direction `gStar ∈ C` attaining `sampledMaxCosine g_t C` satisfies `0 ≤ ⟪gStar, g_t⟫_ℝ`. -/
theorem exists_maximizer_inner_nonneg_of_sampledMaxCosine_nonneg
    {C : Finset (EuclideanSpace ℝ (Fin d))} {g_t : EuclideanSpace ℝ (Fin d)}
    (hC : C.Nonempty) (hs : 0 ≤ sampledMaxCosine g_t C) :
    ∃ gStar ∈ C, cosineSim g_t gStar = sampledMaxCosine g_t C ∧ 0 ≤ ⟪gStar, g_t⟫_ℝ := by
  obtain ⟨gStar, hgStar, heq⟩ := exists_eq_sampledMaxCosine g_t hC
  refine ⟨gStar, hgStar, heq, ?_⟩
  rw [real_inner_comm, ← cosineSim_nonneg_iff, heq]
  exact hs

/-- Repaired accept-region guarantee (`acl_latex.tex:578-584`): if
`lamAccept < sampledMaxCosine g_t C` and all sampled directions in `C` are non-negatively aligned
with `g_t` (`∀ g ∈ C, 0 ≤ cosineSim g_t g`), then `sfaoDirection` accepts `g_t` with zero sampled
interference risk `interferenceRisk (sfaoDirection B C lamProj lamAccept g_t) C = 0`. -/
theorem interferenceRisk_sfaoDirection_accept_eq_zero_of_forall_pos
    {B C : Finset (EuclideanSpace ℝ (Fin d))} {lamProj lamAccept : ℝ}
    {g_t : EuclideanSpace ℝ (Fin d)}
    (hacc : lamAccept < sampledMaxCosine g_t C)
    (halign : ∀ g ∈ C, 0 ≤ cosineSim g_t g) :
    sfaoDirection B C lamProj lamAccept g_t = g_t ∧
      interferenceRisk (sfaoDirection B C lamProj lamAccept g_t) C = 0 := by
  have hdir := sfaoDirection_of_accept (B := B) (lamProj := lamProj) hacc
  refine ⟨hdir, ?_⟩
  rw [hdir, interferenceRisk_eq_zero_iff]
  intro g hg
  rw [real_inner_comm, ← cosineSim_nonneg_iff]
  exact halign g hg

/-- Alternative repaired accept-region guarantee via the *minimum* sampled cosine alignment: if
`C` is nonempty, `0 ≤ lamAccept`, and `lamAccept < C.inf' hC (fun g ↦ cosineSim g_t g)`, then
`sfaoDirection` accepts `g_t` and
`interferenceRisk (sfaoDirection B C lamProj lamAccept g_t) C = 0`. -/
theorem interferenceRisk_sfaoDirection_accept_eq_zero_of_inf_gt
    {B C : Finset (EuclideanSpace ℝ (Fin d))} {lamProj lamAccept : ℝ}
    {g_t : EuclideanSpace ℝ (Fin d)} (hC : C.Nonempty) (hlam : 0 ≤ lamAccept)
    (hinf : lamAccept < C.inf' hC (fun g ↦ cosineSim g_t g)) :
    sfaoDirection B C lamProj lamAccept g_t = g_t ∧
      interferenceRisk (sfaoDirection B C lamProj lamAccept g_t) C = 0 := by
  obtain ⟨g₀, hg₀⟩ := hC
  have hle_max : C.inf' ⟨g₀, hg₀⟩ (fun g ↦ cosineSim g_t g) ≤ sampledMaxCosine g_t C :=
    le_trans (Finset.inf'_le (fun g ↦ cosineSim g_t g) hg₀)
      (le_sampledMaxCosine_of_mem g_t hg₀)
  refine interferenceRisk_sfaoDirection_accept_eq_zero_of_forall_pos
    (lt_of_lt_of_le hinf hle_max) fun g hg ↦ ?_
  exact le_trans hlam (le_of_lt (lt_of_lt_of_le hinf
    (Finset.inf'_le (fun g ↦ cosineSim g_t g) hg)))

end InterferenceSuppression

/-! ### Monte Carlo Conservativeness, Expectation Bias, & Monotonicity
(Sections 3.1–3.3 & Appendix B.1) -/

section MonteCarloConservativeness

variable {d : ℕ}

/-- Deterministic conservativeness (`acl_latex.tex:441`, `590-592`): for any subset `C ⊆ B`,
`sampledMaxCosine g_t C ≤ sampledMaxCosine g_t B`. -/
theorem sampledMaxCosine_le_of_subset (g_t : EuclideanSpace ℝ (Fin d))
    {C B : Finset (EuclideanSpace ℝ (Fin d))} (hCB : C ⊆ B) :
    sampledMaxCosine g_t C ≤ sampledMaxCosine g_t B := by
  by_cases hC : C.Nonempty
  · rw [sampledMaxCosine_of_nonempty g_t hC]
    exact Finset.sup'_le hC _ fun g hg ↦ le_sampledMaxCosine_of_mem g_t (hCB hg)
  · simp only [Finset.not_nonempty_iff_eq_empty] at hC
    subst hC
    rw [sampledMaxCosine_empty]
    exact (sampledMaxCosine_mem_Icc g_t B).1

/-- Deterministic decision conservativeness (`acl_latex.tex:593-595`): whenever the full buffer
`B` projects or discards (`sampledMaxCosine g_t B ≤ lamAccept`), every subsample `C ⊆ B` also
projects or discards (`sampledMaxCosine g_t C ≤ lamAccept`), and if `lamProj ≤ lamAccept`,
`sfaoDirection B C lamProj lamAccept g_t` has zero interference risk on `B`. -/
theorem sfaoDirection_project_or_discard_of_full_project_or_discard
    {B C : Finset (EuclideanSpace ℝ (Fin d))} {lamProj lamAccept : ℝ}
    {g_t : EuclideanSpace ℝ (Fin d)} (hCB : C ⊆ B) (hlam : lamProj ≤ lamAccept)
    (hfull : sampledMaxCosine g_t B ≤ lamAccept) :
    sampledMaxCosine g_t C ≤ lamAccept ∧
      interferenceRisk (sfaoDirection B C lamProj lamAccept g_t) B = 0 := by
  have hsub : sampledMaxCosine g_t C ≤ lamAccept :=
    le_trans (sampledMaxCosine_le_of_subset g_t hCB) hfull
  refine ⟨hsub, ?_⟩
  by_cases hB : B.Nonempty
  · by_cases hproj : lamProj < sampledMaxCosine g_t C
    · exact (interferenceRisk_sfaoDirection_project_eq_zero hCB hproj hsub).2.1
    · exact (interferenceRisk_sfaoDirection_discard_eq_zero hB hlam (not_lt.mp hproj)).2.1
  · simp only [Finset.not_nonempty_iff_eq_empty] at hB
    subst hB
    simp

/-- Whenever the nonempty full buffer `B` discards (`sampledMaxCosine g_t B ≤ lamProj`) and
`lamProj ≤ lamAccept`, every subsample `C ⊆ B` also discards (`sfaoDirection = 0`). -/
theorem sfaoDirection_discard_of_full_discard
    {B C : Finset (EuclideanSpace ℝ (Fin d))} {lamProj lamAccept : ℝ}
    {g_t : EuclideanSpace ℝ (Fin d)} (hB : B.Nonempty) (hCB : C ⊆ B) (hlam : lamProj ≤ lamAccept)
    (hfull : sampledMaxCosine g_t B ≤ lamProj) :
    sampledMaxCosine g_t C ≤ lamProj ∧ sfaoDirection B C lamProj lamAccept g_t = 0 := by
  have hsub : sampledMaxCosine g_t C ≤ lamProj :=
    le_trans (sampledMaxCosine_le_of_subset g_t hCB) hfull
  exact ⟨hsub, sfaoDirection_of_discard hB hlam hsub⟩

/-- Expected sampled maximum cosine alignment under uniform without-replacement sampling of
`k`-element subsets of `B` (Algorithm 1, `acl_latex.tex:1070`, and Section 3.2). -/
noncomputable def mcExpectedMaxCosine (g_t : EuclideanSpace ℝ (Fin d))
    (B : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) : ℝ :=
  (1 / ((B.powersetCard k).card : ℝ)) *
    ∑ C ∈ B.powersetCard k, sampledMaxCosine g_t C

/-- Definitional expansion of `mcExpectedMaxCosine`. -/
theorem mcExpectedMaxCosine_def (g_t : EuclideanSpace ℝ (Fin d))
    (B : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    mcExpectedMaxCosine g_t B k =
      (1 / ((B.powersetCard k).card : ℝ)) *
        ∑ C ∈ B.powersetCard k, sampledMaxCosine g_t C := by rfl

/-- At `k = B.card`, the Monte Carlo expectation equals the exact full-buffer maximum cosine. -/
@[simp, grind =]
theorem mcExpectedMaxCosine_self (g_t : EuclideanSpace ℝ (Fin d))
    (B : Finset (EuclideanSpace ℝ (Fin d))) :
    mcExpectedMaxCosine g_t B B.card = sampledMaxCosine g_t B := by
  rw [mcExpectedMaxCosine_def, Finset.powersetCard_self]
  simp

/-- Downward bias of the Monte Carlo estimator (`acl_latex.tex:493`): for all `k ≤ B.card`,
`mcExpectedMaxCosine g_t B k ≤ sampledMaxCosine g_t B`. -/
theorem mcExpectedMaxCosine_le_full (g_t : EuclideanSpace ℝ (Fin d))
    (B : Finset (EuclideanSpace ℝ (Fin d))) {k : ℕ} (hk : k ≤ B.card) :
    mcExpectedMaxCosine g_t B k ≤ sampledMaxCosine g_t B := by
  have hne : (B.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr hk
  have hpos : (0 : ℝ) < ((B.powersetCard k).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  rw [mcExpectedMaxCosine_def, one_div, inv_mul_le_iff₀ hpos]
  calc ∑ C ∈ B.powersetCard k, sampledMaxCosine g_t C
      ≤ ∑ _C ∈ B.powersetCard k, sampledMaxCosine g_t B := by
        refine Finset.sum_le_sum fun C hC ↦ ?_
        exact sampledMaxCosine_le_of_subset g_t (Finset.mem_powersetCard.mp hC).1
    _ = ((B.powersetCard k).card : ℝ) * sampledMaxCosine g_t B := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Strict downward bias in expectation whenever at least one `k`-subset strictly misses the
full-buffer maximum alignment (`acl_latex.tex:493`). -/
theorem mcExpectedMaxCosine_lt_full_of_exists_lt (g_t : EuclideanSpace ℝ (Fin d))
    (B : Finset (EuclideanSpace ℝ (Fin d))) {k : ℕ} (hk : k ≤ B.card)
    (hex : ∃ C ∈ B.powersetCard k, sampledMaxCosine g_t C < sampledMaxCosine g_t B) :
    mcExpectedMaxCosine g_t B k < sampledMaxCosine g_t B := by
  have hne : (B.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr hk
  have hpos : (0 : ℝ) < ((B.powersetCard k).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  rw [mcExpectedMaxCosine_def, one_div, inv_mul_lt_iff₀ hpos]
  calc ∑ C ∈ B.powersetCard k, sampledMaxCosine g_t C
      < ∑ _C ∈ B.powersetCard k, sampledMaxCosine g_t B := by
        refine Finset.sum_lt_sum (fun C hC ↦ ?_) hex
        exact sampledMaxCosine_le_of_subset g_t (Finset.mem_powersetCard.mp hC).1
    _ = ((B.powersetCard k).card : ℝ) * sampledMaxCosine g_t B := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Double-counting average comparison over `powersetCard`: any function `f` that is nondecreasing
under inclusion `C₁ ⊆ C₂` has nondecreasing uniform average as subset size increases from `k₁`
to `k₂` (`k₁ ≤ k₂ ≤ B.card`). -/
private lemma powersetCard_avg_le_of_subset_mono {α : Type*}
    (B : Finset α) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ B.card)
    (f : Finset α → ℝ)
    (hf : ∀ C₁ ∈ B.powersetCard k₁, ∀ C₂ ∈ B.powersetCard k₂, C₁ ⊆ C₂ → f C₁ ≤ f C₂) :
    (1 / ((B.powersetCard k₁).card : ℝ)) * ∑ C₁ ∈ B.powersetCard k₁, f C₁ ≤
      (1 / ((B.powersetCard k₂).card : ℝ)) * ∑ C₂ ∈ B.powersetCard k₂, f C₂ := by
  classical
  let P₁ := B.powersetCard k₁
  let P₂ := B.powersetCard k₂
  let I := (P₁ ×ˢ P₂).filter (fun p ↦ p.1 ⊆ p.2)
  let m₁ : ℕ := Nat.choose (B.card - k₁) (k₂ - k₁)
  let m₂ : ℕ := Nat.choose k₂ k₁
  have hfib₁ : ∀ C₁ ∈ P₁, ((P₂.filter (C₁ ⊆ ·)).card : ℝ) = (m₁ : ℝ) := by
    intro C₁ hC₁
    obtain ⟨hC₁B, hC₁c⟩ := Finset.mem_powersetCard.mp hC₁
    have hcard := Finset.card_filter_powersetCard_subset C₁ B k₂ hC₁B (hC₁c ▸ hk₁₂)
    rw [hC₁c] at hcard
    exact congrArg Nat.cast hcard
  have hfib₂ : ∀ C₂ ∈ P₂, ((P₁.filter (· ⊆ C₂)).card : ℝ) = (m₂ : ℝ) := by
    intro C₂ hC₂
    obtain ⟨hC₂B, hC₂c⟩ := Finset.mem_powersetCard.mp hC₂
    have hfilt : P₁.filter (· ⊆ C₂) = C₂.powersetCard k₁ := by
      ext C₁
      simp only [P₁, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨_, hc⟩, hsub⟩ ↦ ⟨hsub, hc⟩,
        fun ⟨hsub, hc⟩ ↦ ⟨⟨Finset.Subset.trans hsub hC₂B, hc⟩, hsub⟩⟩
    rw [hfilt, Finset.card_powersetCard, hC₂c]
  have hsum_left : ∀ g : Finset α → ℝ,
      ∑ p ∈ I, g p.1 = (m₁ : ℝ) * ∑ C₁ ∈ P₁, g C₁ := by
    intro g
    rw [Finset.sum_filter, Finset.sum_product]
    have hstep : ∀ C₁ ∈ P₁,
        (∑ C₂ ∈ P₂, if C₁ ⊆ C₂ then g C₁ else 0) = (m₁ : ℝ) * g C₁ := by
      intro C₁ hC₁
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfib₁ C₁ hC₁]
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  have hsum_right : ∀ g : Finset α → ℝ,
      ∑ p ∈ I, g p.2 = (m₂ : ℝ) * ∑ C₂ ∈ P₂, g C₂ := by
    intro g
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
    have hstep : ∀ C₂ ∈ P₂,
        (∑ C₁ ∈ P₁, if C₁ ⊆ C₂ then g C₂ else 0) = (m₂ : ℝ) * g C₂ := by
      intro C₂ hC₂
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfib₂ C₂ hC₂]
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  have hcount : (P₁.card : ℝ) * (m₁ : ℝ) = (P₂.card : ℝ) * (m₂ : ℝ) := by
    have h1 := hsum_left (fun _ ↦ (1 : ℝ))
    have h2 := hsum_right (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1 h2
    linarith
  have hineq : (m₁ : ℝ) * ∑ C₁ ∈ P₁, f C₁ ≤ (m₂ : ℝ) * ∑ C₂ ∈ P₂, f C₂ := by
    rw [← hsum_left f, ← hsum_right f]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    simp only [I, Finset.mem_filter, Finset.mem_product] at hp
    exact hf p.1 hp.1.1 p.2 hp.1.2 hp.2
  have hP₁_pos : (0 : ℝ) < (P₁.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr
      (Finset.powersetCard_nonempty.mpr (le_trans hk₁₂ hk₂)))
  have hP₂_pos : (0 : ℝ) < (P₂.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.powersetCard_nonempty.mpr hk₂))
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hk₂ k₁))
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk₁₂)
  have hdiv := div_le_div_of_nonneg_right hineq (le_of_lt (mul_pos hP₁_pos hm₁_pos))
  rw [hcount] at hdiv
  have hL : ((m₁ : ℝ) * ∑ C₁ ∈ P₁, f C₁) / ((P₂.card : ℝ) * (m₂ : ℝ)) =
      (1 / (P₁.card : ℝ)) * ∑ C₁ ∈ P₁, f C₁ := by
    rw [← hcount, mul_comm (P₁.card : ℝ) (m₁ : ℝ),
      mul_div_mul_left _ _ (ne_of_gt hm₁_pos), one_div_mul_eq_div]
  have hR : ((m₂ : ℝ) * ∑ C₂ ∈ P₂, f C₂) / ((P₂.card : ℝ) * (m₂ : ℝ)) =
      (1 / (P₂.card : ℝ)) * ∑ C₂ ∈ P₂, f C₂ := by
    rw [mul_comm (P₂.card : ℝ) (m₂ : ℝ),
      mul_div_mul_left _ _ (ne_of_gt hm₂_pos), one_div_mul_eq_div]
  linarith

/-- Monotonicity of expected sampled maximum cosine alignment in subsample size `k`:
for `k₁ ≤ k₂ ≤ B.card`, `mcExpectedMaxCosine g_t B k₁ ≤ mcExpectedMaxCosine g_t B k₂`. -/
theorem mcExpectedMaxCosine_mono_card (g_t : EuclideanSpace ℝ (Fin d))
    (B : Finset (EuclideanSpace ℝ (Fin d))) {k₁ k₂ : ℕ}
    (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ B.card) :
    mcExpectedMaxCosine g_t B k₁ ≤ mcExpectedMaxCosine g_t B k₂ := by
  rw [mcExpectedMaxCosine_def, mcExpectedMaxCosine_def]
  exact powersetCard_avg_le_of_subset_mono B hk₁₂ hk₂ (sampledMaxCosine g_t)
    fun _ _ _ _ hsub ↦ sampledMaxCosine_le_of_subset g_t hsub

/-- Uniform without-replacement probability (fraction of `k`-element subsets of `B`) that
`sampledMaxCosine g_t C ≤ lam` (representing the probability of projecting-or-discarding when
`lam = lamAccept`, or discarding when `lam = lamProj`). -/
noncomputable def mcSubsampleLeProb (g_t : EuclideanSpace ℝ (Fin d))
    (B : Finset (EuclideanSpace ℝ (Fin d))) (lam : ℝ) (k : ℕ) : ℝ :=
  have := Classical.decPred (fun C : Finset (EuclideanSpace ℝ (Fin d)) ↦
    sampledMaxCosine g_t C ≤ lam)
  (((B.powersetCard k).filter (fun C ↦ sampledMaxCosine g_t C ≤ lam)).card : ℝ) /
    ((B.powersetCard k).card : ℝ)

/-- Definitional expansion of `mcSubsampleLeProb`. -/
theorem mcSubsampleLeProb_def (g_t : EuclideanSpace ℝ (Fin d))
    (B : Finset (EuclideanSpace ℝ (Fin d))) (lam : ℝ) (k : ℕ) :
    mcSubsampleLeProb g_t B lam k =
      have := Classical.decPred (fun C : Finset (EuclideanSpace ℝ (Fin d)) ↦
        sampledMaxCosine g_t C ≤ lam)
      (((B.powersetCard k).filter (fun C ↦ sampledMaxCosine g_t C ≤ lam)).card : ℝ) /
        ((B.powersetCard k).card : ℝ) := by rfl

/-- Sum-average representation of `mcSubsampleLeProb`. -/
theorem mcSubsampleLeProb_eq_avg (g_t : EuclideanSpace ℝ (Fin d))
    (B : Finset (EuclideanSpace ℝ (Fin d))) (lam : ℝ) (k : ℕ) :
    mcSubsampleLeProb g_t B lam k =
      (1 / ((B.powersetCard k).card : ℝ)) *
        ∑ C ∈ B.powersetCard k,
          have := Classical.dec (sampledMaxCosine g_t C ≤ lam)
          if sampledMaxCosine g_t C ≤ lam then (1 : ℝ) else 0 := by
  classical
  rw [mcSubsampleLeProb_def]
  convert (one_div_mul_eq_div ((B.powersetCard k).card : ℝ)
    (((B.powersetCard k).filter (fun C ↦ sampledMaxCosine g_t C ≤ lam)).card : ℝ)).symm using 2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- For `k ≤ B.card`, `mcSubsampleLeProb g_t B lam k` lies in `[0, 1]`. -/
theorem mcSubsampleLeProb_mem_Icc (g_t : EuclideanSpace ℝ (Fin d))
    (B : Finset (EuclideanSpace ℝ (Fin d))) (lam : ℝ) {k : ℕ} (hk : k ≤ B.card) :
    mcSubsampleLeProb g_t B lam k ∈ Set.Icc 0 1 := by
  classical
  have hpos : (0 : ℝ) < ((B.powersetCard k).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.powersetCard_nonempty.mpr hk))
  rw [mcSubsampleLeProb_eq_avg, one_div_mul_eq_div]
  refine ⟨div_nonneg (Finset.sum_nonneg fun C _ ↦ by split_ifs <;> norm_num) (le_of_lt hpos), ?_⟩
  rw [div_le_one hpos]
  calc ∑ C ∈ B.powersetCard k, (if sampledMaxCosine g_t C ≤ lam then (1 : ℝ) else 0)
      ≤ ∑ _C ∈ B.powersetCard k, (1 : ℝ) :=
        Finset.sum_le_sum fun C _ ↦ by split_ifs <;> norm_num
    _ = ((B.powersetCard k).card : ℝ) := by simp

/-- Monotone increase of projection/discard probability under smaller subsample size
(`acl_latex.tex:593-595`, `600`): for `k₁ ≤ k₂ ≤ B.card`, the fraction of `k₁`-subsets with
`sampledMaxCosine g_t C ≤ lam` is at least the fraction of `k₂`-subsets with
`sampledMaxCosine g_t C ≤ lam`. -/
theorem mcProjectOrDiscardCount_anti (g_t : EuclideanSpace ℝ (Fin d))
    (B : Finset (EuclideanSpace ℝ (Fin d))) (lam : ℝ) {k₁ k₂ : ℕ}
    (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ B.card) :
    mcSubsampleLeProb g_t B lam k₂ ≤ mcSubsampleLeProb g_t B lam k₁ := by
  classical
  rw [mcSubsampleLeProb_eq_avg, mcSubsampleLeProb_eq_avg]
  let ind : Finset (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun C ↦ if sampledMaxCosine g_t C ≤ lam then (1 : ℝ) else 0
  have hneg := powersetCard_avg_le_of_subset_mono B hk₁₂ hk₂ (fun C ↦ -ind C)
    fun C₁ _ C₂ _ hsub ↦ by
      simp only [ind, neg_le_neg_iff]
      split_ifs with h₁ h₂
      · exact le_rfl
      · exact False.elim (h₂ (le_trans (sampledMaxCosine_le_of_subset g_t hsub) h₁))
      · norm_num
      · exact le_rfl
  simp only [ind, Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff] at hneg
  exact hneg

end MonteCarloConservativeness

/-! ### Joint Multi-Regime Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint witness in `ℝ^2` with `B = {e_0, e_1}`, `C = {e_0} ⊆ B`, `lamProj = 0`,
`lamAccept = 1 / 2`, `g_accept = e_0`, and `g_proj = 5 • e_0 + 12 • e_1` (`‖g_proj‖ = 13`):
`g_accept` is accepted (`s_t = 1 > 1 / 2`), `g_proj` is projected (`s_t = 5 / 13 ∈ (0, 1 / 2]`)
with zero interference risk, and `sampledMaxCosine g_proj C = 5 / 13 < 12 / 13 =
sampledMaxCosine g_proj B` (and `mcExpectedMaxCosine g_proj B 1 < sampledMaxCosine g_proj B`). -/
theorem exists_sfao_joint_witness_fin2 :
    ∃ (B C : Finset (EuclideanSpace ℝ (Fin 2)))
      (g_accept g_proj : EuclideanSpace ℝ (Fin 2)),
      C.Nonempty ∧ C ⊆ B ∧
        (1 / 2 : ℝ) < sampledMaxCosine g_accept C ∧
        sfaoDirection B C 0 (1 / 2) g_accept = g_accept ∧
        sfaoDirection B C 0 (1 / 2) g_accept ≠ 0 ∧
        0 < sampledMaxCosine g_proj C ∧ sampledMaxCosine g_proj C ≤ 1 / 2 ∧
        sfaoDirection B C 0 (1 / 2) g_proj =
          orthComplProj (Submodule.span ℝ (B : Set (EuclideanSpace ℝ (Fin 2)))) g_proj ∧
        interferenceRisk (sfaoDirection B C 0 (1 / 2) g_proj) B = 0 ∧
        sampledMaxCosine g_proj C < sampledMaxCosine g_proj B ∧
        mcExpectedMaxCosine g_proj B 1 < sampledMaxCosine g_proj B := by
  classical
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let B : Finset (EuclideanSpace ℝ (Fin 2)) := {e0, e1}
  let C : Finset (EuclideanSpace ℝ (Fin 2)) := {e0}
  let g_proj : EuclideanSpace ℝ (Fin 2) := (5 : ℝ) • e0 + (12 : ℝ) • e1
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e0] at h0
  have he01 : ⟪e0, e1⟫_ℝ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have he10 : ⟪e1, e0⟫_ℝ = 0 := by rw [real_inner_comm, he01]
  have he00 : ⟪e0, e0⟫_ℝ = 1 := by simp [e0]
  have he11 : ⟪e1, e1⟫_ℝ = 1 := by simp [e1]
  have hnorm_e0 : ‖e0‖ = 1 := by simp [e0]
  have hnorm_e1 : ‖e1‖ = 1 := by simp [e1]
  have hnorm_g : ‖g_proj‖ = 13 := by
    have hsq : ‖g_proj‖ ^ 2 = 13 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [g_proj, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, he00, he01, he10, he11]
      norm_num
    nlinarith [norm_nonneg g_proj]
  have hcos0 : cosineSim g_proj e0 = 5 / 13 := by
    have hin : ⟪g_proj, e0⟫_ℝ = 5 := by
      simp only [g_proj, inner_add_left, inner_smul_left, RCLike.conj_to_real, he00, he10]
      norm_num
    rw [cosineSim_def, hin, hnorm_g, hnorm_e0, mul_one]
  have hcos1 : cosineSim g_proj e1 = 12 / 13 := by
    have hin : ⟪g_proj, e1⟫_ℝ = 12 := by
      simp only [g_proj, inner_add_left, inner_smul_left, RCLike.conj_to_real, he01, he11]
      norm_num
    rw [cosineSim_def, hin, hnorm_g, hnorm_e1, mul_one]
  have hsC : sampledMaxCosine g_proj C = 5 / 13 := by
    rw [sampledMaxCosine_singleton, hcos0]
  have hsB : sampledMaxCosine g_proj B = 12 / 13 := by
    refine le_antisymm ?_ ?_
    · rw [sampledMaxCosine_le_iff g_proj ⟨e0, by simp [B]⟩]
      intro g hg
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> linarith
    · have hle := le_sampledMaxCosine_of_mem g_proj (C := B) (g := e1) (by simp [B])
      linarith
  have hCB : C ⊆ B := fun g hg ↦ by
    simp only [C, Finset.mem_singleton] at hg
    subst hg
    simp [B]
  have hcardB : 1 ≤ B.card := Finset.card_pos.mpr ⟨e0, by simp [B]⟩
  have hC_mem_pow : C ∈ B.powersetCard 1 :=
    Finset.mem_powersetCard.mpr ⟨hCB, Finset.card_singleton e0⟩
  refine ⟨B, C, e0, g_proj, Finset.singleton_nonempty e0, hCB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sampledMaxCosine_singleton, cosineSim_self he0_ne]
    norm_num
  · refine sfaoDirection_of_accept ?_
    rw [sampledMaxCosine_singleton, cosineSim_self he0_ne]
    norm_num
  · rw [sfaoDirection_of_accept (by
      rw [sampledMaxCosine_singleton, cosineSim_self he0_ne]; norm_num)]
    exact he0_ne
  · linarith [hsC]
  · linarith [hsC]
  · exact sfaoDirection_of_project (by linarith [hsC]) (by linarith [hsC])
  · exact (interferenceRisk_sfaoDirection_project_eq_zero hCB
      (by linarith [hsC]) (by linarith [hsC])).2.1
  · linarith [hsC, hsB]
  · exact mcExpectedMaxCosine_lt_full_of_exists_lt g_proj B hcardB
      ⟨C, hC_mem_pow, by linarith [hsC, hsB]⟩

/-- Witness in `ℝ^3` where `sfaoDirection` in the project region produces a nonzero projected
direction `12 • e_2` strictly distinct from `g_proj = 3 • e_0 + 4 • e_1 + 12 • e_2` while
achieving zero interference risk on `B = {e_0, e_1}` and strict subsampling conservativeness
`sampledMaxCosine g_proj C = 3 / 13 < 4 / 13 = sampledMaxCosine g_proj B`. -/
theorem exists_sfao_nontrivial_proj_witness_fin3 :
    ∃ (B C : Finset (EuclideanSpace ℝ (Fin 3))) (g_proj : EuclideanSpace ℝ (Fin 3)),
      C.Nonempty ∧ C ⊆ B ∧
        0 < sampledMaxCosine g_proj C ∧ sampledMaxCosine g_proj C ≤ 1 / 2 ∧
        sfaoDirection B C 0 (1 / 2) g_proj ≠ 0 ∧
        sfaoDirection B C 0 (1 / 2) g_proj ≠ g_proj ∧
        interferenceRisk (sfaoDirection B C 0 (1 / 2) g_proj) B = 0 ∧
        sampledMaxCosine g_proj C < sampledMaxCosine g_proj B := by
  classical
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let B : Finset (EuclideanSpace ℝ (Fin 3)) := {e0, e1}
  let C : Finset (EuclideanSpace ℝ (Fin 3)) := {e0}
  let g_proj : EuclideanSpace ℝ (Fin 3) := (3 : ℝ) • e0 + (4 : ℝ) • e1 + (12 : ℝ) • e2
  have he01 : ⟪e0, e1⟫_ℝ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have he02 : ⟪e0, e2⟫_ℝ = 0 := by simp [e0, e2, EuclideanSpace.inner_single_left]
  have he12 : ⟪e1, e2⟫_ℝ = 0 := by simp [e1, e2, EuclideanSpace.inner_single_left]
  have he10 : ⟪e1, e0⟫_ℝ = 0 := by rw [real_inner_comm, he01]
  have he20 : ⟪e2, e0⟫_ℝ = 0 := by rw [real_inner_comm, he02]
  have he21 : ⟪e2, e1⟫_ℝ = 0 := by rw [real_inner_comm, he12]
  have he00 : ⟪e0, e0⟫_ℝ = 1 := by simp [e0]
  have he11 : ⟪e1, e1⟫_ℝ = 1 := by simp [e1]
  have he22 : ⟪e2, e2⟫_ℝ = 1 := by simp [e2]
  have hnorm_g : ‖g_proj‖ = 13 := by
    have hsq : ‖g_proj‖ ^ 2 = 13 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [g_proj, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, he00, he01, he02, he10, he11, he12, he20, he21, he22]
      norm_num
    nlinarith [norm_nonneg g_proj]
  have hcos0 : cosineSim g_proj e0 = 3 / 13 := by
    have hin : ⟪g_proj, e0⟫_ℝ = 3 := by
      simp only [g_proj, inner_add_left, inner_smul_left, RCLike.conj_to_real, he00, he10, he20]
      norm_num
    have hn0 : ‖e0‖ = 1 := by simp [e0]
    rw [cosineSim_def, hin, hnorm_g, hn0, mul_one]
  have hcos1 : cosineSim g_proj e1 = 4 / 13 := by
    have hin : ⟪g_proj, e1⟫_ℝ = 4 := by
      simp only [g_proj, inner_add_left, inner_smul_left, RCLike.conj_to_real, he01, he11, he21]
      norm_num
    have hn1 : ‖e1‖ = 1 := by simp [e1]
    rw [cosineSim_def, hin, hnorm_g, hn1, mul_one]
  have hsC : sampledMaxCosine g_proj C = 3 / 13 := by
    rw [sampledMaxCosine_singleton, hcos0]
  have hsB : sampledMaxCosine g_proj B = 4 / 13 := by
    refine le_antisymm ?_ ?_
    · rw [sampledMaxCosine_le_iff g_proj ⟨e0, by simp [B]⟩]
      intro g hg
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> linarith
    · have hle := le_sampledMaxCosine_of_mem g_proj (C := B) (g := e1) (by simp [B])
      linarith
  have hCB : C ⊆ B := fun g hg ↦ by
    simp only [C, Finset.mem_singleton] at hg
    subst hg
    simp [B]
  have horth_eq : orthComplProj (Submodule.span ℝ (B : Set (EuclideanSpace ℝ (Fin 3)))) g_proj =
      (12 : ℝ) • e2 := by
    let S := Submodule.span ℝ (B : Set (EuclideanSpace ℝ (Fin 3)))
    let p : EuclideanSpace ℝ (Fin 3) := (3 : ℝ) • e0 + (4 : ℝ) • e1
    have hp_mem : p ∈ S := S.add_mem
      (S.smul_mem 3 (Submodule.subset_span (by simp [B])))
      (S.smul_mem 4 (Submodule.subset_span (by simp [B])))
    have hdiff : g_proj - p = (12 : ℝ) • e2 := by
      simp [g_proj, p]
    have hperp : (12 : ℝ) • e2 ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        simp only [B, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> simp [inner_smul_right, he02, he12]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
    have hproj : S.starProjection g_proj = p := by
      have hsplit : g_proj = p + (12 : ℝ) • e2 := by simp [g_proj, p]
      have hstar : S.starProjection g_proj =
          S.starProjection p + S.starProjection ((12 : ℝ) • e2) := by
        conv_lhs => rw [hsplit, map_add]
      have hker : (12 : ℝ) • e2 ∈ S.starProjection.ker := by
        rw [S.ker_starProjection]
        exact hperp
      have hzero : S.starProjection ((12 : ℝ) • e2) = 0 := hker
      rw [hstar, Submodule.starProjection_eq_self_iff.mpr hp_mem, hzero, add_zero]
    rw [orthComplProj_apply, hproj, hdiff]
  have hdir : sfaoDirection B C 0 (1 / 2) g_proj = (12 : ℝ) • e2 := by
    rw [sfaoDirection_of_project (by linarith [hsC]) (by linarith [hsC]), horth_eq]
  refine ⟨B, C, g_proj, Finset.singleton_nonempty e0, hCB,
    by linarith [hsC], by linarith [hsC], ?_, ?_, ?_, by linarith [hsC, hsB]⟩
  · rw [hdir]
    intro h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp [e2] at h2
  · rw [hdir]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [g_proj, e0, e1, e2] at h0
  · exact (interferenceRisk_sfaoDirection_project_eq_zero hCB
      (by linarith [hsC]) (by linarith [hsC])).2.1

end NonVacuity

end Papers.arxiv_2603_26671
