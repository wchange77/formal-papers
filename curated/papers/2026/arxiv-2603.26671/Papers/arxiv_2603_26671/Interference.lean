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

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continual Learning Metrics, Gradient Interference, and First-Order Safety

Formalization of Sections 2.1–2.3 and Appendix A.5 of Singh et al.,
"Mitigating Forgetting in Continual Learning with Selective Gradient Projection"
(`arXiv:2603.26671v1`).

## Main declarations

* `Papers.arxiv_2603_26671.taskForgetting`, `avgForgetting`, `plasticityStabilityMeasure`:
  continual-learning forgetting and plasticity-stability metrics with basic nonnegativity bounds.
* `Papers.arxiv_2603_26671.interferenceRisk`: hinge interference risk
  `max_{g ∈ G} max (-⟪g, u⟫_ℝ) 0` and characterization of zero interference risk.
* `Papers.arxiv_2603_26671.feasibilityCone`, `ineqProj`: polyhedral feasibility cone,
  existence/uniqueness of the inequality-constrained projection QP, and a witness showing its
  solution need not be orthogonal to `span G`.
* `Papers.arxiv_2603_26671.orthComplProj`: orthogonal complement projector `I - P_S`, uniqueness
  for the equality-constrained projection QP, OGD formula under pairwise orthogonality, and a
  non-orthogonal counterexample.
* `Papers.arxiv_2603_26671.first_order_taylor_loss_expansion`,
  `first_order_safety_orthComplProj`: first-order Taylor expansion of task loss and Proposition 1
  showing `Δ L_i(η) = O(η ^ 2)` when `∇ L_i(θ) ∈ S`.

## Source correspondence

* Section 2.1 (`acl_latex.tex:175-191`) & Appendix A.5 (`acl_latex.tex:994-1000`):
  `taskForgetting`, `avgForgetting`, `plasticityStabilityMeasure`.
* Section 2.2, Eqs. (1)–(5) (`acl_latex.tex:290-337`): `interferenceRisk`, `feasibilityCone`,
  `ineqProj`, `orthComplProj`, `first_order_taylor_loss_expansion`.
* Proposition 1 (`acl_latex.tex:339-344`): `first_order_safety_orthComplProj`.
* Section 2.3 (`acl_latex.tex:350-354`): `ogdProjFormula`,
  `orthComplProj_span_eq_ogdProjFormula_of_orthogonal`, `exists_ogdProjFormula_ne_orthComplProj`.

## Formalization Notes

* Section 2.3 (`acl_latex.tex:350-354`) states `Proj_{S^⊥}(g_t) = g_t - ∑ (g_t^T g_i / ‖g_i‖^2) g_i`
  for `S = span {g_1, ..., g_N}` without requiring pairwise orthogonality (and nonzero norms) of
  `{g_i}`; see `exists_ogdProjFormula_ne_orthComplProj` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_26671

open scoped InnerProductSpace Topology

/-! ### Continual Learning Metrics (Section 2.1 & Appendix A.5) -/

section Metrics

/-- Forgetting on task `i` after training sequentially on `T > 0` tasks:
`max_{t < T} a i t - a i (T - 1)`. -/
def taskForgetting {T : ℕ} (hT : 0 < T) (a : Fin T → Fin T → ℝ) (i : Fin T) : ℝ :=
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  Finset.univ.sup' Finset.univ_nonempty (fun t ↦ a i t) - a i ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩

/-- Definitional expansion of `taskForgetting`. -/
theorem taskForgetting_def {T : ℕ} (hT : 0 < T) (a : Fin T → Fin T → ℝ) (i : Fin T) :
    taskForgetting hT a i =
      Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (fun t ↦ a i t) -
        a i ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ := by rfl

/-- Task forgetting is always nonnegative. -/
theorem taskForgetting_nonneg {T : ℕ} (hT : 0 < T) (a : Fin T → Fin T → ℝ) (i : Fin T) :
    0 ≤ taskForgetting hT a i := by
  rw [taskForgetting_def, sub_nonneg]
  exact Finset.le_sup' (fun t ↦ a i t) (Finset.mem_univ ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩)

/-- Average forgetting across the first `T - 1` tasks for `1 < T`:
`(1 / (T - 1)) * ∑ i < T - 1, taskForgetting hT a i`. -/
noncomputable def avgForgetting {T : ℕ} (hT : 1 < T) (a : Fin T → Fin T → ℝ) : ℝ :=
  (1 / ((T - 1 : ℕ) : ℝ)) *
    ∑ i : Fin (T - 1),
      taskForgetting (lt_trans Nat.zero_lt_one hT) a (Fin.castLE (Nat.sub_le T 1) i)

/-- Definitional expansion of `avgForgetting`. -/
theorem avgForgetting_def {T : ℕ} (hT : 1 < T) (a : Fin T → Fin T → ℝ) :
    avgForgetting hT a =
      (1 / ((T - 1 : ℕ) : ℝ)) *
        ∑ i : Fin (T - 1),
          taskForgetting (lt_trans Nat.zero_lt_one hT) a (Fin.castLE (Nat.sub_le T 1) i) := by
  rfl

/-- Average forgetting is nonnegative. -/
theorem avgForgetting_nonneg {T : ℕ} (hT : 1 < T) (a : Fin T → Fin T → ℝ) :
    0 ≤ avgForgetting hT a := by
  rw [avgForgetting_def]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun i _ ↦ taskForgetting_nonneg _ a _

/-- Plasticity-Stability Measure (Appendix A.5): `PSM = (A_final + A_avg) / 2`. -/
noncomputable def plasticityStabilityMeasure (aFinal aAvg : ℝ) : ℝ :=
  (aFinal + aAvg) / 2

/-- Definitional expansion of `plasticityStabilityMeasure`. -/
theorem plasticityStabilityMeasure_def (aFinal aAvg : ℝ) :
    plasticityStabilityMeasure aFinal aAvg = (aFinal + aAvg) / 2 := by rfl

/-- When both final and average accuracies lie in `[0, 1]`, `PSM` also lies in `[0, 1]`. -/
theorem plasticityStabilityMeasure_mem_Icc {aFinal aAvg : ℝ}
    (hf : aFinal ∈ Set.Icc 0 1) (ha : aAvg ∈ Set.Icc 0 1) :
    plasticityStabilityMeasure aFinal aAvg ∈ Set.Icc 0 1 := by
  rw [plasticityStabilityMeasure_def]
  exact ⟨by linarith [hf.1, ha.1], by linarith [hf.2, ha.2]⟩

end Metrics

/-! ### Interference Risk and Polyhedral Feasibility Cone (Section 2.2) -/

section InterferenceRisk

variable {d : ℕ}

/-- Interference risk `R(u; G) = max_{g ∈ G} (-⟪g, u⟫_ℝ)_+` of update direction `u` against a
finite set `G` of stored directions (vanishing on the empty set). -/
noncomputable def interferenceRisk (u : EuclideanSpace ℝ (Fin d))
    (G : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  if hG : G.Nonempty then G.sup' hG (fun g ↦ max (-⟪g, u⟫_ℝ) 0) else 0

/-- Definitional expansion of `interferenceRisk`. -/
theorem interferenceRisk_def (u : EuclideanSpace ℝ (Fin d))
    (G : Finset (EuclideanSpace ℝ (Fin d))) :
    interferenceRisk u G =
      if hG : G.Nonempty then G.sup' hG (fun g ↦ max (-⟪g, u⟫_ℝ) 0) else 0 := by rfl

@[simp, grind =]
theorem interferenceRisk_empty (u : EuclideanSpace ℝ (Fin d)) :
    interferenceRisk u ∅ = 0 := by
  simp [interferenceRisk_def]

/-- Explicit supremum expression for `interferenceRisk` on nonempty sets. -/
theorem interferenceRisk_of_nonempty (u : EuclideanSpace ℝ (Fin d))
    {G : Finset (EuclideanSpace ℝ (Fin d))} (hG : G.Nonempty) :
    interferenceRisk u G = G.sup' hG (fun g ↦ max (-⟪g, u⟫_ℝ) 0) := by
  rw [interferenceRisk_def]
  split_ifs
  rfl

/-- Interference risk is always nonnegative. -/
theorem interferenceRisk_nonneg (u : EuclideanSpace ℝ (Fin d))
    (G : Finset (EuclideanSpace ℝ (Fin d))) : 0 ≤ interferenceRisk u G := by
  by_cases hG : G.Nonempty
  · rw [interferenceRisk_of_nonempty u hG]
    obtain ⟨g, hg⟩ := hG
    exact le_trans (le_max_right (-⟪g, u⟫_ℝ) 0)
      (Finset.le_sup' (fun g ↦ max (-⟪g, u⟫_ℝ) 0) hg)
  · simp [interferenceRisk_def, hG]

@[simp, grind =]
theorem interferenceRisk_zero (G : Finset (EuclideanSpace ℝ (Fin d))) :
    interferenceRisk (0 : EuclideanSpace ℝ (Fin d)) G = 0 := by
  by_cases hG : G.Nonempty
  · rw [interferenceRisk_of_nonempty _ hG]
    refine le_antisymm (Finset.sup'_le hG _ fun g _ ↦ by simp) ?_
    obtain ⟨g, hg⟩ := hG
    have hle := Finset.le_sup' (fun g ↦ max (-⟪g, (0 : EuclideanSpace ℝ (Fin d))⟫_ℝ) 0) hg
    simpa using hle
  · simp [interferenceRisk_def, hG]

/-- Every stored direction `g ∈ G` contributes a lower bound `max (-⟪g, u⟫_ℝ) 0` to the
interference risk. -/
theorem le_interferenceRisk_of_mem {u g : EuclideanSpace ℝ (Fin d)}
    {G : Finset (EuclideanSpace ℝ (Fin d))} (hg : g ∈ G) :
    max (-⟪g, u⟫_ℝ) 0 ≤ interferenceRisk u G := by
  rw [interferenceRisk_of_nonempty u ⟨g, hg⟩]
  exact Finset.le_sup' (fun g ↦ max (-⟪g, u⟫_ℝ) 0) hg

/-- Upper-bound characterization of `interferenceRisk u G ≤ r` for `0 ≤ r`. -/
theorem interferenceRisk_le_iff {u : EuclideanSpace ℝ (Fin d)}
    {G : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : 0 ≤ r) :
    interferenceRisk u G ≤ r ↔ ∀ g ∈ G, -⟪g, u⟫_ℝ ≤ r := by
  by_cases hG : G.Nonempty
  · rw [interferenceRisk_of_nonempty u hG, Finset.sup'_le_iff]
    refine ⟨fun h g hg ↦ le_trans (le_max_left _ _) (h g hg), fun h g hg ↦ max_le (h g hg) hr⟩
  · simp only [Finset.not_nonempty_iff_eq_empty] at hG
    subst hG
    simp [hr]

/-- Interference risk vanishes if and only if `0 ≤ ⟪g, u⟫_ℝ` for all `g ∈ G`. -/
theorem interferenceRisk_eq_zero_iff {u : EuclideanSpace ℝ (Fin d)}
    {G : Finset (EuclideanSpace ℝ (Fin d))} :
    interferenceRisk u G = 0 ↔ ∀ g ∈ G, 0 ≤ ⟪g, u⟫_ℝ := by
  have hle : interferenceRisk u G = 0 ↔ interferenceRisk u G ≤ 0 :=
    ⟨le_of_eq, fun h ↦ le_antisymm h (interferenceRisk_nonneg u G)⟩
  rw [hle, interferenceRisk_le_iff le_rfl]
  refine ⟨fun h g hg ↦ neg_nonpos.mp (h g hg), fun h g hg ↦ neg_nonpos.mpr (h g hg)⟩

/-- Interference risk is monotone with respect to subset inclusion of stored directions. -/
theorem interferenceRisk_mono (u : EuclideanSpace ℝ (Fin d))
    {G₁ G₂ : Finset (EuclideanSpace ℝ (Fin d))} (h : G₁ ⊆ G₂) :
    interferenceRisk u G₁ ≤ interferenceRisk u G₂ := by
  by_cases hG₁ : G₁.Nonempty
  · rw [interferenceRisk_of_nonempty u hG₁]
    exact Finset.sup'_le hG₁ _ fun g hg ↦ le_interferenceRisk_of_mem (h hg)
  · simp only [Finset.not_nonempty_iff_eq_empty] at hG₁
    subst hG₁
    rw [interferenceRisk_empty]
    exact interferenceRisk_nonneg u G₂

/-- Interference risk is positively homogeneous of degree `1` in `u`. -/
theorem interferenceRisk_smul {u : EuclideanSpace ℝ (Fin d)}
    (G : Finset (EuclideanSpace ℝ (Fin d))) {c : ℝ} (hc : 0 ≤ c) :
    interferenceRisk (c • u) G = c * interferenceRisk u G := by
  by_cases hG : G.Nonempty
  · rw [interferenceRisk_of_nonempty _ hG, interferenceRisk_of_nonempty _ hG]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hG _ fun g hg ↦ ?_
      have hmax : max (-⟪g, c • u⟫_ℝ) 0 = c * max (-⟪g, u⟫_ℝ) 0 := by
        rw [inner_smul_right, show -(c * ⟪g, u⟫_ℝ) = c * (-⟪g, u⟫_ℝ) by ring,
          mul_max_of_nonneg _ _ hc, mul_zero]
      rw [hmax]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun g ↦ max (-⟪g, u⟫_ℝ) 0) hg) hc
    · rcases eq_or_lt_of_le hc with rfl | hpos
      · obtain ⟨g, hg⟩ := hG
        have hle := Finset.le_sup'
          (fun g ↦ max (-⟪g, (0 : ℝ) • u⟫_ℝ) 0) hg
        simpa using hle
      · rw [← le_div_iff₀' hpos]
        refine Finset.sup'_le hG _ fun g hg ↦ ?_
        rw [le_div_iff₀' hpos]
        have hle := Finset.le_sup' (fun g ↦ max (-⟪g, c • u⟫_ℝ) 0) hg
        have hmax : max (-⟪g, c • u⟫_ℝ) 0 = c * max (-⟪g, u⟫_ℝ) 0 := by
          rw [inner_smul_right, show -(c * ⟪g, u⟫_ℝ) = c * (-⟪g, u⟫_ℝ) by ring,
            mul_max_of_nonneg _ _ hc, mul_zero]
        rwa [← hmax]
  · simp only [Finset.not_nonempty_iff_eq_empty] at hG
    subst hG
    simp

/-- Convex feasibility cone `C = {u | ∀ g ∈ G, 0 ≤ ⟪g, u⟫_ℝ}` of non-interfering directions. -/
def feasibilityCone (G : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ g ∈ G, 0 ≤ ⟪g, u⟫_ℝ}

/-- Membership characterization for `feasibilityCone`. -/
@[simp, grind =]
theorem mem_feasibilityCone_iff {G : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ feasibilityCone G ↔ ∀ g ∈ G, 0 ≤ ⟪g, u⟫_ℝ := by rfl

/-- Zero always belongs to `feasibilityCone G`. -/
theorem zero_mem_feasibilityCone (G : Set (EuclideanSpace ℝ (Fin d))) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ feasibilityCone G := by
  intro g _
  simp

/-- `feasibilityCone G` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_feasibilityCone (G : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed (feasibilityCone G) := by
  have heq : feasibilityCone G = ⋂ g ∈ G, {u : EuclideanSpace ℝ (Fin d) | 0 ≤ ⟪g, u⟫_ℝ} := by
    ext u
    simp
  rw [heq]
  refine isClosed_biInter fun g _ ↦ ?_
  exact isClosed_le continuous_const (continuous_const.inner continuous_id)

/-- `feasibilityCone G` is complete in `EuclideanSpace ℝ (Fin d)`. -/
theorem isComplete_feasibilityCone (G : Set (EuclideanSpace ℝ (Fin d))) :
    IsComplete (feasibilityCone G) :=
  (isClosed_feasibilityCone G).isComplete

/-- `feasibilityCone G` is convex. -/
theorem convex_feasibilityCone (G : Set (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (feasibilityCone G) := by
  intro x hx y hy a b ha hb _ g hg
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  exact add_nonneg (mul_nonneg ha (hx g hg)) (mul_nonneg hb (hy g hg))

/-- Inequality-constrained Euclidean projection onto the polyhedral feasibility cone
(Eq. (3) in `acl_latex.tex`). -/
noncomputable def ineqProj (G : Set (EuclideanSpace ℝ (Fin d)))
    (g_t : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  GameTheory.hilbertProjection (feasibilityCone G) ⟨0, zero_mem_feasibilityCone G⟩
    (isComplete_feasibilityCone G) (convex_feasibilityCone G) g_t

/-- Definitional expansion of `ineqProj`. -/
theorem ineqProj_def (G : Set (EuclideanSpace ℝ (Fin d))) (g_t : EuclideanSpace ℝ (Fin d)) :
    ineqProj G g_t =
      GameTheory.hilbertProjection (feasibilityCone G) ⟨0, zero_mem_feasibilityCone G⟩
        (isComplete_feasibilityCone G) (convex_feasibilityCone G) g_t := by rfl

/-- `ineqProj G g_t` lies in `feasibilityCone G`. -/
theorem ineqProj_mem_feasibilityCone (G : Set (EuclideanSpace ℝ (Fin d)))
    (g_t : EuclideanSpace ℝ (Fin d)) :
    ineqProj G g_t ∈ feasibilityCone G := by
  exact GameTheory.hilbertProjection_mem _ _ _ _ _

/-- `ineqProj G g_t` is the unique global minimizer of `(1 / 2) * ‖u - g_t‖ ^ 2` over
`feasibilityCone G`. -/
theorem ineqProj_isUniqueMinOn (G : Set (EuclideanSpace ℝ (Fin d)))
    (g_t : EuclideanSpace ℝ (Fin d)) :
    (∀ u ∈ feasibilityCone G, (1 / 2 : ℝ) * ‖ineqProj G g_t - g_t‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖u - g_t‖ ^ 2) ∧
      ∀ u ∈ feasibilityCone G,
        (1 / 2 : ℝ) * ‖u - g_t‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖ineqProj G g_t - g_t‖ ^ 2 →
          u = ineqProj G g_t := by
  let p := ineqProj G g_t
  have hvi : ∀ u ∈ feasibilityCone G, ⟪g_t - p, u - p⟫_ℝ ≤ 0 :=
    fun u hu ↦ GameTheory.inner_hilbertProjection_le_zero _ _ _ g_t hu
  have hidentity : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖u - g_t‖ ^ 2 = ‖p - g_t‖ ^ 2 + ‖u - p‖ ^ 2 - 2 * ⟪g_t - p, u - p⟫_ℝ := by
    intro u
    have hsplit : u - g_t = (u - p) - (g_t - p) := by abel
    rw [hsplit, norm_sub_sq_real, real_inner_comm (u - p) (g_t - p), norm_sub_rev g_t p]
    ring
  refine ⟨fun u hu ↦ ?_, fun u hu hle ↦ ?_⟩
  · have h1 := hvi u hu
    have hsq := hidentity u
    nlinarith [sq_nonneg ‖u - p‖]
  · have h1 := hvi u hu
    have hsq := hidentity u
    have hnorm : ‖u - p‖ ^ 2 = 0 := by
      have : ‖u - p‖ ^ 2 ≤ 0 := by linarith
      exact le_antisymm this (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- Solution of the inequality-constrained QP need not be orthogonal to `span G`
(`acl_latex.tex:323`): in `ℝ^2`, taking `G = {e_0}` and `g_t = e_0` gives `ineqProj G g_t = e_0`,
which is not in `(span G)ᗮ`. -/
theorem exists_ineqProj_not_mem_orthogonal :
    ∃ (G : Set (EuclideanSpace ℝ (Fin 2))) (g_t : EuclideanSpace ℝ (Fin 2)),
      ineqProj G g_t ∉ (Submodule.span ℝ G)ᗮ := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨{e0}, e0, ?_⟩
  have he0_mem : e0 ∈ feasibilityCone ({e0} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact real_inner_self_nonneg
  have hproj : ineqProj ({e0} : Set (EuclideanSpace ℝ (Fin 2))) e0 = e0 :=
    GameTheory.hilbertProjection_eq_self _ _ _ he0_mem
  rw [hproj, Submodule.mem_orthogonal]
  intro h
  have h0 := h e0 (Submodule.subset_span (Set.mem_singleton e0))
  have hnorm : ⟪e0, e0⟫_ℝ = 1 := by simp [e0]
  linarith

end InterferenceRisk

/-! ### Orthogonal Projection `I - P_S`, Equality QP, and OGD (Sections 2.2–2.3) -/

section OrthogonalProjection

variable {d : ℕ}

/-- Orthogonal complement projector `(I - P_S) : E →L[ℝ] E` onto `Sᗮ`. -/
noncomputable def orthComplProj (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - S.starProjection

/-- Definitional expansion of `orthComplProj`. -/
theorem orthComplProj_def (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    orthComplProj S = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - S.starProjection := by
  rfl

@[simp, grind =]
theorem orthComplProj_apply (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) :
    orthComplProj S v = v - S.starProjection v := by rfl

/-- `orthComplProj S` equals the orthogonal projection onto `Sᗮ`. -/
theorem orthComplProj_eq_orthogonal_starProjection
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    orthComplProj S = Sᗮ.starProjection := by
  exact (Submodule.starProjection_orthogonal S).symm

/-- `orthComplProj S v` lies in the orthogonal complement `Sᗮ`. -/
theorem orthComplProj_mem_orthogonal (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) :
    orthComplProj S v ∈ Sᗮ := by
  exact Submodule.sub_starProjection_mem_orthogonal v

/-- For every `g ∈ S`, `⟪g, orthComplProj S v⟫_ℝ = 0`. -/
theorem inner_orthComplProj_eq_zero {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d)} (hg : g ∈ S) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪g, orthComplProj S v⟫_ℝ = 0 := by
  exact (S.mem_orthogonal (orthComplProj S v)).mp (orthComplProj_mem_orthogonal S v) g hg

/-- Orthogonal projection `(I - P_S) g_t` with `S = span G` yields zero interference risk on `G`. -/
theorem interferenceRisk_orthComplProj_eq_zero
    (G : Finset (EuclideanSpace ℝ (Fin d))) (g_t : EuclideanSpace ℝ (Fin d)) :
    interferenceRisk (orthComplProj (Submodule.span ℝ (G : Set _)) g_t) G = 0 := by
  rw [interferenceRisk_eq_zero_iff]
  intro g hg
  rw [inner_orthComplProj_eq_zero (Submodule.subset_span hg)]

/-- Equality-constrained projection QP (Eqs. (4)–(5) in `acl_latex.tex`):
`orthComplProj (span G) g_t` is the unique global minimizer of `(1 / 2) * ‖u - g_t‖ ^ 2` over
`{u | ∀ g ∈ G, ⟪g, u⟫_ℝ = 0}`. -/
theorem orthComplProj_isUniqueMinOn_eq_zero
    (G : Set (EuclideanSpace ℝ (Fin d))) (g_t : EuclideanSpace ℝ (Fin d)) :
    let S := Submodule.span ℝ G
    let uStar := orthComplProj S g_t
    (∀ g ∈ G, ⟪g, uStar⟫_ℝ = 0) ∧
      (∀ u : EuclideanSpace ℝ (Fin d), (∀ g ∈ G, ⟪g, u⟫_ℝ = 0) →
        (1 / 2 : ℝ) * ‖uStar - g_t‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u - g_t‖ ^ 2) ∧
      (∀ u : EuclideanSpace ℝ (Fin d), (∀ g ∈ G, ⟪g, u⟫_ℝ = 0) →
        (1 / 2 : ℝ) * ‖u - g_t‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖uStar - g_t‖ ^ 2 → u = uStar) := by
  intro S uStar
  have huStar : uStar ∈ Sᗮ := orthComplProj_mem_orthogonal S g_t
  have hsub_orth : ∀ u : EuclideanSpace ℝ (Fin d), (∀ g ∈ G, ⟪g, u⟫_ℝ = 0) ↔ u ∈ Sᗮ := by
    intro u
    rw [Submodule.mem_orthogonal]
    refine ⟨fun h w hw ↦ ?_, fun h g hg ↦ h g (Submodule.subset_span hg)⟩
    induction hw using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hpyth : ∀ u ∈ Sᗮ, ‖u - g_t‖ ^ 2 = ‖u - uStar‖ ^ 2 + ‖uStar - g_t‖ ^ 2 := by
    intro u hu
    have hdiff_mem : u - uStar ∈ Sᗮ := Sᗮ.sub_mem hu huStar
    have hperp : uStar - g_t ∈ S := by
      have : uStar - g_t = -S.starProjection g_t := by
        simp [uStar, orthComplProj_apply]
      rw [this]
      exact S.neg_mem (S.starProjection_apply_mem g_t)
    have hinner : ⟪u - uStar, uStar - g_t⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (S.mem_orthogonal (u - uStar)).mp hdiff_mem _ hperp
    have hsplit : u - g_t = (u - uStar) + (uStar - g_t) := by abel
    rw [hsplit, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner]
  refine ⟨(hsub_orth uStar).mpr huStar, fun u hu ↦ ?_, fun u hu hle ↦ ?_⟩
  · rw [hpyth u ((hsub_orth u).mp hu)]
    nlinarith [sq_nonneg ‖u - uStar‖]
  · have h1 := hpyth u ((hsub_orth u).mp hu)
    have hnorm : ‖u - uStar‖ ^ 2 = 0 := by
      have : ‖u - uStar‖ ^ 2 ≤ 0 := by linarith
      exact le_antisymm this (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- OGD explicit sum formula from Section 2.3 (`acl_latex.tex:353`):
`g_t - ∑ i, (⟪g_t, g i⟫_ℝ / ‖g i‖ ^ 2) • g i`. -/
noncomputable def ogdProjFormula {N : ℕ} (g : Fin N → EuclideanSpace ℝ (Fin d))
    (g_t : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  g_t - ∑ i : Fin N, (⟪g_t, g i⟫_ℝ / ‖g i‖ ^ 2) • g i

/-- Definitional expansion of `ogdProjFormula`. -/
theorem ogdProjFormula_def {N : ℕ} (g : Fin N → EuclideanSpace ℝ (Fin d))
    (g_t : EuclideanSpace ℝ (Fin d)) :
    ogdProjFormula g g_t = g_t - ∑ i : Fin N, (⟪g_t, g i⟫_ℝ / ‖g i‖ ^ 2) • g i := by rfl

/-- When stored gradients `{g i}` are nonzero and pairwise orthogonal, `ogdProjFormula g g_t`
coincides with `orthComplProj (span (range g)) g_t`. -/
theorem orthComplProj_span_eq_ogdProjFormula_of_orthogonal {N : ℕ}
    {g : Fin N → EuclideanSpace ℝ (Fin d)} (hne : ∀ i, g i ≠ 0)
    (horth : Pairwise fun i j ↦ ⟪g i, g j⟫_ℝ = 0) (g_t : EuclideanSpace ℝ (Fin d)) :
    orthComplProj (Submodule.span ℝ (Set.range g)) g_t = ogdProjFormula g g_t := by
  let S := Submodule.span ℝ (Set.range g)
  let p : EuclideanSpace ℝ (Fin d) := ∑ i : Fin N, (⟪g_t, g i⟫_ℝ / ‖g i‖ ^ 2) • g i
  have hp_mem : p ∈ S := S.sum_mem fun i _ ↦ S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have hperp : g_t - p ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      rw [inner_sub_right, inner_sum]
      have hsum : ∑ i : Fin N, ⟪g j, (⟪g_t, g i⟫_ℝ / ‖g i‖ ^ 2) • g i⟫_ℝ = ⟪g j, g_t⟫_ℝ := by
        rw [Finset.sum_eq_single j]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq,
            div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne j))), real_inner_comm]
        · intro i _ hij
          rw [inner_smul_right, horth hij.symm, mul_zero]
        · intro hj
          exact False.elim (hj (Finset.mem_univ j))
      rw [hsum, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hproj : S.starProjection g_t = p := by
    have hsplit : g_t = p + (g_t - p) := by abel
    have hstar : S.starProjection g_t = S.starProjection p + S.starProjection (g_t - p) := by
      conv_lhs => rw [hsplit, map_add]
    have hker : g_t - p ∈ S.starProjection.ker := by
      rw [S.ker_starProjection]
      exact hperp
    have hzero : S.starProjection (g_t - p) = 0 := hker
    rw [hstar, Submodule.starProjection_eq_self_iff.mpr hp_mem, hzero, add_zero]
  rw [orthComplProj_apply, hproj, ogdProjFormula_def]

/-- Without pairwise orthogonality, `ogdProjFormula g g_t` need not equal
`orthComplProj (span g) g_t` (`acl_latex.tex:350-354`): in `ℝ^2` with `g 0 = e_0`,
`g 1 = e_0 + e_1`, `g_t = e_0`, the sum formula yields
`-(1/2)(e_0 + e_1) ≠ 0 = orthComplProj (span {e_0, e_0 + e_1}) e_0`. -/
theorem exists_ogdProjFormula_ne_orthComplProj :
    ∃ (g : Fin 2 → EuclideanSpace ℝ (Fin 2)) (g_t : EuclideanSpace ℝ (Fin 2)),
      (∀ i, g i ≠ 0) ∧
        ogdProjFormula g g_t ≠ orthComplProj (Submodule.span ℝ (Set.range g)) g_t := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e0, e0 + e1]
  refine ⟨g, e0, ?_, ?_⟩
  · intro i
    fin_cases i
    · intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [g, e0] at h0
    · intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [g, e0, e1] at h0
  · have hspan : Submodule.span ℝ (Set.range g) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = v 0 • g 0 + v 1 • (g 1 - g 0) := by
        ext i
        fin_cases i <;> simp [g, e0, e1]
      rw [hv]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.subset_span ⟨1, rfl⟩) (Submodule.subset_span ⟨0, rfl⟩)))
    have horth : orthComplProj (Submodule.span ℝ (Set.range g)) e0 = 0 := by
      rw [hspan, orthComplProj_apply, Submodule.starProjection_top,
        ContinuousLinearMap.id_apply, sub_self]
    rw [horth]
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    have he01 : ⟪e0, e1⟫_ℝ = 0 := by
      simp [e0, e1, EuclideanSpace.inner_single_left]
    have he10 : ⟪e1, e0⟫_ℝ = 0 := by
      rw [real_inner_comm, he01]
    have hge0 : ⟪e0, e0⟫_ℝ = 1 := by simp [e0]
    have hge01 : ⟪e0, e0 + e1⟫_ℝ = 1 := by
      rw [inner_add_right, hge0, he01, add_zero]
    have hnorm0 : ‖e0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hge0]
    have hnorm1 : ‖e0 + e1‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp only [hge0, he01, he10]
      have hge1 : ⟪e1, e1⟫_ℝ = 1 := by simp [e1]
      rw [hge1]
      norm_num
    simp only [ogdProjFormula_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      g, hge0, hge01, hnorm0, hnorm1, div_one] at h1
    simp [e0, e1] at h1

end OrthogonalProjection

/-! ### First-Order Taylor Expansion & Proposition 1 (Section 2.2) -/

section FirstOrderSafety

variable {d : ℕ}

private lemma contDiffAt_loss_line {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ u : EuclideanSpace ℝ (Fin d)} (hL : ContDiffAt ℝ 2 L θ) :
    ContDiffAt ℝ 2 (fun η : ℝ ↦ L (θ - η • u)) 0 := by
  have hline : ContDiff ℝ 2 (fun η : ℝ ↦ θ - η • u) :=
    contDiff_const.sub (contDiff_id.smul contDiff_const)
  have h0 : (fun η : ℝ ↦ θ - η • u) 0 = θ := by simp
  have hL0 : ContDiffAt ℝ 2 L ((fun η : ℝ ↦ θ - η • u) 0) := by
    simpa [h0] using hL
  exact hL0.comp 0 hline.contDiffAt

private lemma hasDerivAt_loss_line {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ u g : EuclideanSpace ℝ (Fin d)} (hgrad : HasGradientAt L g θ) :
    HasDerivAt (fun η : ℝ ↦ L (θ - η • u)) (-⟪g, u⟫_ℝ) 0 := by
  have hf : HasFDerivAt L (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g) θ :=
    hasGradientAt_iff_hasFDerivAt.mp hgrad
  have hline : HasDerivAt (fun η : ℝ ↦ θ - η • u) (-u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_sub θ
  have hf0 : HasFDerivAt L (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g)
      ((fun η : ℝ ↦ θ - η • u) 0) := by
    simpa using hf
  have hcomp : HasDerivAt (fun η : ℝ ↦ L (θ - η • u))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g) (-u)) 0 :=
    hf0.comp_hasDerivAt 0 hline
  simpa [InnerProductSpace.toDual_apply_apply, inner_neg_right] using hcomp

/-- Quantitative quadratic remainder bound for the first-order Taylor expansion of a `C^2` loss
`L` around `θ` along direction `u` (Eq. (1) in `acl_latex.tex:294-301`). -/
theorem first_order_taylor_loss_quadratic_bound {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ g u : EuclideanSpace ℝ (Fin d)} (hL : ContDiffAt ℝ 2 L θ) (hgrad : HasGradientAt L g θ) :
    ∃ r > 0, ∃ C ≥ 0, ∀ η : ℝ, |η| < r →
      |L (θ - η • u) - L θ + η * ⟪g, u⟫_ℝ| ≤ C * η ^ 2 := by
  let φ : ℝ → ℝ := fun η ↦ L (θ - η • u)
  have hφ : ContDiffAt ℝ 2 φ 0 := contDiffAt_loss_line hL
  have hφ0 : φ 0 = L θ := by simp [φ]
  have hφ_deriv0 : deriv φ 0 = -⟪g, u⟫_ℝ := (hasDerivAt_loss_line hgrad).deriv
  have hderiv_c1 : ContDiffAt ℝ 1 (deriv φ) 0 := hφ.derivWithin (m := 1) (by norm_num)
  have hderiv_diff : DifferentiableAt ℝ (deriv φ) 0 := hderiv_c1.differentiableAt (by norm_num)
  have hO : (fun t : ℝ ↦ deriv φ t - deriv φ 0) =O[𝓝 0] (fun t : ℝ ↦ t - 0) :=
    hderiv_diff.isBigO_sub
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨M, hM_ev⟩ := hO
  rw [Metric.eventually_nhds_iff] at hM_ev
  obtain ⟨s₂, hs₂, hM_ball⟩ := hM_ev
  have h1 : ContDiffAt ℝ 1 φ 0 := hφ.of_le (by norm_num)
  obtain ⟨s₁, hs₁, hball⟩ := Metric.eventually_nhds_iff.mp (h1.eventually (by simp))
  let r : ℝ := min s₁ s₂
  have hr : 0 < r := lt_min hs₁ hs₂
  let C : ℝ := max M 0
  have hC : 0 ≤ C := le_max_right M 0
  have h_all : ∀ t : ℝ, |t| < r →
      HasDerivAt φ (deriv φ t) t ∧ |deriv φ t - deriv φ 0| ≤ C * |t| := by
    intro t ht
    have ht1 : dist t 0 < s₁ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : dist t 0 < s₂ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le ht (min_le_right _ _)
    have hdiff : DifferentiableAt ℝ φ t := (hball ht1).differentiableAt (by norm_num)
    have hM := hM_ball ht2
    simp only [sub_zero, Real.norm_eq_abs] at hM
    exact ⟨hdiff.hasDerivAt,
      le_trans hM (mul_le_mul_of_nonneg_right (le_max_left M 0) (abs_nonneg t))⟩
  refine ⟨r, hr, C, hC, fun η hη ↦ ?_⟩
  let ψ : ℝ → ℝ := fun t ↦ φ t - φ 0 - deriv φ 0 * t
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_eq : ψ η = L (θ - η • u) - L θ + η * ⟪g, u⟫_ℝ := by
    change φ η - φ 0 - deriv φ 0 * η = L (θ - η • u) - L θ + η * ⟪g, u⟫_ℝ
    rw [hφ0, hφ_deriv0]
    ring
  rw [← hψ_eq]
  rcases lt_trichotomy η 0 with hneg | rfl | hpos
  · have hsub : Set.Icc η 0 ⊆ {t | |t| < r} := fun t ht ↦ by
      rw [Set.mem_Icc] at ht
      exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp hη).1 ht.1, lt_of_le_of_lt ht.2 hr⟩
    have hcont : ContinuousOn ψ (Set.Icc η 0) := fun t ht ↦
      (((h_all t (hsub ht)).1.sub_const _).sub
        ((hasDerivAt_id t).const_mul _)).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo η 0, HasDerivAt ψ (deriv φ t - deriv φ 0) t := fun t ht ↦ by
      have ht_mem : t ∈ Set.Icc η 0 := Set.Ioo_subset_Icc_self ht
      convert ((h_all t (hsub ht_mem)).1.sub_const (φ 0)).sub
        ((hasDerivAt_id t).const_mul (deriv φ 0)) using 1
      · rfl
      · ring
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ _ hneg hcont hderiv
    have hc_abs : |c| ≤ |η| := by
      rw [abs_of_neg (hc_mem.2), abs_of_neg hneg]
      linarith [hc_mem.1]
    have hc_bd : |deriv φ c - deriv φ 0| ≤ C * |η| :=
      le_trans (h_all c (hsub (Set.Ioo_subset_Icc_self hc_mem))).2
        (mul_le_mul_of_nonneg_left hc_abs hC)
    have hmul : ψ η = -(deriv φ c - deriv φ 0) * (-η) := by
      have hne : (0 : ℝ) - η ≠ 0 := by linarith
      rw [hψ0, zero_sub] at hc_eq
      field_simp [hne] at hc_eq
      linarith
    rw [hmul, abs_mul, abs_neg, abs_neg, abs_of_neg hneg]
    calc |deriv φ c - deriv φ 0| * (-η)
        ≤ (C * |η|) * (-η) := mul_le_mul_of_nonneg_right hc_bd (by linarith)
      _ = C * η ^ 2 := by rw [abs_of_neg hneg]; ring
  · simp [ψ]
  · have hsub : Set.Icc 0 η ⊆ {t | |t| < r} := fun t ht ↦ by
      rw [Set.mem_Icc] at ht
      exact abs_lt.mpr
        ⟨lt_of_lt_of_le (neg_lt_zero.mpr hr) ht.1, lt_of_le_of_lt ht.2 (abs_lt.mp hη).2⟩
    have hcont : ContinuousOn ψ (Set.Icc 0 η) := fun t ht ↦
      (((h_all t (hsub ht)).1.sub_const _).sub
        ((hasDerivAt_id t).const_mul _)).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo 0 η, HasDerivAt ψ (deriv φ t - deriv φ 0) t := fun t ht ↦ by
      have ht_mem : t ∈ Set.Icc 0 η := Set.Ioo_subset_Icc_self ht
      convert ((h_all t (hsub ht_mem)).1.sub_const (φ 0)).sub
        ((hasDerivAt_id t).const_mul (deriv φ 0)) using 1
      · rfl
      · ring
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ _ hpos hcont hderiv
    have hc_abs : |c| ≤ η := by
      rw [abs_of_pos hc_mem.1]
      exact hc_mem.2.le
    have hc_bd : |deriv φ c - deriv φ 0| ≤ C * η :=
      le_trans (h_all c (hsub (Set.Ioo_subset_Icc_self hc_mem))).2
        (mul_le_mul_of_nonneg_left hc_abs hC)
    have hmul : ψ η = (deriv φ c - deriv φ 0) * η := by
      have hne : η - 0 ≠ 0 := by linarith
      rw [hψ0, sub_zero, sub_zero] at hc_eq
      field_simp [hne] at hc_eq
      linarith
    rw [hmul, abs_mul, abs_of_pos hpos]
    calc |deriv φ c - deriv φ 0| * η
        ≤ (C * η) * η := mul_le_mul_of_nonneg_right hc_bd hpos.le
      _ = C * η ^ 2 := by ring

/-- First-order Taylor expansion of a `C^2` task loss `L` around `θ` along direction `u`
(Eq. (1) in `acl_latex.tex:294-301`):
`L (θ - η • u) - L θ + η * ⟪g, u⟫_ℝ = O(η ^ 2)` as `η → 0`. -/
theorem first_order_taylor_loss_expansion {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ g u : EuclideanSpace ℝ (Fin d)} (hL : ContDiffAt ℝ 2 L θ) (hgrad : HasGradientAt L g θ) :
    (fun η : ℝ ↦ L (θ - η • u) - L θ + η * ⟪g, u⟫_ℝ) =O[𝓝 0] (fun η : ℝ ↦ η ^ 2) := by
  obtain ⟨r, hr, C, _, hbd⟩ := first_order_taylor_loss_quadratic_bound (u := u) hL hgrad
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨r, hr, fun η hη ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hη
  simpa [Real.norm_eq_abs, abs_sq] using hbd η hη

/-- **Proposition 1 (First-order safety for represented tasks)** (`acl_latex.tex:339-344`):
if `u = orthComplProj S g_t`, then `⟪g, u⟫_ℝ = 0` for all `g ∈ S`, and for any `C^2` past task
loss `L_i` whose gradient `g_i` at `θ` belongs to `S`, `L_i (θ - η • u) - L_i θ = O(η ^ 2)` as
`η → 0` (together with an explicit quadratic bound near `0`). -/
theorem first_order_safety_orthComplProj {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (g_t : EuclideanSpace ℝ (Fin d)) :
    let u := orthComplProj S g_t
    (∀ g ∈ S, ⟪g, u⟫_ℝ = 0) ∧
      ∀ {L_i : EuclideanSpace ℝ (Fin d) → ℝ} {θ g_i : EuclideanSpace ℝ (Fin d)},
        ContDiffAt ℝ 2 L_i θ → HasGradientAt L_i g_i θ → g_i ∈ S →
        ((fun η : ℝ ↦ L_i (θ - η • u) - L_i θ) =O[𝓝 0] (fun η : ℝ ↦ η ^ 2)) ∧
          ∃ r > 0, ∃ C ≥ 0, ∀ η : ℝ, |η| < r → |L_i (θ - η • u) - L_i θ| ≤ C * η ^ 2 := by
  intro u
  refine ⟨fun g hg ↦ inner_orthComplProj_eq_zero hg g_t, ?_⟩
  intro L_i θ g_i hL hgrad hg_mem
  have hzero : ⟪g_i, u⟫_ℝ = 0 := inner_orthComplProj_eq_zero hg_mem g_t
  have hO := first_order_taylor_loss_expansion (u := u) hL hgrad
  have hbd := first_order_taylor_loss_quadratic_bound (u := u) hL hgrad
  simp only [hzero, mul_zero, add_zero] at hO hbd
  exact ⟨hO, hbd⟩

end FirstOrderSafety

end Papers.arxiv_2603_26671
