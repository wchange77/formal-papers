module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonhard Grosse, Sara Saeidian, Tobias
   Oechtering, "Extremal Mechanisms for Pointwise Maximal Leakage", arXiv:2310.07381 (v1),
   https://arxiv.org/abs/2310.07381v1, DOI: https://doi.org/10.1109/TIFS.2024.3449556. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Papers.arxiv_2310_07381.Defs

import PaperLib.InformationTheory.DifferentialPrivacy.Basic
import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
import Mathlib.Analysis.Convex.Jensen
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Extremal Mechanisms for Pointwise Maximal Leakage: Cardinality Bound and Polytope Geometry

Feasible mechanism sets $\mathcal{M}_{N,M}(\varepsilon)$ and $\mathcal{M}_N(\varepsilon)$,
smallest privacy level $\varepsilon_m(\bm P)$, data-processing monotonicity of the privacy-utility
tradeoff, the output alphabet cardinality bound (Theorem 1), and the closed bounded polytope
characterization with extreme-point attainment (Lemma 1) for `arXiv:2310.07381v1`
("Extremal Mechanisms for Pointwise Maximal Leakage", Leonhard Grosse, Sara Saeidian, Tobias
Oechtering, 2023; IEEE TIFS 2024, DOI `10.1109/TIFS.2024.3449556`).

## Main declarations

- `Papers.arxiv_2310_07381.feasibleMechanismsNM`,
  `Papers.arxiv_2310_07381.feasibleMechanismsN`: feasible discrete Markov kernels
  $\mathcal{M}_{N,M}(\varepsilon)$ and $\mathcal{M}_N(\varepsilon)$ satisfying $\varepsilon$-PML.
- `Papers.arxiv_2310_07381.minPML`: smallest nonnegative privacy level $\varepsilon_m(\bm P)$.
- `Papers.arxiv_2310_07381.exists_card_le_ge_subconvexUtility`,
  `Papers.arxiv_2310_07381.exists_mem_feasibleMechanismsN_ge`: **Theorem 1**
  (`thrm:cardinality`), showing via the perturbation method that every feasible mechanism
  `P : Fin N → Fin M → ℝ` is dominated in sub-convex utility by a feasible mechanism with at most
  `N` outputs and hence by an element of $\mathcal{M}_N(\varepsilon)$.
- `Papers.arxiv_2310_07381.feasibleMechanismsN_eq_setOf_linear`,
  `Papers.arxiv_2310_07381.isCompactPolyhedron_feasibleMechanismsN`,
  `Papers.arxiv_2310_07381.isPolytope_feasibleMechanismsN`,
  `Papers.arxiv_2310_07381.exists_mem_extremePoints_feasibleMechanismsN_ge`: **Lemma 1**
  (`lemma:polytope`), characterizing $\mathcal{M}_N(\varepsilon)$ via linear PML, row-sum, and
  nonnegativity constraints as a closed bounded convex polytope whose extreme points attain the
  maximum of any sub-convex utility.

## Source correspondence

From `conference_101719.tex` (`arXiv:2310.07381v1`):

- `sections/tradeoff_problem.tex`: `\label{eq:generalOPTproblem}` (`feasibleMechanismsNM`,
  `minPML`), `\label{thrm:cardinality}` (`exists_card_le_ge_subconvexUtility`),
  `\label{eq:optim_prob_cardinality}` (`feasibleMechanismsN`,
  `exists_mem_feasibleMechanismsN_ge`), and `\label{lemma:polytope}`
  (`feasibleMechanismsN_eq_setOf_linear`, `isCompactPolyhedron_feasibleMechanismsN`,
  `isPolytope_feasibleMechanismsN`, `exists_mem_extremePoints_feasibleMechanismsN_ge`).
- `sections/appendix.tex`: `\label{app:proofOfCardinality}` and `\label{app:polyproof}`.

## Formalization Notes

None for the declarations in this module.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_07381

open InformationTheory ProbabilityTheory Real

section FeasibleSets

/-- The set $\mathcal{M}_{N,M}(\varepsilon)$ of discrete Markov kernels `P : Fin N → Fin M → ℝ`
satisfying $\varepsilon$-PML with respect to prior `pX`. -/
def feasibleMechanismsNM (N M : ℕ) (pX : Fin N → ℝ) (ε : ℝ) : Set (Fin N → Fin M → ℝ) :=
  {P | IsDiscreteMarkovKernel P ∧ IsEpsPML pX P ε}

/-- Unfolding formula for `feasibleMechanismsNM`. -/
lemma feasibleMechanismsNM_def (N M : ℕ) (pX : Fin N → ℝ) (ε : ℝ) :
    feasibleMechanismsNM N M pX ε = {P | IsDiscreteMarkovKernel P ∧ IsEpsPML pX P ε} := by
  rw [feasibleMechanismsNM]

/-- Membership characterization for `feasibleMechanismsNM`. -/
@[simp, grind =]
lemma mem_feasibleMechanismsNM_iff {N M : ℕ} {pX : Fin N → ℝ} {ε : ℝ}
    {P : Fin N → Fin M → ℝ} :
    P ∈ feasibleMechanismsNM N M pX ε ↔ IsDiscreteMarkovKernel P ∧ IsEpsPML pX P ε := by
  rw [feasibleMechanismsNM]
  rfl

/-- The set $\mathcal{M}_N(\varepsilon) = \mathcal{M}_{N,N}(\varepsilon)$ of $N \times N$
discrete Markov kernels satisfying $\varepsilon$-PML with respect to `pX`. -/
def feasibleMechanismsN (N : ℕ) (pX : Fin N → ℝ) (ε : ℝ) : Set (Fin N → Fin N → ℝ) :=
  feasibleMechanismsNM N N pX ε

/-- Unfolding formula for `feasibleMechanismsN`. -/
lemma feasibleMechanismsN_def (N : ℕ) (pX : Fin N → ℝ) (ε : ℝ) :
    feasibleMechanismsN N pX ε = feasibleMechanismsNM N N pX ε := by
  rw [feasibleMechanismsN]

/-- Membership characterization for `feasibleMechanismsN`. -/
@[simp, grind =]
lemma mem_feasibleMechanismsN_iff {N : ℕ} {pX : Fin N → ℝ} {ε : ℝ} {P : Fin N → Fin N → ℝ} :
    P ∈ feasibleMechanismsN N pX ε ↔ IsDiscreteMarkovKernel P ∧ IsEpsPML pX P ε :=
  mem_feasibleMechanismsNM_iff

/-- Smallest nonnegative privacy level $\varepsilon_m(\bm P) = \inf \{\varepsilon \ge 0 \mid
\mathrm{IsEpsPML}\, p_X\, \bm P\, \varepsilon\}$. -/
noncomputable def minPML {X Y : Type*} [Fintype X] (pX : X → ℝ) (P : X → Y → ℝ) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ IsEpsPML pX P ε}

/-- Unfolding formula for `minPML`. -/
lemma minPML_def {X Y : Type*} [Fintype X] (pX : X → ℝ) (P : X → Y → ℝ) :
    minPML pX P = sInf {ε : ℝ | 0 ≤ ε ∧ IsEpsPML pX P ε} := by
  rw [minPML]

/-- For a valid prior `pX`, nonnegative kernel `P`, and `0 ≤ ε`, `minPML pX P ≤ ε` if and only
if `P` satisfies `ε`-PML. -/
lemma minPML_le_iff {X Y : Type*} [Fintype X] {pX : X → ℝ} {P : X → Y → ℝ}
    (hpX : IsProbDist pX) (hP : ∀ x y, 0 ≤ P x y) {ε : ℝ} (hε : 0 ≤ ε) :
    minPML pX P ≤ ε ↔ IsEpsPML pX P ε := by
  have hne : {ε' : ℝ | 0 ≤ ε' ∧ IsEpsPML pX P ε'}.Nonempty :=
    ⟨maxPMLLeakage pX, maxPMLLeakage_nonneg hpX, isEpsPML_max hpX hP⟩
  have hbdd : BddBelow {ε' : ℝ | 0 ≤ ε' ∧ IsEpsPML pX P ε'} := ⟨0, fun _ h ↦ h.1⟩
  refine ⟨fun hle ↦ ?_, fun hPML ↦ csInf_le hbdd ⟨hε, hPML⟩⟩
  rw [isEpsPML_iff]
  intro y hy
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨ε', hε'mem, hε'lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_le_of_pos hle hδ)
  exact (hε'mem.2 y hy).trans hε'lt.le

/-- Any kernel `P : Fin N → Fin M → ℝ` with `M ≤ N` embeds into `feasibleMechanismsN N pX ε`
with identical sub-convex utility by padding `N - M` all-zero columns. -/
lemma exists_mem_feasibleMechanismsN_eq_of_le {N M : ℕ} (hMN : M ≤ N) {pX : Fin N → ℝ}
    (hpX : IsProbDist pX) {ε : ℝ} (hε : 0 ≤ ε) {P : Fin N → Fin M → ℝ}
    (hP : P ∈ feasibleMechanismsNM N M pX ε) (μ : (Fin N → ℝ) → ℝ) (hμ : IsSublinear μ) :
    ∃ Q ∈ feasibleMechanismsN N pX ε, subconvexUtility μ Q = subconvexUtility μ P := by
  obtain ⟨hPK, hPPML⟩ := mem_feasibleMechanismsNM_iff.mp hP
  let Q : Fin N → Fin N → ℝ := fun x y ↦ if hy : y.val < M then P x ⟨y.val, hy⟩ else 0
  have hQK : IsDiscreteMarkovKernel Q := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [Q]
      split_ifs with hy
      · exact hPK.nonneg x ⟨y.val, hy⟩
      · exact le_rfl
    · have hsplit :
          ∑ y : Fin N, Q x y = ∑ y : Fin N with y.val < M, Q x y := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin N ↦ y.val < M)]
        have hzero : ∑ y ∈ Finset.univ.filter (fun y : Fin N ↦ ¬ y.val < M), Q x y = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by
            have hnot : ¬ y.val < M := (Finset.mem_filter.mp hy).2
            dsimp only [Q]; split_ifs; rfl
        rw [hzero, add_zero]
      rw [hsplit]
      have hbij :
          ∑ y : Fin N with y.val < M, Q x y = ∑ y : Fin M, P x y := by
        refine Finset.sum_bij
          (fun (y : Fin N) (hy : y ∈ Finset.univ.filter (fun z : Fin N ↦ z.val < M)) ↦
            (⟨y.val, (Finset.mem_filter.mp hy).2⟩ : Fin M))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val : Fin M → ℕ) hab))
          (fun b _ ↦ ⟨⟨b.val, Nat.lt_of_lt_of_le b.isLt hMN⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
          (fun a ha ↦ by
            have ha' : a.val < M := (Finset.mem_filter.mp ha).2
            dsimp only [Q]; split_ifs; rfl)
      rw [hbij, hPK.sum_eq_one x]
  have hQPML : IsEpsPML pX Q ε := by
    rw [isEpsPML_iff_linear hpX.nonneg hQK.nonneg hε]
    have hlin := (isEpsPML_iff_linear hpX.nonneg hPK.nonneg hε).mp hPPML
    intro x hx y
    by_cases hy : y.val < M
    · have hm : outputMarginal pX Q y = outputMarginal pX P ⟨y.val, hy⟩ := by
        simp only [outputMarginal_apply]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        dsimp only [Q]; split_ifs; rfl
      have hQxy : Q x y = P x ⟨y.val, hy⟩ := by dsimp only [Q]; split_ifs; rfl
      rw [hQxy, hm]
      exact hlin x hx ⟨y.val, hy⟩
    · have hQxy : Q x y = 0 := by dsimp only [Q]; split_ifs; rfl
      rw [hQxy]
      exact mul_nonneg (Real.exp_pos ε).le (outputMarginal_nonneg hpX.nonneg hQK.nonneg y)
  refine ⟨Q, mem_feasibleMechanismsN_iff.mpr ⟨hQK, hQPML⟩, ?_⟩
  simp only [subconvexUtility_apply]
  have hsplit : ∑ y : Fin N, μ (fun x ↦ Q x y) =
      ∑ y : Fin N with y.val < M, μ (fun x ↦ Q x y) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin N ↦ y.val < M)]
    have hzero :
        ∑ y ∈ Finset.univ.filter (fun y : Fin N ↦ ¬ y.val < M), μ (fun x ↦ Q x y) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        have hnot : ¬ y.val < M := (Finset.mem_filter.mp hy).2
        have hcol0 : (fun x ↦ Q x y) = 0 := by
          ext x; dsimp only [Q]; split_ifs; rfl
        rw [hcol0, hμ.map_zero]
    rw [hzero, add_zero]
  rw [hsplit]
  refine Finset.sum_bij
    (fun (y : Fin N) (hy : y ∈ Finset.univ.filter (fun z : Fin N ↦ z.val < M)) ↦
      (⟨y.val, (Finset.mem_filter.mp hy).2⟩ : Fin M))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val : Fin M → ℕ) hab))
    (fun b _ ↦ ⟨⟨b.val, Nat.lt_of_lt_of_le b.isLt hMN⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
    (fun a ha ↦ by
      have ha' : a.val < M := (Finset.mem_filter.mp ha).2
      congr 1; ext x; dsimp only [Q]; split_ifs; rfl)

end FeasibleSets

section CardinalityBound

/-- Helper: dropping a column `y_star` whose entries are all zero (`∀ x, R x y_star = 0`) from
an `N × (K + 1)` kernel `R` yields an `N × K` kernel in `feasibleMechanismsNM N K pX ε` with
equal sub-convex utility. -/
private lemma drop_zero_col_mem_feasible {N K : ℕ} {pX : Fin N → ℝ} (hpX : IsProbDist pX)
    {ε : ℝ} (hε : 0 ≤ ε) {R : Fin N → Fin (K + 1) → ℝ} (hRK : IsDiscreteMarkovKernel R)
    (hRPML : IsEpsPML pX R ε) (y_star : Fin (K + 1)) (hzero : ∀ x : Fin N, R x y_star = 0)
    (μ : (Fin N → ℝ) → ℝ) (hμ : IsSublinear μ) :
    (fun (x : Fin N) (j : Fin K) ↦ R x (y_star.succAbove j)) ∈ feasibleMechanismsNM N K pX ε ∧
      subconvexUtility μ (fun (x : Fin N) (j : Fin K) ↦ R x (y_star.succAbove j)) =
        subconvexUtility μ R := by
  let Q : Fin N → Fin K → ℝ := fun x j ↦ R x (y_star.succAbove j)
  have hQK : IsDiscreteMarkovKernel Q := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x j ↦ hRK.nonneg x _, fun x ↦ ?_⟩
    have hsum := Fin.sum_univ_succAbove (fun y : Fin (K + 1) ↦ R x y) y_star
    rw [hzero x, zero_add] at hsum
    exact hsum.symm.trans (hRK.sum_eq_one x)
  have hQPML : IsEpsPML pX Q ε := by
    rw [isEpsPML_iff_linear hpX.nonneg hQK.nonneg hε]
    have hlin := (isEpsPML_iff_linear hpX.nonneg hRK.nonneg hε).mp hRPML
    intro x hx j
    have hm : outputMarginal pX Q j = outputMarginal pX R (y_star.succAbove j) := by
      simp only [outputMarginal_apply, Q]
    rw [hm]
    exact hlin x hx (y_star.succAbove j)
  refine ⟨mem_feasibleMechanismsNM_iff.mpr ⟨hQK, hQPML⟩, ?_⟩
  simp only [subconvexUtility_apply]
  have hsum := Fin.sum_univ_succAbove (fun y : Fin (K + 1) ↦ μ (fun x ↦ R x y)) y_star
  have hcol0 : (fun x ↦ R x y_star) = 0 := funext hzero
  rw [hcol0, hμ.map_zero, zero_add] at hsum
  exact hsum.symm

/-- Single-step perturbation reduction (Appendix A):
when `M > N`, any `P ∈ feasibleMechanismsNM N M pX ε` can be perturbed along a nontrivial
null-expectation vector `φ : Fin M → ℝ` until `1 + γ * φ y* = 0` at some `y*`, reducing the
output alphabet from `M` to `M - 1` without losing privacy or sub-convex utility. -/
private lemma exists_pred_ge_subconvexUtility {N K : ℕ} (hKN : N < K + 1) {pX : Fin N → ℝ}
    (hpX : IsProbDist pX) {ε : ℝ} (hε : 0 ≤ ε) {P : Fin N → Fin (K + 1) → ℝ}
    (hP : P ∈ feasibleMechanismsNM N (K + 1) pX ε) (μ : (Fin N → ℝ) → ℝ) (hμ : IsSublinear μ) :
    ∃ Q ∈ feasibleMechanismsNM N K pX ε, subconvexUtility μ P ≤ subconvexUtility μ Q := by
  classical
  obtain ⟨hPK, hPPML⟩ := mem_feasibleMechanismsNM_iff.mp hP
  by_cases hzero_col : ∃ y₀ : Fin (K + 1), ∀ x : Fin N, P x y₀ = 0
  · obtain ⟨y₀, hy₀⟩ := hzero_col
    obtain ⟨hQ, hQ_eq⟩ := drop_zero_col_mem_feasible hpX hε hPK hPPML y₀ hy₀ μ hμ
    exact ⟨_, hQ, hQ_eq.ge⟩
  push Not at hzero_col
  -- Linear map `L : (Fin (K + 1) → ℝ) →ₗ[ℝ] (Fin N → ℝ)` given by `(L φ) x = ∑ y, P x y * φ y`.
  let L : (Fin (K + 1) → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun φ x ↦ ∑ y : Fin (K + 1), P x y * φ y
      map_add' := fun φ ψ ↦ by
        ext x; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c φ ↦ by
        ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℝ (Fin (K + 1) → ℝ) = K + 1 := Module.finrank_fin_fun ℝ
    have hrange_le : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Fin N → ℝ) :=
      Submodule.finrank_le (LinearMap.range L)
    have hcod : Module.finrank ℝ (Fin N → ℝ) = N := Module.finrank_fin_fun ℝ
    omega
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨φ₀, hφ₀_ker, hφ₀_ne'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hφ₀_eq : ∀ x : Fin N, ∑ y : Fin (K + 1), P x y * φ₀ y = 0 := fun x ↦
    congrFun (LinearMap.mem_ker.mp hφ₀_ker) x
  -- Orient `φ` so that `∑ y, φ y * μ (P_·y) ≥ 0`.
  let Uφ₀ : ℝ := ∑ y : Fin (K + 1), φ₀ y * μ (fun x ↦ P x y)
  let φ : Fin (K + 1) → ℝ := if 0 ≤ Uφ₀ then φ₀ else -φ₀
  have hφ_ne : φ ≠ 0 := by
    dsimp only [φ]; split_ifs
    · exact hφ₀_ne'
    · exact neg_ne_zero.mpr hφ₀_ne'
  have hφ_eq : ∀ x : Fin N, ∑ y : Fin (K + 1), P x y * φ y = 0 := by
    intro x; dsimp only [φ]; split_ifs
    · exact hφ₀_eq x
    · simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hφ₀_eq x, neg_zero]
  have hUφ_nn : 0 ≤ ∑ y : Fin (K + 1), φ y * μ (fun x ↦ P x y) := by
    dsimp only [φ, Uφ₀] at *; split_ifs with h
    · exact h
    · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_nonneg]
      exact le_of_not_ge h
  -- Since `φ ≠ 0` and no column of `P` is identically zero, `φ` takes a negative value.
  have hex_neg : ∃ y : Fin (K + 1), φ y < 0 := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ y : Fin (K + 1), φ y = 0 := by
      intro y
      by_contra hy0
      have hy_pos : 0 < φ y := lt_of_le_of_ne (hnone y) (Ne.symm hy0)
      obtain ⟨x₀, hx₀⟩ := hzero_col y
      have hPx₀_pos : 0 < P x₀ y := lt_of_le_of_ne (hPK.nonneg x₀ y) (Ne.symm hx₀)
      have hsum_pos : 0 < ∑ y' : Fin (K + 1), P x₀ y' * φ y' :=
        Finset.sum_pos' (fun y' _ ↦ mul_nonneg (hPK.nonneg x₀ y') (hnone y'))
          ⟨y, Finset.mem_univ y, mul_pos hPx₀_pos hy_pos⟩
      linarith [hφ_eq x₀]
    exact hφ_ne (funext hall0)
  -- Choose `γ = min_{y : φ y < 0} (-φ y)⁻¹ > 0` so `1 + γ φ y ≥ 0` and `= 0` at `y_star`.
  let S : Finset (Fin (K + 1)) := Finset.univ.filter fun y : Fin (K + 1) ↦ φ y < 0
  have hS_ne : S.Nonempty := by
    obtain ⟨y, hy⟩ := hex_neg
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
  let γ : ℝ := S.inf' hS_ne fun y ↦ (-φ y)⁻¹
  have hγ_pos : 0 < γ := by
    rw [Finset.lt_inf'_iff]
    intro y hy
    have hy_neg : φ y < 0 := (Finset.mem_filter.mp hy).2
    exact inv_pos.mpr (neg_pos.mpr hy_neg)
  obtain ⟨y_star, hy_star_mem, hy_star_eq⟩ :=
    Finset.exists_mem_eq_inf' hS_ne fun y ↦ (-φ y)⁻¹
  have hy_star_neg : φ y_star < 0 := (Finset.mem_filter.mp hy_star_mem).2
  have hy_star_zero : 1 + γ * φ y_star = 0 := by
    have hγ_eq : γ = (-φ y_star)⁻¹ := hy_star_eq
    have hneg_pos : 0 < -φ y_star := neg_pos.mpr hy_star_neg
    have hmul1 : γ * (-φ y_star) = 1 := by
      rw [hγ_eq, inv_mul_cancel₀ hneg_pos.ne']
    linarith
  have hfac_nn : ∀ y : Fin (K + 1), 0 ≤ 1 + γ * φ y := by
    intro y
    by_cases hy : φ y < 0
    · have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
      have hγ_le : γ ≤ (-φ y)⁻¹ := Finset.inf'_le _ hyS
      have hneg_pos : 0 < -φ y := neg_pos.mpr hy
      have hmul : γ * (-φ y) ≤ 1 := by
        calc
          γ * (-φ y) ≤ (-φ y)⁻¹ * (-φ y) := mul_le_mul_of_nonneg_right hγ_le hneg_pos.le
          _ = 1 := inv_mul_cancel₀ hneg_pos.ne'
      linarith
    · push Not at hy
      exact add_nonneg zero_le_one (mul_nonneg hγ_pos.le hy)
  let Pγ : Fin N → Fin (K + 1) → ℝ := fun x y ↦ P x y * (1 + γ * φ y)
  have hPγK : IsDiscreteMarkovKernel Pγ := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x y ↦ mul_nonneg (hPK.nonneg x y) (hfac_nn y), fun x ↦ ?_⟩
    calc
      ∑ y : Fin (K + 1), Pγ x y
          = ∑ y : Fin (K + 1), (P x y + γ * (P x y * φ y)) :=
            Finset.sum_congr rfl fun y _ ↦ by dsimp only [Pγ]; ring
      _ = (∑ y : Fin (K + 1), P x y) + γ * ∑ y : Fin (K + 1), P x y * φ y := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 1 := by rw [hPK.sum_eq_one x, hφ_eq x, mul_zero, add_zero]
  have hPγPML : IsEpsPML pX Pγ ε := by
    rw [isEpsPML_iff_linear hpX.nonneg hPγK.nonneg hε]
    have hlin := (isEpsPML_iff_linear hpX.nonneg hPK.nonneg hε).mp hPPML
    intro x hx y
    have hm : outputMarginal pX Pγ y = outputMarginal pX P y * (1 + γ * φ y) := by
      simp only [outputMarginal_apply, Pγ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x' _ ↦ by ring
    dsimp only [Pγ]
    rw [hm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlin x hx y) (hfac_nn y)
  have hPγ_ystar : ∀ x : Fin N, Pγ x y_star = 0 := fun x ↦ by
    simp only [Pγ, hy_star_zero, mul_zero]
  obtain ⟨hQ_mem, hQ_util⟩ :=
    drop_zero_col_mem_feasible hpX hε hPγK hPγPML y_star hPγ_ystar μ hμ
  refine ⟨_, hQ_mem, ?_⟩
  rw [hQ_util]
  have hutil_Pγ : subconvexUtility μ Pγ =
      subconvexUtility μ P + γ * ∑ y : Fin (K + 1), φ y * μ (fun x ↦ P x y) := by
    simp only [subconvexUtility_apply]
    have hterm (y : Fin (K + 1)) :
        μ (fun x ↦ Pγ x y) = μ (fun x ↦ P x y) + γ * (φ y * μ (fun x ↦ P x y)) := by
      have hvec : (fun x ↦ Pγ x y) = (1 + γ * φ y) • fun x ↦ P x y := by
        ext x; simp only [Pγ, Pi.smul_apply, smul_eq_mul]; ring
      rw [hvec, hμ.smul (hfac_nn y) (fun x ↦ hPK.nonneg x y)]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hutil_Pγ]
  linarith [mul_nonneg hγ_pos.le hUφ_nn]

/-- **Theorem 1 (`thrm:cardinality`, Cardinality Bound)**: for any `N, M`, any prior `pX`,
any `ε ≥ 0`, any sub-linear `μ`, and any feasible mechanism `P ∈ feasibleMechanismsNM N M pX ε`,
there exist `M' ≤ N` and `Q ∈ feasibleMechanismsNM N M' pX ε` achieving at least as much
sub-convex utility as `P`. -/
theorem exists_card_le_ge_subconvexUtility {N M : ℕ} {pX : Fin N → ℝ} (hpX : IsProbDist pX)
    {ε : ℝ} (hε : 0 ≤ ε) {P : Fin N → Fin M → ℝ} (hP : P ∈ feasibleMechanismsNM N M pX ε)
    (μ : (Fin N → ℝ) → ℝ) (hμ : IsSublinear μ) :
    ∃ (M' : ℕ) (Q : Fin N → Fin M' → ℝ),
      M' ≤ N ∧ Q ∈ feasibleMechanismsNM N M' pX ε ∧
        subconvexUtility μ P ≤ subconvexUtility μ Q := by
  induction M with
  | zero => exact ⟨0, P, Nat.zero_le N, hP, le_rfl⟩
  | succ K ih =>
    by_cases hKN : K + 1 ≤ N
    · exact ⟨K + 1, P, hKN, hP, le_rfl⟩
    · push Not at hKN
      obtain ⟨Q₁, hQ₁, hle₁⟩ := exists_pred_ge_subconvexUtility hKN hpX hε hP μ hμ
      obtain ⟨M', Q, hM'N, hQ, hle₂⟩ := ih hQ₁
      exact ⟨M', Q, hM'N, hQ, hle₁.trans hle₂⟩

/-- **Equation (4) (`eq:optim_prob_cardinality`)**: every feasible mechanism
`P ∈ feasibleMechanismsNM N M pX ε` is dominated in sub-convex utility by a square mechanism
`Q ∈ feasibleMechanismsN N pX ε`. -/
theorem exists_mem_feasibleMechanismsN_ge {N M : ℕ} {pX : Fin N → ℝ} (hpX : IsProbDist pX)
    {ε : ℝ} (hε : 0 ≤ ε) {P : Fin N → Fin M → ℝ} (hP : P ∈ feasibleMechanismsNM N M pX ε)
    (μ : (Fin N → ℝ) → ℝ) (hμ : IsSublinear μ) :
    ∃ Q ∈ feasibleMechanismsN N pX ε, subconvexUtility μ P ≤ subconvexUtility μ Q := by
  obtain ⟨M', Q₀, hM'N, hQ₀, hle⟩ := exists_card_le_ge_subconvexUtility hpX hε hP μ hμ
  obtain ⟨Q, hQ, heq⟩ := exists_mem_feasibleMechanismsN_eq_of_le hM'N hpX hε hQ₀ μ hμ
  exact ⟨Q, hQ, hle.trans_eq heq.symm⟩

end CardinalityBound

section PolytopeGeometry

/-- **Lemma 1 (`lemma:polytope`, linear constraint description)**: for a full-support ordered
prior `pX` and `0 ≤ ε`, $\mathcal{M}_N(\varepsilon)$ is cut out by the linear PML inequalities,
row-sum equalities, and nonnegativity constraints (Eq. (5), `eq:constraints`). -/
theorem feasibleMechanismsN_eq_setOf_linear {N : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε : 0 ≤ ε) :
    feasibleMechanismsN N pX ε =
      {P : Fin N → Fin N → ℝ |
        (∀ i j : Fin N, P i j - (∑ i' : Fin N, pX i' * P i' j) * Real.exp ε ≤ 0) ∧
        (∀ i : Fin N, ∑ j : Fin N, P i j = 1) ∧
        (∀ i j : Fin N, 0 ≤ P i j)} := by
  ext P
  rw [mem_feasibleMechanismsN_iff, isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun ⟨⟨hnn, hsum⟩, hPML⟩ ↦ ?_, fun ⟨hpml, hsum, hnn⟩ ↦ ?_⟩
  · have hlin := (isEpsPML_iff_linear hpX.isProbDist.nonneg hnn hε).mp hPML
    refine ⟨fun i j ↦ ?_, hsum, hnn⟩
    have hij := hlin i (hpX.pos i) j
    rw [outputMarginal_apply, mul_comm (Real.exp ε)] at hij
    exact sub_nonpos.mpr hij
  · refine ⟨⟨hnn, hsum⟩, (isEpsPML_iff_linear hpX.isProbDist.nonneg hnn hε).mpr fun i _ j ↦ ?_⟩
    rw [outputMarginal_apply, mul_comm (Real.exp ε)]
    exact sub_nonpos.mp (hpml i j)

/-- Row-index type for the finite half-space presentation of $\mathcal{M}_N(\varepsilon)$ on
`(Fin N × Fin N → ℝ)`: `N * N` PML inequalities, `N` upper row-sum inequalities, `N` lower
row-sum inequalities, and `N * N` nonnegativity inequalities. -/
private abbrev PolyRowIdx (N : ℕ) :=
  (Fin N × Fin N) ⊕ (Fin N ⊕ Fin N) ⊕ (Fin N × Fin N)

private noncomputable def polyMatrix (N : ℕ) (pX : Fin N → ℝ) (ε : ℝ) :
    Matrix (PolyRowIdx N) (Fin N × Fin N) ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl (i, j) =>
        (if c = (i, j) then 1 else 0) - (if c.2 = j then pX c.1 * Real.exp ε else 0)
    | Sum.inr (Sum.inl (Sum.inl i)) => if c.1 = i then 1 else 0
    | Sum.inr (Sum.inl (Sum.inr i)) => if c.1 = i then -1 else 0
    | Sum.inr (Sum.inr (i, j)) => if c = (i, j) then -1 else 0

private def polyRHS (N : ℕ) : PolyRowIdx N → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl (Sum.inl _)) => 1
  | Sum.inr (Sum.inl (Sum.inr _)) => -1
  | Sum.inr (Sum.inr _) => 0

private lemma mem_polyMatrix_halfspace_iff {N : ℕ} {pX : Fin N → ℝ} {ε : ℝ}
    {v : Fin N × Fin N → ℝ} :
    v ∈ (polyMatrix N pX ε).halfspacePolyhedron (polyRHS N) ↔
      (∀ i j : Fin N, v (i, j) - (∑ i' : Fin N, pX i' * v (i', j)) * Real.exp ε ≤ 0) ∧
      (∀ i : Fin N, ∑ j : Fin N, v (i, j) = 1) ∧
      (∀ i j : Fin N, 0 ≤ v (i, j)) := by
  classical
  rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  have hpml_row (i j : Fin N) :
      ((polyMatrix N pX ε) *ᵥ v) (Sum.inl (i, j)) =
        v (i, j) - (∑ i' : Fin N, pX i' * v (i', j)) * Real.exp ε := by
    simp only [Matrix.mulVec, dotProduct, polyMatrix, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    congr 1
    rw [Fintype.sum_prod_type]
    have hinner (i' : Fin N) :
        (∑ j' : Fin N, if j' = j then pX i' * Real.exp ε * v (i', j') else 0) =
          pX i' * Real.exp ε * v (i', j) := by
      simp
    simp_rw [hinner, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i' _ ↦ by ring
  have hsum_up (i : Fin N) :
      ((polyMatrix N pX ε) *ᵥ v) (Sum.inr (Sum.inl (Sum.inl i))) = ∑ j : Fin N, v (i, j) := by
    simp only [Matrix.mulVec, dotProduct, polyMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Fintype.sum_prod_type]
    have hrow (i' : Fin N) :
        (∑ j : Fin N, if i' = i then v (i', j) else 0) =
          if i' = i then ∑ j : Fin N, v (i', j) else 0 := by
      split_ifs <;> simp
    simp_rw [hrow]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_lo (i : Fin N) :
      ((polyMatrix N pX ε) *ᵥ v) (Sum.inr (Sum.inl (Sum.inr i))) = -(∑ j : Fin N, v (i, j)) := by
    simp only [Matrix.mulVec, dotProduct, polyMatrix, Matrix.of_apply, ite_mul, neg_mul, one_mul,
      zero_mul]
    rw [Fintype.sum_prod_type]
    have hrow (i' : Fin N) :
        (∑ j : Fin N, if i' = i then -v (i', j) else 0) =
          if i' = i then -(∑ j : Fin N, v (i', j)) else 0 := by
      split_ifs <;> simp [Finset.sum_neg_distrib]
    simp_rw [hrow]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hnn_row (i j : Fin N) :
      ((polyMatrix N pX ε) *ᵥ v) (Sum.inr (Sum.inr (i, j))) = -v (i, j) := by
    simp only [Matrix.mulVec, dotProduct, polyMatrix, Matrix.of_apply, ite_mul, neg_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  constructor
  · intro h
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · have h1 := h (Sum.inl (i, j)); rwa [hpml_row i j, polyRHS] at h1
    · have hup := h (Sum.inr (Sum.inl (Sum.inl i)))
      have hlo := h (Sum.inr (Sum.inl (Sum.inr i)))
      rw [hsum_up i, polyRHS] at hup
      rw [hsum_lo i, polyRHS] at hlo
      linarith
    · have hnn := h (Sum.inr (Sum.inr (i, j)))
      rw [hnn_row i j, polyRHS, neg_nonpos] at hnn
      exact hnn
  · rintro ⟨hpml, hsum, hnn⟩ r
    rcases r with ⟨i, j⟩ | (i | i) | ⟨i, j⟩
    · rw [hpml_row i j, polyRHS]; exact hpml i j
    · rw [hsum_up i, polyRHS]; exact (hsum i).le
    · rw [hsum_lo i, polyRHS]; linarith [hsum i]
    · rw [hnn_row i j, polyRHS, neg_nonpos]; exact hnn i j

private lemma isBounded_polyMatrix_halfspace {N : ℕ} (pX : Fin N → ℝ) (ε : ℝ) :
    Bornology.IsBounded ((polyMatrix N pX ε).halfspacePolyhedron (polyRHS N)) := by
  refine Metric.isBounded_Icc (0 : Fin N × Fin N → ℝ) 1 |>.subset fun v hv ↦ ?_
  obtain ⟨_, hsum, hnn⟩ := mem_polyMatrix_halfspace_iff.mp hv
  refine ⟨fun c ↦ hnn c.1 c.2, fun c ↦ ?_⟩
  have hle : v (c.1, c.2) ≤ ∑ j : Fin N, v (c.1, j) :=
    Finset.single_le_sum (fun j _ ↦ hnn c.1 j) (Finset.mem_univ c.2)
  exact hle.trans_eq (hsum c.1)

/-- The constant mechanism `P_unif i j = 1 / N` belongs to `feasibleMechanismsN N pX ε` for
every full-support ordered prior `pX` and `0 ≤ ε`. -/
lemma uniformConstKernel_mem_feasibleMechanismsN {N : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε : 0 ≤ ε) :
    (fun _ _ : Fin N ↦ (1 / (N : ℝ))) ∈ feasibleMechanismsN N pX ε := by
  have hN_pos : 0 < N := hpX.card_pos
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  rw [feasibleMechanismsN_eq_setOf_linear hpX hε]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg N)⟩
  · have hsum : (∑ i' : Fin N, pX i' * (1 / (N : ℝ))) = 1 / (N : ℝ) := by
      rw [← Finset.sum_mul, hpX.isProbDist.sum_eq_one, one_mul]
    rw [hsum, sub_nonpos]
    exact le_mul_of_one_le_right (div_nonneg zero_le_one (Nat.cast_nonneg N)) (Real.one_le_exp hε)
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hN_ne]

/-- **Lemma 1 (`lemma:polytope`, compact convex polyhedron)**: for a full-support ordered prior
`pX` and `0 ≤ ε`, $\mathcal{M}_N(\varepsilon)$ is a nonempty compact convex polyhedron in
`Fin N → Fin N → ℝ`. -/
theorem isCompactPolyhedron_feasibleMechanismsN {N : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε : 0 ≤ ε) :
    Convex.IsCompactPolyhedron (feasibleMechanismsN N pX ε) := by
  let e : (Fin N × Fin N → ℝ) ≃L[ℝ] (Fin N → Fin N → ℝ) :=
    (LinearEquiv.curry ℝ ℝ (Fin N) (Fin N)).toContinuousLinearEquiv
  let H : Set (Fin N × Fin N → ℝ) := (polyMatrix N pX ε).halfspacePolyhedron (polyRHS N)
  have himg : e '' H = feasibleMechanismsN N pX ε := by
    ext P
    rw [feasibleMechanismsN_eq_setOf_linear hpX hε]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hpml, hsum, hnn⟩ := mem_polyMatrix_halfspace_iff.mp hv
      exact ⟨fun i j ↦ hpml i j, fun i ↦ hsum i, fun i j ↦ hnn i j⟩
    · rintro ⟨hpml, hsum, hnn⟩
      refine ⟨e.symm P, mem_polyMatrix_halfspace_iff.mpr ⟨hpml, hsum, hnn⟩, e.apply_symm_apply P⟩
  have hH_bdd : Bornology.IsBounded H := isBounded_polyMatrix_halfspace pX ε
  have hH_poly : Convex.IsPolytope H := by
    dsimp only [H]
    rw [← (polyMatrix N pX ε).convexHull_extremePoints_halfspacePolyhedron hH_bdd]
    exact ⟨((polyMatrix N pX ε).finite_extremePoints_halfspacePolyhedron (polyRHS N)).toFinset,
      by simp⟩
  have hM_ne : (feasibleMechanismsN N pX ε).Nonempty :=
    ⟨_, uniformConstKernel_mem_feasibleMechanismsN hpX hε⟩
  have hM_poly : Convex.IsPolytope (feasibleMechanismsN N pX ε) := by
    obtain ⟨S, hS⟩ := hH_poly
    have hconv_img : e '' convexHull ℝ (S : Set (Fin N × Fin N → ℝ)) =
        convexHull ℝ ((S.image e : Finset (Fin N → Fin N → ℝ)) : Set (Fin N → Fin N → ℝ)) := by
      have hlin : (e.toLinearMap : (Fin N × Fin N → ℝ) → (Fin N → Fin N → ℝ)) = e := rfl
      rw [Finset.coe_image, ← hlin, ← LinearMap.image_convexHull]
    rw [← himg, ← hS, hconv_img]
    exact ⟨S.image e, rfl⟩
  exact Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hM_ne, hM_poly⟩

/-- **Lemma 1 (`lemma:polytope`, convex polytope)**: $\mathcal{M}_N(\varepsilon)$ is a convex
polytope (`Convex.IsPolytope`) for every full-support ordered prior `pX` and `0 ≤ ε`. -/
theorem isPolytope_feasibleMechanismsN {N : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε : 0 ≤ ε) :
    Convex.IsPolytope (feasibleMechanismsN N pX ε) :=
  (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_feasibleMechanismsN hpX hε)).2

/-- **Lemma 1 (`lemma:polytope`, extreme-point attainment)**: for any full-support ordered prior
`pX`, `0 ≤ ε`, and sub-linear column functional `μ`, every feasible mechanism
`P ∈ feasibleMechanismsN N pX ε` is dominated in `subconvexUtility μ` by an extreme point
`E ∈ Set.extremePoints ℝ (feasibleMechanismsN N pX ε)`. -/
theorem exists_mem_extremePoints_feasibleMechanismsN_ge {N : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε : 0 ≤ ε) {P : Fin N → Fin N → ℝ}
    (hP : P ∈ feasibleMechanismsN N pX ε) (μ : (Fin N → ℝ) → ℝ) (hμ : IsSublinear μ) :
    ∃ E ∈ Set.extremePoints ℝ (feasibleMechanismsN N pX ε),
      subconvexUtility μ P ≤ subconvexUtility μ E := by
  have hpoly : Convex.IsPolytope (feasibleMechanismsN N pX ε) :=
    isPolytope_feasibleMechanismsN hpX hε
  have hconv : ConvexOn ℝ {Q : Fin N → Fin N → ℝ | ∀ x y, 0 ≤ Q x y} (subconvexUtility μ) :=
    hμ.convexOn_subconvexUtility
  have hsub : Set.extremePoints ℝ (feasibleMechanismsN N pX ε) ⊆
      {Q : Fin N → Fin N → ℝ | ∀ x y, 0 ≤ Q x y} := by
    intro Q hQ x y
    exact (mem_feasibleMechanismsN_iff.mp (extremePoints_subset hQ)).1.nonneg x y
  have hP_hull : P ∈ convexHull ℝ (Set.extremePoints ℝ (feasibleMechanismsN N pX ε)) := by
    rwa [← hpoly.convexHull_extremePoints]
  exact hconv.exists_ge_of_mem_convexHull hsub hP_hull

end PolytopeGeometry

end Papers.arxiv_2310_07381

end
