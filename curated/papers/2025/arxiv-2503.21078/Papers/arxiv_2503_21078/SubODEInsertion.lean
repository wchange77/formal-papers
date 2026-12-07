module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nedialko S. Nedialkov, John D. Pryce,
   "Sub-ODEs Simplify Taylor Series Algorithms for Ordinary Differential Equations",
   arXiv:2503.21078, https://arxiv.org/abs/2503.21078, DOI: https://doi.org/10.1137/24m1716161.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.JetDAE
public import Papers.arxiv_2503_21078.SubODE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Vector Sub-ODE Insertion Setup, Solution Equivalence, and Signature Matrices

Formalization of the vector sub-ODE insertion setup (`\label{eq:sode1}`–`\label{eq:sode3b}`),
Theorem 3.6(i) forward solution inclusion and Lipschitz converse, and entrywise signature-matrix
bounds in Section 3.4 of Nedialkov and Pryce,
*Sub-ODEs Simplify Taylor Series Algorithms for Ordinary Differential Equations*
(`arXiv:2503.21078v1`), under standard Lean axioms.

Given a square jet DAE `F = 0` on variable/equation index `ι` containing an `m`-component vector
assignment `v_a - g_a(u) = 0` (`a : κ`) on equation rows `subEq : κ → ι`, scalar input variable
`uIdx : ι`, and output variables `vIdx : κ → ι`, where `g'(u) = h(u, g(u))` on `D`, inserting the
sub-ODE replaces those rows by `v_a' - h_a(u, v) * u' = 0` (`insertSubODEDAE`).

## Main declarations

* Sub-ODE insertion DAEs & differentiated-system agreement:
  `Papers.arxiv_2503_21078.subODEIndicator`, `Papers.arxiv_2503_21078.subODEIndicator_le_one`,
  `Papers.arxiv_2503_21078.diffSubODEDAE`,
  `Papers.arxiv_2503_21078.diffMultiDAE_subODEIndicator_eq`,
  `Papers.arxiv_2503_21078.insertSubODEDAE`, `Papers.arxiv_2503_21078.isSubODEGenerator_pi_iff`.
* Solution inclusion & Lipschitz converse:
  `Papers.arxiv_2503_21078.IsJetDAESolutionNear.insertSubODEDAE`,
  `Papers.arxiv_2503_21078.IsJetDAESolutionOn.insertSubODEDAE`,
  `Papers.arxiv_2503_21078.isJetDAESolutionOn_of_insertSubODEDAE_lipschitzOnWith`,
  `Papers.arxiv_2503_21078.isJetDAESolutionOn_of_insertSubODEDAE_lipschitzWith`.
* Inserted signature matrices & scalar/constant-offset feasibility:
  `Papers.arxiv_2503_21078.insertSubODESig`,
  `Papers.arxiv_2503_21078.hasSignatureBound_insertSubODEDAE`,
  `Papers.arxiv_2503_21078.diffMultiSig_subEq_apply`,
  `Papers.arxiv_2503_21078.diffMultiSig_le_insertSubODESig`,
  `Papers.arxiv_2503_21078.insertSubODESig_eq_diffMultiSig_of_subsingleton`,
  `Papers.arxiv_2503_21078.isFeasibleOffsets_insertSubODESig_of_subEq_const`.

## Source correspondence

From `TaylorSeries.tex` (`arXiv:2503.21078v1`):

* `\label{eq:sode1}`–`\label{eq:sode3b}` (lines 1185–1223): `subODEIndicator`, `diffSubODEDAE`,
  `diffMultiDAE_subODEIndicator_eq`, `insertSubODEDAE`.
* Theorem 3.6(i) (lines 1225–1228, 1260–1265): `IsJetDAESolutionNear.insertSubODEDAE`,
  `IsJetDAESolutionOn.insertSubODEDAE`, `isJetDAESolutionOn_of_insertSubODEDAE_lipschitzOnWith`,
  `isJetDAESolutionOn_of_insertSubODEDAE_lipschitzWith`.
* `\label{eq:sode4}` (lines 1269–1302): `insertSubODESig`, `hasSignatureBound_insertSubODEDAE`,
  `insertSubODESig_eq_diffMultiSig_of_subsingleton`,
  `isFeasibleOffsets_insertSubODESig_of_subEq_const`.

## Formalization Notes

None (the `m ≥ 2` offset-adjustment analysis for Theorem 3.6(ii) is formalized in
`SubODEInsertionAmenability.lean` and `SubODEInsertionExamples.lean`).
-/

public section

open scoped Topology NNReal ContDiff

namespace Papers.arxiv_2503_21078

open NumericalAnalysis

/-! ### Part 1: Vector sub-ODE insertion setup (`\label{eq:sode1}`–`\label{eq:sode3b}`) -/

section Setup

variable {𝕜 ι κ : Type*}

/-- Componentwise characterization of `IsSubODEGenerator` on the function space `κ → 𝕜`. -/
theorem isSubODEGenerator_pi_iff [NontriviallyNormedField 𝕜] [Fintype κ]
    {g : κ → 𝕜 → 𝕜} {h : κ → 𝕜 → (κ → 𝕜) → 𝕜} {D : Set 𝕜} :
    IsSubODEGenerator (fun u a ↦ g a u) (fun u v a ↦ h a u v) D ↔
      ∀ a, ∀ u ∈ D, HasDerivAt (g a) (h a u (fun b ↦ g b u)) u := by
  simp only [isSubODEGenerator_iff, hasDerivAt_pi]
  exact ⟨fun H a u hu ↦ H u hu a, fun H u hu a ↦ H a u hu⟩

/-- Multi-index indicator `k : ι → ℕ` equal to `1` on `Set.range subEq` and `0` elsewhere. -/
def subODEIndicator [Fintype κ] [DecidableEq ι] (subEq : κ → ι) (i : ι) : ℕ :=
  if ∃ a, subEq a = i then 1 else 0
theorem subODEIndicator_def [Fintype κ] [DecidableEq ι] (subEq : κ → ι) (i : ι) :
    subODEIndicator subEq i = if ∃ a, subEq a = i then 1 else 0 := by rfl

@[simp] theorem subODEIndicator_subEq [Fintype κ] [DecidableEq ι]
    (subEq : κ → ι) (a : κ) : subODEIndicator subEq (subEq a) = 1 := by
  simp [subODEIndicator_def]

@[simp, grind =] theorem subODEIndicator_of_notMem_range [Fintype κ] [DecidableEq ι]
    {subEq : κ → ι} {i : ι} (hi : i ∉ Set.range subEq) : subODEIndicator subEq i = 0 := by
  simp only [subODEIndicator_def, ite_eq_right_iff]; rintro ⟨a, rfl⟩; exact False.elim (hi ⟨a, rfl⟩)

/-- Every entry of `subODEIndicator` is at most `1`. -/
theorem subODEIndicator_le_one [Fintype κ] [DecidableEq ι] (subEq : κ → ι) (i : ι) :
    subODEIndicator subEq i ≤ 1 := by
  rw [subODEIndicator_def]; split_ifs <;> omega

/-- When `subEq : κ → ι` is injective, the total differentiation count
`∑ i, subODEIndicator subEq i` equals `Fintype.card κ`. -/
theorem sum_subODEIndicator [Fintype ι] [Fintype κ] [DecidableEq ι]
    {subEq : κ → ι} (hsubEq : Function.Injective subEq) :
    ∑ i : ι, (subODEIndicator subEq i : ℤ) = (Fintype.card κ : ℤ) := by
  classical
  have hfilter : (Finset.univ.filter fun i : ι ↦ ∃ a, subEq a = i) =
      Finset.univ.image subEq := by
    ext i; simp
  calc ∑ i : ι, (subODEIndicator subEq i : ℤ)
      = ∑ i : ι, if ∃ a, subEq a = i then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [subODEIndicator_def]
    _ = ((Finset.univ.filter fun i : ι ↦ ∃ a, subEq a = i).card : ℤ) := by simp
    _ = ((Finset.univ.image subEq).card : ℤ) := by rw [hfilter]
    _ = (Fintype.card κ : ℤ) := by rw [Finset.card_image_of_injective _ hsubEq, Finset.card_univ]

/-- Explicit differentiated DAE `F*` replacing each equation `subEq a` by
`X (vIdx a) 1 - deriv (g a) (X uIdx 0) * X uIdx 1` while keeping all other equations unchanged. -/
noncomputable def diffSubODEDAE [NontriviallyNormedField 𝕜] [Fintype κ] [DecidableEq ι]
    (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (subEq : κ → ι) (uIdx : ι) (vIdx : κ → ι)
    (g : κ → 𝕜 → 𝕜) (i : ι) (t : 𝕜) (X : ι → ℕ → 𝕜) : 𝕜 :=
  if h : ∃ a, subEq a = i then
    let a := Classical.choose h
    X (vIdx a) 1 - deriv (g a) (X uIdx 0) * X uIdx 1
  else F i t X
theorem diffSubODEDAE_def [NontriviallyNormedField 𝕜] [Fintype κ] [DecidableEq ι]
    (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (subEq : κ → ι) (uIdx : ι) (vIdx : κ → ι)
    (g : κ → 𝕜 → 𝕜) (i : ι) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    diffSubODEDAE F subEq uIdx vIdx g i t X =
      if h : ∃ a, subEq a = i then
        let a := Classical.choose h
        X (vIdx a) 1 - deriv (g a) (X uIdx 0) * X uIdx 1
      else F i t X := by rfl

@[simp] theorem diffSubODEDAE_subEq [NontriviallyNormedField 𝕜] [Fintype κ]
    [DecidableEq ι] (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) {subEq : κ → ι}
    (hsubEq : Function.Injective subEq) (uIdx : ι) (vIdx : κ → ι) (g : κ → 𝕜 → 𝕜)
    (a : κ) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    diffSubODEDAE F subEq uIdx vIdx g (subEq a) t X =
      X (vIdx a) 1 - deriv (g a) (X uIdx 0) * X uIdx 1 := by
  have hex : ∃ b, subEq b = subEq a := ⟨a, rfl⟩
  rw [diffSubODEDAE_def, dite_eq_left_of_eq_true (eq_true hex), hsubEq (Classical.choose_spec hex)]

@[simp, grind =] theorem diffSubODEDAE_of_notMem_range [NontriviallyNormedField 𝕜] [Fintype κ]
    [DecidableEq ι] (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) {subEq : κ → ι} (uIdx : ι) (vIdx : κ → ι)
    (g : κ → 𝕜 → 𝕜) {i : ι} (hi : i ∉ Set.range subEq) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    diffSubODEDAE F subEq uIdx vIdx g i t X = F i t X := by
  rw [diffSubODEDAE_def]; exact dite_eq_right_of_eq_false (eq_false hi)

/-- When `F (subEq a) t X = X (vIdx a) 0 - g a (X uIdx 0)` with `vIdx a ≠ uIdx`, multi-row
differentiation `diffMultiDAE (subODEIndicator subEq) F` coincides identically with
`diffSubODEDAE F subEq uIdx vIdx g`. -/
theorem diffMultiDAE_subODEIndicator_eq [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]
    [Fintype κ] {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {subEq : κ → ι}
    (hsubEq : Function.Injective subEq) {uIdx : ι} {vIdx : κ → ι} (hvu : ∀ a, vIdx a ≠ uIdx)
    {g : κ → 𝕜 → 𝕜} (hF_sub : ∀ a s Y, F (subEq a) s Y = Y (vIdx a) 0 - g a (Y uIdx 0)) :
    diffMultiDAE (subODEIndicator subEq) F = diffSubODEDAE F subEq uIdx vIdx g := by
  ext i t X
  by_cases hi : i ∈ Set.range subEq
  · rcases hi with ⟨a, rfl⟩
    rw [diffMultiDAE_apply, subODEIndicator_subEq, Function.iterate_one,
      diffSubODEDAE_subEq F hsubEq]
    have hord : HasOrderBound (F (subEq a)) 0 := fun j d hd s Y w ↦ by
      have hd0 : (0 : ℕ) ≠ d := by omega
      rw [hF_sub, hF_sub]
      have hv_eq : updateJet Y j d w (vIdx a) 0 = Y (vIdx a) 0 := by
        by_cases hj : vIdx a = j
        · subst hj; exact updateJet_ne_ord hd0 Y _ w
        · exact updateJet_ne_var hj Y d 0 w
      have hu_eq : updateJet Y j d w uIdx 0 = Y uIdx 0 := by
        by_cases hj : uIdx = j
        · subst hj; exact updateJet_ne_ord hd0 Y _ w
        · exact updateJet_ne_var hj Y d 0 w
      rw [hv_eq, hu_eq]
    rw [totalJetDeriv_eq_sum_range hord,
      show (fun s ↦ F (subEq a) s X) = fun _ ↦ X (vIdx a) 0 - g a (X uIdx 0) from
        funext fun s ↦ hF_sub a s X,
      deriv_const, zero_add]
    simp only [Finset.range_one, Finset.sum_singleton, zero_add]
    have hp_v : partialJet (F (subEq a)) (vIdx a) 0 t X = 1 := by
      have hfun : (fun w ↦ F (subEq a) t (updateJet X (vIdx a) 0 w)) =
          fun w ↦ w - g a (X uIdx 0) := by
        ext w; simp [hF_sub, updateJet_ne_var (hvu a).symm]
      rw [partialJet_def, hfun]
      simp
    have hp_u : partialJet (F (subEq a)) uIdx 0 t X = -deriv (g a) (X uIdx 0) := by
      have hfun : (fun w ↦ F (subEq a) t (updateJet X uIdx 0 w)) =
          fun w ↦ X (vIdx a) 0 + (-g a) w := by
        ext w; rw [hF_sub, updateJet_ne_var (hvu a), updateJet_apply_self, sub_eq_add_neg]; rfl
      rw [partialJet_def, hfun, deriv_const_add, deriv.neg]
    have hp_other : ∀ j, j ≠ vIdx a → j ≠ uIdx → partialJet (F (subEq a)) j 0 t X = 0 := by
      intro j hjv hju
      refine partialJet_eq_zero_of_indep fun w ↦ ?_
      rw [hF_sub, hF_sub, updateJet_ne_var hjv.symm, updateJet_ne_var hju.symm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (vIdx a)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨(hvu a).symm, Finset.mem_univ uIdx⟩),
      hp_v, hp_u, Finset.sum_eq_zero fun j hj ↦ by
        rcases Finset.mem_erase.mp hj with ⟨hju, hj'⟩
        rcases Finset.mem_erase.mp hj' with ⟨hjv, _⟩
        rw [hp_other j hjv hju, zero_mul]]
    ring
  · rw [diffMultiDAE_apply, subODEIndicator_of_notMem_range hi, Function.iterate_zero_apply,
      diffSubODEDAE_of_notMem_range F uIdx vIdx g hi]

/-- Sub-ODE inserted jet DAE `F̄`, replacing each equation `subEq a` (`a : κ`) by
`X (vIdx a) 1 - h a (X uIdx 0) (fun b ↦ X (vIdx b) 0) * X uIdx 1` while keeping all equations
outside `Set.range subEq` unchanged. -/
noncomputable def insertSubODEDAE [Ring 𝕜] [Fintype κ] [DecidableEq ι]
    (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (subEq : κ → ι) (uIdx : ι) (vIdx : κ → ι)
    (h : κ → 𝕜 → (κ → 𝕜) → 𝕜) (i : ι) (t : 𝕜) (X : ι → ℕ → 𝕜) : 𝕜 :=
  if hex : ∃ a, subEq a = i then
    let a := Classical.choose hex
    X (vIdx a) 1 - h a (X uIdx 0) (fun b ↦ X (vIdx b) 0) * X uIdx 1
  else F i t X
theorem insertSubODEDAE_def [Ring 𝕜] [Fintype κ] [DecidableEq ι]
    (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) (subEq : κ → ι) (uIdx : ι) (vIdx : κ → ι)
    (h : κ → 𝕜 → (κ → 𝕜) → 𝕜) (i : ι) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    insertSubODEDAE F subEq uIdx vIdx h i t X =
      if hex : ∃ a, subEq a = i then
        let a := Classical.choose hex
        X (vIdx a) 1 - h a (X uIdx 0) (fun b ↦ X (vIdx b) 0) * X uIdx 1
      else F i t X := by rfl

@[simp] theorem insertSubODEDAE_subEq [Ring 𝕜] [Fintype κ] [DecidableEq ι]
    (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) {subEq : κ → ι} (hsubEq : Function.Injective subEq)
    (uIdx : ι) (vIdx : κ → ι) (h : κ → 𝕜 → (κ → 𝕜) → 𝕜) (a : κ) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    insertSubODEDAE F subEq uIdx vIdx h (subEq a) t X =
      X (vIdx a) 1 - h a (X uIdx 0) (fun b ↦ X (vIdx b) 0) * X uIdx 1 := by
  have hex : ∃ b, subEq b = subEq a := ⟨a, rfl⟩
  rw [insertSubODEDAE_def, dite_eq_left_of_eq_true (eq_true hex),
    hsubEq (Classical.choose_spec hex)]

@[simp, grind =] theorem insertSubODEDAE_of_notMem_range [Ring 𝕜] [Fintype κ] [DecidableEq ι]
    (F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜) {subEq : κ → ι} (uIdx : ι) (vIdx : κ → ι)
    (h : κ → 𝕜 → (κ → 𝕜) → 𝕜) {i : ι} (hi : i ∉ Set.range subEq) (t : 𝕜) (X : ι → ℕ → 𝕜) :
    insertSubODEDAE F subEq uIdx vIdx h i t X = F i t X := by
  rw [insertSubODEDAE_def]; exact dite_eq_right_of_eq_false (eq_false hi)

end Setup

/-! ### Part 2: Forward solution inclusion and Lipschitz converse -/

section SolutionEquivalence

variable {𝕜 ι κ : Type*} [NontriviallyNormedField 𝕜] [Fintype κ] [DecidableEq ι]

/-- **Forward local solution inclusion (`F = 0 ⟹ F̄ = 0` near `t₀`).** If `x` solves `F = 0`
near `t₀` where `F (subEq a)` imposes `v_a - g_a(u) = 0`, `s ↦ x s uIdx` is differentiable and
valued in `D` near `t₀`, and `g` generates `h` on `D`, then each `s ↦ x s (vIdx a)` is
differentiable near `t₀`, `x` solves `insertSubODEDAE F subEq uIdx vIdx h = 0` near `t₀`, and `x`
satisfies the built-in initial values `x t₀ (vIdx a) = g a (x t₀ uIdx)`. -/
theorem IsJetDAESolutionNear.insertSubODEDAE
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {subEq : κ → ι} (hsubEq : Function.Injective subEq)
    {uIdx : ι} {vIdx : κ → ι} {g : κ → 𝕜 → 𝕜} {h : κ → 𝕜 → (κ → 𝕜) → 𝕜} {D : Set 𝕜}
    {x : 𝕜 → ι → 𝕜} {t₀ : 𝕜} (hsol : IsJetDAESolutionNear F x t₀)
    (hF_sub : ∀ a s Y, F (subEq a) s Y = Y (vIdx a) 0 - g a (Y uIdx 0))
    (hg : ∀ a, ∀ u ∈ D, HasDerivAt (g a) (h a u (fun b ↦ g b u)) u)
    (huD : ∀ᶠ t in 𝓝 t₀, x t uIdx ∈ D)
    (hu_diff : ∀ᶠ t in 𝓝 t₀, DifferentiableAt 𝕜 (fun s ↦ x s uIdx) t) :
    (∀ᶠ t in 𝓝 t₀, ∀ a,
      HasDerivAt (fun s ↦ x s (vIdx a))
        (h a (x t uIdx) (fun b ↦ x t (vIdx b)) * deriv (fun s ↦ x s uIdx) t) t) ∧
      IsJetDAESolutionNear
        (Papers.arxiv_2503_21078.insertSubODEDAE F subEq uIdx vIdx h) x t₀ ∧
      ∀ a, x t₀ (vIdx a) = g a (x t₀ uIdx) := by
  have hv_eq : ∀ᶠ t in 𝓝 t₀, ∀ a, x t (vIdx a) = g a (x t uIdx) :=
    hsol.mono fun t ht a ↦ sub_eq_zero.mp (by simpa [hF_sub] using ht (subEq a))
  have hv_der : ∀ᶠ t in 𝓝 t₀, ∀ a,
      HasDerivAt (fun s ↦ x s (vIdx a))
        (h a (x t uIdx) (fun b ↦ x t (vIdx b)) * deriv (fun s ↦ x s uIdx) t) t := by
    filter_upwards [hv_eq, hv_eq.eventually_nhds, huD, hu_diff] with t hvt hv_nh huDt hudt a
    have hcomp := (hg a (x t uIdx) huDt).scomp t hudt.hasDerivAt
    rw [smul_eq_mul, mul_comm, ← funext hvt] at hcomp
    exact hcomp.congr_of_eventuallyEq (hv_nh.mono fun s hs ↦ hs a)
  refine ⟨hv_der, (hsol.and hv_der).mono fun t ⟨ht_sol, ht_der⟩ i ↦ ?_,
    fun a ↦ hv_eq.self_of_nhds a⟩
  by_cases hi : i ∈ Set.range subEq
  · rcases hi with ⟨a, rfl⟩
    rw [insertSubODEDAE_subEq F hsubEq]
    simpa [jetProlong_succ, jetProlong_zero, sub_eq_zero] using (ht_der a).deriv
  · rw [insertSubODEDAE_of_notMem_range F uIdx vIdx h hi]; exact ht_sol i

/-- **Forward open-set solution inclusion (`F = 0 ⟹ F̄ = 0` on open `U`).** On any open set
`U : Set 𝕜`, if `x` solves `F = 0` on `U`, `s ↦ x s uIdx` is differentiable at every `t ∈ U` with
`x t uIdx ∈ D`, and `g` generates `h` on `D`, then each `s ↦ x s (vIdx a)` is differentiable on
`U`, `x` solves `insertSubODEDAE F subEq uIdx vIdx h = 0` on `U`, and
`x t (vIdx a) = g a (x t uIdx)` holds for every `t ∈ U`. -/
theorem IsJetDAESolutionOn.insertSubODEDAE
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {subEq : κ → ι} (hsubEq : Function.Injective subEq)
    {uIdx : ι} {vIdx : κ → ι} {g : κ → 𝕜 → 𝕜} {h : κ → 𝕜 → (κ → 𝕜) → 𝕜} {D U : Set 𝕜}
    {x : 𝕜 → ι → 𝕜} (hsol : IsJetDAESolutionOn F x U) (hU : IsOpen U)
    (hF_sub : ∀ a s Y, F (subEq a) s Y = Y (vIdx a) 0 - g a (Y uIdx 0))
    (hg : ∀ a, ∀ u ∈ D, HasDerivAt (g a) (h a u (fun b ↦ g b u)) u)
    (huD : ∀ t ∈ U, x t uIdx ∈ D)
    (hu_diff : ∀ t ∈ U, DifferentiableAt 𝕜 (fun s ↦ x s uIdx) t) :
    (∀ t ∈ U, ∀ a,
      HasDerivAt (fun s ↦ x s (vIdx a))
        (h a (x t uIdx) (fun b ↦ x t (vIdx b)) * deriv (fun s ↦ x s uIdx) t) t) ∧
      IsJetDAESolutionOn
        (Papers.arxiv_2503_21078.insertSubODEDAE F subEq uIdx vIdx h) x U ∧
      ∀ t ∈ U, ∀ a, x t (vIdx a) = g a (x t uIdx) := by
  have hloc : ∀ t ∈ U,
      (∀ a, HasDerivAt (fun s ↦ x s (vIdx a))
        (h a (x t uIdx) (fun b ↦ x t (vIdx b)) * deriv (fun s ↦ x s uIdx) t) t) ∧
      (∀ i, Papers.arxiv_2503_21078.insertSubODEDAE F subEq uIdx vIdx h i t (jetProlong x t) =
        0) ∧
      (∀ a, x t (vIdx a) = g a (x t uIdx)) := by
    intro t ht
    have hU_nhds : U ∈ 𝓝 t := hU.mem_nhds ht
    obtain ⟨hder, hbar, hinit⟩ := IsJetDAESolutionNear.insertSubODEDAE hsubEq
      (hsol.isJetDAESolutionNear hU_nhds) hF_sub hg
      (Filter.eventually_of_mem hU_nhds huD) (Filter.eventually_of_mem hU_nhds hu_diff)
    exact ⟨hder.self_of_nhds, hbar.self_of_nhds, hinit⟩
  exact ⟨fun t ht a ↦ (hloc t ht).1 a,
    fun t ht i ↦ (hloc t ht).2.1 i, fun t ht a ↦ (hloc t ht).2.2 a⟩

end SolutionEquivalence

section RealConverse

variable {ι κ : Type*} [Fintype κ] [DecidableEq ι]

/-- **Converse solution equivalence on an open interval (`F̄ = 0 + BIV ⟹ F = 0`).** Over `ℝ` on
`I = Set.Ioo t₁ t₂` with `t₀ ∈ I`, if `x` solves `insertSubODEDAE F subEq uIdx vIdx h = 0` on `I`
with differentiable components `vIdx a`, satisfies the built-in initial values
`x t₀ (vIdx a) = g a (x t₀ uIdx)`, `s ↦ x s uIdx` is `C^1` on `I` with values in `D`, `g` solves
`g' = h(u, g(u))` on `D`, and `v ↦ fun a ↦ h a (x t uIdx) v` is `LipschitzOnWith K` on a tube
`s t` containing both `(fun a ↦ x t (vIdx a))` and `(fun a ↦ g a (x t uIdx))` (requiring zero
monotonicity on `u(t)`), then `x t (vIdx a) = g a (x t uIdx)` for all `t ∈ I` and `x` solves
`F = 0` on `I`. -/
theorem isJetDAESolutionOn_of_insertSubODEDAE_lipschitzOnWith
    {F : ι → ℝ → (ι → ℕ → ℝ) → ℝ} {subEq : κ → ι} (hsubEq : Function.Injective subEq)
    {uIdx : ι} {vIdx : κ → ι} {g : κ → ℝ → ℝ} {h : κ → ℝ → (κ → ℝ) → ℝ}
    {D : Set ℝ} {s : ℝ → Set (κ → ℝ)} {K : ℝ≥0} {t₁ t₂ t₀ : ℝ} {x : ℝ → ι → ℝ}
    (ht₀ : t₀ ∈ Set.Ioo t₁ t₂)
    (hsol : IsJetDAESolutionOn (insertSubODEDAE F subEq uIdx vIdx h) x (Set.Ioo t₁ t₂))
    (hbiv : ∀ a, x t₀ (vIdx a) = g a (x t₀ uIdx))
    (hF_sub : ∀ a τ Y, F (subEq a) τ Y = Y (vIdx a) 0 - g a (Y uIdx 0))
    (hg : ∀ a, ∀ u ∈ D, HasDerivAt (g a) (h a u (fun b ↦ g b u)) u)
    (hu_c1 : ContDiffOn ℝ 1 (fun τ ↦ x τ uIdx) (Set.Ioo t₁ t₂))
    (huD : ∀ t ∈ Set.Ioo t₁ t₂, x t uIdx ∈ D)
    (hv_diff : ∀ t ∈ Set.Ioo t₁ t₂, ∀ a, DifferentiableAt ℝ (fun τ ↦ x τ (vIdx a)) t)
    (hlip : ∀ t ∈ Set.Ioo t₁ t₂, LipschitzOnWith K (fun v a ↦ h a (x t uIdx) v) (s t))
    (hvs : ∀ t ∈ Set.Ioo t₁ t₂, (fun a ↦ x t (vIdx a)) ∈ s t)
    (hgs : ∀ t ∈ Set.Ioo t₁ t₂, (fun a ↦ g a (x t uIdx)) ∈ s t) :
    (∀ t ∈ Set.Ioo t₁ t₂, ∀ a, x t (vIdx a) = g a (x t uIdx)) ∧
      IsJetDAESolutionOn F x (Set.Ioo t₁ t₂) := by
  let u : ℝ → ℝ := fun τ ↦ x τ uIdx
  let w₁ : ℝ → κ → ℝ := fun τ a ↦ x τ (vIdx a)
  let w₂ : ℝ → κ → ℝ := fun τ a ↦ g a (u τ)
  let V : ℝ → (κ → ℝ) → κ → ℝ := fun τ v ↦ deriv u τ • fun a ↦ h a (u τ) v
  have hu_diff : ∀ τ ∈ Set.Ioo t₁ t₂, DifferentiableAt ℝ u τ := fun τ hτ ↦
    (hu_c1.contDiffAt (isOpen_Ioo.mem_nhds hτ)).differentiableAt one_ne_zero
  have hdu_cont : ContinuousOn (deriv u) (Set.Ioo t₁ t₂) := by
    have hc0 : ContDiffOn ℝ 0 (derivWithin u (Set.Ioo t₁ t₂)) (Set.Ioo t₁ t₂) :=
      hu_c1.derivWithin isOpen_Ioo.uniqueDiffOn (m := 0) le_rfl
    exact hc0.continuousOn.congr fun τ hτ ↦ (derivWithin_of_isOpen isOpen_Ioo hτ).symm
  have hw₁_der : ∀ τ ∈ Set.Ioo t₁ t₂, HasDerivAt w₁ (V τ (w₁ τ)) τ := by
    intro τ hτ
    refine hasDerivAt_pi.mpr fun a ↦ ?_
    have hrow := hsol τ hτ (subEq a)
    simp only [insertSubODEDAE_subEq F hsubEq, jetProlong_succ, jetProlong_zero,
      sub_eq_zero] at hrow
    have hd := (hv_diff τ hτ a).hasDerivAt
    rw [hrow, mul_comm] at hd
    exact hd
  have hw₂_der : ∀ τ ∈ Set.Ioo t₁ t₂, HasDerivAt w₂ (V τ (w₂ τ)) τ := by
    intro τ hτ
    refine hasDerivAt_pi.mpr fun a ↦ ?_
    exact (hg a (u τ) (huD τ hτ)).scomp τ (hu_diff τ hτ).hasDerivAt
  have heq : ∀ t ∈ Set.Ioo t₁ t₂, ∀ a, x t (vIdx a) = g a (x t uIdx) := by
    intro t ht
    let a' : ℝ := (t₁ + min t₀ t) / 2
    let b' : ℝ := (max t₀ t + t₂) / 2
    have ha' : t₁ < a' ∧ a' < min t₀ t := by
      have := lt_min ht₀.1 ht.1; dsimp [a']; constructor <;> linarith
    have hb' : max t₀ t < b' ∧ b' < t₂ := by
      have := max_lt ht₀.2 ht.2; dsimp [b']; constructor <;> linarith
    have hsub_cc : Set.Icc a' b' ⊆ Set.Ioo t₁ t₂ := fun τ hτ ↦
      ⟨lt_of_lt_of_le ha'.1 hτ.1, lt_of_le_of_lt hτ.2 hb'.2⟩
    have ht₀_in : t₀ ∈ Set.Ioo a' b' :=
      ⟨lt_of_lt_of_le ha'.2 (min_le_left t₀ t), lt_of_le_of_lt (le_max_left t₀ t) hb'.1⟩
    have ht_cc : t ∈ Set.Icc a' b' :=
      ⟨le_of_lt (lt_of_lt_of_le ha'.2 (min_le_right t₀ t)),
        le_of_lt (lt_of_le_of_lt (le_max_right t₀ t) hb'.1)⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hdu_cont.mono hsub_cc)
    let Mnn : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
    have hV_lip : ∀ τ ∈ Set.Ioo a' b', LipschitzOnWith (Mnn * K) (V τ) (s τ) := by
      intro τ hτ
      have hτ_cc : τ ∈ Set.Icc a' b' := Set.Ioo_subset_Icc_self hτ
      have hτ_I : τ ∈ Set.Ioo t₁ t₂ := hsub_cc hτ_cc
      have hbd : ‖deriv u τ‖ ≤ (Mnn : ℝ) := (hM τ hτ_cc).trans (le_max_left M 0)
      refine LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ ↦ ?_
      rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm]
      calc ‖deriv u τ‖ * dist (fun a ↦ h a (u τ) v₁) (fun a ↦ h a (u τ) v₂)
          ≤ (Mnn : ℝ) * ((K : ℝ) * dist v₁ v₂) :=
            mul_le_mul hbd ((hlip τ hτ_I).dist_le_mul v₁ hv₁ v₂ hv₂) dist_nonneg Mnn.2
        _ = ((Mnn * K : ℝ≥0) : ℝ) * dist v₁ v₂ := by push_cast; ring
    have hw₁_cont : ContinuousOn w₁ (Set.Icc a' b') := fun τ hτ ↦
      (hw₁_der τ (hsub_cc hτ)).continuousAt.continuousWithinAt
    have hw₂_cont : ContinuousOn w₂ (Set.Icc a' b') := fun τ hτ ↦
      (hw₂_der τ (hsub_cc hτ)).continuousAt.continuousWithinAt
    have heq_on := ODE_solution_unique_of_mem_Icc hV_lip ht₀_in hw₁_cont
      (fun τ hτ ↦ hw₁_der τ (hsub_cc (Set.Ioo_subset_Icc_self hτ)))
      (fun τ hτ ↦ hvs τ (hsub_cc (Set.Ioo_subset_Icc_self hτ)))
      hw₂_cont
      (fun τ hτ ↦ hw₂_der τ (hsub_cc (Set.Ioo_subset_Icc_self hτ)))
      (fun τ hτ ↦ hgs τ (hsub_cc (Set.Ioo_subset_Icc_self hτ)))
      (funext hbiv)
    exact congrFun (heq_on ht_cc)
  refine ⟨heq, fun t ht i ↦ ?_⟩
  by_cases hi : i ∈ Set.range subEq
  · rcases hi with ⟨a, rfl⟩
    rw [hF_sub, jetProlong_zero, jetProlong_zero, heq t ht a, sub_self]
  · have hbar := hsol t ht i
    rwa [insertSubODEDAE_of_notMem_range F uIdx vIdx h hi] at hbar

/-- Global-in-`v` Lipschitz converse on `Set.Ioo t₁ t₂`: if `v ↦ fun a ↦ h a u v` is `K`-Lipschitz
for every `u ∈ D`, then any `C^1`-input trajectory solving `insertSubODEDAE = 0` with built-in
initial values at `t₀ ∈ Set.Ioo t₁ t₂` solves the original DAE `F = 0` on `Set.Ioo t₁ t₂`. -/
theorem isJetDAESolutionOn_of_insertSubODEDAE_lipschitzWith
    {F : ι → ℝ → (ι → ℕ → ℝ) → ℝ} {subEq : κ → ι} (hsubEq : Function.Injective subEq)
    {uIdx : ι} {vIdx : κ → ι} {g : κ → ℝ → ℝ} {h : κ → ℝ → (κ → ℝ) → ℝ}
    {D : Set ℝ} {K : ℝ≥0} {t₁ t₂ t₀ : ℝ} {x : ℝ → ι → ℝ}
    (ht₀ : t₀ ∈ Set.Ioo t₁ t₂)
    (hsol : IsJetDAESolutionOn (insertSubODEDAE F subEq uIdx vIdx h) x (Set.Ioo t₁ t₂))
    (hbiv : ∀ a, x t₀ (vIdx a) = g a (x t₀ uIdx))
    (hF_sub : ∀ a τ Y, F (subEq a) τ Y = Y (vIdx a) 0 - g a (Y uIdx 0))
    (hg : ∀ a, ∀ u ∈ D, HasDerivAt (g a) (h a u (fun b ↦ g b u)) u)
    (hu_c1 : ContDiffOn ℝ 1 (fun τ ↦ x τ uIdx) (Set.Ioo t₁ t₂))
    (huD : ∀ t ∈ Set.Ioo t₁ t₂, x t uIdx ∈ D)
    (hv_diff : ∀ t ∈ Set.Ioo t₁ t₂, ∀ a, DifferentiableAt ℝ (fun τ ↦ x τ (vIdx a)) t)
    (hlip : ∀ u ∈ D, LipschitzWith K (fun v a ↦ h a u v)) :
    (∀ t ∈ Set.Ioo t₁ t₂, ∀ a, x t (vIdx a) = g a (x t uIdx)) ∧
      IsJetDAESolutionOn F x (Set.Ioo t₁ t₂) :=
  isJetDAESolutionOn_of_insertSubODEDAE_lipschitzOnWith hsubEq ht₀ hsol hbiv hF_sub hg hu_c1 huD
    hv_diff (s := fun _ ↦ Set.univ) (fun t ht ↦ (hlip (x t uIdx) (huD t ht)).lipschitzOnWith)
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)

end RealConverse

/-! ### Part 3: Signature matrices, HVT re-routing, offset adjustment, and `S`-amenability -/

section SignatureEntrywise

variable {𝕜 ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- Inserted signature matrix `Σ̄`, setting row `subEq a` equal to `1` at `uIdx` and `vIdx a`, `0`
at `vIdx b` (`b ≠ a`), and `⊥` elsewhere, while keeping rows outside `Set.range subEq` equal to
`S`. -/
def insertSubODESig (S : Matrix ι ι (WithBot ℤ)) (subEq : κ → ι) (uIdx : ι)
    (vIdx : κ → ι) : Matrix ι ι (WithBot ℤ) :=
  Matrix.of fun i j ↦
    if ∃ a, subEq a = i then
      if j = uIdx ∨ ∃ a, subEq a = i ∧ vIdx a = j then 1
      else if ∃ b, vIdx b = j then 0
      else ⊥
    else S i j
theorem insertSubODESig_def (S : Matrix ι ι (WithBot ℤ)) (subEq : κ → ι) (uIdx : ι)
    (vIdx : κ → ι) : insertSubODESig S subEq uIdx vIdx = Matrix.of fun i j ↦
      if ∃ a, subEq a = i then
        if j = uIdx ∨ ∃ a, subEq a = i ∧ vIdx a = j then 1
        else if ∃ b, vIdx b = j then 0
        else ⊥
      else S i j := by rfl

@[simp] theorem insertSubODESig_subEq (S : Matrix ι ι (WithBot ℤ)) {subEq : κ → ι}
    (hsubEq : Function.Injective subEq) (uIdx : ι) (vIdx : κ → ι) (a : κ) (j : ι) :
    insertSubODESig S subEq uIdx vIdx (subEq a) j =
      if j = uIdx ∨ vIdx a = j then 1 else if ∃ b, vIdx b = j then 0 else ⊥ := by
  have hex : ∃ b, subEq b = subEq a := ⟨a, rfl⟩
  have heq : (∃ b, subEq b = subEq a ∧ vIdx b = j) ↔ vIdx a = j :=
    ⟨fun ⟨b, hb, hv⟩ ↦ hsubEq hb ▸ hv, fun hv ↦ ⟨a, rfl, hv⟩⟩
  simp [insertSubODESig_def, hex, heq]

@[simp, grind =] theorem insertSubODESig_of_notMem_range (S : Matrix ι ι (WithBot ℤ))
    {subEq : κ → ι} (uIdx : ι) (vIdx : κ → ι) {i : ι} (hi : i ∉ Set.range subEq) (j : ι) :
    insertSubODESig S subEq uIdx vIdx i j = S i j := by
  simp only [insertSubODESig_def, Matrix.of_apply, ite_eq_right_iff]
  rintro ⟨a, rfl⟩; exact False.elim (hi ⟨a, rfl⟩)

/-- `insertSubODEDAE` satisfies `HasSignatureBound` with `insertSubODESig S subEq uIdx vIdx`. -/
theorem hasSignatureBound_insertSubODEDAE [Ring 𝕜]
    {F : ι → 𝕜 → (ι → ℕ → 𝕜) → 𝕜} {S : Matrix ι ι (WithBot ℤ)} (hF : HasSignatureBound F S)
    {subEq : κ → ι} (hsubEq : Function.Injective subEq) (uIdx : ι) {vIdx : κ → ι}
    (hvIdx : Function.Injective vIdx) (hvu : ∀ a, vIdx a ≠ uIdx)
    (h : κ → 𝕜 → (κ → 𝕜) → 𝕜) :
    HasSignatureBound (insertSubODEDAE F subEq uIdx vIdx h)
      (insertSubODESig S subEq uIdx vIdx) := by
  classical
  refine ⟨fun i j ↦ ?_, fun i j d hlt t X w ↦ ?_⟩
  · by_cases hi : i ∈ Set.range subEq
    · rcases hi with ⟨a, rfl⟩
      rw [insertSubODESig_subEq S hsubEq]
      split_ifs <;> [exact Or.inr zero_le_one; exact Or.inr le_rfl; exact Or.inl rfl]
    · rw [insertSubODESig_of_notMem_range S uIdx vIdx hi]; exact hF.1 i j
  · by_cases hi : i ∈ Set.range subEq
    · rcases hi with ⟨a, rfl⟩
      rw [insertSubODEDAE_subEq F hsubEq, insertSubODEDAE_subEq F hsubEq]
      rw [insertSubODESig_subEq S hsubEq] at hlt
      by_cases hj1 : j = uIdx ∨ vIdx a = j
      · simp only [hj1, ↓reduceIte] at hlt
        have hd1 : 1 < d := by have := WithBot.coe_lt_coe.mp hlt; omega
        have hd0 : (0 : ℕ) ≠ d := by omega
        have hd1' : (1 : ℕ) ≠ d := by omega
        have hv1 : updateJet X j d w (vIdx a) 1 = X (vIdx a) 1 := by
          by_cases hv : vIdx a = j <;> [subst hv; skip]
          · exact updateJet_ne_ord hd1' X _ w
          · exact updateJet_ne_var hv X d 1 w
        have hu0 : updateJet X j d w uIdx 0 = X uIdx 0 := by
          by_cases hu : uIdx = j <;> [subst hu; skip]
          · exact updateJet_ne_ord hd0 X _ w
          · exact updateJet_ne_var hu X d 0 w
        have hu1 : updateJet X j d w uIdx 1 = X uIdx 1 := by
          by_cases hu : uIdx = j <;> [subst hu; skip]
          · exact updateJet_ne_ord hd1' X _ w
          · exact updateJet_ne_var hu X d 1 w
        have hvb : (fun b ↦ updateJet X j d w (vIdx b) 0) = fun b ↦ X (vIdx b) 0 := by
          ext b; by_cases hb : vIdx b = j <;> [subst hb; skip]
          · exact updateJet_ne_ord hd0 X _ w
          · exact updateJet_ne_var hb X d 0 w
        rw [hv1, hu0, hu1, hvb]
      · push Not at hj1
        by_cases hjb : ∃ b, vIdx b = j
        · simp only [hj1.1, hj1.2, or_self, ↓reduceIte, hjb] at hlt
          have hd0 : (0 : ℕ) ≠ d := by have := WithBot.coe_lt_coe.mp hlt; omega
          rcases hjb with ⟨b, rfl⟩
          have hvb : (fun c ↦ updateJet X (vIdx b) d w (vIdx c) 0) = fun c ↦ X (vIdx c) 0 := by
            ext c; by_cases hc : c = b
            · subst hc; exact updateJet_ne_ord hd0 X _ w
            · exact updateJet_ne_var (fun heq ↦ hc (hvIdx heq)) X d 0 w
          rw [updateJet_ne_var hj1.2 X d 1 w, updateJet_ne_var (hvu b).symm X d 0 w,
            updateJet_ne_var (hvu b).symm X d 1 w, hvb]
        · push Not at hjb
          have hvb : (fun c ↦ updateJet X j d w (vIdx c) 0) = fun c ↦ X (vIdx c) 0 :=
            funext fun c ↦ updateJet_ne_var (hjb c) X d 0 w
          rw [updateJet_ne_var hj1.2 X d 1 w, updateJet_ne_var hj1.1.symm X d 0 w,
            updateJet_ne_var hj1.1.symm X d 1 w, hvb]
    · rw [insertSubODEDAE_of_notMem_range F uIdx vIdx h hi,
        insertSubODEDAE_of_notMem_range F uIdx vIdx h hi]
      rw [insertSubODESig_of_notMem_range S uIdx vIdx hi] at hlt
      exact hF.2 i j d hlt t X w

/-- Entry formula for `diffMultiSig (subODEIndicator subEq) S` on a sub-ODE equation row
`subEq a`. -/
theorem diffMultiSig_subEq_apply {S : Matrix ι ι (WithBot ℤ)} {subEq : κ → ι}
    {uIdx : ι} {vIdx : κ → ι}
    (hS_sub : ∀ a j, S (subEq a) j = if j = uIdx ∨ vIdx a = j then 0 else ⊥) (a : κ) (j : ι) :
    diffMultiSig (subODEIndicator subEq) S (subEq a) j =
      if j = uIdx ∨ vIdx a = j then 1 else ⊥ := by
  rw [diffMultiSig_apply, subODEIndicator_subEq, hS_sub]; split_ifs <;> rfl

/-- Entrywise domination `diffMultiSig (subODEIndicator subEq) S ≤`
`insertSubODESig S subEq uIdx vIdx`. -/
theorem diffMultiSig_le_insertSubODESig {S : Matrix ι ι (WithBot ℤ)} {subEq : κ → ι}
    (hsubEq : Function.Injective subEq) {uIdx : ι} {vIdx : κ → ι}
    (hS_sub : ∀ a j, S (subEq a) j = if j = uIdx ∨ vIdx a = j then 0 else ⊥) (i j : ι) :
    diffMultiSig (subODEIndicator subEq) S i j ≤ insertSubODESig S subEq uIdx vIdx i j := by
  by_cases hi : i ∈ Set.range subEq
  · rcases hi with ⟨a, rfl⟩
    rw [diffMultiSig_subEq_apply hS_sub, insertSubODESig_subEq S hsubEq]
    split_ifs <;> simp
  · rw [diffMultiSig_apply, subODEIndicator_of_notMem_range hi, Nat.cast_zero, WithBot.coe_zero,
      add_zero, insertSubODESig_of_notMem_range S uIdx vIdx hi]

/-- In the scalar case `[Subsingleton κ]` (`m = 1`), `insertSubODESig` coincides identically with
`diffMultiSig (subODEIndicator subEq) S`. -/
theorem insertSubODESig_eq_diffMultiSig_of_subsingleton [Subsingleton κ]
    {S : Matrix ι ι (WithBot ℤ)} {subEq : κ → ι} (hsubEq : Function.Injective subEq)
    {uIdx : ι} {vIdx : κ → ι}
    (hS_sub : ∀ a j, S (subEq a) j = if j = uIdx ∨ vIdx a = j then 0 else ⊥) :
    insertSubODESig S subEq uIdx vIdx = diffMultiSig (subODEIndicator subEq) S := by
  ext i j
  by_cases hi : i ∈ Set.range subEq
  · rcases hi with ⟨a, rfl⟩
    rw [insertSubODESig_subEq S hsubEq, diffMultiSig_subEq_apply hS_sub]
    split_ifs with h1 h2
    · rfl
    · rcases h2 with ⟨b, rfl⟩
      exact False.elim (h1 (Or.inr (congrArg vIdx (Subsingleton.elim a b))))
    · rfl
  · rw [insertSubODESig_of_notMem_range S uIdx vIdx hi, diffMultiSig_apply,
      subODEIndicator_of_notMem_range hi, Nat.cast_zero, WithBot.coe_zero, add_zero]

/-- Whenever `(c*, d*)` is feasible for `diffMultiSig` and all `c* (subEq a)` coincide, `(c*, d*)`
is feasible for `insertSubODESig` with strict off-diagonal slack
`1 ≤ d* (vIdx b) - c* (subEq a)`. -/
theorem isFeasibleOffsets_insertSubODESig_of_subEq_const
    {S : Matrix ι ι (WithBot ℤ)} {subEq : κ → ι} (hsubEq : Function.Injective subEq)
    {uIdx : ι} {vIdx : κ → ι}
    (hS_sub : ∀ a j, S (subEq a) j = if j = uIdx ∨ vIdx a = j then 0 else ⊥)
    {cStar dStar : ι → ℤ}
    (hfeas : IsFeasibleOffsets (diffMultiSig (subODEIndicator subEq) S) cStar dStar)
    (hconst : ∀ a b, cStar (subEq a) = cStar (subEq b)) :
    IsFeasibleOffsets (insertSubODESig S subEq uIdx vIdx) cStar dStar ∧
      ∀ a b, 1 ≤ dStar (vIdx b) - cStar (subEq a) := by
  have h1 : ∀ a b, 1 ≤ dStar (vIdx b) - cStar (subEq a) := fun a b ↦ by
    have hbb := hfeas.entry_le (subEq b) (vIdx b)
    rw [diffMultiSig_subEq_apply hS_sub] at hbb
    simp only [or_true, ↓reduceIte, hconst b a] at hbb
    exact WithBot.coe_le_coe.mp hbb
  refine ⟨⟨hfeas.1, fun i j ↦ ?_⟩, h1⟩
  by_cases hi : i ∈ Set.range subEq
  · rcases hi with ⟨a, rfl⟩
    rw [insertSubODESig_subEq S hsubEq]
    by_cases hj1 : j = uIdx ∨ vIdx a = j
    · simp only [hj1, ↓reduceIte]
      have hle := hfeas.entry_le (subEq a) j
      rw [diffMultiSig_subEq_apply hS_sub] at hle
      simpa [hj1] using hle
    · by_cases hjb : ∃ b, vIdx b = j
      · rcases hjb with ⟨b, rfl⟩
        simp only [hj1, ↓reduceIte, exists_apply_eq_apply]
        exact WithBot.coe_le_coe.mpr (by have := h1 a b; omega)
      · simp [hj1, hjb]
  · rw [insertSubODESig_of_notMem_range S uIdx vIdx hi]
    have hle := hfeas.entry_le i j
    rwa [diffMultiSig_apply, subODEIndicator_of_notMem_range hi, Nat.cast_zero,
      WithBot.coe_zero, add_zero] at hle

end SignatureEntrywise

end Papers.arxiv_2503_21078
