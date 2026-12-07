module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Meng, Andrés Gómez, Rahul Mazumder,
   "Computation of Least Trimmed Squares: A Branch-and-Bound framework with Hyperplane
   Arrangement Enhancements", arXiv:2604.11584 (v1), https://arxiv.org/abs/2604.11584. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11584.Incumbent

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.Compact

/-!
# Strong Augmented Lagrangian Duality at Branch-and-Bound Nodes

This module proves exact strong augmented Lagrangian duality for the generic
branch-and-bound node relaxation $f_R(\beta; \mathrm{nodeBoxOfSets}(F_0, F_-, F_+))$ under standard
Lean axioms, using affine and homogeneous Farkas duality on the linear residual-band constraints
together with $\tilde{\lambda}$-strong convexity and continuous differentiability of `nodeAugLag`.

## Main declarations

* `Papers.arxiv_2604_11584.IsNodePolyFeasible`,
  `Papers.arxiv_2604_11584.fR_nodeBoxOfSets_eq_coe_of_feasible`,
  `Papers.arxiv_2604_11584.fR_nodeBoxOfSets_eq_top_of_not_feasible`: characterization of the
  effective domain of $f_R(\cdot; \mathrm{nodeBoxOfSets}(F_0, F_-, F_+))$ as a closed polyhedron in
  $\mathbb{R}^p$ on which $f_R$ agrees with `nodeAugLag ... 0 0 0 ρ`.
* `Papers.arxiv_2604_11584.exists_opt_multipliers_nodeAugLag`: primal-dual attainment of
  $\bar{\zeta} = \max_{\nu \ge 0} \min_\beta L_\rho(\beta, \nu)$ whenever the node relaxation is
  feasible.
* `Papers.arxiv_2604_11584.prop_node_strong_duality`: unconditional extended-real strong duality
  $\sup_{\nu \ge 0} \inf_\beta L_\rho(\beta, \nu) = \inf_\beta f_R(\beta; b)$ across both feasible
  and infeasible branch-and-bound nodes.

## Source correspondence

Read against `Sections/Optimization.tex` (lines 150–160):
* `Optimization.tex`, `eq:node` (line 158): `IsNodePolyFeasible`,
  `exists_opt_multipliers_nodeAugLag`, `prop_node_strong_duality`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set Topology TauCeti
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2604_11584

private lemma ereal_coe_sum_nd {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

/-- Affine threshold polyhedron in `ℝ^p` corresponding to fixed node branching sets
`(F0, Fm, Fp)`. -/
@[expose]
def IsNodePolyFeasible {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (F0 Fm Fp : Finset (Fin n)) (β : EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ i ∈ F0, -residual X y β i - Real.sqrt (2 * μ) ≤ 0 ∧
    residual X y β i - Real.sqrt (2 * μ) ≤ 0) ∧
  (∀ i ∈ Fm, residual X y β i + Real.sqrt (2 * μ) ≤ 0) ∧
  (∀ i ∈ Fp, -residual X y β i + Real.sqrt (2 * μ) ≤ 0)

/-- On the feasible node polyhedron `IsNodePolyFeasible`, `fR` coincides with the real-valued
zero-multiplier augmented Lagrangian `nodeAugLag ... 0 0 0 ρ`. -/
theorem fR_nodeBoxOfSets_eq_coe_of_feasible {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam : ℝ) {μ : ℝ} (hμ : 0 < μ) (F0 Fm Fp : Finset (Fin n))
    (h0m : Disjoint F0 Fm) (h0p : Disjoint F0 Fp) (hmp : Disjoint Fm Fp)
    (d : Fin n → ℝ) (hd0 : ∀ i, 0 < d i) (hd1 : ∀ i, d i < 1 / 2) (ρ : ℝ)
    {β : EuclideanSpace ℝ (Fin p)} (hfeas : IsNodePolyFeasible X y μ F0 Fm Fp β) :
    let b := nodeBoxOfSets F0 Fm Fp
    fR X y lam μ b.lM b.lP b.uM b.uP d β =
      (nodeAugLag X y lam μ F0 Fm Fp d 0 0 0 ρ β : EReal) := by
  classical
  intro b
  let Fr : Finset (Fin n) := Finset.univ \ (F0 ∪ Fm ∪ Fp)
  have hpart : (Finset.univ : Finset (Fin n)) = F0 ∪ Fm ∪ Fp ∪ Fr := by
    ext i; simp only [Fr, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and]; tauto
  have h0m_p : Disjoint (F0 ∪ Fm) Fp := Finset.disjoint_union_left.mpr ⟨h0p, hmp⟩
  have h0mp_r : Disjoint (F0 ∪ Fm ∪ Fp) Fr := disjoint_sdiff_self_right
  rw [fR_def, nodeAugLag_def]
  have hsplit : ∑ i : Fin n, phi1D (residual X y β i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) =
      ∑ i ∈ F0, phi1D (residual X y β i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) +
      ∑ i ∈ Fm, phi1D (residual X y β i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) +
      ∑ i ∈ Fp, phi1D (residual X y β i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) +
      ∑ i ∈ Fr, phi1D (residual X y β i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union h0mp_r, Finset.sum_union h0m_p, Finset.sum_union h0m]
  rw [hsplit]
  have hF0 : ∑ i ∈ F0, phi1D (residual X y β i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) =
      ((∑ i ∈ F0, phi0 μ 0 0 ρ (residual X y β i) : ℝ) : EReal) := by
    rw [ereal_coe_sum_nd]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ∉ Fm := Finset.disjoint_left.mp h0m hi
    have hip : i ∉ Fp := Finset.disjoint_left.mp h0p hi
    have hb : b.lM i = 0 ∧ b.lP i = 0 ∧ b.uM i = 0 ∧ b.uP i = 0 := by
      simp [b, hi, him, hip]
    rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, prop_perspectiveLossSimple_fixedZero (hd0 i)]
    have hc := hfeas.1 i hi
    have hmem : residual X y β i ∈ Set.Icc (-Real.sqrt (2 * μ)) (Real.sqrt (2 * μ)) :=
      ⟨by linarith [hc.1], by linarith [hc.2]⟩
    rw [erealIndicator_of_mem hmem, add_zero, phi0_def,
      max_eq_right hc.1, max_eq_right hc.2]
    norm_cast; ring
  have hFm : ∑ i ∈ Fm, phi1D (residual X y β i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) =
      ((∑ i ∈ Fm, phiMinus μ 0 ρ (residual X y β i) : ℝ) : EReal) := by
    rw [ereal_coe_sum_nd]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i ∉ F0 := Finset.disjoint_right.mp h0m hi
    have hip : i ∉ Fp := Finset.disjoint_left.mp hmp hi
    have hb : b.lM i = 1 ∧ b.lP i = 0 ∧ b.uM i = 1 ∧ b.uP i = 0 := by
      simp [b, hi, hi0, hip]
    rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, prop_perspectiveLossSimple_fixedMinus (hd0 i)]
    have hc := hfeas.2.1 i hi
    have hmem : residual X y β i ∈ Set.Iic (-Real.sqrt (2 * μ)) := by
      change residual X y β i ≤ -Real.sqrt (2 * μ); linarith
    rw [erealIndicator_of_mem hmem, add_zero, phiMinus_def, max_eq_right hc]
    norm_cast; ring
  have hFp : ∑ i ∈ Fp, phi1D (residual X y β i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) =
      ((∑ i ∈ Fp, phiPlus μ 0 ρ (residual X y β i) : ℝ) : EReal) := by
    rw [ereal_coe_sum_nd]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i ∉ F0 := Finset.disjoint_right.mp h0p hi
    have him : i ∉ Fm := Finset.disjoint_right.mp hmp hi
    have hb : b.lM i = 0 ∧ b.lP i = 1 ∧ b.uM i = 0 ∧ b.uP i = 1 := by
      simp [b, hi, hi0, him]
    rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, prop_perspectiveLossSimple_fixedPlus (hd0 i)]
    have hc := hfeas.2.2 i hi
    have hmem : residual X y β i ∈ Set.Ici (Real.sqrt (2 * μ)) := by
      change Real.sqrt (2 * μ) ≤ residual X y β i; linarith
    rw [erealIndicator_of_mem hmem, add_zero, phiPlus_def, max_eq_right hc]
    norm_cast; ring
  have hFr : ∑ i ∈ Fr, phi1D (residual X y β i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) =
      ((∑ i ∈ Fr, phiBar μ (d i) (residual X y β i) : ℝ) : EReal) := by
    rw [ereal_coe_sum_nd]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := hi
    simp only [Fr, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and] at hi'
    have hb : b.lM i = 0 ∧ b.lP i = 0 ∧ b.uM i = 1 ∧ b.uP i = 1 := by
      simp [b, hi'.1.1, hi'.1.2, hi'.2]
    rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, prop_perspectiveLoss hμ (hd0 i) (hd1 i)]
  rw [hF0, hFm, hFp, hFr]
  simp only [Fr, Pi.zero_apply, EReal.coe_add, add_assoc]

/-- Outside `IsNodePolyFeasible`, `fR` evaluates to `⊤`. -/
theorem fR_nodeBoxOfSets_eq_top_of_not_feasible {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam : ℝ) {μ : ℝ} (hμ : 0 < μ) (F0 Fm Fp : Finset (Fin n))
    (h0m : Disjoint F0 Fm) (h0p : Disjoint F0 Fp) (hmp : Disjoint Fm Fp)
    (d : Fin n → ℝ) (hd0 : ∀ i, 0 < d i)
    {β : EuclideanSpace ℝ (Fin p)} (hinf : ¬ IsNodePolyFeasible X y μ F0 Fm Fp β) :
    let b := nodeBoxOfSets F0 Fm Fp
    fR X y lam μ b.lM b.lP b.uM b.uP d β = ⊤ := by
  intro b
  have hex_top : ∃ i : Fin n,
      phi1D (residual X y β i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) = ⊤ := by
    unfold IsNodePolyFeasible at hinf
    push Not at hinf
    by_cases h1 : ∃ i ∈ F0, -residual X y β i - Real.sqrt (2 * μ) ≤ 0 →
        0 < residual X y β i - Real.sqrt (2 * μ)
    · obtain ⟨i, hi, hviol⟩ := h1
      refine ⟨i, ?_⟩
      have him : i ∉ Fm := Finset.disjoint_left.mp h0m hi
      have hip : i ∉ Fp := Finset.disjoint_left.mp h0p hi
      have hb : b.lM i = 0 ∧ b.lP i = 0 ∧ b.uM i = 0 ∧ b.uP i = 0 := by simp [b, hi, him, hip]
      rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, prop_perspectiveLossSimple_fixedZero (hd0 i)]
      have hnm : residual X y β i ∉ Set.Icc (-Real.sqrt (2 * μ)) (Real.sqrt (2 * μ)) := by
        rintro ⟨hl, hu⟩
        have := hviol (by linarith)
        linarith
      rw [erealIndicator_of_notMem hnm, EReal.coe_add_top]
    · push Not at h1
      by_cases h2 : ∃ i ∈ Fm, 0 < residual X y β i + Real.sqrt (2 * μ)
      · obtain ⟨i, hi, hviol⟩ := h2
        refine ⟨i, ?_⟩
        have hi0 : i ∉ F0 := Finset.disjoint_right.mp h0m hi
        have hip : i ∉ Fp := Finset.disjoint_left.mp hmp hi
        have hb : b.lM i = 1 ∧ b.lP i = 0 ∧ b.uM i = 1 ∧ b.uP i = 0 := by simp [b, hi, hi0, hip]
        rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, prop_perspectiveLossSimple_fixedMinus (hd0 i)]
        have hnm : residual X y β i ∉ Set.Iic (-Real.sqrt (2 * μ)) := fun hl ↦ by
          have : residual X y β i ≤ -Real.sqrt (2 * μ) := hl; linarith
        rw [erealIndicator_of_notMem hnm, EReal.coe_add_top]
      · push Not at h2
        obtain ⟨i, hi, hviol⟩ := hinf h1 h2
        refine ⟨i, ?_⟩
        have hi0 : i ∉ F0 := Finset.disjoint_right.mp h0p hi
        have him : i ∉ Fm := Finset.disjoint_right.mp hmp hi
        have hb : b.lM i = 0 ∧ b.lP i = 1 ∧ b.uM i = 0 ∧ b.uP i = 1 := by simp [b, hi, hi0, him]
        rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, prop_perspectiveLossSimple_fixedPlus (hd0 i)]
        have hnm : residual X y β i ∉ Set.Ici (Real.sqrt (2 * μ)) := fun hl ↦ by
          have : Real.sqrt (2 * μ) ≤ residual X y β i := hl; linarith
        rw [erealIndicator_of_notMem hnm, EReal.coe_add_top]
  obtain ⟨i₀, hi₀⟩ := hex_top
  rw [fR_def, eq_top_iff]
  have hsum_top : ∑ i : Fin n,
      phi1D (residual X y β i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) = ⊤ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀]
    have hnn : (0 : EReal) ≤ ∑ i ∈ Finset.univ.erase i₀,
        phi1D (residual X y β i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) :=
      Finset.sum_nonneg fun j _ ↦ phi1D_nonneg hμ.le (hd0 j).le
    exact EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot hnn)
  rw [hsum_top, EReal.coe_add_top]

/-! ### Block-row affine matrix representation of the node constraints -/

private def nodeConMat {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (F0 Fm Fp : Finset (Fin n)) : Matrix (Fin 4 × Fin n) (Fin p) ℝ :=
  Matrix.of fun ki j ↦
    match ki.1 with
    | 0 => if ki.2 ∈ F0 then X ki.2 j else 0
    | 1 => if ki.2 ∈ F0 then -X ki.2 j else 0
    | 2 => if ki.2 ∈ Fm then -X ki.2 j else 0
    | 3 => if ki.2 ∈ Fp then X ki.2 j else 0

private def nodeConRhs {n : ℕ} (y : Fin n → ℝ) (μ : ℝ)
    (F0 Fm Fp : Finset (Fin n)) : Fin 4 × Fin n → ℝ :=
  fun ki ↦
    match ki.1 with
    | 0 => if ki.2 ∈ F0 then y ki.2 + Real.sqrt (2 * μ) else 0
    | 1 => if ki.2 ∈ F0 then -y ki.2 + Real.sqrt (2 * μ) else 0
    | 2 => if ki.2 ∈ Fm then -y ki.2 - Real.sqrt (2 * μ) else 0
    | 3 => if ki.2 ∈ Fp then y ki.2 - Real.sqrt (2 * μ) else 0

private lemma nodeConMat_sub_rhs {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (F0 Fm Fp : Finset (Fin n)) (β : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    (nodeConMat X F0 Fm Fp *ᵥ β.ofLp) (0, i) - nodeConRhs y μ F0 Fm Fp (0, i) =
      (if i ∈ F0 then -residual X y β i - Real.sqrt (2 * μ) else 0) ∧
    (nodeConMat X F0 Fm Fp *ᵥ β.ofLp) (1, i) - nodeConRhs y μ F0 Fm Fp (1, i) =
      (if i ∈ F0 then residual X y β i - Real.sqrt (2 * μ) else 0) ∧
    (nodeConMat X F0 Fm Fp *ᵥ β.ofLp) (2, i) - nodeConRhs y μ F0 Fm Fp (2, i) =
      (if i ∈ Fm then residual X y β i + Real.sqrt (2 * μ) else 0) ∧
    (nodeConMat X F0 Fm Fp *ᵥ β.ofLp) (3, i) - nodeConRhs y μ F0 Fm Fp (3, i) =
      (if i ∈ Fp then -residual X y β i + Real.sqrt (2 * μ) else 0) := by
  have hres : residual X y β i = y i - ∑ j, X i j * β.ofLp j :=
    residual_eq_sub_sum X y β i
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [nodeConMat, nodeConRhs, Matrix.mulVec, dotProduct, Matrix.of_apply]
    by_cases hi : i ∈ F0
    · simp only [hi, ↓reduceIte]; rw [hres]; ring
    · simp [hi]
  · dsimp only [nodeConMat, nodeConRhs, Matrix.mulVec, dotProduct, Matrix.of_apply]
    by_cases hi : i ∈ F0
    · simp only [hi, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]; rw [hres]; ring
    · simp [hi]
  · dsimp only [nodeConMat, nodeConRhs, Matrix.mulVec, dotProduct, Matrix.of_apply]
    by_cases hi : i ∈ Fm
    · simp only [hi, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]; rw [hres]; ring
    · simp [hi]
  · dsimp only [nodeConMat, nodeConRhs, Matrix.mulVec, dotProduct, Matrix.of_apply]
    by_cases hi : i ∈ Fp
    · simp only [hi, ↓reduceIte]; rw [hres]; ring
    · simp [hi]

private lemma isNodePolyFeasible_iff_mulVec_le {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (μ : ℝ) (F0 Fm Fp : Finset (Fin n)) (β : EuclideanSpace ℝ (Fin p)) :
    IsNodePolyFeasible X y μ F0 Fm Fp β ↔
      nodeConMat X F0 Fm Fp *ᵥ β.ofLp ≤ nodeConRhs y μ F0 Fm Fp := by
  constructor
  · rintro h ⟨k, i⟩
    have hsub := nodeConMat_sub_rhs X y μ F0 Fm Fp β i
    fin_cases k
    · change (nodeConMat X F0 Fm Fp *ᵥ β.ofLp) (0, i) ≤ nodeConRhs y μ F0 Fm Fp (0, i)
      have hk := hsub.1
      by_cases hi : i ∈ F0
      · simp only [hi, ↓reduceIte] at hk; linarith [(h.1 i hi).1]
      · simp only [hi, ↓reduceIte] at hk; linarith
    · change (nodeConMat X F0 Fm Fp *ᵥ β.ofLp) (1, i) ≤ nodeConRhs y μ F0 Fm Fp (1, i)
      have hk := hsub.2.1
      by_cases hi : i ∈ F0
      · simp only [hi, ↓reduceIte] at hk; linarith [(h.1 i hi).2]
      · simp only [hi, ↓reduceIte] at hk; linarith
    · change (nodeConMat X F0 Fm Fp *ᵥ β.ofLp) (2, i) ≤ nodeConRhs y μ F0 Fm Fp (2, i)
      have hk := hsub.2.2.1
      by_cases hi : i ∈ Fm
      · simp only [hi, ↓reduceIte] at hk; linarith [h.2.1 i hi]
      · simp only [hi, ↓reduceIte] at hk; linarith
    · change (nodeConMat X F0 Fm Fp *ᵥ β.ofLp) (3, i) ≤ nodeConRhs y μ F0 Fm Fp (3, i)
      have hk := hsub.2.2.2
      by_cases hi : i ∈ Fp
      · simp only [hi, ↓reduceIte] at hk; linarith [h.2.2 i hi]
      · simp only [hi, ↓reduceIte] at hk; linarith
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hsub := nodeConMat_sub_rhs X y μ F0 Fm Fp β i
      have h0 : (nodeConMat X F0 Fm Fp *ᵥ β.ofLp) (0, i) ≤ nodeConRhs y μ F0 Fm Fp (0, i) :=
        h (0, i)
      have h1 : (nodeConMat X F0 Fm Fp *ᵥ β.ofLp) (1, i) ≤ nodeConRhs y μ F0 Fm Fp (1, i) :=
        h (1, i)
      simp only [hi, ↓reduceIte] at hsub
      exact ⟨by linarith [hsub.1], by linarith [hsub.2.1]⟩
    · have hsub := (nodeConMat_sub_rhs X y μ F0 Fm Fp β i).2.2.1
      have h2 : (nodeConMat X F0 Fm Fp *ᵥ β.ofLp) (2, i) ≤ nodeConRhs y μ F0 Fm Fp (2, i) :=
        h (2, i)
      simp only [hi, ↓reduceIte] at hsub
      linarith
    · have hsub := (nodeConMat_sub_rhs X y μ F0 Fm Fp β i).2.2.2
      have h3 : (nodeConMat X F0 Fm Fp *ᵥ β.ofLp) (3, i) ≤ nodeConRhs y μ F0 Fm Fp (3, i) :=
        h (3, i)
      simp only [hi, ↓reduceIte] at hsub
      linarith

private lemma ofLp_sum_smul_rowVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (s : Finset (Fin n)) (c : Fin n → ℝ) (j : Fin p) :
    (∑ i ∈ s, c i • rowVec X i).ofLp j = ∑ i ∈ s, c i * X i j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, rowVec_apply, ih]

private lemma nodeAugLag_unpack_multipliers {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam μ : ℝ) (F0 Fm Fp : Finset (Fin n)) (hmp : Disjoint Fm Fp)
    (d : Fin n → ℝ) (ρ : ℝ) (u : Fin 4 × Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    let ν₁ : Fin n → ℝ := fun i ↦ u (0, i)
    let ν₂ : Fin n → ℝ := fun i ↦ u (1, i)
    let ν : Fin n → ℝ := fun i ↦ if i ∈ Fm then u (2, i) else if i ∈ Fp then u (3, i) else 0
    nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β =
      nodeAugLag X y lam μ F0 Fm Fp d 0 0 0 ρ β +
        u ⬝ᵥ (nodeConMat X F0 Fm Fp *ᵥ β.ofLp - nodeConRhs y μ F0 Fm Fp) ∧
      (nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β).ofLp =
        (nodeAugLagGrad X y lam μ F0 Fm Fp d 0 0 0 ρ β).ofLp +
          (nodeConMat X F0 Fm Fp)ᵀ *ᵥ u := by
  classical
  intro ν₁ ν₂ ν
  have hsum_prod : ∀ f : Fin 4 × Fin n → ℝ,
      ∑ ki : Fin 4 × Fin n, f ki =
        ∑ i, f (0, i) + ∑ i, f (1, i) + ∑ i, f (2, i) + ∑ i, f (3, i) := fun f ↦ by
    rw [Fintype.sum_prod_type, Fin.sum_univ_four, add_assoc, add_assoc]
  constructor
  · have hdot : u ⬝ᵥ (nodeConMat X F0 Fm Fp *ᵥ β.ofLp - nodeConRhs y μ F0 Fm Fp) =
        ∑ i ∈ F0, (ν₁ i * (-residual X y β i - Real.sqrt (2 * μ)) +
            ν₂ i * (residual X y β i - Real.sqrt (2 * μ))) +
          ∑ i ∈ Fm, ν i * (residual X y β i + Real.sqrt (2 * μ)) +
          ∑ i ∈ Fp, ν i * (-residual X y β i + Real.sqrt (2 * μ)) := by
      simp only [dotProduct, Pi.sub_apply]
      rw [hsum_prod]
      have h0 : ∑ i : Fin n,
            u (0, i) * ((nodeConMat X F0 Fm Fp *ᵥ β.ofLp) (0, i) - nodeConRhs y μ F0 Fm Fp (0, i)) =
          ∑ i ∈ F0, ν₁ i * (-residual X y β i - Real.sqrt (2 * μ)) := by
        rw [← Finset.sum_subset (Finset.subset_univ F0)]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hs := (nodeConMat_sub_rhs X y μ F0 Fm Fp β i).1
          simp only [hi, ↓reduceIte] at hs
          rw [hs]
        · intro i _ hi
          have hs := (nodeConMat_sub_rhs X y μ F0 Fm Fp β i).1
          simp only [hi, ↓reduceIte] at hs
          rw [hs, mul_zero]
      have h1 : ∑ i : Fin n,
            u (1, i) * ((nodeConMat X F0 Fm Fp *ᵥ β.ofLp) (1, i) - nodeConRhs y μ F0 Fm Fp (1, i)) =
          ∑ i ∈ F0, ν₂ i * (residual X y β i - Real.sqrt (2 * μ)) := by
        rw [← Finset.sum_subset (Finset.subset_univ F0)]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hs := (nodeConMat_sub_rhs X y μ F0 Fm Fp β i).2.1
          simp only [hi, ↓reduceIte] at hs
          rw [hs]
        · intro i _ hi
          have hs := (nodeConMat_sub_rhs X y μ F0 Fm Fp β i).2.1
          simp only [hi, ↓reduceIte] at hs
          rw [hs, mul_zero]
      have h2 : ∑ i : Fin n,
            u (2, i) * ((nodeConMat X F0 Fm Fp *ᵥ β.ofLp) (2, i) - nodeConRhs y μ F0 Fm Fp (2, i)) =
          ∑ i ∈ Fm, ν i * (residual X y β i + Real.sqrt (2 * μ)) := by
        rw [← Finset.sum_subset (Finset.subset_univ Fm)]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hs := (nodeConMat_sub_rhs X y μ F0 Fm Fp β i).2.2.1
          simp only [hi, ↓reduceIte] at hs
          rw [hs]
          simp [ν, hi]
        · intro i _ hi
          have hs := (nodeConMat_sub_rhs X y μ F0 Fm Fp β i).2.2.1
          simp only [hi, ↓reduceIte] at hs
          rw [hs, mul_zero]
      have h3 : ∑ i : Fin n,
            u (3, i) * ((nodeConMat X F0 Fm Fp *ᵥ β.ofLp) (3, i) - nodeConRhs y μ F0 Fm Fp (3, i)) =
          ∑ i ∈ Fp, ν i * (-residual X y β i + Real.sqrt (2 * μ)) := by
        rw [← Finset.sum_subset (Finset.subset_univ Fp)]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have him : i ∉ Fm := Finset.disjoint_right.mp hmp hi
          have hs := (nodeConMat_sub_rhs X y μ F0 Fm Fp β i).2.2.2
          simp only [hi, ↓reduceIte] at hs
          rw [hs]
          simp [ν, hi, him]
        · intro i _ hi
          have hs := (nodeConMat_sub_rhs X y μ F0 Fm Fp β i).2.2.2
          simp only [hi, ↓reduceIte] at hs
          rw [hs, mul_zero]
      rw [h0, h1, h2, h3, Finset.sum_add_distrib]
    rw [hdot, nodeAugLag_def, nodeAugLag_def]
    have hp0 : ∑ i ∈ F0, phi0 μ (ν₁ i) (ν₂ i) ρ (residual X y β i) =
        ∑ i ∈ F0, phi0 μ 0 0 ρ (residual X y β i) +
          ∑ i ∈ F0, (ν₁ i * (-residual X y β i - Real.sqrt (2 * μ)) +
            ν₂ i * (residual X y β i - Real.sqrt (2 * μ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [phi0_def, phi0_def]; ring
    have hpm : ∑ i ∈ Fm, phiMinus μ (ν i) ρ (residual X y β i) =
        ∑ i ∈ Fm, phiMinus μ 0 ρ (residual X y β i) +
          ∑ i ∈ Fm, ν i * (residual X y β i + Real.sqrt (2 * μ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [phiMinus_def, phiMinus_def]; ring
    have hpp : ∑ i ∈ Fp, phiPlus μ (ν i) ρ (residual X y β i) =
        ∑ i ∈ Fp, phiPlus μ 0 ρ (residual X y β i) +
          ∑ i ∈ Fp, ν i * (-residual X y β i + Real.sqrt (2 * μ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [phiPlus_def, phiPlus_def]; ring
    simp only [Pi.zero_apply]
    rw [hp0, hpm, hpp]
    ring
  · ext j
    let A := nodeConMat X F0 Fm Fp
    have hAt : (Aᵀ *ᵥ u) j =
        ∑ i ∈ F0, (ν₁ i * X i j - ν₂ i * X i j) -
          ∑ i ∈ Fm, ν i * X i j + ∑ i ∈ Fp, ν i * X i j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [hsum_prod]
      have h0 : ∑ i : Fin n, A (0, i) j * u (0, i) = ∑ i ∈ F0, ν₁ i * X i j := by
        rw [← Finset.sum_subset (Finset.subset_univ F0)]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [A, nodeConMat, hi, ν₁, mul_comm]
        · intro i _ hi; simp [A, nodeConMat, hi]
      have h1 : ∑ i : Fin n, A (1, i) j * u (1, i) = -∑ i ∈ F0, ν₂ i * X i j := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_subset (Finset.subset_univ F0)]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [A, nodeConMat, hi, ν₂, mul_comm]
        · intro i _ hi; simp [A, nodeConMat, hi]
      have h2 : ∑ i : Fin n, A (2, i) j * u (2, i) = -∑ i ∈ Fm, ν i * X i j := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_subset (Finset.subset_univ Fm)]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [A, nodeConMat, hi, ν, mul_comm]
        · intro i _ hi; simp [A, nodeConMat, hi]
      have h3 : ∑ i : Fin n, A (3, i) j * u (3, i) = ∑ i ∈ Fp, ν i * X i j := by
        rw [← Finset.sum_subset (Finset.subset_univ Fp)]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have him : i ∉ Fm := Finset.disjoint_right.mp hmp hi
          simp [A, nodeConMat, hi, him, ν, mul_comm]
        · intro i _ hi; simp [A, nodeConMat, hi]
      rw [h0, h1, h2, h3, Finset.sum_sub_distrib]
      ring
    simp only [Pi.add_apply]
    change (nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β).ofLp j =
      (nodeAugLagGrad X y lam μ F0 Fm Fp d 0 0 0 ρ β).ofLp j + (Aᵀ *ᵥ u) j
    rw [hAt, nodeAugLagGrad_def, nodeAugLagGrad_def]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [ofLp_sum_smul_rowVec, ofLp_sum_smul_rowVec, ofLp_sum_smul_rowVec, ofLp_sum_smul_rowVec,
      ofLp_sum_smul_rowVec, ofLp_sum_smul_rowVec, ofLp_sum_smul_rowVec]
    have hp0 : ∑ i ∈ F0, phi0Deriv μ (ν₁ i) (ν₂ i) ρ (residual X y β i) * X i j =
        ∑ i ∈ F0, phi0Deriv μ 0 0 ρ (residual X y β i) * X i j -
          ∑ i ∈ F0, (ν₁ i * X i j - ν₂ i * X i j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [phi0Deriv_def, phi0Deriv_def]; ring
    have hpm : ∑ i ∈ Fm, phiMinusDeriv μ (ν i) ρ (residual X y β i) * X i j =
        ∑ i ∈ Fm, phiMinusDeriv μ 0 ρ (residual X y β i) * X i j +
          ∑ i ∈ Fm, ν i * X i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [phiMinusDeriv_def, phiMinusDeriv_def]; ring
    have hpp : ∑ i ∈ Fp, phiPlusDeriv μ (ν i) ρ (residual X y β i) * X i j =
        ∑ i ∈ Fp, phiPlusDeriv μ 0 ρ (residual X y β i) * X i j -
          ∑ i ∈ Fp, ν i * X i j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [phiPlusDeriv_def, phiPlusDeriv_def]; ring
    rw [hp0, hpm, hpp]
    ring

/-! ### Strong augmented Lagrangian duality (`eq:node`) -/

/-- Primal-dual attainment of strong augmented Lagrangian duality at any feasible branch-and-bound
node: when `X ≠ 0`, `0 < μ`, `0 < tildeLam < lam`, `0 ≤ ρ`, and `F0, Fm, Fp` are pairwise disjoint,
if the node relaxation `fR(·; nodeBoxOfSets F0 Fm Fp)` has a finite-objective feasible point, then
there exist a primal minimizer `βstar` and nonnegative multipliers `ν₁, ν₂, ν ≥ 0` attaining
`max_{ν ≥ 0} min_β L_ρ(β, ν) = min_β f_R(β; nodeBoxOfSets F0 Fm Fp)`. -/
theorem exists_opt_multipliers_nodeAugLag {n p : ℕ} [NeZero n] {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : X ≠ 0) (y : Fin n → ℝ) {lam tildeLam μ : ℝ}
    (hμ : 0 < μ) (hpos : 0 < tildeLam) (hlt : tildeLam < lam)
    (F0 Fm Fp : Finset (Fin n)) (h0m : Disjoint F0 Fm) (h0p : Disjoint F0 Fp)
    (hmp : Disjoint Fm Fp) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hfeas0 : ∃ β₀,
      fR X y lam μ (nodeBoxOfSets F0 Fm Fp).lM (nodeBoxOfSets F0 Fm Fp).lP
        (nodeBoxOfSets F0 Fm Fp).uM (nodeBoxOfSets F0 Fm Fp).uP
        (minEigWeight X lam tildeLam) β₀ < ⊤) :
    let d := minEigWeight X lam tildeLam
    let b := nodeBoxOfSets F0 Fm Fp
    ∃ (βstar : EuclideanSpace ℝ (Fin p)) (ν₁ ν₂ ν : Fin n → ℝ),
      (∀ i, 0 ≤ ν₁ i) ∧ (∀ i, 0 ≤ ν₂ i) ∧ (∀ i, 0 ≤ ν i) ∧
      fR X y lam μ b.lM b.lP b.uM b.uP d βstar =
        (nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ βstar : EReal) ∧
      (∀ β, nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ βstar ≤
        nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β) ∧
      (⨅ β, (nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β : EReal)) =
        ⨅ β, fR X y lam μ b.lM b.lP b.uM b.uP d β := by
  intro d b
  have hd0 : ∀ i, 0 < d i := fun i ↦ minEigWeight_pos X hlt i
  have hd1 : ∀ i, d i < 1 / 2 := fun i ↦ minEigWeight_lt_half_of_ne_zero hX hlt i
  obtain ⟨β₀, hβ₀_lt⟩ := hfeas0
  have hβ₀_poly : IsNodePolyFeasible X y μ F0 Fm Fp β₀ := by
    by_contra hinf
    rw [fR_nodeBoxOfSets_eq_top_of_not_feasible X y lam hμ F0 Fm Fp h0m h0p hmp d hd0 hinf]
      at hβ₀_lt
    exact lt_irrefl ⊤ hβ₀_lt
  let A := nodeConMat X F0 Fm Fp
  let rhs := nodeConRhs y μ F0 Fm Fp
  let Φ₀ : EuclideanSpace ℝ (Fin p) → ℝ := nodeAugLag X y lam μ F0 Fm Fp d 0 0 0 ρ
  let P : Set (EuclideanSpace ℝ (Fin p)) := {β | IsNodePolyFeasible X y μ F0 Fm Fp β}
  have hΦ₀_diff : ∀ β, HasGradientAt Φ₀ (nodeAugLagGrad X y lam μ F0 Fm Fp d 0 0 0 ρ β) β :=
    fun β ↦ hasGradientAt_nodeAugLag X y lam μ hμ F0 Fm Fp d 0 0 0 hd0 hd1 ρ β
  have hΦ₀_cont : Continuous Φ₀ :=
    continuous_iff_continuousAt.mpr fun β ↦ (hΦ₀_diff β).continuousAt
  have hP_closed : IsClosed P := by
    have heq : P = ⋂ ki : Fin 4 × Fin n, {β | (A *ᵥ β.ofLp) ki ≤ rhs ki} := by
      ext β
      simp only [Set.mem_iInter]
      exact isNodePolyFeasible_iff_mulVec_le X y μ F0 Fm Fp β
    rw [heq]
    refine isClosed_iInter fun ki ↦ isClosed_le ?_ continuous_const
    have hsum_cont : ∀ s : Finset (Fin p),
        Continuous fun β : EuclideanSpace ℝ (Fin p) ↦ ∑ j ∈ s, A ki j * β.ofLp j := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have h1 : Continuous fun β : EuclideanSpace ℝ (Fin p) ↦ A ki a * β.ofLp a :=
          continuous_const.mul (PiLp.continuous_apply 2 _ a)
        exact (Continuous.add h1 ih).congr fun β ↦ by simp [Finset.sum_insert ha]
    exact hsum_cont Finset.univ
  let Ssub : Set (EuclideanSpace ℝ (Fin p)) := P ∩ {β | Φ₀ β ≤ Φ₀ β₀}
  have hS_closed : IsClosed Ssub := hP_closed.inter (isClosed_le hΦ₀_cont continuous_const)
  have hS_bdd : Bornology.IsBounded Ssub := by
    let m₀ : ℝ := Φ₀ 0 - 1 / (2 * tildeLam) *
      ‖nodeAugLagGrad X y lam μ F0 Fm Fp d 0 0 0 ρ 0‖ ^ 2
    have hsc := strongConvexOn_nodeAugLag_minEigWeight X y hμ hlt F0 Fm Fp 0 0 0 hρ
    let C : ℝ := (8 / tildeLam) * ((1 / 2) * Φ₀ β₀ + (1 / 2) * Φ₀ 0 - m₀)
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt (max C 0), fun β hβ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hm₀ : m₀ ≤ Φ₀ ((1 / 2 : ℝ) • β) :=
      thm_dual_bound hX y hμ hpos hlt F0 Fm Fp 0 0 0 hρ 0 ((1 / 2 : ℝ) • β)
    have hmid := hsc.2 (mem_univ β) (mem_univ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_zero, add_zero, sub_zero, smul_eq_mul] at hmid
    have hle_β₀ : Φ₀ β ≤ Φ₀ β₀ := hβ.2
    have hsq_le : tildeLam / 8 * ‖β‖ ^ 2 ≤ (1 / 2) * Φ₀ β₀ + (1 / 2) * Φ₀ 0 - m₀ := by
      linarith [hm₀, hmid, hle_β₀]
    have hnorm_sq : ‖β‖ ^ 2 ≤ max C 0 := by
      refine le_trans ?_ (le_max_left C 0)
      dsimp only [C]
      have hmul := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ 8 / tildeLam)
      have hcancel : (8 / tildeLam) * (tildeLam / 8 * ‖β‖ ^ 2) = ‖β‖ ^ 2 := by
        field_simp [hpos.ne']
      rwa [hcancel] at hmul
    exact Real.le_sqrt_of_sq_le hnorm_sq
  have hS_comp : IsCompact Ssub := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hβ₀_self : β₀ ∈ {β | Φ₀ β ≤ Φ₀ β₀} := show Φ₀ β₀ ≤ Φ₀ β₀ from le_rfl
  have hS_ne : Ssub.Nonempty := ⟨β₀, hβ₀_poly, hβ₀_self⟩
  obtain ⟨βstar, hβstar_mem, hβstar_min_sub⟩ := hS_comp.exists_isMinOn hS_ne hΦ₀_cont.continuousOn
  have hβstar_min : ∀ β ∈ P, Φ₀ βstar ≤ Φ₀ β := by
    intro β hβ
    by_cases hle : Φ₀ β ≤ Φ₀ β₀
    · exact hβstar_min_sub ⟨hβ, show β ∈ {b | Φ₀ b ≤ Φ₀ β₀} from hle⟩
    · exact (hβstar_min_sub ⟨hβ₀_poly, hβ₀_self⟩).trans (le_of_not_ge hle)
  let gstar := nodeAugLagGrad X y lam μ F0 Fm Fp d 0 0 0 ρ βstar
  have hdir_nonneg : ∀ x : Fin p → ℝ, A *ᵥ x ≤ rhs →
      (-gstar.ofLp) ⬝ᵥ x ≤ (-gstar.ofLp) ⬝ᵥ βstar.ofLp := by
    intro x hx
    let bx : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
    let v : EuclideanSpace ℝ (Fin p) := bx - βstar
    have hseg : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ (Φ₀ (βstar + t • v) - Φ₀ βstar) / t := by
      intro t ht0 ht1
      have hcomb_eq : βstar + t • v = (1 - t) • βstar + t • bx := by
        dsimp only [v]; rw [smul_sub, sub_smul, one_smul]; abel
      have hmemP : (1 - t) • βstar + t • bx ∈ P := by
        change IsNodePolyFeasible X y μ F0 Fm Fp ((1 - t) • βstar + t • bx)
        rw [isNodePolyFeasible_iff_mulVec_le]
        intro ki
        have h1 : (A *ᵥ βstar.ofLp) ki ≤ rhs ki :=
          (isNodePolyFeasible_iff_mulVec_le X y μ F0 Fm Fp βstar).mp hβstar_mem.1 ki
        have h2 : (A *ᵥ x) ki ≤ rhs ki := hx ki
        have hmv : (A *ᵥ ((1 - t) • βstar + t • bx).ofLp) ki =
            (1 - t) * (A *ᵥ βstar.ofLp) ki + t * (A *ᵥ x) ki := by
          have hoflp : ((1 - t) • βstar + t • bx).ofLp = (1 - t) • βstar.ofLp + t • x := rfl
          rw [hoflp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          rfl
        rw [hmv]
        have h1t : 0 ≤ 1 - t := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h1 h1t, mul_le_mul_of_nonneg_left h2 ht0.le]
      rw [hcomb_eq]
      exact div_nonneg (sub_nonneg.mpr (hβstar_min _ hmemP)) ht0.le
    have hcomp_deriv : HasDerivAt (fun t : ℝ ↦ Φ₀ (βstar + t • v)) ⟪gstar, v⟫_ℝ 0 := by
      have hline_f : HasDerivAt (fun t : ℝ ↦ βstar + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add βstar
      have hf' : HasFDerivAt Φ₀ (InnerProductSpace.toDual ℝ _ gstar) (βstar + (0 : ℝ) • v) := by
        simpa using (hΦ₀_diff βstar).hasFDerivAt
      have hd := hf'.comp_hasDerivAt 0 hline_f
      exact (hd.congr_deriv (by simp [InnerProductSpace.toDual_apply_apply])).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have htend : Tendsto (fun t : ℝ ↦ (Φ₀ (βstar + t • v) - Φ₀ βstar) / t)
        (𝓝[>] 0) (𝓝 ⟪gstar, v⟫_ℝ) := by
      simpa [slope_def_field, smul_eq_mul, add_zero, div_eq_inv_mul] using
        hcomp_deriv.tendsto_slope_zero_right
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (Φ₀ (βstar + t • v) - Φ₀ βstar) / t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using hseg t ht.1 ht.2
    have hinner_nn : 0 ≤ ⟪gstar, v⟫_ℝ := ge_of_tendsto htend hev
    have hinner_eq : ⟪gstar, v⟫_ℝ = gstar.ofLp ⬝ᵥ x - gstar.ofLp ⬝ᵥ βstar.ofLp := by
      rw [PiLp.inner_apply]
      simp only [v, bx, PiLp.sub_apply, dotProduct, RCLike.inner_apply, conj_trivial]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hinner_eq ⊢
    linarith [hinner_nn, hinner_eq]
  have hne_farkas : ∃ x : Fin p → ℝ, A *ᵥ x ≤ rhs :=
    ⟨βstar.ofLp, (isNodePolyFeasible_iff_mulVec_le X y μ F0 Fm Fp βstar).mp hβstar_mem.1⟩
  obtain ⟨u, hu_nn, hAt_u, hu_rhs_le⟩ :=
    (A.farkas_affine hne_farkas (-gstar.ofLp) ((-gstar.ofLp) ⬝ᵥ βstar.ofLp)).mp hdir_nonneg
  let ν₁ : Fin n → ℝ := fun i ↦ u (0, i)
  let ν₂ : Fin n → ℝ := fun i ↦ u (1, i)
  let ν : Fin n → ℝ := fun i ↦ if i ∈ Fm then u (2, i) else if i ∈ Fp then u (3, i) else 0
  have hν₁ : ∀ i, 0 ≤ ν₁ i := fun i ↦ hu_nn (0, i)
  have hν₂ : ∀ i, 0 ≤ ν₂ i := fun i ↦ hu_nn (1, i)
  have hν : ∀ i, 0 ≤ ν i := fun i ↦ by
    dsimp only [ν]
    split_ifs
    · exact hu_nn (2, i)
    · exact hu_nn (3, i)
    · exact le_rfl
  obtain ⟨hobj_u, hgrad_u⟩ :=
    nodeAugLag_unpack_multipliers X y lam μ F0 Fm Fp hmp d ρ u βstar
  have hgrad_zero : nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ βstar = 0 := by
    apply WithLp.ofLp_injective 2
    rw [hgrad_u, hAt_u]
    ext j; simp [gstar]
  have hcs_zero : u ⬝ᵥ (A *ᵥ βstar.ofLp - rhs) = 0 := by
    have hpair : (Aᵀ *ᵥ u) ⬝ᵥ βstar.ofLp = u ⬝ᵥ (A *ᵥ βstar.ofLp) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ki _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hge : 0 ≤ u ⬝ᵥ (A *ᵥ βstar.ofLp - rhs) := by
      rw [dotProduct_sub]
      linarith [hu_rhs_le, hAt_u ▸ hpair]
    have hle : u ⬝ᵥ (A *ᵥ βstar.ofLp - rhs) ≤ 0 := by
      have hfeas_vec :=
        (isNodePolyFeasible_iff_mulVec_le X y μ F0 Fm Fp βstar).mp hβstar_mem.1
      exact Finset.sum_nonpos fun ki _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hu_nn ki) (sub_nonpos.mpr (hfeas_vec ki))
    exact le_antisymm hle hge
  have hL_eq_Φ₀ : nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ βstar = Φ₀ βstar := by
    rw [hobj_u, hcs_zero, add_zero]
  have hfR_eq_L : fR X y lam μ b.lM b.lP b.uM b.uP d βstar =
      (nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ βstar : EReal) := by
    rw [fR_nodeBoxOfSets_eq_coe_of_feasible X y lam hμ F0 Fm Fp h0m h0p hmp d hd0 hd1 ρ
      hβstar_mem.1, hL_eq_Φ₀]
  have hmin_L : ∀ β, nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ βstar ≤
      nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β := by
    intro β
    have hdb : nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ βstar -
        1 / (2 * tildeLam) * ‖nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ βstar‖ ^ 2 ≤
        nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β :=
      thm_dual_bound hX y hμ hpos hlt F0 Fm Fp ν₁ ν₂ ν hρ βstar β
    rw [hgrad_zero, norm_zero] at hdb
    linarith
  have hinf_eq : (⨅ β, (nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β : EReal)) =
      ⨅ β, fR X y lam μ b.lM b.lP b.uM b.uP d β := by
    apply le_antisymm
    · exact le_iInf fun β ↦ (iInf_le _ β).trans
        (prop_node_weak_duality X y lam hμ F0 Fm Fp h0m h0p hmp d ν₁ ν₂ ν hd0 hd1 hν₁ hν₂ hν ρ β)
    · have h1 : (nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ βstar : EReal) ≤
          ⨅ β, (nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β : EReal) :=
        le_iInf fun β ↦ EReal.coe_le_coe_iff.mpr (hmin_L β)
      have h2 : (⨅ β, fR X y lam μ b.lM b.lP b.uM b.uP d β) ≤
          (nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ βstar : EReal) := by
        rw [← hfR_eq_L]
        exact iInf_le _ βstar
      exact h2.trans h1
  exact ⟨βstar, ν₁, ν₂, ν, hν₁, hν₂, hν, hfR_eq_L, hmin_L, hinf_eq⟩

/-- Unconditional extended-real strong augmented Lagrangian duality at any branch-and-bound node:
for `X ≠ 0`, `0 < μ`, `0 < tildeLam < lam`, `0 ≤ ρ`, and pairwise disjoint `(F0, Fm, Fp)`,
`⨆_{ν₁, ν₂, ν ≥ 0} ⨅_β L_ρ(β, ν) = ⨅_β f_R(β; nodeBoxOfSets F0 Fm Fp)` in `EReal` (holding both
when the node relaxation is feasible and when it is infeasible with value `⊤`). -/
theorem prop_node_strong_duality {n p : ℕ} [NeZero n] {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : X ≠ 0) (y : Fin n → ℝ) {lam tildeLam μ : ℝ}
    (hμ : 0 < μ) (hpos : 0 < tildeLam) (hlt : tildeLam < lam)
    (F0 Fm Fp : Finset (Fin n)) (h0m : Disjoint F0 Fm) (h0p : Disjoint F0 Fp)
    (hmp : Disjoint Fm Fp) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let d := minEigWeight X lam tildeLam
    let b := nodeBoxOfSets F0 Fm Fp
    (⨆ (ν₁ : Fin n → ℝ) (_ : ∀ i, 0 ≤ ν₁ i) (ν₂ : Fin n → ℝ) (_ : ∀ i, 0 ≤ ν₂ i)
        (ν : Fin n → ℝ) (_ : ∀ i, 0 ≤ ν i),
      ⨅ β : EuclideanSpace ℝ (Fin p),
        (nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β : EReal)) =
      ⨅ β : EuclideanSpace ℝ (Fin p), fR X y lam μ b.lM b.lP b.uM b.uP d β := by
  intro d b
  have hd0 : ∀ i, 0 < d i := fun i ↦ minEigWeight_pos X hlt i
  have hd1 : ∀ i, d i < 1 / 2 := fun i ↦ minEigWeight_lt_half_of_ne_zero hX hlt i
  apply le_antisymm
  · refine iSup₂_le fun ν₁ hν₁ ↦ iSup₂_le fun ν₂ hν₂ ↦ iSup₂_le fun ν hν ↦ ?_
    exact le_iInf fun β ↦ (iInf_le _ β).trans
      (prop_node_weak_duality X y lam hμ F0 Fm Fp h0m h0p hmp d ν₁ ν₂ ν hd0 hd1 hν₁ hν₂ hν ρ β)
  · by_cases hfeas : ∃ β₀, fR X y lam μ b.lM b.lP b.uM b.uP d β₀ < ⊤
    · obtain ⟨_, ν₁, ν₂, ν, hν₁, hν₂, hν, _, _, hinf_eq⟩ :=
        exists_opt_multipliers_nodeAugLag hX y hμ hpos hlt F0 Fm Fp h0m h0p hmp hρ hfeas
      rw [← hinf_eq]
      exact le_iSup₂_of_le ν₁ hν₁ (le_iSup₂_of_le ν₂ hν₂ (le_iSup₂_of_le ν hν le_rfl))
    · have hno_vec : ¬ ∃ x : Fin p → ℝ, nodeConMat X F0 Fm Fp *ᵥ x ≤ nodeConRhs y μ F0 Fm Fp := by
        rintro ⟨x, hx⟩
        apply hfeas
        let β₀ : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
        have hp : IsNodePolyFeasible X y μ F0 Fm Fp β₀ :=
          (isNodePolyFeasible_iff_mulVec_le X y μ F0 Fm Fp β₀).mpr hx
        refine ⟨β₀, ?_⟩
        rw [fR_nodeBoxOfSets_eq_coe_of_feasible X y lam hμ F0 Fm Fp h0m h0p hmp d hd0 hd1 ρ hp]
        exact EReal.coe_lt_top _
      rw [(nodeConMat X F0 Fm Fp).exists_mulVec_le_iff_not_exists_dual
        (nodeConRhs y μ F0 Fm Fp), not_not] at hno_vec
      obtain ⟨w, hw_nn, hAt_w, hw_rhs_neg⟩ := hno_vec
      let δ : ℝ := -(w ⬝ᵥ nodeConRhs y μ F0 Fm Fp)
      have hδ_pos : 0 < δ := neg_pos.mpr hw_rhs_neg
      let m₀ : ℝ := nodeAugLag X y lam μ F0 Fm Fp d 0 0 0 ρ 0 -
        1 / (2 * tildeLam) * ‖nodeAugLagGrad X y lam μ F0 Fm Fp d 0 0 0 ρ 0‖ ^ 2
      have h_all : ∀ M : ℝ, (M : EReal) ≤
          (⨆ (ν₁ : Fin n → ℝ) (_ : ∀ i, 0 ≤ ν₁ i) (ν₂ : Fin n → ℝ) (_ : ∀ i, 0 ≤ ν₂ i)
            (ν : Fin n → ℝ) (_ : ∀ i, 0 ≤ ν i),
          ⨅ β : EuclideanSpace ℝ (Fin p),
            (nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β : EReal)) := by
        intro M
        let t : ℝ := max 0 ((M - m₀) / δ)
        have ht_nn : 0 ≤ t := le_max_left _ _
        have ht_ge : M - m₀ ≤ t * δ := by
          have h1 : (M - m₀) / δ ≤ t := le_max_right _ _
          have h2 := mul_le_mul_of_nonneg_right h1 hδ_pos.le
          rwa [div_mul_cancel₀ _ hδ_pos.ne'] at h2
        let u : Fin 4 × Fin n → ℝ := fun ki ↦ t * w ki
        let ν₁ : Fin n → ℝ := fun i ↦ u (0, i)
        let ν₂ : Fin n → ℝ := fun i ↦ u (1, i)
        let ν : Fin n → ℝ := fun i ↦ if i ∈ Fm then u (2, i) else if i ∈ Fp then u (3, i) else 0
        have hν₁ : ∀ i, 0 ≤ ν₁ i := fun i ↦ mul_nonneg ht_nn (hw_nn (0, i))
        have hν₂ : ∀ i, 0 ≤ ν₂ i := fun i ↦ mul_nonneg ht_nn (hw_nn (1, i))
        have hν : ∀ i, 0 ≤ ν i := fun i ↦ by
          dsimp only [ν]
          split_ifs
          · exact mul_nonneg ht_nn (hw_nn (2, i))
          · exact mul_nonneg ht_nn (hw_nn (3, i))
          · exact le_rfl
        refine le_iSup₂_of_le ν₁ hν₁ (le_iSup₂_of_le ν₂ hν₂ (le_iSup₂_of_le ν hν ?_))
        refine le_iInf fun β ↦ EReal.coe_le_coe_iff.mpr ?_
        have hunpack := (nodeAugLag_unpack_multipliers X y lam μ F0 Fm Fp hmp d ρ u β).1
        rw [hunpack]
        have hm₀_le : m₀ ≤ nodeAugLag X y lam μ F0 Fm Fp d 0 0 0 ρ β :=
          thm_dual_bound hX y hμ hpos hlt F0 Fm Fp 0 0 0 hρ 0 β
        have hpair : w ⬝ᵥ (nodeConMat X F0 Fm Fp *ᵥ β.ofLp) = 0 := by
          have hp : ((nodeConMat X F0 Fm Fp)ᵀ *ᵥ w) ⬝ᵥ β.ofLp =
              w ⬝ᵥ (nodeConMat X F0 Fm Fp *ᵥ β.ofLp) := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ki _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [← hp, hAt_w, zero_dotProduct]
        have hu_dot : u ⬝ᵥ (nodeConMat X F0 Fm Fp *ᵥ β.ofLp - nodeConRhs y μ F0 Fm Fp) =
            t * δ := by
          have hus : u = t • w := rfl
          rw [hus, smul_dotProduct, smul_eq_mul, dotProduct_sub, hpair, zero_sub]
        linarith
      have htop_of_forall : ∀ S : EReal, (∀ M : ℝ, (M : EReal) ≤ S) → S = ⊤ := by
        intro S hS
        induction S using EReal.rec with
        | bot => exact absurd (hS 0) (by decide)
        | coe r =>
          have hr := EReal.coe_le_coe_iff.mp (hS (r + 1))
          linarith
        | top => rfl
      rw [htop_of_forall _ h_all]
      exact le_top

attribute [nolint defsWithUnderscore] IsNodePolyFeasible

end Papers.arxiv_2604_11584
