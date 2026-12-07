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

public import Papers.arxiv_2604_11584.DualBound
public import Papers.arxiv_2604_11584.Complexity

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases

/-!
# Node Augmented Lagrangian Duality, Rounding Thresholds, and Incumbent Algorithm

This module formalizes augmented Lagrangian node weak duality, the equivalence of the
most-fractional branching criterion and node rounding threshold across residuals, binary weights,
and `phiBar`, the closed-form weighted ridge minimizer, and the monotone descent and finite-step
stabilization of alternating minimization, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_11584.nodeBoxOfSets`, `Papers.arxiv_2604_11584.prop_node_weak_duality`,
  `Papers.arxiv_2604_11584.node_dual_bound_le_relax`: node box associated with disjoint
  branching sets `(F0, Fm, Fp)` and weak duality between `nodeAugLag` (and its gradient-gap
  dual bound) and `fR`.
* `Papers.arxiv_2604_11584.optZ`, `Papers.arxiv_2604_11584.phiBar_attained_by_optZ`,
  `Papers.arxiv_2604_11584.optZ_pos_lt_one_iff`,
  `Papers.arxiv_2604_11584.phiBar_lt_cappedLoss_iff_optZ`,
  `Papers.arxiv_2604_11584.opt_phi1D_root_sum_eq_optZ`,
  `Papers.arxiv_2604_11584.optZ_ge_half_iff`,
  `Papers.arxiv_2604_11584.phiBar_ge_mostFractionalPhiVal_iff`,
  `Papers.arxiv_2604_11584.abs_optZ_sub_half_eq`,
  `Papers.arxiv_2604_11584.section4_4_argmin_counterexample`: exact 1D optimal `z = z⁻ + z⁺`
  attainment, uniqueness, rounding/fractionality equivalences, and a counterexample showing
  $\arg\min_i |\bar{\phi}(r_i) - \phi_0|$ differs from
  $\arg\min_i |z_i^*(r_i) - \tfrac{1}{2}| = \arg\min_i ||r_i| - r_0|$ inside
  $(2\sqrt{\mu d}, \sqrt{\mu/d})$.
* `Papers.arxiv_2604_11584.fixedSupportLTSObj`, `Papers.arxiv_2604_11584.weightedRidgeMatrix`,
  `Papers.arxiv_2604_11584.weightedRidgeSol`,
  `Papers.arxiv_2604_11584.isMin_fixedSupportLTSObj_weightedRidgeSol`: positive definiteness of
  the weighted ridge matrix and unique global optimality of the closed-form estimator.
* `Papers.arxiv_2604_11584.altMinSupport`, `Papers.arxiv_2604_11584.altMinStep`,
  `Papers.arxiv_2604_11584.altMinSeq`, `Papers.arxiv_2604_11584.alg_incumbent_monotone`,
  `Papers.arxiv_2604_11584.alg_incumbent_terminates`: alternating minimization support update
  (`cappedLTSObj`), monotone descent, and finite-step stabilization of `alg:incumbent`.

## Source correspondence

Read against `Sections/Optimization.tex` (lines 149–290) and
`Sections/appendix.tex` (lines 374–419):
* `Optimization.tex`, `eq:Lagnode`–`eq:node` (lines 150–160):
  `nodeBoxOfSets`, `prop_node_weak_duality`, `node_dual_bound_le_relax`.
* `Optimization.tex`, Section 4.4 (`BnB configuration`, lines 272–287) and `appendix.tex`,
  Appendix A.4 (lines 413–417): `optZ`, `phiBar_attained_by_optZ`,
  `optZ_pos_lt_one_iff`, `phiBar_lt_cappedLoss_iff_optZ`, `opt_phi1D_root_sum_eq_optZ`,
  `optZ_ge_half_iff`, `phiBar_ge_mostFractionalPhiVal_iff`, `abs_optZ_sub_half_eq`,
  `section4_4_argmin_counterexample`.
* `appendix.tex`, `eq:upper`–`alg:incumbent` (Algorithm 3, lines 374–412):
  `fixedSupportLTSObj`, `weightedRidgeMatrix`, `weightedRidgeSol`,
  `isMin_fixedSupportLTSObj_weightedRidgeSol`, `altMinSupport`, `altMinStep`,
  `altMinSeq`, `alg_incumbent_monotone`, `alg_incumbent_terminates`.

## Formalization Notes

* In `Sections/Optimization.tex` lines 273–286 (Section 4.4), the paper claims that branching on
  the index minimizing $|z_i^- + z_i^+ - 1/2|$ is equivalent both to
  $\arg\min_i ||r_i| - r_0|$ and to $\arg\min_i |\bar{\phi}(r_i) - \phi_0|$. While the binary
  rounding threshold equivalences (`optZ_ge_half_iff`, `phiBar_ge_mostFractionalPhiVal_iff`)
  and the linear proportionality $|z^*(r) - 1/2| \propto ||r| - r_0|$ on
  $[2\sqrt{\mu d}, \sqrt{\mu/d}]$ (`abs_optZ_sub_half_eq`) hold, the strict concavity of
  $\bar{\phi}$ on $(2\sqrt{\mu d}, \sqrt{\mu/d})$ prevents $|\bar{\phi}(r_i) - \phi_0|$ from
  preserving the distance ordering to $r_0$ (`section4_4_argmin_counterexample`, `README.md` §5).
-/

public section
noncomputable section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2604_11584

/-! ### Node box encoding and augmented Lagrangian weak duality (`eq:Lagnode`, `eq:node`) -/

/-- Node box `(lM, lP, uM, uP)` encoded by disjoint branching sets `(F0, Fm, Fp)`:
* `i ∈ F0`: `zM = 0, zP = 0`;
* `i ∈ Fm`: `zM = 1, zP = 0`;
* `i ∈ Fp`: `zM = 0, zP = 1`;
* otherwise: `0 ≤ zM, zP ≤ 1`. -/
def nodeBoxOfSets {n : ℕ} (F0 Fm Fp : Finset (Fin n)) : NodeBox n where
  lM := fun i ↦ if i ∈ Fm then 1 else 0
  lP := fun i ↦ if i ∈ Fp then 1 else 0
  uM := fun i ↦ if i ∈ F0 ∨ i ∈ Fp then 0 else 1
  uP := fun i ↦ if i ∈ F0 ∨ i ∈ Fm then 0 else 1

@[simp]
theorem nodeBoxOfSets_lM {n : ℕ} (F0 Fm Fp : Finset (Fin n)) (i : Fin n) :
    (nodeBoxOfSets F0 Fm Fp).lM i = if i ∈ Fm then 1 else 0 := by rfl

@[simp]
theorem nodeBoxOfSets_lP {n : ℕ} (F0 Fm Fp : Finset (Fin n)) (i : Fin n) :
    (nodeBoxOfSets F0 Fm Fp).lP i = if i ∈ Fp then 1 else 0 := by rfl

@[simp]
theorem nodeBoxOfSets_uM {n : ℕ} (F0 Fm Fp : Finset (Fin n)) (i : Fin n) :
    (nodeBoxOfSets F0 Fm Fp).uM i = if i ∈ F0 ∨ i ∈ Fp then 0 else 1 := by rfl

@[simp]
theorem nodeBoxOfSets_uP {n : ℕ} (F0 Fm Fp : Finset (Fin n)) (i : Fin n) :
    (nodeBoxOfSets F0 Fm Fp).uP i = if i ∈ F0 ∨ i ∈ Fm then 0 else 1 := by rfl

theorem isBinaryBox_nodeBoxOfSets {n : ℕ} {F0 Fm Fp : Finset (Fin n)}
    (h0m : Disjoint F0 Fm) (h0p : Disjoint F0 Fp) (hmp : Disjoint Fm Fp) :
    IsBinaryBox (nodeBoxOfSets F0 Fm Fp) := by
  intro i
  dsimp [nodeBoxOfSets]
  by_cases hi0 : i ∈ F0 <;> by_cases him : i ∈ Fm <;> by_cases hip : i ∈ Fp
  · exact absurd him (Finset.disjoint_left.mp h0m hi0)
  · exact absurd him (Finset.disjoint_left.mp h0m hi0)
  · exact absurd hip (Finset.disjoint_left.mp h0p hi0)
  · simp [hi0, him, hip]
  · exact absurd hip (Finset.disjoint_left.mp hmp him)
  · simp [hi0, him, hip]
  · simp [hi0, him, hip]
  · simp [hi0, him, hip]

private lemma ereal_coe_sum_inc {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma phi_term_le_phi1D {n : ℕ} {F0 Fm Fp : Finset (Fin n)}
    (h0m : Disjoint F0 Fm) (h0p : Disjoint F0 Fp) (hmp : Disjoint Fm Fp)
    {μ : ℝ} (hμ : 0 < μ) {d ν₁ ν₂ ν : Fin n → ℝ}
    (hd0 : ∀ i, 0 < d i) (hd1 : ∀ i, d i < 1 / 2)
    (hν₁ : ∀ i, 0 ≤ ν₁ i) (hν₂ : ∀ i, 0 ≤ ν₂ i) (hν : ∀ i, 0 ≤ ν i) (ρ : ℝ)
    (r : Fin n → ℝ) :
    let b := nodeBoxOfSets F0 Fm Fp
    ((∑ i ∈ F0, phi0 μ (ν₁ i) (ν₂ i) ρ (r i) +
      ∑ i ∈ Fm, phiMinus μ (ν i) ρ (r i) +
      ∑ i ∈ Fp, phiPlus μ (ν i) ρ (r i) +
      ∑ i ∈ (Finset.univ \ (F0 ∪ Fm ∪ Fp)), phiBar μ (d i) (r i) : ℝ) : EReal) ≤
      ∑ i : Fin n, phi1D (r i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) := by
  classical
  intro b
  let Fr : Finset (Fin n) := Finset.univ \ (F0 ∪ Fm ∪ Fp)
  have hpart : (Finset.univ : Finset (Fin n)) = F0 ∪ Fm ∪ Fp ∪ Fr := by
    ext i; simp only [Fr, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and]
    tauto
  have h0m_p : Disjoint (F0 ∪ Fm) Fp := Finset.disjoint_union_left.mpr ⟨h0p, hmp⟩
  have h0mp_r : Disjoint (F0 ∪ Fm ∪ Fp) Fr := disjoint_sdiff_self_right
  have hsplit : ∑ i : Fin n, phi1D (r i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) =
      ∑ i ∈ F0, phi1D (r i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) +
      ∑ i ∈ Fm, phi1D (r i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) +
      ∑ i ∈ Fp, phi1D (r i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) +
      ∑ i ∈ Fr, phi1D (r i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) (d i) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union h0mp_r, Finset.sum_union h0m_p, Finset.sum_union h0m]
  rw [hsplit]
  simp only [EReal.coe_add, ereal_coe_sum_inc]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · refine Finset.sum_le_sum fun i hi ↦ ?_
    have him : i ∉ Fm := Finset.disjoint_left.mp h0m hi
    have hip : i ∉ Fp := Finset.disjoint_left.mp h0p hi
    have hb : b.lM i = 0 ∧ b.lP i = 0 ∧ b.uM i = 0 ∧ b.uP i = 0 := by
      simp [b, nodeBoxOfSets, hi, him, hip]
    rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    exact phi0_le_phi1D (hd0 i) (hν₁ i) (hν₂ i)
  · refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi0 : i ∉ F0 := Finset.disjoint_right.mp h0m hi
    have hip : i ∉ Fp := Finset.disjoint_left.mp hmp hi
    have hb : b.lM i = 1 ∧ b.lP i = 0 ∧ b.uM i = 1 ∧ b.uP i = 0 := by
      simp [b, nodeBoxOfSets, hi, hi0, hip]
    rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    exact phiMinus_le_phi1D (hd0 i) (hν i)
  · refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi0 : i ∉ F0 := Finset.disjoint_right.mp h0p hi
    have him : i ∉ Fm := Finset.disjoint_right.mp hmp hi
    have hb : b.lM i = 0 ∧ b.lP i = 1 ∧ b.uM i = 0 ∧ b.uP i = 1 := by
      simp [b, nodeBoxOfSets, hi, hi0, him]
    rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    exact phiPlus_le_phi1D (hd0 i) (hν i)
  · refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and] at hi
    have hb : b.lM i = 0 ∧ b.lP i = 0 ∧ b.uM i = 1 ∧ b.uP i = 1 := by
      simp [b, nodeBoxOfSets, hi.1.1, hi.1.2, hi.2]
    rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, prop_perspectiveLoss hμ (hd0 i) (hd1 i)]

/-- Weak duality for the node augmented Lagrangian: for every pairwise disjoint triple
`(F0, Fm, Fp)`, every `β`, every `ν₁, ν₂, ν ≥ 0`, and `ρ : ℝ`,
`L_ρ(β, ν) ≤ f_R(β; nodeBoxOfSets F0 Fm Fp)`. -/
theorem prop_node_weak_duality {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) {μ : ℝ} (hμ : 0 < μ) (F0 Fm Fp : Finset (Fin n))
    (h0m : Disjoint F0 Fm) (h0p : Disjoint F0 Fp) (hmp : Disjoint Fm Fp)
    (d ν₁ ν₂ ν : Fin n → ℝ) (hd0 : ∀ i, 0 < d i) (hd1 : ∀ i, d i < 1 / 2)
    (hν₁ : ∀ i, 0 ≤ ν₁ i) (hν₂ : ∀ i, 0 ≤ ν₂ i) (hν : ∀ i, 0 ≤ ν i) (ρ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    let b := nodeBoxOfSets F0 Fm Fp
    (nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β : EReal) ≤
      fR X y lam μ b.lM b.lP b.uM b.uP d β := by
  intro b
  rw [fR_def X y lam μ b.lM b.lP b.uM b.uP d β]
  have h1 := phi_term_le_phi1D h0m h0p hmp hμ hd0 hd1 hν₁ hν₂ hν ρ (residual X y β)
  have heq : nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ β =
      (lam / 2) * ‖β‖ ^ 2 +
        (∑ i ∈ F0, phi0 μ (ν₁ i) (ν₂ i) ρ (residual X y β i) +
          ∑ i ∈ Fm, phiMinus μ (ν i) ρ (residual X y β i) +
          ∑ i ∈ Fp, phiPlus μ (ν i) ρ (residual X y β i) +
          ∑ i ∈ (Finset.univ \ (F0 ∪ Fm ∪ Fp)), phiBar μ (d i) (residual X y β i)) := by
    rw [nodeAugLag_def]; ring
  rw [heq, EReal.coe_add]
  exact add_le_add_right h1 _

/-- Combined node dual lower bound: for `X ≠ 0` and any `(βbar, ν₁, ν₂, ν)` with `ν₁, ν₂, ν ≥ 0`
and `ρ ≥ 0`, the strong-convexity gradient-gap dual bound on `nodeAugLag` lower bounds
`f_R(β; nodeBoxOfSets F0 Fm Fp)` for every `β : EuclideanSpace ℝ (Fin p)`. -/
theorem node_dual_bound_le_relax {n p : ℕ} [NeZero n] {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : X ≠ 0) (y : Fin n → ℝ) {lam tildeLam μ : ℝ}
    (hμ : 0 < μ) (hpos : 0 < tildeLam) (hlt : tildeLam < lam)
    (F0 Fm Fp : Finset (Fin n)) (h0m : Disjoint F0 Fm) (h0p : Disjoint F0 Fp)
    (hmp : Disjoint Fm Fp) (ν₁ ν₂ ν : Fin n → ℝ)
    (hν₁ : ∀ i, 0 ≤ ν₁ i) (hν₂ : ∀ i, 0 ≤ ν₂ i) (hν : ∀ i, 0 ≤ ν i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (βbar β : EuclideanSpace ℝ (Fin p)) :
    let d := minEigWeight X lam tildeLam
    let b := nodeBoxOfSets F0 Fm Fp
    ((nodeAugLag X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ βbar -
        1 / (2 * tildeLam) * ‖nodeAugLagGrad X y lam μ F0 Fm Fp d ν₁ ν₂ ν ρ βbar‖ ^ 2 : ℝ) :
        EReal) ≤
      fR X y lam μ b.lM b.lP b.uM b.uP d β := by
  intro d b
  have hd0 : ∀ i, 0 < d i := fun i ↦ minEigWeight_pos X hlt i
  have hd1 : ∀ i, d i < 1 / 2 := fun i ↦ minEigWeight_lt_half_of_ne_zero hX hlt i
  have hdb := EReal.coe_le_coe_iff.mpr
    (thm_dual_bound hX y hμ hpos hlt F0 Fm Fp ν₁ ν₂ ν hρ βbar β)
  exact hdb.trans (prop_node_weak_duality X y lam hμ F0 Fm Fp h0m h0p hmp d ν₁ ν₂ ν
    hd0 hd1 hν₁ hν₂ hν ρ β)

/-! ### Optimal binary indicator `z = z⁻ + z⁺` and rounding/fractionality equivalence -/

private lemma sqrt_div_mul_identities {μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) :
    Real.sqrt (d / μ) * Real.sqrt (μ * d) = d ∧
      Real.sqrt (d / μ) * Real.sqrt (μ / d) = 1 := by
  constructor
  · rw [← Real.sqrt_mul (by positivity), show (d / μ) * (μ * d) = d ^ 2 by
      field_simp [hμ.ne'], Real.sqrt_sq hd0.le]
  · rw [← Real.sqrt_mul (by positivity), show (d / μ) * (μ / d) = 1 by
      field_simp [hμ.ne', hd0.ne'], Real.sqrt_one]

private lemma optZ_mid_bounds {r μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2)
    (hlt : 2 * Real.sqrt (μ * d) < |r|) (hgt : |r| < Real.sqrt (μ / d)) :
    0 < (Real.sqrt (d / μ) * |r| - 2 * d) / (1 - 2 * d) ∧
      (Real.sqrt (d / μ) * |r| - 2 * d) / (1 - 2 * d) < 1 := by
  have h1d : 0 < 1 - 2 * d := by linarith
  obtain ⟨hmul1, hmul2⟩ := sqrt_div_mul_identities hμ hd0
  have hsq_pos : 0 < Real.sqrt (d / μ) := Real.sqrt_pos.mpr (by positivity)
  have hlo : 2 * d < Real.sqrt (d / μ) * |r| := by
    calc 2 * d = 2 * (Real.sqrt (d / μ) * Real.sqrt (μ * d)) := by rw [hmul1]
      _ = Real.sqrt (d / μ) * (2 * Real.sqrt (μ * d)) := by ring
      _ < Real.sqrt (d / μ) * |r| := mul_lt_mul_of_pos_left hlt hsq_pos
  have hhi : Real.sqrt (d / μ) * |r| < 1 := by
    calc Real.sqrt (d / μ) * |r| < Real.sqrt (d / μ) * Real.sqrt (μ / d) :=
          mul_lt_mul_of_pos_left hgt hsq_pos
      _ = 1 := hmul2
  exact ⟨div_pos (by linarith) h1d, (div_lt_one h1d).mpr (by linarith)⟩

/-- Exact optimal sum `z = z⁻ + z⁺` attaining `phiBar μ d r` for `0 < μ` and `0 < d < 1/2`. -/
def optZ (r μ d : ℝ) : ℝ :=
  if |r| ≤ 2 * Real.sqrt (μ * d) then 0
  else if Real.sqrt (μ / d) ≤ |r| then 1
  else (Real.sqrt (d / μ) * |r| - 2 * d) / (1 - 2 * d)

theorem optZ_mem_Icc {r μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    0 ≤ optZ r μ d ∧ optZ r μ d ≤ 1 := by
  dsimp only [optZ]
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · have hbd := optZ_mid_bounds hμ hd0 hd1 (not_le.mp h1) (not_le.mp h2)
    exact ⟨hbd.1.le, hbd.2.le⟩

/-- There exists a feasible `(wM, wP, zM, zP)` for `phi1D r μ 0 0 1 1 d` attaining `phiBar μ d r`
whose total binary indicator `zM + zP` equals `optZ r μ d`. -/
theorem phiBar_attained_by_optZ {r μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    ∃ wM wP zM zP : ℝ,
      IsPhi1DFeasible r μ 0 0 1 1 wM wP zM zP ∧
      zM + zP = optZ r μ d ∧
      phi1DObj r μ d wM wP zM zP = (phiBar μ d r : EReal) := by
  have h1d : 0 < 1 - 2 * d := by linarith
  have hsqrt_lt : 2 * Real.sqrt (μ * d) < Real.sqrt (2 * μ) := by
    have hsq : (2 * Real.sqrt (μ * d)) ^ 2 < (Real.sqrt (2 * μ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg (μ * d), Real.sqrt_nonneg (2 * μ)]
  have hsqrt_le : Real.sqrt (2 * μ) < Real.sqrt (μ / d) := by
    exact Real.sqrt_lt_sqrt (by positivity) (by rw [lt_div_iff₀ hd0]; nlinarith)
  by_cases h1 : |r| ≤ 2 * Real.sqrt (μ * d)
  · refine ⟨0, 0, 0, 0, ⟨le_rfl, le_rfl, by simp, by simp, ?_, le_rfl, zero_le_one, le_rfl,
      zero_le_one, le_rfl, le_rfl, by norm_num⟩, ?_, ?_⟩
    · simpa using h1.trans hsqrt_lt.le
    · simp [optZ, h1]
    · simp [phi1DObj_def, perspSq_zero_zero, phiBar_def, h1]
  · by_cases h2 : Real.sqrt (μ / d) ≤ |r|
    · have hnot : ¬ |r| ≤ Real.sqrt (μ / d) ∨ |r| = Real.sqrt (μ / d) := by
        rcases eq_or_lt_of_le h2 with heq | hlt
        · exact Or.inr heq.symm
        · exact Or.inl (not_le.mpr hlt)
      have hphi_eq : phiBar μ d r = μ := by
        rcases hnot with hgt | heq
        · rw [phiBar_def, ite_eq_right h1, ite_eq_right hgt]
        · rw [phiBar_def, ite_eq_right h1, ite_eq_left heq.le, ← sq_abs r, heq]
          have hsq : Real.sqrt (μ / d) ^ 2 = μ / d := Real.sq_sqrt (by positivity)
          have hprod : Real.sqrt (μ * d) * Real.sqrt (μ / d) = μ := by
            rw [← Real.sqrt_mul (by positivity), show (μ * d) * (μ / d) = μ ^ 2 by
              field_simp [hd0.ne'], Real.sqrt_sq hμ.le]
          have hnum : -d * (Real.sqrt (μ / d)) ^ 2 +
              2 * (Real.sqrt (μ * d) * Real.sqrt (μ / d)) - 2 * μ * d = μ * (1 - 2 * d) := by
            rw [hsq, hprod]; field_simp [hd0.ne']; ring
          have hnum' : -d * (Real.sqrt (μ / d)) ^ 2 +
              2 * Real.sqrt (μ * d) * Real.sqrt (μ / d) - 2 * μ * d = μ * (1 - 2 * d) := by
            linarith [hnum]
          rw [hnum', mul_div_cancel_right₀ _ h1d.ne']
      by_cases hr : 0 ≤ r
      · refine ⟨0, r, 0, 1, ⟨le_rfl, hr, by simp, ?_, ?_, le_rfl, zero_le_one, zero_le_one,
          le_rfl, le_rfl, zero_le_one, by norm_num⟩, ?_, ?_⟩
        · rw [mul_one]; linarith [abs_of_nonneg hr ▸ h2, hsqrt_le]
        · simp
        · simp [optZ, h1, h2]
        · rw [phi1DObj_def, perspSq_zero_zero, perspSq_of_pos zero_lt_one, hphi_eq]
          norm_cast; ring
      · have hrn : r < 0 := not_le.mp hr
        refine ⟨-r, 0, 1, 0, ⟨by linarith, le_rfl, ?_, by simp, ?_, zero_le_one, le_rfl,
          le_rfl, zero_le_one, zero_le_one, le_rfl, by norm_num⟩, ?_, ?_⟩
        · rw [mul_one]; linarith [abs_of_neg hrn ▸ h2, hsqrt_le]
        · simp
        · simp [optZ, h1, h2]
        · rw [phi1DObj_def, perspSq_zero_zero, perspSq_of_pos zero_lt_one, hphi_eq]
          norm_cast; ring
    · have ha : 2 * Real.sqrt (μ * d) < |r| := not_le.mp h1
      have hb : |r| < Real.sqrt (μ / d) := not_le.mp h2
      let z : ℝ := (Real.sqrt (d / μ) * |r| - 2 * d) / (1 - 2 * d)
      have hz_eq : z = optZ r μ d := by simp [optZ, h1, h2, z]
      have hz_bd : 0 < z ∧ z < 1 := optZ_mid_bounds hμ hd0 hd1 ha hb
      let w0 : ℝ := z * Real.sqrt (μ / d)
      have hdiv_ud : (0 : ℝ) ≤ μ / d := div_nonneg hμ.le hd0.le
      have hw0_pos : 0 ≤ w0 := mul_nonneg hz_bd.1.le (Real.sqrt_nonneg _)
      have hw0_ge : Real.sqrt (2 * μ) * z ≤ w0 := by
        dsimp only [w0]; rw [mul_comm z]
        exact mul_le_mul_of_nonneg_right hsqrt_le.le hz_bd.1.le
      have hr_sub_w0 : |r| - w0 = 2 * Real.sqrt (μ * d) * (1 - z) := by
        have h1' : Real.sqrt (μ / d) * Real.sqrt (d / μ) = 1 := by
          rw [← Real.sqrt_mul hdiv_ud, show (μ / d) * (d / μ) = 1 by
            field_simp [hμ.ne', hd0.ne'], Real.sqrt_one]
        have h2' : Real.sqrt (μ / d) * d = Real.sqrt (μ * d) := by
          calc Real.sqrt (μ / d) * d = Real.sqrt (μ / d) * Real.sqrt (d ^ 2) := by
                rw [Real.sqrt_sq hd0.le]
            _ = Real.sqrt ((μ / d) * d ^ 2) := (Real.sqrt_mul hdiv_ud (d ^ 2)).symm
            _ = Real.sqrt (μ * d) := by congr 1; field_simp [hd0.ne']
        have h3' : |r| = Real.sqrt (μ / d) * ((1 - 2 * d) * z + 2 * d) := by
          have hz1 : (1 - 2 * d) * z + 2 * d = Real.sqrt (d / μ) * |r| := by
            dsimp only [z]; field_simp [h1d.ne']; ring
          calc |r| = (Real.sqrt (μ / d) * Real.sqrt (d / μ)) * |r| := by rw [h1', one_mul]
            _ = Real.sqrt (μ / d) * (Real.sqrt (d / μ) * |r|) := by ring
            _ = Real.sqrt (μ / d) * ((1 - 2 * d) * z + 2 * d) := by rw [hz1]
        dsimp only [w0]
        rw [h3']
        calc Real.sqrt (μ / d) * ((1 - 2 * d) * z + 2 * d) - z * Real.sqrt (μ / d)
            = 2 * (Real.sqrt (μ / d) * d) * (1 - z) := by ring
          _ = 2 * Real.sqrt (μ * d) * (1 - z) := by rw [h2']
      have hphi_eq : phiBar μ d r = (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) /
          (1 - 2 * d) := by
        rw [phiBar_def, ite_eq_right h1, ite_eq_left hb.le]
      have hobj_val : (1 / 2 : ℝ) * (|r| - w0) ^ 2 + μ * z - d * w0 ^ 2 + d * (w0 ^ 2 / z) =
          (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) / (1 - 2 * d) := by
        have hw0_sq : w0 ^ 2 = z ^ 2 * (μ / d) := by
          dsimp only [w0]; rw [mul_pow, Real.sq_sqrt hdiv_ud]
        have hdiv_z : w0 ^ 2 / z = z * (μ / d) := by
          rw [hw0_sq]; field_simp [hz_bd.1.ne']
        have h1' : Real.sqrt (μ * d) ^ 2 = μ * d := Real.sq_sqrt (by positivity)
        have h2' : Real.sqrt (μ / d) * Real.sqrt (μ * d) = μ := by
          rw [← Real.sqrt_mul hdiv_ud, show (μ / d) * (μ * d) = μ ^ 2 by
            field_simp [hd0.ne'], Real.sqrt_sq hμ.le]
        have habs_r_sq : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
        have hr_abs : |r| = w0 + 2 * Real.sqrt (μ * d) * (1 - z) := by linarith [hr_sub_w0]
        rw [hr_sub_w0, habs_r_sq, hr_abs, hdiv_z, hw0_sq]
        have h14 : d * (z ^ 2 * (μ / d)) = z ^ 2 * μ := by
          rw [mul_comm d, mul_assoc, div_mul_cancel₀ _ hd0.ne']
        have h15 : d * (z * (μ / d)) = z * μ := by
          rw [mul_comm d, mul_assoc, div_mul_cancel₀ _ hd0.ne']
        have hw0_sq2 : w0 = z * Real.sqrt (μ / d) := rfl
        rw [h14, h15]
        have hLHS : (1 / 2 : ℝ) * (2 * Real.sqrt (μ * d) * (1 - z)) ^ 2 + μ * z -
            z ^ 2 * μ + z * μ = 2 * μ * d * (1 - z) ^ 2 + 2 * μ * z - μ * z ^ 2 := by
          calc (1 / 2 : ℝ) * (2 * Real.sqrt (μ * d) * (1 - z)) ^ 2 + μ * z - z ^ 2 * μ + z * μ
              = 2 * (Real.sqrt (μ * d) ^ 2) * (1 - z) ^ 2 + 2 * μ * z - μ * z ^ 2 := by ring
            _ = 2 * μ * d * (1 - z) ^ 2 + 2 * μ * z - μ * z ^ 2 := by rw [h1']; ring
        have hRHS_num : -d * (w0 + 2 * Real.sqrt (μ * d) * (1 - z)) ^ 2 +
            2 * Real.sqrt (μ * d) * (w0 + 2 * Real.sqrt (μ * d) * (1 - z)) - 2 * μ * d =
            (1 - 2 * d) * (2 * μ * d * (1 - z) ^ 2 + 2 * μ * z - μ * z ^ 2) := by
          rw [hw0_sq2]
          have hd_sq : d * (z * Real.sqrt (μ / d)) ^ 2 = μ * z ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hdiv_ud, mul_comm d, mul_assoc]
            rw [show z ^ 2 * ((μ / d) * d) = z ^ 2 * μ by
              rw [div_mul_cancel₀ _ hd0.ne']]
            ring
          have hcross : d * (z * Real.sqrt (μ / d) * (Real.sqrt (μ * d))) = μ * d * z := by
            calc d * (z * Real.sqrt (μ / d) * Real.sqrt (μ * d))
                = d * z * (Real.sqrt (μ / d) * Real.sqrt (μ * d)) := by ring
              _ = d * z * μ := by rw [h2']
              _ = μ * d * z := by ring
          have hcross2 : Real.sqrt (μ * d) * (z * Real.sqrt (μ / d)) = μ * z := by
            calc Real.sqrt (μ * d) * (z * Real.sqrt (μ / d))
                = z * (Real.sqrt (μ / d) * Real.sqrt (μ * d)) := by ring
              _ = z * μ := by rw [h2']
              _ = μ * z := by ring
          calc -d * (z * Real.sqrt (μ / d) + 2 * Real.sqrt (μ * d) * (1 - z)) ^ 2 +
                2 * Real.sqrt (μ * d) * (z * Real.sqrt (μ / d) + 2 * Real.sqrt (μ * d) * (1 - z)) -
                2 * μ * d
              = -(d * (z * Real.sqrt (μ / d)) ^ 2) -
                  4 * (1 - z) * (d * (z * Real.sqrt (μ / d) * Real.sqrt (μ * d))) -
                  4 * d * (Real.sqrt (μ * d) ^ 2) * (1 - z) ^ 2 +
                  2 * (Real.sqrt (μ * d) * (z * Real.sqrt (μ / d))) +
                  4 * (Real.sqrt (μ * d) ^ 2) * (1 - z) - 2 * μ * d := by ring
            _ = -μ * z ^ 2 - 4 * (1 - z) * (μ * d * z) - 4 * d * (μ * d) * (1 - z) ^ 2 +
                  2 * (μ * z) + 4 * (μ * d) * (1 - z) - 2 * μ * d := by
                rw [hd_sq, hcross, hcross2, h1']; ring
            _ = (1 - 2 * d) * (2 * μ * d * (1 - z) ^ 2 + 2 * μ * z - μ * z ^ 2) := by ring
        rw [hLHS, hRHS_num, mul_div_cancel_left₀ _ h1d.ne']
      by_cases hr : 0 ≤ r
      · have hr_eq : |r| = r := abs_of_nonneg hr
        have hbox : |r - w0 + 0| ≤ Real.sqrt (2 * μ) * (1 - 0 - z) := by
          have h1' : r - w0 = 2 * Real.sqrt (μ * d) * (1 - z) := by linarith [hr_sub_w0, hr_eq]
          have h1z : 0 ≤ 1 - z := by linarith [hz_bd.2]
          rw [add_zero, h1', abs_of_nonneg (mul_nonneg (by positivity) h1z), sub_zero]
          exact mul_le_mul_of_nonneg_right hsqrt_lt.le h1z
        refine ⟨0, w0, 0, z, ⟨le_rfl, hw0_pos, by simp, hw0_ge, hbox, le_rfl, zero_le_one,
          hz_bd.1.le, hz_bd.2.le, le_rfl, hz_bd.1.le, by linarith [hz_bd.2]⟩, ?_, ?_⟩
        · simp [hz_eq]
        · rw [phi1DObj_def, perspSq_zero_zero, perspSq_of_pos hz_bd.1, hphi_eq, ← hobj_val]
          norm_cast
          have hsq' : (r - w0 + 0) ^ 2 = (|r| - w0) ^ 2 := by rw [add_zero, hr_eq]
          rw [hsq']; ring
      · have hrn : r < 0 := not_le.mp hr
        have hr_eq : |r| = -r := abs_of_neg hrn
        have hbox : |r - 0 + w0| ≤ Real.sqrt (2 * μ) * (1 - z - 0) := by
          have h1' : r + w0 = -(2 * Real.sqrt (μ * d) * (1 - z)) := by linarith [hr_sub_w0, hr_eq]
          have h1z : 0 ≤ 1 - z := by linarith [hz_bd.2]
          rw [sub_zero, h1', abs_neg, abs_of_nonneg (mul_nonneg (by positivity) h1z), sub_zero]
          exact mul_le_mul_of_nonneg_right hsqrt_lt.le h1z
        refine ⟨w0, 0, z, 0, ⟨hw0_pos, le_rfl, hw0_ge, by simp, hbox, hz_bd.1.le, hz_bd.2.le,
          le_rfl, zero_le_one, hz_bd.1.le, le_rfl, by linarith [hz_bd.2]⟩, ?_, ?_⟩
        · simp [hz_eq]
        · rw [phi1DObj_def, perspSq_zero_zero, perspSq_of_pos hz_bd.1, hphi_eq, ← hobj_val]
          norm_cast
          have hsq' : (r - 0 + w0) ^ 2 = (|r| - w0) ^ 2 := by rw [sub_zero, hr_eq]; ring
          rw [hsq']; ring

/-- Strict fractionality `0 < optZ r μ d < 1` holds if and only if `|r|` lies strictly in the
fractional transition interval `(2 * √(μ * d), √(μ / d))`. -/
theorem optZ_pos_lt_one_iff {r μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    (0 < optZ r μ d ∧ optZ r μ d < 1) ↔
      (2 * Real.sqrt (μ * d) < |r| ∧ |r| < Real.sqrt (μ / d)) := by
  dsimp only [optZ]
  split_ifs with h1 h2
  · exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · have hlt : 2 * Real.sqrt (μ * d) < |r| := not_le.mp h1
    have hgt : |r| < Real.sqrt (μ / d) := not_le.mp h2
    exact ⟨fun _ ↦ ⟨hlt, hgt⟩, fun _ ↦ optZ_mid_bounds hμ hd0 hd1 hlt hgt⟩

/-- Strict gap `phiBar μ d r < cappedLoss μ r` occurs if and only if the optimal 1D indicator sum
`optZ r μ d` is strictly fractional (`0 < optZ r μ d < 1`). -/
theorem phiBar_lt_cappedLoss_iff_optZ {r μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    phiBar μ d r < cappedLoss μ r ↔ 0 < optZ r μ d ∧ optZ r μ d < 1 :=
  (phiBar_lt_cappedLoss_iff hμ hd0 hd1 r).trans (optZ_pos_lt_one_iff hμ hd0 hd1).symm

/-- Uniqueness of the optimal 1D indicator sum: every root-box feasible tuple `(wM, wP, zM, zP)`
minimizing `phi1DObj r μ d` over `IsPhi1DFeasible r μ 0 0 1 1` satisfies `zM + zP = optZ r μ d`.
-/
theorem opt_phi1D_root_sum_eq_optZ {r μ d wM wP zM zP : ℝ} (hμ : 0 < μ) (hd0 : 0 < d)
    (hd1 : d < 1 / 2) (hfeas : IsPhi1DFeasible r μ 0 0 1 1 wM wP zM zP)
    (hopt : ∀ wM' wP' zM' zP', IsPhi1DFeasible r μ 0 0 1 1 wM' wP' zM' zP' →
      phi1DObj r μ d wM wP zM zP ≤ phi1DObj r μ d wM' wP' zM' zP') :
    zM + zP = optZ r μ d := by
  obtain ⟨wM', wP', zM', zP', hfeas', _, heq'⟩ := phiBar_attained_by_optZ (r := r) hμ hd0 hd1
  have hle : phi1DObj r μ d wM wP zM zP ≤ (phiBar μ d r : EReal) :=
    (hopt wM' wP' zM' zP' hfeas').trans_eq heq'
  obtain ⟨_, h1, h2, h3⟩ := phi1D_noCuts_opt_characterization hμ hd0 hd1 hfeas.noCuts hle
  dsimp only [optZ]
  by_cases ha : |r| ≤ 2 * Real.sqrt (μ * d)
  · rw [ite_eq_left ha]; exact (h1 ha).1
  · by_cases hb : Real.sqrt (μ / d) ≤ |r|
    · rw [ite_eq_right ha, ite_eq_left hb]; exact (h3 hb).1
    · rw [ite_eq_right ha, ite_eq_right hb]; exact (h2 ⟨not_le.mp ha, not_le.mp hb⟩).1

/-- Rounding equivalence between `optZ` and `|r|`: for `0 < μ` and `0 < d < 1/2`,
`1 / 2 ≤ optZ r μ d` holds if and only if `mostFractionalThreshold μ d ≤ |r|`. -/
theorem optZ_ge_half_iff {r μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    1 / 2 ≤ optZ r μ d ↔ mostFractionalThreshold μ d ≤ |r| := by
  have h1d : 0 < 1 - 2 * d := by linarith
  have hr0_lo : 2 * Real.sqrt (μ * d) < mostFractionalThreshold μ d := by
    rw [mostFractionalThreshold_def]
    have hsqrt_eq : Real.sqrt (μ * d) = d * Real.sqrt (μ / d) := by
      calc Real.sqrt (μ * d) = Real.sqrt (d ^ 2 * (μ / d)) := by
            congr 1; field_simp [hd0.ne']
        _ = d * Real.sqrt (μ / d) := by rw [Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd0.le]
    rw [hsqrt_eq]
    have : 0 < Real.sqrt (μ / d) := Real.sqrt_pos.mpr (by positivity)
    nlinarith
  have hr0_hi : mostFractionalThreshold μ d < Real.sqrt (μ / d) := by
    rw [mostFractionalThreshold_def]
    have : 0 < Real.sqrt (μ / d) := Real.sqrt_pos.mpr (by positivity)
    nlinarith
  have hmul_id : Real.sqrt (d / μ) * mostFractionalThreshold μ d = 1 / 2 + d := by
    rw [mostFractionalThreshold_def]
    have hmul := (sqrt_div_mul_identities hμ hd0).2
    calc Real.sqrt (d / μ) * ((1 / 2 + d) * Real.sqrt (μ / d))
        = (1 / 2 + d) * (Real.sqrt (d / μ) * Real.sqrt (μ / d)) := by ring
      _ = 1 / 2 + d := by rw [hmul, mul_one]
  dsimp only [optZ]
  split_ifs with h1 h2
  · constructor
    · intro h; exfalso; linarith
    · intro h; exfalso; linarith
  · constructor
    · intro _; exact hr0_hi.le.trans h2
    · intro _; norm_num
  · have hpos : 0 < Real.sqrt (d / μ) := Real.sqrt_pos.mpr (by positivity)
    calc (1 / 2 : ℝ) ≤ (Real.sqrt (d / μ) * |r| - 2 * d) / (1 - 2 * d)
        ↔ (1 / 2 : ℝ) * (1 - 2 * d) ≤ Real.sqrt (d / μ) * |r| - 2 * d :=
          le_div_iff₀ h1d
      _ ↔ 1 / 2 + d ≤ Real.sqrt (d / μ) * |r| := by
          constructor <;> intro h <;> linarith
      _ ↔ Real.sqrt (d / μ) * mostFractionalThreshold μ d ≤ Real.sqrt (d / μ) * |r| := by
          rw [hmul_id]
      _ ↔ mostFractionalThreshold μ d ≤ |r| := mul_le_mul_iff_right₀ hpos

/-- Equivalence between `mostFractionalPhiVal μ d ≤ phiBar μ d r` and
`mostFractionalThreshold μ d ≤ |r|` when `0 < μ` and `0 < d < 1/2`. -/
theorem phiBar_ge_mostFractionalPhiVal_iff {r μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d)
    (hd1 : d < 1 / 2) :
    mostFractionalPhiVal μ d ≤ phiBar μ d r ↔ mostFractionalThreshold μ d ≤ |r| := by
  have h1d : 0 < 1 - 2 * d := by linarith
  have hrt_d : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsq_d : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0.le
  have hsq_mu : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hrt_prod : Real.sqrt d * Real.sqrt μ = Real.sqrt (μ * d) := by
    rw [← Real.sqrt_mul hd0.le, mul_comm]
  have hrt_div : Real.sqrt d * Real.sqrt (μ / d) = Real.sqrt μ := by
    rw [← Real.sqrt_mul hd0.le, mul_div_cancel₀ _ hd0.ne']
  have hquad_id : ∀ t : ℝ,
      (-d * t ^ 2 + 2 * Real.sqrt (μ * d) * t - 2 * μ * d) / (1 - 2 * d) =
        μ - (Real.sqrt μ - Real.sqrt d * t) ^ 2 / (1 - 2 * d) := fun t ↦ by
    have hnum : (-d * t ^ 2 + 2 * Real.sqrt (μ * d) * t - 2 * μ * d) =
        μ * (1 - 2 * d) - (Real.sqrt μ - Real.sqrt d * t) ^ 2 := by
      have h1' : (Real.sqrt μ - Real.sqrt d * t) ^ 2 =
          Real.sqrt μ ^ 2 - 2 * (Real.sqrt d * Real.sqrt μ) * t + Real.sqrt d ^ 2 * t ^ 2 := by
        ring
      rw [h1', hsq_mu, hsq_d, hrt_prod]
      ring
    rw [hnum, sub_div, mul_div_cancel_right₀ _ h1d.ne']
  have hr0_eq := mostFractionalThreshold_phiBar_eq hμ hd0 hd1
  have hr0_lo : 2 * Real.sqrt (μ * d) < mostFractionalThreshold μ d := by
    rw [mostFractionalThreshold_def]
    have hsqrt_eq : Real.sqrt (μ * d) = d * Real.sqrt (μ / d) := by
      calc Real.sqrt (μ * d) = Real.sqrt (d ^ 2 * (μ / d)) := by
            congr 1; field_simp [hd0.ne']
        _ = d * Real.sqrt (μ / d) := by rw [Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd0.le]
    rw [hsqrt_eq]
    have : 0 < Real.sqrt (μ / d) := Real.sqrt_pos.mpr (by positivity)
    nlinarith
  have hr0_hi : mostFractionalThreshold μ d < Real.sqrt (μ / d) := by
    rw [mostFractionalThreshold_def]
    have : 0 < Real.sqrt (μ / d) := Real.sqrt_pos.mpr (by positivity)
    nlinarith
  have hphi0_lt_mu : mostFractionalPhiVal μ d < μ := by
    have hdiff : μ - mostFractionalPhiVal μ d =
        μ * (1 / 2 - d) ^ 2 / (1 - 2 * d) := by
      rw [mostFractionalPhiVal_def, sub_div' h1d.ne']
      congr 1; ring
    have hpos : 0 < μ * (1 / 2 - d) ^ 2 / (1 - 2 * d) := by
      have : 1 / 2 - d ≠ 0 := by linarith
      positivity
    linarith
  have h2ud_lt_phi0 : 2 * μ * d < mostFractionalPhiVal μ d := by
    have hdiff : mostFractionalPhiVal μ d - 2 * μ * d =
        3 * μ * (d - 1 / 2) ^ 2 / (1 - 2 * d) := by
      rw [mostFractionalPhiVal_def, div_sub' h1d.ne']
      congr 1; ring
    have hpos : 0 < 3 * μ * (d - 1 / 2) ^ 2 / (1 - 2 * d) := by
      have : d - 1 / 2 ≠ 0 := by linarith
      positivity
    linarith
  have hphi0_eq_quad : mostFractionalPhiVal μ d =
      μ - (Real.sqrt μ - Real.sqrt d * mostFractionalThreshold μ d) ^ 2 / (1 - 2 * d) := by
    have h1' : phiBar μ d (mostFractionalThreshold μ d) =
        (-d * (mostFractionalThreshold μ d) ^ 2 +
          2 * Real.sqrt (μ * d) * (mostFractionalThreshold μ d) - 2 * μ * d) / (1 - 2 * d) := by
      have hpos0 : 0 ≤ mostFractionalThreshold μ d := by linarith [hr0_lo, Real.sqrt_nonneg (μ * d)]
      rw [phiBar_def, ite_eq_right (by rw [abs_of_nonneg hpos0]; exact not_le.mpr hr0_lo),
        ite_eq_left (by rw [abs_of_nonneg hpos0]; exact hr0_hi.le), abs_of_nonneg hpos0]
    rw [← hr0_eq, h1', hquad_id]
  by_cases h1 : |r| ≤ 2 * Real.sqrt (μ * d)
  · have hval : phiBar μ d r = (1 / 2 : ℝ) * r ^ 2 := by rw [phiBar_def, ite_eq_left h1]
    have hle : phiBar μ d r ≤ 2 * μ * d := by
      rw [hval]
      have hsq : r ^ 2 ≤ (2 * Real.sqrt (μ * d)) ^ 2 := by
        rw [← sq_abs r]
        exact pow_le_pow_left₀ (abs_nonneg r) h1 2
      have hsq2 : (2 * Real.sqrt (μ * d)) ^ 2 = 4 * μ * d := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      linarith
    constructor
    · intro h; exfalso; linarith
    · intro h; exfalso; linarith
  · by_cases h2 : |r| ≤ Real.sqrt (μ / d)
    · have hval : phiBar μ d r =
          μ - (Real.sqrt μ - Real.sqrt d * |r|) ^ 2 / (1 - 2 * d) := by
        rw [phiBar_def, ite_eq_right h1, ite_eq_left h2, ← sq_abs r, hquad_id]
      rw [hval, hphi0_eq_quad]
      have hA : 0 ≤ Real.sqrt μ - Real.sqrt d * |r| := by
        have := mul_le_mul_of_nonneg_left h2 hrt_d.le
        linarith
      have hA0 : 0 < Real.sqrt μ - Real.sqrt d * mostFractionalThreshold μ d := by
        have := mul_lt_mul_of_pos_left hr0_hi hrt_d
        linarith
      constructor
      · intro h
        have hsq : (Real.sqrt μ - Real.sqrt d * |r|) ^ 2 ≤
            (Real.sqrt μ - Real.sqrt d * mostFractionalThreshold μ d) ^ 2 := by
          have := (div_le_div_iff_of_pos_right h1d).mp (by linarith :
            (Real.sqrt μ - Real.sqrt d * |r|) ^ 2 / (1 - 2 * d) ≤
              (Real.sqrt μ - Real.sqrt d * mostFractionalThreshold μ d) ^ 2 / (1 - 2 * d))
          exact this
        have hle' : Real.sqrt μ - Real.sqrt d * |r| ≤
            Real.sqrt μ - Real.sqrt d * mostFractionalThreshold μ d := by
          nlinarith
        exact (mul_le_mul_iff_right₀ hrt_d).mp (by linarith)
      · intro h
        have hle' : Real.sqrt μ - Real.sqrt d * |r| ≤
            Real.sqrt μ - Real.sqrt d * mostFractionalThreshold μ d := by
          linarith [mul_le_mul_of_nonneg_left h hrt_d.le]
        have hsq : (Real.sqrt μ - Real.sqrt d * |r|) ^ 2 ≤
            (Real.sqrt μ - Real.sqrt d * mostFractionalThreshold μ d) ^ 2 := by
          nlinarith
        have := div_le_div_of_nonneg_right hsq h1d.le
        linarith
    · have hval : phiBar μ d r = μ := by rw [phiBar_def, ite_eq_right h1, ite_eq_right h2]
      have hgt : Real.sqrt (μ / d) < |r| := not_le.mp h2
      constructor
      · intro _; linarith
      · intro _; rw [hval]; exact hphi0_lt_mu.le

/-- Linear proportionality between `|optZ r μ d - 1/2|` and `||r| - mostFractionalThreshold μ d|`
for `0 < μ`, `0 < d < 1/2`, and `2 √(μd) ≤ |r| ≤ √(μ / d)`. -/
theorem abs_optZ_sub_half_eq {r μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2)
    (h1 : 2 * Real.sqrt (μ * d) ≤ |r|) (h2 : |r| ≤ Real.sqrt (μ / d)) :
    |optZ r μ d - 1 / 2| =
      (Real.sqrt (d / μ) / (1 - 2 * d)) * |(|r| - mostFractionalThreshold μ d)| := by
  have h1d : 0 < 1 - 2 * d := by linarith
  obtain ⟨hmul1, hmul2⟩ := sqrt_div_mul_identities hμ hd0
  have hmul_r0 : Real.sqrt (d / μ) * mostFractionalThreshold μ d = 1 / 2 + d := by
    rw [mostFractionalThreshold_def]
    calc Real.sqrt (d / μ) * ((1 / 2 + d) * Real.sqrt (μ / d))
        = (1 / 2 + d) * (Real.sqrt (d / μ) * Real.sqrt (μ / d)) := by ring
      _ = 1 / 2 + d := by rw [hmul2, mul_one]
  have hlin : (Real.sqrt (d / μ) * |r| - 2 * d) / (1 - 2 * d) - 1 / 2 =
      (Real.sqrt (d / μ) / (1 - 2 * d)) * (|r| - mostFractionalThreshold μ d) := by
    calc (Real.sqrt (d / μ) * |r| - 2 * d) / (1 - 2 * d) - 1 / 2
        = (Real.sqrt (d / μ) * |r| - 2 * d - (1 - 2 * d) * (1 / 2)) / (1 - 2 * d) :=
            div_sub' h1d.ne'
      _ = (Real.sqrt (d / μ) * |r| - (1 / 2 + d)) / (1 - 2 * d) := by congr 1; ring
      _ = (Real.sqrt (d / μ) * |r| - Real.sqrt (d / μ) * mostFractionalThreshold μ d) /
            (1 - 2 * d) := by rw [hmul_r0]
      _ = (Real.sqrt (d / μ) / (1 - 2 * d)) * (|r| - mostFractionalThreshold μ d) := by ring
  have hmid : optZ r μ d = (Real.sqrt (d / μ) * |r| - 2 * d) / (1 - 2 * d) := by
    dsimp only [optZ]
    by_cases ha : |r| ≤ 2 * Real.sqrt (μ * d)
    · have heq : |r| = 2 * Real.sqrt (μ * d) := le_antisymm ha h1
      rw [ite_eq_left ha, heq]
      calc (0 : ℝ) = (2 * d - 2 * d) / (1 - 2 * d) := by simp
        _ = (Real.sqrt (d / μ) * (2 * Real.sqrt (μ * d)) - 2 * d) / (1 - 2 * d) := by
            congr 1
            calc (2 * d - 2 * d : ℝ)
                = 2 * (Real.sqrt (d / μ) * Real.sqrt (μ * d)) - 2 * d := by rw [hmul1]
              _ = Real.sqrt (d / μ) * (2 * Real.sqrt (μ * d)) - 2 * d := by ring
    · by_cases hb : Real.sqrt (μ / d) ≤ |r|
      · have heq : |r| = Real.sqrt (μ / d) := le_antisymm h2 hb
        rw [ite_eq_right ha, ite_eq_left hb, heq, hmul2]
        field_simp [h1d.ne']
      · rw [ite_eq_right ha, ite_eq_right hb]
  rw [hmid, hlin, abs_mul, abs_of_nonneg (by positivity)]

/-- Explicit Section 4.4 counterexample: for `μ = 1` and `d = 1/4`, both residuals `r₁ = 13/10`
and `r₂ = 9/5` lie strictly inside `(2√(μd), √(μ/d)) = (1, 2)`, and `r₁` is strictly closer to
`r₀ = mostFractionalThreshold μ d` (equivalently `optZ r₁ μ d` is strictly closer to `1/2`),
whereas `phiBar μ d r₂` is strictly closer to `φ₀ = mostFractionalPhiVal μ d`. Thus
`arg min_i |φ̄(r_i) - φ₀|` is not equivalent to `arg min_i ||r_i| - r₀|` or
`arg min_i |z*(r_i) - 1/2|`. -/
theorem section4_4_argmin_counterexample :
    let μ : ℝ := 1
    let d : ℝ := 1 / 4
    let r₁ : ℝ := 13 / 10
    let r₂ : ℝ := 9 / 5
    2 * Real.sqrt (μ * d) < r₁ ∧ r₁ < Real.sqrt (μ / d) ∧
    2 * Real.sqrt (μ * d) < r₂ ∧ r₂ < Real.sqrt (μ / d) ∧
    |optZ r₁ μ d - 1 / 2| < |optZ r₂ μ d - 1 / 2| ∧
    |(|r₁| - mostFractionalThreshold μ d)| < |(|r₂| - mostFractionalThreshold μ d)| ∧
    |phiBar μ d r₂ - mostFractionalPhiVal μ d| < |phiBar μ d r₁ - mostFractionalPhiVal μ d| := by
  intro μ d r₁ r₂
  have hsqrt1 : Real.sqrt (μ * d) = 1 / 2 := by
    dsimp [μ, d]
    rw [show (1 : ℝ) * (1 / 4) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt2 : Real.sqrt (μ / d) = 2 := by
    dsimp [μ, d]
    rw [show (1 : ℝ) / (1 / 4) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt3 : Real.sqrt (d / μ) = 1 / 2 := by
    dsimp [μ, d]
    rw [show (1 / 4 : ℝ) / 1 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr₁_abs : |r₁| = 13 / 10 := by norm_num [r₁]
  have hr₂_abs : |r₂| = 9 / 5 := by norm_num [r₂]
  have hopt1 : optZ r₁ μ d = 3 / 10 := by
    rw [optZ, ite_eq_right (by rw [hr₁_abs, hsqrt1]; norm_num [r₁]),
      ite_eq_right (by rw [hr₁_abs, hsqrt2]; norm_num [r₁]), hr₁_abs, hsqrt3]
    dsimp [d, r₁]; norm_num
  have hopt2 : optZ r₂ μ d = 4 / 5 := by
    rw [optZ, ite_eq_right (by rw [hr₂_abs, hsqrt1]; norm_num [r₂]),
      ite_eq_right (by rw [hr₂_abs, hsqrt2]; norm_num [r₂]), hr₂_abs, hsqrt3]
    dsimp [d, r₂]; norm_num
  have hphi1 : phiBar μ d r₁ = 151 / 200 := by
    rw [phiBar_def, ite_eq_right (by rw [hr₁_abs, hsqrt1]; norm_num [r₁]),
      ite_eq_left (by rw [hr₁_abs, hsqrt2]; norm_num [r₁]), hr₁_abs, hsqrt1]
    dsimp [d, μ, r₁]; norm_num
  have hphi2 : phiBar μ d r₂ = 98 / 100 := by
    rw [phiBar_def, ite_eq_right (by rw [hr₂_abs, hsqrt1]; norm_num [r₂]),
      ite_eq_left (by rw [hr₂_abs, hsqrt2]; norm_num [r₂]), hr₂_abs, hsqrt1]
    dsimp [d, μ, r₂]; norm_num
  have hr0 : mostFractionalThreshold μ d = 3 / 2 := by
    rw [mostFractionalThreshold_def, hsqrt2]; dsimp [d]; norm_num
  have hphi0 : mostFractionalPhiVal μ d = 7 / 8 := by
    rw [mostFractionalPhiVal_def]; dsimp [μ, d]; norm_num
  rw [hsqrt1, hsqrt2, hopt1, hopt2, hr₁_abs, hr₂_abs, hr0, hphi1, hphi2, hphi0]
  dsimp [r₁, r₂]
  norm_num

/-! ### Weighted ridge closed form and alternating minimization incumbent (`alg:incumbent`) -/

/-- Fixed-support ridge-regularized LTS objective
`F*(S; β) = (1/2) ∑_{i ∉ S} (y_i - ⟨x_i, β⟩)^2 + (λ/2) ‖β‖^2 + μ |S|`. -/
def fixedSupportLTSObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (S : Finset (Fin n)) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ Finset.univ \ S, (residual X y β i) ^ 2 +
    (lam / 2) * ‖β‖ ^ 2 + μ * (S.card : ℝ)

/-- Weighted ridge normal matrix `Xᵀ W X + λ I` with diagonal inlier weights `1_{i ∉ S}`. -/
def weightedRidgeMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (S : Finset (Fin n)) : Matrix (Fin p) (Fin p) ℝ :=
  Xᵀ * Matrix.diagonal (fun i ↦ if i ∈ S then (0 : ℝ) else 1) * X + lam • 1

theorem weightedRidgeMatrix_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (S : Finset (Fin n)) :
    weightedRidgeMatrix X lam S =
      Xᵀ * Matrix.diagonal (fun i ↦ if i ∈ S then (0 : ℝ) else 1) * X + lam • 1 := by rfl

/-- Weighted ridge right-hand side vector `Xᵀ W y` with diagonal inlier weights `1_{i ∉ S}`. -/
def weightedRidgeRhs {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (S : Finset (Fin n)) : Fin p → ℝ :=
  Xᵀ *ᵥ fun i ↦ if i ∈ S then 0 else y i

theorem weightedRidgeRhs_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (S : Finset (Fin n)) :
    weightedRidgeRhs X y S = Xᵀ *ᵥ fun i ↦ if i ∈ S then 0 else y i := by rfl

/-- Closed-form weighted ridge minimizer `β*(S) = (Xᵀ W X + λ I)⁻¹ Xᵀ W y`. -/
def weightedRidgeSol {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (S : Finset (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 ((weightedRidgeMatrix X lam S)⁻¹ *ᵥ weightedRidgeRhs X y S)

theorem isHermitian_weightedRidgeMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (S : Finset (Fin n)) : (weightedRidgeMatrix X lam S).IsHermitian := by
  dsimp only [weightedRidgeMatrix]
  have hD : (Matrix.diagonal (fun i : Fin n ↦ if i ∈ S then (0 : ℝ) else 1)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have h1 : (Xᵀ * Matrix.diagonal (fun i ↦ if i ∈ S then (0 : ℝ) else 1) * X).IsHermitian := by
    simpa using Matrix.isHermitian_conjTranspose_mul_mul X hD
  exact Matrix.IsHermitian.add h1 (Matrix.isHermitian_one.smul (IsSelfAdjoint.all lam))

theorem posDef_weightedRidgeMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (S : Finset (Fin n)) : (weightedRidgeMatrix X lam S).PosDef := by
  dsimp only [weightedRidgeMatrix]
  have hD_nn : ∀ i : Fin n, 0 ≤ (if i ∈ S then (0 : ℝ) else 1) := fun i ↦ by
    split_ifs <;> norm_num
  have hD : (Matrix.diagonal (fun i : Fin n ↦ if i ∈ S then (0 : ℝ) else 1)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    · simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have heq : x i * ((if i ∈ S then (0 : ℝ) else 1) * x i) =
          (if i ∈ S then (0 : ℝ) else 1) * (x i * x i) := by ring
      rw [heq]
      exact mul_nonneg (hD_nn i) (mul_self_nonneg _)
  have hX : (Xᵀ * Matrix.diagonal (fun i ↦ if i ∈ S then (0 : ℝ) else 1) * X).PosSemidef := by
    simpa using Matrix.PosSemidef.mul_mul_conjTranspose_same hD Xᵀ
  exact Matrix.PosDef.posSemidef_add hX (Matrix.PosDef.one.smul hlam)

theorem weightedRidgeMatrix_mulVec_sol {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (S : Finset (Fin n)) :
    weightedRidgeMatrix X lam S *ᵥ (weightedRidgeSol X y lam S).ofLp =
      weightedRidgeRhs X y S := by
  have hu : IsUnit (weightedRidgeMatrix X lam S) := (posDef_weightedRidgeMatrix X hlam S).isUnit
  let _ : Invertible (weightedRidgeMatrix X lam S) := hu.invertible
  dsimp only [weightedRidgeSol]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]

/-- Quadratic completing-the-square identity for `fixedSupportLTSObj`:
`F*(S; β) - F*(S; β*(S)) = (1/2) (β - β*(S))ᵀ (Xᵀ W X + λ I) (β - β*(S))`. -/
theorem fixedSupportLTSObj_sub_sol_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (μ : ℝ) (S : Finset (Fin n)) (β : EuclideanSpace ℝ (Fin p)) :
    fixedSupportLTSObj X y lam μ S β -
      fixedSupportLTSObj X y lam μ S (weightedRidgeSol X y lam S) =
      (1 / 2 : ℝ) * dotProduct (β.ofLp - (weightedRidgeSol X y lam S).ofLp)
        (weightedRidgeMatrix X lam S *ᵥ (β.ofLp - (weightedRidgeSol X y lam S).ofLp)) := by
  let βs := weightedRidgeSol X y lam S
  let wInd : Fin n → ℝ := fun i ↦ if i ∈ S then 0 else 1
  have hsum_quad : ∀ b : EuclideanSpace ℝ (Fin p),
      ∑ i ∈ Finset.univ \ S, (residual X y b i) ^ 2 =
        dotProduct (Matrix.diagonal wInd *ᵥ y) y -
          2 * dotProduct (weightedRidgeRhs X y S) b.ofLp +
          dotProduct b.ofLp
            ((Xᵀ * Matrix.diagonal wInd * X) *ᵥ b.ofLp) := fun b ↦ by
    have h1 : ∑ i ∈ Finset.univ \ S, (residual X y b i) ^ 2 =
        ∑ i : Fin n, wInd i * (y i - (X *ᵥ b.ofLp) i) ^ 2 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ S)]
      have hS0 : ∑ i ∈ S, wInd i * (y i - (X *ᵥ b.ofLp) i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [wInd, hi]
      have hSc : ∑ i ∈ Finset.univ \ S, wInd i * (y i - (X *ᵥ b.ofLp) i) ^ 2 =
          ∑ i ∈ Finset.univ \ S, (residual X y b i) ^ 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
        simp only [wInd, ite_eq_right hni, one_mul, residual_def, inner_rowVec_left]
        congr 2
      rw [hS0, add_zero, hSc]
    rw [h1]
    have hdot1 : dotProduct (Matrix.diagonal wInd *ᵥ y) y = ∑ i, wInd i * y i ^ 2 := by
      simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_assoc]
    have hdot2 : dotProduct (weightedRidgeRhs X y S) b.ofLp =
        ∑ i, wInd i * y i * (X *ᵥ b.ofLp) i := by
      dsimp only [weightedRidgeRhs]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, Matrix.mulVec, wInd]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    have hdot3 : dotProduct b.ofLp ((Xᵀ * Matrix.diagonal wInd * X) *ᵥ b.ofLp) =
        ∑ i, wInd i * ((X *ᵥ b.ofLp) i) ^ 2 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdot1, hdot2, hdot3, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm_dot : ∀ b : EuclideanSpace ℝ (Fin p), ‖b‖ ^ 2 = dotProduct b.ofLp b.ofLp := fun b ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hobj_id : ∀ b : EuclideanSpace ℝ (Fin p),
      fixedSupportLTSObj X y lam μ S b =
        (1 / 2 : ℝ) * dotProduct (Matrix.diagonal wInd *ᵥ y) y + μ * (S.card : ℝ) -
          dotProduct (weightedRidgeRhs X y S) b.ofLp +
          (1 / 2 : ℝ) * dotProduct b.ofLp (weightedRidgeMatrix X lam S *ᵥ b.ofLp) := fun b ↦ by
    dsimp only [fixedSupportLTSObj]
    rw [hsum_quad b, hnorm_dot b]
    have hmat : dotProduct b.ofLp (weightedRidgeMatrix X lam S *ᵥ b.ofLp) =
        dotProduct b.ofLp ((Xᵀ * Matrix.diagonal wInd * X) *ᵥ b.ofLp) +
          lam * dotProduct b.ofLp b.ofLp := by
      dsimp only [weightedRidgeMatrix, wInd]
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
        Matrix.one_mulVec, smul_eq_mul]
    rw [hmat]; ring
  have hsol := weightedRidgeMatrix_mulVec_sol X y hlam S
  have hsymm : ∀ u v : Fin p → ℝ,
      dotProduct u (weightedRidgeMatrix X lam S *ᵥ v) =
        dotProduct v (weightedRidgeMatrix X lam S *ᵥ u) := fun u v ↦ by
    have hH := isHermitian_weightedRidgeMatrix X lam S
    have hT : (weightedRidgeMatrix X lam S)ᵀ = weightedRidgeMatrix X lam S := by
      simpa using hH.eq
    have hdotT : ∀ A : Matrix (Fin p) (Fin p) ℝ,
        dotProduct u (A *ᵥ v) = dotProduct (Aᵀ *ᵥ u) v := fun A ↦ by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    calc dotProduct u (weightedRidgeMatrix X lam S *ᵥ v)
        = dotProduct ((weightedRidgeMatrix X lam S)ᵀ *ᵥ u) v := hdotT _
      _ = dotProduct (weightedRidgeMatrix X lam S *ᵥ u) v := by rw [hT]
      _ = dotProduct v (weightedRidgeMatrix X lam S *ᵥ u) := dotProduct_comm _ _
  have hsub1 : dotProduct (β.ofLp - βs.ofLp) (weightedRidgeMatrix X lam S *ᵥ (β.ofLp - βs.ofLp)) =
      dotProduct β.ofLp (weightedRidgeMatrix X lam S *ᵥ β.ofLp) -
        2 * dotProduct (weightedRidgeRhs X y S) β.ofLp +
        2 * dotProduct (weightedRidgeRhs X y S) βs.ofLp -
        dotProduct βs.ofLp (weightedRidgeMatrix X lam S *ᵥ βs.ofLp) := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
    have h1' : dotProduct β.ofLp (weightedRidgeMatrix X lam S *ᵥ βs.ofLp) =
        dotProduct (weightedRidgeRhs X y S) β.ofLp := by
      rw [hsol, dotProduct_comm]
    have h2' : dotProduct βs.ofLp (weightedRidgeMatrix X lam S *ᵥ β.ofLp) =
        dotProduct (weightedRidgeRhs X y S) β.ofLp := by
      rw [hsymm, h1']
    have h3' : dotProduct βs.ofLp (weightedRidgeMatrix X lam S *ᵥ βs.ofLp) =
        dotProduct (weightedRidgeRhs X y S) βs.ofLp := by
      rw [hsol, dotProduct_comm]
    linarith [h1', h2', h3']
  rw [hobj_id β, hobj_id βs, hsub1]
  ring

/-- Global uniqueness and optimality of `weightedRidgeSol`: for `lam > 0`,
`weightedRidgeSol X y lam S` minimizes `fixedSupportLTSObj X y lam μ S` globally, with strict
inequality whenever `β ≠ weightedRidgeSol X y lam S`. -/
theorem isMin_fixedSupportLTSObj_weightedRidgeSol {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (μ : ℝ) (S : Finset (Fin n)) :
    (∀ β, fixedSupportLTSObj X y lam μ S (weightedRidgeSol X y lam S) ≤
        fixedSupportLTSObj X y lam μ S β) ∧
      (∀ β, β ≠ weightedRidgeSol X y lam S →
        fixedSupportLTSObj X y lam μ S (weightedRidgeSol X y lam S) <
          fixedSupportLTSObj X y lam μ S β) := by
  have hpd := posDef_weightedRidgeMatrix X hlam S
  refine ⟨fun β ↦ ?_, fun β hne ↦ ?_⟩
  · have hnn := hpd.posSemidef.dotProduct_mulVec_nonneg (β.ofLp - (weightedRidgeSol X y lam S).ofLp)
    rw [star_trivial] at hnn
    linarith [fixedSupportLTSObj_sub_sol_eq X y hlam μ S β]
  · have hne' : β.ofLp - (weightedRidgeSol X y lam S).ofLp ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hne (WithLp.ofLp_injective 2 h))
    have hpos := hpd.dotProduct_mulVec_pos hne'
    rw [star_trivial] at hpos
    linarith [fixedSupportLTSObj_sub_sol_eq X y hlam μ S β]

/-- Strict threshold outlier support `S(β) = {i : (1/2) (y_i - ⟨x_i, β⟩)² > μ}` for fixed `β`. -/
def altMinSupport {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ μ < (1 / 2 : ℝ) * (residual X y β i) ^ 2

@[simp]
theorem mem_altMinSupport_iff {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (μ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    i ∈ altMinSupport X y μ β ↔ μ < (1 / 2 : ℝ) * (residual X y β i) ^ 2 := by
  classical
  simp [altMinSupport]

theorem cappedLTSObj_le_fixedSupportLTSObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam μ : ℝ) (S : Finset (Fin n)) (β : EuclideanSpace ℝ (Fin p)) :
    cappedLTSObj X y lam μ β ≤ fixedSupportLTSObj X y lam μ S β := by
  rw [cappedLTSObj_def]
  simp_rw [cappedLoss_def]
  dsimp only [fixedSupportLTSObj]
  have hsplit : ∑ i : Fin n, min ((1 / 2 : ℝ) * (residual X y β i) ^ 2) μ =
      ∑ i ∈ S, min ((1 / 2 : ℝ) * (residual X y β i) ^ 2) μ +
        ∑ i ∈ Finset.univ \ S, min ((1 / 2 : ℝ) * (residual X y β i) ^ 2) μ := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  have h1 : ∑ i ∈ S, min ((1 / 2 : ℝ) * (residual X y β i) ^ 2) μ ≤ μ * (S.card : ℝ) := by
    calc ∑ i ∈ S, min ((1 / 2 : ℝ) * (residual X y β i) ^ 2) μ
        ≤ ∑ _i ∈ S, μ := Finset.sum_le_sum fun i _ ↦ min_le_right _ _
      _ = μ * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : ∑ i ∈ Finset.univ \ S, min ((1 / 2 : ℝ) * (residual X y β i) ^ 2) μ ≤
      ∑ i ∈ Finset.univ \ S, (1 / 2 : ℝ) * (residual X y β i) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ min_le_left _ _
  rw [hsplit, Finset.mul_sum]
  linarith

theorem cappedLTSObj_eq_fixedSupportLTSObj_altMinSupport {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam μ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    cappedLTSObj X y lam μ β = fixedSupportLTSObj X y lam μ (altMinSupport X y μ β) β := by
  rw [cappedLTSObj_def]
  simp_rw [cappedLoss_def]
  dsimp only [fixedSupportLTSObj]
  have hsplit : ∑ i : Fin n, min ((1 / 2 : ℝ) * (residual X y β i) ^ 2) μ =
      ∑ i ∈ altMinSupport X y μ β, min ((1 / 2 : ℝ) * (residual X y β i) ^ 2) μ +
        ∑ i ∈ Finset.univ \ altMinSupport X y μ β,
          min ((1 / 2 : ℝ) * (residual X y β i) ^ 2) μ := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
  have h1 : ∑ i ∈ altMinSupport X y μ β, min ((1 / 2 : ℝ) * (residual X y β i) ^ 2) μ =
      μ * ((altMinSupport X y μ β).card : ℝ) := by
    have hcongr : ∑ i ∈ altMinSupport X y μ β, min ((1 / 2 : ℝ) * (residual X y β i) ^ 2) μ =
        ∑ _i ∈ altMinSupport X y μ β, μ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mem_altMinSupport_iff] at hi
      exact min_eq_right (le_of_lt hi)
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : ∑ i ∈ Finset.univ \ altMinSupport X y μ β,
        min ((1 / 2 : ℝ) * (residual X y β i) ^ 2) μ =
      ∑ i ∈ Finset.univ \ altMinSupport X y μ β, (1 / 2 : ℝ) * (residual X y β i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, mem_altMinSupport_iff, true_and, not_lt] at hi
    exact min_eq_left hi
  rw [hsplit, h1, h2, Finset.mul_sum]
  ring

/-- One iteration of alternating minimization: compute `β*(S)` and update the outlier support. -/
def altMinStep {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (S : Finset (Fin n)) : Finset (Fin n) :=
  altMinSupport X y μ (weightedRidgeSol X y lam S)

theorem altMinStep_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (S : Finset (Fin n)) :
    altMinStep X y lam μ S = altMinSupport X y μ (weightedRidgeSol X y lam S) := by rfl

/-- Sequence of outlier supports `S_k` generated by alternating minimization from `S₀ = ∅`. -/
def altMinSeq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ) :
    ℕ → Finset (Fin n)
  | 0 => ∅
  | k + 1 => altMinStep X y lam μ (altMinSeq X y lam μ k)

theorem altMinSeq_zero {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ) :
    altMinSeq X y lam μ 0 = ∅ := by rfl

theorem altMinSeq_succ {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam μ : ℝ)
    (k : ℕ) :
    altMinSeq X y lam μ (k + 1) = altMinStep X y lam μ (altMinSeq X y lam μ k) := by rfl

/-- Monotone descent of alternating minimization: for `lam > 0`, the support sequence `(S_k)`
satisfies `F*(S_{k+1}; β*(S_{k+1})) ≤ F*(S_k; β*(S_k))` at every step, with strict inequality
whenever `β*(S_{k+1}) ≠ β*(S_k)`. -/
theorem alg_incumbent_monotone {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (μ : ℝ) (k : ℕ) :
    let S := altMinSeq X y lam μ k
    let S' := altMinSeq X y lam μ (k + 1)
    let β := weightedRidgeSol X y lam S
    let β' := weightedRidgeSol X y lam S'
    fixedSupportLTSObj X y lam μ S' β' ≤ fixedSupportLTSObj X y lam μ S β ∧
      (β' ≠ β →
        fixedSupportLTSObj X y lam μ S' β' < fixedSupportLTSObj X y lam μ S β) := by
  intro S S' β β'
  have hS' : S' = altMinSupport X y μ β := rfl
  have h1 : fixedSupportLTSObj X y lam μ S' β = cappedLTSObj X y lam μ β := by
    rw [hS', ← cappedLTSObj_eq_fixedSupportLTSObj_altMinSupport]
  have h2 : cappedLTSObj X y lam μ β ≤ fixedSupportLTSObj X y lam μ S β :=
    cappedLTSObj_le_fixedSupportLTSObj X y lam μ S β
  have hmin := isMin_fixedSupportLTSObj_weightedRidgeSol X y hlam μ S'
  refine ⟨(hmin.1 β).trans (by linarith), fun hne ↦ ?_⟩
  have hlt := hmin.2 β hne.symm
  linarith

/-- Finite-step stabilization of alternating minimization: for `lam > 0`, the support sequence
stabilizes in at most `2^n + 1` steps:
`∃ k ≤ 2^n + 1, ∀ m ≥ k, altMinSeq X y lam μ m = altMinSeq X y lam μ k`. -/
theorem alg_incumbent_terminates {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (μ : ℝ) :
    ∃ k ≤ 2 ^ n + 1, ∀ m ≥ k, altMinSeq X y lam μ m = altMinSeq X y lam μ k := by
  have hmono : ∀ a b, a ≤ b →
      fixedSupportLTSObj X y lam μ (altMinSeq X y lam μ b)
          (weightedRidgeSol X y lam (altMinSeq X y lam μ b)) ≤
        fixedSupportLTSObj X y lam μ (altMinSeq X y lam μ a)
          (weightedRidgeSol X y lam (altMinSeq X y lam μ a)) := by
    intro a b hab
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (alg_incumbent_monotone X y hlam μ b).1.trans (ih (Nat.lt_succ_iff.mp hlt))
  have hcard : Fintype.card (Finset (Fin n)) = 2 ^ n := by
    rw [Fintype.card_finset, Fintype.card_fin]
  have hlt_card : Fintype.card (Finset (Fin n)) < Fintype.card (Fin (2 ^ n + 1)) := by
    rw [hcard, Fintype.card_fin]; omega
  obtain ⟨a, b, hab_ne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (2 ^ n + 1) ↦ altMinSeq X y lam μ i.1)
      hlt_card
  wlog hlt : a.1 < b.1 with H
  · exact H X y hlam μ hmono hcard hlt_card b a hab_ne.symm heq.symm
      (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hab_ne (Fin.ext h).symm))
  have hobj_eq :
      fixedSupportLTSObj X y lam μ (altMinSeq X y lam μ (a.1 + 1))
          (weightedRidgeSol X y lam (altMinSeq X y lam μ (a.1 + 1))) =
        fixedSupportLTSObj X y lam μ (altMinSeq X y lam μ a.1)
          (weightedRidgeSol X y lam (altMinSeq X y lam μ a.1)) := by
    have hle1 := (alg_incumbent_monotone X y hlam μ a.1).1
    have hle2 := hmono (a.1 + 1) b.1 hlt
    have heq_obj : fixedSupportLTSObj X y lam μ (altMinSeq X y lam μ b.1)
          (weightedRidgeSol X y lam (altMinSeq X y lam μ b.1)) =
        fixedSupportLTSObj X y lam μ (altMinSeq X y lam μ a.1)
          (weightedRidgeSol X y lam (altMinSeq X y lam μ a.1)) := by rw [heq]
    linarith
  have hbeta_eq :
      weightedRidgeSol X y lam (altMinSeq X y lam μ (a.1 + 1)) =
        weightedRidgeSol X y lam (altMinSeq X y lam μ a.1) := by
    by_contra hne
    have hlt' := (alg_incumbent_monotone X y hlam μ a.1).2 hne
    linarith
  have hstep : altMinSeq X y lam μ (a.1 + 2) = altMinSeq X y lam μ (a.1 + 1) := by
    change altMinStep X y lam μ (altMinSeq X y lam μ (a.1 + 1)) =
      altMinStep X y lam μ (altMinSeq X y lam μ a.1)
    dsimp only [altMinStep]
    rw [hbeta_eq]
  refine ⟨a.1 + 1, by omega, fun m hm ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    have hm1 : a.1 + 1 + (d + 1) = (a.1 + 1 + d) + 1 := by omega
    rw [hm1]
    change altMinStep X y lam μ (altMinSeq X y lam μ (a.1 + 1 + d)) =
      altMinSeq X y lam μ (a.1 + 1)
    rw [ih (by omega)]
    exact hstep

attribute [nolint defsWithUnderscore] altMinSeq altMinStep altMinSupport fixedSupportLTSObj
  nodeBoxOfSets optZ weightedRidgeMatrix weightedRidgeRhs weightedRidgeSol

end Papers.arxiv_2604_11584

