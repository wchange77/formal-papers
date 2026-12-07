/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Cacciola, Antonio Frangioni, Masoud
   Asgharian, Alireza Ghaffari, Vahid Partovi Nia, "On the Convergence of Stochastic Gradient
   Descent in Low-precision Number Formats", arXiv:2301.01651 (v1),
   https://arxiv.org/abs/2301.01651. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01651.Defs
public import PaperLib.Optimization.FirstOrder.ConvexProjection

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Convergence Analysis and Step-Size Optimization (`arXiv:2301.01651v1`)

Formalization of the deterministic results in Section 4.1 and Supplementary Materials Section 1 of
*On the Convergence of Stochastic Gradient Descent in Low-precision Number Formats*
(`arXiv:2301.01651v1`) under standard Lean axioms.

## Main declarations

* `quadObj_le_sharp`, `quadObj_le_paper`: sharp and stated upper bounds for Lemma 7.1
  (`main.tex:734-748`).
* `exists_feasible_quadObj_eq_sharp`, `exists_feasible_quadObj_eq_sharp_euclidean`,
  `exists_feasible_quadObj_eq_paper_iff`, `exists_feasible_quadObj_eq_paper_of_le`: attainment in
  dimension `d ≥ 2` and characterization of `lemma1PaperBound`.
* `kiwiel_lemma6`: Kiwiel (2001) Lemma 6 (Lemma 7.2, `main.tex:759-764`).
* `det_step_norm_sq_sub_le`, `theorem1`: deterministic one-step descent and Theorem 4.1
  (`main.tex:399-410`).
* `gammaBound_not_mono_eta_witness`: non-monotonicity witness after Theorem 4.1 (`main.tex:412`).
* `gammaBound_min_mem_three_points`, `corollary1_sharp`, `corollary1_le_S`, `corollary1_R_zero`:
  repaired Corollary 1 (`main.tex:414-421`).
* `theorem2_sharp`, `theorem2_sharp_finset`: repaired Theorem 4.2 (`main.tex:440-447`,
  `1104-1118`).
* `fpSgdStep_theorem1`, `fpSgdStep_theorem2_sharp`: deterministic low-precision SGD convergence
  corollaries combining `fpSgdStep_eq_absError` and `norm_hadamardMul_le_of_coord_le` with
  `theorem1` and `theorem2_sharp`.

## Formalization Notes

* Corollary 3 (`main.tex:749-757`): `lemma1PaperBound` is attained iff
  `η * (R ^ 2 - 1) ≤ lemma1SharpBound η R C B` (e.g., `B ≤ η`), failing when `B > η` makes the
  second branch larger (`exists_feasible_quadObj_eq_paper_iff`).
* Corollary 1 (`main.tex:414-421`, `1082-1093`): the minimizing step size on the right
  branch is `stepSize2Sharp` (`√(S (2c - S) / (1 - R²))`) rather than `stepSize2Paper`.
* Theorem 4.2 (`main.tex:440-447`, `1104-1118`): the finite-iteration term is
  `c₀ ^ 2 / (2 * η * K)` rather than `c₀ / (2 * η * K)` (`theorem2_sharp`).
-/

public section

open Filter PaperLib
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2301_01651

/-! ### Auxiliary quadratic program of Lemma 1 and attainment -/

section Lemma1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma quadObj_eq_expanded (η : ℝ) {g : H} (hg : ‖g‖ = 1) (w r : H) :
    quadObj η g w r =
      η * (1 + ‖r‖ ^ 2) + 2 * ⟪η • g - w, r⟫_ℝ - 2 * ⟪g, w⟫_ℝ := by
  rw [quadObj_def, norm_add_sq_real, hg, one_pow, inner_add_right, inner_sub_left,
    real_inner_smul_left, real_inner_comm w g]
  ring

private lemma norm_smul_sub_sq_eq (η : ℝ) {g : H} (hg : ‖g‖ = 1) (w : H) :
    ‖η • g - w‖ ^ 2 = η ^ 2 + ‖w‖ ^ 2 - 2 * η * ⟪g, w⟫_ℝ := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hg, one_pow, mul_one,
    real_inner_smul_left]
  ring

/-- Sharp upper bound for the auxiliary quadratic optimization problem of Lemma 7.1
(`main.tex:734-748`). -/
theorem quadObj_le_sharp {η R C B : ℝ} {g w r : H} (hη : 0 ≤ η) (hR : 0 ≤ R)
    (hg : ‖g‖ = 1) (hfeas : IsQuadObjFeasible g R C B w r) :
    quadObj η g w r ≤ lemma1SharpBound η R C B := by
  rcases isQuadObjFeasible_iff.mp hfeas with ⟨hBw, hr_sq, hw_sq⟩
  have hr_le : ‖r‖ ≤ R := by nlinarith [norm_nonneg r, hR, hr_sq]
  have hdiff_sq : ‖η • g - w‖ ^ 2 ≤ η ^ 2 + C ^ 2 - 2 * η * B := by
    rw [norm_smul_sub_sq_eq η hg w]
    linarith [mul_le_mul_of_nonneg_left hBw hη]
  have hdiff_le : ‖η • g - w‖ ≤ Real.sqrt (η ^ 2 + C ^ 2 - 2 * η * B) := by
    rw [← Real.sqrt_sq (norm_nonneg (η • g - w))]
    exact Real.sqrt_le_sqrt hdiff_sq
  have hcs : ⟪η • g - w, r⟫_ℝ ≤ R * Real.sqrt (η ^ 2 + C ^ 2 - 2 * η * B) := by
    calc ⟪η • g - w, r⟫_ℝ ≤ ‖η • g - w‖ * ‖r‖ := real_inner_le_norm _ _
      _ ≤ Real.sqrt (η ^ 2 + C ^ 2 - 2 * η * B) * R :=
        mul_le_mul hdiff_le hr_le (norm_nonneg r) (Real.sqrt_nonneg _)
      _ = R * Real.sqrt (η ^ 2 + C ^ 2 - 2 * η * B) := mul_comm _ _
  have hterm1 : η * (1 + ‖r‖ ^ 2) ≤ η * (1 + R ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl hr_sq) hη
  rw [quadObj_eq_expanded η hg w r, lemma1SharpBound_def]
  linarith

/-- Stated upper bound for Lemma 7.1 (`main.tex:746`). -/
theorem quadObj_le_paper {η R C B : ℝ} {g w r : H} (hη : 0 ≤ η) (hR : 0 ≤ R)
    (hg : ‖g‖ = 1) (hfeas : IsQuadObjFeasible g R C B w r) :
    quadObj η g w r ≤ lemma1PaperBound η R C B := by
  rw [lemma1PaperBound_def]
  exact (quadObj_le_sharp hη hR hg hfeas).trans (le_max_left _ _)

private lemma exists_unit_orthogonal_of_two_le_finrank (hdim : 2 ≤ Module.finrank ℝ H)
    {g : H} (hg : ‖g‖ = 1) : ∃ e : H, ‖e‖ = 1 ∧ ⟪g, e⟫_ℝ = 0 := by
  have : FiniteDimensional ℝ H := Module.finite_of_finrank_pos (by omega)
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hg
  have hspan : Module.finrank ℝ (ℝ ∙ g) = 1 := finrank_span_singleton hg0
  have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ g)
  have hortho_pos : 0 < Module.finrank ℝ (ℝ ∙ g)ᗮ := by omega
  obtain ⟨v, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hortho_pos
  have hv_ne : (v : H) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  refine ⟨(‖(v : H)‖⁻¹) • (v : H), ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hv_ne).ne']
  · rw [real_inner_smul_right, (Submodule.mem_orthogonal_singleton_iff_inner_right).mp v.2,
      mul_zero]

/-- Sharp attainment of Lemma 7.1 in any real inner product space of dimension at least `2`
(Corollary 3, `main.tex:749-757`, repaired to `lemma1SharpBound`). -/
theorem exists_feasible_quadObj_eq_sharp (hdim : 2 ≤ Module.finrank ℝ H)
    {η R C B : ℝ} {g : H} (hg : ‖g‖ = 1) (hR : 0 ≤ R) (hB : 0 ≤ B) (hBC : B ≤ C) :
    ∃ w r : H, IsQuadObjFeasible g R C B w r ∧
      quadObj η g w r = lemma1SharpBound η R C B := by
  obtain ⟨e, he, hge⟩ := exists_unit_orthogonal_of_two_le_finrank hdim hg
  have hCB : 0 ≤ C ^ 2 - B ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hBC) (add_nonneg (hB.trans hBC) hB)]
  let w : H := B • g + Real.sqrt (C ^ 2 - B ^ 2) • e
  have hgw : ⟪g, w⟫_ℝ = B := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hg, one_pow, hge]
    ring
  have hw_sq : ‖w‖ ^ 2 = C ^ 2 := by
    have hortho : ⟪B • g, Real.sqrt (C ^ 2 - B ^ 2) • e⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, hge, mul_zero, mul_zero]
    rw [norm_add_sq_real, hortho, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, hg, he, one_pow, mul_one, mul_one, Real.sq_sqrt hCB]
    ring
  let v : H := η • g - w
  have hv_sq : ‖v‖ ^ 2 = η ^ 2 + C ^ 2 - 2 * η * B := by
    rw [norm_smul_sub_sq_eq η hg w, hw_sq, hgw]
  by_cases hv0 : v = 0
  · refine ⟨w, R • g, isQuadObjFeasible_iff.mpr ⟨hgw.ge, ?_, hw_sq.le⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hR, hg, mul_one]
    · have hrad : η ^ 2 + C ^ 2 - 2 * η * B = 0 := by
        rw [← hv_sq, hv0, norm_zero, zero_pow two_ne_zero]
      rw [quadObj_eq_expanded η hg w (R • g), lemma1SharpBound_def, norm_smul,
        Real.norm_of_nonneg hR, hg, mul_one, hrad, Real.sqrt_zero, mul_zero, hgw]
      change η * (1 + R ^ 2) + 2 * ⟪v, R • g⟫_ℝ - 2 * B = η * (1 + R ^ 2) + 0 - 2 * B
      rw [hv0, inner_zero_left]
      ring
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let r : H := (R / ‖v‖) • v
    have hr_norm : ‖r‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hvn.le), div_mul_cancel₀ _ hvn.ne']
    have hv_sqrt : ‖v‖ = Real.sqrt (η ^ 2 + C ^ 2 - 2 * η * B) := by
      rw [← hv_sq, Real.sqrt_sq (norm_nonneg v)]
    refine ⟨w, r, isQuadObjFeasible_iff.mpr ⟨hgw.ge, by rw [hr_norm], hw_sq.le⟩, ?_⟩
    rw [quadObj_eq_expanded η hg w r, lemma1SharpBound_def, hr_norm, hgw]
    have hvr : ⟪v, r⟫_ℝ = R * Real.sqrt (η ^ 2 + C ^ 2 - 2 * η * B) := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ← hv_sqrt]
      field_simp [hvn.ne']
    change η * (1 + R ^ 2) + 2 * ⟪v, r⟫_ℝ - 2 * B =
      η * (1 + R ^ 2) + 2 * R * Real.sqrt (η ^ 2 + C ^ 2 - 2 * η * B) - 2 * B
    rw [hvr]
    ring

/-- Euclidean-space specialization of `exists_feasible_quadObj_eq_sharp` for `d ≥ 2`. -/
theorem exists_feasible_quadObj_eq_sharp_euclidean {d : ℕ} (hd : 2 ≤ d)
    {η R C B : ℝ} {g : EuclideanSpace ℝ (Fin d)} (hg : ‖g‖ = 1)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hBC : B ≤ C) :
    ∃ w r : EuclideanSpace ℝ (Fin d),
      IsQuadObjFeasible g R C B w r ∧ quadObj η g w r = lemma1SharpBound η R C B :=
  exists_feasible_quadObj_eq_sharp (by simpa [finrank_euclideanSpace_fin] using hd) hg hR hB hBC

/-- Exact characterization of when `lemma1PaperBound` is attained in dimension `d ≥ 2`:
attainment holds iff `η * (R ^ 2 - 1) ≤ lemma1SharpBound η R C B`. -/
theorem exists_feasible_quadObj_eq_paper_iff (hdim : 2 ≤ Module.finrank ℝ H)
    {η R C B : ℝ} {g : H} (hg : ‖g‖ = 1) (hη : 0 ≤ η) (hR : 0 ≤ R)
    (hB : 0 ≤ B) (hBC : B ≤ C) :
    (∃ w r : H, IsQuadObjFeasible g R C B w r ∧
      quadObj η g w r = lemma1PaperBound η R C B) ↔
      η * (R ^ 2 - 1) ≤ lemma1SharpBound η R C B := by
  constructor
  · rintro ⟨w, r, hfeas, heq⟩
    have hle := quadObj_le_sharp hη hR hg hfeas
    rw [heq, lemma1PaperBound_def] at hle
    exact (le_max_right _ _).trans hle
  · intro hbranch
    obtain ⟨w, r, hfeas, heq⟩ := exists_feasible_quadObj_eq_sharp hdim hg hR hB hBC
    refine ⟨w, r, hfeas, ?_⟩
    rw [lemma1PaperBound_def, max_eq_left hbranch, heq]

/-- Whenever `B ≤ η`, `lemma1PaperBound` is attained in dimension `d ≥ 2`. -/
theorem exists_feasible_quadObj_eq_paper_of_le (hdim : 2 ≤ Module.finrank ℝ H)
    {η R C B : ℝ} {g : H} (hg : ‖g‖ = 1) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hBC : B ≤ C) (hBη : B ≤ η) :
    ∃ w r : H, IsQuadObjFeasible g R C B w r ∧
      quadObj η g w r = lemma1PaperBound η R C B := by
  refine (exists_feasible_quadObj_eq_paper_iff hdim hg (hB.trans hBη) hR hB hBC).mpr ?_
  rw [lemma1SharpBound_def]
  have hsqrt : 0 ≤ 2 * R * Real.sqrt (η ^ 2 + C ^ 2 - 2 * η * B) :=
    mul_nonneg (mul_nonneg (by norm_num) hR) (Real.sqrt_nonneg _)
  linarith

end Lemma1

/-! ### Kiwiel (2001) Lemma 6 and one-step deterministic descent -/

section DeterministicDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Kiwiel (2001), Lemma 6** (Lemma 7.2, `main.tex:759-764`): if `closedBall w^* M`
(`0 ≤ M`) lies in `{w' | f w' < f w}` and `g ∈ Optimization.quasiSubdiff f w` is nonzero, then
`M ≤ ⟪w - w^*, ‖g‖⁻¹ • g⟫_ℝ`. -/
theorem kiwiel_lemma6 {f : H → ℝ} {w wStar g : H} {M : ℝ} (hM : 0 ≤ M)
    (hsub : Metric.closedBall wStar M ⊆ {w' : H | f w' < f w})
    (hg : g ∈ Optimization.quasiSubdiff f w) (hg0 : g ≠ 0) :
    M ≤ ⟪w - wStar, (‖g‖⁻¹) • g⟫_ℝ :=
  Optimization.inner_sub_div_norm_ge_of_closedBall_subset_sublevel hM hsub hg hg0

private lemma gammaBound_sub_left_sq_ge {R' η c γ : ℝ}
    (hR' : 0 ≤ R') (hc : 0 ≤ c) (hright : (η / 2) * (1 - R' ^ 2) + c * R' ≤ γ) :
    R' ^ 2 * (η ^ 2 + c ^ 2 - 2 * η * γ) ≤ (γ - (η / 2) * (1 + R' ^ 2)) ^ 2 := by
  let u : ℝ := γ - ((η / 2) * (1 - R' ^ 2) + c * R')
  have hu : 0 ≤ u := sub_nonneg.mpr hright
  have hid : (γ - (η / 2) * (1 + R' ^ 2)) ^ 2 - R' ^ 2 * (η ^ 2 + c ^ 2 - 2 * η * γ) =
      u ^ 2 + 2 * c * R' * u := by
    simp only [u]
    ring
  have hnonneg : 0 ≤ u ^ 2 + 2 * c * R' * u :=
    add_nonneg (sq_nonneg u) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc) hR') hu)
  linarith

/-- Core one-step Euclidean Lyapunov descent lemma: whenever `‖w - w^*‖ ≤ c` and
`sInf (f '' Ω) + L * (gammaBound R S η c + δ) ^ p < f w` (`δ ≥ 0`), one unprojected perturbed
normalized quasi-subgradient step decreases `‖w - w^*‖ ^ 2` by at least `2 * η * δ`. -/
theorem det_step_norm_sq_sub_le {f : H → ℝ} {Ω : Set H} {p L η R S c δ : ℝ}
    {w wStar g r s : H} (hη : 0 < η) (hR : 0 ≤ R) (hS : 0 ≤ S) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hf : Optimization.HasHolderGrowth f Ω p L)
    (hwStar : wStar ∈ Optimization.argminOn Ω f) (hw : ‖w - wStar‖ ≤ c)
    (hfw : sInf (f '' Ω) + L * (gammaBound R S η c + δ) ^ p < f w)
    (hg : g ∈ Optimization.quasiSubdiff f w) (hg0 : g ≠ 0)
    (hr : ‖r‖ ≤ R) (hs : ‖s‖ ≤ S) :
    ‖(w - η • ((‖g‖⁻¹) • g + r) + s) - wStar‖ ^ 2 ≤ ‖w - wStar‖ ^ 2 - 2 * η * δ := by
  let γ : ℝ := gammaBound R S η c
  let B : ℝ := γ + δ
  let R' : ℝ := R + S / η
  let g₀ : H := (‖g‖⁻¹) • g
  let r' : H := r - (η⁻¹) • s
  have hB_nonneg : 0 ≤ B := add_nonneg (gammaBound_nonneg hη.le) hδ
  have hR'_nonneg : 0 ≤ R' := add_nonneg hR (div_nonneg hS hη.le)
  have hg₀_norm : ‖g₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hg0).ne']
  have hr'_norm : ‖r'‖ ≤ R' := by
    calc ‖r'‖ ≤ ‖r‖ + ‖(η⁻¹) • s‖ := norm_sub_le r ((η⁻¹) • s)
      _ = ‖r‖ + η⁻¹ * ‖s‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]
      _ ≤ R + η⁻¹ * S := add_le_add hr (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hη.le))
      _ = R' := by simp only [R', inv_mul_eq_div]
  have hkiw : B ≤ ⟪g₀, w - wStar⟫_ℝ := by
    rw [real_inner_comm]
    exact kiwiel_lemma6 hB_nonneg (hf.closedBall_subset_strictSublevel hwStar hfw) hg hg0
  have hfeas : IsQuadObjFeasible g₀ R' c B (w - wStar) r' :=
    isQuadObjFeasible_iff.mpr ⟨hkiw, by nlinarith [norm_nonneg r', hr'_norm],
      by nlinarith [norm_nonneg (w - wStar), hw, hc]⟩
  have hrew : (w - η • (g₀ + r) + s) - wStar = (w - wStar) - η • (g₀ + r') := by
    simp only [r', smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hη.ne', one_smul]
    abel
  have hquad := quadObj_le_sharp hη.le hR'_nonneg hg₀_norm hfeas
  have hdiff_nonneg : 0 ≤ η ^ 2 + c ^ 2 - 2 * η * B := by
    have hsq : ‖η • g₀ - (w - wStar)‖ ^ 2 ≤ η ^ 2 + c ^ 2 - 2 * η * B := by
      rw [norm_smul_sub_sq_eq η hg₀_norm (w - wStar)]
      have hw_sq : ‖w - wStar‖ ^ 2 ≤ c ^ 2 := by nlinarith [norm_nonneg (w - wStar), hw, hc]
      linarith [mul_le_mul_of_nonneg_left hkiw hη.le]
    exact (sq_nonneg _).trans hsq
  have hsq_le : R' ^ 2 * (η ^ 2 + c ^ 2 - 2 * η * B) ≤ (γ - (η / 2) * (1 + R' ^ 2)) ^ 2 := by
    have hstep1 : η ^ 2 + c ^ 2 - 2 * η * B ≤ η ^ 2 + c ^ 2 - 2 * η * γ := by
      have hηδ : 0 ≤ 2 * η * δ := mul_nonneg (mul_nonneg zero_le_two hη.le) hδ
      change η ^ 2 + c ^ 2 - 2 * η * (γ + δ) ≤ η ^ 2 + c ^ 2 - 2 * η * γ
      linarith
    exact (mul_le_mul_of_nonneg_left hstep1 (sq_nonneg R')).trans
      (gammaBound_sub_left_sq_ge hR'_nonneg hc (gammaBound_ge_right R S η c))
  have hsqrt_le : R' * Real.sqrt (η ^ 2 + c ^ 2 - 2 * η * B) ≤
      γ - (η / 2) * (1 + R' ^ 2) := by
    have hA : 0 ≤ γ - (η / 2) * (1 + R' ^ 2) := sub_nonneg.mpr (gammaBound_ge_left R S η c)
    rw [← Real.sqrt_sq (mul_nonneg hR'_nonneg (Real.sqrt_nonneg _)), ← Real.sqrt_sq hA]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt hdiff_nonneg]
    exact hsq_le
  have hquad_le : quadObj η g₀ (w - wStar) r' ≤ - (2 * δ) := by
    rw [lemma1SharpBound_def] at hquad
    change quadObj η g₀ (w - wStar) r' ≤
      η * (1 + R' ^ 2) + 2 * R' * Real.sqrt (η ^ 2 + c ^ 2 - 2 * η * B) - 2 * (γ + δ) at hquad
    linarith
  rw [hrew, norm_sub_smul_sq_eq_add_quadObj]
  linarith [mul_le_mul_of_nonneg_left hquad_le hη.le]

end DeterministicDescent

/-! ### Theorem 4.1: asymptotic convergence in frequent, `EReal`, and real `liminf` forms -/

section Theorem1

/-- **Theorem 4.1** (`main.tex:399-410`): projected perturbed normalized
quasi-subgradient descent visits values arbitrarily close to
`sInf (f '' Ω) + L * (gammaBound R S η c) ^ p` infinitely often, and satisfies the corresponding
`EReal` and bounded real `liminf` bounds (`c := Metric.diam Ω`). -/
theorem theorem1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Set H} (hΩne : Ω.Nonempty) (hΩcmp : IsCompact Ω) (hΩconv : Convex ℝ Ω)
    {f : H → ℝ} {p L η R S : ℝ}
    (hf : Optimization.HasHolderGrowth f Ω p L)
    (hη : 0 < η) (hS : 0 ≤ S)
    {w g r s : ℕ → H}
    (hw : ∀ k : ℕ, w (k + 1) =
      Optimization.convexProj Ω (w k - η • ((‖g k‖⁻¹) • g k + r k) + s k))
    (hg : ∀ k : ℕ, g k ∈ Optimization.quasiSubdiff f (w k))
    (hg0 : ∀ k : ℕ, g k ≠ 0) (hr : ∀ k : ℕ, ‖r k‖ ≤ R) (hs : ∀ k : ℕ, ‖s k‖ ≤ S) :
    let c := Metric.diam Ω
    (∀ ε > 0, ∃ᶠ k in Filter.atTop,
      f (w k) < sInf (f '' Ω) + L * (gammaBound R S η c) ^ p + ε) ∧
    Filter.liminf (fun k ↦ (f (w k) : EReal)) Filter.atTop ≤
      ((sInf (f '' Ω) + L * (gammaBound R S η c) ^ p : ℝ) : EReal) ∧
    Filter.liminf (fun k ↦ f (w k)) Filter.atTop ≤
      sInf (f '' Ω) + L * (gammaBound R S η c) ^ p ∧
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun k ↦ f (w k)) ∧
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun k ↦ f (w k)) := by
  let c : ℝ := Metric.diam Ω
  let γ : ℝ := gammaBound R S η c
  let B : ℝ := sInf (f '' Ω) + L * γ ^ p
  obtain ⟨wStar, hwStar⟩ := hf.nonempty_argminOn
  have hwStar_mem : wStar ∈ Ω := hwStar.1
  have hΩcl : IsClosed Ω := hΩcmp.isClosed
  have hΩbdd : Bornology.IsBounded Ω := hΩcmp.isBounded
  have hw_mem : ∀ k : ℕ, w (k + 1) ∈ Ω := fun k ↦ by
    rw [hw k]
    exact Optimization.convexProj_mem hΩne hΩcl hΩconv _
  have hfreq : ∀ ε > 0, ∃ᶠ k in Filter.atTop, f (w k) < B + ε := by
    intro ε hε
    by_cases hcγ : c ≤ γ
    · rw [Filter.frequently_atTop]
      intro N
      refine ⟨N + 1, Nat.le_succ N, ?_⟩
      have hdist : dist (w (N + 1)) wStar ≤ c :=
        Metric.dist_le_diam_of_mem hΩbdd (hw_mem N) hwStar_mem
      have hpow : (dist (w (N + 1)) wStar) ^ p ≤ γ ^ p :=
        Real.rpow_le_rpow dist_nonneg (hdist.trans hcγ) hf.pos_exp.le
      have hsub := (hf.sub_sInf_le_dist hwStar).trans
        (mul_le_mul_of_nonneg_left hpow hf.pos_const.le)
      linarith
    · push Not at hcγ
      have hR_nonneg : 0 ≤ R := (norm_nonneg (r 0)).trans (hr 0)
      have hc_nonneg : 0 ≤ c := Metric.diam_nonneg
      have hγ_nonneg : 0 ≤ γ := gammaBound_nonneg hη.le
      let M : ℝ := (γ ^ p + ε / L) ^ (1 / p)
      have hM_gt : γ < M := by
        have hpow_M := Real.rpow_lt_rpow (Real.rpow_nonneg hγ_nonneg p)
          (lt_add_of_pos_right _ (div_pos hε hf.pos_const)) (one_div_pos.mpr hf.pos_exp)
        have hγ_eq : (γ ^ p) ^ (1 / p) = γ := by
          rw [← Real.rpow_mul hγ_nonneg, mul_one_div_cancel hf.pos_exp.ne', Real.rpow_one]
        rwa [hγ_eq] at hpow_M
      let δ : ℝ := (M - γ) / 2
      have hδ_pos : 0 < δ := by simp only [δ]; linarith
      have hγδ_lt_M : γ + δ < M := by simp only [δ]; linarith
      have hB_lt : sInf (f '' Ω) + L * (γ + δ) ^ p < B + ε := by
        have hpow_lt := Real.rpow_lt_rpow (add_nonneg hγ_nonneg hδ_pos.le) hγδ_lt_M hf.pos_exp
        have hM_pow : M ^ p = γ ^ p + ε / L := by
          have hbase : 0 ≤ γ ^ p + ε / L :=
            add_nonneg (Real.rpow_nonneg hγ_nonneg p) (div_nonneg hε.le hf.pos_const.le)
          rw [← Real.rpow_mul hbase, one_div_mul_cancel hf.pos_exp.ne', Real.rpow_one]
        have hL_lt : L * (γ + δ) ^ p < L * γ ^ p + ε := by
          calc L * (γ + δ) ^ p < L * M ^ p := mul_lt_mul_of_pos_left hpow_lt hf.pos_const
            _ = L * (γ ^ p + ε / L) := by rw [hM_pow]
            _ = L * γ ^ p + ε := by rw [mul_add, mul_div_cancel₀ _ hf.pos_const.ne']
        linarith
      by_contra hnot
      rw [Filter.not_frequently, Filter.eventually_atTop] at hnot
      obtain ⟨N, hN⟩ := hnot
      let k₀ : ℕ := max N 1
      have hstep : ∀ k : ℕ, k₀ ≤ k →
          ‖w (k + 1) - wStar‖ ^ 2 ≤ ‖w k - wStar‖ ^ 2 - 2 * η * δ := by
        intro k hk
        have hk_mem : w k ∈ Ω := by
          rcases k with _ | m
          · exact (Nat.not_succ_le_zero 0 ((le_max_right N 1).trans hk)).elim
          · exact hw_mem m
        have hwc : ‖w k - wStar‖ ≤ c := by
          simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hΩbdd hk_mem hwStar_mem
        have hfw : sInf (f '' Ω) + L * (γ + δ) ^ p < f (w k) :=
          hB_lt.trans_le (not_lt.mp (hN k ((le_max_left N 1).trans hk)))
        let u : H := w k - η • ((‖g k‖⁻¹) • g k + r k) + s k
        have hproj : ‖w (k + 1) - wStar‖ ^ 2 ≤ ‖u - wStar‖ ^ 2 := by
          rw [hw k]
          have hpyth := Optimization.norm_convexProj_sub_sq_add_norm_sq_le
            hΩne hΩcl hΩconv u hwStar_mem
          linarith [sq_nonneg ‖Optimization.convexProj Ω u - u‖]
        exact hproj.trans (det_step_norm_sq_sub_le hη hR_nonneg hS hc_nonneg hδ_pos.le
          hf hwStar hwc hfw (hg k) (hg0 k) (hr k) (hs k))
      have hiter : ∀ n : ℕ,
          ‖w (k₀ + n) - wStar‖ ^ 2 ≤ ‖w k₀ - wStar‖ ^ 2 - (n : ℝ) * (2 * η * δ) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hs1 := hstep (k₀ + n) (Nat.le_add_right k₀ n)
          rw [← Nat.add_assoc]
          push_cast
          linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (‖w k₀ - wStar‖ ^ 2 / (2 * η * δ))
      have h2ηδ : 0 < 2 * η * δ := by positivity
      exact (sq_nonneg _).not_gt ((hiter n).trans_lt (sub_lt_zero.mpr ((div_lt_iff₀ h2ηδ).mp hn)))
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun k ↦ f (w k)) := by
    refine ⟨sInf (f '' Ω), Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
    rcases k with _ | m
    · exact (Nat.not_succ_le_zero 0 hk).elim
    · exact Optimization.sInf_image_le_of_mem hf.nonempty_argminOn (hw_mem m)
  have hereal : Filter.liminf (fun k ↦ (f (w k) : EReal)) Filter.atTop ≤ (B : EReal) := by
    by_contra hgt
    push Not at hgt
    obtain ⟨y, hBy, hy_lim⟩ := EReal.exists_between_coe_real hgt
    have hfreq_y : ∃ᶠ k in Filter.atTop, (f (w k) : EReal) ≤ (y : EReal) :=
      (hfreq (y - B) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hBy))).mono fun _ hk ↦
        EReal.coe_le_coe_iff.mpr (by linarith)
    exact hy_lim.not_ge (Filter.liminf_le_of_frequently_le' hfreq_y)
  have hreal : Filter.liminf (fun k ↦ f (w k)) Filter.atTop ≤ B :=
    le_of_forall_pos_le_add fun ε hε ↦
      Filter.liminf_le_of_frequently_le ((hfreq ε hε).mono fun _ hk ↦ hk.le) hbdd
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun k ↦ f (w k)) :=
    Filter.IsCoboundedUnder.of_frequently_le ((hfreq 1 zero_lt_one).mono fun _ hk ↦ hk.le)
  exact ⟨hfreq, hereal, hreal, hbdd, hcobdd⟩

/-- Remark after Theorem 1 (`main.tex:412`): decreasing the step size `η` need not decrease
`gammaBound R S η c`. -/
theorem gammaBound_not_mono_eta_witness :
    gammaBound (1 / 2) 1 5 10 < gammaBound (1 / 2) 1 (1 / 10) 10 := by
  rw [gammaBound_def, gammaBound_def]
  norm_num

end Theorem1

/-! ### Repaired Corollary 1: optimal step size among three candidates -/

section Corollary1

private noncomputable def leftBranch (R S η : ℝ) : ℝ :=
  (η / 2) * (1 + (R + S / η) ^ 2)

private noncomputable def rightBranch (R S η c : ℝ) : ℝ :=
  (η / 2) * (1 - (R + S / η) ^ 2) + c * (R + S / η)

private lemma gammaBound_eq_max_branches (R S η c : ℝ) :
    gammaBound R S η c = max (leftBranch R S η) (rightBranch R S η c) := by
  rw [gammaBound_def]
  rfl

private lemma leftBranch_sub_rightBranch (R S η c : ℝ) (hη : η ≠ 0) :
    leftBranch R S η - rightBranch R S η c = (R + S / η) * (R * η - (c - S)) := by
  simp only [leftBranch, rightBranch]
  field_simp [hη]
  ring

private lemma leftBranch_sub_eq {R S a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    leftBranch R S a - leftBranch R S b =
      ((1 + R ^ 2) / (2 * a * b)) * ((a - b) * (a * b - (stepSize1 R S) ^ 2)) := by
  have hs1 : (stepSize1 R S) ^ 2 = S ^ 2 / (1 + R ^ 2) := by
    rw [stepSize1_def, div_pow, Real.sq_sqrt (by positivity)]
  have h1R : 1 + R ^ 2 ≠ 0 := by positivity
  simp only [leftBranch]
  rw [hs1]
  field_simp [ha, hb, h1R]
  ring

private lemma leftBranch_sub_stepSize1_eq {R S η : ℝ} (hS : 0 < S) (hη : 0 < η) :
    leftBranch R S η - leftBranch R S (stepSize1 R S) =
      ((1 + R ^ 2) / (2 * η)) * (η - stepSize1 R S) ^ 2 := by
  have hη₁ := stepSize1_pos R hS
  rw [leftBranch_sub_eq hη.ne' hη₁.ne']
  field_simp [hη.ne', hη₁.ne']

private lemma rightBranch_sub_eq {R S c a b : ℝ} (hR : R ^ 2 < 1) (hS : 0 ≤ S) (hSc : S ≤ c)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    rightBranch R S a c - rightBranch R S b c =
      ((1 - R ^ 2) / (2 * a * b)) * ((a - b) * (a * b - (stepSize2Sharp R S c) ^ 2)) := by
  have h1R : 0 < 1 - R ^ 2 := sub_pos.mpr hR
  have hs2 : (stepSize2Sharp R S c) ^ 2 = S * (2 * c - S) / (1 - R ^ 2) := by
    rw [stepSize2Sharp_def, Real.sq_sqrt (div_nonneg (mul_nonneg hS (by linarith)) h1R.le)]
  simp only [rightBranch]
  rw [hs2]
  field_simp [ha, hb, h1R.ne']
  ring

private lemma rightBranch_sub_stepSize2Sharp_eq {R S c η : ℝ}
    (hR : R ^ 2 < 1) (hS : 0 < S) (hSc : S < c) (hη : 0 < η) :
    rightBranch R S η c - rightBranch R S (stepSize2Sharp R S c) c =
      ((1 - R ^ 2) / (2 * η)) * (η - stepSize2Sharp R S c) ^ 2 := by
  have hη₂ := stepSize2Sharp_pos hR hS hSc
  rw [rightBranch_sub_eq hR hS.le hSc.le hη.ne' hη₂.ne']
  field_simp [hη.ne', hη₂.ne']

private lemma gammaBound_eq_leftBranch_of_ge {R S η c : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hη : 0 < η) (hge : stepSize3 R S c ≤ η) :
    gammaBound R S η c = leftBranch R S η := by
  rw [gammaBound_eq_max_branches, max_eq_left_iff, ← sub_nonneg,
    leftBranch_sub_rightBranch R S η c hη.ne']
  rw [stepSize3_def, div_le_iff₀ hR] at hge
  exact mul_nonneg (by positivity) (by linarith)

private lemma gammaBound_eq_rightBranch_of_le {R S η c : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hη : 0 < η) (hle : η ≤ stepSize3 R S c) :
    gammaBound R S η c = rightBranch R S η c := by
  rw [gammaBound_eq_max_branches, max_eq_right_iff, ← sub_nonpos,
    leftBranch_sub_rightBranch R S η c hη.ne']
  rw [stepSize3_def, le_div_iff₀ hR] at hle
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- Repaired Corollary 1 (`main.tex:414-421`): for `0 < R < 1` and
`0 < S < c`, `gammaBound R S η c` is minimized over `η > 0` at one of the three points
`{stepSize1 R S, stepSize2Sharp R S c, stepSize3 R S c}`. -/
theorem gammaBound_min_mem_three_points {R S c : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (hS : 0 < S) (hSc : S < c) :
    ∃ ηStar ∈ ({stepSize1 R S, stepSize2Sharp R S c, stepSize3 R S c} : Set ℝ),
      0 < ηStar ∧ ∀ η : ℝ, 0 < η → gammaBound R S ηStar c ≤ gammaBound R S η c := by
  have hRsq : R ^ 2 < 1 := by nlinarith [hR0, hR1]
  let η₁ : ℝ := stepSize1 R S
  let η₂ : ℝ := stepSize2Sharp R S c
  let η₃ : ℝ := stepSize3 R S c
  have hη₁ : 0 < η₁ := stepSize1_pos R hS
  have hη₂ : 0 < η₂ := stepSize2Sharp_pos hRsq hS hSc
  have hη₃ : 0 < η₃ := stepSize3_pos hR0 hSc
  by_cases h31 : η₃ ≤ η₁
  · refine ⟨η₁, Set.mem_insert _ _, hη₁, fun η hη ↦ ?_⟩
    rw [gammaBound_eq_leftBranch_of_ge hR0 hS hη₁ h31, gammaBound_eq_max_branches]
    have hdiff := leftBranch_sub_stepSize1_eq (R := R) hS hη
    have hsq : 0 ≤ ((1 + R ^ 2) / (2 * η)) * (η - η₁) ^ 2 := by positivity
    exact (sub_nonneg.mp (hdiff ▸ hsq)).trans (le_max_left _ _)
  · push Not at h31
    by_cases h23 : η₂ ≤ η₃
    · refine ⟨η₂, Set.mem_insert_of_mem _ (Set.mem_insert _ _), hη₂, fun η hη ↦ ?_⟩
      rw [gammaBound_eq_rightBranch_of_le hR0 hS hη₂ h23, gammaBound_eq_max_branches]
      have hdiff := rightBranch_sub_stepSize2Sharp_eq hRsq hS hSc hη
      have h1R : 0 < 1 - R ^ 2 := sub_pos.mpr hRsq
      have hsq : 0 ≤ ((1 - R ^ 2) / (2 * η)) * (η - η₂) ^ 2 := by positivity
      exact (sub_nonneg.mp (hdiff ▸ hsq)).trans (le_max_right _ _)
    · push Not at h23
      refine ⟨η₃, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
        hη₃, fun η hη ↦ ?_⟩
      by_cases hη3 : η ≤ η₃
      · rw [gammaBound_eq_rightBranch_of_le hR0 hS hη₃ le_rfl,
          gammaBound_eq_rightBranch_of_le hR0 hS hη hη3]
        have hdiff := rightBranch_sub_eq hRsq hS.le hSc.le hη.ne' hη₃.ne' (c := c)
        have h1R : 0 < 1 - R ^ 2 := sub_pos.mpr hRsq
        have hmul : η * η₃ < η₂ ^ 2 := by nlinarith
        have hnonneg : 0 ≤ rightBranch R S η c - rightBranch R S η₃ c := by
          rw [hdiff]
          exact mul_nonneg (by positivity)
            (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hη3) (sub_nonpos.mpr hmul.le))
        linarith
      · push Not at hη3
        rw [gammaBound_eq_leftBranch_of_ge hR0 hS hη₃ le_rfl,
          gammaBound_eq_leftBranch_of_ge hR0 hS hη hη3.le]
        have hdiff := leftBranch_sub_eq hη.ne' hη₃.ne' (R := R) (S := S)
        have hmul : η₁ ^ 2 < η * η₃ := by nlinarith
        have hnonneg : 0 ≤ leftBranch R S η - leftBranch R S η₃ := by
          rw [hdiff]
          exact mul_nonneg (by positivity)
            (mul_nonneg (sub_nonneg.mpr hη3.le) (sub_nonneg.mpr hmul.le))
        linarith

/-- Objective-bound form of repaired Corollary 1 (`main.tex:414-421`). -/
theorem corollary1_sharp {R S c fStar L p : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (hS : 0 < S) (hSc : S < c) (hL : 0 < L) (hp : 0 < p) :
    ∃ ηStar ∈ ({stepSize1 R S, stepSize2Sharp R S c, stepSize3 R S c} : Set ℝ),
      0 < ηStar ∧ ∀ η : ℝ, 0 < η →
        fStar + L * (gammaBound R S ηStar c) ^ p ≤ fStar + L * (gammaBound R S η c) ^ p := by
  obtain ⟨ηStar, hmem, hηStar, hmin⟩ := gammaBound_min_mem_three_points hR0 hR1 hS hSc
  refine ⟨ηStar, hmem, hηStar, fun η hη ↦ ?_⟩
  have hpow := Real.rpow_le_rpow (gammaBound_nonneg hηStar.le) (hmin η hη) hp.le
  linarith [mul_le_mul_of_nonneg_left hpow hL.le]

/-- Boundary case `c ≤ S` of Corollary 1: `gammaBound R S η c` reduces to the left branch on all
`η > 0` and is uniquely minimized at `stepSize1 R S`. -/
theorem corollary1_le_S {R S c : ℝ} (hR : 0 ≤ R) (hS : 0 < S) (hcS : c ≤ S) :
    0 < stepSize1 R S ∧
      ∀ η : ℝ, 0 < η →
        gammaBound R S (stepSize1 R S) c ≤ gammaBound R S η c ∧
          (η ≠ stepSize1 R S → gammaBound R S (stepSize1 R S) c < gammaBound R S η c) := by
  have hη₁ : 0 < stepSize1 R S := stepSize1_pos R hS
  have hleft_eq : ∀ η : ℝ, 0 < η → gammaBound R S η c = leftBranch R S η := by
    intro η hη
    rw [gammaBound_eq_max_branches, max_eq_left_iff, ← sub_nonneg,
      leftBranch_sub_rightBranch R S η c hη.ne']
    exact mul_nonneg (by positivity) (by nlinarith [hR, hcS])
  refine ⟨hη₁, fun η hη ↦ ?_⟩
  rw [hleft_eq _ hη₁, hleft_eq η hη]
  have hdiff := leftBranch_sub_stepSize1_eq (R := R) hS hη
  have hcof : 0 < (1 + R ^ 2) / (2 * η) := by positivity
  refine ⟨sub_nonneg.mp (hdiff ▸ mul_nonneg hcof.le (sq_nonneg _)), fun hne ↦ ?_⟩
  exact sub_pos.mp (hdiff ▸ mul_pos hcof (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))

/-- Boundary case `R = 0` (`0 < S < c`) of Corollary 1: `gammaBound 0 S η c` reduces to the right
branch on all `η > 0` and is uniquely minimized at `stepSize2Sharp 0 S c`. -/
theorem corollary1_R_zero {S c : ℝ} (hS : 0 < S) (hSc : S < c) :
    0 < stepSize2Sharp 0 S c ∧
      ∀ η : ℝ, 0 < η →
        gammaBound 0 S (stepSize2Sharp 0 S c) c ≤ gammaBound 0 S η c ∧
          (η ≠ stepSize2Sharp 0 S c →
            gammaBound 0 S (stepSize2Sharp 0 S c) c < gammaBound 0 S η c) := by
  have hη₂ : 0 < stepSize2Sharp 0 S c := stepSize2Sharp_pos (by norm_num) hS hSc
  have hright_eq : ∀ η : ℝ, 0 < η → gammaBound 0 S η c = rightBranch 0 S η c := by
    intro η hη
    rw [gammaBound_eq_max_branches, max_eq_right_iff, ← sub_nonpos,
      leftBranch_sub_rightBranch 0 S η c hη.ne']
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hSc])
  refine ⟨hη₂, fun η hη ↦ ?_⟩
  rw [hright_eq _ hη₂, hright_eq η hη]
  have hdiff := rightBranch_sub_stepSize2Sharp_eq (R := 0) (by norm_num) hS hSc hη
  have hcof : 0 < (1 - (0 : ℝ) ^ 2) / (2 * η) := by positivity
  refine ⟨sub_nonneg.mp (hdiff ▸ mul_nonneg hcof.le (sq_nonneg _)), fun hne ↦ ?_⟩
  exact sub_pos.mp (hdiff ▸ mul_pos hcof (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))

end Corollary1

/-! ### Repaired Theorem 4.2: finite-horizon bound -/

section Theorem2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Repaired Theorem 4.2 (`main.tex:440-447`, `1104-1118`): over `K ≥ 1`
unprojected steps from `w 0`, at least one iterate `k < K` achieves
`f (w k) ≤ sInf (f '' Set.univ) + L * (gammaBound R S η c₀ + c₀ ^ 2 / (2 * η * K)) ^ p`. -/
theorem theorem2_sharp {f : H → ℝ} {p L : ℝ}
    (hf : Optimization.HasHolderGrowth f Set.univ p L)
    {wStar : H} (hwStar : wStar ∈ Optimization.argminOn Set.univ f)
    {K : ℕ} (hK : 0 < K) {η R S : ℝ} (hη : 0 < η) (hS : 0 ≤ S)
    {w g r s : ℕ → H}
    (hw : ∀ k : ℕ, w (k + 1) = w k - η • ((‖g k‖⁻¹) • g k + r k) + s k)
    (hg : ∀ k : ℕ, g k ∈ Optimization.quasiSubdiff f (w k))
    (hg0 : ∀ k : ℕ, g k ≠ 0) (hr : ∀ k : ℕ, ‖r k‖ ≤ R) (hs : ∀ k : ℕ, ‖s k‖ ≤ S) :
    let c₀ := ‖w 0 - wStar‖
    ∃ k < K, f (w k) ≤
      sInf (f '' Set.univ) + L * (gammaBound R S η c₀ + c₀ ^ 2 / (2 * η * K)) ^ p := by
  let c₀ : ℝ := ‖w 0 - wStar‖
  let γ : ℝ := gammaBound R S η c₀
  let δ : ℝ := c₀ ^ 2 / (2 * η * K)
  have hc₀_nonneg : 0 ≤ c₀ := norm_nonneg _
  have hδ_nonneg : 0 ≤ δ := div_nonneg (sq_nonneg _) (by positivity)
  by_cases hbase : c₀ ≤ γ + δ
  · refine ⟨0, hK, ?_⟩
    have hpow := Real.rpow_le_rpow hc₀_nonneg hbase hf.pos_exp.le
    have hsub : f (w 0) - sInf (f '' Set.univ) ≤ L * (γ + δ) ^ p :=
      (hf.sub_sInf_le_dist hwStar).trans
        (by simpa [dist_eq_norm, c₀] using mul_le_mul_of_nonneg_left hpow hf.pos_const.le)
    linarith
  · push Not at hbase
    have hR_nonneg : 0 ≤ R := (norm_nonneg (r 0)).trans (hr 0)
    by_contra hnot
    dsimp only at hnot
    push Not at hnot
    change ∀ k < K, sInf (f '' Set.univ) + L * (γ + δ) ^ p < f (w k) at hnot
    have hiter : ∀ k : ℕ, k ≤ K →
        ‖w k - wStar‖ ^ 2 ≤ c₀ ^ 2 - 2 * η * δ * (k : ℝ) := by
      intro k hk
      induction k with
      | zero => simp [c₀]
      | succ k ih =>
        have ih_k := ih (Nat.le_of_lt hk)
        have hwk_sq : ‖w k - wStar‖ ^ 2 ≤ c₀ ^ 2 := by
          have hk_nonneg : 0 ≤ 2 * η * δ * (k : ℝ) := by positivity
          linarith
        have hwk : ‖w k - wStar‖ ≤ c₀ := by nlinarith [norm_nonneg (w k - wStar), hc₀_nonneg]
        have hdesc := det_step_norm_sq_sub_le hη hR_nonneg hS hc₀_nonneg hδ_nonneg
          hf hwStar hwk (hnot k hk) (hg k) (hg0 k) (hr k) (hs k)
        rw [← hw k] at hdesc
        push_cast
        linarith
    have hlast := hiter (K - 1) (Nat.sub_le K 1)
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hrem : c₀ ^ 2 - 2 * η * δ * ((K - 1 : ℕ) : ℝ) = 2 * η * δ := by
      rw [Nat.cast_sub hK, Nat.cast_one]
      simp only [δ]
      field_simp [hη.ne', hK_ne]
      ring
    have hamgm : 2 * η * δ ≤ (γ + δ) ^ 2 := by
      nlinarith [half_eta_le_gammaBound (R := R) (S := S) (c := c₀) hη.le, sq_nonneg (γ - δ)]
    have hlast_dist : dist (w (K - 1)) wStar ≤ γ + δ := by
      rw [dist_eq_norm]
      have hsq : ‖w (K - 1) - wStar‖ ^ 2 ≤ (γ + δ) ^ 2 := by linarith
      nlinarith [norm_nonneg (w (K - 1) - wStar), gammaBound_nonneg (R := R) (S := S) (c := c₀)
        hη.le, hδ_nonneg]
    have hpow := Real.rpow_le_rpow dist_nonneg hlast_dist hf.pos_exp.le
    have hf_le : f (w (K - 1)) ≤ sInf (f '' Set.univ) + L * (γ + δ) ^ p := by
      linarith [(hf.sub_sInf_le_dist hwStar).trans
        (mul_le_mul_of_nonneg_left hpow hf.pos_const.le)]
    exact (hnot (K - 1) (Nat.sub_lt hK zero_lt_one)).not_ge hf_le

/-- `Finset.inf'` formulation of `theorem2_sharp` over `Finset.range K`. -/
theorem theorem2_sharp_finset {f : H → ℝ} {p L : ℝ}
    (hf : Optimization.HasHolderGrowth f Set.univ p L)
    {wStar : H} (hwStar : wStar ∈ Optimization.argminOn Set.univ f)
    {K : ℕ} (hK : 0 < K) {η R S : ℝ} (hη : 0 < η) (hS : 0 ≤ S)
    {w g r s : ℕ → H}
    (hw : ∀ k : ℕ, w (k + 1) = w k - η • ((‖g k‖⁻¹) • g k + r k) + s k)
    (hg : ∀ k : ℕ, g k ∈ Optimization.quasiSubdiff f (w k))
    (hg0 : ∀ k : ℕ, g k ≠ 0) (hr : ∀ k : ℕ, ‖r k‖ ≤ R) (hs : ∀ k : ℕ, ‖s k‖ ≤ S) :
    let c₀ := ‖w 0 - wStar‖
    (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne') (fun k ↦ f (w k)) ≤
      sInf (f '' Set.univ) + L * (gammaBound R S η c₀ + c₀ ^ 2 / (2 * η * K)) ^ p := by
  obtain ⟨k, hk, hfk⟩ := theorem2_sharp hf hwStar hK hη hS hw hg hg0 hr hs
  exact (Finset.inf'_le (fun k ↦ f (w k)) (Finset.mem_range.mpr hk)).trans hfk

end Theorem2

/-! ### Floating-point SGD convergence corollaries (`fpSgdStep`) -/

section FloatingPointConvergence

/-- Projected low-precision SGD convergence (`main.tex:367-410`): combines `fpSgdStep_eq_absError`,
`norm_hadamardMul_le_of_coord_le`, and `theorem1` under coordinatewise rounding error bounds
`|δ₁ k i| ≤ cOp * floatUnitRoundoff β t` and `|δ₂ k i| ≤ floatUnitRoundoff β t`. -/
theorem fpSgdStep_theorem1 {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩne : Ω.Nonempty) (hΩcmp : IsCompact Ω) (hΩconv : Convex ℝ Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p L η cOp : ℝ}
    (hf : Optimization.HasHolderGrowth f Ω p L)
    (hη : 0 < η) (hcOp : 0 ≤ cOp) {β t : ℕ}
    {w g δ₁ δ₂ : ℕ → EuclideanSpace ℝ (Fin d)} (hw0 : w 0 ∈ Ω)
    (hw : ∀ k : ℕ, w (k + 1) =
      Optimization.convexProj Ω (fpSgdStep (w k) ((‖g k‖⁻¹) • g k) (δ₁ k) (δ₂ k) η))
    (hg : ∀ k : ℕ, g k ∈ Optimization.quasiSubdiff f (w k))
    (hg0 : ∀ k : ℕ, g k ≠ 0)
    (hδ₁ : ∀ k i, |δ₁ k i| ≤ cOp * floatUnitRoundoff β t)
    (hδ₂ : ∀ k i, |δ₂ k i| ≤ floatUnitRoundoff β t) :
    let u := floatUnitRoundoff β t
    let R := cOp * u
    let c := Metric.diam Ω
    let S := u * (‖w 0‖ + c + η * (1 + R))
    (∀ ε > 0, ∃ᶠ k in Filter.atTop,
      f (w k) < sInf (f '' Ω) + L * (gammaBound R S η c) ^ p + ε) ∧
    Filter.liminf (fun k ↦ (f (w k) : EReal)) Filter.atTop ≤
      ((sInf (f '' Ω) + L * (gammaBound R S η c) ^ p : ℝ) : EReal) ∧
    Filter.liminf (fun k ↦ f (w k)) Filter.atTop ≤
      sInf (f '' Ω) + L * (gammaBound R S η c) ^ p ∧
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun k ↦ f (w k)) ∧
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun k ↦ f (w k)) := by
  let u : ℝ := floatUnitRoundoff β t
  let R : ℝ := cOp * u
  let c : ℝ := Metric.diam Ω
  let S : ℝ := u * (‖w 0‖ + c + η * (1 + R))
  have hu_nn : 0 ≤ u := floatUnitRoundoff_nonneg β t
  have hR_nn : 0 ≤ R := mul_nonneg hcOp hu_nn
  have hS_nn : 0 ≤ S := by
    have : 0 ≤ ‖w 0‖ + c + η * (1 + R) := by
      have hc_nn : 0 ≤ c := Metric.diam_nonneg
      positivity
    exact mul_nonneg hu_nn this
  let r : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ hadamardMul ((‖g k‖⁻¹) • g k) (δ₁ k)
  let s : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ hadamardMul (w k - η • ((‖g k‖⁻¹) • g k + r k)) (δ₂ k)
  have hw_step : ∀ k : ℕ, w (k + 1) =
      Optimization.convexProj Ω (w k - η • ((‖g k‖⁻¹) • g k + r k) + s k) := fun k ↦ by
    rw [hw k, fpSgdStep_eq_absError]
  have hg_unit : ∀ k : ℕ, ‖(‖g k‖⁻¹) • g k‖ = 1 := fun k ↦ by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr (hg0 k)).ne']
  have hr_bd : ∀ k : ℕ, ‖r k‖ ≤ R := fun k ↦ by
    have hle := norm_hadamardMul_le_of_coord_le ((‖g k‖⁻¹) • g k) (δ₁ k) hR_nn (hδ₁ k)
    simpa only [r, hg_unit k, mul_one] using hle
  have hw_mem : ∀ k : ℕ, w k ∈ Ω := fun k ↦ by
    cases k with
    | zero => exact hw0
    | succ k =>
      rw [hw k]
      exact Optimization.convexProj_mem hΩne hΩcmp.isClosed hΩconv _
  have hw_bd : ∀ k : ℕ, ‖w k‖ ≤ ‖w 0‖ + c := fun k ↦ by
    have hdist : ‖w k - w 0‖ ≤ c := by
      simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hΩcmp.isBounded (hw_mem k) hw0
    calc ‖w k‖ = ‖w 0 + (w k - w 0)‖ := by abel_nf
      _ ≤ ‖w 0‖ + ‖w k - w 0‖ := norm_add_le _ _
      _ ≤ ‖w 0‖ + c := by linarith
  have hs_bd : ∀ k : ℕ, ‖s k‖ ≤ S := fun k ↦ by
    have hle := norm_hadamardMul_le_of_coord_le
      (w k - η • ((‖g k‖⁻¹) • g k + r k)) (δ₂ k) hu_nn (hδ₂ k)
    have harg : ‖w k - η • ((‖g k‖⁻¹) • g k + r k)‖ ≤ ‖w 0‖ + c + η * (1 + R) := by
      calc ‖w k - η • ((‖g k‖⁻¹) • g k + r k)‖
          ≤ ‖w k‖ + ‖η • ((‖g k‖⁻¹) • g k + r k)‖ := norm_sub_le _ _
        _ = ‖w k‖ + η * ‖(‖g k‖⁻¹) • g k + r k‖ := by
            rw [norm_smul, Real.norm_of_nonneg hη.le]
        _ ≤ ‖w k‖ + η * (‖(‖g k‖⁻¹) • g k‖ + ‖r k‖) := by
            gcongr; exact norm_add_le _ _
        _ ≤ (‖w 0‖ + c) + η * (1 + R) := by
            have := hw_bd k
            have := hr_bd k
            rw [hg_unit k] at *
            nlinarith [hη.le]
        _ = ‖w 0‖ + c + η * (1 + R) := by ring
    exact hle.trans (mul_le_mul_of_nonneg_left harg hu_nn)
  exact theorem1 hΩne hΩcmp hΩconv hf hη hS_nn hw_step hg hg0 hr_bd hs_bd

/-- Unprojected finite-horizon low-precision SGD convergence (`main.tex:367-447`): combines
`fpSgdStep_eq_absError`, `norm_hadamardMul_le_of_coord_le`, and `theorem2_sharp`. -/
theorem fpSgdStep_theorem2_sharp {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {p L : ℝ}
    (hf : Optimization.HasHolderGrowth f Set.univ p L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ Optimization.argminOn Set.univ f)
    {K : ℕ} (hK : 0 < K) {η cOp M : ℝ} (hη : 0 < η) (hcOp : 0 ≤ cOp) {β t : ℕ}
    {w g δ₁ δ₂ : ℕ → EuclideanSpace ℝ (Fin d)}
    (hw : ∀ k : ℕ, w (k + 1) = fpSgdStep (w k) ((‖g k‖⁻¹) • g k) (δ₁ k) (δ₂ k) η)
    (hwM : ∀ k : ℕ, ‖w k‖ ≤ M)
    (hg : ∀ k : ℕ, g k ∈ Optimization.quasiSubdiff f (w k))
    (hg0 : ∀ k : ℕ, g k ≠ 0)
    (hδ₁ : ∀ k i, |δ₁ k i| ≤ cOp * floatUnitRoundoff β t)
    (hδ₂ : ∀ k i, |δ₂ k i| ≤ floatUnitRoundoff β t) :
    let u := floatUnitRoundoff β t
    let R := cOp * u
    let S := u * (M + η * (1 + R))
    let c₀ := ‖w 0 - wStar‖
    ∃ k < K, f (w k) ≤
      sInf (f '' Set.univ) + L * (gammaBound R S η c₀ + c₀ ^ 2 / (2 * η * K)) ^ p := by
  let u : ℝ := floatUnitRoundoff β t
  let R : ℝ := cOp * u
  let S : ℝ := u * (M + η * (1 + R))
  have hu_nn : 0 ≤ u := floatUnitRoundoff_nonneg β t
  have hR_nn : 0 ≤ R := mul_nonneg hcOp hu_nn
  have hM_nn : 0 ≤ M := (norm_nonneg (w 0)).trans (hwM 0)
  have hS_nn : 0 ≤ S := mul_nonneg hu_nn (by positivity)
  let r : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ hadamardMul ((‖g k‖⁻¹) • g k) (δ₁ k)
  let s : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ hadamardMul (w k - η • ((‖g k‖⁻¹) • g k + r k)) (δ₂ k)
  have hw_step : ∀ k : ℕ, w (k + 1) = w k - η • ((‖g k‖⁻¹) • g k + r k) + s k := fun k ↦ by
    rw [hw k, fpSgdStep_eq_absError]
  have hg_unit : ∀ k : ℕ, ‖(‖g k‖⁻¹) • g k‖ = 1 := fun k ↦ by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr (hg0 k)).ne']
  have hr_bd : ∀ k : ℕ, ‖r k‖ ≤ R := fun k ↦ by
    have hle := norm_hadamardMul_le_of_coord_le ((‖g k‖⁻¹) • g k) (δ₁ k) hR_nn (hδ₁ k)
    simpa only [r, hg_unit k, mul_one] using hle
  have hs_bd : ∀ k : ℕ, ‖s k‖ ≤ S := fun k ↦ by
    have hle := norm_hadamardMul_le_of_coord_le
      (w k - η • ((‖g k‖⁻¹) • g k + r k)) (δ₂ k) hu_nn (hδ₂ k)
    have harg : ‖w k - η • ((‖g k‖⁻¹) • g k + r k)‖ ≤ M + η * (1 + R) := by
      calc ‖w k - η • ((‖g k‖⁻¹) • g k + r k)‖
          ≤ ‖w k‖ + ‖η • ((‖g k‖⁻¹) • g k + r k)‖ := norm_sub_le _ _
        _ = ‖w k‖ + η * ‖(‖g k‖⁻¹) • g k + r k‖ := by
            rw [norm_smul, Real.norm_of_nonneg hη.le]
        _ ≤ ‖w k‖ + η * (‖(‖g k‖⁻¹) • g k‖ + ‖r k‖) := by
            gcongr; exact norm_add_le _ _
        _ ≤ M + η * (1 + R) := by
            have := hwM k
            have := hr_bd k
            rw [hg_unit k] at *
            nlinarith [hη.le]
    exact hle.trans (mul_le_mul_of_nonneg_left harg hu_nn)
  exact theorem2_sharp hf hwStar hK hη hS_nn hw_step hg hg0 hr_bd hs_bd

end FloatingPointConvergence

end Papers.arxiv_2301_01651
