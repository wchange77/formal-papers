module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Lang, Tomas Sauer, "Feature-Adaptive
   Interactive Thresholding of Large 3D Volumes", arXiv:2210.06961 (v1),
   https://arxiv.org/abs/2210.06961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06961.InnerDR
public import Papers.arxiv_2210_06961.NaiveFBB

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence of the Nested Iterative FAITH Solver (Algorithm 1 & Theorem 3.1)

This module formalizes Algorithm 1, its stopping criterion, and
Theorem 3.1 (lines 551–600) of Lang and Sauer, *Feature-Adaptive Interactive Thresholding of Large
3D Volumes* (`arXiv:2210.06961v1`), building on `Papers.arxiv_2210_06961.InnerDR` and
`Papers.arxiv_2210_06961.NaiveFBB`:

1. **Proximal-gradient iteration bridge and outer linear contraction**:
   * `faithOuterIter_eq_proxGradIter`: identification of `faithOuterIter` with
     `TauCeti.proxGradIter` starting from `0`.
   * `norm_faithOuterStep_sub_minimizer_sq_le`, `norm_faithOuterIter_sub_sq_le`,
     `faithTraining_converges`: linear contraction
     `‖β^{(k)} - β*‖_2^2 ≤ (1 - δ λ (1 - μ))^k ‖β*‖_2^2` and norm convergence to `β*`.
   * `exists_outer_stopping_criterion`: eventual stationarity `‖β^{(k+1)} - β^{(k)}‖_2 < ε`
     (lines 552–554).
2. **Inexact and unified finite-inner-iteration nested solver**:
   * `inexactFaithOuterIter_tendsto`: convergence of the inexact outer scheme under summable
     inner truncation errors.
   * `nestedInnerStep`, `nestedFaithIter`, `nestedFaithIter_zero`, `nestedFaithIter_succ`,
     `nestedFaithIter_mem_polytope`: coupled two-loop Algorithm 1 with finite inner DR steps.
   * `exists_nestedFaithIter_tendsto`, `exists_nested_stopping_criterion`: existence of a finite
     inner-iteration schedule driving `nestedFaithIter` to `β*` and eventual stationarity of
     convergent nested iterates.
   * `exists_nontrivial_faithTraining_witness`: explicit 2D joint-hypothesis witness with `β* ≠ 0`.

## Main declarations

* `Papers.arxiv_2210_06961.faithOuterIter_eq_proxGradIter`:
  connection between `faithOuterIter` and `TauCeti.proxGradIter`.
* `Papers.arxiv_2210_06961.norm_faithOuterStep_sub_minimizer_sq_le`,
  `Papers.arxiv_2210_06961.norm_faithOuterIter_sub_sq_le`,
  `Papers.arxiv_2210_06961.faithTraining_converges`,
  `Papers.arxiv_2210_06961.exists_outer_stopping_criterion`:
  exact outer linear contraction, Theorem 3.1 convergence, and stopping criterion.
* `Papers.arxiv_2210_06961.inexactFaithOuterIter_tendsto`,
  `Papers.arxiv_2210_06961.nestedInnerStep`,
  `Papers.arxiv_2210_06961.nestedFaithIter`,
  `Papers.arxiv_2210_06961.nestedFaithIter_zero`,
  `Papers.arxiv_2210_06961.nestedFaithIter_succ`,
  `Papers.arxiv_2210_06961.nestedFaithIter_mem_polytope`,
  `Papers.arxiv_2210_06961.exists_nestedFaithIter_tendsto`,
  `Papers.arxiv_2210_06961.exists_nested_stopping_criterion`,
  `Papers.arxiv_2210_06961.exists_nontrivial_faithTraining_witness`:
  inexact and nested Algorithm 1 convergence theorems, stopping criterion, and witness.

## Source correspondence

Read against `FAITH_arXiv.tex` (`arXiv:2210.06961v1`):

* Stopping criterion (lines 551–554): `exists_outer_stopping_criterion`,
  `exists_nested_stopping_criterion`.
*  (lines 557–589): `faithOuterIter_eq_proxGradIter`,
  `nestedInnerStep`, `nestedFaithIter`, `nestedFaithIter_mem_polytope`.
* Theorem 3.1 (lines 591–600): `norm_faithOuterStep_sub_minimizer_sq_le`,
  `norm_faithOuterIter_sub_sq_le`, `faithTraining_converges`, `inexactFaithOuterIter_tendsto`,
  `exists_nestedFaithIter_tendsto`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2210_06961

/-! ### Outer Linear Contraction, Theorem 3.1, and Nested Algorithm 1 -/

/-- Nonnegativity of the contraction factor `1 - δ λ (1 - μ)` for `λ > 0` and `μ < 1`. -/
private theorem faithContractionRate_nonneg {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : mu < 1) :
    0 ≤ 1 - faithStepSize FF lam mu * (lam * (1 - mu)) := by
  have hδ_pos : 0 < faithStepSize FF lam mu := faithStepSize_pos FF hlam hmu
  have hL_ge : lam * (1 - mu) ≤ smoothLipschitz FF lam mu := by
    rw [smoothLipschitz_def]
    linarith [maxEigenvalueGram_nonneg FF]
  have hmul : faithStepSize FF lam mu * (lam * (1 - mu)) ≤
      faithStepSize FF lam mu * smoothLipschitz FF lam mu :=
    mul_le_mul_of_nonneg_left hL_ge hδ_pos.le
  have hδL : faithStepSize FF lam mu * smoothLipschitz FF lam mu = 1 :=
    inv_mul_cancel₀ (smoothLipschitz_pos FF hlam hmu).ne'
  rw [hδL] at hmul
  exact sub_nonneg.mpr hmul

/-- Strict upper bound `1 - δ λ (1 - μ) < 1` for `λ > 0` and `μ < 1`. -/
private theorem faithContractionRate_lt_one {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : mu < 1) :
    1 - faithStepSize FF lam mu * (lam * (1 - mu)) < 1 := by
  have hpos : 0 < faithStepSize FF lam mu * (lam * (1 - mu)) :=
    mul_pos (faithStepSize_pos FF hlam hmu) (mul_pos hlam (sub_pos.mpr hmu))
  linarith

/-- Identification of `faithOuterIter` with `TauCeti.proxGradIter` starting from `0`. -/
theorem faithOuterIter_eq_proxGradIter {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) (k : ℕ) :
    faithOuterIter FF Θ hlam hmu0 hmu1 hθ hW k =
      TauCeti.proxGradIter (smoothGrad FF Θ lam mu)
        (fun z => ((l1Reg lam mu z : ℝ) : EReal) +
          polytopeIndicator (constraintPolytope FF θ_g W) z)
        ⟨faithStepSize FF lam mu, (faithStepSize_pos FF hlam hmu1).le⟩ 0 k := by
  induction k with
  | zero =>
    exact (TauCeti.proxGradIter_zero _ _ _ _).symm
  | succ k ih =>
    rw [faithOuterIter_succ, ih, faithOuterStep_eq_proxGradStep]
    exact (TauCeti.proxGradIter_succ _ _ _ _ _).symm

/-- One-step strong-convexity contraction of `faithOuterStep`:
`‖faithOuterStep β - β*‖^2 ≤ (1 - δ λ (1 - μ)) ‖β - β*‖^2`. -/
theorem norm_faithOuterStep_sub_minimizer_sq_le {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (β : EuclideanSpace ℝ (Fin d)) :
    let βStar := faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW
    let δ := faithStepSize FF lam mu
    let σ := lam * (1 - mu)
    ‖faithOuterStep FF Θ hlam hmu0 hmu1 hθ hW β - βStar‖ ^ 2 ≤
      (1 - δ * σ) * ‖β - βStar‖ ^ 2 := by
  intro βStar δ σ
  set 𝒞 := constraintPolytope FF θ_g W
  set f := smoothObj FF Θ lam mu
  set g := smoothGrad FF Θ lam mu
  set L := smoothLipschitz FF lam mu
  have hL_pos : 0 < L := smoothLipschitz_pos FF hlam hmu1
  have hδ_pos : 0 < δ := inv_pos.mpr hL_pos
  have hδL : δ * L = 1 := inv_mul_cancel₀ hL_pos.ne'
  set βPlus := faithOuterStep FF Θ hlam hmu0 hmu1 hθ hW β
  have hβPlus_C : βPlus ∈ 𝒞 :=
    jointProx_mem (nonempty_constraintPolytope FF hθ hW)
      (isClosed_constraintPolytope FF θ_g W) (convex_constraintPolytope FF θ_g W)
      (mul_nonneg hδ_pos.le (mul_nonneg hlam.le hmu0)) _
  have hβStar_C : βStar ∈ 𝒞 := faithMinimizer_mem_polytope FF Θ hlam hmu0 hmu1 hθ hW
  have hvar := ((eq_jointProx_iff (nonempty_constraintPolytope FF hθ hW)
    (isClosed_constraintPolytope FF θ_g W) (convex_constraintPolytope FF θ_g W)
    (mul_nonneg hδ_pos.le (mul_nonneg hlam.le hmu0))
    (x := β - δ • g β) (p := βPlus)).mp rfl).2 βStar hβStar_C
  have hsmooth : f βPlus ≤ f β + ⟪g β, βPlus - β⟫ + L / 2 * ‖βPlus - β‖ ^ 2 :=
    TauCeti.apply_le_add_inner_add_div_norm_sq
      (hasFDerivAt_smoothObj FF Θ lam mu)
      ((TauCeti.hasLipschitzGrad_iff.mp
        (hasLipschitzGrad_smoothObj FF Θ hlam hmu1.le)).2.2) β βPlus
  have hstrong : f β + ⟪g β, βStar - β⟫ + σ / 2 * ‖βStar - β‖ ^ 2 ≤ f βStar :=
    smoothObj_quadratic_lower_bound FF Θ hlam hmu1.le β βStar
  have hmin : faithCompositeObj FF Θ lam mu βStar ≤ faithCompositeObj FF Θ lam mu βPlus :=
    faithMinimizer_isMinOn FF Θ hlam hmu0 hmu1 hθ hW βPlus hβPlus_C
  have hinner_id : ⟪β - δ • g β - βPlus, βStar - βPlus⟫ =
      ⟪β - βPlus, βStar - βPlus⟫ - δ * ⟪g β, βStar - βPlus⟫ := by
    have : β - δ • g β - βPlus = (β - βPlus) - δ • g β := by abel
    rw [this, inner_sub_left, inner_smul_left, conj_trivial]
  have hthree : 2 * ⟪β - βPlus, βStar - βPlus⟫ =
      ‖β - βPlus‖ ^ 2 + ‖βPlus - βStar‖ ^ 2 - ‖β - βStar‖ ^ 2 := by
    have hid : β - βStar = (β - βPlus) + (βPlus - βStar) := by abel
    have hcomm : ⟪β - βPlus, βStar - βPlus⟫ = -⟪β - βPlus, βPlus - βStar⟫ := by
      rw [← inner_neg_right, neg_sub]
    rw [hid, norm_add_sq_real]
    linarith
  have hsplit_g : ⟪g β, βStar - βPlus⟫ = ⟪g β, βStar - β⟫ - ⟪g β, βPlus - β⟫ := by
    rw [← inner_sub_right]
    congr 1
    abel
  rw [hinner_id] at hvar
  have h1 : 2 * δ * (f βPlus + l1Reg lam mu βPlus - (f βStar + l1Reg lam mu βStar)) ≤
      (1 - δ * σ) * ‖β - βStar‖ ^ 2 - ‖βPlus - βStar‖ ^ 2 := by
    rw [l1Reg_def, l1Reg_def]
    have h2δ : 0 ≤ 2 * δ := by positivity
    have hsm' := mul_le_mul_of_nonneg_left hsmooth h2δ
    have hst' := mul_le_mul_of_nonneg_left hstrong h2δ
    have hmul1 : 2 * δ * (L / 2 * ‖βPlus - β‖ ^ 2) = ‖βPlus - β‖ ^ 2 := by
      calc
        2 * δ * (L / 2 * ‖βPlus - β‖ ^ 2) = (δ * L) * ‖βPlus - β‖ ^ 2 := by ring
        _ = 1 * ‖βPlus - β‖ ^ 2 := by rw [hδL]
        _ = ‖βPlus - β‖ ^ 2 := one_mul _
    have hmul2 : 2 * δ * (σ / 2 * ‖βStar - β‖ ^ 2) = (δ * σ) * ‖β - βStar‖ ^ 2 := by
      rw [norm_sub_rev βStar β]
      ring
    have hsm'' : 2 * δ * f βPlus ≤
        2 * δ * f β + 2 * δ * ⟪g β, βPlus - β⟫ + ‖βPlus - β‖ ^ 2 := by linarith
    have hst'' : 2 * δ * f β + 2 * δ * ⟪g β, βStar - β⟫ + (δ * σ) * ‖β - βStar‖ ^ 2 ≤
        2 * δ * f βStar := by linarith
    have hvar2 := mul_le_mul_of_nonneg_left hvar zero_le_two
    rw [hsplit_g] at hvar2
    rw [norm_sub_rev β βPlus] at hthree
    ring_nf at hthree hvar2 hsm'' hst'' ⊢
    linarith
  have h2 : 0 ≤ 2 * δ * (f βPlus + l1Reg lam mu βPlus - (f βStar + l1Reg lam mu βStar)) := by
    have hdiff : 0 ≤ faithCompositeObj FF Θ lam mu βPlus - faithCompositeObj FF Θ lam mu βStar :=
      sub_nonneg.mpr hmin
    exact mul_nonneg (by positivity) hdiff
  linarith

/-- **Linear convergence rate for Algorithm 1**:
`‖β^{(k)} - β*‖_2^2 ≤ (1 - δ λ (1 - μ))^k ‖β*‖_2^2` for all `k : ℕ`. -/
theorem norm_faithOuterIter_sub_sq_le {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) (k : ℕ) :
    let βStar := faithMinimizer FF Θ hlam hmu0 hmu1 hθ hW
    let δ := faithStepSize FF lam mu
    let σ := lam * (1 - mu)
    ‖faithOuterIter FF Θ hlam hmu0 hmu1 hθ hW k - βStar‖ ^ 2 ≤
      (1 - δ * σ) ^ k * ‖βStar‖ ^ 2 := by
  intro βStar δ σ
  have hq_nonneg : 0 ≤ 1 - δ * σ := faithContractionRate_nonneg FF hlam hmu1
  induction k with
  | zero =>
    simp [faithOuterIter_zero]
  | succ k ih =>
    rw [faithOuterIter_succ]
    have hstep := norm_faithOuterStep_sub_minimizer_sq_le FF Θ hlam hmu0 hmu1 hθ hW
      (faithOuterIter FF Θ hlam hmu0 hmu1 hθ hW k)
    calc
      ‖faithOuterStep FF Θ hlam hmu0 hmu1 hθ hW
          (faithOuterIter FF Θ hlam hmu0 hmu1 hθ hW k) - βStar‖ ^ 2
          ≤ (1 - δ * σ) * ‖faithOuterIter FF Θ hlam hmu0 hmu1 hθ hW k - βStar‖ ^ 2 := hstep
      _ ≤ (1 - δ * σ) * ((1 - δ * σ) ^ k * ‖βStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left ih hq_nonneg
      _ = (1 - δ * σ) ^ (k + 1) * ‖βStar‖ ^ 2 := by ring

/-- **Theorem 3.1 (, lines 596–600)**:
The sequence `β^{(k)}` generated by Algorithm 1 converges in norm to the unique optimal
solution `β* ∈ 𝒞` of Equation (3) for any `λ > 0`, `μ ∈ (0, 1)`, and `0 ≤ θ_g ≤ W`. -/
theorem faithTraining_converges {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 < mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) :
    Tendsto (faithOuterIter FF Θ hlam hmu0.le hmu1 hθ hW) atTop
      (𝓝 (faithMinimizer FF Θ hlam hmu0.le hmu1 hθ hW)) := by
  set βStar := faithMinimizer FF Θ hlam hmu0.le hmu1 hθ hW
  set δ := faithStepSize FF lam mu
  set σ := lam * (1 - mu)
  have hq0 : 0 ≤ 1 - δ * σ := faithContractionRate_nonneg FF hlam hmu1
  have hq1 : 1 - δ * σ < 1 := faithContractionRate_lt_one FF hlam hmu1
  have hgeom : Tendsto (fun k : ℕ => (1 - δ * σ) ^ k * ‖βStar‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (‖βStar‖ ^ 2)
  have hsq0 : Tendsto (fun k : ℕ => ‖faithOuterIter FF Θ hlam hmu0.le hmu1 hθ hW k - βStar‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun _ => sq_nonneg _) (norm_faithOuterIter_sub_sq_le FF Θ hlam hmu0.le hmu1 hθ hW)
  have hnorm0 : Tendsto (fun k : ℕ => ‖faithOuterIter FF Θ hlam hmu0.le hmu1 hθ hW k - βStar‖)
      atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k : ℕ =>
        Real.sqrt (‖faithOuterIter FF Θ hlam hmu0.le hmu1 hθ hW k - βStar‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq0
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0

/-- **Algorithm 1 Outer Stopping Criterion (`FAITH_arXiv.tex`, lines 552–554)**:
for any tolerance `ε > 0`, the exact outer iterates satisfy `‖β^{(k+1)} - β^{(k)}‖_2 < ε`
for all sufficiently large `k`. -/
theorem exists_outer_stopping_criterion {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 < mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        ‖faithOuterIter FF Θ hlam hmu0.le hmu1 hθ hW (k + 1) -
          faithOuterIter FF Θ hlam hmu0.le hmu1 hθ hW k‖ < ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    (faithTraining_converges FF Θ hlam hmu0 hmu1 hθ hW) (ε / 2) (half_pos hε)
  refine ⟨K, fun k hk => ?_⟩
  have hk1 := hK (k + 1) (Nat.le_succ_of_le hk)
  have hk0 := hK k hk
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ (faithMinimizer FF Θ hlam hmu0.le hmu1 hθ hW)).trans_lt
    (by linarith)

/-- **Inexact Nested Iteration Convergence (Chaux–Pesquet–Pustelnik 2009, Prop. 4.2)**:
When the inner Douglas–Rachford loop at outer iteration `k` is truncated after finitely many
steps so that `‖β^{(k+1)} - faithOuterStep β^{(k)}‖ ≤ ε k` with `Summable ε` (`ε k ≥ 0`),
the resulting sequence `β^{(k)}` still converges in norm to `β*`. -/
theorem inexactFaithOuterIter_tendsto {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 < mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    {β : ℕ → EuclideanSpace ℝ (Fin d)} {ε : ℕ → ℝ}
    (hε_nonneg : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    (hinexact : ∀ k : ℕ, ‖β (k + 1) - faithOuterStep FF Θ hlam hmu0.le hmu1 hθ hW (β k)‖ ≤ ε k) :
    Tendsto β atTop (𝓝 (faithMinimizer FF Θ hlam hmu0.le hmu1 hθ hW)) := by
  set βStar := faithMinimizer FF Θ hlam hmu0.le hmu1 hθ hW
  set δ := faithStepSize FF lam mu
  set σ := lam * (1 - mu)
  have hq0 : 0 ≤ 1 - δ * σ := faithContractionRate_nonneg FF hlam hmu1
  have hq1 : 1 - δ * σ < 1 := faithContractionRate_lt_one FF hlam hmu1
  set ρ := Real.sqrt (1 - δ * σ)
  have hρ_nonneg : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_lt_one : ρ < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    exact hq1
  have hstep_norm : ∀ k : ℕ, ‖β (k + 1) - βStar‖ ≤ ρ * ‖β k - βStar‖ + ε k := by
    intro k
    have hexact := norm_faithOuterStep_sub_minimizer_sq_le FF Θ hlam hmu0.le hmu1 hθ hW (β k)
    have hexact_norm : ‖faithOuterStep FF Θ hlam hmu0.le hmu1 hθ hW (β k) - βStar‖ ≤
        ρ * ‖β k - βStar‖ := by
      calc
        ‖faithOuterStep FF Θ hlam hmu0.le hmu1 hθ hW (β k) - βStar‖
            = Real.sqrt (‖faithOuterStep FF Θ hlam hmu0.le hmu1 hθ hW (β k) - βStar‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((1 - δ * σ) * ‖β k - βStar‖ ^ 2) := Real.sqrt_le_sqrt hexact
        _ = ρ * ‖β k - βStar‖ := by
          rw [Real.sqrt_mul hq0, Real.sqrt_sq (norm_nonneg _)]
    have htri : β (k + 1) - βStar =
        (β (k + 1) - faithOuterStep FF Θ hlam hmu0.le hmu1 hθ hW (β k)) +
          (faithOuterStep FF Θ hlam hmu0.le hmu1 hθ hW (β k) - βStar) := by abel
    calc
      ‖β (k + 1) - βStar‖
          ≤ ‖β (k + 1) - faithOuterStep FF Θ hlam hmu0.le hmu1 hθ hW (β k)‖ +
              ‖faithOuterStep FF Θ hlam hmu0.le hmu1 hθ hW (β k) - βStar‖ := by
            rw [htri]; exact norm_add_le _ _
      _ ≤ ε k + ρ * ‖β k - βStar‖ := add_le_add (hinexact k) hexact_norm
      _ = ρ * ‖β k - βStar‖ + ε k := add_comm _ _
  let maj : ℕ → ℝ := Nat.rec ‖β 0 - βStar‖ (fun k acc => ρ * acc + ε k)
  have hmaj_ge : ∀ k : ℕ, ‖β k - βStar‖ ≤ maj k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact (hstep_norm k).trans (add_le_add_left (mul_le_mul_of_nonneg_left ih hρ_nonneg) (ε k))
  have hmaj_tendsto : Tendsto maj atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hη2 : 0 < η / 2 := half_pos hη
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt_one
    obtain ⟨N, hN⟩ := (hε_sum.hasSum.tendsto_sum_nat.eventually
      (Metric.ball_mem_nhds _ (mul_pos h1ρ (by linarith : 0 < η / 4)))).exists_forall_of_atTop
    have htail : ∀ m : ℕ, N ≤ m → ∑ j ∈ Finset.Ico N m, ε j < (1 - ρ) * (η / 2) := by
      intro m hm
      have h1 := hN m hm
      have h2 := hN N le_rfl
      rw [Real.dist_eq] at h1 h2
      have hsub : ∑ j ∈ Finset.range m, ε j - ∑ j ∈ Finset.range N, ε j =
          ∑ j ∈ Finset.Ico N m, ε j :=
        (Finset.sum_Ico_eq_sub _ hm).symm
      linarith [abs_lt.mp h1, abs_lt.mp h2]
    have hmaj_nonneg : ∀ k : ℕ, 0 ≤ maj k := by
      intro k
      induction k with
      | zero => exact norm_nonneg _
      | succ k ih => exact add_nonneg (mul_nonneg hρ_nonneg ih) (hε_nonneg k)
    have hmaj_after_N : ∀ m : ℕ,
        maj (N + m) ≤ ρ ^ m * maj N + ∑ j ∈ Finset.Ico N (N + m), ε j := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right N m)]
        have hρ_le_one : ρ ≤ 1 := hρ_lt_one.le
        have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Ico N (N + m), ε j :=
          Finset.sum_nonneg fun j _ => hε_nonneg j
        calc
          maj (N + m + 1) = ρ * maj (N + m) + ε (N + m) := rfl
          _ ≤ ρ * (ρ ^ m * maj N + ∑ j ∈ Finset.Ico N (N + m), ε j) + ε (N + m) :=
            add_le_add_left (mul_le_mul_of_nonneg_left ih hρ_nonneg) _
          _ ≤ ρ ^ (m + 1) * maj N + 1 * (∑ j ∈ Finset.Ico N (N + m), ε j) + ε (N + m) := by
            have : ρ * (∑ j ∈ Finset.Ico N (N + m), ε j) ≤
                1 * (∑ j ∈ Finset.Ico N (N + m), ε j) :=
              mul_le_mul_of_nonneg_right hρ_le_one hsum_nonneg
            calc
              ρ * (ρ ^ m * maj N + ∑ j ∈ Finset.Ico N (N + m), ε j) + ε (N + m)
                  = ρ ^ (m + 1) * maj N + ρ * (∑ j ∈ Finset.Ico N (N + m), ε j) + ε (N + m) := by
                    ring
              _ ≤ ρ ^ (m + 1) * maj N + 1 * (∑ j ∈ Finset.Ico N (N + m), ε j) + ε (N + m) := by
                linarith
          _ = ρ ^ (m + 1) * maj N + (∑ j ∈ Finset.Ico N (N + m), ε j + ε (N + m)) := by ring
    have hpow0 : Tendsto (fun m : ℕ => ρ ^ m * maj N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt_one).mul_const (maj N)
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hpow0 (η / 2) hη2
    refine ⟨N + M₀, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hmaj_nonneg k)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N M₀) hk)
    have hm_ge : M₀ ≤ m := by omega
    have h1 := hmaj_after_N m
    have h2 := hM₀ m hm_ge
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (pow_nonneg hρ_nonneg m) (hmaj_nonneg N))] at h2
    have h3 : ∑ j ∈ Finset.Ico N (N + m), ε j < η / 2 := by
      have ht := htail (N + m) (Nat.le_add_right N m)
      nlinarith
    linarith
  have hnorm0 : Tendsto (fun k : ℕ => ‖β k - βStar‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj_tendsto
      (fun _ => norm_nonneg _) hmaj_ge
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0

/-- One inner-DR-truncated outer step of nested Algorithm 1: applies `m` iterations of
`innerDRIter` starting from `u - δ ∇f(u)` with threshold parameter `δ λ μ`, then evaluates the
shadow projection `innerDRShadow`. -/
noncomputable def nestedInnerStep {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) (lam mu : ℝ) {θ_g W : ℝ}
    (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  innerDRShadow (constraintPolytope FF θ_g W)
    (nonempty_constraintPolytope FF hθ hW)
    (isClosed_constraintPolytope FF θ_g W)
    (convex_constraintPolytope FF θ_g W)
    (u - faithStepSize FF lam mu • smoothGrad FF Θ lam mu u)
    (innerDRIter (constraintPolytope FF θ_g W)
      (nonempty_constraintPolytope FF hθ hW)
      (isClosed_constraintPolytope FF θ_g W)
      (convex_constraintPolytope FF θ_g W)
      (faithStepSize FF lam mu * (lam * mu))
      (u - faithStepSize FF lam mu • smoothGrad FF Θ lam mu u) m)

/-- Coupled two-loop nested Algorithm 1 (, lines 557–589):
starting from `β^{(0)} = 0`, at outer step `k + 1` applies `nestedInnerStep` with `innerSteps k`
inner Douglas–Rachford iterations. -/
noncomputable def nestedFaithIter {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (innerSteps : ℕ → ℕ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | k + 1 =>
    nestedInnerStep FF Θ lam mu hθ hW (innerSteps k)
      (nestedFaithIter FF Θ hlam hmu0 hmu1 hθ hW innerSteps k)

/-- At `k = 0`, `nestedFaithIter` equals `0`. -/
@[simp]
theorem nestedFaithIter_zero {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (innerSteps : ℕ → ℕ) :
    nestedFaithIter FF Θ hlam hmu0 hmu1 hθ hW innerSteps 0 = 0 := rfl

/-- Step recurrence for `nestedFaithIter`. -/
@[simp]
theorem nestedFaithIter_succ {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (innerSteps : ℕ → ℕ) (k : ℕ) :
    nestedFaithIter FF Θ hlam hmu0 hmu1 hθ hW innerSteps (k + 1) =
      nestedInnerStep FF Θ lam mu hθ hW (innerSteps k)
        (nestedFaithIter FF Θ hlam hmu0 hmu1 hθ hW innerSteps k) := rfl

/-- Every iterate `β^{(k)}` generated by `nestedFaithIter` lies in the feasible polytope `𝒞`. -/
theorem nestedFaithIter_mem_polytope {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (innerSteps : ℕ → ℕ) (k : ℕ) :
    nestedFaithIter FF Θ hlam hmu0 hmu1 hθ hW innerSteps k ∈ constraintPolytope FF θ_g W := by
  cases k with
  | zero => exact zero_mem_constraintPolytope FF hθ hW
  | succ k =>
    exact innerDRShadow_mem (constraintPolytope FF θ_g W)
      (nonempty_constraintPolytope FF hθ hW)
      (isClosed_constraintPolytope FF θ_g W)
      (convex_constraintPolytope FF θ_g W) _ _

/-- Existence of a finite inner Douglas–Rachford iteration budget achieving error `≤ (1/2)^k`
at outer step `k` around any point `u`. -/
private theorem exists_innerDRShadow_dist_le {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    (k : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    ∃ m : ℕ,
      ‖nestedInnerStep FF Θ lam mu hθ hW m u -
          faithOuterStep FF Θ hlam hmu0 hmu1 hθ hW u‖ ≤
        (1 / 2 : ℝ) ^ k := by
  have hτ : 0 ≤ faithStepSize FF lam mu * (lam * mu) :=
    mul_nonneg (faithStepSize_pos FF hlam hmu1).le (mul_nonneg hlam.le hmu0)
  have htend := innerDRShadow_tendsto
    (nonempty_constraintPolytope FF hθ hW)
    (isClosed_constraintPolytope FF θ_g W)
    (convex_constraintPolytope FF θ_g W) hτ
    (u - faithStepSize FF lam mu • smoothGrad FF Θ lam mu u)
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend ((1 / 2 : ℝ) ^ k) (by positivity)
  refine ⟨m, ?_⟩
  simp only [dist_eq_norm] at hm
  exact (hm m le_rfl).le

/-- **Unified Finite-Inner-Iteration Convergence of Algorithm 1 (Theorem 3.1, lines 557–600)**:
for any `λ > 0`, `μ ∈ (0, 1)`, and `0 ≤ θ_g ≤ W`, there exists a finite inner-iteration schedule
`innerSteps : ℕ → ℕ` such that the coupled two-loop sequence `nestedFaithIter` converges in norm
to the unique global minimizer `β* ∈ 𝒞`. -/
theorem exists_nestedFaithIter_tendsto {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 < mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W) :
    ∃ innerSteps : ℕ → ℕ,
      Tendsto (nestedFaithIter FF Θ hlam hmu0.le hmu1 hθ hW innerSteps) atTop
        (𝓝 (faithMinimizer FF Θ hlam hmu0.le hmu1 hθ hW)) := by
  let chooseM : ℕ → EuclideanSpace ℝ (Fin d) → ℕ := fun k u =>
    (exists_innerDRShadow_dist_le FF Θ hlam hmu0.le hmu1 hθ hW k u).choose
  let β : ℕ → EuclideanSpace ℝ (Fin d) := Nat.rec 0 fun k u =>
    nestedInnerStep FF Θ lam mu hθ hW (chooseM k u) u
  let innerSteps : ℕ → ℕ := fun k => chooseM k (β k)
  have hiter_eq : ∀ k : ℕ,
      nestedFaithIter FF Θ hlam hmu0.le hmu1 hθ hW innerSteps k = β k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [nestedFaithIter_succ, ih]
  have hinexact : ∀ k : ℕ,
      ‖nestedFaithIter FF Θ hlam hmu0.le hmu1 hθ hW innerSteps (k + 1) -
          faithOuterStep FF Θ hlam hmu0.le hmu1 hθ hW
            (nestedFaithIter FF Θ hlam hmu0.le hmu1 hθ hW innerSteps k)‖ ≤
        (1 / 2 : ℝ) ^ k := by
    intro k
    rw [hiter_eq (k + 1), hiter_eq k]
    exact (exists_innerDRShadow_dist_le FF Θ hlam hmu0.le hmu1 hθ hW k (β k)).choose_spec
  refine ⟨innerSteps, inexactFaithOuterIter_tendsto FF Θ hlam hmu0 hmu1 hθ hW
    (fun _ => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hinexact⟩

/-- **Algorithm 1 Nested Stopping Criterion (`FAITH_arXiv.tex`, lines 552–554)**:
whenever a finite inner-iteration schedule `innerSteps : ℕ → ℕ` drives `nestedFaithIter` to a
limit `βStar`, for any `ε > 0` we eventually have `‖β^{(k+1)} - β^{(k)}‖_2 < ε`. -/
theorem exists_nested_stopping_criterion {M d : ℕ} (FF : Matrix (Fin M) (Fin d) ℝ)
    (Θ : EuclideanSpace ℝ (Fin M)) {lam mu θ_g W : ℝ}
    (hlam : 0 < lam) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W)
    {innerSteps : ℕ → ℕ} {βStar : EuclideanSpace ℝ (Fin d)}
    (htend : Tendsto (nestedFaithIter FF Θ hlam hmu0 hmu1 hθ hW innerSteps) atTop (𝓝 βStar)) :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        ‖nestedFaithIter FF Θ hlam hmu0 hmu1 hθ hW innerSteps (k + 1) -
          nestedFaithIter FF Θ hlam hmu0 hmu1 hθ hW innerSteps k‖ < ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
  refine ⟨K, fun k hk => ?_⟩
  have hk1 := hK (k + 1) (Nat.le_succ_of_le hk)
  have hk0 := hK k hk
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ βStar).trans_lt (by linarith)

/-! ### Non-Degenerate Joint-Hypothesis Witness -/

/-- Non-degenerate joint-hypothesis witness for `faithTraining_converges`: for `M = 2`, `d = 2`,
`FF = I₂`, `Θ = (2, 1)^T`, `λ = 1`, `μ = 1/2`, `θ_g = 1`, and `W = 4`, all hypotheses of
Theorem 3.1 hold, the global minimizer `β*` is strictly nonzero (`β* ≠ 0`), and `faithOuterIter`
converges in norm to `β*`. -/
theorem exists_nontrivial_faithTraining_witness :
    ∃ (M d : ℕ) (FF : Matrix (Fin M) (Fin d) ℝ) (Θ : EuclideanSpace ℝ (Fin M))
      (lam mu θ_g W : ℝ),
      0 < M ∧ 0 < d ∧ Nontrivial (EuclideanSpace ℝ (Fin d)) ∧
      ∃ (hlam : 0 < lam) (hmu0 : 0 < mu) (hmu1 : mu < 1) (hθ : 0 ≤ θ_g) (hW : θ_g ≤ W),
        faithMinimizer FF Θ hlam hmu0.le hmu1 hθ hW ≠ 0 ∧
        Tendsto (faithOuterIter FF Θ hlam hmu0.le hmu1 hθ hW) atTop
          (𝓝 (faithMinimizer FF Θ hlam hmu0.le hmu1 hθ hW)) := by
  let FF : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 1]
  have hlam : (0 : ℝ) < 1 := by norm_num
  have hmu0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hmu1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hθ : (0 : ℝ) ≤ 1 := by norm_num
  have hW : (1 : ℝ) ≤ 4 := by norm_num
  refine ⟨2, 2, FF, Θ, 1, 1 / 2, 1, 4, by norm_num, by norm_num, inferInstance,
    hlam, hmu0, hmu1, hθ, hW, ?_, faithTraining_converges FF Θ hlam hmu0 hmu1 hθ hW⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hv_mem : v ∈ constraintPolytope FF 1 4 := by
    rw [mem_constraintPolytope_iff]
    intro j
    fin_cases j <;> simp [FF, v, Matrix.one_apply]
    norm_num
  have hobj_v : faithCompositeObj FF Θ 1 (1 / 2) v = 7 / 4 := by
    rw [faithCompositeObj_def, smoothObj_def, l1Reg_def]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [FF, Θ, v, Matrix.one_apply]
    norm_num
  have hobj_0 : faithCompositeObj FF Θ 1 (1 / 2) 0 = 5 / 2 := by
    rw [faithCompositeObj_def, smoothObj_def, l1Reg_def]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [FF, Θ]
    norm_num
  intro hzero
  have hmin := faithMinimizer_isMinOn FF Θ hlam hmu0.le hmu1 hθ hW v hv_mem
  rw [hzero, hobj_0, hobj_v] at hmin
  norm_num at hmin

end Papers.arxiv_2210_06961
