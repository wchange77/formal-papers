module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Fochesato, Han Wang, Antonis
   Papachristodoulou, Paul Goulart, "Synthesis of safety certificates for discrete-time
   uncertain systems via convex optimization", arXiv:2505.08559,
   https://arxiv.org/abs/2505.08559. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.DistributionallyRobust.GaussianBuresQuadratic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2505_08559.FiniteHorizon
public import Papers.arxiv_2505_08559.InfiniteHorizon

import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Input Constraints and Distributional Ambiguity Extensions (`arXiv:2505.08559` §§4.1–4.2, App. B)

Formalizes input constraints (§4.1), Hausdorff disturbance-support inflation (§4.2 case i), and
Gelbrich/Bures–Frobenius distributional ambiguity (§4.2 case ii, App. B) from
Fochesato–Wang–Papachristodoulou–Goulart (`arXiv:2505.08559`):

## Main declarations

- `Papers.arxiv_2505_08559.polytopicInputSet`,
  `Papers.arxiv_2505_08559.inputConstraintLMI`,
  `Papers.arxiv_2505_08559.convex_setOf_inputConstraintLMI_nonneg`,
  `Papers.arxiv_2505_08559.linearFeedback_mem_polytopicInputSet_of_lmi`,
  `Papers.arxiv_2505_08559.linfInputSet`, `Papers.arxiv_2505_08559.linfInputMatrix`,
  `Papers.arxiv_2505_08559.linfInputSet_eq_polytopicInputSet`,
  `Papers.arxiv_2505_08559.linearFeedback_mem_linfInputSet_of_lmi`,
  `Papers.arxiv_2505_08559.l2BallInputSet`,
  `Papers.arxiv_2505_08559.linearFeedback_mem_l2BallInputSet_of_lmi`,
  `Papers.arxiv_2505_08559.prob_input_safe_of_prob_ellipsoid_safe`,
  `Papers.arxiv_2505_08559.prob_linearFeedback_in_polytopicInputSet_ge_of_isFinHorizonFeasible`,
  `Papers.arxiv_2505_08559.prob_linearFeedback_in_linfInputSet_ge_of_isFinHorizonFeasible`,
  `Papers.arxiv_2505_08559.prob_linearFeedback_in_l2BallInputSet_ge_of_isFinHorizonFeasible`.
- `Papers.arxiv_2505_08559.hausdorffEDist_ne_top_of_unitBallSupport_subset`,
  `Papers.arxiv_2505_08559.hausdorffDist_eq_sSup_infDist`,
  `Papers.arxiv_2505_08559.subset_closedBall_one_add_hausdorffDist`,
  `Papers.arxiv_2505_08559.unitBallSupport_add_smul_eq_closedBall`,
  `Papers.arxiv_2505_08559.mem_quadraticEllipsoid_iff_smul_sq`,
  `Papers.arxiv_2505_08559.linearFeedback_smul_eq`,
  `Papers.arxiv_2505_08559.isRobustInvariantStep_inflated_of_unitBall`,
  `Papers.arxiv_2505_08559.isRobustInfHorizonSafe_inflated_of_infHorizonInvarianceLMI`.
- `Papers.arxiv_2505_08559.IsRepairedGelbrichLMI`,
  `Papers.arxiv_2505_08559.convex_setOf_isRepairedGelbrichLMI`,
  `Papers.arxiv_2505_08559.IsGelbrichRobustCBF`,
  `Papers.arxiv_2505_08559.isGelbrichRobustCBF_iff_exists_isRepairedGelbrichLMI`,
  `Papers.arxiv_2505_08559.satisfiesStochasticCBF_of_isGelbrichRobustCBF`,
  `Papers.arxiv_2505_08559.finHorizon_convex_design_opt_gelbrich`,
  `Papers.arxiv_2505_08559.bures_frobenius_ambiguity_implication`,
  `Papers.arxiv_2505_08559.frobenius_robust_lmi_of_repaired_lmi`,
  `Papers.arxiv_2505_08559.exists_counterexample_unrepaired_frobenius_lmi`,
  `Papers.arxiv_2505_08559.exists_isRepairedGelbrichLMI_fin_two`.

## Source correspondence

In `sections_new/extensions.tex` (§§4.1–4.2) and
`sections_new/appendix_new2.tex` (Appendix B):
- `\label{lemma:input:constraint}`, `\label{eq:convex-lin-input}`: `polytopicInputSet`,
  `inputConstraintLMI`, `linearFeedback_mem_polytopicInputSet_of_lmi`.
- Infinity-norm & 2-norm input constraints (Lemma 4.2, §4.1): `linfInputSet`,
  `linfInputSet_eq_polytopicInputSet`, `l2BallInputSet`,
  `linearFeedback_mem_l2BallInputSet_of_lmi`,
  `prob_linearFeedback_in_polytopicInputSet_ge_of_isFinHorizonFeasible`,
  `prob_linearFeedback_in_linfInputSet_ge_of_isFinHorizonFeasible`,
  `prob_linearFeedback_in_l2BallInputSet_ge_of_isFinHorizonFeasible`.
- Hausdorff support inflation (§4.2 case i): `hausdorffDist_eq_sSup_infDist`,
  `subset_closedBall_one_add_hausdorffDist`, `unitBallSupport_add_smul_eq_closedBall`,
  `mem_quadraticEllipsoid_iff_smul_sq`,
  `isRobustInfHorizonSafe_inflated_of_infHorizonInvarianceLMI`.
- `\label{eq:ambiguity:set}`, `\label{eq:gelbrich:ref}`:
  `IsGelbrichRobustCBF`, `IsRepairedGelbrichLMI`, `convex_setOf_isRepairedGelbrichLMI`,
  `isGelbrichRobustCBF_iff_exists_isRepairedGelbrichLMI`,
  `finHorizon_convex_design_opt_gelbrich`.
- `\label{eq:relat}`, `\label{eq:robust:sigma}`: `bures_frobenius_ambiguity_implication`,
  `frobenius_robust_lmi_of_repaired_lmi`, `exists_counterexample_unrepaired_frobenius_lmi`.

## Formalization Notes

1. **Hausdorff rescaling (§4.2, `extensions.tex:80`)**: writes `\tilde{\Omega}^{-1} =
   (1 + d)^2 \Omega^{-1}` instead of `\tilde{\Omega} = (1 + d)^2 \Omega`
   (`mem_quadraticEllipsoid_iff_smul_sq`).
2. **Gelbrich LMI `\label{eq:gelbrich:ref}` (`extensions.tex:113-124`)**: writes `\rho` instead
   of `\rho^2`, omits `D`, sets `q_0 \ge 1 - \tilde{\beta} + \delta` with `q_0 I \succeq ...`,
   and uses `B^\top Y^\top`; repaired by `IsRepairedGelbrichLMI`.
3. **Frobenius LMI `\label{eq:robust:sigma}` (`appendix_new2.tex:77-81`)**: uses `S` in place of
   `S^{1/2}` and `\Omega - \nu I` with `\nu \ge \rho^2 / 2` in place of
   `\Omega - (\rho^2 / \nu) I` (`frobenius_robust_lmi_of_repaired_lmi`,
   `exists_counterexample_unrepaired_frobenius_lmi`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2505_08559
open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal InnerProductSpace MatrixOrder Pointwise

section PrivateHelpers

private lemma zero_le_fromBlocks_iff_of_posDef₂₂ {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] (X : Matrix m m ℝ) (B : Matrix m n ℝ) {C : Matrix n n ℝ} (hC : C.PosDef) :
    0 ≤ Matrix.fromBlocks X B Bᵀ C ↔ B * C⁻¹ * Bᵀ ≤ X := by
  have : Fintype m := Fintype.ofFinite m
  classical
  let _ : Invertible C := hC.isUnit.invertible
  have hB : Bᵀ = Bᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial B).symm
  rw [Matrix.le_iff, sub_zero, Matrix.le_iff, hB, hC.fromBlocks₂₂ X B, ← hB]

private lemma quadForm_fromBlocks {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m ℝ)
    (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) (u : m → ℝ) (v : n → ℝ) :
    (u ⊕ᵥ v) ⬝ᵥ Matrix.fromBlocks A B C D *ᵥ (u ⊕ᵥ v) =
      u ⬝ᵥ (A *ᵥ u + B *ᵥ v) + v ⬝ᵥ (C *ᵥ u + D *ᵥ v) := by
  rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

private lemma nonneg_of_isSymm_dotProduct {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hsym : M.IsSymm) (hquad : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ M *ᵥ v) : 0 ≤ M :=
  Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hsym, hquad⟩)

private lemma matrix_inv_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)

private lemma inv_smul_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) {c : ℝ} (hc : c ≠ 0) : (c • Ω)⁻¹ = c⁻¹ • Ω⁻¹ := by
  let _ : Invertible Ω := hΩ.isUnit.invertible
  exact Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ hc, one_smul, Matrix.mul_inv_of_invertible])

private lemma prob_closedLoopTraj_in_ellipsoid_ge_opt {ιx ιu ιw : Type*} [Fintype ιx]
    [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιw] [DecidableEq ιw] {Ωs : Type*}
    {mΩ : MeasurableSpace Ωs} {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) (Y : Matrix ιu ιx ℝ) {x₀ : EuclideanSpace ℝ ιx}
    {P : Measure Ωs} [IsProbabilityMeasure P] {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {c : ℝ≥0}
    (hw : IsDisturbanceLaw P w c) {β δ σ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : δ ≤ β)
    {T : ℕ} (hcbf : SatisfiesStochasticCBF A B D (linearFeedback Ω Y) x₀ P w hw.1 Ω β δ T)
    (hb0 : σ ≤ quadCBF Ω x₀) :
    1 - finHorizonOptAlpha β δ σ T ≤ P.real {ω | ∀ t ≤ T,
      closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) t ∈
        Matrix.quadraticEllipsoid 0 Ω} := by
  have hint : ∀ t ≤ T, Integrable (fun ω ↦
      ⟪closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) t, Ω⁻¹.toEuclideanLin
        (closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) t)⟫_ℝ) P :=
    fun t _ ↦ integrable_quadForm_closedLoopTraj_linearFeedback A B D Ω Y x₀ hw Ω⁻¹ t
  have hu : Measurable (linearFeedback Ω Y) :=
    ((Y * Ω⁻¹).toEuclideanLin.continuous_of_finiteDimensional).measurable
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hη : 1 < 1 / (1 - β) := by rw [one_lt_div h1β]; linarith
  by_cases hδ0 : δ < 0
  · have hge := prob_closedLoopTraj_in_ellipsoid_ge_geom hu hΩ hβ1 hδ hη le_rfl hint hcbf hb0
    rw [finHorizonAlphaBound_def] at hge
    simpa only [finHorizonOptAlpha_def, hδ0, true_or, ↓reduceIte,
      exitBoundAlpha1_eval_opt hβ0 hβ1 T] using hge
  · push Not at hδ0; by_cases hδβ : δ = β
    · subst δ
      have hge := prob_closedLoopTraj_in_ellipsoid_ge_geom hu hΩ hβ1 le_rfl hη le_rfl
        hint hcbf hb0
      have hnot : ¬ (β < 0 ∨ 1 / (1 - β) < 1 / (1 - (β - β))) := by
        push Not; exact ⟨hβ0.le, by simpa [sub_self, sub_zero, div_one] using hη.le⟩
      rw [finHorizonAlphaBound_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, sub_self,
        exitBoundAlpha2_zero_left] at hge
      simpa only [finHorizonOptAlpha_def, not_lt_of_ge hβ0.le, ↓reduceIte, sub_add_cancel,
        one_pow, mul_one] using hge
    · have hψ0 : 0 < β - δ := sub_pos.mpr (lt_of_le_of_ne hδ hδβ)
      have hψ1 : β - δ < 1 := by linarith
      have hη1 : 1 < 1 / (1 - (β - δ)) := by rw [one_lt_div (sub_pos.mpr hψ1)]; linarith
      have hge := prob_closedLoopTraj_in_ellipsoid_ge_geom hu hΩ hβ1 hδ hη1
        (one_div_le_one_div_of_le h1β (by linarith)) hint hcbf hb0
      have hnot : ¬ (δ < 0 ∨ 1 / (1 - (β - δ)) < 1 / (1 - (β - δ))) := by
        push Not; exact ⟨hδ0, le_rfl⟩
      rw [finHorizonAlphaBound_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
        exitBoundAlpha2_eval_opt hψ0 hψ1 T] at hge
      simpa only [finHorizonOptAlpha_def, not_lt_of_ge hδ0, ↓reduceIte,
        show 1 - (β - δ) = 1 - β + δ by ring] using hge

end PrivateHelpers

/-! ### 1. Input Constraints -/
section InputConstraints

/-- **Polytopic input constraint set**: `{u ∈ ℝ^m | ∀ i, H_i u ≤ h_i}`. -/
def polytopicInputSet {ιu : Type*} [Fintype ιu] {k : ℕ}
    (H : Matrix (Fin k) ιu ℝ) (h : Fin k → ℝ) : Set (EuclideanSpace ℝ ιu) :=
  {u | ∀ i, H i ⬝ᵥ u.ofLp ≤ h i}
/-- Definitional expansion of `polytopicInputSet`. -/
lemma polytopicInputSet_def {ιu : Type*} [Fintype ιu] {k : ℕ} (H : Matrix (Fin k) ιu ℝ)
    (h : Fin k → ℝ) : polytopicInputSet H h = {u | ∀ i, H i ⬝ᵥ u.ofLp ≤ h i} := rfl
/-- Membership characterization for `polytopicInputSet`. -/
@[simp, grind =] lemma mem_polytopicInputSet_iff {ιu : Type*} [Fintype ιu] {k : ℕ}
    {H : Matrix (Fin k) ιu ℝ} {h : Fin k → ℝ} {u : EuclideanSpace ℝ ιu} :
    u ∈ polytopicInputSet H h ↔ ∀ i, H i ⬝ᵥ u.ofLp ≤ h i := Iff.rfl

/-- Block LMI certifying `H_i (Y Ω⁻¹ x) ≤ h_i` over the quadratic CBF ellipsoid. -/
def inputConstraintLMI {ιx ιu : Type*} [DecidableEq ιx] [Fintype ιu] {k : ℕ} (Ω : Matrix ιx ιx ℝ)
    (Y : Matrix ιu ιx ℝ) (H : Matrix (Fin k) ιu ℝ) (h : Fin k → ℝ) (lam : ℝ) (i : Fin k) :
    Matrix ((ιx ⊕ Unit) ⊕ (ιx ⊕ Unit)) ((ιx ⊕ Unit) ⊕ (ιx ⊕ Unit)) ℝ :=
  let Hi : Matrix Unit ιu ℝ := Matrix.replicateRow Unit (H i)
  Matrix.fromBlocks
    (Matrix.fromBlocks Ω (Yᵀ * Hiᵀ) (Hi * Y) ((2 * lam * h i) • (1 : Matrix Unit Unit ℝ)))
    (Matrix.fromBlocks 0 0 0 (lam • (1 : Matrix Unit Unit ℝ)))
    (Matrix.fromBlocks 0 0 0 (lam • (1 : Matrix Unit Unit ℝ)))ᵀ
    (1 : Matrix (ιx ⊕ Unit) (ιx ⊕ Unit) ℝ)
/-- Definitional expansion of `inputConstraintLMI`. -/
lemma inputConstraintLMI_def {ιx ιu : Type*} [DecidableEq ιx] [Fintype ιu] {k : ℕ}
    (Ω : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ) (H : Matrix (Fin k) ιu ℝ) (h : Fin k → ℝ)
    (lam : ℝ) (i : Fin k) :
    inputConstraintLMI Ω Y H h lam i = Matrix.fromBlocks
      (Matrix.fromBlocks Ω (Yᵀ * (Matrix.replicateRow Unit (H i))ᵀ)
        (Matrix.replicateRow Unit (H i) * Y) ((2 * lam * h i) • (1 : Matrix Unit Unit ℝ)))
      (Matrix.fromBlocks 0 0 0 (lam • (1 : Matrix Unit Unit ℝ)))
      (Matrix.fromBlocks 0 0 0 (lam • (1 : Matrix Unit Unit ℝ)))ᵀ
      (1 : Matrix (ιx ⊕ Unit) (ιx ⊕ Unit) ℝ) := rfl

/-- When `Ω` is symmetric, `inputConstraintLMI Ω Y H h lam i` is symmetric. -/
theorem inputConstraintLMI_isSymm {ιx ιu : Type*} [DecidableEq ιx] [Fintype ιu] {k : ℕ}
    {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.IsSymm) (Y : Matrix ιu ιx ℝ) (H : Matrix (Fin k) ιu ℝ)
    (h : Fin k → ℝ) (lam : ℝ) (i : Fin k) : (inputConstraintLMI Ω Y H h lam i).IsSymm := by
  ext ((a | ⟨⟩) | (a | ⟨⟩)) ((b | ⟨⟩) | (b | ⟨⟩)) <;>
    simp only [inputConstraintLMI_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
      Matrix.zero_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.replicateRow_apply,
      smul_eq_mul] <;>
    first | rfl | exact hΩ.apply _ _ | exact isHermitian_one.isSymm.apply _ _ | simp only [mul_comm]

/-- Joint convexity of `0 ≤ inputConstraintLMI Ω Y H h lam i` in `(Ω, Y, lam)`. -/
theorem convex_setOf_inputConstraintLMI_nonneg {ιx ιu : Type*} [DecidableEq ιx] [Fintype ιu]
    {k : ℕ} (H : Matrix (Fin k) ιu ℝ) (h : Fin k → ℝ) (i : Fin k) :
    Convex ℝ {p : Matrix ιx ιx ℝ × Matrix ιu ιx ℝ × ℝ |
      0 ≤ inputConstraintLMI p.1 p.2.1 H h p.2.2 i} := by
  rintro ⟨Ω₁, Y₁, lam₁⟩ h₁ ⟨Ω₂, Y₂, lam₂⟩ h₂ a b ha hb hab
  change 0 ≤ inputConstraintLMI (a • Ω₁ + b • Ω₂) (a • Y₁ + b • Y₂) H h (a * lam₁ + b * lam₂) i
  have hcomb :
      inputConstraintLMI (a • Ω₁ + b • Ω₂) (a • Y₁ + b • Y₂) H h (a * lam₁ + b * lam₂) i =
      a • inputConstraintLMI Ω₁ Y₁ H h lam₁ i + b • inputConstraintLMI Ω₂ Y₂ H h lam₂ i := by
    ext ((r | ⟨⟩) | (r | ⟨⟩)) ((c | ⟨⟩) | (c | ⟨⟩)) <;>
      simp only [inputConstraintLMI_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.transpose_apply, Matrix.mul_add, Matrix.add_mul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_add, Matrix.transpose_smul,
        smul_eq_mul, mul_zero, add_zero, Matrix.one_apply] <;>
      split_ifs <;> linarith
  rw [hcomb, Matrix.nonneg_iff_posSemidef]
  exact (Matrix.LE.le.posSemidef h₁ |>.smul ha).add (Matrix.LE.le.posSemidef h₂ |>.smul hb)

/-- **Polytopic input LMI soundness**: `Ω.PosDef`, `0 < lam`, and `0 ≤ inputConstraintLMI` imply
`linearFeedback Ω Y x ∈ polytopicInputSet H h` for all `x ∈ Matrix.quadraticEllipsoid 0 Ω`. -/
theorem linearFeedback_mem_polytopicInputSet_of_lmi {ιx ιu : Type*} [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] {k : ℕ} {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) {Y : Matrix ιu ιx ℝ}
    {H : Matrix (Fin k) ιu ℝ} {h : Fin k → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hLMI : ∀ i, 0 ≤ inputConstraintLMI Ω Y H h lam i) {x : EuclideanSpace ℝ ιx}
    (hx : x ∈ Matrix.quadraticEllipsoid 0 Ω) : linearFeedback Ω Y x ∈ polytopicInputSet H h := by
  let _ : Invertible Ω := hΩ.isUnit.invertible
  rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero] at hx
  rw [mem_polytopicInputSet_iff]; intro i
  let Hi : Matrix Unit ιu ℝ := Matrix.replicateRow Unit (H i)
  let h11 : Matrix (ιx ⊕ Unit) (ιx ⊕ Unit) ℝ :=
    Matrix.fromBlocks Ω (Yᵀ * Hiᵀ) (Hi * Y) ((2 * lam * h i) • (1 : Matrix Unit Unit ℝ))
  let h12 : Matrix (ιx ⊕ Unit) (ιx ⊕ Unit) ℝ := Matrix.fromBlocks 0 0 0 (lam • 1)
  have hschur := (zero_le_fromBlocks_iff_of_posDef₂₂ h11 h12 Matrix.PosDef.one).mp
    (by simpa only [inputConstraintLMI_def] using hLMI i)
  have hsub_eq : h11 - h12 * (1 : Matrix (ιx ⊕ Unit) (ιx ⊕ Unit) ℝ)⁻¹ * h12ᵀ = Matrix.fromBlocks
      Ω (Yᵀ * Hiᵀ) (Hi * Y) ((2 * lam * h i - lam ^ 2) • (1 : Matrix Unit Unit ℝ)) := by
    rw [matrix_inv_one, Matrix.mul_one]
    have h12T : h12ᵀ = h12 := by ext (a | ⟨⟩) (b | ⟨⟩) <;> simp [h12]
    rw [h12T, Matrix.fromBlocks_multiply]; ext (a | ⟨⟩) (b | ⟨⟩) <;> simp [h11, sub_smul, sq]
  let u : ιx → ℝ := (-lam) • (Ω⁻¹ *ᵥ x.ofLp); let c : Unit → ℝ := fun _ ↦ 1
  have hquad := (Matrix.le_iff.mp hschur).dotProduct_mulVec_nonneg (u ⊕ᵥ c)
  rw [star_trivial, hsub_eq, quadForm_fromBlocks, dotProduct_add, dotProduct_add] at hquad
  have hsym : (Ω⁻¹ *ᵥ x.ofLp) ⬝ᵥ x.ofLp = x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΩ.inv.isHermitian.isSymm.eq,
      dotProduct_comm]
  have huΩu : u ⬝ᵥ Ω *ᵥ u = lam ^ 2 * (x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp) := by
    simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec, hsym]; ring
  have hHc : Hiᵀ *ᵥ c = H i := by ext j; simp [Hi, c, Matrix.mulVec, dotProduct]
  have huYH : u ⬝ᵥ (Yᵀ * Hiᵀ) *ᵥ c = -lam * (H i ⬝ᵥ (linearFeedback Ω Y x).ofLp) := by
    rw [← Matrix.mulVec_mulVec, hHc, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm, linearFeedback_ofLp, ← Matrix.mulVec_mulVec]
    simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hcHY : c ⬝ᵥ (Hi * Y) *ᵥ u = u ⬝ᵥ (Yᵀ * Hiᵀ) *ᵥ c := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
      dotProduct_comm]
  have hcc : c ⬝ᵥ ((2 * lam * h i - lam ^ 2) • (1 : Matrix Unit Unit ℝ)) *ᵥ c =
      2 * lam * h i - lam ^ 2 := by simp [c, Matrix.smul_mulVec, dotProduct]
  rw [huΩu, hcHY, huYH, hcc] at hquad
  have hfac : 0 ≤ lam * (2 * (h i - H i ⬝ᵥ (linearFeedback Ω Y x).ofLp) -
      lam * (1 - x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp)) := by linarith
  nlinarith [nonneg_of_mul_nonneg_right hfac hlam, sub_nonneg.mpr hx]

/-- **Infinity-norm box input constraint set**: `{u ∈ ℝ^m | ∀ i, |u_i| ≤ ubar}`. -/
def linfInputSet {ιu : Type*} (ubar : ℝ) : Set (EuclideanSpace ℝ ιu) := {u | ∀ i, |u i| ≤ ubar}
/-- Definitional expansion of `linfInputSet`. -/
lemma linfInputSet_def {ιu : Type*} (ubar : ℝ) :
    linfInputSet (ιu := ιu) ubar = {u | ∀ i, |u i| ≤ ubar} := rfl
/-- Membership characterization for `linfInputSet`. -/
@[simp, grind =] lemma mem_linfInputSet_iff {ιu : Type*} {ubar : ℝ} {u : EuclideanSpace ℝ ιu} :
    u ∈ linfInputSet ubar ↔ ∀ i, |u i| ≤ ubar := Iff.rfl

/-- Canonical bijection `Fin 2 × ιu ≃ Fin (2 * Fintype.card ιu)` indexing signed box rows. -/
def linfInputEquiv (ιu : Type*) [Fintype ιu] : Fin 2 × ιu ≃ Fin (2 * Fintype.card ιu) :=
  (Equiv.prodCongrRight fun _ ↦ Fintype.equivFin ιu).trans finProdFinEquiv

/-- Matrix encoding the signed coordinate rows `± e_j` of the infinity-norm input box. -/
def linfInputMatrix (ιu : Type*) [Fintype ιu] [DecidableEq ιu] :
    Matrix (Fin (2 * Fintype.card ιu)) ιu ℝ := Matrix.of fun idx j ↦
  let p := (linfInputEquiv ιu).symm idx
  if p.1 = 0 then (if p.2 = j then 1 else 0) else (if p.2 = j then -1 else 0)

/-- Exact representation of `linfInputSet ubar` as a `polytopicInputSet`. -/
theorem linfInputSet_eq_polytopicInputSet {ιu : Type*} [Fintype ιu] [DecidableEq ιu] (ubar : ℝ) :
    linfInputSet (ιu := ιu) ubar = polytopicInputSet (linfInputMatrix ιu) (fun _ ↦ ubar) := by
  have hrow (s : Fin 2) (j : ιu) (u : EuclideanSpace ℝ ιu) :
      linfInputMatrix ιu (linfInputEquiv ιu (s, j)) ⬝ᵥ u.ofLp = if s = 0 then u j else -u j := by
    simp only [linfInputMatrix, dotProduct, Matrix.of_apply, (linfInputEquiv ιu).symm_apply_apply]
    by_cases hs : s = 0 <;> simp [hs, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq]
  ext u; rw [mem_linfInputSet_iff, mem_polytopicInputSet_iff]; constructor
  · intro hu idx; obtain ⟨⟨s, j⟩, rfl⟩ := (linfInputEquiv ιu).surjective idx
    rw [hrow s j u]; have habs := abs_le.mp (hu j); split_ifs <;> linarith [habs.1, habs.2]
  · intro hu j; have h0 := hu (linfInputEquiv ιu (0, j)); have h1 := hu (linfInputEquiv ιu (1, j))
    rw [hrow 0 j u] at h0; rw [hrow 1 j u] at h1
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one] at h0 h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Infinity-norm input LMI soundness**: specialization of polytopic LMI to `linfInputSet`. -/
theorem linearFeedback_mem_linfInputSet_of_lmi {ιx ιu : Type*} [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [DecidableEq ιu] {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) {Y : Matrix ιu ιx ℝ}
    {ubar lam : ℝ} (hlam : 0 < lam)
    (hLMI : ∀ i, 0 ≤ inputConstraintLMI Ω Y (linfInputMatrix ιu) (fun _ ↦ ubar) lam i)
    {x : EuclideanSpace ℝ ιx} (hx : x ∈ Matrix.quadraticEllipsoid 0 Ω) :
    linearFeedback Ω Y x ∈ linfInputSet ubar := by
  rw [linfInputSet_eq_polytopicInputSet]
  exact linearFeedback_mem_polytopicInputSet_of_lmi hΩ hlam hLMI hx

/-- **Euclidean quadratic input constraint set**: `{u ∈ ℝ^m | uᵀ u ≤ ubar}`. -/
def l2BallInputSet {ιu : Type*} [Fintype ιu] (ubar : ℝ) : Set (EuclideanSpace ℝ ιu) :=
  {u | u.ofLp ⬝ᵥ u.ofLp ≤ ubar}
/-- Definitional expansion of `l2BallInputSet`. -/
lemma l2BallInputSet_def {ιu : Type*} [Fintype ιu] (ubar : ℝ) :
    l2BallInputSet (ιu := ιu) ubar = {u | u.ofLp ⬝ᵥ u.ofLp ≤ ubar} := rfl
/-- Membership characterization for `l2BallInputSet`. -/
@[simp, grind =] lemma mem_l2BallInputSet_iff {ιu : Type*} [Fintype ιu] {ubar : ℝ}
    {u : EuclideanSpace ℝ ιu} : u ∈ l2BallInputSet ubar ↔ u.ofLp ⬝ᵥ u.ofLp ≤ ubar := Iff.rfl

/-- **Euclidean `ℓ²`-norm input LMI soundness**: `Ω.PosDef`, `0 < ubar`, and
`0 ≤ fromBlocks Ω Yᵀ Y (ubar • 1)` imply `linearFeedback Ω Y x ∈ l2BallInputSet ubar` on
`Matrix.quadraticEllipsoid 0 Ω`. -/
theorem linearFeedback_mem_l2BallInputSet_of_lmi {ιx ιu : Type*} [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [DecidableEq ιu] {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) {Y : Matrix ιu ιx ℝ}
    {ubar : ℝ} (hubar : 0 < ubar) (hLMI : 0 ≤ Matrix.fromBlocks Ω Yᵀ Y (ubar • 1))
    {x : EuclideanSpace ℝ ιx} (hx : x ∈ Matrix.quadraticEllipsoid 0 Ω) :
    linearFeedback Ω Y x ∈ l2BallInputSet ubar := by
  let _ : Invertible Ω := hΩ.isUnit.invertible
  have hschur := (zero_le_fromBlocks_iff_of_posDef₂₂ Ω Yᵀ (Matrix.PosDef.one.smul hubar)).mp
    (by simpa only [Matrix.transpose_transpose] using hLMI)
  rw [Matrix.transpose_transpose, inv_smul_of_posDef Matrix.PosDef.one hubar.ne', matrix_inv_one,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at hschur
  have hle0 : ubar⁻¹ • (Yᵀ * Y) - Ω ≤ 0 := by
    rw [Matrix.le_iff] at hschur ⊢; simpa only [zero_sub, neg_sub] using hschur
  have hcong := Matrix.transpose_mul_mul_le_zero_of_le_zero hle0 Ω⁻¹
  rw [show (Ω⁻¹)ᵀ * (ubar⁻¹ • (Yᵀ * Y) - Ω) * Ω⁻¹ = ubar⁻¹ • ((Y * Ω⁻¹)ᵀ * (Y * Ω⁻¹)) - Ω⁻¹ by
    rw [hΩ.inv.isHermitian.isSymm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.inv_mul_of_invertible, Matrix.one_mul, Matrix.transpose_mul,
      hΩ.inv.isHermitian.isSymm.eq]; simp only [Matrix.mul_assoc]] at hcong
  have hquad := Matrix.dotProduct_mulVec_nonpos_of_le_zero hcong x.ofLp
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    show x.ofLp ⬝ᵥ ((Y * Ω⁻¹)ᵀ * (Y * Ω⁻¹)) *ᵥ x.ofLp =
      (linearFeedback Ω Y x).ofLp ⬝ᵥ (linearFeedback Ω Y x).ofLp by
      rw [linearFeedback_ofLp, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]] at hquad
  rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero] at hx; rw [mem_l2BallInputSet_iff]
  have hres := mul_le_mul_of_nonneg_left (by linarith :
    ubar⁻¹ * ((linearFeedback Ω Y x).ofLp ⬝ᵥ (linearFeedback Ω Y x).ofLp) ≤ 1) hubar.le
  rwa [← mul_assoc, mul_inv_cancel₀ hubar.ne', one_mul, mul_one] at hres

/-- **Finite-horizon probabilistic input safety**: ellipsoid safety up to horizon `T` at level
`1 - alpha` transfers to input safety whenever `u` maps the ellipsoid into `𝒰`. -/
theorem prob_input_safe_of_prob_ellipsoid_safe {ιx ιu : Type*} [Fintype ιx] [DecidableEq ιx]
    {Ωs : Type*} {mΩ : MeasurableSpace Ωs} {P : Measure Ωs} [IsFiniteMeasure P]
    {x : ℕ → Ωs → EuclideanSpace ℝ ιx} {u : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu}
    {Ω : Matrix ιx ιx ℝ} {𝒰 : Set (EuclideanSpace ℝ ιu)} {T : ℕ} {alpha : ℝ}
    (himp : ∀ z ∈ Matrix.quadraticEllipsoid 0 Ω, u z ∈ 𝒰)
    (hsafe : 1 - alpha ≤ P.real {ω | ∀ t ≤ T, x t ω ∈ Matrix.quadraticEllipsoid 0 Ω}) :
    1 - alpha ≤ P.real {ω | ∀ t ≤ T, u (x t ω) ∈ 𝒰} :=
  hsafe.trans (measureReal_mono (fun _ hω t ht ↦ himp _ (hω t ht)) (measure_ne_top P _))

/-- Combined finite-horizon co-design and polytopic input-constraint probability guarantee at
`1 - finHorizonOptAlpha β δ σ T`. -/
theorem prob_linearFeedback_in_polytopicInputSet_ge_of_isFinHorizonFeasible
    {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιw] [DecidableEq ιw] {q k : ℕ} {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {R : Matrix ιx ιx ℝ}
    {a : Fin q → ιx → ℝ} {H : Matrix (Fin k) ιu ℝ} {h : Fin k → ℝ}
    {β δ σ lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : δ ≤ β) (hlam : 0 < lam)
    {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ} {P : Measure Ωs} [IsProbabilityMeasure P]
    {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {c : ℝ≥0} (hw : IsDisturbanceLaw P w c)
    (hFeas : IsFinHorizonFeasible A B D R (disturbanceCov P w) a β δ Ω Y)
    (hIn : ∀ i, 0 ≤ inputConstraintLMI Ω Y H h lam i) (T : ℕ) :
    ∀ x₀ ∈ ellipsoidalInitSet R σ, 1 - finHorizonOptAlpha β δ σ T ≤ P.real {ω | ∀ t ≤ T,
      linearFeedback Ω Y (closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun j ↦ w j ω) t) ∈
        polytopicInputSet H h} := fun x₀ hx₀ ↦
  prob_input_safe_of_prob_ellipsoid_safe
    (fun _ hz ↦ linearFeedback_mem_polytopicInputSet_of_lmi hFeas.1 hlam hIn hz)
    (prob_closedLoopTraj_in_ellipsoid_ge_opt hFeas.1 Y hw hβ0 hβ1 hδ
      (satisfiesStochasticCBF_of_isFinHorizonFeasible hw hFeas x₀ T)
      (quadCBF_ge_of_fromBlocks_le hFeas.1 hFeas.2.2.2.1 hx₀))

/-- Combined finite-horizon co-design and infinity-norm input-box safety probability guarantee at
`1 - finHorizonOptAlpha β δ σ T`. -/
theorem prob_linearFeedback_in_linfInputSet_ge_of_isFinHorizonFeasible
    {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιw] [DecidableEq ιw] {q : ℕ} {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {R : Matrix ιx ιx ℝ}
    {a : Fin q → ιx → ℝ} {β δ σ ubar lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : δ ≤ β)
    (hlam : 0 < lam) {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ} {P : Measure Ωs}
    [IsProbabilityMeasure P] {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {c : ℝ≥0}
    (hw : IsDisturbanceLaw P w c)
    (hFeas : IsFinHorizonFeasible A B D R (disturbanceCov P w) a β δ Ω Y)
    (hIn : ∀ i, 0 ≤ inputConstraintLMI Ω Y (linfInputMatrix ιu) (fun _ ↦ ubar) lam i) (T : ℕ) :
    ∀ x₀ ∈ ellipsoidalInitSet R σ, 1 - finHorizonOptAlpha β δ σ T ≤ P.real {ω | ∀ t ≤ T,
      linearFeedback Ω Y (closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun j ↦ w j ω) t) ∈
        linfInputSet ubar} := fun x₀ hx₀ ↦
  prob_input_safe_of_prob_ellipsoid_safe
    (fun _ hz ↦ linearFeedback_mem_linfInputSet_of_lmi hFeas.1 hlam hIn hz)
    (prob_closedLoopTraj_in_ellipsoid_ge_opt hFeas.1 Y hw hβ0 hβ1 hδ
      (satisfiesStochasticCBF_of_isFinHorizonFeasible hw hFeas x₀ T)
      (quadCBF_ge_of_fromBlocks_le hFeas.1 hFeas.2.2.2.1 hx₀))

/-- Combined finite-horizon co-design and Euclidean `ℓ²`-ball input-constraint safety probability
guarantee at `1 - finHorizonOptAlpha β δ σ T`. -/
theorem prob_linearFeedback_in_l2BallInputSet_ge_of_isFinHorizonFeasible
    {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιw] [DecidableEq ιw] {q : ℕ} {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {R : Matrix ιx ιx ℝ}
    {a : Fin q → ιx → ℝ} {β δ σ ubar : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : δ ≤ β)
    (hubar : 0 < ubar) {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ} {P : Measure Ωs}
    [IsProbabilityMeasure P] {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {c : ℝ≥0}
    (hw : IsDisturbanceLaw P w c)
    (hFeas : IsFinHorizonFeasible A B D R (disturbanceCov P w) a β δ Ω Y)
    (hIn : 0 ≤ Matrix.fromBlocks Ω Yᵀ Y (ubar • 1)) (T : ℕ) :
    ∀ x₀ ∈ ellipsoidalInitSet R σ, 1 - finHorizonOptAlpha β δ σ T ≤ P.real {ω | ∀ t ≤ T,
      linearFeedback Ω Y (closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun j ↦ w j ω) t) ∈
        l2BallInputSet ubar} := fun x₀ hx₀ ↦
  prob_input_safe_of_prob_ellipsoid_safe
    (fun _ hz ↦ linearFeedback_mem_l2BallInputSet_of_lmi hFeas.1 hubar hIn hz)
    (prob_closedLoopTraj_in_ellipsoid_ge_opt hFeas.1 Y hw hβ0 hβ1 hδ
      (satisfiesStochasticCBF_of_isFinHorizonFeasible hw hFeas x₀ T)
      (quadCBF_ge_of_fromBlocks_le hFeas.1 hFeas.2.2.2.1 hx₀))

/-- Non-vacuity witness on two-dimensional state and input spaces: polytopic and Euclidean input
constraint LMIs are jointly feasible at `(Ω = 1, Y = -(1/2) • 1)`. -/
theorem exists_inputConstraintLMI_fin_two :
    ∃ (Ω Y H : Matrix (Fin 2) (Fin 2) ℝ) (h : Fin 2 → ℝ) (lam : ℝ),
      Ω.PosDef ∧ 0 < lam ∧ (∀ i, 0 ≤ inputConstraintLMI Ω Y H h lam i) ∧
      0 ≤ Matrix.fromBlocks Ω Yᵀ Y (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨1, -(1 / 2 : ℝ) • 1, 1, fun _ ↦ 1, 1, Matrix.PosDef.one, zero_lt_one,
    fun i ↦ nonneg_of_isSymm_dotProduct
      (inputConstraintLMI_isSymm isHermitian_one.isSymm _ _ _ _ _) fun v ↦ ?_, ?_⟩
  · fin_cases i <;>
      · simp only [dotProduct, mulVec, inputConstraintLMI_def, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.transpose_apply, Matrix.zero_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.replicateRow_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_sum_type,
          Fintype.sum_unique, Fin.sum_univ_two, Fin.isValue]; norm_num
        nlinarith [sq_nonneg (v (.inl (.inr ())) + v (.inr (.inr ()))),
          sq_nonneg (2 * v (.inl (.inr ())) - v (.inl (.inl 0))),
          sq_nonneg (2 * v (.inl (.inr ())) - v (.inl (.inl 1))),
          sq_nonneg (v (.inl (.inl 0))), sq_nonneg (v (.inl (.inl 1))),
          sq_nonneg (v (.inr (.inl 0))), sq_nonneg (v (.inr (.inl 1)))]
  · rw [show Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) (-(1 / 2 : ℝ) • 1)ᵀ
        (-(1 / 2 : ℝ) • 1) 1 = Matrix.fromBlocks 1 (-(1 / 2 : ℝ) • 1) (-(1 / 2 : ℝ) • 1)ᵀ 1 by
        simp only [Matrix.transpose_smul, Matrix.transpose_one],
      zero_le_fromBlocks_iff_of_posDef₂₂ 1 (-(1 / 2 : ℝ) • 1) Matrix.PosDef.one]
    simp only [matrix_inv_one, Matrix.mul_one, Matrix.mul_smul, Matrix.transpose_smul,
      Matrix.transpose_one, smul_smul, Matrix.le_iff]
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) - (-(1 / 2 : ℝ) * -(1 / 2 : ℝ)) • 1 =
      (3 / 4 : ℝ) • 1 by
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring]
    exact Matrix.PosDef.one.posSemidef.smul (by norm_num)

end InputConstraints

/-! ### 2. Distributional Ambiguity Case (i): Hausdorff Support Inflation -/
section HausdorffInflation

/-- If `unitBallSupport ιw ⊆ W` and `W` is bounded, `hausdorffEDist W (unitBallSupport ιw)` is
finite. -/
theorem hausdorffEDist_ne_top_of_unitBallSupport_subset {ιw : Type*} [Fintype ιw]
    {W : Set (EuclideanSpace ℝ ιw)} (hsub : unitBallSupport ιw ⊆ W) (hW : Bornology.IsBounded W) :
    Metric.hausdorffEDist W (unitBallSupport ιw) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨0, hsub (by simp [unitBallSupport_def])⟩
    ⟨0, by simp [unitBallSupport_def]⟩ hW
    (by rw [unitBallSupport_def]; exact Metric.isBounded_closedBall)

/-- When `unitBallSupport ιw ⊆ W` and `W` is bounded, the Hausdorff distance to the unit ball
reduces to the supremum of point-to-ball distances over `W`. -/
theorem hausdorffDist_eq_sSup_infDist {ιw : Type*} [Fintype ιw]
    {W : Set (EuclideanSpace ℝ ιw)} (hsub : unitBallSupport ιw ⊆ W) (hW : Bornology.IsBounded W) :
    Metric.hausdorffDist W (unitBallSupport ιw) =
      sSup ((fun w ↦ Metric.infDist w (unitBallSupport ιw)) '' W) := by
  have hfin := hausdorffEDist_ne_top_of_unitBallSupport_subset hsub hW
  have hne : ((fun w ↦ Metric.infDist w (unitBallSupport ιw)) '' W).Nonempty :=
    ⟨Metric.infDist 0 (unitBallSupport ιw), 0, hsub (by simp [unitBallSupport_def]), rfl⟩
  have hbdd : BddAbove ((fun w ↦ Metric.infDist w (unitBallSupport ιw)) '' W) :=
    ⟨Metric.hausdorffDist W (unitBallSupport ιw), by
      rintro _ ⟨w, hw, rfl⟩; exact Metric.infDist_le_hausdorffDist_of_mem hw hfin⟩
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨w, hw, hEq⟩ ↦
    hEq ▸ Metric.infDist_le_hausdorffDist_of_mem hw hfin)
  have h0_le : 0 ≤ sSup ((fun w ↦ Metric.infDist w (unitBallSupport ιw)) '' W) :=
    le_csSup_of_le hbdd ⟨0, hsub (by simp [unitBallSupport_def]), rfl⟩ Metric.infDist_nonneg
  refine Metric.hausdorffDist_le_of_infDist h0_le (fun w hw ↦ le_csSup hbdd ⟨w, hw, rfl⟩)
    fun u hu ↦ ?_
  rw [Metric.infDist_zero_of_mem (hsub hu)]; exact h0_le

/-- **Hausdorff support inflation bound**: `unitBallSupport ιw ⊆ W` and `IsBounded W` imply
`W ⊆ Metric.closedBall 0 (1 + Metric.hausdorffDist W (unitBallSupport ιw))`. -/
theorem subset_closedBall_one_add_hausdorffDist {ιw : Type*} [Fintype ιw]
    {W : Set (EuclideanSpace ℝ ιw)} (hsub : unitBallSupport ιw ⊆ W) (hW : Bornology.IsBounded W) :
    W ⊆ Metric.closedBall (0 : EuclideanSpace ℝ ιw)
      (1 + Metric.hausdorffDist W (unitBallSupport ιw)) := by
  intro w hw
  have hinf := Metric.infDist_le_hausdorffDist_of_mem hw
    (hausdorffEDist_ne_top_of_unitBallSupport_subset hsub hW)
  obtain ⟨u, hu, hdist⟩ := (by rw [unitBallSupport_def]; exact isCompact_closedBall 0 1 :
    IsCompact (unitBallSupport ιw)).exists_infDist_eq_dist ⟨0, by simp [unitBallSupport_def]⟩ w
  rw [unitBallSupport_def, Metric.mem_closedBall, dist_zero_right] at hu
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith [show ‖w‖ ≤ dist w u + ‖u‖ by simpa only [dist_zero_right] using dist_triangle w u 0]

/-- **Minkowski sum identity**: for `0 ≤ d`, `unitBallSupport ιw + d • unitBallSupport ιw`
equals `Metric.closedBall (0 : EuclideanSpace ℝ ιw) (1 + d)`. -/
theorem unitBallSupport_add_smul_eq_closedBall (ιw : Type*) [Fintype ιw] {d : ℝ} (hd : 0 ≤ d) :
    unitBallSupport ιw + d • unitBallSupport ιw =
      Metric.closedBall (0 : EuclideanSpace ℝ ιw) (1 + d) := by
  ext w; rw [Set.mem_add]; constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hy
    rw [unitBallSupport_def, Metric.mem_closedBall, dist_zero_right] at hx hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_add_le x (d • z); rw [norm_smul, Real.norm_of_nonneg hd] at htri; nlinarith
  · intro hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hpos : 0 < 1 + d := by linarith
    have hmem : (1 + d)⁻¹ • w ∈ unitBallSupport ιw := by
      rw [unitBallSupport_def, Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hpos.le)).trans_eq
        (inv_mul_cancel₀ hpos.ne')
    refine ⟨(1 + d)⁻¹ • w, hmem, d • ((1 + d)⁻¹ • w), Set.smul_mem_smul_set hmem, ?_⟩
    rw [smul_smul, ← add_smul, show (1 + d)⁻¹ + d * (1 + d)⁻¹ = 1 by field_simp [hpos.ne'],
      one_smul]

/-- **Exact ellipsoid rescaling equivalence**: `x ∈ quadraticEllipsoid 0 Ω` iff
`c • x ∈ quadraticEllipsoid 0 ((c ^ 2) • Ω)` for `Ω.PosDef` and `c ≠ 0`. -/
theorem mem_quadraticEllipsoid_iff_smul_sq {ιx : Type*} [Fintype ιx] [DecidableEq ιx]
    {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ ιx) :
    x ∈ Matrix.quadraticEllipsoid 0 Ω ↔ c • x ∈ Matrix.quadraticEllipsoid 0 ((c ^ 2) • Ω) := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct, Matrix.mem_quadraticEllipsoid_iff_dotProduct,
    sub_zero, sub_zero, inv_smul_of_posDef hΩ hc2]
  change x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp ≤ 1 ↔ (c • x.ofLp) ⬝ᵥ ((c ^ 2)⁻¹ • Ω⁻¹) *ᵥ (c • x.ofLp) ≤ 1
  simp only [Matrix.mulVec_smul, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  rw [show c * ((c ^ 2)⁻¹ * (c * (x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp))) =
      (c ^ 2 * (c ^ 2)⁻¹) * (x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp) by ring, mul_inv_cancel₀ hc2, one_mul]

/-- Scale invariance: `linearFeedback (s • Ω) (s • Y) = linearFeedback Ω Y` for `s ≠ 0`. -/
theorem linearFeedback_smul_eq {ιx ιu : Type*} [Fintype ιx] [DecidableEq ιx]
    {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) (Y : Matrix ιu ιx ℝ) {s : ℝ} (hs : s ≠ 0) :
    linearFeedback (s • Ω) (s • Y) = linearFeedback Ω Y := by
  ext x i; rw [linearFeedback_ofLp, linearFeedback_ofLp, inv_smul_of_posDef hΩ hs,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- **Inflated robust invariance under Hausdorff mismatch**: scaling `(Ω, Y)` by `(1 + d) ^ 2`
yields robust invariance of `quadraticEllipsoid 0 (((1 + d) ^ 2) • Ω)` for disturbances in `W`. -/
theorem isRobustInvariantStep_inflated_of_unitBall {ιx ιu ιw : Type*} [Fintype ιx]
    [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιw] [DecidableEq ιw]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {Ω : Matrix ιx ιx ℝ}
    (hΩ : Ω.PosDef) {Y : Matrix ιu ιx ℝ} {W : Set (EuclideanSpace ℝ ιw)}
    (hsub : unitBallSupport ιw ⊆ W) (hW : Bornology.IsBounded W)
    (hinv : IsRobustInvariantStep A B D (linearFeedback Ω Y) Ω) :
    let d := Metric.hausdorffDist W (unitBallSupport ιw)
    let Ωtilde := ((1 + d) ^ 2) • Ω; let Ytilde := ((1 + d) ^ 2) • Y
    ∀ x ∈ Matrix.quadraticEllipsoid 0 Ωtilde, ∀ w ∈ W,
      A.toEuclideanLin x + B.toEuclideanLin (linearFeedback Ωtilde Ytilde x) +
        D.toEuclideanLin w ∈ Matrix.quadraticEllipsoid 0 Ωtilde := by
  intro d Ωtilde Ytilde x hx w hw
  have hd : 0 ≤ d := Metric.hausdorffDist_nonneg
  have hc : 1 + d ≠ 0 := by linarith
  have hcpos : 0 < 1 + d := by linarith
  have hx' : (1 + d)⁻¹ • x ∈ Matrix.quadraticEllipsoid 0 Ω := by
    rw [mem_quadraticEllipsoid_iff_smul_sq hΩ hc, smul_smul, mul_inv_cancel₀ hc, one_smul]
    exact hx
  have hwball : ‖w‖ ≤ 1 + d := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      subset_closedBall_one_add_hausdorffDist hsub hW hw
  have hw' : (1 + d)⁻¹ • w ∈ unitBallSupport ιw := by
    rw [unitBallSupport_def, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hcpos.le)]
    exact (mul_le_mul_of_nonneg_left hwball (inv_nonneg.mpr hcpos.le)).trans_eq
      (inv_mul_cancel₀ hc)
  have hstep := hinv _ hx' _ hw'; rw [mem_quadraticEllipsoid_iff_smul_sq hΩ hc] at hstep
  have hfb : linearFeedback Ωtilde Ytilde x = (1 + d) • linearFeedback Ω Y ((1 + d)⁻¹ • x) := by
    rw [linearFeedback_smul_eq hΩ Y (pow_ne_zero 2 hc), linearFeedback_def, linearFeedback_def,
      ← map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hnext : (1 + d) • (A.toEuclideanLin ((1 + d)⁻¹ • x) +
      B.toEuclideanLin (linearFeedback Ω Y ((1 + d)⁻¹ • x)) +
      D.toEuclideanLin ((1 + d)⁻¹ • w)) =
      A.toEuclideanLin x + B.toEuclideanLin (linearFeedback Ωtilde Ytilde x) +
        D.toEuclideanLin w := by
    simp only [hfb, map_smul, smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rwa [hnext] at hstep

/-- **Inflated worst-case infinite-horizon safety under Hausdorff mismatch**: if `(Ω, Y)` solves
`IsInfHorizonFeasible` and the inflated ellipsoid lies in `𝒮`, the rescaled controller certifies
`IsRobustInfHorizonSafe` from `ellipsoidalInitSet R 0` into `𝒮` under `W`. -/
theorem isRobustInfHorizonSafe_inflated_of_infHorizonInvarianceLMI {ιx ιu ιw : Type*}
    [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] [Fintype ιw] [DecidableEq ιw]
    {q : ℕ} {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {R : Matrix ιx ιx ℝ}
    {a : Fin q → ιx → ℝ} {β lam : ℝ} {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ} (hβ : 0 ≤ β)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hFeas : IsInfHorizonFeasible A B D R a β lam Ω Y)
    {W : Set (EuclideanSpace ℝ ιw)} (hsub : unitBallSupport ιw ⊆ W) (hW : Bornology.IsBounded W)
    {𝒮 : Set (EuclideanSpace ℝ ιx)} (hS : Matrix.quadraticEllipsoid 0
      (((1 + Metric.hausdorffDist W (unitBallSupport ιw)) ^ 2) • Ω) ⊆ 𝒮) :
    let d := Metric.hausdorffDist W (unitBallSupport ιw)
    let Ωtilde := ((1 + d) ^ 2) • Ω; let Ytilde := ((1 + d) ^ 2) • Y
    IsRobustInfHorizonSafe A B D (linearFeedback Ωtilde Ytilde) (ellipsoidalInitSet R 0) 𝒮 W := by
  intro d Ωtilde Ytilde
  have hstep := isRobustInvariantStep_inflated_of_unitBall hFeas.1 hsub hW
    (isRobustInvariantStep_of_infHorizonInvarianceLMI hFeas.1 hFeas.2.1 hβ hlam₀ hlam₁)
  have hd : 0 ≤ d := Metric.hausdorffDist_nonneg
  have hmono : Ω ≤ Ωtilde := by
    rw [Matrix.le_iff, show Ωtilde - Ω = ((1 + d) ^ 2 - 1) • Ω by
      ext i j; simp only [Ωtilde, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring]
    exact hFeas.1.posSemidef.smul (sub_nonneg.mpr (by nlinarith))
  exact isRobustInfHorizonSafe_of_isRobustPositiveInvariantSet A B D
    (linearFeedback Ωtilde Ytilde) ⟨hS, hstep⟩
    ((ellipsoidalInitSet_zero_subset_quadraticEllipsoid_of_fromBlocks_nonneg hFeas.2.2.1).trans
      (Matrix.quadraticEllipsoid_mono 0 hFeas.1 hmono))

end HausdorffInflation

/-! ### 3. Distributional Ambiguity Case (ii): Gelbrich & Bures–Frobenius -/
section GelbrichAndFrobenius

/-- **Repaired Gelbrich strong-duality LMI system**: jointly convex LMI formulation in
`(Ω, Y, gam, Q, Z)` characterizing `IsGelbrichRobustCBF`. -/
def IsRepairedGelbrichLMI {ιx ιu ιw : Type*} [Fintype ιx] [Fintype ιu] [Fintype ιw]
    [DecidableEq ιw] (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (S : Matrix ιw ιw ℝ) (beta delta rho : ℝ) (Ω : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ)
    (gam : ℝ) (Q Z : Matrix ιw ιw ℝ) : Prop :=
  0 ≤ Matrix.fromBlocks ((1 - beta) • Ω) (Ω * Aᵀ + Yᵀ * Bᵀ) (A * Ω + B * Y) Ω ∧
    0 ≤ gam ∧ Q.IsSymm ∧ Z.PosSemidef ∧ 0 ≤ Matrix.fromBlocks Q Dᵀ D Ω ∧
    0 ≤ Matrix.fromBlocks (gam • (1 : Matrix ιw ιw ℝ) - Q) (gam • CFC.sqrt S)
      (gam • CFC.sqrt S) Z ∧ gam * (rho ^ 2 - S.trace) + Z.trace ≤ beta - delta
/-- Definitional expansion of `IsRepairedGelbrichLMI`. -/
lemma isRepairedGelbrichLMI_def {ιx ιu ιw : Type*} [Fintype ιx] [Fintype ιu] [Fintype ιw]
    [DecidableEq ιw] (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (S : Matrix ιw ιw ℝ) (beta delta rho : ℝ) (Ω : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ)
    (gam : ℝ) (Q Z : Matrix ιw ιw ℝ) :
    IsRepairedGelbrichLMI A B D S beta delta rho Ω Y gam Q Z =
      (0 ≤ Matrix.fromBlocks ((1 - beta) • Ω) (Ω * Aᵀ + Yᵀ * Bᵀ) (A * Ω + B * Y) Ω ∧
        0 ≤ gam ∧ Q.IsSymm ∧ Z.PosSemidef ∧ 0 ≤ Matrix.fromBlocks Q Dᵀ D Ω ∧
        0 ≤ Matrix.fromBlocks (gam • (1 : Matrix ιw ιw ℝ) - Q) (gam • CFC.sqrt S)
          (gam • CFC.sqrt S) Z ∧ gam * (rho ^ 2 - S.trace) + Z.trace ≤ beta - delta) := rfl
/-- Characterization of `IsRepairedGelbrichLMI`. -/
@[simp, grind =] lemma isRepairedGelbrichLMI_iff {ιx ιu ιw : Type*} [Fintype ιx] [Fintype ιu]
    [Fintype ιw] [DecidableEq ιw] {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {S : Matrix ιw ιw ℝ} {beta delta rho : ℝ} {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ}
    {gam : ℝ} {Q Z : Matrix ιw ιw ℝ} :
    IsRepairedGelbrichLMI A B D S beta delta rho Ω Y gam Q Z ↔
      0 ≤ Matrix.fromBlocks ((1 - beta) • Ω) (Ω * Aᵀ + Yᵀ * Bᵀ) (A * Ω + B * Y) Ω ∧
        0 ≤ gam ∧ Q.IsSymm ∧ Z.PosSemidef ∧ 0 ≤ Matrix.fromBlocks Q Dᵀ D Ω ∧
        0 ≤ Matrix.fromBlocks (gam • (1 : Matrix ιw ιw ℝ) - Q) (gam • CFC.sqrt S)
          (gam • CFC.sqrt S) Z ∧ gam * (rho ^ 2 - S.trace) + Z.trace ≤ beta - delta := Iff.rfl

/-- Joint convexity of `IsRepairedGelbrichLMI` in `(Ω, Y, gam, Q, Z)`. -/
theorem convex_setOf_isRepairedGelbrichLMI {ιx ιu ιw : Type*} [Fintype ιx] [Fintype ιu]
    [Fintype ιw] [DecidableEq ιw] (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (S : Matrix ιw ιw ℝ) (beta delta rho : ℝ) :
    Convex ℝ {p : Matrix ιx ιx ℝ × Matrix ιu ιx ℝ × ℝ × Matrix ιw ιw ℝ × Matrix ιw ιw ℝ |
      IsRepairedGelbrichLMI A B D S beta delta rho p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
  rintro ⟨Ω₁, Y₁, g₁, Q₁, Z₁⟩ ⟨hS1, hg1, hQ1, hZ1, hQD1, hL1, htr1⟩
    ⟨Ω₂, Y₂, g₂, Q₂, Z₂⟩ ⟨hS2, hg2, hQ2, hZ2, hQD2, hL2, htr2⟩ a b ha hb hab
  change IsRepairedGelbrichLMI A B D S beta delta rho (a • Ω₁ + b • Ω₂) (a • Y₁ + b • Y₂)
    (a * g₁ + b * g₂) (a • Q₁ + b • Q₂) (a • Z₁ + b • Z₂)
  refine ⟨?_, by positivity, (hQ1.smul a).add (hQ2.smul b), (hZ1.smul ha).add (hZ2.smul hb),
    ?_, ?_, ?_⟩
  · have hc : Matrix.fromBlocks ((1 - beta) • (a • Ω₁ + b • Ω₂))
        ((a • Ω₁ + b • Ω₂) * Aᵀ + (a • Y₁ + b • Y₂)ᵀ * Bᵀ)
        (A * (a • Ω₁ + b • Ω₂) + B * (a • Y₁ + b • Y₂)) (a • Ω₁ + b • Ω₂) =
        a • Matrix.fromBlocks ((1 - beta) • Ω₁) (Ω₁ * Aᵀ + Y₁ᵀ * Bᵀ) (A * Ω₁ + B * Y₁) Ω₁ +
        b • Matrix.fromBlocks ((1 - beta) • Ω₂) (Ω₂ * Aᵀ + Y₂ᵀ * Bᵀ) (A * Ω₂ + B * Y₂) Ω₂ := by
      ext (i | i) (j | j) <;>
        simp [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.transpose_add, Matrix.transpose_smul] <;> ring
    rw [hc, Matrix.nonneg_iff_posSemidef]
    exact (Matrix.LE.le.posSemidef hS1 |>.smul ha).add (Matrix.LE.le.posSemidef hS2 |>.smul hb)
  · have hc : Matrix.fromBlocks (a • Q₁ + b • Q₂) Dᵀ D (a • Ω₁ + b • Ω₂) =
        a • Matrix.fromBlocks Q₁ Dᵀ D Ω₁ + b • Matrix.fromBlocks Q₂ Dᵀ D Ω₂ := by
      ext (i | i) (j | j) <;> simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      all_goals rw [← add_mul, hab, one_mul]
    rw [hc, Matrix.nonneg_iff_posSemidef]
    exact (Matrix.LE.le.posSemidef hQD1 |>.smul ha).add (Matrix.LE.le.posSemidef hQD2 |>.smul hb)
  · have hc : Matrix.fromBlocks ((a * g₁ + b * g₂) • (1 : Matrix ιw ιw ℝ) - (a • Q₁ + b • Q₂))
        ((a * g₁ + b * g₂) • CFC.sqrt S) ((a * g₁ + b * g₂) • CFC.sqrt S) (a • Z₁ + b • Z₂) =
        a • Matrix.fromBlocks (g₁ • (1 : Matrix ιw ιw ℝ) - Q₁) (g₁ • CFC.sqrt S)
          (g₁ • CFC.sqrt S) Z₁ +
        b • Matrix.fromBlocks (g₂ • (1 : Matrix ιw ιw ℝ) - Q₂) (g₂ • CFC.sqrt S)
          (g₂ • CFC.sqrt S) Z₂ := by
      ext (i | i) (j | j) <;> simp [Matrix.smul_apply, smul_eq_mul] <;> ring
    rw [hc, Matrix.nonneg_iff_posSemidef]
    exact (Matrix.LE.le.posSemidef hL1 |>.smul ha).add (Matrix.LE.le.posSemidef hL2 |>.smul hb)
  · dsimp only at htr1 htr2
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    nlinarith [show a * (beta - delta) + b * (beta - delta) = beta - delta by
      rw [← add_mul, hab, one_mul]]

private lemma stepLMI_iff_quadForm {ιx ιu : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {beta : ℝ} {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef)
    {Y : Matrix ιu ιx ℝ} :
    0 ≤ Matrix.fromBlocks ((1 - beta) • Ω) (Ω * Aᵀ + Yᵀ * Bᵀ) (A * Ω + B * Y) Ω ↔
      ∀ x : EuclideanSpace ℝ ιx,
        ⟪(A + B * (Y * Ω⁻¹)).toEuclideanLin x,
          Ω⁻¹.toEuclideanLin ((A + B * (Y * Ω⁻¹)).toEuclideanLin x)⟫_ℝ ≤
          (1 - beta) * ⟪x, Ω⁻¹.toEuclideanLin x⟫_ℝ := by
  let _ : Invertible Ω := hΩ.isUnit.invertible; let Atilde := A + B * (Y * Ω⁻¹)
  have hAΩ : A * Ω + B * Y = Atilde * Ω := by
    dsimp only [Atilde]; rw [Matrix.add_mul, Matrix.mul_assoc B, Matrix.mul_assoc Y,
      Matrix.inv_mul_of_invertible, Matrix.mul_one]
  have hAΩT : Ω * Aᵀ + Yᵀ * Bᵀ = (Atilde * Ω)ᵀ := by
    rw [← hAΩ, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      hΩ.isHermitian.isSymm.eq]
  rw [show Matrix.fromBlocks ((1 - beta) • Ω) (Ω * Aᵀ + Yᵀ * Bᵀ) (A * Ω + B * Y) Ω =
      Matrix.fromBlocks ((1 - beta) • Ω) (Atilde * Ω)ᵀ ((Atilde * Ω)ᵀ)ᵀ Ω by
    rw [Matrix.transpose_transpose, hAΩ, hAΩT],
    zero_le_fromBlocks_iff_of_posDef₂₂ _ _ hΩ, Matrix.transpose_transpose]
  have hsym_blk : ((1 - beta) • Ω - (Atilde * Ω)ᵀ * Ω⁻¹ * (Atilde * Ω)).IsSymm :=
    (hΩ.isHermitian.isSymm.smul _).sub (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial]
      using (hΩ.inv.posSemidef.conjTranspose_mul_mul_same (Atilde * Ω)).isHermitian.isSymm)
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm,
    and_iff_right hsym_blk]
  have hquad_eq (v : ιx → ℝ) : v ⬝ᵥ ((Atilde * Ω)ᵀ * Ω⁻¹ * (Atilde * Ω)) *ᵥ v =
      ((Atilde * Ω) *ᵥ v) ⬝ᵥ Ω⁻¹ *ᵥ ((Atilde * Ω) *ᵥ v) := by
    rw [Matrix.mul_assoc ((Atilde * Ω)ᵀ), ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
  constructor
  · intro h x; have hv := h (Ω⁻¹ *ᵥ x.ofLp)
    have hsym : (Ω⁻¹ *ᵥ x.ofLp) ⬝ᵥ Ω *ᵥ (Ω⁻¹ *ᵥ x.ofLp) = x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΩ.inv.isHermitian.isSymm.eq,
        dotProduct_comm]
    have hAx : (Atilde * Ω) *ᵥ (Ω⁻¹ *ᵥ x.ofLp) = (Atilde.toEuclideanLin x).ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]; rfl
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hquad_eq, hsym, hAx] at hv
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.inner_toEuclideanLin_eq_dotProduct]
    linarith
  · intro h v; have hv := h (WithLp.toLp 2 (Ω *ᵥ v))
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct,
      Matrix.inner_toEuclideanLin_eq_dotProduct] at hv
    have hv1 : (WithLp.toLp 2 (Ω *ᵥ v)).ofLp ⬝ᵥ Ω⁻¹ *ᵥ (WithLp.toLp 2 (Ω *ᵥ v)).ofLp =
        v ⬝ᵥ Ω *ᵥ v := by
      rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΩ.isHermitian.isSymm.eq,
        dotProduct_comm]
    have hv2 : (Atilde.toEuclideanLin (WithLp.toLp 2 (Ω *ᵥ v))).ofLp = (Atilde * Ω) *ᵥ v := by
      change Atilde *ᵥ (Ω *ᵥ v) = _; rw [Matrix.mulVec_mulVec]
    rw [hv1, hv2] at hv
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hquad_eq]; linarith

section GelbrichCore
variable {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
  [Fintype ιw] [DecidableEq ιw]

/-- **Gelbrich distributionally robust CBF condition**: worst-case expected `quadCBF Ω` over
`ChanceConstrained.gelbrichMeanCovAmbiguitySet 0 S rho` is at least `(1 - beta) * quadCBF Ω x +
delta` for all `x`. -/
def IsGelbrichRobustCBF (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (S : Matrix ιw ιw ℝ) (beta delta rho : ℝ) (Ω : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ ιx, ∀ ν ∈ ChanceConstrained.gelbrichMeanCovAmbiguitySet 0 S rho,
    ∫ w, quadCBF Ω (A.toEuclideanLin x + B.toEuclideanLin (linearFeedback Ω Y x) +
      D.toEuclideanLin w) ∂ν ≥ (1 - beta) * quadCBF Ω x + delta
/-- Definitional expansion of `IsGelbrichRobustCBF`. -/
lemma isGelbrichRobustCBF_def (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (S : Matrix ιw ιw ℝ) (beta delta rho : ℝ) (Ω : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ) :
    IsGelbrichRobustCBF A B D S beta delta rho Ω Y =
      (∀ x : EuclideanSpace ℝ ιx, ∀ ν ∈ ChanceConstrained.gelbrichMeanCovAmbiguitySet 0 S rho,
        ∫ w, quadCBF Ω (A.toEuclideanLin x + B.toEuclideanLin (linearFeedback Ω Y x) +
          D.toEuclideanLin w) ∂ν ≥ (1 - beta) * quadCBF Ω x + delta) := rfl
/-- Characterization of `IsGelbrichRobustCBF`. -/
@[simp, grind =] lemma isGelbrichRobustCBF_iff {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {D : Matrix ιx ιw ℝ} {S : Matrix ιw ιw ℝ} {beta delta rho : ℝ} {Ω : Matrix ιx ιx ℝ}
    {Y : Matrix ιu ιx ℝ} :
    IsGelbrichRobustCBF A B D S beta delta rho Ω Y ↔
      ∀ x : EuclideanSpace ℝ ιx, ∀ ν ∈ ChanceConstrained.gelbrichMeanCovAmbiguitySet 0 S rho,
        ∫ w, quadCBF Ω (A.toEuclideanLin x + B.toEuclideanLin (linearFeedback Ω Y x) +
          D.toEuclideanLin w) ∂ν ≥ (1 - beta) * quadCBF Ω x + delta := Iff.rfl

private lemma integral_quadCBF_affine_centered {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef)
    (D : Matrix ιx ιw ℝ) {ν : Measure (EuclideanSpace ℝ ιw)} (hprob : IsProbabilityMeasure ν)
    (hL2 : MemLp id 2 ν) (hmean : ∫ w, w ∂ν = 0) (z : EuclideanSpace ℝ ιx) :
    ∫ w, quadCBF Ω (z + D.toEuclideanLin w) ∂ν =
      1 - ⟪z, Ω⁻¹.toEuclideanLin z⟫_ℝ - ∫ w, ⟪(Dᵀ * Ω⁻¹ * D).toEuclideanLin w, w⟫_ℝ ∂ν := by
  let f1 : EuclideanSpace ℝ ιw → ℝ := fun _ ↦ 1 - ⟪z, Ω⁻¹.toEuclideanLin z⟫_ℝ
  let f2 : EuclideanSpace ℝ ιw → ℝ := fun w ↦ 2 * ⟪Dᵀ.toEuclideanLin (Ω⁻¹.toEuclideanLin z), w⟫_ℝ
  let f3 : EuclideanSpace ℝ ιw → ℝ := fun w ↦ ⟪(Dᵀ * Ω⁻¹ * D).toEuclideanLin w, w⟫_ℝ
  have hfn : ∀ w, quadCBF Ω (z + D.toEuclideanLin w) = (f1 w - f2 w) - f3 w := fun w ↦ by
    dsimp only [f1, f2, f3]
    rw [quadCBF_eq_one_sub_inner, map_add, inner_add_left, inner_add_right, inner_add_right]
    have hsym := Matrix.inner_toEuclideanLin_comm_of_isSymm hΩ.inv.isHermitian.isSymm z
      (D.toEuclideanLin w)
    have hadj : ⟪D.toEuclideanLin w, Ω⁻¹.toEuclideanLin z⟫_ℝ =
        ⟪Dᵀ.toEuclideanLin (Ω⁻¹.toEuclideanLin z), w⟫_ℝ := by
      rw [real_inner_comm, Matrix.inner_toEuclideanLin_eq_inner_transpose, real_inner_comm]
    have hq := (Matrix.inner_toEuclideanLin_toEuclideanLin D Ω⁻¹ w).trans (real_inner_comm _ _)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hq; rw [hsym, hadj, hq]; ring
  have hI1 : Integrable f1 ν := integrable_const _
  have hI2 : Integrable f2 ν :=
    ((innerSL ℝ (Dᵀ.toEuclideanLin (Ω⁻¹.toEuclideanLin z))).integrable_comp
      (hL2.integrable one_le_two)).const_mul 2
  have hI3 : Integrable f3 ν := by
    have hf := (Dᵀ * Ω⁻¹ * D).toEuclideanLin.toContinuousLinearMap.comp_memLp' hL2
    refine (hf.norm.integrable_mul hL2.norm).mono'
      (hf.aestronglyMeasurable.inner hL2.aestronglyMeasurable) ?_
    filter_upwards with w; rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
  have hint2 : ∫ w, f2 w ∂ν = 0 := by
    have hc := (innerSL ℝ (Dᵀ.toEuclideanLin (Ω⁻¹.toEuclideanLin z))).integral_comp_comm
      (hL2.integrable one_le_two)
    have hc' : ∫ w, ⟪Dᵀ.toEuclideanLin (Ω⁻¹.toEuclideanLin z), w⟫_ℝ ∂ν = 0 := by
      calc ∫ w, ⟪Dᵀ.toEuclideanLin (Ω⁻¹.toEuclideanLin z), w⟫_ℝ ∂ν
          = (innerSL ℝ (Dᵀ.toEuclideanLin (Ω⁻¹.toEuclideanLin z))) (∫ w, w ∂ν) := hc
        _ = 0 := by
            change ⟪Dᵀ.toEuclideanLin (Ω⁻¹.toEuclideanLin z), ∫ w, w ∂ν⟫_ℝ = 0
            rw [hmean, inner_zero_right]
    dsimp only [f2]; rw [integral_const_mul, hc', mul_zero]
  have h12 : ∫ w, f1 w - f2 w ∂ν = 1 - ⟪z, Ω⁻¹.toEuclideanLin z⟫_ℝ := by
    rw [integral_sub hI1 hI2, hint2, sub_zero, integral_const, probReal_univ, one_smul]
  have h123 := integral_sub (hI1.sub hI2) hI3; simp only [Pi.sub_apply] at h123
  simp_rw [hfn]; exact h123.trans (by rw [h12])

private lemma isGelbrichRobustCBF_iff_step_and_ball {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {D : Matrix ιx ιw ℝ} {S : Matrix ιw ιw ℝ} (hS : S.PosSemidef) {beta delta rho : ℝ}
    {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) {Y : Matrix ιu ιx ℝ} :
    IsGelbrichRobustCBF A B D S beta delta rho Ω Y ↔
      0 ≤ Matrix.fromBlocks ((1 - beta) • Ω) (Ω * Aᵀ + Yᵀ * Bᵀ) (A * Ω + B * Y) Ω ∧
        ∀ ν ∈ ChanceConstrained.gelbrichMeanCovAmbiguitySet 0 S rho,
          ∫ w, ⟪(Dᵀ * Ω⁻¹ * D).toEuclideanLin w, w⟫_ℝ ∂ν ≤ beta - delta := by
  let Atilde : Matrix ιx ιx ℝ := A + B * (Y * Ω⁻¹)
  have hlin_eq (x : EuclideanSpace ℝ ιx) :
      A.toEuclideanLin x + B.toEuclideanLin (linearFeedback Ω Y x) = Atilde.toEuclideanLin x := by
    rw [linearFeedback_def, ← Matrix.mul_toEuclideanLin_apply,
      map_add (Matrix.toEuclideanLin (𝕜 := ℝ) (n := ιx) (m := ιx)), LinearMap.add_apply]
  rw [isGelbrichRobustCBF_iff, stepLMI_iff_quadForm hΩ]; constructor
  · intro h
    have hrew : ∀ (x : EuclideanSpace ℝ ιx) (ν : Measure (EuclideanSpace ℝ ιw)),
        ν ∈ ChanceConstrained.gelbrichMeanCovAmbiguitySet 0 S rho →
        ∫ w, ⟪(Dᵀ * Ω⁻¹ * D).toEuclideanLin w, w⟫_ℝ ∂ν ≤
          (1 - beta) * ⟪x, Ω⁻¹.toEuclideanLin x⟫_ℝ -
            ⟪Atilde.toEuclideanLin x, Ω⁻¹.toEuclideanLin (Atilde.toEuclideanLin x)⟫_ℝ +
            (beta - delta) := fun x ν hν ↦ by
      rcases ChanceConstrained.mem_gelbrichMeanCovAmbiguitySet_iff.mp hν with ⟨hprob, hL2, hm, _⟩
      have hxν := h x ν hν
      rw [hlin_eq x, integral_quadCBF_affine_centered hΩ D hprob hL2 hm, quadCBF_eq_one_sub_inner]
        at hxν; linarith
    have hν₀ := ChanceConstrained.multivariateGaussian_mem_gelbrichMeanCovAmbiguitySet 0
      (ChanceConstrained.self_mem_gelbrichCovBall hS rho)
    refine ⟨fun x ↦ ?_, fun ν hν ↦ by simpa using hrew 0 ν hν⟩
    by_contra! hlt
    let qx := (1 - beta) * ⟪x, Ω⁻¹.toEuclideanLin x⟫_ℝ -
      ⟪Atilde.toEuclideanLin x, Ω⁻¹.toEuclideanLin (Atilde.toEuclideanLin x)⟫_ℝ
    let J₀ := ∫ w, ⟪(Dᵀ * Ω⁻¹ * D).toEuclideanLin w, w⟫_ℝ ∂multivariateGaussian 0 S
    have hqx : qx < 0 := by dsimp [qx]; linarith
    let t := Real.sqrt (max 0 (((beta - delta) - J₀ + 1) / (-qx)))
    have ht2 : ((beta - delta) - J₀ + 1) / (-qx) ≤ t ^ 2 := by
      rw [Real.sq_sqrt (le_max_left _ _)]; exact le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right ht2 (by linarith : 0 ≤ -qx)
    rw [div_mul_cancel₀ _ (by linarith : -qx ≠ 0)] at hmul
    have hscale := hrew (t • x) _ hν₀
    have hq_scale : (1 - beta) * ⟪t • x, Ω⁻¹.toEuclideanLin (t • x)⟫_ℝ -
        ⟪Atilde.toEuclideanLin (t • x),
          Ω⁻¹.toEuclideanLin (Atilde.toEuclideanLin (t • x))⟫_ℝ = t ^ 2 * qx := by
      simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial, qx]; ring
    change J₀ ≤ _ at hscale; rw [hq_scale] at hscale; linarith
  · rintro ⟨hstep, hball⟩ x ν hν
    rcases ChanceConstrained.mem_gelbrichMeanCovAmbiguitySet_iff.mp hν with ⟨hprob, hL2, hm, _⟩
    rw [hlin_eq x, integral_quadCBF_affine_centered hΩ D hprob hL2 hm, quadCBF_eq_one_sub_inner]
    linarith [hstep x, hball ν hν]

/-- **Equivalence between repaired Gelbrich robust CBF and repaired Gelbrich LMI**: for
`Ω.PosDef`, `S.PosDef`, and `0 < rho`, `IsGelbrichRobustCBF` holds iff `∃ gam Q Z,
IsRepairedGelbrichLMI`. -/
theorem isGelbrichRobustCBF_iff_exists_isRepairedGelbrichLMI {A : Matrix ιx ιx ℝ}
    {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {S : Matrix ιw ιw ℝ} (hS : S.PosDef)
    {beta delta rho : ℝ} (hrho : 0 < rho) {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef)
    {Y : Matrix ιu ιx ℝ} :
    IsGelbrichRobustCBF A B D S beta delta rho Ω Y ↔
      ∃ gam Q Z, IsRepairedGelbrichLMI A B D S beta delta rho Ω Y gam Q Z := by
  let _ : Invertible Ω := hΩ.isUnit.invertible
  have hQ0_symm : (Dᵀ * Ω⁻¹ * D).IsSymm := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hΩ.inv.posSemidef.conjTranspose_mul_mul_same D).isHermitian.isSymm
  rw [isGelbrichRobustCBF_iff_step_and_ball hS.posSemidef hΩ,
    ChanceConstrained.forall_gelbrichMeanCovAmbiguitySet_quad_le_iff_exists_lmi hS hQ0_symm hrho]
  constructor
  · rintro ⟨hstep, gam, Z, hgam, hZ, hLMI, htr⟩
    refine ⟨gam, Dᵀ * Ω⁻¹ * D, Z, hstep, hgam, hQ0_symm, hZ, ?_, ?_, htr⟩
    · rw [show Matrix.fromBlocks (Dᵀ * Ω⁻¹ * D) Dᵀ D Ω =
        Matrix.fromBlocks (Dᵀ * Ω⁻¹ * D) Dᵀ (Dᵀ)ᵀ Ω by rw [Matrix.transpose_transpose],
        zero_le_fromBlocks_iff_of_posDef₂₂ _ Dᵀ hΩ, Matrix.transpose_transpose]
    · rwa [Matrix.nonneg_iff_posSemidef]
  · rintro ⟨gam, Q, Z, hstep, hgam, hQ, hZ, hQschur, hLMI, htr⟩
    refine ⟨hstep, gam, Z, hgam, hZ, ?_, htr⟩
    have hQge : Dᵀ * Ω⁻¹ * D ≤ Q := (zero_le_fromBlocks_iff_of_posDef₂₂ Q Dᵀ hΩ).mp hQschur
    have hdiff : (Matrix.fromBlocks (Q - Dᵀ * Ω⁻¹ * D) (0 : Matrix ιw ιw ℝ) 0 0).PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        ext (i | i) (j | j) <;> simp [hQ.apply, hQ0_symm.apply]), fun v ↦ ?_⟩
      simpa [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type] using
        (Matrix.le_iff.mp hQge).dotProduct_mulVec_nonneg (fun i ↦ v (Sum.inl i))
    have hadd := (Matrix.LE.le.posSemidef hLMI).add hdiff
    convert hadd using 1; ext (i | i) (j | j) <;> simp

private lemma map_mem_gelbrichMeanCovAmbiguitySet {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    {P : Measure Ωs} [IsProbabilityMeasure P] {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {c : ℝ≥0}
    (hw : IsDisturbanceLaw P w c) {S : Matrix ιw ιw ℝ} {rho : ℝ}
    (hcov : disturbanceCov P w ∈ ChanceConstrained.gelbrichCovBall S rho) :
    P.map (w 0) ∈ ChanceConstrained.gelbrichMeanCovAmbiguitySet 0 S rho := by
  rw [ChanceConstrained.mem_gelbrichMeanCovAmbiguitySet_iff]
  have hm : AEMeasurable (w 0) P := (hw.1 0).aemeasurable
  exact ⟨(Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance,
    (memLp_map_measure_iff aestronglyMeasurable_id hm).mpr (hw.memLp_two 0),
    (integral_map hm aestronglyMeasurable_id).trans (hw.2.2.2.1 0),
    by rwa [hw.covMatrix_map_eq 0]⟩

/-- **Gelbrich CBF implies `SatisfiesStochasticCBF`**: if `disturbanceCov P w ∈ gelbrichCovBall S
rho`, then `IsGelbrichRobustCBF` certifies `SatisfiesStochasticCBF` under `P`. -/
theorem satisfiesStochasticCBF_of_isGelbrichRobustCBF {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {S : Matrix ιw ιw ℝ}
    {beta delta rho : ℝ} {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) {Y : Matrix ιu ιx ℝ}
    {P : Measure Ωs} [IsProbabilityMeasure P] {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {c : ℝ≥0}
    (hw : IsDisturbanceLaw P w c)
    (hcov : disturbanceCov P w ∈ ChanceConstrained.gelbrichCovBall S rho)
    (hGel : IsGelbrichRobustCBF A B D S beta delta rho Ω Y)
    (x₀ : EuclideanSpace ℝ ιx) (T : ℕ) :
    SatisfiesStochasticCBF A B D (linearFeedback Ω Y) x₀ P w hw.1 Ω beta delta T := by
  have hint : ∀ t < T, Integrable (fun ω ↦
      ⟪closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) (t + 1), Ω⁻¹.toEuclideanLin
        (closedLoopTraj A B D (linearFeedback Ω Y) x₀ (fun k ↦ w k ω) (t + 1))⟫_ℝ) P :=
    fun t _ ↦ integrable_quadForm_closedLoopTraj_linearFeedback A B D Ω Y x₀ hw Ω⁻¹ (t + 1)
  rw [satisfiesStochasticCBF_iff_condExp_quadForm_le hint]; intro t _
  have hmap := map_mem_gelbrichMeanCovAmbiguitySet hw hcov
  rcases ChanceConstrained.mem_gelbrichMeanCovAmbiguitySet_iff.mp hmap with ⟨hprob, hL2, hmean, _⟩
  have htr : ∫ z, ⟪(Dᵀ * Ω⁻¹ * D).toEuclideanLin z, z⟫_ℝ ∂P.map (w 0) =
      (Dᵀ * Ω⁻¹ * D * disturbanceCov P w).trace := by
    simpa only [hmean, sub_zero, hw.covMatrix_map_eq 0] using
      TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
        (P.map (w 0)) hL2 (Dᵀ * Ω⁻¹ * D)
  have hpt : ∀ y : EuclideanSpace ℝ ιx,
      ⟪y, ((A + B * (Y * Ω⁻¹))ᵀ * Ω⁻¹ * (A + B * (Y * Ω⁻¹))).toEuclideanLin y⟫_ℝ +
          (Dᵀ * Ω⁻¹ * D * disturbanceCov P w).trace ≤
        (1 - beta) * ⟪y, Ω⁻¹.toEuclideanLin y⟫_ℝ + (beta - delta) := fun y ↦ by
    have hy := hGel y (P.map (w 0)) hmap
    have hlin : A.toEuclideanLin y + B.toEuclideanLin (linearFeedback Ω Y y) =
        (A + B * (Y * Ω⁻¹)).toEuclideanLin y := by
      rw [linearFeedback_def, ← Matrix.mul_toEuclideanLin_apply,
        map_add (Matrix.toEuclideanLin (𝕜 := ℝ) (n := ιx) (m := ιx)), LinearMap.add_apply]
    rw [hlin, integral_quadCBF_affine_centered hΩ D hprob hL2 hmean, quadCBF_eq_one_sub_inner,
      htr] at hy
    have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin (A + B * (Y * Ω⁻¹)) Ω⁻¹ y
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1; linarith [h1]
  filter_upwards [condExp_quadForm_closedLoopTraj_linearFeedback A B D hΩ Y x₀ hw t] with ω hce
  rw [hce]; exact hpt _

/-- **Gelbrich finite-horizon safety theorem**: under `disturbanceCov P w ∈ gelbrichCovBall S
rho`, `IsGelbrichRobustCBF` together with initial-set and safe-set LMIs certifies
`IsFinHorizonSafe` at level `finHorizonOptAlpha β δ σ T`. -/
theorem finHorizon_convex_design_opt_gelbrich {q : ℕ} {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {R : Matrix ιx ιx ℝ}
    {S : Matrix ιw ιw ℝ} {a : Fin q → ιx → ℝ} {β δ σ rho : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδ : δ ≤ β) {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) {Y : Matrix ιu ιx ℝ} {P : Measure Ωs}
    [IsProbabilityMeasure P] {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {c : ℝ≥0}
    (hw : IsDisturbanceLaw P w c)
    (hcov : disturbanceCov P w ∈ ChanceConstrained.gelbrichCovBall S rho)
    (hGel : IsGelbrichRobustCBF A B D S β δ rho Ω Y)
    (hinit : 0 ≤ Matrix.fromBlocks R 1 1 Ω) (hsafe : ∀ j : Fin q, a j ⬝ᵥ Ω *ᵥ a j ≤ 1) (T : ℕ) :
    IsFinHorizonSafe A B D (linearFeedback Ω Y) (ellipsoidalInitSet R σ)
      (polytopicSafeSet a) P w T (finHorizonOptAlpha β δ σ T) := by
  rw [isFinHorizonSafe_def]; intro x₀ hx₀
  exact (prob_closedLoopTraj_in_ellipsoid_ge_opt hΩ Y hw hβ0 hβ1 hδ
    (satisfiesStochasticCBF_of_isGelbrichRobustCBF hΩ hw hcov hGel x₀ T)
    (quadCBF_ge_of_fromBlocks_le hΩ hinit hx₀)).trans
    (measureReal_mono (fun _ hω t ht ↦
      quadraticEllipsoid_subset_polytopicSafeSet_of_dotProduct_le hΩ hsafe (hω t ht))
      (measure_ne_top P _))

open scoped Matrix.Norms.Frobenius in
/-- **Bures–Frobenius implication**: Bures–Wasserstein distance is bounded above by the Frobenius
distance between square roots, so `IsGelbrichRobustCBF` holds across the Frobenius ball. -/
theorem bures_frobenius_ambiguity_implication {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {D : Matrix ιx ιw ℝ} {S : Matrix ιw ιw ℝ} (hS : S.PosSemidef) {beta delta rho : ℝ}
    {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ} :
    (∀ Sigma : Matrix ιw ιw ℝ, Sigma.PosSemidef →
      Real.sqrt (TauCeti.gaussianWassersteinSq 0 0 S Sigma) ≤ ‖CFC.sqrt S - CFC.sqrt Sigma‖) ∧
    (IsGelbrichRobustCBF A B D S beta delta rho Ω Y →
      ∀ ν : Measure (EuclideanSpace ℝ ιw), IsProbabilityMeasure ν → MemLp id 2 ν →
        ∫ w, w ∂ν = 0 → ‖CFC.sqrt S - CFC.sqrt (TauCeti.covMatrix ν)‖ ≤ rho →
        ∀ x : EuclideanSpace ℝ ιx,
          ∫ w, quadCBF Ω (A.toEuclideanLin x + B.toEuclideanLin (linearFeedback Ω Y x) +
            D.toEuclideanLin w) ∂ν ≥ (1 - beta) * quadCBF Ω x + delta) := by
  refine ⟨fun _ hSig ↦ Matrix.sqrt_gaussianWassersteinSq_le_frobenius hS hSig, ?_⟩
  intro hGel ν hprob hL2 hmean hF x
  exact hGel x ν ⟨hprob, hL2, hmean, ChanceConstrained.mem_gelbrichCovBall_of_frobenius_sqrt_le
    hS (TauCeti.posSemidef_covMatrix ν hL2) hF⟩

open scoped Matrix.Norms.Frobenius in
/-- Under `IsDisturbanceLaw P w c`, `‖CFC.sqrt S - CFC.sqrt (disturbanceCov P w)‖_F ≤ rho` and
`IsGelbrichRobustCBF` certify `SatisfiesStochasticCBF`. -/
theorem satisfiesStochasticCBF_of_frobenius_sqrt_le {Ωs : Type*} {mΩ : MeasurableSpace Ωs}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {S : Matrix ιw ιw ℝ}
    (hS : S.PosSemidef) {beta delta rho : ℝ} {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef)
    {Y : Matrix ιu ιx ℝ} {P : Measure Ωs} [IsProbabilityMeasure P]
    {w : ℕ → Ωs → EuclideanSpace ℝ ιw} {c : ℝ≥0} (hw : IsDisturbanceLaw P w c)
    (hF : ‖CFC.sqrt S - CFC.sqrt (disturbanceCov P w)‖ ≤ rho)
    (hGel : IsGelbrichRobustCBF A B D S beta delta rho Ω Y)
    (x₀ : EuclideanSpace ℝ ιx) (T : ℕ) :
    SatisfiesStochasticCBF A B D (linearFeedback Ω Y) x₀ P w hw.1 Ω beta delta T :=
  satisfiesStochasticCBF_of_isGelbrichRobustCBF hΩ hw
    (ChanceConstrained.mem_gelbrichCovBall_of_frobenius_sqrt_le
      hS hw.disturbanceCov_posSemidef hF)
    hGel x₀ T

end GelbrichCore

/-- **Identity-disturbance specialization** of Gelbrich strong duality via Schur complement. -/
theorem isGelbrichRobustCBF_one_iff_exists_schur_lmi {ιx ιu : Type*} [Fintype ιx]
    [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu] {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {S : Matrix ιx ιx ℝ} (hS : S.PosDef) {beta delta rho : ℝ} (hrho : 0 < rho)
    {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) {Y : Matrix ιu ιx ℝ} :
    IsGelbrichRobustCBF A B 1 S beta delta rho Ω Y ↔
      0 ≤ Matrix.fromBlocks ((1 - beta) • Ω) (Ω * Aᵀ + Yᵀ * Bᵀ) (A * Ω + B * Y) Ω ∧
        ∃ (gam : ℝ) (Q Z : Matrix ιx ιx ℝ), 0 ≤ gam ∧ Q.IsSymm ∧ Z.PosSemidef ∧
          (Matrix.fromBlocks Q (1 : Matrix ιx ιx ℝ) (1 : Matrix ιx ιx ℝ) Ω).PosSemidef ∧
          (Matrix.fromBlocks (gam • (1 : Matrix ιx ιx ℝ) - Q) (gam • CFC.sqrt S)
            (gam • CFC.sqrt S) Z).PosSemidef ∧
          gam * (rho ^ 2 - S.trace) + Z.trace ≤ beta - delta := by
  rw [isGelbrichRobustCBF_iff_step_and_ball hS.posSemidef hΩ]
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [ChanceConstrained.forall_gelbrichMeanCovAmbiguitySet_inv_quad_le_iff_exists_schur_lmi
    hS hΩ hrho]

open scoped Matrix.Norms.Frobenius in
/-- **Repaired Frobenius robust LMI sufficiency**: for `0 < nu` and `0 ≤ rho`,
`0 ≤ fromBlocks ((lam - nu) • 1) (CFC.sqrt S) (CFC.sqrt S) (Ω - (rho ^ 2 / nu) • 1)` implies
`0 ≤ fromBlocks (lam • 1) L Lᵀ Ω` for all `L` with `‖CFC.sqrt S - L‖_F ≤ rho`. -/
theorem frobenius_robust_lmi_of_repaired_lmi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S Ω : Matrix ι ι ℝ} {lam nu rho : ℝ} (hnu : 0 < nu) (hrho : 0 ≤ rho)
    (hLMI : 0 ≤ Matrix.fromBlocks ((lam - nu) • (1 : Matrix ι ι ℝ)) (CFC.sqrt S) (CFC.sqrt S)
      (Ω - (rho ^ 2 / nu) • (1 : Matrix ι ι ℝ)))
    {L : Matrix ι ι ℝ} (hF : ‖CFC.sqrt S - L‖ ≤ rho) :
    0 ≤ Matrix.fromBlocks (lam • (1 : Matrix ι ι ℝ)) L Lᵀ Ω := by
  let Δ : Matrix ι ι ℝ := L - CFC.sqrt S
  have hS_symm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hpert : (Matrix.fromBlocks (nu • (1 : Matrix ι ι ℝ)) Δ Δᵀ
      ((rho ^ 2 / nu) • (1 : Matrix ι ι ℝ))).PosSemidef := by
    by_cases hr0 : rho = 0
    · subst hr0
      have hΔ0 : Δ = 0 := by
        simpa only [Δ, norm_sub_rev, norm_eq_zero, sub_eq_zero] using
          le_antisymm hF (norm_nonneg _)
      rw [zero_pow two_ne_zero, zero_div, zero_smul, hΔ0, Matrix.transpose_zero,
        ← Matrix.nonneg_iff_posSemidef]
      refine nonneg_of_isSymm_dotProduct
        (by ext (i | i) (j | j) <;> simp [Matrix.one_apply, eq_comm]) fun v ↦ ?_
      rw [show v = (fun i ↦ v (.inl i)) ⊕ᵥ (fun i ↦ v (.inr i)) by ext (i | i) <;> rfl,
        quadForm_fromBlocks]
      simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg hnu.le (dotProduct_self_star_nonneg _)
    · have hrpos : 0 < rho := lt_of_le_of_ne hrho (Ne.symm hr0)
      have hCpos : ((rho ^ 2 / nu) • (1 : Matrix ι ι ℝ)).PosDef :=
        Matrix.PosDef.one.smul (div_pos (sq_pos_of_pos hrpos) hnu)
      rw [← Matrix.nonneg_iff_posSemidef, zero_le_fromBlocks_iff_of_posDef₂₂ _ _ hCpos,
        inv_smul_of_posDef Matrix.PosDef.one (div_pos (sq_pos_of_pos hrpos) hnu).ne',
        matrix_inv_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, inv_div, Matrix.le_iff]
      have hΔΔT_symm : (Δ * Δᵀ).IsSymm := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.posSemidef_self_mul_conjTranspose Δ).isHermitian.isSymm
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨Matrix.isHermitian_iff_isSymm.mpr
          ((isHermitian_one.isSymm.smul nu).sub (hΔΔT_symm.smul _)), fun u ↦ ?_⟩
      have hΔsq : ∑ i : ι, ∑ j : ι, Δ i j ^ 2 ≤ rho ^ 2 := by
        have h1 : ‖Δ‖ ^ 2 = ∑ i : ι, ∑ j : ι, Δ i j ^ 2 := by
          rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
          exact Finset.sum_comm
        rw [← h1]
        exact sq_le_sq' (by linarith [norm_nonneg Δ]) (by simpa only [Δ, norm_sub_rev] using hF)
      have hcs : u ⬝ᵥ (Δ * Δᵀ) *ᵥ u ≤ rho ^ 2 * (u ⬝ᵥ u) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        calc (Δᵀ *ᵥ u) ⬝ᵥ (Δᵀ *ᵥ u)
            = ∑ j : ι, (∑ i : ι, Δ i j * u i) ^ 2 := by
                simp only [dotProduct, mulVec, Matrix.transpose_apply, sq]
          _ ≤ ∑ j : ι, (∑ i : ι, Δ i j ^ 2) * (∑ i : ι, u i ^ 2) :=
                Finset.sum_le_sum fun j _ ↦ Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ = (∑ j : ι, ∑ i : ι, Δ i j ^ 2) * (u ⬝ᵥ u) := by
                rw [← Finset.sum_mul]; congr 1; simp only [dotProduct, sq]
          _ ≤ rho ^ 2 * (u ⬝ᵥ u) := mul_le_mul_of_nonneg_right
                (by rw [Finset.sum_comm]; exact hΔsq) (dotProduct_self_star_nonneg u)
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ nu / rho ^ 2)
      have hr2 : (nu / rho ^ 2) * (rho ^ 2 * (u ⬝ᵥ u)) = nu * (u ⬝ᵥ u) := by
        field_simp [hrpos.ne']
      linarith
  have hsum_eq : Matrix.fromBlocks (lam • (1 : Matrix ι ι ℝ)) L Lᵀ Ω =
      Matrix.fromBlocks ((lam - nu) • (1 : Matrix ι ι ℝ)) (CFC.sqrt S) (CFC.sqrt S)
        (Ω - (rho ^ 2 / nu) • (1 : Matrix ι ι ℝ)) +
      Matrix.fromBlocks (nu • (1 : Matrix ι ι ℝ)) Δ Δᵀ
        ((rho ^ 2 / nu) • (1 : Matrix ι ι ℝ)) := by
    ext (i | i) (j | j) <;> simp [Δ, Matrix.smul_apply, hS_symm, sub_eq_add_neg]; ring
  rw [Matrix.nonneg_iff_posSemidef, hsum_eq]
  exact (Matrix.LE.le.posSemidef hLMI).add hpert

open scoped Matrix.Norms.Frobenius in
/-- Specialization of `frobenius_robust_lmi_of_repaired_lmi` to covariance square roots
`L = CFC.sqrt Sigma`. -/
theorem frobenius_robust_lmi_sqrt_of_repaired_lmi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S Sigma Ω : Matrix ι ι ℝ} {lam nu rho : ℝ} (hnu : 0 < nu) (hrho : 0 ≤ rho)
    (hLMI : 0 ≤ Matrix.fromBlocks ((lam - nu) • (1 : Matrix ι ι ℝ)) (CFC.sqrt S) (CFC.sqrt S)
      (Ω - (rho ^ 2 / nu) • (1 : Matrix ι ι ℝ)))
    (hF : ‖CFC.sqrt S - CFC.sqrt Sigma‖ ≤ rho) :
    0 ≤ Matrix.fromBlocks (lam • (1 : Matrix ι ι ℝ)) (CFC.sqrt Sigma) (CFC.sqrt Sigma)ᵀ Ω :=
  frobenius_robust_lmi_of_repaired_lmi hnu hrho hLMI hF

open scoped Matrix.Norms.Frobenius in
/-- **Counterexample to the unrepaired Frobenius LMI**: positive-definite parameters
`S = (1/16) • 1`, `Sigma = (9/16) • 1`, `Ω = (1/2) • 1`, `lam = 1/2`, `nu = 1/8`, `rho = 1/2`
satisfy the unrepaired block LMI and Frobenius ball bound, yet
`fromBlocks (lam • 1) (CFC.sqrt Sigma) (CFC.sqrt Sigma)ᵀ Ω` is not positive semidefinite. -/
theorem exists_counterexample_unrepaired_frobenius_lmi :
    ∃ (S Sigma Ω : Matrix (Fin 1) (Fin 1) ℝ) (lam nu rho : ℝ),
      S.PosDef ∧ Sigma.PosDef ∧ Ω.PosDef ∧ 0 < lam ∧ 0 < nu ∧ rho ^ 2 / 2 ≤ nu ∧ 0 < rho ∧
      0 ≤ Matrix.fromBlocks ((lam - nu) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) S Sᵀ
        (Ω - nu • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      ‖CFC.sqrt S - CFC.sqrt Sigma‖ ≤ rho ∧
      ¬ (0 ≤ Matrix.fromBlocks (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (CFC.sqrt Sigma) (CFC.sqrt Sigma)ᵀ Ω) := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := (1 / 16 : ℝ) • 1
  let Sigma : Matrix (Fin 1) (Fin 1) ℝ := (9 / 16 : ℝ) • 1
  let Ω : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  have hsqrtS : CFC.sqrt S = (1 / 4 : ℝ) • 1 := by
    have hsq : ((1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ 2 = S := by
      rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]; norm_num [S]
    conv_lhs => rw [← hsq]
    exact CFC.sqrt_sq _ (Matrix.PosDef.one.posSemidef.smul (by norm_num)).nonneg
  have hsqrtSig : CFC.sqrt Sigma = (3 / 4 : ℝ) • 1 := by
    have hsq : ((3 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ 2 = Sigma := by
      rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]; norm_num [Sigma]
    conv_lhs => rw [← hsq]
    exact CFC.sqrt_sq _ (Matrix.PosDef.one.posSemidef.smul (by norm_num)).nonneg
  refine ⟨S, Sigma, Ω, 1 / 2, 1 / 8, 1 / 2,
    Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one.smul (by norm_num),
    Matrix.PosDef.one.smul (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, fun h ↦ ?_⟩
  · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        ext (i | i) (j | j) <;> simp [S, Ω, Matrix.one_apply, eq_comm]), fun v ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      smul_eq_mul, S, Ω]; norm_num
    nlinarith [sq_nonneg (v (.inl 0) + v (.inr 0)), sq_nonneg (v (.inl 0)), sq_nonneg (v (.inr 0))]
  · rw [hsqrtS, hsqrtSig, ← sub_smul]
    have hnsq : ‖(-(1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
      simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul]; norm_num
    nlinarith [norm_nonneg (-(1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))]
  · have hq := (Matrix.LE.le.posSemidef h).dotProduct_mulVec_nonneg
      ((fun _ : Fin 1 ↦ (1 : ℝ)) ⊕ᵥ (fun _ : Fin 1 ↦ (-1 : ℝ)))
    simp only [star_trivial, hsqrtSig, Ω, dotProduct, mulVec, Fintype.sum_sum_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      smul_eq_mul] at hq
    norm_num at hq

/-- Non-vacuity witness on two-dimensional state, input, and disturbance spaces: a nontrivial
controlled system satisfies `IsRepairedGelbrichLMI` and `IsGelbrichRobustCBF`. -/
theorem exists_isRepairedGelbrichLMI_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∃ (Ω Y Q Z : Matrix (Fin 2) (Fin 2) ℝ) (gam : ℝ),
      Ω.PosDef ∧ IsRepairedGelbrichLMI A B D S (1 / 2) 0 1 Ω Y gam Q Z ∧
      IsGelbrichRobustCBF A B D S (1 / 2) 0 1 Ω Y := by
  intro A B D S
  have hLMI : IsRepairedGelbrichLMI A B D S (1 / 2) 0 1 1 (-(1 / 2 : ℝ) • 1)
      (1 / 4) ((1 / 16 : ℝ) • 1) ((3 / 8 : ℝ) • 1) := by
    refine ⟨nonneg_of_isSymm_dotProduct (by
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [A, B]) fun v ↦ ?_,
      by norm_num, isHermitian_one.isSymm.smul _,
      Matrix.PosDef.one.posSemidef.smul (by norm_num),
      nonneg_of_isSymm_dotProduct (by
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [D]) fun v ↦ ?_,
      nonneg_of_isSymm_dotProduct (by
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [S]) fun v ↦ ?_, ?_⟩
    · simp only [A, B, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; norm_num
      nlinarith [sq_nonneg (v (.inl 0)), sq_nonneg (v (.inl 1)),
        sq_nonneg (v (.inr 0)), sq_nonneg (v (.inr 1))]
    · simp only [D, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply,
        smul_eq_mul]; norm_num
      nlinarith [sq_nonneg ((1 / 4 : ℝ) * v (.inl 0) + v (.inr 0)),
        sq_nonneg ((1 / 4 : ℝ) * v (.inl 1) + v (.inr 1))]
    · simp only [S, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        CFC.sqrt_one, smul_eq_mul]; norm_num
      nlinarith [sq_nonneg (v (.inl 0) + 2 * v (.inr 0)), sq_nonneg (v (.inl 0) + v (.inr 0)),
        sq_nonneg (v (.inl 1) + 2 * v (.inr 1)), sq_nonneg (v (.inl 1) + v (.inr 1))]
    · simp only [S, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, smul_eq_mul]; norm_num
  exact ⟨1, -(1 / 2 : ℝ) • 1, (1 / 16 : ℝ) • 1, (3 / 8 : ℝ) • 1, 1 / 4, Matrix.PosDef.one,
    hLMI, (isGelbrichRobustCBF_iff_exists_isRepairedGelbrichLMI Matrix.PosDef.one zero_lt_one
      Matrix.PosDef.one).mpr ⟨1 / 4, (1 / 16 : ℝ) • 1, (3 / 8 : ℝ) • 1, hLMI⟩⟩

end GelbrichAndFrobenius
end Papers.arxiv_2505_08559
end
