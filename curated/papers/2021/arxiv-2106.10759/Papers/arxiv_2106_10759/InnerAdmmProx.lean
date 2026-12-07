module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armin Moharrer, Khashayar Kamran, Edmund
   Yeh, Stratis Ioannidis, "Robust Regression via Model Based Methods", arXiv:2106.10759 (v1),
   https://arxiv.org/abs/2106.10759. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2106_10759.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-!
# Inner ADMM Subproblem Reduction and $\ell_p$ Proximal Orthant Reduction

This module formalizes the inner ADMM subproblem reduction, $\ell_p$ proximal operator closed forms
for $p \in \{1, 2\}$, nonnegative-orthant reduction, and dual-norm zero-solution threshold from
Moharrer, Kamran, Yeh, and Ioannidis, *Robust Regression via Model Based Methods*
(`arXiv:2106.10759v1`), on canonical `EuclideanSpace` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_10759.innerAdmmCenter`, `Papers.arxiv_2106_10759.innerAdmmShift`,
  `Papers.arxiv_2106_10759.innerAdmmLambda`, `Papers.arxiv_2106_10759.innerSubproblemObj`,
  and `Papers.arxiv_2106_10759.sadm_theta1_obj_eq_innerSubproblemObj_add_const`: reduction of
  the primal update to an affine-composite $\ell_p$ plus quadratic subproblem.
- `Papers.arxiv_2106_10759.innerSplitObj`, `Papers.arxiv_2106_10759.innerSplitConstraint`,
  `Papers.arxiv_2106_10759.innerAdmmStepY`, `Papers.arxiv_2106_10759.innerAdmmStepX`,
  `Papers.arxiv_2106_10759.innerAdmmStepZ`, and
  `Papers.arxiv_2106_10759.innerAdmm_fixedPoint_primal_feasible_and_isMinOn`: constrained
  splitting equivalence and fixed-point optimality of the inner ADMM updates.
- `Papers.arxiv_2106_10759.lpProxObj`, `Papers.arxiv_2106_10759.lpProx`,
  `Papers.arxiv_2106_10759.lpProx_two_eq`, `Papers.arxiv_2106_10759.lpProx_one_eq`,
  `Papers.arxiv_2106_10759.rescaledNonnegVec`, `Papers.arxiv_2106_10759.nonnegOrthant`,
  `Papers.arxiv_2106_10759.lpProxNonnegObj`,
  `Papers.arxiv_2106_10759.lpProx_eq_of_isMinOn_lpProxNonnegObj`, and
  `Papers.arxiv_2106_10759.isMinOn_zero_lpProxNonnegObj_iff`: proximal operators, closed forms
  for $p = 1, 2$, orthant reduction, and dual-norm zero-solution threshold.

## Source correspondence

- Inner ADMM reduction and iterations: `main.tex`, lines 498--533 (``,
  ``, ``, ``).
- Proximal operator for $\ell_p$ norms, orthant reduction, and zero-solution threshold:
  `suppl.tex`, lines 392--434 (``, ``, ``,
  ``, ``).
-/

public section

namespace Papers.arxiv_2106_10759

open Filter Topology
open scoped RealInnerProductSpace

/-! ### Internal Quadratic, Continuity, and Coercive Strong-Convexity Helpers -/

private theorem euclidean_norm_sub_sq_eq {d : ℕ} (u w : EuclideanSpace ℝ (Fin d)) :
    ‖u - w‖ ^ 2 = ∑ i : Fin d, (u i - w i) ^ 2 := by
  simpa [dist_eq_norm, Real.dist_eq, sq_abs] using EuclideanSpace.dist_sq_eq u w

private theorem euclidean_inner_eq_sum {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫ = ∑ i : Fin d, u i * v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuous_lpNorm {p : ℝ} (hp : 0 < p) (d : ℕ) :
    Continuous (lpNorm p : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have heq : (lpNorm p : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun v ↦ (∑ i : Fin d, |v i| ^ p) ^ (1 / p) := funext (lpNorm_eq_sum hp)
  rw [heq]
  refine (continuous_finset_sum_real Finset.univ fun i _ ↦ ?_).rpow_const
    fun _ ↦ Or.inr (by positivity)
  exact (continuous_abs.comp (EuclideanSpace.proj i).continuous).rpow_const fun _ ↦ Or.inr hp.le

private theorem strongConvexOn_norm_sub_sq {d : ℕ} {m : ℝ} (w : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ m (fun x ↦ (m / 2) * ‖x - w‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have hsub : ∀ z : EuclideanSpace ℝ (Fin d),
      (m / 2) * ‖z - w‖ ^ 2 - m / 2 * ‖z‖ ^ 2 = (m / 2) * ‖w‖ ^ 2 - m * ⟪z, w⟫ := fun z ↦ by
    rw [norm_sub_sq_real]; ring
  dsimp only; simp only [hsub, inner_add_left, real_inner_smul_left, smul_eq_mul]
  calc (m / 2) * ‖w‖ ^ 2 - m * (a * ⟪x, w⟫ + b * ⟪y, w⟫)
      = (a + b) * ((m / 2) * ‖w‖ ^ 2) - m * (a * ⟪x, w⟫ + b * ⟪y, w⟫) := by rw [hab, one_mul]
    _ ≤ a * ((m / 2) * ‖w‖ ^ 2 - m * ⟪x, w⟫) + b * ((m / 2) * ‖w‖ ^ 2 - m * ⟪y, w⟫) := by
        linarith

private theorem strongConvexOn_add_convexOn {d : ℕ} {m : ℝ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : StrongConvexOn Set.univ m g) :
    StrongConvexOn Set.univ m (fun x ↦ f x + g x) := by
  rw [strongConvexOn_iff_convex] at hg ⊢
  convert hf.add hg using 1; ext x; dsimp only [Pi.add_apply]; ring

private theorem existsUnique_isMinOn_univ_of_strongConvex {d : ℕ} {m : ℝ} (hm : 0 < m)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hcont : Continuous φ)
    (hstrong : StrongConvexOn Set.univ m φ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hlow : ∀ x, (m / 2) * ‖x - x₀‖ ^ 2 ≤ φ x) :
    ∃! xStar : EuclideanSpace ℝ (Fin d), IsMinOn φ Set.univ xStar := by
  let R : ℝ := Real.sqrt (2 * (|φ x₀| + 1) / m)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨xStar, _, hxStar_minK⟩ := (isCompact_closedBall x₀ R).exists_isMinOn
    ⟨x₀, Metric.mem_closedBall_self hR_nn⟩ hcont.continuousOn
  have hx0 : φ xStar ≤ φ x₀ := hxStar_minK (Metric.mem_closedBall_self hR_nn)
  have hxStar_min : IsMinOn φ Set.univ xStar := fun x _ ↦ by
    change φ xStar ≤ φ x
    by_cases hx : x ∈ Metric.closedBall x₀ R
    · exact hxStar_minK hx
    · have hgt : R < ‖x - x₀‖ := by simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hx
      have hsq : R ^ 2 < ‖x - x₀‖ ^ 2 := sq_lt_sq' (by linarith) hgt
      have h1 := mul_lt_mul_of_pos_left hsq hm
      rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hm.ne'] at h1
      linarith [le_abs_self (φ x₀), hlow x]
  refine ⟨xStar, hxStar_min, fun y hy ↦ ?_⟩
  by_contra hne
  have hconv := (strongConvexOn_iff_convex.mp hstrong).2 (Set.mem_univ y) (Set.mem_univ xStar)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  let mid : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xStar
  have hmid_norm : (1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 2 : ℝ) * ‖xStar‖ ^ 2 - ‖mid‖ ^ 2 =
      (1 / 4 : ℝ) * ‖y - xStar‖ ^ 2 := by
    have h1 : mid = (1 / 2 : ℝ) • (y + xStar) := (smul_add _ _ _).symm
    rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, norm_add_sq_real,
      norm_sub_sq_real]; ring
  have hc : φ mid - m / 2 * ‖mid‖ ^ 2 ≤
      (1 / 2) * (φ y - m / 2 * ‖y‖ ^ 2) + (1 / 2) * (φ xStar - m / 2 * ‖xStar‖ ^ 2) := hconv
  have hy_le : φ y ≤ φ mid := hy (Set.mem_univ mid)
  have hx_le : φ xStar ≤ φ mid := hxStar_min (Set.mem_univ mid)
  have hpos : 0 < (m / 8) * ‖y - xStar‖ ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
  nlinarith

/-! ### Inner ADMM Subproblem Reduction and Fixed-Point Optimality -/

/-- Weighted quadratic center $c$ in the inner subproblem ``. -/
noncomputable def innerAdmmCenter (h ρt γt : ℝ) {d : ℕ}
    (θk θ₁t θ₂t ut : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (ρt / (ρt + γt + h)) • (θ₂t - ut) + (γt / (ρt + γt + h)) • θ₁t + (h / (ρt + γt + h)) • θk

theorem innerAdmmCenter_def (h ρt γt : ℝ) {d : ℕ}
    (θk θ₁t θ₂t ut : EuclideanSpace ℝ (Fin d)) :
    innerAdmmCenter h ρt γt θk θ₁t θ₂t ut =
      (ρt / (ρt + γt + h)) • (θ₂t - ut) + (γt / (ρt + γt + h)) • θ₁t +
        (h / (ρt + γt + h)) • θk := by rfl

/-- Affine shift $b = F(\theta^{(k)}; x_t) - D_{F_t}(\theta^{(k)}) \theta^{(k)}$ in
``. -/
noncomputable def innerAdmmShift {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (xt : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin N) :=
  F θk xt - fderiv ℝ (fun θ' ↦ F θ' xt) θk θk

theorem innerAdmmShift_def {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (xt : EuclideanSpace ℝ (Fin m)) :
    innerAdmmShift F θk xt = F θk xt - fderiv ℝ (fun θ' ↦ F θ' xt) θk θk := by rfl

/-- Combined quadratic weight $\lambda = \frac{\rho_t + \gamma_t + h}{2}$ in
``. -/
noncomputable def innerAdmmLambda (h ρt γt : ℝ) : ℝ := (ρt + γt + h) / 2

theorem innerAdmmLambda_def (h ρt γt : ℝ) : innerAdmmLambda h ρt γt = (ρt + γt + h) / 2 := by rfl

/-- Residual constant from completing the square in ``. -/
noncomputable def innerAdmmConst (h ρt γt : ℝ) {d : ℕ}
    (θk θ₁t θ₂t ut : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ρt / 2) * ‖θ₂t - ut‖ ^ 2 + (γt / 2) * ‖θ₁t‖ ^ 2 + (h / 2) * ‖θk‖ ^ 2 -
    innerAdmmLambda h ρt γt * ‖innerAdmmCenter h ρt γt θk θ₁t θ₂t ut‖ ^ 2

theorem innerAdmmConst_def (h ρt γt : ℝ) {d : ℕ} (θk θ₁t θ₂t ut : EuclideanSpace ℝ (Fin d)) :
    innerAdmmConst h ρt γt θk θ₁t θ₂t ut =
      (ρt / 2) * ‖θ₂t - ut‖ ^ 2 + (γt / 2) * ‖θ₁t‖ ^ 2 + (h / 2) * ‖θk‖ ^ 2 -
        innerAdmmLambda h ρt γt * ‖innerAdmmCenter h ρt γt θk θ₁t θ₂t ut‖ ^ 2 := by rfl

/-- Composite $\ell_p$ plus quadratic inner subproblem objective
$\|A x + b\|_p + \lambda \|x - c\|_2^2$ from Equation ``. -/
noncomputable def innerSubproblemObj (p : ℝ) {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) (lam : ℝ) (c x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lpNorm p (A x + b) + lam * ‖x - c‖ ^ 2

theorem innerSubproblemObj_def (p : ℝ) {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    innerSubproblemObj p A b lam c = fun x ↦ lpNorm p (A x + b) + lam * ‖x - c‖ ^ 2 := by rfl

@[simp]
theorem innerSubproblemObj_apply (p : ℝ) {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) (lam : ℝ) (c x : EuclideanSpace ℝ (Fin d)) :
    innerSubproblemObj p A b lam c x = lpNorm p (A x + b) + lam * ‖x - c‖ ^ 2 := by rfl

/-- Exact algebraic reduction of the primal SADM objective `` to
`innerSubproblemObj` (``) up to a constant independent of $\theta_1$. -/
theorem sadm_theta1_obj_eq_innerSubproblemObj_add_const {p h ρt γt : ℝ}
    (hS : 0 < ρt + γt + h) {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk θ₁t θ₂t ut : EuclideanSpace ℝ (Fin d)) (xt : EuclideanSpace ℝ (Fin m))
    (θ₁ : EuclideanSpace ℝ (Fin d)) :
    sadmSampleObj p h F θk xt θ₁ + (ρt / 2) * ‖θ₁ - θ₂t + ut‖ ^ 2 +
        (γt / 2) * ‖θ₁ - θ₁t‖ ^ 2 =
      innerSubproblemObj p (fderiv ℝ (fun θ' ↦ F θ' xt) θk) (innerAdmmShift F θk xt)
        (innerAdmmLambda h ρt γt) (innerAdmmCenter h ρt γt θk θ₁t θ₂t ut) θ₁ +
        innerAdmmConst h ρt γt θk θ₁t θ₂t ut := by
  have hSne : ρt + γt + h ≠ 0 := hS.ne'
  let A := fderiv ℝ (fun θ' ↦ F θ' xt) θk
  have hlin : F θk xt + A (θ₁ - θk) = A θ₁ + innerAdmmShift F θk xt := by
    rw [map_sub, innerAdmmShift_def]; abel
  have hsub : θ₁ - θ₂t + ut = θ₁ - (θ₂t - ut) := by abel
  have hinner : (ρt + γt + h) * ⟪θ₁, innerAdmmCenter h ρt γt θk θ₁t θ₂t ut⟫ =
      ρt * ⟪θ₁, θ₂t - ut⟫ + γt * ⟪θ₁, θ₁t⟫ + h * ⟪θ₁, θk⟫ := by
    rw [innerAdmmCenter_def, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right]; field_simp [hSne]
  simp only [sadmSampleObj_apply, linearizedSampleLoss_apply, innerSubproblemObj_apply]
  change lpNorm p (F θk xt + A (θ₁ - θk)) + (h / 2) * ‖θ₁ - θk‖ ^ 2 +
      (ρt / 2) * ‖θ₁ - θ₂t + ut‖ ^ 2 + (γt / 2) * ‖θ₁ - θ₁t‖ ^ 2 = _
  rw [hlin, hsub, innerAdmmConst_def, innerAdmmLambda_def, norm_sub_sq_real θ₁ θk,
    norm_sub_sq_real θ₁ (θ₂t - ut), norm_sub_sq_real θ₁ θ₁t,
    norm_sub_sq_real θ₁ (innerAdmmCenter h ρt γt θk θ₁t θ₂t ut)]
  linarith [hinner]

/-- Equivalence of global minimizers between `` and
`innerSubproblemObj` (``). -/
theorem isMinOn_sadm_theta1_iff_innerSubproblemObj {p h ρt γt : ℝ}
    (hS : 0 < ρt + γt + h) {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk θ₁t θ₂t ut : EuclideanSpace ℝ (Fin d)) (xt : EuclideanSpace ℝ (Fin m))
    (θStar : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun θ₁ ↦ sadmSampleObj p h F θk xt θ₁ + (ρt / 2) * ‖θ₁ - θ₂t + ut‖ ^ 2 +
      (γt / 2) * ‖θ₁ - θ₁t‖ ^ 2) Set.univ θStar ↔
      IsMinOn (innerSubproblemObj p (fderiv ℝ (fun θ' ↦ F θ' xt) θk) (innerAdmmShift F θk xt)
        (innerAdmmLambda h ρt γt) (innerAdmmCenter h ρt γt θk θ₁t θ₂t ut)) Set.univ θStar := by
  constructor <;> intro hmin θ hθ
  · have h1 : sadmSampleObj p h F θk xt θStar + (ρt / 2) * ‖θStar - θ₂t + ut‖ ^ 2 +
        (γt / 2) * ‖θStar - θ₁t‖ ^ 2 ≤
        sadmSampleObj p h F θk xt θ + (ρt / 2) * ‖θ - θ₂t + ut‖ ^ 2 +
        (γt / 2) * ‖θ - θ₁t‖ ^ 2 := hmin hθ
    rw [sadm_theta1_obj_eq_innerSubproblemObj_add_const hS,
      sadm_theta1_obj_eq_innerSubproblemObj_add_const hS] at h1
    change innerSubproblemObj _ _ _ _ _ θStar ≤ innerSubproblemObj _ _ _ _ _ θ; linarith
  · have h1 : innerSubproblemObj p (fderiv ℝ (fun θ' ↦ F θ' xt) θk) (innerAdmmShift F θk xt)
        (innerAdmmLambda h ρt γt) (innerAdmmCenter h ρt γt θk θ₁t θ₂t ut) θStar ≤
      innerSubproblemObj p (fderiv ℝ (fun θ' ↦ F θ' xt) θk) (innerAdmmShift F θk xt)
        (innerAdmmLambda h ρt γt) (innerAdmmCenter h ρt γt θk θ₁t θ₂t ut) θ := hmin hθ
    change sadmSampleObj p h F θk xt θStar + (ρt / 2) * ‖θStar - θ₂t + ut‖ ^ 2 +
        (γt / 2) * ‖θStar - θ₁t‖ ^ 2 ≤
      sadmSampleObj p h F θk xt θ + (ρt / 2) * ‖θ - θ₂t + ut‖ ^ 2 + (γt / 2) * ‖θ - θ₁t‖ ^ 2
    rw [sadm_theta1_obj_eq_innerSubproblemObj_add_const hS,
      sadm_theta1_obj_eq_innerSubproblemObj_add_const hS]; linarith

/-- Existence and uniqueness of the global minimizer of `innerSubproblemObj`. -/
theorem existsUnique_isMinOn_innerSubproblemObj {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {d N : ℕ} (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) (c : EuclideanSpace ℝ (Fin d)) :
    ∃! xStar : EuclideanSpace ℝ (Fin d),
      IsMinOn (innerSubproblemObj p A b lam c) Set.univ xStar := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hcont : Continuous (innerSubproblemObj p A b lam c) := by
    rw [innerSubproblemObj_def]
    exact ((continuous_lpNorm hp0 N).comp (A.continuous.add continuous_const)).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  have hconv_f : ConvexOn ℝ Set.univ (fun x ↦ lpNorm p (A x + b)) := by
    refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
    have haff : A (α • x + β • y) + b = α • (A x + b) + β • (A y + b) := by
      have hb : b = (α + β) • b := by rw [hαβ, one_smul]
      conv_lhs => rw [hb]
      rw [map_add, map_smul, map_smul, add_smul, smul_add, smul_add]; abel
    dsimp only; rw [haff]
    exact (convexOn_lpNorm hp N).2 (Set.mem_univ _) (Set.mem_univ _) hα hβ hαβ
  have hstrong_g : StrongConvexOn Set.univ (2 * lam) (fun x ↦ lam * ‖x - c‖ ^ 2) := by
    simpa [mul_div_cancel_left₀ lam two_ne_zero] using strongConvexOn_norm_sub_sq (m := 2 * lam) c
  refine existsUnique_isMinOn_univ_of_strongConvex (m := 2 * lam) (by positivity) hcont
    (strongConvexOn_add_convexOn hconv_f hstrong_g) c fun x ↦ ?_
  rw [innerSubproblemObj_apply, mul_div_cancel_left₀ lam two_ne_zero]
  linarith [lpNorm_nonneg hp0 (A x + b)]

/-- Constrained splitting objective $\|y\|_p + \lambda \|x - c\|_2^2$ from
``. -/
noncomputable def innerSplitObj (p : ℝ) {d N : ℕ} (lam : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) : ℝ :=
  lpNorm p xy.2 + lam * ‖xy.1 - c‖ ^ 2

theorem innerSplitObj_def (p : ℝ) (d N : ℕ) (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    (innerSplitObj p lam c : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N) → ℝ) =
      fun xy ↦ lpNorm p xy.2 + lam * ‖xy.1 - c‖ ^ 2 := by rfl

@[simp]
theorem innerSplitObj_apply (p : ℝ) {d N : ℕ} (lam : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) :
    innerSplitObj p lam c xy = lpNorm p xy.2 + lam * ‖xy.1 - c‖ ^ 2 := by rfl

/-- Affine splitting constraint set $\{(x, y) \mid A x + b - y = 0\}$ from
``. -/
def innerSplitConstraint {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) :=
  {xy | A xy.1 + b - xy.2 = 0}

theorem innerSplitConstraint_def {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)) (b : EuclideanSpace ℝ (Fin N)) :
    innerSplitConstraint A b = {xy | A xy.1 + b - xy.2 = 0} := by rfl

@[simp]
theorem mem_innerSplitConstraint_iff {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)) (b : EuclideanSpace ℝ (Fin N))
    (xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) :
    xy ∈ innerSplitConstraint A b ↔ A xy.1 + b - xy.2 = 0 := by rfl

/-- Equivalence between `` and constrained splitting
``. -/
theorem isMinOn_innerSubproblemObj_iff_innerSplit (p : ℝ) {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) (lam : ℝ) (c xStar : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (innerSubproblemObj p A b lam c) Set.univ xStar ↔
      IsMinOn (innerSplitObj p lam c) (innerSplitConstraint A b) (xStar, A xStar + b) := by
  constructor
  · intro hmin xy hxy
    have hy : xy.2 = A xy.1 + b := (sub_eq_zero.mp hxy).symm
    have h1 : innerSubproblemObj p A b lam c xStar ≤ innerSubproblemObj p A b lam c xy.1 :=
      hmin (Set.mem_univ _)
    change innerSplitObj p lam c (xStar, A xStar + b) ≤ innerSplitObj p lam c xy
    simpa [innerSplitObj_apply, innerSubproblemObj_apply, hy] using h1
  · intro hmin x _
    have h1 : innerSplitObj p lam c (xStar, A xStar + b) ≤ innerSplitObj p lam c (x, A x + b) :=
      hmin (by simp)
    change innerSubproblemObj p A b lam c xStar ≤ innerSubproblemObj p A b lam c x
    simpa [innerSplitObj_apply, innerSubproblemObj_apply] using h1

/-- Any constrained minimizer $(x^*, y^*)$ of `` satisfies
$y^* = A x^* + b$ and $x^*$ minimizes ``. -/
theorem isMinOn_innerSplit_imp_innerSubproblemObj (p : ℝ) {d N : ℕ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {b : EuclideanSpace ℝ (Fin N)} {lam : ℝ} {c xStar : EuclideanSpace ℝ (Fin d)}
    {yStar : EuclideanSpace ℝ (Fin N)} (hfeas : (xStar, yStar) ∈ innerSplitConstraint A b)
    (hmin : IsMinOn (innerSplitObj p lam c) (innerSplitConstraint A b) (xStar, yStar)) :
    yStar = A xStar + b ∧ IsMinOn (innerSubproblemObj p A b lam c) Set.univ xStar := by
  have hy : yStar = A xStar + b := (sub_eq_zero.mp hfeas).symm
  exact ⟨hy, (isMinOn_innerSubproblemObj_iff_innerSplit p A b lam c xStar).mpr (hy ▸ hmin)⟩

/-! ### Proximal Operator for $\ell_p$ Norms and Inner ADMM Iterations -/

/-- Objective $\|u\|_p + \frac{\rho}{2} \|u - w\|_2^2$ defining the $\ell_p$ proximal operator
``. -/
noncomputable def lpProxObj (p ρ : ℝ) {d : ℕ} (w u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lpNorm p u + (ρ / 2) * ‖u - w‖ ^ 2

theorem lpProxObj_def (p ρ : ℝ) {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    lpProxObj p ρ w = fun u ↦ lpNorm p u + (ρ / 2) * ‖u - w‖ ^ 2 := by rfl

@[simp]
theorem lpProxObj_apply (p ρ : ℝ) {d : ℕ} (w u : EuclideanSpace ℝ (Fin d)) :
    lpProxObj p ρ w u = lpNorm p u + (ρ / 2) * ‖u - w‖ ^ 2 := by rfl

/-- Existence and uniqueness of the global minimizer of `lpProxObj` for $p \ge 1$ and
$\rho > 0$. -/
theorem existsUnique_isMinOn_lpProxObj {p ρ : ℝ} (hp : 1 ≤ p) (hρ : 0 < ρ) {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) :
    ∃! uStar : EuclideanSpace ℝ (Fin d), IsMinOn (lpProxObj p ρ w) Set.univ uStar := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hcont : Continuous (lpProxObj p ρ w) := by
    rw [lpProxObj_def]
    exact (continuous_lpNorm hp0 d).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  refine existsUnique_isMinOn_univ_of_strongConvex hρ hcont
    (strongConvexOn_add_convexOn (convexOn_lpNorm hp d) (strongConvexOn_norm_sub_sq w)) w
    fun u ↦ ?_
  rw [lpProxObj_apply]; linarith [lpNorm_nonneg hp0 u]

/-- The $\ell_p$ proximal operator $\mathrm{prox}_{\rho^{-1}\|\cdot\|_p}(w)$ from
``. -/
noncomputable def lpProx (p ρ : ℝ) {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ u, IsMinOn (lpProxObj p ρ w) Set.univ u then h.choose else 0

theorem isMinOn_lpProx {p ρ : ℝ} (hp : 1 ≤ p) (hρ : 0 < ρ) {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) : IsMinOn (lpProxObj p ρ w) Set.univ (lpProx p ρ w) := by
  classical
  obtain ⟨u, hu, _⟩ := existsUnique_isMinOn_lpProxObj hp hρ w
  have hex : ∃ u', IsMinOn (lpProxObj p ρ w) Set.univ u' := ⟨u, hu⟩
  change IsMinOn (lpProxObj p ρ w) Set.univ
    (if h : ∃ u, IsMinOn (lpProxObj p ρ w) Set.univ u then h.choose else 0)
  simpa [hex] using hex.choose_spec

theorem isMinOn_lpProxObj_iff {p ρ : ℝ} (hp : 1 ≤ p) (hρ : 0 < ρ) {d : ℕ}
    (w u : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (lpProxObj p ρ w) Set.univ u ↔ u = lpProx p ρ w := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_lpProxObj hp hρ w
  have hprox := isMinOn_lpProx hp hρ w
  exact ⟨fun hu ↦ (huniq u hu).trans (huniq _ hprox).symm, fun h ↦ h ▸ hprox⟩

/-- Auxiliary $y$-update objective $\|y\|_p + \frac{\rho'}{2} \|y - A x^k - b + z^k\|_2^2$ from
``. -/
noncomputable def innerAdmmYObj (p ρ' : ℝ) {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) (xk : EuclideanSpace ℝ (Fin d))
    (zk y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  lpNorm p y + (ρ' / 2) * ‖y - A xk - b + zk‖ ^ 2

theorem innerAdmmYObj_def (p ρ' : ℝ) {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)) (b : EuclideanSpace ℝ (Fin N))
    (xk : EuclideanSpace ℝ (Fin d)) (zk : EuclideanSpace ℝ (Fin N)) :
    innerAdmmYObj p ρ' A b xk zk = fun y ↦ lpNorm p y + (ρ' / 2) * ‖y - A xk - b + zk‖ ^ 2 := by
  rfl

@[simp]
theorem innerAdmmYObj_apply (p ρ' : ℝ) {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)) (b : EuclideanSpace ℝ (Fin N))
    (xk : EuclideanSpace ℝ (Fin d)) (zk y : EuclideanSpace ℝ (Fin N)) :
    innerAdmmYObj p ρ' A b xk zk y = lpNorm p y + (ρ' / 2) * ‖y - A xk - b + zk‖ ^ 2 := by rfl

private theorem innerAdmmYObj_eq_lpProxObj (p ρ' : ℝ) {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)) (b : EuclideanSpace ℝ (Fin N))
    (xk : EuclideanSpace ℝ (Fin d)) (zk : EuclideanSpace ℝ (Fin N)) :
    innerAdmmYObj p ρ' A b xk zk = lpProxObj p ρ' (A xk + b - zk) := by
  ext y; rw [innerAdmmYObj_apply, lpProxObj_apply]
  have hsub : y - A xk - b + zk = y - (A xk + b - zk) := by abel
  rw [hsub]

theorem existsUnique_isMinOn_innerAdmmYObj {p ρ' : ℝ} (hp : 1 ≤ p) (hρ' : 0 < ρ') {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)) (b : EuclideanSpace ℝ (Fin N))
    (xk : EuclideanSpace ℝ (Fin d)) (zk : EuclideanSpace ℝ (Fin N)) :
    ∃! yNext : EuclideanSpace ℝ (Fin N),
      IsMinOn (innerAdmmYObj p ρ' A b xk zk) Set.univ yNext := by
  rw [innerAdmmYObj_eq_lpProxObj]; exact existsUnique_isMinOn_lpProxObj hp hρ' _

/-- Inner ADMM $y$-step operator ``. -/
noncomputable def innerAdmmStepY (p ρ' : ℝ) {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)) (b : EuclideanSpace ℝ (Fin N))
    (xk : EuclideanSpace ℝ (Fin d)) (zk : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) := by
  classical
  exact if h : ∃ y, IsMinOn (innerAdmmYObj p ρ' A b xk zk) Set.univ y then h.choose else 0

theorem isMinOn_innerAdmmStepY {p ρ' : ℝ} (hp : 1 ≤ p) (hρ' : 0 < ρ') {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)) (b : EuclideanSpace ℝ (Fin N))
    (xk : EuclideanSpace ℝ (Fin d)) (zk : EuclideanSpace ℝ (Fin N)) :
    IsMinOn (innerAdmmYObj p ρ' A b xk zk) Set.univ (innerAdmmStepY p ρ' A b xk zk) := by
  classical
  obtain ⟨y, hy, _⟩ := existsUnique_isMinOn_innerAdmmYObj hp hρ' A b xk zk
  have hex : ∃ y', IsMinOn (innerAdmmYObj p ρ' A b xk zk) Set.univ y' := ⟨y, hy⟩
  change IsMinOn (innerAdmmYObj p ρ' A b xk zk) Set.univ
    (if h : ∃ y, IsMinOn (innerAdmmYObj p ρ' A b xk zk) Set.univ y then h.choose else 0)
  simpa [hex] using hex.choose_spec

theorem innerAdmmStepY_eq_lpProx {p ρ' : ℝ} (hp : 1 ≤ p) (hρ' : 0 < ρ') {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)) (b : EuclideanSpace ℝ (Fin N))
    (xk : EuclideanSpace ℝ (Fin d)) (zk : EuclideanSpace ℝ (Fin N)) :
    innerAdmmStepY p ρ' A b xk zk = lpProx p ρ' (A xk + b - zk) := by
  have h := isMinOn_innerAdmmStepY hp hρ' A b xk zk
  rw [innerAdmmYObj_eq_lpProxObj] at h
  exact (isMinOn_lpProxObj_iff hp hρ' _ _).mp h

/-- Quadratic $x$-update objective in ``. -/
noncomputable def innerAdmmXObj (lam ρ' : ℝ) {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) (c : EuclideanSpace ℝ (Fin d))
    (yNext zk : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam * ‖x - c‖ ^ 2 + (ρ' / 2) * ‖yNext - A x - b + zk‖ ^ 2

theorem innerAdmmXObj_def (lam ρ' : ℝ) {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)) (b : EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin d)) (yNext zk : EuclideanSpace ℝ (Fin N)) :
    innerAdmmXObj lam ρ' A b c yNext zk =
      fun x ↦ lam * ‖x - c‖ ^ 2 + (ρ' / 2) * ‖yNext - A x - b + zk‖ ^ 2 := by rfl

@[simp]
theorem innerAdmmXObj_apply (lam ρ' : ℝ) {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)) (b : EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin d)) (yNext zk : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin d)) :
    innerAdmmXObj lam ρ' A b c yNext zk x =
      lam * ‖x - c‖ ^ 2 + (ρ' / 2) * ‖yNext - A x - b + zk‖ ^ 2 := by rfl

theorem existsUnique_isMinOn_innerAdmmXObj {lam ρ' : ℝ} (hlam : 0 < lam) (hρ' : 0 ≤ ρ')
    {d N : ℕ} (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) (c : EuclideanSpace ℝ (Fin d))
    (yNext zk : EuclideanSpace ℝ (Fin N)) :
    ∃! xNext : EuclideanSpace ℝ (Fin d),
      IsMinOn (innerAdmmXObj lam ρ' A b c yNext zk) Set.univ xNext := by
  have hcont : Continuous (innerAdmmXObj lam ρ' A b c yNext zk) := by
    rw [innerAdmmXObj_def]
    refine (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).add ?_
    exact continuous_const.mul
      ((((continuous_const.sub A.continuous).sub continuous_const).add continuous_const).norm.pow
        2)
  have hconv_pen : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (ρ' / 2) * ‖yNext - A x - b + zk‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
    let ux := yNext - A x - b + zk
    let uy := yNext - A y - b + zk
    have haff : yNext - A (α • x + β • y) - b + zk = α • ux + β • uy := by
      have hyz : yNext - b + zk = (α + β) • (yNext - b + zk) := by rw [hαβ, one_smul]
      have hlhs : yNext - A (α • x + β • y) - b + zk =
          (yNext - b + zk) - A (α • x + β • y) := by abel
      rw [hlhs, hyz, add_smul, map_add, map_smul, map_smul]
      dsimp only [ux, uy]; simp only [smul_sub, smul_add]; abel
    dsimp only; rw [haff, smul_eq_mul, smul_eq_mul]
    have hdiff : α * ‖ux‖ ^ 2 + β * ‖uy‖ ^ 2 - ‖α • ux + β • uy‖ ^ 2 = α * β * ‖ux - uy‖ ^ 2 := by
      have h1 : α = 1 - β := by linarith
      have ha_n : ‖α • ux‖ = α * ‖ux‖ := by rw [norm_smul, Real.norm_of_nonneg hα]
      have hb_n : ‖β • uy‖ = β * ‖uy‖ := by rw [norm_smul, Real.norm_of_nonneg hβ]
      rw [norm_add_sq_real (α • ux) (β • uy), ha_n, hb_n, real_inner_smul_left,
        real_inner_smul_right, norm_sub_sq_real, h1]; ring
    have hle : ‖α • ux + β • uy‖ ^ 2 ≤ α * ‖ux‖ ^ 2 + β * ‖uy‖ ^ 2 := by
      nlinarith [mul_nonneg hα hβ, sq_nonneg ‖ux - uy‖, hdiff]
    have hmul := mul_le_mul_of_nonneg_left hle (div_nonneg hρ' zero_le_two)
    linarith
  have hstrong_base : StrongConvexOn Set.univ (2 * lam) (fun x ↦ lam * ‖x - c‖ ^ 2) := by
    simpa [mul_div_cancel_left₀ lam two_ne_zero] using strongConvexOn_norm_sub_sq (m := 2 * lam) c
  have hstrong : StrongConvexOn Set.univ (2 * lam) (innerAdmmXObj lam ρ' A b c yNext zk) := by
    convert strongConvexOn_add_convexOn hconv_pen hstrong_base using 1
    ext x; rw [innerAdmmXObj_apply, add_comm]
  refine existsUnique_isMinOn_univ_of_strongConvex (m := 2 * lam) (by positivity) hcont hstrong c
    fun x ↦ ?_
  rw [innerAdmmXObj_apply, mul_div_cancel_left₀ lam two_ne_zero]
  have hnn : 0 ≤ (ρ' / 2) * ‖yNext - A x - b + zk‖ ^ 2 := by positivity
  linarith

/-- Inner ADMM $x$-step operator in ``. -/
noncomputable def innerAdmmStepX (lam ρ' : ℝ) {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)) (b : EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin d)) (yNext zk : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ x, IsMinOn (innerAdmmXObj lam ρ' A b c yNext zk) Set.univ x then h.choose else 0

theorem isMinOn_innerAdmmStepX {lam ρ' : ℝ} (hlam : 0 < lam) (hρ' : 0 ≤ ρ') {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)) (b : EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin d)) (yNext zk : EuclideanSpace ℝ (Fin N)) :
    IsMinOn (innerAdmmXObj lam ρ' A b c yNext zk) Set.univ
      (innerAdmmStepX lam ρ' A b c yNext zk) := by
  classical
  obtain ⟨x, hx, _⟩ := existsUnique_isMinOn_innerAdmmXObj hlam hρ' A b c yNext zk
  have hex : ∃ x', IsMinOn (innerAdmmXObj lam ρ' A b c yNext zk) Set.univ x' := ⟨x, hx⟩
  change IsMinOn (innerAdmmXObj lam ρ' A b c yNext zk) Set.univ
    (if h : ∃ x, IsMinOn (innerAdmmXObj lam ρ' A b c yNext zk) Set.univ x then h.choose else 0)
  simpa [hex] using hex.choose_spec

/-- Inner ADMM dual update $z^{k+1} = z^k + y^{k+1} - A x^{k+1} - b$ in
``. -/
def innerAdmmStepZ {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b yNext : EuclideanSpace ℝ (Fin N)) (xNext : EuclideanSpace ℝ (Fin d))
    (zk : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  zk + yNext - A xNext - b

theorem innerAdmmStepZ_def {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b yNext : EuclideanSpace ℝ (Fin N)) (xNext : EuclideanSpace ℝ (Fin d))
    (zk : EuclideanSpace ℝ (Fin N)) :
    innerAdmmStepZ A b yNext xNext zk = zk + yNext - A xNext - b := by rfl

/-- Every fixed point $(x^*, y^*, z^*)$ of `` satisfies
$A x^* + b - y^* = 0$ and globally minimizes `innerSubproblemObj` (``). -/
theorem innerAdmm_fixedPoint_primal_feasible_and_isMinOn {p lam ρ' : ℝ}
    (hp : 1 ≤ p) (hlam : 0 < lam) (hρ' : 0 < ρ') {d N : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) (c xStar : EuclideanSpace ℝ (Fin d))
    (yStar zStar : EuclideanSpace ℝ (Fin N))
    (hy : yStar = innerAdmmStepY p ρ' A b xStar zStar)
    (hx : xStar = innerAdmmStepX lam ρ' A b c yStar zStar)
    (hz : zStar = innerAdmmStepZ A b yStar xStar zStar) :
    A xStar + b - yStar = 0 ∧ IsMinOn (innerSubproblemObj p A b lam c) Set.univ xStar := by
  have hfeas : A xStar + b - yStar = 0 := by
    rw [innerAdmmStepZ_def] at hz
    have h0 : yStar - A xStar - b = 0 := by
      calc yStar - A xStar - b = (zStar + yStar - A xStar - b) - zStar := by abel
        _ = zStar - zStar := by rw [← hz]
        _ = 0 := sub_self _
    calc A xStar + b - yStar = -(yStar - A xStar - b) := by abel
      _ = 0 := by rw [h0, neg_zero]
  have hy_eq : yStar = A xStar + b := (sub_eq_zero.mp hfeas).symm
  refine ⟨hfeas, fun x _ ↦ ?_⟩
  change innerSubproblemObj p A b lam c xStar ≤ innerSubproblemObj p A b lam c x
  have hy_min : IsMinOn (innerAdmmYObj p ρ' A b xStar zStar) Set.univ yStar :=
    hy ▸ isMinOn_innerAdmmStepY hp hρ' A b xStar zStar
  have hx_min : IsMinOn (innerAdmmXObj lam ρ' A b c yStar zStar) Set.univ xStar :=
    hx ▸ isMinOn_innerAdmmStepX hlam hρ'.le A b c yStar zStar
  let y := A x + b
  have hy_var : lpNorm p yStar - lpNorm p y ≤ ρ' * ⟪y - yStar, zStar⟫ := by
    by_contra hlt; push Not at hlt
    let D := lpNorm p yStar - lpNorm p y - ρ' * ⟪y - yStar, zStar⟫
    have hD : 0 < D := sub_pos.mpr hlt
    let B := (ρ' / 2) * ‖y - yStar‖ ^ 2 + 1
    have hB : 0 < B := by positivity
    let t := min (1 / 2 : ℝ) (D / (2 * B))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    let yt := (1 - t) • yStar + t • y
    have hyt_step : innerAdmmYObj p ρ' A b xStar zStar yStar ≤
        innerAdmmYObj p ρ' A b xStar zStar yt := hy_min (Set.mem_univ yt)
    have hconv : lpNorm p yt ≤ (1 - t) * lpNorm p yStar + t * lpNorm p y :=
      (convexOn_lpNorm hp N).2 (Set.mem_univ _) (Set.mem_univ _)
        (by linarith [min_le_left (1 / 2 : ℝ) (D / (2 * B))]) ht_pos.le (by ring)
    have hyt_sub : yt - A xStar - b + zStar = t • (y - yStar) + zStar := by
      have h1 : yt - yStar = t • (y - yStar) := by
        dsimp only [yt]; rw [sub_smul, one_smul, smul_sub]; abel
      have h2 : yt - A xStar - b + zStar = (yt - yStar) + zStar := by rw [hy_eq]; abel
      rw [h2, h1]
    have hys_sub : yStar - A xStar - b + zStar = zStar := by rw [hy_eq]; abel
    rw [innerAdmmYObj_apply, innerAdmmYObj_apply, hyt_sub, hys_sub,
      norm_add_sq_real (t • (y - yStar)) zStar, norm_smul, Real.norm_of_nonneg ht_pos.le,
      mul_pow, real_inner_smul_left] at hyt_step
    have hdiv : D ≤ t * ((ρ' / 2) * ‖y - yStar‖ ^ 2) := by
      have hquad : t * D ≤ t ^ 2 * ((ρ' / 2) * ‖y - yStar‖ ^ 2) := by
        dsimp only [D]; linarith [hyt_step, hconv]
      nlinarith [ht_pos]
    have htB : t * B ≤ D / 2 := by
      calc t * B ≤ (D / (2 * B)) * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le
        _ = D / 2 := by field_simp [hB.ne']
    have hBgt : t * ((ρ' / 2) * ‖y - yStar‖ ^ 2) < t * B := by dsimp only [B]; linarith
    linarith
  have hx_var : ρ' * ⟪A (x - xStar), zStar⟫ ≤ 2 * lam * ⟪xStar - c, x - xStar⟫ := by
    by_contra hlt; push Not at hlt
    let E := ρ' * ⟪A (x - xStar), zStar⟫ - 2 * lam * ⟪xStar - c, x - xStar⟫
    have hE : 0 < E := sub_pos.mpr hlt
    let M := lam * ‖x - xStar‖ ^ 2 + (ρ' / 2) * ‖A (x - xStar)‖ ^ 2 + 1
    have hM : 0 < M := by positivity
    let t := E / (2 * M)
    have ht : 0 < t := by positivity
    let xt := xStar + t • (x - xStar)
    have hxt_step : innerAdmmXObj lam ρ' A b c yStar zStar xStar ≤
        innerAdmmXObj lam ρ' A b c yStar zStar xt := hx_min (Set.mem_univ xt)
    have hxt_c : xt - c = (xStar - c) + t • (x - xStar) := by simp only [xt]; abel
    have hxt_z : yStar - A xt - b + zStar = zStar - t • A (x - xStar) := by
      simp only [xt, hy_eq, map_add, map_smul]; abel
    have hxs_z : yStar - A xStar - b + zStar = zStar := by rw [hy_eq]; abel
    rw [innerAdmmXObj_apply, innerAdmmXObj_apply, hxt_c, hxt_z, hxs_z,
      norm_add_sq_real (xStar - c) (t • (x - xStar)), norm_sub_sq_real zStar (t • A (x - xStar)),
      norm_smul, norm_smul, Real.norm_of_nonneg ht.le, mul_pow, mul_pow,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm (A (x - xStar)) zStar]
      at hxt_step
    have hdiv : E ≤ t * M := by
      have hquad : t * E ≤ t ^ 2 * (lam * ‖x - xStar‖ ^ 2 + (ρ' / 2) * ‖A (x - xStar)‖ ^ 2) := by
        dsimp only [E]; linarith [hxt_step]
      dsimp only [M]; nlinarith [ht]
    have htM : t * M = E / 2 := by dsimp only [t]; field_simp [hM.ne']
    linarith
  have hy_diff : y - yStar = A (x - xStar) := by simp only [y, hy_eq, map_sub]; abel
  have hnorm_c : ‖x - c‖ ^ 2 =
      ‖xStar - c‖ ^ 2 + 2 * ⟪xStar - c, x - xStar⟫ + ‖x - xStar‖ ^ 2 := by
    have hsplit : x - c = (xStar - c) + (x - xStar) := by abel
    rw [hsplit, norm_add_sq_real]
  rw [hy_diff] at hy_var
  simp only [innerSubproblemObj_apply]; rw [← hy_eq]
  change lpNorm p yStar + lam * ‖xStar - c‖ ^ 2 ≤ lpNorm p y + lam * ‖x - c‖ ^ 2
  nlinarith [hy_var, hx_var, hnorm_c, sq_nonneg ‖x - xStar‖]

/-! ### Closed-Form Special Cases ($p = 2, 1$), Orthant Reduction, and Zero Threshold -/

/-- Closed-form Euclidean block soft-thresholding formula for `lpProx 2 ρ w` when $\rho > 0$. -/
theorem lpProx_two_eq {ρ : ℝ} (hρ : 0 < ρ) {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    lpProx 2 ρ w = if ‖w‖ ≤ 1 / ρ then 0 else (1 - 1 / (ρ * ‖w‖)) • w := by
  symm; refine (isMinOn_lpProxObj_iff (by norm_num) hρ w _).mp fun u _ ↦ ?_
  change lpProxObj 2 ρ w _ ≤ lpProxObj 2 ρ w u
  have hlow : ‖u‖ + (ρ / 2) * (‖u‖ - ‖w‖) ^ 2 ≤ lpProxObj 2 ρ w u := by
    rw [lpProxObj_apply, lpNorm_two_eq_norm, norm_sub_sq_real]
    nlinarith [real_inner_le_norm u w, hρ]
  split_ifs with hw
  · have h0 : lpProxObj 2 ρ w 0 = (ρ / 2) * ‖w‖ ^ 2 := by simp [lpProxObj_apply]
    have h1 : 0 ≤ 1 - ρ * ‖w‖ := by linarith [(le_div_iff₀ hρ).mp hw]
    have hdiff : ‖u‖ + (ρ / 2) * (‖u‖ - ‖w‖) ^ 2 - (ρ / 2) * ‖w‖ ^ 2 =
        ‖u‖ * (1 - ρ * ‖w‖) + (ρ / 2) * ‖u‖ ^ 2 := by ring
    nlinarith [norm_nonneg u, sq_nonneg ‖u‖, h0, hlow, h1, hdiff]
  · push Not at hw
    have hw_pos : 0 < ‖w‖ := lt_trans (by positivity) hw
    have hρw : 1 < ρ * ‖w‖ := by linarith [(div_lt_iff₀ hρ).mp hw]
    let c := 1 - 1 / (ρ * ‖w‖)
    have hc_pos : 0 < c := sub_pos.mpr ((div_lt_one (by positivity)).mpr hρw)
    have hval : lpProxObj 2 ρ w (c • w) = ‖w‖ - 1 / (2 * ρ) := by
      have hsub : c • w - w = (-(1 / (ρ * ‖w‖))) • w := by
        dsimp only [c]; rw [sub_smul, one_smul, neg_smul]; abel
      rw [lpProxObj_apply, lpNorm_two_eq_norm, norm_smul, Real.norm_of_nonneg hc_pos.le, hsub,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      dsimp only [c]; field_simp [hρ.ne', hw_pos.ne']; ring
    have hsq : ‖u‖ + (ρ / 2) * (‖u‖ - ‖w‖) ^ 2 - (‖w‖ - 1 / (2 * ρ)) =
        (ρ / 2) * (‖u‖ - (‖w‖ - 1 / ρ)) ^ 2 := by field_simp [hρ.ne']; ring
    nlinarith [sq_nonneg (‖u‖ - (‖w‖ - 1 / ρ)), hval, hsq, hlow]

/-- Scalar soft-thresholding operator $\mathrm{sign}(a) \max(|a| - \tau, 0)$. -/
noncomputable def softThreshold (τ a : ℝ) : ℝ := Real.sign a * max (|a| - τ) 0

theorem softThreshold_def (τ a : ℝ) : softThreshold τ a = Real.sign a * max (|a| - τ) 0 := by rfl

private theorem softThreshold_isMin {ρ : ℝ} (hρ : 0 < ρ) (a t : ℝ) :
    |softThreshold (1 / ρ) a| + (ρ / 2) * (softThreshold (1 / ρ) a - a) ^ 2 ≤
      |t| + (ρ / 2) * (t - a) ^ 2 := by
  rw [softThreshold_def]
  by_cases ha : |a| ≤ 1 / ρ
  · rw [max_eq_right (sub_nonpos.mpr ha), mul_zero, abs_zero, zero_add, zero_sub, neg_sq]
    have h1 : 0 ≤ 1 - ρ * |a| := by linarith [(le_div_iff₀ hρ).mp ha]
    have hta : t * a ≤ |t| * |a| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [abs_nonneg t, sq_nonneg t, h1, hta]
  · push Not at ha
    rw [max_eq_left (sub_pos.mpr ha).le]
    have hne : a ≠ 0 := fun h0 ↦ by simp [h0] at ha; linarith [div_pos zero_lt_one hρ]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [abs_of_neg hneg] at ha ⊢
      rw [Real.sign_of_neg hneg]
      have hs : -1 * (-a - 1 / ρ) = a + 1 / ρ := by ring
      rw [hs, abs_of_neg (by linarith)]
      have hsq : (-t + (ρ / 2) * (t - a) ^ 2) - (-(a + 1 / ρ) + (ρ / 2) * (a + 1 / ρ - a) ^ 2) =
          (ρ / 2) * (t - (a + 1 / ρ)) ^ 2 := by field_simp [hρ.ne']; ring
      nlinarith [neg_le_abs t, sq_nonneg (t - (a + 1 / ρ)), hsq]
    · rw [abs_of_pos hpos] at ha ⊢
      rw [Real.sign_of_pos hpos, one_mul, abs_of_pos (by linarith)]
      have hsq : (t + (ρ / 2) * (t - a) ^ 2) - ((a - 1 / ρ) + (ρ / 2) * (a - 1 / ρ - a) ^ 2) =
          (ρ / 2) * (t - (a - 1 / ρ)) ^ 2 := by field_simp [hρ.ne']; ring
      nlinarith [le_abs_self t, sq_nonneg (t - (a - 1 / ρ)), hsq]

/-- Coordinatewise soft-thresholding formula for `lpProx 1 ρ w` when $\rho > 0$. -/
theorem lpProx_one_eq {ρ : ℝ} (hρ : 0 < ρ) {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    lpProx 1 ρ w = WithLp.toLp 2 (fun i ↦ softThreshold (1 / ρ) (w i)) := by
  symm; refine (isMinOn_lpProxObj_iff le_rfl hρ w _).mp fun u _ ↦ ?_
  change lpProxObj 1 ρ w _ ≤ lpProxObj 1 ρ w u
  rw [lpProxObj_apply, lpProxObj_apply, lpNorm_one_eq_sum, lpNorm_one_eq_sum,
    euclidean_norm_sub_sq_eq, euclidean_norm_sub_sq_eq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ softThreshold_isMin hρ (w i) (u i)

theorem lpProx_one_apply {ρ : ℝ} (hρ : 0 < ρ) {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    lpProx 1 ρ w i = softThreshold (1 / ρ) (w i) := by rw [lpProx_one_eq hρ]

/-- Rescaled nonnegative vector $\hat{w}_i = \rho |w_i|$ from Equation ``. -/
noncomputable def rescaledNonnegVec (ρ : ℝ) {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ ρ * |w i|)

theorem rescaledNonnegVec_def (ρ : ℝ) {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    rescaledNonnegVec ρ w = WithLp.toLp 2 (fun i ↦ ρ * |w i|) := by rfl

@[simp]
theorem rescaledNonnegVec_apply (ρ : ℝ) {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    rescaledNonnegVec ρ w i = ρ * |w i| := by rfl

/-- The nonnegative orthant $\mathbb{R}_+^d = \{u \in \mathbb{R}^d \mid \forall i, 0 \le u_i\}$.
-/
def nonnegOrthant (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {u | ∀ i : Fin d, 0 ≤ u i}

theorem nonnegOrthant_def (d : ℕ) : nonnegOrthant d = {u | ∀ i : Fin d, 0 ≤ u i} := by rfl

@[simp]
theorem mem_nonnegOrthant_iff {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    u ∈ nonnegOrthant d ↔ ∀ i : Fin d, 0 ≤ u i := by rfl

theorem rescaledNonnegVec_mem_nonnegOrthant {ρ : ℝ} (hρ : 0 ≤ ρ) {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) : rescaledNonnegVec ρ w ∈ nonnegOrthant d :=
  fun i ↦ by rw [rescaledNonnegVec_apply]; positivity

/-- Reduced nonnegative-orthant proximal objective $\|u\|_p + \frac{1}{2} \|u - \hat{w}\|_2^2$
from Equation ``. -/
noncomputable def lpProxNonnegObj (p : ℝ) {d : ℕ} (wHat u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lpNorm p u + (1 / 2) * ‖u - wHat‖ ^ 2

theorem lpProxNonnegObj_def (p : ℝ) {d : ℕ} (wHat : EuclideanSpace ℝ (Fin d)) :
    lpProxNonnegObj p wHat = fun u ↦ lpNorm p u + (1 / 2) * ‖u - wHat‖ ^ 2 := by rfl

@[simp]
theorem lpProxNonnegObj_apply (p : ℝ) {d : ℕ} (wHat u : EuclideanSpace ℝ (Fin d)) :
    lpProxNonnegObj p wHat u = lpNorm p u + (1 / 2) * ‖u - wHat‖ ^ 2 := by rfl

/-- Any minimizer $\hat{u}^*$ of `lpProxNonnegObj p wHat` on `nonnegOrthant d` vanishes whenever
$\hat{w}_i = 0$. -/
theorem isMinOn_lpProxNonnegObj_apply_eq_zero {p : ℝ} (hp : 1 ≤ p) {d : ℕ}
    {wHat uHatStar : EuclideanSpace ℝ (Fin d)} (hu_mem : uHatStar ∈ nonnegOrthant d)
    (hu_min : IsMinOn (lpProxNonnegObj p wHat) (nonnegOrthant d) uHatStar)
    {i : Fin d} (hwi : wHat i = 0) : uHatStar i = 0 := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ if j = i then 0 else uHatStar j)
  have hv_mem : v ∈ nonnegOrthant d := fun j ↦ by
    change 0 ≤ if j = i then 0 else uHatStar j; split_ifs; exacts [le_rfl, hu_mem j]
  have hlp_le : lpNorm p v ≤ lpNorm p uHatStar := by
    rw [lpNorm_eq_sum hp0, lpNorm_eq_sum hp0]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    change |if j = i then (0 : ℝ) else uHatStar j| ^ p ≤ |uHatStar j| ^ p
    split_ifs
    · rw [abs_zero, Real.zero_rpow hp0.ne']; positivity
    · exact le_rfl
  have hnorm_diff : ‖uHatStar - wHat‖ ^ 2 - ‖v - wHat‖ ^ 2 = (uHatStar i) ^ 2 := by
    rw [euclidean_norm_sub_sq_eq, euclidean_norm_sub_sq_eq, ← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin d, (uHatStar j - wHat j) ^ 2 - (v j - wHat j) ^ 2 =
        if j = i then (uHatStar i) ^ 2 else 0 := fun j ↦ by
      change (uHatStar j - wHat j) ^ 2 - ((if j = i then 0 else uHatStar j) - wHat j) ^ 2 = _
      split_ifs with hj; · subst hj; rw [hwi]; ring
      · ring
    simp [hterm]
  have hstep : lpProxNonnegObj p wHat uHatStar ≤ lpProxNonnegObj p wHat v := hu_min hv_mem
  rw [lpProxNonnegObj_apply, lpProxNonnegObj_apply] at hstep
  exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))

/-- Explicit agreement of `(Real.sign (w i) / ρ) * uHatStar i` with
`(if 0 ≤ w i then 1 else -1) * uHatStar i / ρ` whenever `w i = 0 → uHatStar i = 0`. -/
theorem sign_div_mul_eq_ite_mul_div (ρ : ℝ) {d : ℕ}
    (w uHatStar : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hzero : w i = 0 → uHatStar i = 0) :
    (Real.sign (w i) / ρ) * uHatStar i = (if 0 ≤ w i then 1 else -1) * uHatStar i / ρ := by
  rcases lt_trichotomy (w i) 0 with hneg | h0 | hpos
  · rw [Real.sign_of_neg hneg, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hneg h).elim]; ring
  · rw [hzero h0, mul_zero, mul_zero, zero_div]
  · rw [Real.sign_of_pos hpos, ite_eq_left_iff.mpr fun h ↦ (h hpos.le).elim]; ring

/-- Exact orthant-reduction equivalence between `` and ``. -/
theorem lpProx_eq_of_isMinOn_lpProxNonnegObj {p ρ : ℝ} (hp : 1 ≤ p) (hρ : 0 < ρ) {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) {uHatStar : EuclideanSpace ℝ (Fin d)}
    (hu_mem : uHatStar ∈ nonnegOrthant d)
    (hu_min : IsMinOn (lpProxNonnegObj p (rescaledNonnegVec ρ w)) (nonnegOrthant d) uHatStar) :
    let uStar : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i ↦ (if 0 ≤ w i then 1 else -1) * uHatStar i / ρ)
    (∀ i : Fin d, uStar i = (Real.sign (w i) / ρ) * uHatStar i) ∧
      IsMinOn (lpProxObj p ρ w) Set.univ uStar ∧ uStar = lpProx p ρ w := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  intro uStar
  have hsign : ∀ i : Fin d, uStar i = (Real.sign (w i) / ρ) * uHatStar i := fun i ↦
    (sign_div_mul_eq_ite_mul_div ρ w uHatStar i fun hw0 ↦
      isMinOn_lpProxNonnegObj_apply_eq_zero hp hu_mem hu_min
        (by simp [rescaledNonnegVec_apply, hw0])).symm
  have hmin : IsMinOn (lpProxObj p ρ w) Set.univ uStar := fun u _ ↦ by
    change lpProxObj p ρ w uStar ≤ lpProxObj p ρ w u
    have huStar_val : lpProxObj p ρ w uStar =
        (1 / ρ) * lpProxNonnegObj p (rescaledNonnegVec ρ w) uHatStar := by
      have hlp : lpNorm p uStar = (1 / ρ) * lpNorm p uHatStar := by
        have hscale : ρ • uStar =
            WithLp.toLp 2 (fun i ↦ (if 0 ≤ w i then (1 : ℝ) else -1) * uHatStar i) := by
          ext i; change ρ * ((if 0 ≤ w i then 1 else -1) * uHatStar i / ρ) = _
          field_simp [hρ.ne']
        have hnorm_eq : lpNorm p (ρ • uStar) = lpNorm p uHatStar := by
          rw [hscale, lpNorm_eq_sum hp0, lpNorm_eq_sum hp0]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          change |(if 0 ≤ w i then (1 : ℝ) else -1) * uHatStar i| ^ p = |uHatStar i| ^ p
          rw [abs_mul]; split_ifs <;> simp
        rw [lpNorm_smul hp, abs_of_pos hρ] at hnorm_eq; field_simp [hρ.ne']; linarith
      have hsq : ‖uStar - w‖ ^ 2 = (1 / ρ ^ 2) * ‖uHatStar - rescaledNonnegVec ρ w‖ ^ 2 := by
        rw [euclidean_norm_sub_sq_eq, euclidean_norm_sub_sq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ((if 0 ≤ w i then 1 else -1) * uHatStar i / ρ - w i) ^ 2 =
          1 / ρ ^ 2 * (uHatStar i - ρ * |w i|) ^ 2
        split_ifs with hw
        · rw [abs_of_nonneg hw]; field_simp [hρ.ne']
        · rw [abs_of_neg (not_le.mp hw)]; field_simp [hρ.ne']; ring
      rw [lpProxObj_apply, lpProxNonnegObj_apply, hlp, hsq]; field_simp [hρ.ne']
    let uHat := rescaledNonnegVec ρ u
    have hu_val :
        (1 / ρ) * lpProxNonnegObj p (rescaledNonnegVec ρ w) uHat ≤ lpProxObj p ρ w u := by
      have hlp : lpNorm p uHat = ρ * lpNorm p u := by
        rw [lpNorm_eq_sum hp0, lpNorm_eq_sum hp0]
        have hsum : ∑ i : Fin d, |uHat i| ^ p = ρ ^ p * ∑ i : Fin d, |u i| ^ p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have huHat_i : uHat i = ρ * |u i| := rescaledNonnegVec_apply ρ u i
          rw [huHat_i, abs_mul, abs_abs, abs_of_pos hρ, Real.mul_rpow hρ.le (abs_nonneg _)]
        rw [hsum, Real.mul_rpow (Real.rpow_nonneg hρ.le p)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
          ← Real.rpow_mul hρ.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
      have hsq : ‖uHat - rescaledNonnegVec ρ w‖ ^ 2 ≤ ρ ^ 2 * ‖u - w‖ ^ 2 := by
        rw [euclidean_norm_sub_sq_eq, euclidean_norm_sub_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        change (ρ * |u i| - ρ * |w i|) ^ 2 ≤ ρ ^ 2 * (u i - w i) ^ 2
        have hprod : u i * w i ≤ |u i| * |w i| := by rw [← abs_mul]; exact le_abs_self _
        have habs_sq : (|u i| - |w i|) ^ 2 ≤ (u i - w i) ^ 2 := by
          nlinarith [sq_abs (u i), sq_abs (w i), hprod]
        calc (ρ * |u i| - ρ * |w i|) ^ 2 = ρ ^ 2 * (|u i| - |w i|) ^ 2 := by ring
          _ ≤ ρ ^ 2 * (u i - w i) ^ 2 := mul_le_mul_of_nonneg_left habs_sq (sq_nonneg ρ)
      rw [lpProxNonnegObj_apply, lpProxObj_apply, hlp]
      have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (1 / ρ) * (1 / 2) by positivity)
      have hsimp : (1 / ρ) * (1 / 2) * (ρ ^ 2 * ‖u - w‖ ^ 2) = (ρ / 2) * ‖u - w‖ ^ 2 := by
        field_simp [hρ.ne']
      have h1 : (1 / ρ) * (ρ * lpNorm p u) = lpNorm p u := by field_simp [hρ.ne']
      linarith
    have hopt : lpProxNonnegObj p (rescaledNonnegVec ρ w) uHatStar ≤
        lpProxNonnegObj p (rescaledNonnegVec ρ w) uHat :=
      hu_min (rescaledNonnegVec_mem_nonnegOrthant hρ.le u)
    have hopt' := mul_le_mul_of_nonneg_left hopt (by positivity : 0 ≤ 1 / ρ)
    linarith
  exact ⟨hsign, hmin, (isMinOn_lpProxObj_iff hp hρ w uStar).mp hmin⟩

/-- Dual-norm zero-solution threshold (``): for $p > 1$, $q = p / (p - 1)$, and
$\hat{w} \in \mathbb{R}_+^d$, $0$ minimizes `lpProxNonnegObj p wHat` on `nonnegOrthant d` iff
$\|\hat{w}\|_q \le 1$. -/
theorem isMinOn_zero_lpProxNonnegObj_iff {p : ℝ} (hp : 1 < p) {d : ℕ}
    {wHat : EuclideanSpace ℝ (Fin d)} (hw : wHat ∈ nonnegOrthant d) :
    IsMinOn (lpProxNonnegObj p wHat) (nonnegOrthant d) 0 ↔ lpNorm (p / (p - 1)) wHat ≤ 1 := by
  let q := p / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := div_pos hp0 hp1
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hdiff : ∀ u : EuclideanSpace ℝ (Fin d),
      lpProxNonnegObj p wHat u - lpProxNonnegObj p wHat 0 =
        lpNorm p u - (∑ i : Fin d, u i * wHat i) + (1 / 2) * ‖u‖ ^ 2 := fun u ↦ by
    simp only [lpProxNonnegObj_apply, lpNorm_zero hp0, zero_sub, norm_neg, norm_sub_sq_real,
      euclidean_inner_eq_sum]; ring
  constructor
  · intro hmin; by_contra hgt; push Not at hgt
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (wHat i) ^ (q - 1))
    have hq1 : 0 < q - 1 := by
      have : q - 1 = 1 / (p - 1) := by dsimp only [q]; field_simp [hp1.ne']; ring
      rw [this]; positivity
    have hv_nn : ∀ i : Fin d, 0 ≤ v i := fun i ↦ Real.rpow_nonneg (hw i) (q - 1)
    have hvw_term : ∀ i : Fin d, v i * wHat i = |wHat i| ^ q := fun i ↦ by
      rw [abs_of_nonneg (hw i)]; change (wHat i) ^ (q - 1) * wHat i = (wHat i) ^ q
      rcases eq_or_lt_of_le (hw i) with h0 | hpos
      · rw [← h0, Real.zero_rpow hq1.ne', zero_mul, Real.zero_rpow hq0.ne']
      · rw [Real.rpow_sub_one hpos.ne' q, div_mul_cancel₀ _ hpos.ne']
    have hvp_term : ∀ i : Fin d, |v i| ^ p = |wHat i| ^ q := fun i ↦ by
      have hqp : (q - 1) * p = q := by dsimp only [q]; field_simp [hp1.ne']; ring
      rw [abs_of_nonneg (hv_nn i), abs_of_nonneg (hw i)]
      change ((wHat i) ^ (q - 1)) ^ p = (wHat i) ^ q; rw [← Real.rpow_mul (hw i), hqp]
    have hsum_q : ∑ i : Fin d, |wHat i| ^ q = (lpNorm q wHat) ^ q := by
      rw [lpNorm_eq_sum hq0, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) q), one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hinner_v : ∑ i : Fin d, v i * wHat i = (lpNorm q wHat) ^ q := by
      simp_rw [hvw_term, hsum_q]
    have hlp_v : lpNorm p v = (lpNorm q wHat) ^ (q / p) := by
      rw [lpNorm_eq_sum hp0]; simp_rw [hvp_term, hsum_q]
      rw [← Real.rpow_mul (lpNorm_nonneg hq0 wHat)]; ring_nf
    have hnorm_pos : 0 < lpNorm q wHat := zero_lt_one.trans hgt
    have hexp : q / p + 1 = q := by dsimp only [q]; field_simp [hp0.ne', hp1.ne']; ring
    have hprod_eq : lpNorm p v * lpNorm q wHat = ∑ i : Fin d, v i * wHat i := by
      calc lpNorm p v * lpNorm q wHat = (lpNorm q wHat) ^ (q / p) * lpNorm q wHat := by rw [hlp_v]
        _ = (lpNorm q wHat) ^ (q / p + 1) := (Real.rpow_add_one hnorm_pos.ne' (q / p)).symm
        _ = (lpNorm q wHat) ^ q := by rw [hexp]
        _ = ∑ i : Fin d, v i * wHat i := hinner_v.symm
    have hv_lp_pos : 0 < lpNorm p v := hlp_v ▸ Real.rpow_pos_of_pos hnorm_pos _
    let δ := (∑ i : Fin d, v i * wHat i) - lpNorm p v
    have hδ : 0 < δ := by dsimp only [δ]; rw [← hprod_eq]; nlinarith
    let t := δ / (‖v‖ ^ 2 + 1)
    have ht : 0 < t := by positivity
    have hstep : lpProxNonnegObj p wHat 0 ≤ lpProxNonnegObj p wHat (t • v) :=
      hmin fun i ↦ mul_nonneg ht.le (hv_nn i)
    have hd := hdiff (t • v)
    have hsum_tv : ∑ i : Fin d, (t • v) i * wHat i = t * ∑ i : Fin d, v i * wHat i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (t * v i) * wHat i = t * (v i * wHat i); ring
    rw [lpNorm_smul hp.le, abs_of_pos ht, hsum_tv, norm_smul, Real.norm_of_nonneg ht.le,
      mul_pow] at hd
    have h2 : t * ‖v‖ ^ 2 < δ := by
      dsimp only [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    have h1 : t * lpNorm p v - t * ∑ i : Fin d, v i * wHat i = -t * δ := by dsimp only [δ]; ring
    nlinarith [hstep, hd, h1, h2]
  · intro hle u _
    change lpProxNonnegObj p wHat 0 ≤ lpProxNonnegObj p wHat u
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ u wHat hpq
    rw [← lpNorm_eq_sum hp0, ← lpNorm_eq_sum hq0] at hholder
    have hbound : ∑ i : Fin d, u i * wHat i ≤ lpNorm p u :=
      calc ∑ i : Fin d, u i * wHat i ≤ lpNorm p u * lpNorm q wHat := hholder
        _ ≤ lpNorm p u * 1 := mul_le_mul_of_nonneg_left hle (lpNorm_nonneg hp0 u)
        _ = lpNorm p u := mul_one _
    nlinarith [sq_nonneg ‖u‖, hbound, hdiff u]

end Papers.arxiv_2106_10759
