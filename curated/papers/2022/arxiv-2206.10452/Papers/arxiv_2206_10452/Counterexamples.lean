module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Peter Richtárik, "Shifted
   Compression Framework: Generalizations and Improvements", arXiv:2206.10452 (v1),
   https://arxiv.org/abs/2206.10452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2206_10452.CompressedIterates
public import Papers.arxiv_2206_10452.DianaShift
public import Papers.arxiv_2206_10452.FixedAndOptimalShift
public import Papers.arxiv_2206_10452.RandDiana

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.Integration

/-!
# Joint Non-Vacuity Witnesses and Statement-Discrepancy Counterexamples

Concrete intended-domain witnesses (over `EuclideanSpace ℝ (Fin 2)` with `n = 2` workers,
heterogeneous quadratic objectives, and canonical `Optimization.randKApply`, `topKApply`,
and `rademacherCompressor` operators) jointly inhabiting every main theorem hypothesis bundle in
`Papers.arxiv_2206_10452`, alongside compiling counterexamples to the unamended printed
statements in `arXiv:2206.10452v1`.

## Main declarations

- **Quadratic test-problem builders on real Hilbert spaces**:
  `Papers.arxiv_2206_10452.quadObj`,
  `Papers.arxiv_2206_10452.gradient_quadObj`,
  `Papers.arxiv_2206_10452.convexOn_quadObj_of_nonneg`,
  `Papers.arxiv_2206_10452.isLSmooth_quadObj`,
  `Papers.arxiv_2206_10452.strongConvexOn_quadObj`.
- **Heterogeneous two-worker model and joint non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  `Papers.arxiv_2206_10452.hetWorkerVec`,
  `Papers.arxiv_2206_10452.hetWorkerObj`,
  `Papers.arxiv_2206_10452.witness_dcgdFixedShift_nonvacuous`,
  `Papers.arxiv_2206_10452.witness_dcgdStarShift_nonvacuous`,
  `Papers.arxiv_2206_10452.witness_dianaWeighted_nonvacuous`,
  `Papers.arxiv_2206_10452.witness_randDiana_nonvacuous`,
  `Papers.arxiv_2206_10452.witness_gdci_nonvacuous`,
  `Papers.arxiv_2206_10452.witness_vrGdci_nonvacuous`.
- **Compiling counterexamples for `README.md#formalization-notes`**:
  `Papers.arxiv_2206_10452.counterexample_thm3_printed_gamma_fails`,
  `Papers.arxiv_2206_10452.counterexample_thm3_printed_rate_fails`,
  `Papers.arxiv_2206_10452.counterexample_randDiana_complexity_printed_neq`,
  `Papers.arxiv_2206_10452.counterexample_thm5_gdci_unamended_fails`,
  `Papers.arxiv_2206_10452.counterexample_thm6_vrgdci_rhs_at_zero_fails`,
  `Papers.arxiv_2206_10452.counterexample_thm6_vrgdci_missing_local_convexity_fails`,
  `Papers.arxiv_2206_10452.counterexample_thm6_vrgdci_missing_gamma_lo_fails`.

## Source correspondence

Counterexamples verify every statement discrepancy documented in `README.md#formalization-notes`
against `arxiv.tex` (`arXiv:2206.10452v1`):
- `arxiv.tex:440-455` (Theorem 3 mixed weighted Lyapunov / unweighted step size and rate):
  `counterexample_thm3_printed_gamma_fails`, `counterexample_thm3_printed_rate_fails`.
- `arxiv.tex:493-497` (`Rand-DIANA` complexity identity omitting `6` and `2`):
  `counterexample_randDiana_complexity_printed_neq`.
- `arxiv.tex:552-567` (Theorem 5 `GDCI` missing lower bound $\mu^{-1} \le \gamma$):
  `counterexample_thm5_gdci_unamended_fails`.
- `arxiv.tex:1221-1236` (Theorem 6 `VR-GDCI` extraneous $\|x^0 - x^\star\|^2$ factor, missing
  local convexity/smoothness of $f_i$, and missing $\mu^{-1} \le \gamma$):
  `counterexample_thm6_vrgdci_rhs_at_zero_fails`,
  `counterexample_thm6_vrgdci_missing_local_convexity_fails`,
  `counterexample_thm6_vrgdci_missing_gamma_lo_fails`.

## Formalization Notes

See `README.md#formalization-notes` for full prose explanations referencing the formal
disproofs verified here.
-/

public section

open MeasureTheory ProbabilityTheory Optimization Set
open PaperLib.Optimization.FirstOrder (hasGradientAt_iff_hasFDerivAt_innerSL)
open scoped BigOperators ENNReal InnerProductSpace NNReal unitInterval

namespace Papers.arxiv_2206_10452

/-! ### Quadratic Worker Objectives on Real Hilbert Spaces -/

section QuadModel

/-- Standard quadratic + linear test objective $q_{a,c}(x) = \frac{a}{2}\|x\|^2 + \langle c,
x\rangle$ on any real inner product space, providing non-zero worker optima and genuine
heterogeneous curvature when combined across workers. -/
noncomputable def quadObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : ℝ) (c x : H) : ℝ :=
  a / 2 * ‖x‖ ^ 2 + ⟪c, x⟫_ℝ

theorem quadObj_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : ℝ) (c x : H) : quadObj a c x = a / 2 * ‖x‖ ^ 2 + ⟪c, x⟫_ℝ := by rfl

@[simp, grind =]
theorem quadObj_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : ℝ) (c x : H) : quadObj a c x = a / 2 * ‖x‖ ^ 2 + ⟪c, x⟫_ℝ := by rfl

private lemma hasFDerivAt_quadObj_aux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : ℝ) (c x : H) :
    HasFDerivAt (quadObj a c) (innerSL ℝ (a • x + c)) x := by
  have h1 : HasFDerivAt (fun y : H ↦ a / 2 * ‖y‖ ^ 2)
      ((a / 2) • (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (a / 2)
  have h2 : HasFDerivAt (fun y : H ↦ ⟪c, y⟫_ℝ) (innerSL ℝ c) x :=
    (innerSL ℝ c).hasFDerivAt
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul,
    inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Fréchet gradient of `quadObj a c` at $x$ is $a x + c$. -/
theorem gradient_quadObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (a : ℝ) (c x : H) :
    gradient (quadObj a c) x = a • x + c :=
  (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_quadObj_aux a c x)).gradient

private lemma quadObj_sub_tangent_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (a : ℝ) (c x y : H) :
    quadObj a c x - (quadObj a c y + ⟪gradient (quadObj a c) y, x - y⟫_ℝ) =
      a / 2 * ‖x - y‖ ^ 2 := by
  rw [gradient_quadObj, quadObj_apply, quadObj_apply]
  have hexp : ‖x‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, x - y⟫_ℝ + ‖x - y‖ ^ 2 := by
    have hsplit : x = y + (x - y) := by abel
    conv_lhs => rw [hsplit, norm_add_sq_real]
  have hlin : ⟪a • y + c, x - y⟫_ℝ = a * ⟪y, x - y⟫_ℝ + ⟪c, x - y⟫_ℝ := by
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hinner_c : ⟪c, x⟫_ℝ - ⟪c, y⟫_ℝ = ⟪c, x - y⟫_ℝ := by rw [inner_sub_right]
  rw [hlin, hexp]
  linarith

/-- For $a \ge 0$, `quadObj a c` is convex on `Set.univ`. -/
theorem convexOn_quadObj_of_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {a : ℝ} (ha : 0 ≤ a) (c : H) :
    ConvexOn ℝ univ (quadObj a c) := by
  have hdf : Differentiable ℝ (quadObj a c) := fun x ↦
    (hasFDerivAt_quadObj_aux a c x).differentiableAt
  rw [← strongConvexOn_zero, isStronglyConvex_iff_tangent_le hdf]
  intro x y
  have h := quadObj_sub_tangent_eq a c x y
  nlinarith [sq_nonneg ‖x - y‖]

/-- For $a \le L$ and $0 \le L$, `quadObj a c` is $L$-smooth (`IsLSmooth L`). -/
theorem isLSmooth_quadObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {a L : ℝ} (hL : 0 ≤ L) (haL : a ≤ L) (c : H) :
    IsLSmooth L (quadObj a c) := by
  rw [isLSmooth_iff]
  refine ⟨hL, fun x ↦ (hasFDerivAt_quadObj_aux a c x).differentiableAt, fun x y ↦ ?_⟩
  have h := quadObj_sub_tangent_eq a c x y
  nlinarith [sq_nonneg ‖x - y‖]

/-- For $\mu \le a$, `quadObj a c` is $\mu$-strongly convex (`StrongConvexOn Set.univ μ`). -/
theorem strongConvexOn_quadObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {a μ : ℝ} (hμa : μ ≤ a) (c : H) :
    StrongConvexOn univ μ (quadObj a c) := by
  have hdf : Differentiable ℝ (quadObj a c) := fun x ↦
    (hasFDerivAt_quadObj_aux a c x).differentiableAt
  rw [isStronglyConvex_iff_tangent_le hdf]
  intro x y
  have h := quadObj_sub_tangent_eq a c x y
  nlinarith [sq_nonneg ‖x - y‖]

private lemma finiteSumObj_quad_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a₁ a₂ : ℝ) (c₁ c₂ : H) (hc : c₁ + c₂ = 0) :
    let f : Fin 2 → H → ℝ := fun i ↦ if i = 0 then quadObj a₁ c₁ else quadObj a₂ c₂
    TauCeti.finiteSumObj f = quadObj ((a₁ + a₂) / 2) (0 : H) := by
  intro f
  ext x
  rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]
  simp only [f, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, quadObj_apply, inner_zero_left,
    add_zero]
  have hsum_c : ⟪c₁, x⟫_ℝ + ⟪c₂, x⟫_ℝ = 0 := by
    rw [← inner_add_left, hc, inner_zero_left]
  linarith

private lemma isMinOn_quadObj_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : ℝ} (ha : 0 ≤ a) : IsMinOn (quadObj a (0 : H)) univ 0 := by
  intro x _
  simp only [quadObj_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, inner_zero_left, add_zero]
  exact mul_nonneg (by linarith) (sq_nonneg _)

end QuadModel

/-! ### Joint Non-Vacuity Witnesses (`EuclideanSpace ℝ (Fin 2)`, `n = 2`) -/

section NonVacuity

private lemma maxParam_fin2 (v : Fin 2 → ℝ) (h01 : v 0 ≤ v 1) : maxParam v = v 1 := by
  refine le_antisymm (maxParam_le_iff.mpr fun i ↦ ?_) (le_maxParam v 1)
  fin_cases i
  · exact h01
  · exact le_rfl

private lemma minParam_const {n : ℕ} [NeZero n] (c : ℝ) : minParam (fun _ : Fin n ↦ c) = c :=
  le_antisymm (minParam_le (fun _ : Fin n ↦ c) 0) (le_minParam_iff.mpr fun _ ↦ le_rfl)

private lemma randK_unbiased_two :
    IsUnbiasedCompressor (randKApply (Fin 2) 1)
      (randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2))) 1 := by
  have h := isUnbiasedCompressor_randK (ι := Fin 2) (k := 1) le_rfl (by decide)
  have hcard : (Fintype.card (Fin 2) : ℝ) / ((1 : ℕ) : ℝ) - 1 = 1 := by
    rw [Fintype.card_fin]; norm_num
  rwa [hcard] at h

private lemma topK_contractive_two :
    IsContractiveCompressor (fun (_ : Unit) (u : EuclideanSpace ℝ (Fin 2)) ↦ topKApply (Fin 2) 1 u)
      (Measure.dirac ()) (1 / 2 : ℝ) := by
  have h := (isDetContractiveCompressor_topK (d := 2) (K := 1) le_rfl
    (by decide)).isContractiveCompressor (Measure.dirac ())
  have hratio : ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) := by norm_num
  rwa [hratio] at h

/-- Opposite non-zero linear tilt vectors $c_0 = (1, 0), c_1 = (-1, 0)$ for the heterogeneous
two-worker test objective `hetWorkerObj`. -/
noncomputable def hetWorkerVec (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![-1, 0]

private lemma hetWorkerVec_sum_zero : hetWorkerVec 0 + hetWorkerVec 1 = 0 := by
  ext j
  fin_cases j <;> simp [hetWorkerVec]

/-- Heterogeneous two-worker objective on `EuclideanSpace ℝ (Fin 2)`: $f_0(x) = \|x\|^2 + x_0$
($2$-smooth) and $f_1(x) = 2\|x\|^2 - x_0$ ($4$-smooth), averaging to
$f(x) = \frac{3}{2}\|x\|^2$ ($3$-smooth, $3$-strongly convex, unique minimizer $x^\star = 0$,
while $\nabla f_0(0) = (1, 0) \neq 0$). -/
noncomputable def hetWorkerObj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  if i = 0 then quadObj 2 (hetWorkerVec 0) else quadObj 4 (hetWorkerVec 1)

private lemma hetWorkerObj_convex (i : Fin 2) : ConvexOn ℝ univ (hetWorkerObj i) := by
  fin_cases i
  · exact convexOn_quadObj_of_nonneg (by norm_num) _
  · exact convexOn_quadObj_of_nonneg (by norm_num) _

private lemma hetWorkerObj_smooth (i : Fin 2) :
    IsLSmooth (if i = 0 then (2 : ℝ) else 4) (hetWorkerObj i) := by
  fin_cases i
  · exact isLSmooth_quadObj (by norm_num) le_rfl _
  · exact isLSmooth_quadObj (by norm_num) le_rfl _

private lemma hetWorkerObj_avg_eq :
    TauCeti.finiteSumObj hetWorkerObj = quadObj 3 (0 : EuclideanSpace ℝ (Fin 2)) := by
  have h := finiteSumObj_quad_eq 2 4 (hetWorkerVec 0) (hetWorkerVec 1) hetWorkerVec_sum_zero
  rw [show ((2 : ℝ) + 4) / 2 = 3 by norm_num] at h
  exact h

private lemma hetWorkerObj_avg_smooth : IsLSmooth 3 (TauCeti.finiteSumObj hetWorkerObj) := by
  rw [hetWorkerObj_avg_eq]
  exact isLSmooth_quadObj (by norm_num) le_rfl _

private lemma hetWorkerObj_avg_sc : StrongConvexOn univ 3 (TauCeti.finiteSumObj hetWorkerObj) := by
  rw [hetWorkerObj_avg_eq]
  exact strongConvexOn_quadObj le_rfl _

private lemma hetWorkerObj_min : IsMinOn (TauCeti.finiteSumObj hetWorkerObj) univ 0 := by
  rw [hetWorkerObj_avg_eq]
  exact isMinOn_quadObj_zero (by norm_num)

private lemma maxParam_two_four_eq :
    maxParam (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 4) = 4 :=
  maxParam_fin2 _ (by norm_num)

private lemma maxParam_two_four_div_eq :
    maxParam (fun i : Fin 2 ↦ (if i = 0 then (2 : ℝ) else 4) * (1 : ℝ) / ((2 : ℕ) : ℝ)) = 2 :=
  (maxParam_fin2 _ (by norm_num)).trans (by norm_num)

/-- Joint non-vacuity of Theorem 1 (`dcgdFixedShift_convergence`) on `EuclideanSpace ℝ (Fin 2)`
with `n = 2` heterogeneous workers ($L_1 = 2$, $L_2 = 4$, $L = \mu = 3$, $\nabla f_0(0) \neq 0$)
and `Rand-1` sparsifiers ($\omega_i = 1$). -/
theorem witness_dcgdFixedShift_nonvacuous (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (∀ m : ℕ, Integrable
        (fun ω' ↦ ‖dcgdFixedTraj (fun _ : Fin 2 ↦ randKApply (Fin 2) 1)
          hetWorkerObj (1 / 7 : ℝ) (fun _ ↦ 0) x₀ m ω' - 0‖ ^ 2)
        (Measure.infinitePi fun _ ↦ Measure.pi fun _ : Fin 2 ↦
          randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2)))) ∧
      ∫ ω', ‖dcgdFixedTraj (fun _ : Fin 2 ↦ randKApply (Fin 2) 1)
          hetWorkerObj (1 / 7 : ℝ) (fun _ ↦ 0) x₀ k ω' - 0‖ ^ 2
          ∂(Measure.infinitePi fun _ ↦ Measure.pi fun _ : Fin 2 ↦
            randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2))) ≤
        (1 - (1 / 7 : ℝ) * 3) ^ k * ‖x₀ - 0‖ ^ 2 +
          (2 * (1 / 7 : ℝ) / 3) * (((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2,
            ((1 : ℝ) / ((2 : ℕ) : ℝ)) * ‖gradient (hetWorkerObj i) 0 - 0‖ ^ 2) := by
  have hγ : (1 / 7 : ℝ) ≤
      (3 + 2 * maxParam (fun i : Fin 2 ↦
        (if i = 0 then (2 : ℝ) else 4) * (1 : ℝ) / ((2 : ℕ) : ℝ)))⁻¹ := by
    rw [maxParam_two_four_div_eq]; norm_num
  exact dcgdFixedShift_convergence
    (Ξ := fun _ : Fin 2 ↦ Finset (Fin 2))
    (μP := fun _ : Fin 2 ↦ randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2)))
    (Q := fun _ ↦ randKApply (Fin 2) 1)
    (L := fun i ↦ if i = 0 then 2 else 4)
    (fun _ ↦ (stronglyMeasurable_uncurry_randKApply (Fin 2) 1).measurable)
    (fun _ ↦ randK_unbiased_two)
    hetWorkerObj_convex hetWorkerObj_smooth hetWorkerObj_avg_smooth hetWorkerObj_avg_sc
    hetWorkerObj_min (by norm_num) (by norm_num) hγ (fun _ ↦ 0) x₀ k

/-- Joint non-vacuity of Theorem 2 (`dcgdStarShift_convergence`) on `EuclideanSpace ℝ (Fin 2)`
with `n = 2` heterogeneous workers, `Rand-1` unbiased compressors, and `Top-1` contractive
shift compressors ($\delta_i = 1/2$). -/
theorem witness_dcgdStarShift_nonvacuous (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (∀ m : ℕ, Integrable
        (fun ω' ↦ ‖dcgdStarTraj (fun _ : Fin 2 ↦ randKApply (Fin 2) 1)
          (fun _ (_ : Unit) u ↦ topKApply (Fin 2) 1 u) hetWorkerObj (1 / 4 : ℝ) 0 x₀ m ω' -
            0‖ ^ 2)
        (Measure.infinitePi fun _ ↦ (Measure.pi fun _ : Fin 2 ↦ Measure.dirac ()).prod
          (Measure.pi fun _ : Fin 2 ↦
            randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2))))) ∧
      ∫ ω', ‖dcgdStarTraj (fun _ : Fin 2 ↦ randKApply (Fin 2) 1)
          (fun _ (_ : Unit) u ↦ topKApply (Fin 2) 1 u) hetWorkerObj (1 / 4 : ℝ) 0 x₀ k ω' -
            0‖ ^ 2
          ∂(Measure.infinitePi fun _ ↦ (Measure.pi fun _ : Fin 2 ↦ Measure.dirac ()).prod
            (Measure.pi fun _ : Fin 2 ↦
              randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2)))) ≤
        (1 - (1 / 4 : ℝ) * 3) ^ k * ‖x₀ - 0‖ ^ 2 := by
  have hmax : maxParam (fun i : Fin 2 ↦
      (if i = 0 then (2 : ℝ) else 4) * (1 : ℝ) * (1 - (1 / 2 : ℝ)) / ((2 : ℕ) : ℝ)) = 1 :=
    (maxParam_fin2 _ (by norm_num)).trans (by norm_num)
  have hγ : (1 / 4 : ℝ) ≤ (3 + maxParam (fun i : Fin 2 ↦
      (if i = 0 then (2 : ℝ) else 4) * (1 : ℝ) * (1 - (1 / 2 : ℝ)) / ((2 : ℕ) : ℝ)))⁻¹ := by
    rw [hmax]; norm_num
  exact dcgdStarShift_convergence
    (ΞC := fun _ : Fin 2 ↦ Unit) (ΞQ := fun _ : Fin 2 ↦ Finset (Fin 2))
    (νC := fun _ ↦ Measure.dirac ())
    (νQ := fun _ ↦ randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2)))
    (C := fun _ (_ : Unit) u ↦ topKApply (Fin 2) 1 u)
    (Q := fun _ ↦ randKApply (Fin 2) 1)
    (δ := fun _ ↦ 1 / 2) (ω := fun _ ↦ 1) (L := fun i ↦ if i = 0 then 2 else 4)
    (fun _ ↦ (measurable_topKApply (Fin 2) 1).comp measurable_snd)
    (fun _ ↦ (stronglyMeasurable_uncurry_randKApply (Fin 2) 1).measurable)
    (fun _ ↦ topK_contractive_two) (fun _ ↦ randK_unbiased_two)
    hetWorkerObj_convex hetWorkerObj_smooth hetWorkerObj_avg_smooth hetWorkerObj_avg_sc
    hetWorkerObj_min (by norm_num) hγ x₀ k

/-- Joint non-vacuity of Theorem 3 weighted form (`dianaWeighted_convergence`) on
`EuclideanSpace ℝ (Fin 2)` with `n = 2` heterogeneous workers, `Rand-1` gradient compressors,
and `Top-1` contractive shift compressors. -/
theorem witness_dianaWeighted_nonvacuous
    (s₀ : EuclideanSpace ℝ (Fin 2) × (Fin 2 → EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    (∀ m : ℕ, Integrable
        (fun ω' ↦ dianaWeightedLyapunov (fun _ ↦ 1) hetWorkerObj 0 2 (1 / 14 : ℝ)
          (dianaTraj (fun _ : Fin 2 ↦ randKApply (Fin 2) 1)
            (fun _ (_ : Unit) u ↦ topKApply (Fin 2) 1 u) hetWorkerObj (1 / 14 : ℝ) (2 / 3 : ℝ)
            s₀ m ω'))
        (Measure.infinitePi fun _ ↦ Measure.pi fun _ : Fin 2 ↦
          (Measure.dirac ()).prod
            (randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2))))) ∧
      ∫ ω', dianaWeightedLyapunov (fun _ ↦ 1) hetWorkerObj 0 2 (1 / 14 : ℝ)
          (dianaTraj (fun _ : Fin 2 ↦ randKApply (Fin 2) 1)
            (fun _ (_ : Unit) u ↦ topKApply (Fin 2) 1 u) hetWorkerObj (1 / 14 : ℝ) (2 / 3 : ℝ)
            s₀ k ω')
          ∂(Measure.infinitePi fun _ ↦ Measure.pi fun _ : Fin 2 ↦
            (Measure.dirac ()).prod
              (randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2)))) ≤
        (max (1 - (1 / 14 : ℝ) * 3) (1 - (2 / 3 : ℝ) + 2 / (((2 : ℕ) : ℝ) * 2))) ^ k *
          dianaWeightedLyapunov (fun _ ↦ 1) hetWorkerObj 0 2 (1 / 14 : ℝ) s₀ := by
  have hmax1 : maxParam (fun i : Fin 2 ↦ (1 : ℝ) * (if i = 0 then (2 : ℝ) else 4)) = 4 := by
    refine le_antisymm (maxParam_le_iff.mpr fun i ↦ ?_)
      (le_trans (by norm_num)
        (le_maxParam (fun i : Fin 2 ↦ (1 : ℝ) * (if i = 0 then (2 : ℝ) else 4)) 1))
    fin_cases i <;> norm_num
  have hmax2 : maxParam (fun i : Fin 2 ↦ (if i = 0 then (2 : ℝ) else 4) * (1 : ℝ)) = 4 := by
    refine le_antisymm (maxParam_le_iff.mpr fun i ↦ ?_)
      (le_trans (by norm_num)
        (le_maxParam (fun i : Fin 2 ↦ (if i = 0 then (2 : ℝ) else 4) * (1 : ℝ)) 1))
    fin_cases i <;> norm_num
  have hγ : (1 / 14 : ℝ) ≤ (2 / ((2 : ℕ) : ℝ) * maxParam (fun i : Fin 2 ↦
      (1 : ℝ) * (if i = 0 then (2 : ℝ) else 4)) +
      maxParam (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 4) +
      (2 / 3 : ℝ) * 2 * maxParam (fun i : Fin 2 ↦ (if i = 0 then (2 : ℝ) else 4) * (1 : ℝ)))⁻¹ := by
    rw [hmax1, hmax2, maxParam_two_four_eq]
    norm_num
  exact dianaWeighted_convergence
    (ΞC := fun _ : Fin 2 ↦ Unit) (ΞQ := fun _ : Fin 2 ↦ Finset (Fin 2))
    (νC := fun _ ↦ Measure.dirac ())
    (νQ := fun _ ↦ randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2)))
    (C := fun _ (_ : Unit) u ↦ topKApply (Fin 2) 1 u)
    (Q := fun _ ↦ randKApply (Fin 2) 1)
    (δ := fun _ ↦ 1 / 2) (ω := fun _ ↦ 1) (L := fun i ↦ if i = 0 then 2 else 4)
    (μ := 3) (α := 2 / 3) (γ := 1 / 14) (M := 2)
    (fun _ ↦ topK_contractive_two) (fun _ ↦ randK_unbiased_two)
    (fun _ ↦ (measurable_topKApply (Fin 2) 1).comp measurable_snd)
    (fun _ ↦ (stronglyMeasurable_uncurry_randKApply (Fin 2) 1).measurable)
    hetWorkerObj_convex hetWorkerObj_smooth hetWorkerObj_avg_sc hetWorkerObj_min
    (by norm_num) (fun _ ↦ by norm_num) (by norm_num) (by norm_num) hγ s₀ k

/-- Joint non-vacuity of Theorem 4 (`randDiana_convergence`) on `EuclideanSpace ℝ (Fin 2)` with
`n = 2` heterogeneous workers, `Rand-1` compressors, and reference probability $p_i = 1/2$. -/
theorem witness_randDiana_nonvacuous (x₀ : EuclideanSpace ℝ (Fin 2))
    (w₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (∀ m : ℕ, Integrable
        (fun ω' ↦ randDianaLyapunov hetWorkerObj 4 (1 / 16 : ℝ) 0
          (randDianaTraj (fun _ : Fin 2 ↦ randKApply (Fin 2) 1) hetWorkerObj (1 / 16 : ℝ)
            (x₀, w₀) m ω'))
        (randDianaTrajMeasure (fun _ : Fin 2 ↦ ⟨(1 / 2 : ℝ), by norm_num⟩)
          fun _ ↦ randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2)))) ∧
      ∫ ω', randDianaLyapunov hetWorkerObj 4 (1 / 16 : ℝ) 0
          (randDianaTraj (fun _ : Fin 2 ↦ randKApply (Fin 2) 1) hetWorkerObj (1 / 16 : ℝ)
            (x₀, w₀) k ω')
          ∂(randDianaTrajMeasure (fun _ : Fin 2 ↦ ⟨(1 / 2 : ℝ), by norm_num⟩)
            fun _ ↦ randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2))) ≤
        (max (1 - (1 / 16 : ℝ) * 3)
          (1 - minParam (fun _ : Fin 2 ↦ ((⟨(1 / 2 : ℝ), by norm_num⟩ : I) : ℝ)) +
            2 * 1 / (((2 : ℕ) : ℝ) * 4))) ^ k *
          randDianaLyapunov hetWorkerObj 4 (1 / 16 : ℝ) 0 (x₀, w₀) := by
  let p : Fin 2 → I := fun _ ↦ ⟨(1 / 2 : ℝ), by norm_num⟩
  have hp_min : minParam (fun i : Fin 2 ↦ (p i : ℝ)) = 1 / 2 := minParam_const (1 / 2 : ℝ)
  have hmax_pL : maxParam (fun i : Fin 2 ↦ (p i : ℝ) * (if i = 0 then (2 : ℝ) else 4)) = 2 :=
    (maxParam_fin2 _ (by norm_num [p])).trans (by norm_num [p])
  have hγ : (1 / 16 : ℝ) ≤
      ((1 + 2 * (1 : ℝ) / ((2 : ℕ) : ℝ)) *
          maxParam (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 4) +
        4 * maxParam (fun i : Fin 2 ↦ (p i : ℝ) * (if i = 0 then (2 : ℝ) else 4)))⁻¹ := by
    rw [maxParam_two_four_eq, hmax_pL]; norm_num
  exact randDiana_convergence
    (Ξ := fun _ : Fin 2 ↦ Finset (Fin 2))
    (μP := fun _ ↦ randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2)))
    (Q := fun _ ↦ randKApply (Fin 2) 1) (ω := 1) (L := fun i ↦ if i = 0 then 2 else 4)
    (μ := 3) (γ := 1 / 16) (M := 4)
    (fun _ ↦ (stronglyMeasurable_uncurry_randKApply (Fin 2) 1).measurable)
    (fun _ ↦ randK_unbiased_two)
    hetWorkerObj_convex hetWorkerObj_smooth hetWorkerObj_avg_sc hetWorkerObj_min
    (p := p) (fun _ ↦ by norm_num [p]) (by rw [hp_min]; norm_num) (by norm_num) hγ x₀ w₀ k

/-- Joint non-vacuity of Theorem 5 repaired (`gdci_convergence`) on `EuclideanSpace ℝ (Fin 2)`
with `n = 2` heterogeneous workers, `Rand-1` compressors, $\eta = 3/4$, and $\gamma = 1/3$. -/
theorem witness_gdci_nonvacuous (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (∀ m : ℕ, Integrable
        (fun ω' ↦ ‖gdciTraj (fun _ : Fin 2 ↦ randKApply (Fin 2) 1)
          hetWorkerObj (3 / 4 : ℝ) (1 / 3 : ℝ) x₀ m ω' - 0‖ ^ 2)
        (Measure.infinitePi fun _ ↦ Measure.pi fun _ : Fin 2 ↦
          randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2)))) ∧
      ∫ ω', ‖gdciTraj (fun _ : Fin 2 ↦ randKApply (Fin 2) 1)
          hetWorkerObj (3 / 4 : ℝ) (1 / 3 : ℝ) x₀ k ω' - 0‖ ^ 2
          ∂(Measure.infinitePi fun _ ↦ Measure.pi fun _ : Fin 2 ↦
            randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2))) ≤
        (1 - (3 / 4 : ℝ)) ^ k * ‖x₀ - 0‖ ^ 2 +
          (3 / 4 : ℝ) * (2 * 1 / ((2 : ℕ) : ℝ)) *
            (((2 : ℕ) : ℝ)⁻¹ *
              ∑ i : Fin 2, ‖0 - (1 / 3 : ℝ) • gradient (hetWorkerObj i) 0‖ ^ 2) := by
  have hη : (3 / 4 : ℝ) ≤ (3 / 3 + 2 * 1 / ((2 : ℕ) : ℝ) *
      (maxParam (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 4) / 3 - 1))⁻¹ := by
    rw [maxParam_two_four_eq]; norm_num
  have hγ_hi : (1 / 3 : ℝ) ≤ (1 + 2 * (3 / 4 : ℝ) * 1 / ((2 : ℕ) : ℝ)) /
      ((3 / 4 : ℝ) * (3 + 2 * maxParam (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 4) * 1 /
        ((2 : ℕ) : ℝ))) := by
    rw [maxParam_two_four_eq]; norm_num
  exact gdci_convergence
    (Ξ := fun _ : Fin 2 ↦ Finset (Fin 2))
    (μP := fun _ ↦ randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2)))
    (Q := fun _ ↦ randKApply (Fin 2) 1) (ω := 1) (L := fun i ↦ if i = 0 then 2 else 4)
    (Lf := 3) (μ := 3) (η := 3 / 4) (γ := 1 / 3)
    (fun _ ↦ randK_unbiased_two)
    (fun _ ↦ stronglyMeasurable_uncurry_randKApply (Fin 2) 1)
    hetWorkerObj_convex hetWorkerObj_smooth hetWorkerObj_avg_smooth hetWorkerObj_avg_sc
    (by norm_num) hetWorkerObj_min (by norm_num) hη (by norm_num) hγ_hi x₀ k

/-- Joint non-vacuity of Theorem 6 repaired (`vrGdci_convergence`) on `EuclideanSpace ℝ (Fin 2)`
with `n = 2` heterogeneous workers, `Rand-1` compressors, $\alpha = 1/2$, $\eta = 1/2$, and
$\gamma = 1/3$. -/
theorem witness_vrGdci_nonvacuous (x₀ : EuclideanSpace ℝ (Fin 2))
    (h₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (∀ m : ℕ, Integrable
        (fun ω' ↦ vrGdciLyapunov hetWorkerObj 1 (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 3 : ℝ) 0
          (vrGdciTraj (fun _ : Fin 2 ↦ randKApply (Fin 2) 1) hetWorkerObj
            (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 3 : ℝ) (x₀, h₀) m ω'))
        (Measure.infinitePi fun _ ↦ Measure.pi fun _ : Fin 2 ↦
          randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2)))) ∧
      ∫ ω', vrGdciLyapunov hetWorkerObj 1 (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 3 : ℝ) 0
          (vrGdciTraj (fun _ : Fin 2 ↦ randKApply (Fin 2) 1) hetWorkerObj
            (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 3 : ℝ) (x₀, h₀) k ω')
          ∂(Measure.infinitePi fun _ ↦ Measure.pi fun _ : Fin 2 ↦
            randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2))) ≤
        (1 - min ((1 / 2 : ℝ) / 2) (1 / 2 : ℝ)) ^ k *
          vrGdciLyapunov hetWorkerObj 1 (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 3 : ℝ) 0 (x₀, h₀) := by
  have hη : (1 / 2 : ℝ) ≤ (3 / 3 + 6 * 1 / ((2 : ℕ) : ℝ) *
      (maxParam (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 4) / 3 - 1))⁻¹ := by
    rw [maxParam_two_four_eq]; norm_num
  have hγ_hi : (1 / 3 : ℝ) ≤ (1 + 6 * 1 * (1 / 2 : ℝ) / ((2 : ℕ) : ℝ)) /
      ((1 / 2 : ℝ) * (3 + 6 * maxParam (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 4) * 1 /
        ((2 : ℕ) : ℝ))) := by
    rw [maxParam_two_four_eq]; norm_num
  exact vrGdci_convergence
    (Ξ := fun _ : Fin 2 ↦ Finset (Fin 2))
    (μP := fun _ ↦ randKMeasure (Fin 2) (by decide : 1 ≤ Fintype.card (Fin 2)))
    (Q := fun _ ↦ randKApply (Fin 2) 1) (ω := 1) (L := fun i ↦ if i = 0 then 2 else 4)
    (Lf := 3) (μ := 3) (α := 1 / 2) (η := 1 / 2) (γ := 1 / 3)
    (fun _ ↦ randK_unbiased_two)
    (fun _ ↦ stronglyMeasurable_uncurry_randKApply (Fin 2) 1)
    hetWorkerObj_convex hetWorkerObj_smooth hetWorkerObj_avg_smooth hetWorkerObj_avg_sc
    (by norm_num) hetWorkerObj_min (by norm_num) (by norm_num) (by norm_num) hη (by norm_num)
    hγ_hi x₀ h₀ k

end NonVacuity

/-! ### Formal Counterexamples to Unamended Printed Claims (`README.md#formalization-notes`) -/

section Counterexamples

private noncomputable def bernoulliBoolMeasure (p : ℝ) : Measure Bool :=
  (ENNReal.ofReal p) • Measure.dirac true + (ENNReal.ofReal (1 - p)) • Measure.dirac false

private lemma isProbabilityMeasure_bernoulliBoolMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := by
  constructor
  simp only [bernoulliBoolMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

private lemma integral_bernoulliBoolMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : Bool → E) :
    ∫ b, g b ∂(bernoulliBoolMeasure p) = p • g true + (1 - p) • g false := by
  have ht : Integrable g ((ENNReal.ofReal p) • Measure.dirac true) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_lt_top.ne
  have hf : Integrable g ((ENNReal.ofReal (1 - p)) • Measure.dirac false) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_lt_top.ne
  rw [bernoulliBoolMeasure, integral_add_measure ht hf, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private lemma integral_infinitePi_eval_zero {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (φ : Ξ → ℝ)
    (hφ : AEStronglyMeasurable φ ν) :
    ∫ ω' : ℕ → Ξ, φ (ω' 0) ∂(Measure.infinitePi fun _ : ℕ ↦ ν) = ∫ z : Ξ, φ z ∂ν := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0
  have h1 : ∫ ω' : ℕ → Ξ, φ (Function.eval 0 ω') ∂(Measure.infinitePi fun _ : ℕ ↦ ν) =
      ∫ z : Ξ, φ z ∂((Measure.infinitePi fun _ : ℕ ↦ ν).map (Function.eval 0)) :=
    (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hφ)).symm
  rw [hmp.map_eq] at h1
  exact h1

private lemma pi_one_integral {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    (φ : (Fin 1 → Ξ) → ℝ) :
    ∫ ξ : Fin 1 → Ξ, φ ξ ∂(Measure.pi fun _ ↦ μ) = ∫ z : Ξ, φ (fun _ ↦ z) ∂μ := by
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Ξ).symm μ
      (Measure.pi fun _ : Fin 1 ↦ μ) :=
    (measurePreserving_funUnique μ (Fin 1)).symm
  rw [← hmp.integral_comp' φ]
  rfl

private lemma one_worker_quad_obj (x : ℝ) :
    TauCeti.finiteSumObj (fun _ : Fin 1 ↦ quadObj 1 (0 : ℝ)) x = quadObj 1 (0 : ℝ) x := by
  rw [TauCeti.finiteSumObj_def, Fin.sum_univ_one]
  simp

private lemma one_worker_convex :
    ∀ _ : Fin 1, ConvexOn ℝ univ (quadObj 1 (0 : ℝ)) :=
  fun _ ↦ convexOn_quadObj_of_nonneg zero_le_one 0

private lemma one_worker_smooth :
    ∀ _ : Fin 1, IsLSmooth 1 (quadObj 1 (0 : ℝ)) :=
  fun _ ↦ isLSmooth_quadObj zero_le_one le_rfl 0

private lemma one_worker_sc :
    StrongConvexOn univ 1 (TauCeti.finiteSumObj (fun _ : Fin 1 ↦ quadObj 1 (0 : ℝ))) := by
  have heq : TauCeti.finiteSumObj (fun _ : Fin 1 ↦ quadObj 1 (0 : ℝ)) = quadObj 1 (0 : ℝ) :=
    funext one_worker_quad_obj
  rw [heq]; exact strongConvexOn_quadObj le_rfl 0

private lemma one_worker_min :
    IsMinOn (TauCeti.finiteSumObj (fun _ : Fin 1 ↦ quadObj 1 (0 : ℝ))) univ (0 : ℝ) := by
  have heq : TauCeti.finiteSumObj (fun _ : Fin 1 ↦ quadObj 1 (0 : ℝ)) = quadObj 1 (0 : ℝ) :=
    funext one_worker_quad_obj
  rw [heq]; exact isMinOn_quadObj_zero zero_le_one

private lemma one_worker_avg_smooth :
    IsLSmooth 1 (TauCeti.finiteSumObj (fun _ : Fin 1 ↦ quadObj 1 (0 : ℝ))) := by
  have heq : TauCeti.finiteSumObj (fun _ : Fin 1 ↦ quadObj 1 (0 : ℝ)) = quadObj 1 (0 : ℝ) :=
    funext one_worker_quad_obj
  rw [heq]; exact isLSmooth_quadObj zero_le_one le_rfl 0

private lemma one_worker_maxParam : maxParam (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 :=
  le_antisymm (maxParam_le_iff.mpr fun _ ↦ le_rfl) (le_maxParam (fun _ : Fin 1 ↦ (1 : ℝ)) 0)

private lemma isUnbiased_bool_scale {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsUnbiasedCompressor (fun (b : Bool) (u : ℝ) ↦ if b then p⁻¹ * u else 0)
      (bernoulliBoolMeasure p) (p⁻¹ - 1) := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0.le hp1
  rw [isUnbiasedCompressor_iff]
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · refine MemLp.of_bound (StronglyMeasurable.of_discrete.aestronglyMeasurable) (p⁻¹ * |u|)
      (Filter.Eventually.of_forall fun b ↦ ?_)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hp0.le) (abs_nonneg u)
    · simp [abs_of_pos hp0]
  · change ∫ b, (if b then p⁻¹ * u else 0) ∂(bernoulliBoolMeasure p) = u
    rw [integral_bernoulliBoolMeasure hp0.le hp1]
    simp only [ite_true, Bool.false_eq_true, ite_false, smul_eq_mul, mul_zero, add_zero]
    rw [← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul]
  · change ∫ b, ‖(if b then p⁻¹ * u else 0) - u‖ ^ 2 ∂(bernoulliBoolMeasure p) ≤
      (p⁻¹ - 1) * ‖u‖ ^ 2
    rw [integral_bernoulliBoolMeasure hp0.le hp1]
    simp only [ite_true, Bool.false_eq_true, ite_false, zero_sub, norm_neg, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    have halg : p * (p⁻¹ * u - u) ^ 2 + (1 - p) * u ^ 2 = (p⁻¹ - 1) * u ^ 2 := by
      field_simp [hp0.ne']; ring
    linarith

private lemma two_worker_quad_obj (x : ℝ) :
    TauCeti.finiteSumObj
        (fun i : Fin 2 ↦ if i = 0 then quadObj (-2) (0 : ℝ) else quadObj 4 (0 : ℝ)) x =
      quadObj 1 (0 : ℝ) x := by
  rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]
  simp [quadObj_apply]
  ring

/-- **Erratum Counterexample 1a (`arxiv.tex:443-454`, Theorem 3)**: under the weighted Lyapunov
function $V^k = \|x^k - x^\star\|^2 + M\gamma^2 \frac{1}{n}\sum_i \omega_i \|h_i^k - \nabla
f_i(x^\star)\|^2$ and $M > \frac{2}{n\alpha}$, the printed step-size bound
$\gamma \le \big(\frac{2}{n}\max_i(\omega_i L_i) + (1 + \alpha M) L_{\max}\big)^{-1}$ does NOT
imply $\mathbb{E}[V^1] \le \max\{1 - \gamma\mu, 1 - \alpha + \frac{2\omega}{nM}\} V^0$
(witness: $n = 1$, $\omega = 3$, $\alpha = 1/4$, $M = 40$, $\gamma = 1/17$, $x^0 = 1$, $h^0 = 0$,
where $V^0 = 1$ and $\mathbb{E}[V^1] = 1 > \frac{16}{17} V^0$). -/
theorem counterexample_thm3_printed_gamma_fails :
    ∃ (μP : ∀ _ : Fin 1, Measure Bool) (Q : ∀ _ : Fin 1, Bool → ℝ → ℝ)
      (C : ∀ _ : Fin 1, Unit → ℝ → ℝ) (f : Fin 1 → ℝ → ℝ)
      (ω α M γ : ℝ) (s₀ : ℝ × (Fin 1 → ℝ)),
      (∀ i, IsProbabilityMeasure (μP i)) ∧
      (∀ i, IsUnbiasedCompressor (Q i) (μP i) ω) ∧
      (∀ i, IsContractiveCompressor (C i) (Measure.dirac ()) 0) ∧
      (∀ i, Measurable (Function.uncurry (Q i))) ∧
      (∀ i, Measurable (Function.uncurry (C i))) ∧
      (∀ i, ConvexOn ℝ univ (f i)) ∧ (∀ i, IsLSmooth 1 (f i)) ∧
      StrongConvexOn univ 1 (TauCeti.finiteSumObj f) ∧
      IsMinOn (TauCeti.finiteSumObj f) univ 0 ∧
      0 < α ∧ α ≤ (1 + ω * (1 - 0))⁻¹ ∧ 2 / ((1 : ℝ) * α) < M ∧ 0 < γ ∧
      γ ≤ (2 / (1 : ℝ) * (ω * 1) + (1 + α * M) * 1)⁻¹ ∧
      max (1 - γ * 1) (1 - α + 2 * ω / ((1 : ℝ) * M)) *
          dianaWeightedLyapunov (fun _ ↦ ω) f 0 M γ s₀ <
        ∫ ω', dianaWeightedLyapunov (fun _ ↦ ω) f 0 M γ
            (dianaTraj Q C f γ α s₀ 1 ω')
          ∂(Measure.infinitePi fun _ ↦ Measure.pi fun i ↦ (Measure.dirac ()).prod (μP i)) := by
  let μ₀ : Measure Bool := bernoulliBoolMeasure (1 / 4)
  have hprob : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_bernoulliBoolMeasure (by norm_num) (by norm_num)
  let Q₀ : Bool → ℝ → ℝ := fun b u ↦ if b then (1 / 4 : ℝ)⁻¹ * u else 0
  have hQ₀ : IsUnbiasedCompressor Q₀ μ₀ 3 := by
    have h := isUnbiased_bool_scale (p := 1 / 4) (by norm_num) (by norm_num)
    rwa [show (1 / 4 : ℝ)⁻¹ - 1 = 3 by norm_num] at h
  refine ⟨fun _ ↦ μ₀, fun _ ↦ Q₀, fun _ _ _ ↦ 0, fun _ x ↦ quadObj 1 0 x,
    3, 1 / 4, 40, 1 / 17, (1, fun _ ↦ 0),
    fun _ ↦ hprob, fun _ ↦ hQ₀,
    fun _ ↦ isDetContractiveCompressor_zero.isContractiveCompressor _,
    fun _ ↦ Measurable.ite (measurable_fst (measurableSet_singleton true))
      (measurable_const.mul measurable_snd) measurable_const,
    fun _ ↦ measurable_const,
    one_worker_convex, one_worker_smooth, one_worker_sc, one_worker_min,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  let P_step : Measure (Fin 1 → Unit × Bool) :=
    Measure.pi fun _ : Fin 1 ↦ (Measure.dirac ()).prod μ₀
  let φ : (Fin 1 → Unit × Bool) → ℝ := fun ξ ↦
    dianaWeightedLyapunov (fun _ ↦ (3 : ℝ)) (fun _ ↦ quadObj 1 0) 0 40 (1 / 17)
      (dianaStep (fun _ ↦ Q₀) (fun _ _ _ ↦ 0)
        (fun _ ↦ quadObj 1 0) (1 / 17) (1 / 4) (1, fun _ ↦ 0) ξ)
  have hev : ∀ ω' : ℕ → Fin 1 → Unit × Bool,
      dianaWeightedLyapunov (fun _ ↦ (3 : ℝ)) (fun _ ↦ quadObj 1 0) 0 40 (1 / 17)
          (dianaTraj (fun _ ↦ Q₀) (fun _ _ _ ↦ 0)
            (fun _ ↦ quadObj 1 0) (1 / 17) (1 / 4) (1, fun _ ↦ 0) 1 ω') =
        φ (ω' 0) :=
    fun ω' ↦ by simp only [φ, dianaTraj_apply, iidTraj_succ, iidTraj_zero]
  simp_rw [hev]
  rw [integral_infinitePi_eval_zero P_step φ StronglyMeasurable.of_discrete.aestronglyMeasurable]
  have hpi : ∫ ξ : Fin 1 → Unit × Bool, φ ξ ∂P_step =
      ∫ b : Bool, φ (fun _ ↦ ((), b)) ∂μ₀ := by
    rw [pi_one_integral]
    have hprod : ∫ p : Unit × Bool, φ (fun _ ↦ p) ∂((Measure.dirac ()).prod μ₀) =
        ∫ u : Unit, ∫ b : Bool, φ (fun _ ↦ (u, b)) ∂μ₀ ∂(Measure.dirac ()) :=
      integral_prod _ Integrable.of_finite
    rw [hprod, integral_dirac]
  rw [hpi, integral_bernoulliBoolMeasure (by norm_num) (by norm_num)]
  simp only [φ, dianaWeightedLyapunov_apply, dianaWeightedSigma_apply, dianaStep_apply,
    dcgdShiftStep_apply, dcgdShiftEstimator_apply, dianaShiftUpdate_apply, inducedCompressor_apply,
    Q₀, gradient_quadObj, add_zero, zero_add, sub_zero, Fin.sum_univ_one, Nat.cast_one,
    inv_one, one_mul, mul_one, ite_true, ite_false, Bool.false_eq_true, smul_eq_mul,
    Real.norm_eq_abs, sq_abs]
  norm_num

/-- **Erratum Counterexample 1b (`arxiv.tex:443-454`, Theorem 3)**: under the weighted Lyapunov
function $V^k$ and $M > \frac{2}{n\alpha}$, even when $\gamma$ satisfies the corrected weighted
step-size bound, the printed rate $\max\{1 - \gamma\mu, 1 - \alpha + \frac{2\omega}{nM}\}$ fails
when $\omega < 1$ (witness: $n = 4$, $\omega = 1/10$, $\alpha = 4/5$, $M = 3/4$, $\gamma = 3/5$,
$x^0 = 0$, $h_i^0 = 1$, where $\mathbb{E}[V^1]/V^0 = \frac{164}{375} > \frac{2}{5}$). -/
theorem counterexample_thm3_printed_rate_fails :
    ∃ (μP : ∀ _ : Fin 4, Measure Bool) (Q : ∀ _ : Fin 4, Bool → ℝ → ℝ)
      (C : ∀ _ : Fin 4, Unit → ℝ → ℝ) (f : Fin 4 → ℝ → ℝ)
      (ω α M γ : ℝ) (s₀ : ℝ × (Fin 4 → ℝ)),
      (∀ i, IsProbabilityMeasure (μP i)) ∧
      (∀ i, IsUnbiasedCompressor (Q i) (μP i) ω) ∧
      (∀ i, IsContractiveCompressor (C i) (Measure.dirac ()) 0) ∧
      (∀ i, Measurable (Function.uncurry (Q i))) ∧
      (∀ i, Measurable (Function.uncurry (C i))) ∧
      (∀ i, ConvexOn ℝ univ (f i)) ∧ (∀ i, IsLSmooth 1 (f i)) ∧
      StrongConvexOn univ 1 (TauCeti.finiteSumObj f) ∧
      IsMinOn (TauCeti.finiteSumObj f) univ 0 ∧
      0 < α ∧ α ≤ (1 + ω * (1 - 0))⁻¹ ∧ 2 / ((4 : ℝ) * α) < M ∧ 0 < γ ∧
      γ ≤ (2 / (4 : ℝ) * (ω * 1) + (1 + α * M) * 1)⁻¹ ∧
      γ ≤ (2 / (4 : ℝ) * (ω * 1) + 1 + α * M * (1 * ω))⁻¹ ∧
      max (1 - γ * 1) (1 - α + 2 * ω / ((4 : ℝ) * M)) *
          dianaWeightedLyapunov (fun _ ↦ ω) f 0 M γ s₀ <
        ∫ ω', dianaWeightedLyapunov (fun _ ↦ ω) f 0 M γ
            (dianaTraj Q C f γ α s₀ 1 ω')
          ∂(Measure.infinitePi fun _ ↦ Measure.pi fun i ↦ (Measure.dirac ()).prod (μP i)) := by
  let p : ℝ := 10 / 11
  let μ₀ : Measure Bool := bernoulliBoolMeasure p
  have hp0 : 0 < p := by dsimp [p]; norm_num
  have hp1 : p ≤ 1 := by dsimp [p]; norm_num
  have hprob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_bernoulliBoolMeasure hp0.le hp1
  let Q₀ : Bool → ℝ → ℝ := fun b u ↦ if b then p⁻¹ * u else 0
  have hQ₀ : IsUnbiasedCompressor Q₀ μ₀ (1 / 10 : ℝ) := by
    have h := isUnbiased_bool_scale hp0 hp1
    rwa [show p⁻¹ - 1 = 1 / 10 by dsimp [p]; norm_num] at h
  have hf_eq : (fun x ↦ TauCeti.finiteSumObj (fun _ : Fin 4 ↦ quadObj 1 (0 : ℝ)) x) =
      quadObj 1 (0 : ℝ) := by
    ext x
    rw [TauCeti.finiteSumObj_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, quadObj_apply, inner_zero_left, add_zero]
    ring
  have hf_sc :
      StrongConvexOn univ 1 (TauCeti.finiteSumObj (fun _ : Fin 4 ↦ quadObj 1 (0 : ℝ))) := by
    change StrongConvexOn univ 1
      (fun x ↦ TauCeti.finiteSumObj (fun _ : Fin 4 ↦ quadObj 1 (0 : ℝ)) x)
    rw [hf_eq]
    exact strongConvexOn_quadObj le_rfl 0
  have hf_min :
      IsMinOn (TauCeti.finiteSumObj (fun _ : Fin 4 ↦ quadObj 1 (0 : ℝ))) univ (0 : ℝ) := by
    change IsMinOn (fun x ↦ TauCeti.finiteSumObj (fun _ : Fin 4 ↦ quadObj 1 (0 : ℝ)) x) univ 0
    rw [hf_eq]
    exact isMinOn_quadObj_zero zero_le_one
  refine ⟨fun _ ↦ μ₀, fun _ ↦ Q₀, fun _ _ _ ↦ 0, fun _ x ↦ quadObj 1 0 x,
    1 / 10, 4 / 5, 3 / 4, 3 / 5, (0, fun _ ↦ 1),
    fun _ ↦ hprob, fun _ ↦ hQ₀,
    fun _ ↦ isDetContractiveCompressor_zero.isContractiveCompressor _,
    fun _ ↦ Measurable.ite (measurable_fst (measurableSet_singleton true))
      (measurable_const.mul measurable_snd) measurable_const,
    fun _ ↦ measurable_const,
    fun _ ↦ convexOn_quadObj_of_nonneg zero_le_one 0,
    fun _ ↦ isLSmooth_quadObj zero_le_one le_rfl 0,
    hf_sc, hf_min,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  let P_step : Measure (Fin 4 → Unit × Bool) :=
    Measure.pi fun _ : Fin 4 ↦ (Measure.dirac ()).prod μ₀
  let φ : (Fin 4 → Unit × Bool) → ℝ := fun ξ ↦
    dianaWeightedLyapunov (fun _ ↦ (1 / 10 : ℝ)) (fun _ ↦ quadObj 1 0) 0 (3 / 4) (3 / 5)
      (dianaStep (fun _ ↦ Q₀) (fun _ _ _ ↦ 0)
        (fun _ ↦ quadObj 1 0) (3 / 5) (4 / 5) (0, fun _ ↦ 1) ξ)
  have hev : ∀ ω' : ℕ → Fin 4 → Unit × Bool,
      dianaWeightedLyapunov (fun _ ↦ (1 / 10 : ℝ)) (fun _ ↦ quadObj 1 0) 0 (3 / 4) (3 / 5)
          (dianaTraj (fun _ ↦ Q₀) (fun _ _ _ ↦ 0)
            (fun _ ↦ quadObj 1 0) (3 / 5) (4 / 5) (0, fun _ ↦ 1) 1 ω') =
        φ (ω' 0) :=
    fun ω' ↦ by simp only [φ, dianaTraj_apply, iidTraj_succ, iidTraj_zero]
  simp_rw [hev]
  rw [integral_infinitePi_eval_zero P_step φ StronglyMeasurable.of_discrete.aestronglyMeasurable]
  dsimp only [φ]
  let b : Fin 4 → (Fin 4 → Unit × Bool) → ℝ := fun i ξ ↦ 1 - (if (ξ i).2 then p⁻¹ else 0)
  have hb_int : ∀ i : Fin 4, Integrable (b i) P_step := fun _ ↦ Integrable.of_finite
  have hb_mean : ∀ i : Fin 4, ∫ ξ, b i ξ ∂P_step = 0 := fun i ↦ by
    let g : Unit × Bool → ℝ := fun q ↦ (1 : ℝ) - (if q.2 then p⁻¹ else 0)
    have hmp := measurePreserving_eval (fun _ : Fin 4 ↦ (Measure.dirac ()).prod μ₀) i
    have h1 : ∫ ξ : Fin 4 → Unit × Bool, g (Function.eval i ξ) ∂P_step =
        ∫ q : Unit × Bool, g q ∂(P_step.map (Function.eval i)) :=
      (integral_map hmp.measurable.aemeasurable
        StronglyMeasurable.of_discrete.aestronglyMeasurable).symm
    change ∫ ξ : Fin 4 → Unit × Bool, g (Function.eval i ξ) ∂P_step = 0
    rw [h1, hmp.map_eq, integral_prod _ Integrable.of_finite, integral_dirac,
      integral_bernoulliBoolMeasure hp0.le hp1]
    simp [g, smul_eq_mul, p]
    norm_num
  have hb_sq : ∀ i : Fin 4, ∫ ξ, b i ξ ^ 2 ∂P_step = (1 / 10 : ℝ) := fun i ↦ by
    let g2 : Unit × Bool → ℝ := fun q ↦ ((1 : ℝ) - (if q.2 then p⁻¹ else 0)) ^ 2
    have hmp := measurePreserving_eval (fun _ : Fin 4 ↦ (Measure.dirac ()).prod μ₀) i
    have h1 : ∫ ξ : Fin 4 → Unit × Bool, g2 (Function.eval i ξ) ∂P_step =
        ∫ q : Unit × Bool, g2 q ∂(P_step.map (Function.eval i)) :=
      (integral_map hmp.measurable.aemeasurable
        StronglyMeasurable.of_discrete.aestronglyMeasurable).symm
    change ∫ ξ : Fin 4 → Unit × Bool, g2 (Function.eval i ξ) ∂P_step = 1 / 10
    rw [h1, hmp.map_eq, integral_prod _ Integrable.of_finite, integral_dirac,
      integral_bernoulliBoolMeasure hp0.le hp1]
    simp [g2, smul_eq_mul, p]; norm_num
  have hb_cross : ∀ {i j : Fin 4}, i ≠ j → ∫ ξ, b i ξ * b j ξ ∂P_step = 0 := by
    intro i j hij
    have hind : (fun ξ : Fin 4 → Unit × Bool ↦ ξ i) ⟂ᵢ[P_step] (fun ξ ↦ ξ j) :=
      (iIndepFun_pi (μ := fun _ : Fin 4 ↦ (Measure.dirac ()).prod μ₀)
        (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).indepFun hij
    let g : Unit × Bool → ℝ := fun q ↦ (1 : ℝ) - (if q.2 then p⁻¹ else 0)
    have hint_i : Integrable g (P_step.map (Function.eval i)) := Integrable.of_finite
    have hint_j : Integrable g (P_step.map (Function.eval j)) := Integrable.of_finite
    have hbilin := hind.integral_bilin_comp_comp
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
      hint_i hint_j (ContinuousLinearMap.mul ℝ ℝ)
    simp only [ContinuousLinearMap.mul_apply'] at hbilin
    change ∫ ξ, b i ξ * b j ξ ∂P_step = 0
    have hgi : ∫ ω : Fin 4 → Unit × Bool, g (ω i) ∂P_step = 0 := hb_mean i
    have hgj : ∫ ω : Fin 4 → Unit × Bool, g (ω j) ∂P_step = 0 := hb_mean j
    change ∫ ω : Fin 4 → Unit × Bool, g (ω i) * g (ω j) ∂P_step = 0
    rw [hbilin, hgi, hgj, mul_zero]
  have hx_eq : ∀ ξ : Fin 4 → Unit × Bool,
      ‖(dianaStep (fun _ ↦ Q₀) (fun _ _ _ ↦ 0) (fun _ ↦ quadObj 1 0) (3 / 5) (4 / 5)
          (0, fun _ ↦ 1) ξ).1 - 0‖ ^ 2 =
        (3 / 5 : ℝ) ^ 2 * ((4 : ℝ) ^ 2)⁻¹ * ∑ i : Fin 4, ∑ j : Fin 4, b i ξ * b j ξ := by
    intro ξ
    simp only [dianaStep_apply, dcgdShiftStep_apply, dcgdShiftEstimator_apply, gradient_quadObj,
      smul_zero, add_zero, zero_sub, Real.norm_eq_abs, sq_abs]
    have hq : ∀ i : Fin 4, (1 : ℝ) + Q₀ (ξ i).2 (-1) = b i ξ := fun i ↦ by
      cases h : (ξ i).2
      · simp [Q₀, b, h]
      · simp [Q₀, b, h]; ring
    have hsum : ∑ i : Fin 4, ((1 : ℝ) + Q₀ (ξ i).2 (-1)) = ∑ i : Fin 4, b i ξ :=
      Finset.sum_congr rfl fun i _ ↦ hq i
    rw [hsum]
    simp only [Nat.cast_ofNat, smul_eq_mul]
    rw [show (-((3 / 5 : ℝ) * ((4 : ℝ)⁻¹ * ∑ i : Fin 4, b i ξ)) - 0) ^ 2 =
        (3 / 5 : ℝ) ^ 2 * ((4 : ℝ) ^ 2)⁻¹ * ((∑ i : Fin 4, b i ξ) * (∑ j : Fin 4, b j ξ)) by ring,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hh_eq : ∀ (ξ : Fin 4 → Unit × Bool) (i : Fin 4),
      ‖(dianaStep (fun _ ↦ Q₀) (fun _ _ _ ↦ 0) (fun _ ↦ quadObj 1 0) (3 / 5) (4 / 5)
          (0, fun _ ↦ 1) ξ).2 i - gradient (quadObj 1 (0 : ℝ)) 0‖ ^ 2 =
        (1 / 5 + 4 / 5 * b i ξ) ^ 2 := fun ξ i ↦ by
    simp only [dianaStep_apply, dianaShiftUpdate_apply, inducedCompressor_apply, gradient_quadObj,
      add_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    cases h : (ξ i).2
    · simp [Q₀, b, h]; ring
    · simp [Q₀, b, h]; ring
  have hEx : ∫ ξ, ‖(dianaStep (fun _ ↦ Q₀) (fun _ _ _ ↦ 0) (fun _ ↦ quadObj 1 0) (3 / 5) (4 / 5)
      (0, fun _ ↦ 1) ξ).1 - 0‖ ^ 2 ∂P_step =
      (3 / 5 : ℝ) ^ 2 * ((4 : ℝ) ^ 2)⁻¹ * (4 * (1 / 10)) := by
    simp_rw [hx_eq]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ Integrable.of_finite]
    congr 1
    calc ∑ i : Fin 4, ∫ ξ, ∑ j : Fin 4, b i ξ * b j ξ ∂P_step
        = ∑ i : Fin 4, ∑ j : Fin 4, ∫ ξ, b i ξ * b j ξ ∂P_step :=
            Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦
              Integrable.of_finite
      _ = ∑ i : Fin 4, ∫ ξ, b i ξ * b i ξ ∂P_step :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i
              (fun j _ hji ↦ hb_cross hji.symm) (fun hi ↦ absurd (Finset.mem_univ i) hi)
      _ = ∑ _ : Fin 4, (1 / 10 : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ by simpa [sq] using hb_sq i
      _ = 4 * (1 / 10 : ℝ) := by simp
  have hEh : ∀ i : Fin 4,
      ∫ ξ, (1 / 5 + 4 / 5 * b i ξ) ^ 2 ∂P_step = (1 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 * (1 / 10) := by
    intro i
    have hexp : ∀ ξ, (1 / 5 + 4 / 5 * b i ξ) ^ 2 =
        (1 / 5 : ℝ) ^ 2 + 2 * (1 / 5) * (4 / 5) * b i ξ + (4 / 5 : ℝ) ^ 2 * b i ξ ^ 2 := fun _ ↦ by
      ring
    simp_rw [hexp]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add (integrable_const _) ((hb_int i).const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, hb_mean i, mul_zero, add_zero, integral_const_mul, hb_sq i]
  have hlyap :
      ∫ ξ, dianaWeightedLyapunov (fun _ ↦ (1 / 10 : ℝ)) (fun _ ↦ quadObj 1 0) 0 (3 / 4) (3 / 5)
          (dianaStep (fun _ ↦ Q₀) (fun _ _ _ ↦ 0)
            (fun _ ↦ quadObj 1 0) (3 / 5) (4 / 5) (0, fun _ ↦ 1) ξ) ∂P_step =
        (3 / 5 : ℝ) ^ 2 * ((4 : ℝ) ^ 2)⁻¹ * (4 * (1 / 10)) +
          (3 / 4 : ℝ) * (3 / 5 : ℝ) ^ 2 * ((4 : ℝ)⁻¹ * ∑ _ : Fin 4, (1 / 10 : ℝ) *
            ((1 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 * (1 / 10))) := by
    simp only [dianaWeightedLyapunov_apply, dianaWeightedSigma_apply]
    rw [integral_add Integrable.of_finite Integrable.of_finite, hEx, integral_const_mul,
      integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ Integrable.of_finite]
    have hterm : ∀ i : Fin 4,
        ∫ ξ, (1 / 10 : ℝ) * ‖(dianaStep (fun _ ↦ Q₀) (fun _ _ _ ↦ 0) (fun _ ↦ quadObj 1 0)
          (3 / 5) (4 / 5) (0, fun _ ↦ 1) ξ).2 i - gradient (quadObj 1 (0 : ℝ)) 0‖ ^ 2 ∂P_step =
          (1 / 10 : ℝ) * ((1 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 * (1 / 10)) := fun i ↦ by
      rw [integral_const_mul,
        show (fun ξ : Fin 4 → Unit × Bool ↦
          ‖(dianaStep (fun _ ↦ Q₀) (fun _ _ _ ↦ 0) (fun _ ↦ quadObj 1 0) (3 / 5) (4 / 5)
            (0, fun _ ↦ 1) ξ).2 i - gradient (quadObj 1 (0 : ℝ)) 0‖ ^ 2) =
          fun ξ ↦ (1 / 5 + 4 / 5 * b i ξ) ^ 2 from funext fun ξ ↦ hh_eq ξ i, hEh i]
    simp_rw [hterm, Nat.cast_ofNat]
  rw [hlyap]
  simp only [dianaWeightedLyapunov_apply, dianaWeightedSigma_apply, gradient_quadObj, smul_zero,
    add_zero, sub_zero, Fin.sum_univ_four, Nat.cast_ofNat, Real.norm_eq_abs, norm_zero, sq_abs]
  norm_num

/-- **Erratum Counterexample 2 (`arxiv.tex:493-497`, `Rand-DIANA` complexity)**: for `n = 1`,
$\omega = 1$, $L_{\max} = 2$, and $\mu = 1$, the exact LHS `max ((γ * μ)⁻¹) ((p - 2ω / (nM))⁻¹)`
from `randDiana_complexity_eq` evaluates to `14`, whereas the printed formula omitting constants
`6` and `2` evaluates to `4`. -/
theorem counterexample_randDiana_complexity_printed_neq :
    let n : ℕ := 1
    let ω : ℝ := 1
    let Lmax : ℝ := 2
    let μ : ℝ := 1
    let p : ℝ := (ω + 1)⁻¹
    let M : ℝ := 4 * ω / ((n : ℝ) * p)
    let γ : ℝ := ((1 + 2 * ω / (n : ℝ)) * Lmax + M * (p * Lmax))⁻¹
    max ((γ * μ)⁻¹) ((p - 2 * ω / ((n : ℝ) * M))⁻¹) ≠
      max ((Lmax / μ) * (1 + ω / (n : ℝ))) (ω + 1) := by
  dsimp only
  have h := randDiana_complexity_eq (n := 1) le_rfl (ω := 1) (μ := 1) (Lmax := 2)
    zero_lt_one zero_lt_one (by norm_num)
  dsimp only at h
  rw [h]
  norm_num

/-- **Erratum Counterexample 3 (`arxiv.tex:552-567`, Theorem 5 `GDCI`)**: omitting the lower bound
$\mu^{-1} \le \gamma$ allows $f_1(x) = \frac{1}{2}x^2$ ($L = L_{\max} = \mu = 1$, $n = 1$),
$Q_1 = \mathrm{id}$ ($\omega = 0$), $\eta = 1$, $\gamma = 1/2$, $x^0 = 1$, $k = 1$, where the
unamended theorem predicts $\|x^1 - 0\|^2 \le (1 - 1)^1 \cdot 1 + 0 = 0$, whereas $\|x^1 - 0\|^2
= 1/4 > 0$. -/
theorem counterexample_thm5_gdci_unamended_fails :
    ∃ (μP : ∀ _ : Fin 1, Measure Unit) (Q : ∀ _ : Fin 1, Unit → ℝ → ℝ)
      (f : Fin 1 → ℝ → ℝ) (ω Lf μ η γ : ℝ) (L : Fin 1 → ℝ) (x₀ : ℝ) (k : ℕ),
      (∀ i, IsProbabilityMeasure (μP i)) ∧
      (∀ i, IsUnbiasedCompressor (Q i) (μP i) ω) ∧
      (∀ i, StronglyMeasurable (Function.uncurry (Q i))) ∧
      (∀ i, ConvexOn ℝ univ (f i)) ∧ (∀ i, IsLSmooth (L i) (f i)) ∧
      IsLSmooth Lf (TauCeti.finiteSumObj f) ∧ StrongConvexOn univ μ (TauCeti.finiteSumObj f) ∧
      0 < μ ∧ IsMinOn (TauCeti.finiteSumObj f) univ 0 ∧
      0 < η ∧ η ≤ (Lf / μ + 2 * ω / (1 : ℝ) * (maxParam L / μ - 1))⁻¹ ∧
      0 < γ ∧ γ ≤ (1 + 2 * η * ω / (1 : ℝ)) / (η * (Lf + 2 * maxParam L * ω / (1 : ℝ))) ∧
      (1 - η) ^ k * ‖x₀ - 0‖ ^ 2 +
          η * (2 * ω / (1 : ℝ)) *
            ((1 : ℝ)⁻¹ * ∑ i : Fin 1, ‖0 - γ • gradient (f i) 0‖ ^ 2) <
        ∫ ω', ‖gdciTraj Q f η γ x₀ k ω' - 0‖ ^ 2
          ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi μP) := by
  refine ⟨fun _ ↦ Measure.dirac (), fun _ _ x ↦ x, fun _ x ↦ quadObj 1 0 x,
    0, 1, 1, 1, 1 / 2, fun _ ↦ 1, 1, 1,
    fun _ ↦ inferInstance, fun _ ↦ isUnbiasedCompressor_id (Measure.dirac ()),
    fun _ ↦ continuous_snd.stronglyMeasurable,
    one_worker_convex, one_worker_smooth, one_worker_avg_smooth,
    one_worker_sc, zero_lt_one, one_worker_min,
    zero_lt_one, by rw [one_worker_maxParam]; norm_num, by norm_num,
    by rw [one_worker_maxParam]; norm_num, ?_⟩
  have htraj : ∀ ω' : ℕ → Fin 1 → Unit,
        ‖gdciTraj (fun _ _ x ↦ x) (fun _ x ↦ quadObj 1 (0 : ℝ) x) 1 (1 / 2) 1 1 ω' - 0‖ ^ 2 =
          (1 / 4 : ℝ) := fun ω' ↦ by
    rw [gdciTraj_succ, gdciTraj_zero, gdciStep_apply]
    simp only [localGradientMap_apply, gradient_quadObj, Finset.sum_const, Finset.card_fin,
      Nat.cast_one, inv_one, one_smul, add_zero, sub_zero, Real.norm_eq_abs, sq_abs]
    norm_num
  rw [show (fun ω' : ℕ → Fin 1 → Unit ↦
      ‖gdciTraj (fun _ _ x ↦ x) (fun _ x ↦ quadObj 1 (0 : ℝ) x) 1 (1 / 2) 1 1 ω' - 0‖ ^ 2) =
      fun _ ↦ (1 / 4 : ℝ) from funext htraj]
  simp only [sub_self, mul_zero, zero_div, add_zero, gradient_quadObj, norm_zero,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, integral_const, probReal_univ, smul_eq_mul]
  norm_num

/-- **Erratum Counterexample 4a (`arxiv.tex:1234`, Theorem 6 `VR-GDCI`)**: the extraneous
$\|x^0 - x^\star\|^2$ factor on the printed RHS fails already at iteration $k = 0$ whenever
$0 < \|x^0 - x^\star\| < 1$ and $\sigma^0 > 0$. -/
theorem counterexample_thm6_vrgdci_rhs_at_zero_fails :
    ∃ (μP : ∀ _ : Fin 1, Measure Unit) (Q : ∀ _ : Fin 1, Unit → ℝ → ℝ)
      (f : Fin 1 → ℝ → ℝ) (ω Lf μ α η γ : ℝ) (L : Fin 1 → ℝ) (x₀ : ℝ) (h₀ : Fin 1 → ℝ),
      (∀ i, IsProbabilityMeasure (μP i)) ∧
      (∀ i, IsUnbiasedCompressor (Q i) (μP i) ω) ∧
      (∀ i, StronglyMeasurable (Function.uncurry (Q i))) ∧
      (∀ i, ConvexOn ℝ univ (f i)) ∧ (∀ i, IsLSmooth (L i) (f i)) ∧
      IsLSmooth Lf (TauCeti.finiteSumObj f) ∧ StrongConvexOn univ μ (TauCeti.finiteSumObj f) ∧
      0 < μ ∧ IsMinOn (TauCeti.finiteSumObj f) univ 0 ∧
      0 < α ∧ α ≤ (ω + 1)⁻¹ ∧
      0 < η ∧ η = (Lf / μ + 6 * ω / (1 : ℝ) * (maxParam L / μ - 1))⁻¹ ∧
      μ⁻¹ ≤ γ ∧ γ ≤ (1 + 6 * ω * η / (1 : ℝ)) / (η * (Lf + 6 * maxParam L * ω / (1 : ℝ))) ∧
      (1 - min (α / 2) η) ^ 0 * ‖x₀ - 0‖ ^ 2 * vrGdciLyapunov f ω α η γ 0 (x₀, h₀) <
        ∫ ω', vrGdciLyapunov f ω α η γ 0 (vrGdciTraj Q f α η γ (x₀, h₀) 0 ω')
          ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi μP) := by
  let Q₀ : Unit → ℝ → ℝ := fun _ x ↦ x
  refine ⟨fun _ ↦ Measure.dirac (), fun _ ↦ Q₀, fun _ x ↦ quadObj 1 0 x,
    1, 1, 1, 1 / 2, 1, 1, fun _ ↦ 1, 1 / 2, fun _ ↦ 1,
    fun _ ↦ inferInstance, fun _ ↦ (isUnbiasedCompressor_id (Measure.dirac ())).mono zero_le_one,
    fun _ ↦ continuous_snd.stronglyMeasurable,
    one_worker_convex, one_worker_smooth, one_worker_avg_smooth,
    one_worker_sc, zero_lt_one, one_worker_min,
    by norm_num, by norm_num, zero_lt_one, by rw [one_worker_maxParam]; norm_num,
    by norm_num, by rw [one_worker_maxParam]; norm_num, ?_⟩
  simp only [pow_zero, one_mul, vrGdciTraj_zero, integral_const, probReal_univ, smul_eq_mul,
    vrGdciLyapunov_apply, vrGdciSigma_apply, localGradientMap_apply, gradient_quadObj,
    add_zero, sub_zero, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, mul_one,
    Real.norm_eq_abs, sq_abs]
  norm_num

/-- **Erratum Counterexample 4b (`arxiv.tex:1221-1236`, Theorem 6 `VR-GDCI`)**: omitting local
convexity of each $f_i$ makes the bound fail even when $f$ is $1$-smooth and $1$-strongly convex,
each $f_i$ is $L_{\max}$-smooth ($L_{\max} = 4$), and $\gamma = \mu^{-1}$: for $n = 2$,
$f_0(x) = -x^2$ (non-convex, $4$-smooth), $f_1(x) = 2x^2$ ($4$-smooth), average
$f(x) = \frac{1}{2}x^2$, Rademacher compressors ($\omega = 1$), $\alpha = 1/2$, $\eta = 1/10$,
$\gamma = 1$, $x^0 = 1$, $h^0 = 0$, we have $\mathbb{E}[\Psi^1] = \frac{207}{200} > \frac{9}{10}
= (1 - \min\{\alpha/2, \eta\})\Psi^0$. -/
theorem counterexample_thm6_vrgdci_missing_local_convexity_fails :
    ∃ (μP : ∀ _ : Fin 2, Measure Bool) (Q : ∀ _ : Fin 2, Bool → ℝ → ℝ)
      (f : Fin 2 → ℝ → ℝ) (ω Lf μ α η γ : ℝ) (L : Fin 2 → ℝ) (x₀ : ℝ) (h₀ : Fin 2 → ℝ),
      (∀ i, IsProbabilityMeasure (μP i)) ∧
      (∀ i, IsUnbiasedCompressor (Q i) (μP i) ω) ∧
      (∀ i, StronglyMeasurable (Function.uncurry (Q i))) ∧
      (∀ i, IsLSmooth (L i) (f i)) ∧
      IsLSmooth Lf (TauCeti.finiteSumObj f) ∧ StrongConvexOn univ μ (TauCeti.finiteSumObj f) ∧
      0 < μ ∧ IsMinOn (TauCeti.finiteSumObj f) univ 0 ∧
      0 < α ∧ α ≤ (ω + 1)⁻¹ ∧
      0 < η ∧ η = (Lf / μ + 6 * ω / (2 : ℝ) * (maxParam L / μ - 1))⁻¹ ∧
      μ⁻¹ ≤ γ ∧ γ ≤ (1 + 6 * ω * η / (2 : ℝ)) / (η * (Lf + 6 * maxParam L * ω / (2 : ℝ))) ∧
      (1 - min (α / 2) η) * vrGdciLyapunov f ω α η γ 0 (x₀, h₀) <
        ∫ ω', vrGdciLyapunov f ω α η γ 0 (vrGdciTraj Q f α η γ (x₀, h₀) 1 ω')
          ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi μP) := by
  let f : Fin 2 → ℝ → ℝ := fun i ↦ if i = 0 then quadObj (-2) 0 else quadObj 4 0
  have hmax : maxParam (fun _ : Fin 2 ↦ (4 : ℝ)) = 4 :=
    maxParam_fin2 _ le_rfl
  refine ⟨fun _ ↦ fairCoinMeasure, fun _ ↦ rademacherCompressor, f,
    1, 1, 1, 1 / 2, 1 / 10, 1, fun _ ↦ 4, 1, fun _ ↦ 0,
    fun _ ↦ inferInstance, fun _ ↦ isUnbiasedCompressor_rademacherCompressor,
    fun _ ↦ stronglyMeasurable_uncurry_rademacherCompressor,
    fun i ↦ by fin_cases i <;> exact isLSmooth_quadObj (by norm_num) (by norm_num) 0,
    by rw [show TauCeti.finiteSumObj f = quadObj 1 0 from funext two_worker_quad_obj]
       exact isLSmooth_quadObj zero_le_one le_rfl 0,
    by rw [show TauCeti.finiteSumObj f = quadObj 1 0 from funext two_worker_quad_obj]
       exact strongConvexOn_quadObj le_rfl 0,
    zero_lt_one,
    by rw [show TauCeti.finiteSumObj f = quadObj 1 0 from funext two_worker_quad_obj]
       exact isMinOn_quadObj_zero zero_le_one,
    by norm_num, by norm_num, by norm_num, by rw [hmax]; norm_num, by norm_num,
    by rw [hmax]; norm_num, ?_⟩
  let P_step : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure
  let φ : (Fin 2 → Bool) → ℝ := fun ξ ↦ vrGdciLyapunov f 1 (1 / 2) (1 / 10) 1 0
    (vrGdciStep (fun _ ↦ rademacherCompressor) f (1 / 2) (1 / 10) 1 (1, fun _ ↦ 0) ξ)
  have hev : ∀ ω' : ℕ → Fin 2 → Bool,
      vrGdciLyapunov f 1 (1 / 2) (1 / 10) 1 0 (vrGdciTraj (fun _ ↦ rademacherCompressor) f
          (1 / 2) (1 / 10) 1 (1, fun _ ↦ 0) 1 ω') =
        φ (ω' 0) :=
    fun ω' ↦ by simp only [φ, vrGdciTraj_succ, vrGdciTraj_zero]
  simp_rw [hev]
  rw [integral_infinitePi_eval_zero P_step φ StronglyMeasurable.of_discrete.aestronglyMeasurable]
  dsimp only [φ]
  have hpi : ∫ ξ : Fin 2 → Bool,
      vrGdciLyapunov f 1 (1 / 2) (1 / 10) 1 0
        (vrGdciStep (fun _ ↦ rademacherCompressor) f (1 / 2) (1 / 10) 1 (1, fun _ ↦ 0) ξ)
        ∂P_step =
      ∫ p : Bool × Bool, vrGdciLyapunov f 1 (1 / 2) (1 / 10) 1 0
        (vrGdciStep (fun _ ↦ rademacherCompressor) f (1 / 2) (1 / 10) 1 (1, fun _ ↦ 0)
          (MeasurableEquiv.piFinTwo (fun _ ↦ Bool) |>.symm p))
        ∂(fairCoinMeasure.prod fairCoinMeasure) := by
    have hmp : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Bool)).symm
        (fairCoinMeasure.prod fairCoinMeasure) P_step :=
      (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ fairCoinMeasure)).symm
    exact (hmp.integral_comp' _).symm
  rw [hpi, integral_prod _ (Integrable.of_finite)]
  simp_rw [integral_fairCoinMeasure]
  simp only [vrGdciLyapunov_apply, vrGdciSigma_apply, vrGdciStep_fst, vrGdciStep_snd,
    localGradientMap_apply, f, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, gradient_quadObj,
    add_zero, sub_zero, Fin.sum_univ_two, MeasurableEquiv.piFinTwo_symm_apply,
    Fin.isValue, smul_eq_mul, mul_zero, Real.norm_eq_abs, sq_abs]
  norm_num

/-- **Erratum Counterexample 4c (`arxiv.tex:1221-1236`, Theorem 6 `VR-GDCI`)**: omitting the
lower bound $\mu^{-1} \le \gamma$ makes the bound fail even when all $f_i$ are convex and
$L_i$-smooth ($n = 1$, $f_1(x) = \frac{1}{2}x^2$, $Q_1 = \mathrm{id}$ ($\omega = 0$), $\alpha = 1$,
$\eta = 1$, $\gamma = 1/4$, $x^0 = 1$, $h^0 = 0$, $k = 1$), giving $\mathbb{E}[\Psi^1] = 9/16 >
1/2 = (1 - \min\{\alpha/2, \eta\})\Psi^0$. -/
theorem counterexample_thm6_vrgdci_missing_gamma_lo_fails :
    ∃ (μP : ∀ _ : Fin 1, Measure Unit) (Q : ∀ _ : Fin 1, Unit → ℝ → ℝ)
      (f : Fin 1 → ℝ → ℝ) (ω Lf μ α η γ : ℝ) (L : Fin 1 → ℝ) (x₀ : ℝ) (h₀ : Fin 1 → ℝ),
      (∀ i, IsProbabilityMeasure (μP i)) ∧
      (∀ i, IsUnbiasedCompressor (Q i) (μP i) ω) ∧
      (∀ i, StronglyMeasurable (Function.uncurry (Q i))) ∧
      (∀ i, ConvexOn ℝ univ (f i)) ∧ (∀ i, IsLSmooth (L i) (f i)) ∧
      IsLSmooth Lf (TauCeti.finiteSumObj f) ∧ StrongConvexOn univ μ (TauCeti.finiteSumObj f) ∧
      0 < μ ∧ IsMinOn (TauCeti.finiteSumObj f) univ 0 ∧
      0 < α ∧ α ≤ (ω + 1)⁻¹ ∧
      0 < η ∧ η = (Lf / μ + 6 * ω / (1 : ℝ) * (maxParam L / μ - 1))⁻¹ ∧
      0 < γ ∧ γ ≤ (1 + 6 * ω * η / (1 : ℝ)) / (η * (Lf + 6 * maxParam L * ω / (1 : ℝ))) ∧
      (1 - min (α / 2) η) * vrGdciLyapunov f ω α η γ 0 (x₀, h₀) <
        ∫ ω', vrGdciLyapunov f ω α η γ 0 (vrGdciTraj Q f α η γ (x₀, h₀) 1 ω')
          ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi μP) := by
  refine ⟨fun _ ↦ Measure.dirac (), fun _ _ x ↦ x, fun _ x ↦ quadObj 1 0 x,
    0, 1, 1, 1, 1, 1 / 4, fun _ ↦ 1, 1, fun _ ↦ 0,
    fun _ ↦ inferInstance, fun _ ↦ isUnbiasedCompressor_id (Measure.dirac ()),
    fun _ ↦ continuous_snd.stronglyMeasurable,
    one_worker_convex, one_worker_smooth, one_worker_avg_smooth,
    one_worker_sc, zero_lt_one, one_worker_min,
    zero_lt_one, by norm_num, zero_lt_one, by rw [one_worker_maxParam]; norm_num,
    by norm_num, by rw [one_worker_maxParam]; norm_num, ?_⟩
  · have htraj : ∀ ω' : ℕ → Fin 1 → Unit,
        vrGdciLyapunov (fun _ x ↦ quadObj 1 (0 : ℝ) x) 0 1 1 (1 / 4) 0
          (vrGdciTraj (fun _ _ x ↦ x) (fun _ x ↦ quadObj 1 (0 : ℝ) x) 1 1 (1 / 4)
            (1, fun _ ↦ 0) 1 ω') = (9 / 16 : ℝ) := fun ω' ↦ by
      rw [vrGdciTraj_succ, vrGdciTraj_zero, vrGdciLyapunov_apply]
      have hstep : (vrGdciStep (fun (_ : Fin 1) (_ : Unit) (x : ℝ) ↦ x)
          (fun _ x ↦ quadObj 1 (0 : ℝ) x) 1 1 (1 / 4) (1, fun _ ↦ 0) (ω' 0)).1 =
          (3 / 4 : ℝ) := by
        rw [vrGdciStep_fst]
        simp only [localGradientMap_apply, gradient_quadObj, Fin.sum_univ_one, Nat.cast_one,
          inv_one, add_zero, smul_eq_mul]
        norm_num
      rw [hstep]
      simp only [vrGdciSigma_apply, mul_zero, zero_mul, zero_div, add_zero, sub_zero,
        Real.norm_eq_abs, sq_abs]
      norm_num
    rw [show (fun ω' : ℕ → Fin 1 → Unit ↦
        vrGdciLyapunov (fun _ x ↦ quadObj 1 (0 : ℝ) x) 0 1 1 (1 / 4) 0
          (vrGdciTraj (fun _ _ x ↦ x) (fun _ x ↦ quadObj 1 (0 : ℝ) x) 1 1 (1 / 4)
            (1, fun _ ↦ 0) 1 ω')) = fun _ ↦ (9 / 16 : ℝ) from funext htraj]
    simp only [vrGdciLyapunov_apply, mul_zero, zero_mul, zero_div, add_zero, integral_const,
      probReal_univ, smul_eq_mul]
    norm_num

end Counterexamples

end Papers.arxiv_2206_10452
