module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theo Guyard, Cédric Herzet, Clément Elvira,
   Ayşe-Nur Arslan, "A New Branch-and-Bound Pruning Framework for $\ell_0$-Regularized
   Problems", arXiv:2406.03504 (v1), https://arxiv.org/abs/2406.03504v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2406_03504.Conjugate

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Concrete Data-Fidelity Losses and Bounded Perturbation Penalties

Concrete machine-learning loss functions, bounded perturbation penalties, standing hypothesis
verifications `(H₁)`–`(H₄)` on `VariationalAnalysis.InGamma0`, and the closed-form Fenchel
conjugate of the least-squares loss from Section 4 of Theo Guyard, Cédric Herzet, Clément Elvira,
and Ayşe-Nur Arslan, *"A New Branch-and-Bound Pruning Framework for $\ell_0$-Regularized
Problems"* (`arXiv:2406.03504v1`).

## Main declarations

* `Papers.arxiv_2406_03504.leastSquaresLoss`,
  `Papers.arxiv_2406_03504.inGamma0_leastSquaresLoss`,
  `Papers.arxiv_2406_03504.fenchelConjugate_leastSquaresLoss`:
  least-squares loss $f(\mathbf{z}) = \frac{1}{2}\|\mathbf{y} - \mathbf{z}\|_2^2$, `(H₁)`, and
  its $\mathcal{O}(m)$ Fenchel conjugate
  $f^\star(\mathbf{v}) = \langle \mathbf{y}, \mathbf{v} \rangle + \frac{1}{2}\|\mathbf{v}\|_2^2$.
* `Papers.arxiv_2406_03504.logisticLoss`, `Papers.arxiv_2406_03504.inGamma0_logisticLoss`:
  logistic loss $f(\mathbf{z}) = \sum_{j=1}^m \log(1 + \exp(-y_j z_j))$ and `(H₁)`.
* `Papers.arxiv_2406_03504.squaredHingeLoss`,
  `Papers.arxiv_2406_03504.squaredHingeLoss_eq_norm_sq`,
  `Papers.arxiv_2406_03504.inGamma0_squaredHingeLoss`:
  squared-hinge loss $f(\mathbf{z}) = \sum_{j=1}^m [1 - y_j z_j]_+^2$ and `(H₁)`.
* `Papers.arxiv_2406_03504.boxPenalty`, `Papers.arxiv_2406_03504.boxL1Penalty`,
  `Papers.arxiv_2406_03504.boxL2Penalty`:
  big-$M$ box indicator, box-plus-$\ell_1$, and box-plus-$\ell_2$ perturbation penalties,
  bounded effective-domain characterizations $\{t \mid h(t) \ne +\infty\} = \{t \mid |t| \le M\}$,
  and `(H₂)`–`(H₄)` verifications (`inGamma0_*`, `accPt_zero_dom_*`, `*_zero_of_nonneg`).

## Source correspondence

Read against `sections/{introduction,numerics}.tex`
(`arXiv:2406.03504v1`):

* `\label{hyp:lossfunc}`–`\label{hyp:cost-conj}` (`introduction.tex:58–73`):
  `inGamma0_leastSquaresLoss`, `fenchelConjugate_leastSquaresLoss`, `inGamma0_logisticLoss`,
  `inGamma0_squaredHingeLoss`, and `(H₂)`–`(H₄)` for all three penalties.
* `\label{eq:leastsquares}`, `\label{eq:leastsquares-loss}` (`numerics.tex:35, 108–110`):
  `leastSquaresLoss`, `continuous_leastSquaresLoss`, `inGamma0_leastSquaresLoss`,
  `fenchelConjugate_leastSquaresLoss`.
* `\label{eq:logistic-loss}` (`numerics.tex:115–118`): `logisticLoss`,
  `continuous_logisticLoss`, `inGamma0_logisticLoss`.
* `\label{eq:squaredhinge-loss}` (`numerics.tex:122–125`): `squaredHingeLoss`,
  `squaredHingeLoss_eq_norm_sq`, `continuous_squaredHingeLoss`, `inGamma0_squaredHingeLoss`.
* `\label{eq:bigm}`, `\label{eq:bigml2}` (`numerics.tex:38, 138–144`):
  `boxPenalty`, `boxL1Penalty`, `boxL2Penalty`, and their `(H₂)`–`(H₄)` theorems.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Matrix Set Topology VariationalAnalysis
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_03504

/-! ### 1. Section 4 concrete data-fidelity losses and hypothesis `(H₁)` -/

section Losses

private lemma inGamma0_coe_of_continuous_convexOn {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    [TopologicalSpace E] [Nonempty E] {φ : E → ℝ} (hcont : Continuous φ)
    (hconv : ConvexOn ℝ Set.univ φ) :
    InGamma0 (fun z ↦ (φ z : EReal)) := by
  rw [inGamma0_iff]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, let ⟨z₀⟩ := ‹Nonempty E›; ⟨z₀, EReal.coe_ne_top _⟩⟩,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, ?_⟩
  have hepi : {p : E × ℝ | (φ p.1 : EReal) ≤ (p.2 : EReal)} =
      {p : E × ℝ | p.1 ∈ Set.univ ∧ φ p.1 ≤ p.2} := by
    ext p
    simp [EReal.coe_le_coe_iff]
  rw [hepi]
  exact hconv.convex_epigraph

private lemma convexOn_softplus :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.log (1 + Real.exp t)) := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp s)) (Real.exp t / (1 + Real.exp t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s) (Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_add 1
    exact h1.log (by positivity)
  refine Monotone.convexOn_univ_of_deriv (fun t ↦ (hderiv t).differentiableAt) ?_
  intro a b hab
  rw [(hderiv a).deriv, (hderiv b).deriv]
  have ha_pos : 0 < 1 + Real.exp a := by positivity
  have hb_pos : 0 < 1 + Real.exp b := by positivity
  rw [div_le_div_iff₀ ha_pos hb_pos]
  nlinarith [Real.exp_le_exp.mpr hab]

private lemma convexOn_posPart_sq :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ (max (0 : ℝ) t) ^ 2) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hmax : max (0 : ℝ) (a * t₁ + b * t₂) ≤ a * max 0 t₁ + b * max 0 t₂ := by
    refine max_le (by positivity) ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 t₁) ha)
      (mul_le_mul_of_nonneg_left (le_max_right 0 t₂) hb)
  have hsq1 : (max (0 : ℝ) (a * t₁ + b * t₂)) ^ 2 ≤ (a * max 0 t₁ + b * max 0 t₂) ^ 2 :=
    pow_le_pow_left₀ (le_max_left 0 _) hmax 2
  have hdiff : a * (max 0 t₁) ^ 2 + b * (max 0 t₂) ^ 2 - (a * max 0 t₁ + b * max 0 t₂) ^ 2 =
      a * b * (max 0 t₁ - max 0 t₂) ^ 2 := by
    conv_lhs =>
      rw [← mul_one (a * (max 0 t₁) ^ 2), ← mul_one (b * (max 0 t₂) ^ 2), ← hab]
    ring
  nlinarith [sq_nonneg (max 0 t₁ - max 0 t₂), mul_nonneg ha hb]

private lemma convexOn_univ_sum {E ι : Type*} [AddCommMonoid E] [SMul ℝ E] (s : Finset ι)
    {φ : ι → E → ℝ} (hφ : ∀ j ∈ s, ConvexOn ℝ Set.univ (φ j)) :
    ConvexOn ℝ Set.univ (fun z ↦ ∑ j ∈ s, φ j z) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j hj ↦ (hφ j hj).2 (mem_univ z₁) (mem_univ z₂) ha hb hab

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {φ : ι → X → ℝ} (hφ : ∀ j ∈ s, Continuous (φ j)) :
    Continuous (fun z ↦ ∑ j ∈ s, φ j z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j t hjt ih =>
    have hsum : (fun z ↦ ∑ i ∈ insert j t, φ i z) = fun z ↦ φ j z + ∑ i ∈ t, φ i z := by
      ext z
      exact Finset.sum_insert hjt
    rw [hsum]
    exact (hφ j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

/-- Least-squares data-fidelity loss $f(\mathbf{z}) = \tfrac{1}{2} \|\mathbf{y} - \mathbf{z}\|_2^2$
on `EuclideanSpace ℝ (Fin m)`. -/
def leastSquaresLoss {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) : EReal :=
  (((1 / 2 : ℝ) * ‖y - z‖ ^ 2 : ℝ) : EReal)

/-- Defining formula of `leastSquaresLoss`. -/
theorem leastSquaresLoss_def {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    leastSquaresLoss y z = (((1 / 2 : ℝ) * ‖y - z‖ ^ 2 : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem toReal_leastSquaresLoss {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    (leastSquaresLoss y z).toReal = (1 / 2 : ℝ) * ‖y - z‖ ^ 2 := by
  rw [leastSquaresLoss_def, EReal.toReal_coe]

@[simp, grind =]
theorem leastSquaresLoss_self {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    leastSquaresLoss y y = 0 := by
  simp [leastSquaresLoss_def]

/-- `leastSquaresLoss` never takes the value `⊤`. -/
@[simp]
theorem leastSquaresLoss_ne_top {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    leastSquaresLoss y z ≠ ⊤ :=
  EReal.coe_ne_top _

@[simp]
theorem leastSquaresLoss_ne_bot {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    leastSquaresLoss y z ≠ ⊥ :=
  EReal.coe_ne_bot _

/-- `leastSquaresLoss` is everywhere nonnegative. -/
theorem leastSquaresLoss_nonneg {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    0 ≤ leastSquaresLoss y z := by
  rw [leastSquaresLoss_def, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  positivity

/-- `leastSquaresLoss y` is continuous into `EReal`. -/
theorem continuous_leastSquaresLoss {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    Continuous (leastSquaresLoss y) :=
  continuous_coe_real_ereal.comp
    (continuous_const.mul (((continuous_const.sub continuous_id).norm).pow 2))

/-- `leastSquaresLoss y` is proper, lower semicontinuous, and convex (`InGamma0`). -/
theorem inGamma0_leastSquaresLoss {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    InGamma0 (leastSquaresLoss y) := by
  refine inGamma0_coe_of_continuous_convexOn
    (continuous_const.mul (((continuous_const.sub continuous_id).norm).pow 2)) ?_
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsub : y - (a • z₁ + b • z₂) = a • (y - z₁) + b • (y - z₂) := by
    calc
      y - (a • z₁ + b • z₂) = (a + b) • y - (a • z₁ + b • z₂) := by rw [hab, one_smul]
      _ = a • (y - z₁) + b • (y - z₂) := by rw [add_smul, smul_sub, smul_sub]; abel
  have htri : ‖y - (a • z₁ + b • z₂)‖ ≤ a * ‖y - z₁‖ + b * ‖y - z₂‖ := by
    rw [hsub]
    exact (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq1 : ‖y - (a • z₁ + b • z₂)‖ ^ 2 ≤ (a * ‖y - z₁‖ + b * ‖y - z₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖y - z₁‖ ^ 2 + b * ‖y - z₂‖ ^ 2 - (a * ‖y - z₁‖ + b * ‖y - z₂‖) ^ 2 =
      a * b * (‖y - z₁‖ - ‖y - z₂‖) ^ 2 := by
    conv_lhs => rw [← mul_one (a * ‖y - z₁‖ ^ 2), ← mul_one (b * ‖y - z₂‖ ^ 2), ← hab]
    ring
  nlinarith [sq_nonneg (‖y - z₁‖ - ‖y - z₂‖), mul_nonneg ha hb]

/-- Closed-form Fenchel conjugate of `leastSquaresLoss y`:
$f^\star(\mathbf{v}) = \langle \mathbf{y}, \mathbf{v} \rangle + \tfrac{1}{2}\|\mathbf{v}\|_2^2$. -/
theorem fenchelConjugate_leastSquaresLoss {m : ℕ} (y v : EuclideanSpace ℝ (Fin m)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) (leastSquaresLoss y) v =
      ((⟪y, v⟫_ℝ + (1 / 2 : ℝ) * ‖v‖ ^ 2 : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun z ↦ ?_) ?_
  · rw [innerₗ_apply_apply, leastSquaresLoss_def, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖(z - y) - v‖ ^ 2 := by positivity
    have hid : ‖(z - y) - v‖ ^ 2 =
        ‖y - z‖ ^ 2 - 2 * (⟪z, v⟫_ℝ - ⟪y, v⟫_ℝ) + ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_rev z y, inner_sub_left]
    rw [hid] at hsq
    linarith
  · refine le_trans ?_
      (TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
        (leastSquaresLoss y) (y + v) v)
    rw [innerₗ_apply_apply, leastSquaresLoss_def, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      inner_add_left, real_inner_self_eq_norm_sq, show y - (y + v) = -v by abel, norm_neg]
    linarith

/-- Logistic data-fidelity loss
$f(\mathbf{z}) = \sum_{j=1}^m \log(1 + \exp(-y_j z_j))$ on `EuclideanSpace ℝ (Fin m)`. -/
def logisticLoss {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) : EReal :=
  ((∑ j : Fin m, Real.log (1 + Real.exp (-(y j * z j))) : ℝ) : EReal)

/-- Defining formula of `logisticLoss`. -/
theorem logisticLoss_def {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    logisticLoss y z =
      ((∑ j : Fin m, Real.log (1 + Real.exp (-(y j * z j))) : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem toReal_logisticLoss {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    (logisticLoss y z).toReal = ∑ j : Fin m, Real.log (1 + Real.exp (-(y j * z j))) := by
  simp [logisticLoss_def]

/-- `logisticLoss` never takes the value `⊤`. -/
@[simp]
theorem logisticLoss_ne_top {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    logisticLoss y z ≠ ⊤ :=
  EReal.coe_ne_top _

@[simp]
theorem logisticLoss_ne_bot {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    logisticLoss y z ≠ ⊥ :=
  EReal.coe_ne_bot _

/-- `logisticLoss` is everywhere nonnegative. -/
theorem logisticLoss_nonneg {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    0 ≤ logisticLoss y z := by
  rw [logisticLoss_def, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  refine Finset.sum_nonneg fun j _ ↦ Real.log_nonneg ?_
  linarith [Real.exp_pos (-(y j * z j))]

private lemma continuous_logisticLoss_real {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦
      ∑ j : Fin m, Real.log (1 + Real.exp (-(y j * z j)))) := by
  refine continuous_sum_finset Finset.univ fun j _ ↦ ?_
  have hcoord : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ z j) :=
    (PiLp.continuous_apply 2 _ j).comp continuous_id
  have hinner : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ 1 + Real.exp (-(y j * z j))) :=
    continuous_const.add (Real.continuous_exp.comp (continuous_const.mul hcoord).neg)
  exact hinner.log fun z ↦ ne_of_gt (by positivity)

/-- `logisticLoss y` is continuous into `EReal`. -/
theorem continuous_logisticLoss {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    Continuous (logisticLoss y) :=
  continuous_coe_real_ereal.comp (continuous_logisticLoss_real y)

/-- `logisticLoss y` is proper, lower semicontinuous, and convex (`InGamma0`). -/
theorem inGamma0_logisticLoss {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    InGamma0 (logisticLoss y) := by
  refine inGamma0_coe_of_continuous_convexOn (continuous_logisticLoss_real y) ?_
  refine convexOn_univ_sum Finset.univ fun j _ ↦ ?_
  let Lj : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ -(y j * z j)
      map_add' := fun z₁ z₂ ↦ by simp [PiLp.add_apply]; ring
      map_smul' := fun c z ↦ by simp [PiLp.smul_apply]; ring }
  simpa [Lj, Function.comp_def] using convexOn_softplus.comp_linearMap Lj

/-- Squared-hinge data-fidelity loss
$f(\mathbf{z}) = \sum_{j=1}^m [1 - y_j z_j]_+^2$ on `EuclideanSpace ℝ (Fin m)`. -/
def squaredHingeLoss {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) : EReal :=
  ((∑ j : Fin m, (max 0 (1 - y j * z j)) ^ 2 : ℝ) : EReal)

/-- Defining formula of `squaredHingeLoss`. -/
theorem squaredHingeLoss_def {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    squaredHingeLoss y z = ((∑ j : Fin m, (max 0 (1 - y j * z j)) ^ 2 : ℝ) : EReal) := by rfl

/-- Squared Euclidean-norm representation
$f(\mathbf{z}) = \|[\mathbf{1} - \mathbf{y} \odot \mathbf{z}]_+\|_2^2$ of `squaredHingeLoss`. -/
theorem squaredHingeLoss_eq_norm_sq {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    squaredHingeLoss y z =
      ((‖WithLp.toLp 2 (fun j : Fin m ↦ max 0 (1 - y j * z j))‖ ^ 2 : ℝ) : EReal) := by
  rw [squaredHingeLoss_def, EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

@[simp, grind =]
theorem toReal_squaredHingeLoss {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    (squaredHingeLoss y z).toReal = ∑ j : Fin m, (max 0 (1 - y j * z j)) ^ 2 := by
  simp [squaredHingeLoss_def]

/-- `squaredHingeLoss` never takes the value `⊤`. -/
@[simp]
theorem squaredHingeLoss_ne_top {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    squaredHingeLoss y z ≠ ⊤ :=
  EReal.coe_ne_top _

@[simp]
theorem squaredHingeLoss_ne_bot {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    squaredHingeLoss y z ≠ ⊥ :=
  EReal.coe_ne_bot _

/-- `squaredHingeLoss` is everywhere nonnegative. -/
theorem squaredHingeLoss_nonneg {m : ℕ} (y z : EuclideanSpace ℝ (Fin m)) :
    0 ≤ squaredHingeLoss y z := by
  rw [squaredHingeLoss_def, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

private lemma continuous_squaredHingeLoss_real {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦
      ∑ j : Fin m, (max 0 (1 - y j * z j)) ^ 2) := by
  refine continuous_sum_finset Finset.univ fun j _ ↦ ?_
  have hcoord : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ z j) :=
    (PiLp.continuous_apply 2 _ j).comp continuous_id
  exact (continuous_const.max (continuous_const.sub (continuous_const.mul hcoord))).pow 2

/-- `squaredHingeLoss y` is continuous into `EReal`. -/
theorem continuous_squaredHingeLoss {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    Continuous (squaredHingeLoss y) :=
  continuous_coe_real_ereal.comp (continuous_squaredHingeLoss_real y)

/-- `squaredHingeLoss y` is proper, lower semicontinuous, and convex (`InGamma0`). -/
theorem inGamma0_squaredHingeLoss {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    InGamma0 (squaredHingeLoss y) := by
  refine inGamma0_coe_of_continuous_convexOn (continuous_squaredHingeLoss_real y) ?_
  refine convexOn_univ_sum Finset.univ fun j _ ↦ ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have haff : 1 - y j * (a * z₁ j + b * z₂ j) =
      a * (1 - y j * z₁ j) + b * (1 - y j * z₂ j) := by
    calc
      1 - y j * (a * z₁ j + b * z₂ j) = (a + b) - y j * (a * z₁ j + b * z₂ j) := by rw [hab]
      _ = a * (1 - y j * z₁ j) + b * (1 - y j * z₂ j) := by ring
  rw [haff]
  exact convexOn_posPart_sq.2 (mem_univ _) (mem_univ _) ha hb hab

end Losses

/-! ### 2. Section 4 concrete perturbation penalties and hypotheses `(H₂)`–`(H₄)` -/

section Penalties

private lemma inGamma0_add_indicator_abs_le {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hconv : ConvexOn ℝ Set.univ φ) {M : ℝ} (hM : 0 ≤ M) :
    InGamma0
      (fun t : ℝ ↦ (φ t : EReal) + TauCeti.erealIndicator {x : ℝ | |x| ≤ M} t) := by
  classical
  set S : Set ℝ := {x : ℝ | |x| ≤ M}
  have hite_pt : ∀ t : ℝ,
      (φ t : EReal) + TauCeti.erealIndicator S t = if t ∈ S then (φ t : EReal) else ⊤ := by
    intro t
    by_cases ht : t ∈ S <;> simp [ht]
  rw [inGamma0_iff]
  refine ⟨⟨fun t ↦ ?_, 0, ?_⟩, ?_, ?_⟩
  · dsimp only
    rw [hite_pt]
    by_cases ht : t ∈ S <;> simp [ht]
  · dsimp only
    rw [hite_pt]
    have h0 : (0 : ℝ) ∈ S := by simp [S, hM]
    simp [h0]
  · have hlsc1 : LowerSemicontinuous (fun t : ℝ ↦ (φ t : EReal)) :=
      (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
    have hlsc2 : LowerSemicontinuous (TauCeti.erealIndicator S) :=
      TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr
        (isClosed_le continuous_abs continuous_const)
    exact hlsc1.add' hlsc2 fun t ↦
      EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  · simp_rw [hite_pt]
    rw [← TauCeti.convexOn_iff_convex_epigraph_ite]
    have hS_conv : Convex ℝ S := by
      have hS_eq : S = Set.Icc (-M) M := by
        ext t
        simp [S, abs_le]
      rw [hS_eq]
      exact convex_Icc (-M) M
    exact hconv.subset (subset_univ S) hS_conv

private lemma accPt_zero_abs_le {M : ℝ} (hM : 0 < M) :
    AccPt (0 : ℝ) (𝓟 {t : ℝ | |t| ≤ M}) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨min (ε / 2) M, ⟨hball ?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hε) hM)]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  · simp only [mem_ofPred_eq, abs_of_pos (lt_min (half_pos hε) hM)]
    exact min_le_right _ _
  · exact (lt_min (half_pos hε) hM).ne'

/-- Big-$M$ box indicator penalty $h(t) = \eta(|t| \le M)$. -/
def boxPenalty (M : ℝ) (t : ℝ) : EReal :=
  TauCeti.erealIndicator {x : ℝ | |x| ≤ M} t

/-- Defining formula of `boxPenalty`. -/
theorem boxPenalty_def (M t : ℝ) :
    boxPenalty M t = TauCeti.erealIndicator {x : ℝ | |x| ≤ M} t := by rfl

/-- Evaluation of `boxPenalty` when `|t| ≤ M`. -/
@[grind =]
theorem boxPenalty_of_abs_le {M t : ℝ} (h : |t| ≤ M) :
    boxPenalty M t = 0 := by
  simp [boxPenalty_def, h]

/-- Evaluation of `boxPenalty` when `M < |t|`. -/
@[simp, grind =]
theorem boxPenalty_of_lt_abs {M t : ℝ} (h : M < |t|) :
    boxPenalty M t = ⊤ := by
  rw [boxPenalty_def, TauCeti.erealIndicator_of_notMem]
  simpa using h

@[simp]
theorem boxPenalty_ne_bot (M t : ℝ) : boxPenalty M t ≠ ⊥ := by
  simp [boxPenalty_def]

/-- Effective domain of `boxPenalty M`. -/
theorem setOf_boxPenalty_ne_top (M : ℝ) :
    {t : ℝ | boxPenalty M t ≠ ⊤} = {t : ℝ | |t| ≤ M} := by
  ext t
  simp [boxPenalty_def]

/-- Normalization at zero for `boxPenalty`: when `0 ≤ M`, `boxPenalty M 0 = 0`. -/
@[simp]
theorem boxPenalty_zero_of_nonneg {M : ℝ} (hM : 0 ≤ M) :
    boxPenalty M 0 = 0 :=
  boxPenalty_of_abs_le (by simpa using hM)

/-- Proper, closed, convex regularity for `boxPenalty`: when `0 ≤ M`, `boxPenalty M` satisfies
`InGamma0`. -/
theorem inGamma0_boxPenalty {M : ℝ} (hM : 0 ≤ M) :
    InGamma0 (boxPenalty M) := by
  have heq : boxPenalty M =
      fun t : ℝ ↦ ((0 : ℝ) : EReal) + TauCeti.erealIndicator {x : ℝ | |x| ≤ M} t := by
    ext t
    simp [boxPenalty_def]
  rw [heq]
  exact inGamma0_add_indicator_abs_le continuous_const (convexOn_const 0 convex_univ) hM

/-- Accumulation-point property at zero for `boxPenalty`: when `0 < M`, `0` is an accumulation
point of the effective domain of `boxPenalty M`. -/
theorem accPt_zero_dom_boxPenalty {M : ℝ} (hM : 0 < M) :
    AccPt (0 : ℝ) (𝓟 {t : ℝ | boxPenalty M t ≠ ⊤}) := by
  rw [setOf_boxPenalty_ne_top]
  exact accPt_zero_abs_le hM

/-- Bounded $\ell_1$ perturbation penalty $h(t) = \alpha |t| + \eta(|t| \le M)$. -/
def boxL1Penalty (alpha M : ℝ) (t : ℝ) : EReal :=
  ((alpha * |t| : ℝ) : EReal) + TauCeti.erealIndicator {x : ℝ | |x| ≤ M} t

/-- Defining formula of `boxL1Penalty`. -/
theorem boxL1Penalty_def (alpha M t : ℝ) :
    boxL1Penalty alpha M t =
      ((alpha * |t| : ℝ) : EReal) + TauCeti.erealIndicator {x : ℝ | |x| ≤ M} t := by rfl

/-- Evaluation of `boxL1Penalty` when `|t| ≤ M`. -/
@[grind =]
theorem boxL1Penalty_of_abs_le (alpha : ℝ) {M t : ℝ} (h : |t| ≤ M) :
    boxL1Penalty alpha M t = ((alpha * |t| : ℝ) : EReal) := by
  simp [boxL1Penalty_def, h]

/-- Evaluation of `boxL1Penalty` when `M < |t|`. -/
@[simp, grind =]
theorem boxL1Penalty_of_lt_abs (alpha : ℝ) {M t : ℝ} (h : M < |t|) :
    boxL1Penalty alpha M t = ⊤ := by
  have hnot : t ∉ {x : ℝ | |x| ≤ M} := by simpa using h
  rw [boxL1Penalty_def, TauCeti.erealIndicator_of_notMem hnot,
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

@[simp]
theorem boxL1Penalty_ne_bot (alpha M t : ℝ) : boxL1Penalty alpha M t ≠ ⊥ := by
  rw [boxL1Penalty_def, ne_eq, EReal.add_eq_bot_iff, not_or]
  exact ⟨EReal.coe_ne_bot _, TauCeti.erealIndicator_ne_bot _ _⟩

/-- Effective domain of `boxL1Penalty alpha M`. -/
theorem setOf_boxL1Penalty_ne_top (alpha M : ℝ) :
    {t : ℝ | boxL1Penalty alpha M t ≠ ⊤} = {t : ℝ | |t| ≤ M} := by
  ext t
  by_cases ht : |t| ≤ M
  · simp only [mem_ofPred_eq, ht, iff_true]
    rw [boxL1Penalty_of_abs_le alpha ht]
    exact EReal.coe_ne_top _
  · simp only [mem_ofPred_eq, ht, iff_false, not_not]
    exact boxL1Penalty_of_lt_abs alpha (lt_of_not_ge ht)

/-- Normalization at zero for `boxL1Penalty`: when `0 ≤ M`, `boxL1Penalty alpha M 0 = 0`. -/
@[simp]
theorem boxL1Penalty_zero_of_nonneg (alpha : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    boxL1Penalty alpha M 0 = 0 := by
  have h0 : |(0 : ℝ)| ≤ M := by simpa using hM
  rw [boxL1Penalty_of_abs_le alpha h0]
  simp

/-- Proper, closed, convex regularity for `boxL1Penalty`: when `0 ≤ alpha` and `0 ≤ M`,
`boxL1Penalty alpha M` satisfies `InGamma0`. -/
theorem inGamma0_boxL1Penalty {alpha M : ℝ} (halpha : 0 ≤ alpha) (hM : 0 ≤ M) :
    InGamma0 (boxL1Penalty alpha M) := by
  refine inGamma0_add_indicator_abs_le (φ := fun t ↦ alpha * |t|)
    (continuous_const.mul continuous_abs) ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩ hM
  simp only [smul_eq_mul]
  have htri : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc
      |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc
    alpha * |a * x + b * y| ≤ alpha * (a * |x| + b * |y|) :=
      mul_le_mul_of_nonneg_left htri halpha
    _ = a * (alpha * |x|) + b * (alpha * |y|) := by ring

/-- Accumulation-point property at zero for `boxL1Penalty`: when `0 < M`, `0` is an accumulation
point of the effective domain of `boxL1Penalty alpha M`. -/
theorem accPt_zero_dom_boxL1Penalty (alpha : ℝ) {M : ℝ} (hM : 0 < M) :
    AccPt (0 : ℝ) (𝓟 {t : ℝ | boxL1Penalty alpha M t ≠ ⊤}) := by
  rw [setOf_boxL1Penalty_ne_top]
  exact accPt_zero_abs_le hM

/-- Bounded $\ell_2$ perturbation penalty $h(t) = \alpha |t|^2 + \eta(|t| \le M)$. -/
def boxL2Penalty (alpha M : ℝ) (t : ℝ) : EReal :=
  ((alpha * |t| ^ 2 : ℝ) : EReal) + TauCeti.erealIndicator {x : ℝ | |x| ≤ M} t

/-- Defining formula of `boxL2Penalty`. -/
theorem boxL2Penalty_def (alpha M t : ℝ) :
    boxL2Penalty alpha M t =
      ((alpha * |t| ^ 2 : ℝ) : EReal) + TauCeti.erealIndicator {x : ℝ | |x| ≤ M} t := by rfl

/-- Evaluation of `boxL2Penalty` when `|t| ≤ M`. -/
@[grind =]
theorem boxL2Penalty_of_abs_le (alpha : ℝ) {M t : ℝ} (h : |t| ≤ M) :
    boxL2Penalty alpha M t = ((alpha * |t| ^ 2 : ℝ) : EReal) := by
  simp [boxL2Penalty_def, h]

/-- Evaluation of `boxL2Penalty` when `M < |t|`. -/
@[simp, grind =]
theorem boxL2Penalty_of_lt_abs (alpha : ℝ) {M t : ℝ} (h : M < |t|) :
    boxL2Penalty alpha M t = ⊤ := by
  have hnot : t ∉ {x : ℝ | |x| ≤ M} := by simpa using h
  rw [boxL2Penalty_def, TauCeti.erealIndicator_of_notMem hnot,
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

@[simp]
theorem boxL2Penalty_ne_bot (alpha M t : ℝ) : boxL2Penalty alpha M t ≠ ⊥ := by
  rw [boxL2Penalty_def, ne_eq, EReal.add_eq_bot_iff, not_or]
  exact ⟨EReal.coe_ne_bot _, TauCeti.erealIndicator_ne_bot _ _⟩

/-- Effective domain of `boxL2Penalty alpha M`. -/
theorem setOf_boxL2Penalty_ne_top (alpha M : ℝ) :
    {t : ℝ | boxL2Penalty alpha M t ≠ ⊤} = {t : ℝ | |t| ≤ M} := by
  ext t
  by_cases ht : |t| ≤ M
  · simp only [mem_ofPred_eq, ht, iff_true]
    rw [boxL2Penalty_of_abs_le alpha ht]
    exact EReal.coe_ne_top _
  · simp only [mem_ofPred_eq, ht, iff_false, not_not]
    exact boxL2Penalty_of_lt_abs alpha (lt_of_not_ge ht)

/-- Normalization at zero for `boxL2Penalty`: when `0 ≤ M`, `boxL2Penalty alpha M 0 = 0`. -/
@[simp]
theorem boxL2Penalty_zero_of_nonneg (alpha : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    boxL2Penalty alpha M 0 = 0 := by
  have h0 : |(0 : ℝ)| ≤ M := by simpa using hM
  rw [boxL2Penalty_of_abs_le alpha h0]
  simp

/-- Proper, closed, convex regularity for `boxL2Penalty`: when `0 ≤ alpha` and `0 ≤ M`,
`boxL2Penalty alpha M` satisfies `InGamma0`. -/
theorem inGamma0_boxL2Penalty {alpha M : ℝ} (halpha : 0 ≤ alpha) (hM : 0 ≤ M) :
    InGamma0 (boxL2Penalty alpha M) := by
  refine inGamma0_add_indicator_abs_le (φ := fun t ↦ alpha * |t| ^ 2)
    (continuous_const.mul (continuous_abs.pow 2)) ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩ hM
  simp only [smul_eq_mul, sq_abs]
  have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    conv_lhs => rw [← mul_one (a * x ^ 2), ← mul_one (b * y ^ 2), ← hab]
    ring
  have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  calc
    alpha * (a * x + b * y) ^ 2 ≤ alpha * (a * x ^ 2 + b * y ^ 2) :=
      mul_le_mul_of_nonneg_left hsq halpha
    _ = a * (alpha * x ^ 2) + b * (alpha * y ^ 2) := by ring

/-- Accumulation-point property at zero for `boxL2Penalty`: when `0 < M`, `0` is an accumulation
point of the effective domain of `boxL2Penalty alpha M`. -/
theorem accPt_zero_dom_boxL2Penalty (alpha : ℝ) {M : ℝ} (hM : 0 < M) :
    AccPt (0 : ℝ) (𝓟 {t : ℝ | boxL2Penalty alpha M t ≠ ⊤}) := by
  rw [setOf_boxL2Penalty_ne_top]
  exact accPt_zero_abs_le hM

end Penalties

end Papers.arxiv_2406_03504

end
