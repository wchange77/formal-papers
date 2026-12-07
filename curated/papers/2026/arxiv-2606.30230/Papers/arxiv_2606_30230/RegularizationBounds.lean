

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted from Floor van Maarschalkerwaart et al. (https://arxiv.org/abs/2606.30230); copyright
   (c) 2026 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md.
-/

public import Papers.arxiv_2606_30230.ConditionalWasserstein
public import Papers.arxiv_2606_30230.Defs
/-!
# Explicit Regularization Bounds for Structured Distributionally Robust Optimization
This module formalizes Section 4 (`Sections/Regularization.tex`)
and the compact-subset specialization of Remark `\label{rem:strong-duality}` (`Strong_duality.tex`)
of Floor van Maarschalkerwaart, Subhadip Mukherjee, Christoph Brune, and Marcello Carioni,
*A Distributionally Robust Framework for Learned Reconstructions in Inverse Problems*
(`arXiv:2606.30230`).

## Main declarations

- **Canonical Euclidean loss and squared transport costs**: `OptimalTransport.euclideanReconLoss`,
  `OptimalTransport.euclideanReconLoss_def`, `OptimalTransport.euclideanReconLoss_mk`,
  `OptimalTransport.euclideanReconLoss_nonneg`, `OptimalTransport.continuous_euclideanReconLoss`,
  `OptimalTransport.prodEuclideanSqCost`, `OptimalTransport.prodEuclideanSqCost_def`,
  `OptimalTransport.prodEuclideanSqCost_mk`, `OptimalTransport.prodEuclideanSqCost_nonneg`,
  `OptimalTransport.prodEuclideanSqCost_self`, `OptimalTransport.continuous_prodEuclideanSqCost`,
  `OptimalTransport.euclideanFiberSqCost`, `OptimalTransport.euclideanFiberSqCost_def`,
  `OptimalTransport.euclideanFiberSqCost_mk`, `OptimalTransport.euclideanFiberSqCost_nonneg`,
  `OptimalTransport.euclideanFiberSqCost_self`, `OptimalTransport.continuous_euclideanFiberSqCost`.
- **Dual-potential quadratic bounds and scalar optimization**:
  `OptimalTransport.quadLoss_sub_mul_jointCost_le`,
  `OptimalTransport.quadLoss_sub_mul_condYXCost_le`,
  `OptimalTransport.quadLoss_sub_mul_condXYCost_le`,
  `OptimalTransport.lambda_mul_add_div_minimizer`, `OptimalTransport.isGLB_lambda_mul_add_div`,
  `OptimalTransport.sInf_lambda_mul_add_div`.
- **Ball nonemptiness and second-moment integrability**:
  `OptimalTransport.isKernelInFamily_univ_id`, `OptimalTransport.isKernelInFamily_condYGivenX_id`,
  `OptimalTransport.isKernelInFamily_condXGivenY_id`,
  `OptimalTransport.kernelId_mem_structuredWdroBall`,
  `OptimalTransport.structuredWdroBall_univ_nonempty`,
  `OptimalTransport.structuredWdroBall_condYGivenX_nonempty`,
  `OptimalTransport.structuredWdroBall_condXGivenY_nonempty`,
  `OptimalTransport.integrable_euclideanReconLoss_of_lipschitz`.
- **Explicit worst-case risk upper bounds on $\mathbb{R}^n \times \mathbb{R}^m$**:
  `OptimalTransport.structuredWdroPrimalReal_joint_le`,
  `OptimalTransport.sInf_structuredWdroPrimalReal_joint_le`,
  `OptimalTransport.structuredWdroPrimalReal_condYX_le`,
  `OptimalTransport.sInf_structuredWdroPrimalReal_condYX_le`, `OptimalTransport.bkmCondWdroBall`,
  `OptimalTransport.bkmCondWdroPrimalReal`,
  `OptimalTransport.bkmCondWdroBall_eq_structuredWdroBall`,
  `OptimalTransport.bkmCondWdroPrimalReal_eq_structuredWdroPrimalReal`,
  `OptimalTransport.bkm_condCost_primal_le`, `OptimalTransport.sInf_bkm_condCost_primal_le`,
  `OptimalTransport.structuredWdroPrimalReal_condXY_le_of_integrable`,
  `OptimalTransport.structuredWdroPrimalReal_condXY_le`,
  `OptimalTransport.sInf_structuredWdroPrimalReal_condXY_le`.
- **Compact Euclidean subset specializations and non-vacuity witness**:
  `OptimalTransport.structuredWdroPrimalReal_joint_le_euclideanSubset`,
  `OptimalTransport.sInf_structuredWdroPrimalReal_joint_le_euclideanSubset`,
  `OptimalTransport.structuredWdroPrimalReal_condYX_le_euclideanSubset`,
  `OptimalTransport.sInf_structuredWdroPrimalReal_condYX_le_euclideanSubset`,
  `OptimalTransport.bkm_condCost_primal_le_euclideanSubset`,
  `OptimalTransport.sInf_bkm_condCost_primal_le_euclideanSubset`,
  `OptimalTransport.condWasserstein_kernelPushforward_le_of_mem_bkmCondWdroBall_euclideanSubset`,
  `OptimalTransport.structuredWdroPrimalReal_condXY_le_euclideanSubset`,
  `OptimalTransport.sInf_structuredWdroPrimalReal_condXY_le_euclideanSubset`,
  `OptimalTransport.nondegenerate_regularizationBounds_witness`.

## Source correspondence

- `Sections/Regularization.tex`:
  - Euclidean loss and cost (`lines 1–2`): `OptimalTransport.euclideanReconLoss`,
    `OptimalTransport.prodEuclideanSqCost`, `OptimalTransport.euclideanFiberSqCost`.
  - $P(S)$ bound (`\label{th:explicit-p(s)}`, `\label{eq:phi-p(s)-bound}`, `lines 7–28`):
    `OptimalTransport.quadLoss_sub_mul_jointCost_le`, `OptimalTransport.isGLB_lambda_mul_add_div`,
    `OptimalTransport.structuredWdroPrimalReal_joint_le`,
    `OptimalTransport.sInf_structuredWdroPrimalReal_joint_le`.
  - $P(Y|X)$ bound (`\label{th:explicit-p(Y|X)}`, `\label{eq:phi-Y|X-bound}`,
    `\label{eq:bound-y|x-lambda}`, `lines 56–90`):
    `OptimalTransport.quadLoss_sub_mul_condYXCost_le`,
    `OptimalTransport.structuredWdroPrimalReal_condYX_le`,
    `OptimalTransport.sInf_structuredWdroPrimalReal_condYX_le`.
  - Blanchet–Kang–Murthy $c_{Y|X}$ equivalence (`\label{eq:cond-cost}`, `lines 120–127`):
    `OptimalTransport.bkmCondWdroBall`, `OptimalTransport.bkmCondWdroBall_eq_structuredWdroBall`,
    `OptimalTransport.bkm_condCost_primal_le`, `OptimalTransport.sInf_bkm_condCost_primal_le`.
  - $P(X|Y)$ bound (`lines 154–160`): `OptimalTransport.quadLoss_sub_mul_condXYCost_le`,
    `OptimalTransport.structuredWdroPrimalReal_condXY_le`,
    `OptimalTransport.sInf_structuredWdroPrimalReal_condXY_le`.
- `Sections/Strong_duality.tex` (`\label{rem:strong-duality}`,
  `lines 74–76`): compact Euclidean subset specializations `*_euclideanSubset`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_30230

namespace OptimalTransport

/-! ### Canonical Euclidean loss and squared transport costs -/

section EuclideanCosts

/-- Squared Euclidean reconstruction loss $\ell(x, y, G) = \|G(y) - x\|_2^2$ for a reconstruction
operator $G : \mathbb{R}^m \to \mathbb{R}^n$ at $(x, y) \in \mathbb{R}^n \times \mathbb{R}^m$. -/
def euclideanReconLoss {n m : ℕ}
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : ℝ := ‖G s.2 - s.1‖ ^ 2

/-- Definitional formula for `OptimalTransport.euclideanReconLoss`. -/
theorem euclideanReconLoss_def {n m : ℕ} (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    euclideanReconLoss G s = ‖G s.2 - s.1‖ ^ 2 := rfl

/-- Evaluation of `OptimalTransport.euclideanReconLoss` on a pair $(x, y)$. -/
@[simp, grind =]
theorem euclideanReconLoss_mk {n m : ℕ} (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    euclideanReconLoss G (x, y) = ‖G y - x‖ ^ 2 := rfl

/-- Nonnegativity of `OptimalTransport.euclideanReconLoss`. -/
theorem euclideanReconLoss_nonneg {n m : ℕ}
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : 0 ≤ euclideanReconLoss G s :=
  sq_nonneg _

/-- Continuity of `OptimalTransport.euclideanReconLoss` whenever $G$ is continuous. -/
theorem continuous_euclideanReconLoss {n m : ℕ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hG : Continuous G) :
    Continuous (euclideanReconLoss G) := ((hG.comp continuous_snd).sub continuous_fst).norm.pow 2

/-- Squared $\ell_2$ joint transportation cost
$c_{X \times Y}((x, y), (u, v)) = \|u - x\|_2^2 + \|v - y\|_2^2$ on
$\mathbb{R}^n \times \mathbb{R}^m$. -/
def prodEuclideanSqCost {n m : ℕ}
    (p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) : ℝ :=
  ‖p.2.1 - p.1.1‖ ^ 2 + ‖p.2.2 - p.1.2‖ ^ 2

/-- Definitional formula for `OptimalTransport.prodEuclideanSqCost`. -/
theorem prodEuclideanSqCost_def {n m : ℕ}
    (p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    prodEuclideanSqCost p = ‖p.2.1 - p.1.1‖ ^ 2 + ‖p.2.2 - p.1.2‖ ^ 2 := rfl

/-- Evaluation of `OptimalTransport.prodEuclideanSqCost` on paired coordinates $((x, y), (u, v))$.
-/
@[simp, grind =]
theorem prodEuclideanSqCost_mk {n m : ℕ}
    (x u : EuclideanSpace ℝ (Fin n)) (y v : EuclideanSpace ℝ (Fin m)) :
    prodEuclideanSqCost ((x, y), (u, v)) = ‖u - x‖ ^ 2 + ‖v - y‖ ^ 2 := rfl

/-- Nonnegativity of `OptimalTransport.prodEuclideanSqCost`. -/
theorem prodEuclideanSqCost_nonneg {n m : ℕ}
    (p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    0 ≤ prodEuclideanSqCost p := by rw [prodEuclideanSqCost_def]; positivity

/-- Diagonal vanishing of `OptimalTransport.prodEuclideanSqCost`. -/
@[simp]
theorem prodEuclideanSqCost_self {n m : ℕ}
    (s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    prodEuclideanSqCost (s, s) = 0 := by rw [prodEuclideanSqCost_def]; simp

/-- Continuity of `OptimalTransport.prodEuclideanSqCost`. -/
theorem continuous_prodEuclideanSqCost {n m : ℕ} :
    Continuous (prodEuclideanSqCost (n := n) (m := m)) :=
  (((continuous_fst.comp continuous_snd).sub (continuous_fst.comp continuous_fst)).norm.pow 2).add
    (((continuous_snd.comp continuous_snd).sub (continuous_snd.comp continuous_fst)).norm.pow 2)

/-- Squared Euclidean fiber cost $c_Y(y, v) = \|y - v\|_2^2$ on $\mathbb{R}^d$. -/
def euclideanFiberSqCost {d : ℕ} (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖p.1 - p.2‖ ^ 2

/-- Definitional formula for `OptimalTransport.euclideanFiberSqCost`. -/
theorem euclideanFiberSqCost_def {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    euclideanFiberSqCost p = ‖p.1 - p.2‖ ^ 2 := rfl

/-- Evaluation of `OptimalTransport.euclideanFiberSqCost` on a pair $(y, v)$. -/
@[simp, grind =]
theorem euclideanFiberSqCost_mk {d : ℕ} (y v : EuclideanSpace ℝ (Fin d)) :
    euclideanFiberSqCost (y, v) = ‖y - v‖ ^ 2 := rfl

/-- Nonnegativity of `OptimalTransport.euclideanFiberSqCost`. -/
theorem euclideanFiberSqCost_nonneg {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : 0 ≤ euclideanFiberSqCost p :=
  sq_nonneg _

/-- Diagonal vanishing of `OptimalTransport.euclideanFiberSqCost`. -/
theorem euclideanFiberSqCost_self {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    euclideanFiberSqCost (y, y) = 0 := by rw [euclideanFiberSqCost_def]; simp

/-- Continuity of `OptimalTransport.euclideanFiberSqCost`. -/
theorem continuous_euclideanFiberSqCost {d : ℕ} : Continuous (euclideanFiberSqCost (d := d)) :=
  (continuous_fst.sub continuous_snd).norm.pow 2

end EuclideanCosts

/-! ### Dual-potential bounds and scalar optimization -/

section DualPotentialBounds

private lemma sq_add_mul_sub_mul_sq_le {a t L lam : ℝ} (hL : 0 ≤ L) (hlam : L < lam) :
    (a + Real.sqrt L * t) ^ 2 - lam * t ^ 2 ≤ (lam / (lam - L)) * a ^ 2 := by
  have hpos : 0 < lam - L := sub_pos.mpr hlam
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  have hLsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL
  have hsq : 0 ≤ (Real.sqrt L * a - (lam - L) * t) ^ 2 := sq_nonneg _
  have hid : ((a + Real.sqrt L * t) ^ 2 - lam * t ^ 2) * (lam - L) =
      lam * a ^ 2 - (Real.sqrt L * a - (lam - L) * t) ^ 2 := by
    calc ((a + Real.sqrt L * t) ^ 2 - lam * t ^ 2) * (lam - L)
      _ = (a ^ 2 + 2 * a * Real.sqrt L * t + Real.sqrt L ^ 2 * t ^ 2 - lam * t ^ 2) *
          (lam - L) := by ring
      _ = (a ^ 2 + 2 * a * Real.sqrt L * t + L * t ^ 2 - lam * t ^ 2) * (lam - L) := by rw [hLsq]
      _ = lam * a ^ 2 - (Real.sqrt L ^ 2 * a ^ 2 - 2 * Real.sqrt L * (lam - L) * a * t +
          (lam - L) ^ 2 * t ^ 2) := by rw [hLsq]; ring
      _ = lam * a ^ 2 - (Real.sqrt L * a - (lam - L) * t) ^ 2 := by ring
  linarith

private lemma quadLoss_sub_mul_jointCost_le_of_bound {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {L_G : ℝ} (hL_nn : 0 ≤ L_G) {lam : ℝ} (hlam : 1 + L_G ^ 2 < lam)
    {x u gx gv : E} {y v : F} (hG : ‖gv - gx‖ ≤ L_G * ‖v - y‖) :
    ‖gv - u‖ ^ 2 - lam * (‖u - x‖ ^ 2 + ‖v - y‖ ^ 2) ≤
      (lam / (lam - (1 + L_G ^ 2))) * ‖gx - x‖ ^ 2 := by
  let L : ℝ := 1 + L_G ^ 2
  let t : ℝ := Real.sqrt (‖u - x‖ ^ 2 + ‖v - y‖ ^ 2)
  have hL : 0 ≤ L := by positivity
  have ht_sq : t ^ 2 = ‖u - x‖ ^ 2 + ‖v - y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have htri : ‖gv - u‖ ≤ ‖gx - x‖ + (L_G * ‖v - y‖ + ‖u - x‖) := by
    rw [show gv - u = (gx - x) + (gv - gx) - (u - x) by abel]
    linarith [norm_sub_le ((gx - x) + (gv - gx)) (u - x), norm_add_le (gx - x) (gv - gx)]
  have hcs : L_G * ‖v - y‖ + ‖u - x‖ ≤ Real.sqrt L * t := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt hL, ht_sq]
    have hdiff : 0 ≤ (L_G * ‖u - x‖ - ‖v - y‖) ^ 2 := sq_nonneg _
    dsimp only [L]; linarith
  have hnorm : ‖gv - u‖ ≤ ‖gx - x‖ + Real.sqrt L * t := by linarith
  have hsq_le : ‖gv - u‖ ^ 2 ≤ (‖gx - x‖ + Real.sqrt L * t) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc ‖gv - u‖ ^ 2 - lam * (‖u - x‖ ^ 2 + ‖v - y‖ ^ 2)
    _ ≤ (‖gx - x‖ + Real.sqrt L * t) ^ 2 - lam * t ^ 2 := by rw [← ht_sq]; linarith
    _ ≤ (lam / (lam - L)) * ‖gx - x‖ ^ 2 := sq_add_mul_sub_mul_sq_le hL hlam

private lemma quadLoss_sub_mul_condYXCost_le_of_bound {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {L_G : ℝ} (hL_nn : 0 ≤ L_G) {lam : ℝ} (hlam : L_G ^ 2 < lam)
    {x gx gv : E} {y v : F} (hG : ‖gv - gx‖ ≤ L_G * ‖y - v‖) :
    ‖gv - x‖ ^ 2 - lam * ‖y - v‖ ^ 2 ≤ (lam / (lam - L_G ^ 2)) * ‖gx - x‖ ^ 2 := by
  have hnorm : ‖gv - x‖ ≤ ‖gx - x‖ + Real.sqrt (L_G ^ 2) * ‖y - v‖ := by
    rw [show gv - x = (gx - x) + (gv - gx) by abel, Real.sqrt_sq hL_nn]
    linarith [norm_add_le (gx - x) (gv - gx)]
  have hsq_le : ‖gv - x‖ ^ 2 ≤ (‖gx - x‖ + Real.sqrt (L_G ^ 2) * ‖y - v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc ‖gv - x‖ ^ 2 - lam * ‖y - v‖ ^ 2
    _ ≤ (‖gx - x‖ + Real.sqrt (L_G ^ 2) * ‖y - v‖) ^ 2 - lam * ‖y - v‖ ^ 2 := by linarith
    _ ≤ (lam / (lam - L_G ^ 2)) * ‖gx - x‖ ^ 2 := sq_add_mul_sub_mul_sq_le (sq_nonneg _) hlam

/-- Pointwise dual-potential quadratic bound for joint $P(X \times Y)$ perturbations: if $G$ is
$L_G$-Lipschitz and $\lambda > 1 + L_G^2$, then
$\|G(v) - u\|^2 - \lambda (\|u - x\|^2 + \|v - y\|^2) \le
\frac{\lambda}{\lambda - (1 + L_G^2)} \|G(y) - x\|^2$. -/
theorem quadLoss_sub_mul_jointCost_le {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {G : F → E} {L_G : ℝ≥0} (hG : LipschitzWith L_G G)
    {lam : ℝ} (hlam : 1 + (L_G : ℝ) ^ 2 < lam) (x : E) (y : F) (u : E) (v : F) :
    ‖G v - u‖ ^ 2 - lam * (‖u - x‖ ^ 2 + ‖v - y‖ ^ 2) ≤
      (lam / (lam - (1 + (L_G : ℝ) ^ 2))) * ‖G y - x‖ ^ 2 :=
  quadLoss_sub_mul_jointCost_le_of_bound L_G.coe_nonneg hlam
    (by simpa only [dist_eq_norm] using hG.dist_le_mul v y)

/-- Pointwise dual-potential quadratic bound for conditional $P(Y|X)$ perturbations: if $G$ is
$L_G$-Lipschitz and $\lambda > L_G^2$, then
$\|G(v) - x\|^2 - \lambda \|y - v\|^2 \le \frac{\lambda}{\lambda - L_G^2} \|G(y) - x\|^2$. -/
theorem quadLoss_sub_mul_condYXCost_le {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {G : F → E} {L_G : ℝ≥0} (hG : LipschitzWith L_G G)
    {lam : ℝ} (hlam : (L_G : ℝ) ^ 2 < lam) (x : E) (y v : F) :
    ‖G v - x‖ ^ 2 - lam * ‖y - v‖ ^ 2 ≤
      (lam / (lam - (L_G : ℝ) ^ 2)) * ‖G y - x‖ ^ 2 :=
  quadLoss_sub_mul_condYXCost_le_of_bound L_G.coe_nonneg hlam
    (by simpa only [dist_eq_norm, norm_sub_rev] using hG.dist_le_mul v y)

/-- Pointwise dual-potential quadratic bound for conditional $P(X|Y)$ perturbations: if
$\lambda > 1$, then
$\|G(y) - u\|^2 - \lambda \|x - u\|^2 \le \frac{\lambda}{\lambda - 1} \|G(y) - x\|^2$. -/
theorem quadLoss_sub_mul_condXYCost_le {E F : Type*} [SeminormedAddCommGroup E]
    (G : F → E) {lam : ℝ} (hlam : 1 < lam) (x : E) (y : F) (u : E) :
    ‖G y - u‖ ^ 2 - lam * ‖x - u‖ ^ 2 ≤ (lam / (lam - 1)) * ‖G y - x‖ ^ 2 := by
  have hnorm : ‖G y - u‖ ≤ ‖G y - x‖ + Real.sqrt 1 * ‖x - u‖ := by
    rw [show G y - u = (G y - x) + (x - u) by abel, Real.sqrt_one, one_mul]
    exact norm_add_le _ _
  have hsq_le : ‖G y - u‖ ^ 2 ≤ (‖G y - x‖ + Real.sqrt 1 * ‖x - u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc ‖G y - u‖ ^ 2 - lam * ‖x - u‖ ^ 2
    _ ≤ (‖G y - x‖ + Real.sqrt 1 * ‖x - u‖) ^ 2 - lam * ‖x - u‖ ^ 2 := by linarith
    _ ≤ (lam / (lam - 1)) * ‖G y - x‖ ^ 2 := sq_add_mul_sub_mul_sq_le zero_le_one hlam

/-- Exact optimal dual multiplier $\lambda^* = L + \sqrt{L R / \varepsilon}$ and attainment of
$(\sqrt{R} + \sqrt{\varepsilon L})^2$ when $L, R, \varepsilon > 0$. -/
theorem lambda_mul_add_div_minimizer {L R ε : ℝ} (hL : 0 < L) (hR : 0 < R) (hε : 0 < ε) :
    let lam := L + Real.sqrt (L * R / ε)
    L < lam ∧ lam * ε + (lam / (lam - L)) * R = (Real.sqrt R + Real.sqrt (ε * L)) ^ 2 := by
  intro lam
  have hδ : 0 < Real.sqrt (L * R / ε) := Real.sqrt_pos.mpr (by positivity)
  have hlam_sub : lam - L = Real.sqrt (L * R / ε) := by dsimp only [lam]; ring
  have hδ_sq : Real.sqrt (L * R / ε) ^ 2 = L * R / ε := Real.sq_sqrt (by positivity)
  have hprod : Real.sqrt R * Real.sqrt (ε * L) = Real.sqrt (L * R / ε) * ε := by
    have h1 : Real.sqrt R * Real.sqrt (ε * L) = Real.sqrt (R * (ε * L)) :=
      (Real.sqrt_mul hR.le _).symm
    have h2 : Real.sqrt (L * R / ε) * ε = Real.sqrt (L * R / ε * ε ^ 2) := by
      calc Real.sqrt (L * R / ε) * ε
        _ = Real.sqrt (L * R / ε) * Real.sqrt (ε ^ 2) := by rw [Real.sqrt_sq hε.le]
        _ = Real.sqrt (L * R / ε * ε ^ 2) := (Real.sqrt_mul (by positivity) _).symm
    rw [h1, h2]; congr 1; field_simp
  refine ⟨by dsimp only [lam]; linarith, ?_⟩
  have hne : Real.sqrt (L * R / ε) ≠ 0 := hδ.ne'
  calc lam * ε + (lam / (lam - L)) * R
    _ = (L + Real.sqrt (L * R / ε)) * ε +
        ((L + Real.sqrt (L * R / ε)) / Real.sqrt (L * R / ε)) * R := by rw [hlam_sub]
    _ = L * ε + Real.sqrt (L * R / ε) * ε + R +
        (L * R * Real.sqrt (L * R / ε)) / (Real.sqrt (L * R / ε) ^ 2) := by field_simp; ring
    _ = L * ε + Real.sqrt (L * R / ε) * ε + R + Real.sqrt (L * R / ε) * ε := by
          rw [hδ_sq]; field_simp
    _ = R + 2 * (Real.sqrt R * Real.sqrt (ε * L)) + ε * L := by rw [hprod]; ring
    _ = (Real.sqrt R + Real.sqrt (ε * L)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hR.le, Real.sq_sqrt (mul_nonneg hε.le hL.le)]; ring

/-- Exact greatest lower bound characterization of the scalar dual optimization
$\inf_{\lambda > L} \left(\lambda \varepsilon + \frac{\lambda}{\lambda - L} R\right) =
(\sqrt{R} + \sqrt{\varepsilon L})^2$ for all $L \ge 0$, $R \ge 0$, and $\varepsilon \ge 0$. -/
theorem isGLB_lambda_mul_add_div {L R ε : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    IsGLB ((fun lam : ℝ ↦ lam * ε + (lam / (lam - L)) * R) '' Set.Ioi L)
      ((Real.sqrt R + Real.sqrt (ε * L)) ^ 2) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨lam, hlam, rfl⟩
    rw [Set.mem_Ioi] at hlam
    set δ : ℝ := lam - L
    have hδ : 0 < δ := sub_pos.mpr hlam
    have hlam_eq : lam = L + δ := by dsimp only [δ]; ring
    have hdiv_eq : lam / δ = 1 + L / δ := by rw [hlam_eq, add_div, div_self hδ.ne', add_comm]
    have hexpand : lam * ε + (lam / (lam - L)) * R = R + ε * L + (δ * ε + (L * R) / δ) := by
      rw [show lam - L = δ from rfl, hdiv_eq, hlam_eq]; ring
    have hamgm : 2 * Real.sqrt (ε * L * R) ≤ δ * ε + (L * R) / δ := by
      have hsq : 0 ≤ (Real.sqrt (δ * ε) - Real.sqrt ((L * R) / δ)) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt (δ * ε) ^ 2 = δ * ε := Real.sq_sqrt (mul_nonneg hδ.le hε)
      have h2 : Real.sqrt ((L * R) / δ) ^ 2 = (L * R) / δ :=
        Real.sq_sqrt (div_nonneg (mul_nonneg hL hR) hδ.le)
      have hprod : Real.sqrt (δ * ε) * Real.sqrt ((L * R) / δ) = Real.sqrt (ε * L * R) := by
        rw [← Real.sqrt_mul (mul_nonneg hδ.le hε)]; congr 1; field_simp [hδ.ne']
      linarith [show (Real.sqrt (δ * ε) - Real.sqrt ((L * R) / δ)) ^ 2 = Real.sqrt (δ * ε) ^ 2 -
        2 * (Real.sqrt (δ * ε) * Real.sqrt ((L * R) / δ)) + Real.sqrt ((L * R) / δ) ^ 2 by ring]
    have hrhs : (Real.sqrt R + Real.sqrt (ε * L)) ^ 2 = R + 2 * Real.sqrt (ε * L * R) + ε * L := by
      rw [add_sq, Real.sq_sqrt hR, Real.sq_sqrt (mul_nonneg hε hL), mul_assoc, ← Real.sqrt_mul hR]
      ring_nf
    dsimp only; rw [hexpand, hrhs]; linarith
  · intro b hb; refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    have hmul_lt : ∀ {c : ℝ}, 0 < c → (c / (2 * (ε + 1))) * ε < c := fun {c} hc ↦ by
      have h1 : (c / (2 * (ε + 1))) * ε ≤ (c / (2 * (ε + 1))) * (ε + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
      have h2 : (c / (2 * (ε + 1))) * (ε + 1) = c / 2 := by
        have hne : ε + 1 ≠ 0 := by linarith
        field_simp
      linarith
    have hex : ∃ lam ∈ Set.Ioi L,
        lam * ε + (lam / (lam - L)) * R < (Real.sqrt R + Real.sqrt (ε * L)) ^ 2 + η := by
      rcases eq_or_lt_of_le hL with rfl | hL_pos
      · refine ⟨η / (2 * (ε + 1)), Set.mem_Ioi.mpr (by positivity), ?_⟩
        rw [sub_zero, div_self (by positivity : η / (2 * (ε + 1)) ≠ 0), one_mul, mul_zero,
          Real.sqrt_zero, add_zero, Real.sq_sqrt hR]; linarith [hmul_lt hη]
      · rcases eq_or_lt_of_le hR with rfl | hR_pos
        · refine ⟨L + η / (2 * (ε + 1)), Set.mem_Ioi.mpr (lt_add_of_pos_right L (by positivity)),
            ?_⟩
          rw [mul_zero, add_zero, Real.sqrt_zero, zero_add, Real.sq_sqrt (mul_nonneg hε hL_pos.le)]
          linarith [hmul_lt hη]
        · rcases eq_or_lt_of_le hε with rfl | hε_pos
          · refine ⟨L + (L * R + 1) / η, Set.mem_Ioi.mpr (lt_add_of_pos_right L (by positivity)),
              ?_⟩
            rw [mul_zero, zero_add, zero_mul, Real.sqrt_zero, add_zero, Real.sq_sqrt hR_pos.le,
              show L + (L * R + 1) / η - L = (L * R + 1) / η by ring,
              add_div, div_self (by positivity : (L * R + 1) / η ≠ 0), add_mul, one_mul]
            have hlt : L / ((L * R + 1) / η) * R < η := by
              rw [div_div_eq_mul_div, div_mul_eq_mul_div,
                div_lt_iff₀ (by positivity : 0 < L * R + 1)]
              nlinarith
            linarith
          · obtain ⟨hl, heq⟩ := lambda_mul_add_div_minimizer hL_pos hR_pos hε_pos
            refine ⟨L + Real.sqrt (L * R / ε), Set.mem_Ioi.mpr hl, ?_⟩; linarith
    rcases hex with ⟨lam, hlam, hlt⟩; exact lt_of_le_of_lt (hb ⟨lam, hlam, rfl⟩) hlt

/-- Exact scalar infimum identity
$\inf_{\lambda > L} \left(\lambda \varepsilon + \frac{\lambda}{\lambda - L} R\right) =
(\sqrt{R} + \sqrt{\varepsilon L})^2$ for $L \ge 0$, $R \ge 0$, and $\varepsilon \ge 0$. -/
theorem sInf_lambda_mul_add_div {L R ε : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    sInf ((fun lam : ℝ ↦ lam * ε + (lam / (lam - L)) * R) '' Set.Ioi L) =
      (Real.sqrt R + Real.sqrt (ε * L)) ^ 2 :=
  (isGLB_lambda_mul_add_div hL hR hε).csInf_eq (Set.Nonempty.image _ Set.nonempty_Ioi)

private lemma le_sq_sqrt_add_of_forall_gt {a L R ε : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (h : ∀ lam : ℝ, L < lam → a ≤ lam * ε + (lam / (lam - L)) * R) :
    a ≤ (Real.sqrt R + Real.sqrt (ε * L)) ^ 2 := by
  refine (isGLB_lambda_mul_add_div hL hR hε).2 ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact h lam (Set.mem_Ioi.mp hlam)

end DualPotentialBounds

/-! ### Ball nonemptiness, second-moment integrability, and shared weak-duality engine -/

section WeakDualityCore

/-- The identity kernel `ProbabilityTheory.Kernel.id` belongs to the unrestricted family
`fun _ ↦ Set.univ`. -/
theorem isKernelInFamily_univ_id {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) :
    IsKernelInFamily (fun _ ↦ Set.univ) μ₀ Kernel.id := by
  rw [isKernelInFamily_iff]
  exact ⟨inferInstance, Eventually.of_forall fun _ ↦ Set.mem_univ _⟩

/-- The identity kernel `ProbabilityTheory.Kernel.id` belongs to
`OptimalTransport.condYGivenXFamily`. -/
theorem isKernelInFamily_condYGivenX_id {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₀ : Measure (X × Y)) :
    IsKernelInFamily condYGivenXFamily μ₀ Kernel.id := by
  rw [isKernelInFamily_iff]
  refine ⟨inferInstance, Eventually.of_forall fun s ↦ ?_⟩
  let P : ProbabilityMeasure (X × Y) := ⟨Kernel.id s, inferInstance⟩
  change P ∈ condYGivenXFamily s
  rw [mem_condYGivenXFamily_iff_map_fst]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change (Kernel.id s).map Prod.fst = (diracProba s.1 : Measure X)
  rw [Kernel.id_apply, Measure.map_dirac' measurable_fst]; rfl

/-- The identity kernel `ProbabilityTheory.Kernel.id` belongs to
`OptimalTransport.condXGivenYFamily`. -/
theorem isKernelInFamily_condXGivenY_id {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₀ : Measure (X × Y)) :
    IsKernelInFamily condXGivenYFamily μ₀ Kernel.id := by
  rw [isKernelInFamily_iff]
  refine ⟨inferInstance, Eventually.of_forall fun s ↦ ?_⟩
  let P : ProbabilityMeasure (X × Y) := ⟨Kernel.id s, inferInstance⟩
  change P ∈ condXGivenYFamily s
  rw [mem_condXGivenYFamily_iff_map_snd]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change (Kernel.id s).map Prod.snd = (diracProba s.2 : Measure Y)
  rw [Kernel.id_apply, Measure.map_dirac' measurable_snd]; rfl

/-- Whenever `Kernel.id` lies in `K` $\mu_0$-a.e., the cost $c$ is measurable in its second
argument and vanishes on the diagonal, and $\varepsilon \ge 0$, `Kernel.id` belongs to
`OptimalTransport.structuredWdroBall K c ε μ₀`. -/
theorem kernelId_mem_structuredWdroBall {S : Type*} [MeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {ε : ℝ} {μ₀ : Measure S}
    (hK : IsKernelInFamily K μ₀ Kernel.id)
    (hc_sm : ∀ s, StronglyMeasurable (fun r ↦ c (s, r)))
    (hc_diag : ∀ s, c (s, s) = 0) (hε : 0 ≤ ε) :
    Kernel.id ∈ structuredWdroBall K c ε μ₀ := by
  rw [mem_structuredWdroBall_iff]
  have hzero : ∀ s : S, ∫ r, c (s, r) ∂(Kernel.id s) = 0 := fun s ↦ by
    rw [Kernel.id_apply, integral_dirac' _ _ (hc_sm s), hc_diag s]
  refine ⟨hK, Eventually.of_forall fun s ↦ ?_, ?_, ?_⟩
  · rw [Kernel.id_apply]
    refine ⟨(hc_sm s).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    rw [lintegral_dirac' _ (hc_sm s).measurable.eNorm]
    exact eNorm_lt_top
  · simp_rw [hzero]; exact integrable_zero _ _ μ₀
  · simp_rw [hzero]; simp [hε]

private lemma structuredWdroBall_prodSq_nonempty {n m : ℕ}
    {K : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))}
    {ε : ℝ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hK : IsKernelInFamily K μ₀ Kernel.id) (hε : 0 ≤ ε) :
    (structuredWdroBall K prodEuclideanSqCost ε μ₀).Nonempty :=
  ⟨Kernel.id, kernelId_mem_structuredWdroBall hK
    (fun _ ↦ (continuous_prodEuclideanSqCost.comp
      (continuous_const.prodMk continuous_id)).stronglyMeasurable)
    prodEuclideanSqCost_self hε⟩

/-- Nonemptiness of the unrestricted joint W-DRO ball whenever $\varepsilon \ge 0$. -/
theorem structuredWdroBall_univ_nonempty {n m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    (structuredWdroBall (fun _ ↦ Set.univ) prodEuclideanSqCost ε μ₀).Nonempty :=
  structuredWdroBall_prodSq_nonempty (isKernelInFamily_univ_id μ₀) hε

/-- Nonemptiness of the $P(Y|X)$-structured W-DRO ball whenever $\varepsilon \ge 0$. -/
theorem structuredWdroBall_condYGivenX_nonempty {n m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    (structuredWdroBall condYGivenXFamily prodEuclideanSqCost ε μ₀).Nonempty :=
  structuredWdroBall_prodSq_nonempty (isKernelInFamily_condYGivenX_id μ₀) hε

/-- Nonemptiness of the $P(X|Y)$-structured W-DRO ball whenever $\varepsilon \ge 0$. -/
theorem structuredWdroBall_condXGivenY_nonempty {n m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    (structuredWdroBall condXGivenYFamily prodEuclideanSqCost ε μ₀).Nonempty :=
  structuredWdroBall_prodSq_nonempty (isKernelInFamily_condXGivenY_id μ₀) hε

/-- Finite second moment of a finite measure $\mu_0$ on $\mathbb{R}^n \times \mathbb{R}^m$ ensures
$\mu_0$-integrability of `OptimalTransport.euclideanReconLoss G` for every $L_G$-Lipschitz map
$G$. -/
theorem integrable_euclideanReconLoss_of_lipschitz {n m : ℕ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {L_G : ℝ≥0}
    (hG : LipschitzWith L_G G)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure μ₀]
    (hμ₀ : Integrable (fun s ↦ ‖s.1‖ ^ 2 + ‖s.2‖ ^ 2) μ₀) :
    Integrable (euclideanReconLoss G) μ₀ := by
  let C : ℝ := max (3 * (L_G : ℝ) ^ 2) 3
  have hdom : Integrable (fun s : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      C * (‖s.1‖ ^ 2 + ‖s.2‖ ^ 2) + 3 * ‖G 0‖ ^ 2) μ₀ :=
    (hμ₀.const_mul C).add (integrable_const _)
  refine hdom.mono' (continuous_euclideanReconLoss hG.continuous).aestronglyMeasurable
    (Eventually.of_forall fun s ↦ ?_)
  have hG0 : ‖G s.2 - G 0‖ ≤ (L_G : ℝ) * ‖s.2‖ := by
    simpa only [dist_eq_norm, sub_zero] using hG.dist_le_mul s.2 0
  have htri : ‖G s.2 - s.1‖ ≤ (L_G : ℝ) * ‖s.2‖ + ‖G 0‖ + ‖s.1‖ := by
    have heq : G s.2 - s.1 = (G s.2 - G 0) + G 0 - s.1 := by abel
    rw [heq]
    linarith [norm_sub_le ((G s.2 - G 0) + G 0) s.1, norm_add_le (G s.2 - G 0) (G 0)]
  have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
    have hdiff : 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by positivity
    linarith
  have hbound : ‖G s.2 - s.1‖ ^ 2 ≤
      3 * ((L_G : ℝ) ^ 2 * ‖s.2‖ ^ 2 + ‖G 0‖ ^ 2 + ‖s.1‖ ^ 2) := by
    calc ‖G s.2 - s.1‖ ^ 2
      _ ≤ ((L_G : ℝ) * ‖s.2‖ + ‖G 0‖ + ‖s.1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 3 * (((L_G : ℝ) * ‖s.2‖) ^ 2 + ‖G 0‖ ^ 2 + ‖s.1‖ ^ 2) := hsq3 _ _ _
      _ = 3 * ((L_G : ℝ) ^ 2 * ‖s.2‖ ^ 2 + ‖G 0‖ ^ 2 + ‖s.1‖ ^ 2) := by ring
  rw [euclideanReconLoss_def, Real.norm_of_nonneg (sq_nonneg _)]
  have hC1 : 3 ≤ C := le_max_right _ _
  have hC2 : 3 * (L_G : ℝ) ^ 2 ≤ C := le_max_left _ _
  nlinarith [sq_nonneg ‖s.1‖, sq_nonneg ‖s.2‖]

private theorem ae_fst_eq_of_condYGivenXFamily {X Y : Type*}
    [MeasurableSpace X] [MeasurableEq X] [MeasurableSpace Y] {μ₀ : Measure (X × Y)}
    {π : Kernel (X × Y) (X × Y)} (hπ : IsKernelInFamily condYGivenXFamily μ₀ π) :
    ∀ᵐ s ∂μ₀, ∀ᵐ r ∂(π s), s.1 = r.1 := by
  filter_upwards [hπ.ae_mem] with s hs
  rcases mem_condYGivenXFamily_iff.mp hs with ⟨ν, hν⟩
  have hπs : π s = (Measure.dirac s.1).prod (ν : Measure Y) := hν
  have hmeas : MeasurableSet ({s.1} : Set X) := measurableSet_eq_fun measurable_id measurable_const
  rw [ae_iff, hπs, show {r : X × Y | ¬ s.1 = r.1} = ({s.1}ᶜ : Set X) ×ˢ Set.univ by
    ext ⟨u, v⟩; simp [eq_comm], Measure.prod_prod, Measure.dirac_apply' _ hmeas.compl,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Set.mem_singleton s.1)), zero_mul]

private theorem ae_snd_eq_of_condXGivenYFamily {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] {μ₀ : Measure (X × Y)}
    {π : Kernel (X × Y) (X × Y)} (hπ : IsKernelInFamily condXGivenYFamily μ₀ π) :
    ∀ᵐ s ∂μ₀, ∀ᵐ r ∂(π s), s.2 = r.2 := by
  filter_upwards [hπ.ae_mem] with s hs
  rcases mem_condXGivenYFamily_iff.mp hs with ⟨ν, hν⟩
  have hπs : π s = (ν : Measure X).prod (Measure.dirac s.2) := hν
  have hmeas : MeasurableSet ({s.2} : Set Y) := measurableSet_eq_fun measurable_id measurable_const
  rw [ae_iff, hπs, show {r : X × Y | ¬ s.2 = r.2} = Set.univ ×ˢ ({s.2}ᶜ : Set Y) by
    ext ⟨u, v⟩; simp [eq_comm], Measure.prod_prod, Measure.dirac_apply' _ hmeas.compl,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Set.mem_singleton s.2)), mul_zero]

private lemma expectedKernelLoss_le_of_pointwise_quad {S : Type*} [MeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {loss : S → ℝ}
    {ε L lam : ℝ} {μ₀ : Measure S} (hL : 0 ≤ L) (hlam : L < lam)
    (hloss_meas : Measurable loss) (hloss_nn : ∀ s, 0 ≤ loss s) (hloss_int : Integrable loss μ₀)
    {π : Kernel S S} (hπ : π ∈ structuredWdroBall K c ε μ₀)
    (hquad : ∀ᵐ s ∂μ₀, ∀ᵐ r ∂(π s), loss r - lam * c (s, r) ≤ (lam / (lam - L)) * loss s) :
    expectedKernelLoss π μ₀ loss ≤ lam * ε + (lam / (lam - L)) * ∫ s, loss s ∂μ₀ := by
  have hlam_pos : 0 < lam := lt_of_le_of_lt hL hlam
  rcases mem_structuredWdroBall_iff.mp hπ with ⟨hK, hcfib, hcout, hc_le⟩
  have hmk : IsMarkovKernel π := hK.isMarkovKernel
  have hfib_int : ∀ᵐ s ∂μ₀, Integrable loss (π s) := by
    filter_upwards [hcfib, hquad] with s hcs hqs
    have hdom : Integrable (fun r ↦ lam * c (s, r) + (lam / (lam - L)) * loss s) (π s) :=
      (hcs.const_mul lam).add (integrable_const _)
    refine hdom.mono' hloss_meas.stronglyMeasurable.aestronglyMeasurable
      (hqs.mono fun r hr ↦ ?_)
    rw [Real.norm_of_nonneg (hloss_nn r)]; linarith
  have hfib_le : ∀ᵐ s ∂μ₀, ∫ r, loss r ∂(π s) ≤
      lam * (∫ r, c (s, r) ∂(π s)) + (lam / (lam - L)) * loss s := by
    filter_upwards [hcfib, hfib_int, hquad] with s hcs hls hqs
    have hdom : Integrable (fun r ↦ lam * c (s, r) + (lam / (lam - L)) * loss s) (π s) :=
      (hcs.const_mul lam).add (integrable_const _)
    calc ∫ r, loss r ∂(π s)
      _ ≤ ∫ r, (lam * c (s, r) + (lam / (lam - L)) * loss s) ∂(π s) :=
        integral_mono_ae hls hdom (hqs.mono fun r hr ↦ by linarith)
      _ = lam * (∫ r, c (s, r) ∂(π s)) + (lam / (lam - L)) * loss s := by
        rw [integral_add (hcs.const_mul lam) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, one_mul]
  have houter_sm : StronglyMeasurable (fun s ↦ ∫ r, loss r ∂(π s)) :=
    (hloss_meas.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
  have houter_dom : Integrable
      (fun s ↦ lam * (∫ r, c (s, r) ∂(π s)) + (lam / (lam - L)) * loss s) μ₀ :=
    (hcout.const_mul lam).add (hloss_int.const_mul _)
  have houter_int : Integrable (fun s ↦ ∫ r, loss r ∂(π s)) μ₀ :=
    houter_dom.mono' houter_sm.aestronglyMeasurable (hfib_le.mono fun s hs ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun r ↦ hloss_nn r)]; exact hs)
  rw [expectedKernelLoss_def]
  calc ∫ s, ∫ r, loss r ∂(π s) ∂μ₀
    _ ≤ ∫ s, (lam * (∫ r, c (s, r) ∂(π s)) + (lam / (lam - L)) * loss s) ∂μ₀ :=
      integral_mono_ae houter_int houter_dom hfib_le
    _ = lam * (∫ s, ∫ r, c (s, r) ∂(π s) ∂μ₀) + (lam / (lam - L)) * ∫ s, loss s ∂μ₀ := by
      rw [integral_add (hcout.const_mul lam) (hloss_int.const_mul _),
        integral_const_mul, integral_const_mul]
    _ ≤ lam * ε + (lam / (lam - L)) * ∫ s, loss s ∂μ₀ := by
      linarith [mul_le_mul_of_nonneg_left hc_le hlam_pos.le]

private theorem structuredWdroPrimalReal_le_of_pointwise_quad {S : Type*} [MeasurableSpace S]
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {loss : S → ℝ}
    {ε L : ℝ} {μ₀ : Measure S} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hloss_meas : Measurable loss) (hloss_nn : ∀ s, 0 ≤ loss s) (hloss_int : Integrable loss μ₀)
    (hnon : (structuredWdroBall K c ε μ₀).Nonempty)
    (hquad : ∀ lam : ℝ, L < lam → ∀ π ∈ structuredWdroBall K c ε μ₀,
      ∀ᵐ s ∂μ₀, ∀ᵐ r ∂(π s), loss r - lam * c (s, r) ≤ (lam / (lam - L)) * loss s) :
    structuredWdroPrimalReal K c ε μ₀ loss ≤
      (Real.sqrt (∫ s, loss s ∂μ₀) + Real.sqrt (ε * L)) ^ 2 :=
  le_sq_sqrt_add_of_forall_gt hL (integral_nonneg hloss_nn) hε fun lam hlam ↦
    structuredWdroPrimalReal_le hnon fun π hπ ↦
      expectedKernelLoss_le_of_pointwise_quad hL hlam hloss_meas hloss_nn hloss_int hπ
        (hquad lam hlam π hπ)

private lemma sInf_structuredWdroPrimalReal_le_of_pointwise_quad
    {S : Type*} [MeasurableSpace S] {Op : Type*} {GSet : Set Op} (hS : GSet.Nonempty)
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {loss : Op → S → ℝ}
    {rhs : Op → ℝ} {ε : ℝ} {L : Op → ℝ} {μ₀ : Measure S}
    (hL : ∀ G ∈ GSet, 0 ≤ L G) (hloss_meas : ∀ G ∈ GSet, Measurable (loss G))
    (hloss_nn : ∀ G ∈ GSet, ∀ s, 0 ≤ loss G s) (hloss_int : ∀ G ∈ GSet, Integrable (loss G) μ₀)
    (hnon : (structuredWdroBall K c ε μ₀).Nonempty)
    (hquad : ∀ G ∈ GSet, ∀ π ∈ structuredWdroBall K c ε μ₀, ∀ᵐ s ∂μ₀, ∀ᵐ r ∂(π s),
      loss G r - (L G + 1) * c (s, r) ≤ ((L G + 1) / (L G + 1 - L G)) * loss G s)
    (hle : ∀ G ∈ GSet, structuredWdroPrimalReal K c ε μ₀ (loss G) ≤ rhs G) :
    sInf ((fun G ↦ structuredWdroPrimalReal K c ε μ₀ (loss G)) '' GSet) ≤ sInf (rhs '' GSet) := by
  have hbdd_below : BddBelow ((fun G ↦ structuredWdroPrimalReal K c ε μ₀ (loss G)) '' GSet) := by
    refine ⟨0, ?_⟩; rintro - ⟨G, hG, rfl⟩
    have hbdd_above : BddAbove ((fun π ↦ expectedKernelLoss π μ₀ (loss G)) ''
        structuredWdroBall K c ε μ₀) := by
      refine ⟨(L G + 1) * ε + ((L G + 1) / (L G + 1 - L G)) * ∫ s, loss G s ∂μ₀, ?_⟩
      rintro - ⟨π, hπ, rfl⟩
      exact expectedKernelLoss_le_of_pointwise_quad (hL G hG) (lt_add_one (L G))
        (hloss_meas G hG) (hloss_nn G hG) (hloss_int G hG) hπ (hquad G hG π hπ)
    exact (expectedKernelLoss_def hnon.some μ₀ (loss G) ▸
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ hloss_nn G hG _).trans
      (le_structuredWdroPrimalReal hbdd_above hnon.some_mem)
  refine le_csInf (hS.image rhs) ?_
  rintro - ⟨G, hG, rfl⟩
  exact (csInf_le hbdd_below ⟨G, hG, rfl⟩).trans (hle G hG)

end WeakDualityCore

/-! ### Explicit worst-case risk upper bounds for `P(S)`, `P(Y|X)`, and `P(X|Y)` -/

section ExplicitRiskBounds

/-- Explicit worst-case risk upper bound for joint $P(X \times Y)$ perturbations (`K_s = Set.univ`)
with squared Euclidean reconstruction loss and quadratic joint transport cost. -/
theorem structuredWdroPrimalReal_joint_le {n m : ℕ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {L_G : ℝ≥0}
    (hG : LipschitzWith L_G G) {ε : ℝ} (hε : 0 ≤ ε)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure μ₀]
    (hμ₀ : Integrable (fun s ↦ ‖s.1‖ ^ 2 + ‖s.2‖ ^ 2) μ₀) :
    structuredWdroPrimalReal (fun _ ↦ Set.univ) prodEuclideanSqCost ε μ₀
        (euclideanReconLoss G) ≤
      (Real.sqrt (∫ s, euclideanReconLoss G s ∂μ₀) +
        Real.sqrt (ε * (1 + (L_G : ℝ) ^ 2))) ^ 2 := by
  refine structuredWdroPrimalReal_le_of_pointwise_quad (L := 1 + (L_G : ℝ) ^ 2) (by positivity)
    hε (continuous_euclideanReconLoss hG.continuous).measurable
    (euclideanReconLoss_nonneg G) (integrable_euclideanReconLoss_of_lipschitz hG hμ₀)
    (structuredWdroBall_univ_nonempty hε μ₀) fun lam hlam _ _ ↦ ?_
  refine Eventually.of_forall fun s ↦ Eventually.of_forall fun r ↦ ?_
  simpa only [euclideanReconLoss_def, prodEuclideanSqCost_def] using
    quadLoss_sub_mul_jointCost_le hG hlam s.1 s.2 r.1 r.2

/-- Infimal explicit worst-case risk upper bound over $L_G$-Lipschitz operators for joint
$P(X \times Y)$ perturbations. -/
theorem sInf_structuredWdroPrimalReal_joint_le {n m : ℕ} (L_G : ℝ≥0)
    {ε : ℝ} (hε : 0 ≤ ε)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure μ₀]
    (hμ₀ : Integrable (fun s ↦ ‖s.1‖ ^ 2 + ‖s.2‖ ^ 2) μ₀) :
    sInf ((fun G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) ↦
      structuredWdroPrimalReal (fun _ ↦ Set.univ) prodEuclideanSqCost ε μ₀
        (euclideanReconLoss G)) '' {G | LipschitzWith L_G G}) ≤
      sInf ((fun G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) ↦
        (Real.sqrt (∫ s, euclideanReconLoss G s ∂μ₀) +
          Real.sqrt (ε * (1 + (L_G : ℝ) ^ 2))) ^ 2) '' {G | LipschitzWith L_G G}) := by
  refine sInf_structuredWdroPrimalReal_le_of_pointwise_quad
    ⟨fun _ ↦ 0, LipschitzWith.const' 0⟩ (L := fun _ ↦ 1 + (L_G : ℝ) ^ 2)
    (fun _ _ ↦ by positivity) (fun _ hG ↦ (continuous_euclideanReconLoss hG.continuous).measurable)
    (fun G _ ↦ euclideanReconLoss_nonneg G)
    (fun _ hG ↦ integrable_euclideanReconLoss_of_lipschitz hG hμ₀)
    (structuredWdroBall_univ_nonempty hε μ₀) (fun _ hG _ _ ↦ Eventually.of_forall fun s ↦
      Eventually.of_forall fun r ↦ by
        simpa only [euclideanReconLoss_def, prodEuclideanSqCost_def] using
          quadLoss_sub_mul_jointCost_le hG (lt_add_one _) s.1 s.2 r.1 r.2)
    (fun _ hG ↦ structuredWdroPrimalReal_joint_le hG hε hμ₀)

private lemma ae_quad_condYX {n m : ℕ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {L_G : ℝ≥0}
    (hG : LipschitzWith L_G G) {lam : ℝ} (hlam : (L_G : ℝ) ^ 2 < lam)
    {ε : ℝ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {π : Kernel (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hπ : π ∈ structuredWdroBall condYGivenXFamily prodEuclideanSqCost ε μ₀) :
    ∀ᵐ s ∂μ₀, ∀ᵐ r ∂(π s),
      euclideanReconLoss G r - lam * prodEuclideanSqCost (s, r) ≤
        (lam / (lam - (L_G : ℝ) ^ 2)) * euclideanReconLoss G s := by
  filter_upwards [ae_fst_eq_of_condYGivenXFamily (mem_structuredWdroBall_iff.mp hπ).1] with s hs
  filter_upwards [hs] with r hr
  rw [euclideanReconLoss_def, euclideanReconLoss_def, prodEuclideanSqCost_def, ← hr,
    sub_self, norm_zero, zero_pow two_ne_zero, zero_add, norm_sub_rev r.2 s.2]
  exact quadLoss_sub_mul_condYXCost_le hG hlam s.1 s.2 r.2

private lemma ae_quad_condXY {n m : ℕ}
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 1 < lam)
    {ε : ℝ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {π : Kernel (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hπ : π ∈ structuredWdroBall condXGivenYFamily prodEuclideanSqCost ε μ₀) :
    ∀ᵐ s ∂μ₀, ∀ᵐ r ∂(π s),
      euclideanReconLoss G r - lam * prodEuclideanSqCost (s, r) ≤
        (lam / (lam - 1)) * euclideanReconLoss G s := by
  filter_upwards [ae_snd_eq_of_condXGivenYFamily (mem_structuredWdroBall_iff.mp hπ).1] with s hs
  filter_upwards [hs] with r hr
  rw [euclideanReconLoss_def, euclideanReconLoss_def, prodEuclideanSqCost_def, ← hr,
    sub_self, norm_zero, zero_pow two_ne_zero, add_zero, norm_sub_rev r.1 s.1]
  exact quadLoss_sub_mul_condXYCost_le G hlam s.1 s.2 r.1

/-- Explicit worst-case risk upper bound for conditional $P(Y|X)$ perturbations:
$I_{\Omega_{K, c, \varepsilon}}(G) \le
\left(\sqrt{\int \|G(y) - x\|^2 \, d\mu^*(x, y)} + L_G \sqrt{\varepsilon}\right)^2$. -/
theorem structuredWdroPrimalReal_condYX_le {n m : ℕ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {L_G : ℝ≥0}
    (hG : LipschitzWith L_G G) {ε : ℝ} (hε : 0 ≤ ε)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure μ₀]
    (hμ₀ : Integrable (fun s ↦ ‖s.1‖ ^ 2 + ‖s.2‖ ^ 2) μ₀) :
    structuredWdroPrimalReal condYGivenXFamily prodEuclideanSqCost ε μ₀
        (euclideanReconLoss G) ≤
      (Real.sqrt (∫ s, euclideanReconLoss G s ∂μ₀) + (L_G : ℝ) * Real.sqrt ε) ^ 2 := by
  have hsqrt : Real.sqrt (ε * (L_G : ℝ) ^ 2) = (L_G : ℝ) * Real.sqrt ε := by
    rw [Real.sqrt_mul hε, Real.sqrt_sq L_G.coe_nonneg, mul_comm]
  rw [← hsqrt]
  exact structuredWdroPrimalReal_le_of_pointwise_quad (L := (L_G : ℝ) ^ 2) (sq_nonneg _) hε
    (continuous_euclideanReconLoss hG.continuous).measurable (euclideanReconLoss_nonneg G)
    (integrable_euclideanReconLoss_of_lipschitz hG hμ₀)
    (structuredWdroBall_condYGivenX_nonempty hε μ₀) (fun _ hlam _ hπ ↦ ae_quad_condYX hG hlam hπ)

/-- Infimal explicit worst-case risk upper bound over $L_G$-Lipschitz operators for conditional
$P(Y|X)$ perturbations. -/
theorem sInf_structuredWdroPrimalReal_condYX_le {n m : ℕ} (L_G : ℝ≥0)
    {ε : ℝ} (hε : 0 ≤ ε)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure μ₀]
    (hμ₀ : Integrable (fun s ↦ ‖s.1‖ ^ 2 + ‖s.2‖ ^ 2) μ₀) :
    sInf ((fun G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) ↦
      structuredWdroPrimalReal condYGivenXFamily prodEuclideanSqCost ε μ₀
        (euclideanReconLoss G)) '' {G | LipschitzWith L_G G}) ≤
      sInf ((fun G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) ↦
        (Real.sqrt (∫ s, euclideanReconLoss G s ∂μ₀) + (L_G : ℝ) * Real.sqrt ε) ^ 2) ''
        {G | LipschitzWith L_G G}) :=
  sInf_structuredWdroPrimalReal_le_of_pointwise_quad
    ⟨fun _ ↦ 0, LipschitzWith.const' 0⟩ (L := fun _ ↦ (L_G : ℝ) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (fun _ hG ↦ (continuous_euclideanReconLoss hG.continuous).measurable)
    (fun G _ ↦ euclideanReconLoss_nonneg G)
    (fun _ hG ↦ integrable_euclideanReconLoss_of_lipschitz hG hμ₀)
    (structuredWdroBall_condYGivenX_nonempty hε μ₀)
    (fun _ hG _ hπ ↦ ae_quad_condYX hG (lt_add_one _) hπ)
    (fun _ hG ↦ structuredWdroPrimalReal_condYX_le hG hε hμ₀)

/-- Explicit worst-case risk upper bound for conditional $P(X|Y)$ perturbations under continuous
reconstruction operators with $\mu_0$-integrable loss:
$I_{\Omega_{K, c, \varepsilon}}(G) \le
\left(\sqrt{\int \|G(y) - x\|^2 \, d\mu^*(x, y)} + \sqrt{\varepsilon}\right)^2$. -/
theorem structuredWdroPrimalReal_condXY_le_of_integrable {n m : ℕ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hG : Continuous G)
    {ε : ℝ} (hε : 0 ≤ ε)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hloss : Integrable (euclideanReconLoss G) μ₀) :
    structuredWdroPrimalReal condXGivenYFamily prodEuclideanSqCost ε μ₀
        (euclideanReconLoss G) ≤
      (Real.sqrt (∫ s, euclideanReconLoss G s ∂μ₀) + Real.sqrt ε) ^ 2 := by
  have h1 : Real.sqrt (ε * 1) = Real.sqrt ε := by rw [mul_one]
  rw [← h1]
  exact structuredWdroPrimalReal_le_of_pointwise_quad (L := 1) zero_le_one hε
    (continuous_euclideanReconLoss hG).measurable (euclideanReconLoss_nonneg G) hloss
    (structuredWdroBall_condXGivenY_nonempty hε μ₀) (fun _ hlam _ hπ ↦ ae_quad_condXY G hlam hπ)

/-- Explicit worst-case risk upper bound for conditional $P(X|Y)$ perturbations over
$L_G$-Lipschitz operators and finite-second-moment distributions $\mu_0$:
$I_{\Omega_{K, c, \varepsilon}}(G) \le
\left(\sqrt{\int \|G(y) - x\|^2 \, d\mu^*(x, y)} + \sqrt{\varepsilon}\right)^2$. -/
theorem structuredWdroPrimalReal_condXY_le {n m : ℕ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {L_G : ℝ≥0}
    (hG : LipschitzWith L_G G) {ε : ℝ} (hε : 0 ≤ ε)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure μ₀]
    (hμ₀ : Integrable (fun s ↦ ‖s.1‖ ^ 2 + ‖s.2‖ ^ 2) μ₀) :
    structuredWdroPrimalReal condXGivenYFamily prodEuclideanSqCost ε μ₀
        (euclideanReconLoss G) ≤
      (Real.sqrt (∫ s, euclideanReconLoss G s ∂μ₀) + Real.sqrt ε) ^ 2 :=
  structuredWdroPrimalReal_condXY_le_of_integrable hG.continuous hε
    (integrable_euclideanReconLoss_of_lipschitz hG hμ₀)

/-- Infimal explicit worst-case risk upper bound over $L_G$-Lipschitz operators for conditional
$P(X|Y)$ perturbations. -/
theorem sInf_structuredWdroPrimalReal_condXY_le {n m : ℕ} (L_G : ℝ≥0)
    {ε : ℝ} (hε : 0 ≤ ε)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure μ₀]
    (hμ₀ : Integrable (fun s ↦ ‖s.1‖ ^ 2 + ‖s.2‖ ^ 2) μ₀) :
    sInf ((fun G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) ↦
      structuredWdroPrimalReal condXGivenYFamily prodEuclideanSqCost ε μ₀
        (euclideanReconLoss G)) '' {G | LipschitzWith L_G G}) ≤
      sInf ((fun G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) ↦
        (Real.sqrt (∫ s, euclideanReconLoss G s ∂μ₀) + Real.sqrt ε) ^ 2) ''
        {G | LipschitzWith L_G G}) :=
  sInf_structuredWdroPrimalReal_le_of_pointwise_quad
    ⟨fun _ ↦ 0, LipschitzWith.const' 0⟩ (L := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
    (fun _ hG ↦ (continuous_euclideanReconLoss hG.continuous).measurable)
    (fun G _ ↦ euclideanReconLoss_nonneg G)
    (fun _ hG ↦ integrable_euclideanReconLoss_of_lipschitz hG hμ₀)
    (structuredWdroBall_condXGivenY_nonempty hε μ₀)
    (fun G _ _ hπ ↦ ae_quad_condXY G (lt_add_one 1) hπ)
    (fun _ hG ↦ structuredWdroPrimalReal_condXY_le hG hε hμ₀)

end ExplicitRiskBounds

/-! ### Blanchet–Kang–Murthy conditional cost equivalence -/

section BKMEquivalence

/-- The Blanchet–Kang–Murthy ambiguity ball around $\mu_0$ on $X \times Y$: all Markov kernels
$\pi : X \times Y \leadsto X \times Y$ whose expected `OptimalTransport.condTransportCostYX cY`
transport cost is at most $\varepsilon$. -/
def bkmCondWdroBall {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (cY : Y × Y → ℝ≥0∞) (ε : ℝ) (μ₀ : Measure (X × Y)) : Set (Kernel (X × Y) (X × Y)) :=
  {π | IsMarkovKernel π ∧
    ∫⁻ s, ∫⁻ r, condTransportCostYX cY (s, r) ∂(π s) ∂μ₀ ≤ ENNReal.ofReal ε}

/-- Definitional formula for `OptimalTransport.bkmCondWdroBall`. -/
theorem bkmCondWdroBall_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (cY : Y × Y → ℝ≥0∞) (ε : ℝ) (μ₀ : Measure (X × Y)) :
    bkmCondWdroBall cY ε μ₀ =
      {π | IsMarkovKernel π ∧
        ∫⁻ s, ∫⁻ r, condTransportCostYX cY (s, r) ∂(π s) ∂μ₀ ≤ ENNReal.ofReal ε} := rfl

/-- Membership characterization for `OptimalTransport.bkmCondWdroBall`. -/
@[simp]
theorem mem_bkmCondWdroBall_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {cY : Y × Y → ℝ≥0∞} {ε : ℝ} {μ₀ : Measure (X × Y)} {π : Kernel (X × Y) (X × Y)} :
    π ∈ bkmCondWdroBall cY ε μ₀ ↔
      IsMarkovKernel π ∧
        ∫⁻ s, ∫⁻ r, condTransportCostYX cY (s, r) ∂(π s) ∂μ₀ ≤ ENNReal.ofReal ε := Iff.rfl

/-- Real-valued worst-case expected risk supremum over `OptimalTransport.bkmCondWdroBall`. -/
def bkmCondWdroPrimalReal {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (cY : Y × Y → ℝ≥0∞) (ε : ℝ) (μ₀ : Measure (X × Y)) (loss : X × Y → ℝ) : ℝ :=
  sSup ((fun π ↦ expectedKernelLoss π μ₀ loss) '' bkmCondWdroBall cY ε μ₀)

/-- Definitional formula for `OptimalTransport.bkmCondWdroPrimalReal`. -/
theorem bkmCondWdroPrimalReal_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (cY : Y × Y → ℝ≥0∞) (ε : ℝ) (μ₀ : Measure (X × Y)) (loss : X × Y → ℝ) :
    bkmCondWdroPrimalReal cY ε μ₀ loss =
      sSup ((fun π ↦ expectedKernelLoss π μ₀ loss) '' bkmCondWdroBall cY ε μ₀) := rfl

/-- Nonemptiness of `OptimalTransport.bkmCondWdroBall` whenever the fiber cost vanishes on the
diagonal and is measurable. -/
theorem bkmCondWdroBall_nonempty {X Y : Type*} [MeasurableSpace X] [MeasurableEq X]
    [MeasurableSpace Y] {cY : Y × Y → ℝ≥0∞} (hcY_meas : Measurable cY)
    (hcY_diag : ∀ y, cY (y, y) = 0) (ε : ℝ) (μ₀ : Measure (X × Y)) :
    (bkmCondWdroBall cY ε μ₀).Nonempty := by
  refine ⟨Kernel.id, inferInstance, ?_⟩
  have hmeas := measurable_condTransportCostYX (X := X) hcY_meas
  have hzero : ∀ s : X × Y, ∫⁻ r, condTransportCostYX cY (s, r) ∂(Kernel.id s) = 0 := fun s ↦ by
    have hmeas_s : Measurable (fun r : X × Y ↦ condTransportCostYX cY (s, r)) :=
      hmeas.comp (measurable_const.prodMk measurable_id)
    rw [Kernel.id_apply, lintegral_dirac' _ hmeas_s, condTransportCostYX_mk_same, hcY_diag s.2]
  simp_rw [hzero]; simp

private lemma ae_fst_eq_of_lintegral_condTransportCostYX_lt_top {X Y : Type*}
    [MeasurableSpace X] [MeasurableEq X] [MeasurableSpace Y]
    {cY : Y × Y → ℝ≥0∞} {ρ : Measure (X × Y)} {s : X × Y}
    (hfin : ∫⁻ r, condTransportCostYX cY (s, r) ∂ρ < ⊤) :
    ∀ᵐ r ∂ρ, s.1 = r.1 := by
  let B : Set (X × Y) := {r | s.1 ≠ r.1}
  have hB : MeasurableSet B := (measurableSet_eq_fun measurable_const measurable_fst).compl
  have hle : ∫⁻ _ in B, (⊤ : ℝ≥0∞) ∂ρ ≤ ∫⁻ r, condTransportCostYX cY (s, r) ∂ρ :=
    (setLIntegral_congr_fun hB fun r hr ↦
      (condTransportCostYX_of_ne (p := (s, r)) hr).symm).trans_le
      (setLIntegral_le_lintegral _ _)
  have htop : (⊤ : ℝ≥0∞) * ρ B < ⊤ := by rw [setLIntegral_const] at hle; exact hle.trans_lt hfin
  have hzero : ρ B = 0 := by
    by_contra hne; rw [ENNReal.top_mul hne] at htop; exact lt_irrefl ⊤ htop
  rw [ae_iff]; exact hzero

private lemma bkm_fiber_integral_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : (X × Y) × (X × Y) → ℝ} {cY : Y × Y → ℝ}
    (hcY_nn : ∀ q, 0 ≤ cY q) (hc_eq : ∀ x y v, c ((x, y), (x, v)) = cY (y, v))
    {ρ : Measure (X × Y)} {s : X × Y}
    (hcs : Integrable (fun r ↦ c (s, r)) ρ) (hfst : ∀ᵐ r ∂ρ, s.1 = r.1) :
    0 ≤ ∫ r, c (s, r) ∂ρ ∧
      ENNReal.ofReal (∫ r, c (s, r) ∂ρ) =
        ∫⁻ r, condTransportCostYX (fun q ↦ ENNReal.ofReal (cY q)) (s, r) ∂ρ := by
  have hc_sr : ∀ {r : X × Y}, s.1 = r.1 → c (s, r) = cY (s.2, r.2) := fun {r} hr ↦ by
    have hr' : r = (s.1, r.2) := Prod.ext hr.symm rfl
    conv_lhs => rw [show s = (s.1, s.2) from rfl, hr', hc_eq]
  have hnn_r : 0 ≤ᵐ[ρ] fun r ↦ c (s, r) :=
    hfst.mono fun r hr ↦ by dsimp only; rw [hc_sr hr]; exact hcY_nn _
  have heq_r : (fun r ↦ ENNReal.ofReal (c (s, r))) =ᵐ[ρ]
      fun r ↦ condTransportCostYX (fun q ↦ ENNReal.ofReal (cY q)) (s, r) :=
    hfst.mono fun r hr ↦ by dsimp only; rw [hc_sr hr, condTransportCostYX_of_eq (p := (s, r)) hr]
  refine ⟨integral_nonneg_of_ae hnn_r, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hcs hnn_r, lintegral_congr_ae heq_r]

/-- Exact equivalence between the Blanchet–Kang–Murthy conditional-cost ambiguity ball
`OptimalTransport.bkmCondWdroBall` and the structured $P(Y|X)$ ambiguity ball
`OptimalTransport.structuredWdroBall condYGivenXFamily` for any measurable cost agreeing with
$c_Y$ on common $X$-coordinates. -/
theorem bkmCondWdroBall_eq_structuredWdroBall_of_eq {X Y : Type*}
    [MeasurableSpace X] [MeasurableEq X] [MeasurableSpace Y]
    {c : (X × Y) × (X × Y) → ℝ} {cY : Y × Y → ℝ}
    (hc_meas : Measurable c) (hcY_meas : Measurable cY)
    (hcY_nn : ∀ q, 0 ≤ cY q) (hc_eq : ∀ x y v, c ((x, y), (x, v)) = cY (y, v))
    {ε : ℝ} (hε : 0 ≤ ε) (μ₀ : Measure (X × Y)) :
    bkmCondWdroBall (fun q ↦ ENNReal.ofReal (cY q)) ε μ₀ =
      structuredWdroBall condYGivenXFamily c ε μ₀ := by
  ext π
  have hcost_meas : Measurable (condTransportCostYX (X := X) (fun q ↦ ENNReal.ofReal (cY q))) :=
    measurable_condTransportCostYX (ENNReal.measurable_ofReal.comp hcY_meas)
  rw [mem_bkmCondWdroBall_iff, mem_structuredWdroBall_iff]
  constructor
  · rintro ⟨hmk, hle⟩
    have hae_fin : ∀ᵐ s ∂μ₀,
        ∫⁻ r, condTransportCostYX (fun q ↦ ENNReal.ofReal (cY q)) (s, r) ∂(π s) < ⊤ :=
      ae_lt_top hcost_meas.lintegral_kernel_prod_right' (hle.trans_lt ENNReal.ofReal_lt_top).ne
    have hae_fst : ∀ᵐ s ∂μ₀, ∀ᵐ r ∂(π s), s.1 = r.1 :=
      hae_fin.mono fun _ hs ↦ ae_fst_eq_of_lintegral_condTransportCostYX_lt_top hs
    have hK : IsKernelInFamily condYGivenXFamily μ₀ π := by
      rw [isKernelInFamily_iff_of_isMarkovKernel]
      filter_upwards [hae_fst] with s hs
      let P : ProbabilityMeasure (X × Y) := ⟨π s, hmk.isProbabilityMeasure s⟩
      change P ∈ condYGivenXFamily s; rw [mem_condYGivenXFamily_iff_map_fst]
      apply ProbabilityMeasure.toMeasure_injective; rw [ProbabilityMeasure.toMeasure_map]
      change (π s).map Prod.fst = (diracProba s.1 : Measure X)
      rw [Measure.map_congr (hs.mono fun _ hr ↦ hr.symm), Measure.map_const, measure_univ,
        one_smul]; rfl
    have hcfib : ∀ᵐ s ∂μ₀, Integrable (fun r ↦ c (s, r)) (π s) := by
      filter_upwards [hae_fin, hae_fst] with s _ hfst
      have heq_enn : ∀ᵐ r ∂(π s),
          ‖c (s, r)‖ₑ = condTransportCostYX (fun q ↦ ENNReal.ofReal (cY q)) (s, r) := by
        filter_upwards [hfst] with r hr
        have hc_eq_sr : c (s, r) = cY (s.2, r.2) := by
          have hr' : r = (s.1, r.2) := Prod.ext hr.symm rfl
          conv_lhs => rw [show s = (s.1, s.2) from rfl, hr', hc_eq]
        rw [Real.eNorm_eq_ofReal_abs, hc_eq_sr, abs_of_nonneg (hcY_nn _),
          condTransportCostYX_of_eq (p := (s, r)) hr]
      exact ⟨(hc_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
        hasFiniteIntegral_iff_eNorm.mpr (by rwa [lintegral_congr_ae heq_enn])⟩
    have hfib_eq := (hcfib.and hae_fst).mono fun _ ⟨hcs, hfst⟩ ↦
      bkm_fiber_integral_eq hcY_nn hc_eq hcs hfst
    have hcout : Integrable (fun s ↦ ∫ r, c (s, r) ∂(π s)) μ₀ := by
      refine ⟨hc_meas.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable,
        hasFiniteIntegral_iff_eNorm.mpr ?_⟩
      have heq_outer : (fun s ↦ ‖∫ r, c (s, r) ∂(π s)‖ₑ) =ᵐ[μ₀]
          fun s ↦ ∫⁻ r, condTransportCostYX (fun q ↦ ENNReal.ofReal (cY q)) (s, r) ∂(π s) :=
        hfib_eq.mono fun s ⟨hs_nn, hs_eq⟩ ↦ by
          dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hs_nn, hs_eq]
      rw [lintegral_congr_ae heq_outer]; exact hle.trans_lt ENNReal.ofReal_lt_top
    have hc_le : ∫ s, ∫ r, c (s, r) ∂(π s) ∂μ₀ ≤ ε := by
      rw [← ENNReal.ofReal_le_ofReal_iff hε,
        ofReal_integral_eq_lintegral_ofReal hcout (hfib_eq.mono fun _ h ↦ h.1),
        lintegral_congr_ae (hfib_eq.mono fun _ h ↦ h.2)]
      exact hle
    exact ⟨hK, hcfib, hcout, hc_le⟩
  · rintro ⟨hK, hcfib, hcout, hc_le⟩
    have hfib_eq := (hcfib.and (ae_fst_eq_of_condYGivenXFamily hK)).mono fun _ ⟨hcs, hfst⟩ ↦
      bkm_fiber_integral_eq hcY_nn hc_eq hcs hfst
    refine ⟨hK.isMarkovKernel, ?_⟩
    rw [← lintegral_congr_ae (hfib_eq.mono fun _ h ↦ h.2),
      ← ofReal_integral_eq_lintegral_ofReal hcout (hfib_eq.mono fun _ h ↦ h.1)]
    exact ENNReal.ofReal_le_ofReal hc_le

/-- Equality between `OptimalTransport.bkmCondWdroBall` with cost $c_{Y|X}$ and
`OptimalTransport.structuredWdroBall condYGivenXFamily prodEuclideanSqCost` on
$\mathbb{R}^n \times \mathbb{R}^m$ for $\varepsilon \ge 0$. -/
theorem bkmCondWdroBall_eq_structuredWdroBall {n m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    bkmCondWdroBall (X := EuclideanSpace ℝ (Fin n)) (Y := EuclideanSpace ℝ (Fin m))
        (fun q ↦ ENNReal.ofReal (‖q.1 - q.2‖ ^ 2)) ε μ₀ =
      structuredWdroBall condYGivenXFamily prodEuclideanSqCost ε μ₀ := by
  refine bkmCondWdroBall_eq_structuredWdroBall_of_eq continuous_prodEuclideanSqCost.measurable
    continuous_euclideanFiberSqCost.measurable (fun _ ↦ sq_nonneg _) (fun x y v ↦ ?_) hε μ₀
  rw [prodEuclideanSqCost_mk, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    euclideanFiberSqCost_mk, norm_sub_rev]

/-- Equality between the Blanchet–Kang–Murthy conditional-cost primal value and the
$P(Y|X)$-structured W-DRO primal value for $\varepsilon \ge 0$. -/
theorem bkmCondWdroPrimalReal_eq_structuredWdroPrimalReal {n m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (loss : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) :
    bkmCondWdroPrimalReal (fun q ↦ ENNReal.ofReal (‖q.1 - q.2‖ ^ 2)) ε μ₀ loss =
      structuredWdroPrimalReal condYGivenXFamily prodEuclideanSqCost ε μ₀ loss := by
  rw [bkmCondWdroPrimalReal_def, structuredWdroPrimalReal_def,
    bkmCondWdroBall_eq_structuredWdroBall hε μ₀]

/-- Explicit worst-case risk upper bound for the Blanchet–Kang–Murthy $c_{Y|X}$ formulation,
matching the $P(Y|X)$-DRO bound:
$I_{\Omega_{c_{Y|X}, \varepsilon}}(G) \le
\left(\sqrt{\int \|G(y) - x\|^2 \, d\mu^*(x, y)} + L_G \sqrt{\varepsilon}\right)^2$. -/
theorem bkm_condCost_primal_le {n m : ℕ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {L_G : ℝ≥0}
    (hG : LipschitzWith L_G G) {ε : ℝ} (hε : 0 ≤ ε)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure μ₀]
    (hμ₀ : Integrable (fun s ↦ ‖s.1‖ ^ 2 + ‖s.2‖ ^ 2) μ₀) :
    bkmCondWdroPrimalReal (fun q ↦ ENNReal.ofReal (‖q.1 - q.2‖ ^ 2)) ε μ₀
        (euclideanReconLoss G) ≤
      (Real.sqrt (∫ s, euclideanReconLoss G s ∂μ₀) + (L_G : ℝ) * Real.sqrt ε) ^ 2 := by
  rw [bkmCondWdroPrimalReal_eq_structuredWdroPrimalReal hε μ₀]
  exact structuredWdroPrimalReal_condYX_le hG hε hμ₀

/-- Infimal explicit worst-case risk upper bound over $L_G$-Lipschitz operators for the
Blanchet–Kang–Murthy $c_{Y|X}$ formulation. -/
theorem sInf_bkm_condCost_primal_le {n m : ℕ} (L_G : ℝ≥0)
    {ε : ℝ} (hε : 0 ≤ ε)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure μ₀]
    (hμ₀ : Integrable (fun s ↦ ‖s.1‖ ^ 2 + ‖s.2‖ ^ 2) μ₀) :
    sInf ((fun G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) ↦
      bkmCondWdroPrimalReal (fun q ↦ ENNReal.ofReal (‖q.1 - q.2‖ ^ 2)) ε μ₀
        (euclideanReconLoss G)) '' {G | LipschitzWith L_G G}) ≤
      sInf ((fun G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) ↦
        (Real.sqrt (∫ s, euclideanReconLoss G s ∂μ₀) + (L_G : ℝ) * Real.sqrt ε) ^ 2) ''
        {G | LipschitzWith L_G G}) := by
  simp_rw [bkmCondWdroPrimalReal_eq_structuredWdroPrimalReal hε μ₀]
  exact sInf_structuredWdroPrimalReal_condYX_le L_G hε hμ₀

end BKMEquivalence

/-! ### Compact Euclidean subset specializations -/

section CompactSubsetSpecializations

private lemma continuous_subsetReconLoss {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {G : Y → X} (hG : Continuous G) :
    Continuous (fun s : X × Y ↦ ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2) :=
  ((continuous_subtype_val.comp (hG.comp continuous_snd)).sub
    (continuous_subtype_val.comp continuous_fst)).norm.pow 2

private lemma continuous_subsetProdSqCost {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin m))) :
    Continuous (fun p : (X × Y) × (X × Y) ↦
      ‖(p.2.1 : EuclideanSpace ℝ (Fin n)) - p.1.1‖ ^ 2 +
        ‖(p.2.2 : EuclideanSpace ℝ (Fin m)) - p.1.2‖ ^ 2) :=
  (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).norm.pow 2).add
    (((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).norm.pow 2)

private lemma continuous_subsetFiberSqCost {m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m))) :
    Continuous (fun q : Y × Y ↦ ‖(q.1 : EuclideanSpace ℝ (Fin m)) - q.2‖ ^ 2) :=
  ((continuous_subtype_val.comp continuous_fst).sub
    (continuous_subtype_val.comp continuous_snd)).norm.pow 2

private lemma structuredWdroBall_subset_nonempty {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {K : X × Y → Set (ProbabilityMeasure (X × Y))} {μ₀ : Measure (X × Y)}
    (hK : IsKernelInFamily K μ₀ Kernel.id) {ε : ℝ} (hε : 0 ≤ ε) :
    (structuredWdroBall K
      (fun p : (X × Y) × (X × Y) ↦
        ‖(p.2.1 : EuclideanSpace ℝ (Fin n)) - p.1.1‖ ^ 2 +
          ‖(p.2.2 : EuclideanSpace ℝ (Fin m)) - p.1.2‖ ^ 2) ε μ₀).Nonempty :=
  ⟨Kernel.id, kernelId_mem_structuredWdroBall hK
    (fun _ ↦ ((continuous_subsetProdSqCost X Y).comp
      (continuous_const.prodMk continuous_id)).stronglyMeasurable)
    (fun _ ↦ by simp) hε⟩

private lemma integrable_subsetReconLoss_of_compact {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hX : IsCompact X) (hY : IsCompact Y)
    {μ₀ : Measure (X × Y)} [IsFiniteMeasure μ₀]
    {G : Y → X} (hG : Continuous G) :
    Integrable (fun s : X × Y ↦ ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2) μ₀ := by
  have _ : CompactSpace X := isCompact_iff_compactSpace.mp hX
  have _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  exact (continuous_subsetReconLoss hG).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma subset_lipschitz_norm {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {G : Y → X} {L_G : ℝ≥0} (hG : LipschitzWith L_G G) (y v : Y) :
    ‖(G v : EuclideanSpace ℝ (Fin n)) - (G y : EuclideanSpace ℝ (Fin n))‖ ≤
      (L_G : ℝ) * ‖(v : EuclideanSpace ℝ (Fin m)) - (y : EuclideanSpace ℝ (Fin m))‖ := by
  simpa only [Subtype.dist_eq, dist_eq_norm] using hG.dist_le_mul v y

/-- Compact Euclidean subset specialization of the joint $P(X \times Y)$ risk bound on
$X \subseteq \mathbb{R}^n$ and $Y \subseteq \mathbb{R}^m$. -/
theorem structuredWdroPrimalReal_joint_le_euclideanSubset {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hX : IsCompact X) (hY : IsCompact Y)
    {G : Y → X} {L_G : ℝ≥0} (hG : LipschitzWith L_G G)
    {ε : ℝ} (hε : 0 ≤ ε) {μ₀ : Measure (X × Y)} [IsFiniteMeasure μ₀] :
    structuredWdroPrimalReal (fun _ ↦ Set.univ)
        (fun p : (X × Y) × (X × Y) ↦
          ‖(p.2.1 : EuclideanSpace ℝ (Fin n)) - p.1.1‖ ^ 2 +
            ‖(p.2.2 : EuclideanSpace ℝ (Fin m)) - p.1.2‖ ^ 2)
        ε μ₀ (fun s : X × Y ↦ ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2) ≤
      (Real.sqrt (∫ s : X × Y, ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2 ∂μ₀) +
        Real.sqrt (ε * (1 + (L_G : ℝ) ^ 2))) ^ 2 := by
  refine structuredWdroPrimalReal_le_of_pointwise_quad (L := 1 + (L_G : ℝ) ^ 2) (by positivity)
    hε (continuous_subsetReconLoss hG.continuous).measurable (fun _ ↦ sq_nonneg _)
    (integrable_subsetReconLoss_of_compact hX hY hG.continuous)
    (structuredWdroBall_subset_nonempty (isKernelInFamily_univ_id μ₀) hε) fun lam hlam _ _ ↦ ?_
  exact Eventually.of_forall fun s ↦ Eventually.of_forall fun r ↦
    quadLoss_sub_mul_jointCost_le_of_bound L_G.coe_nonneg hlam (subset_lipschitz_norm hG s.2 r.2)

/-- Infimal compact Euclidean subset specialization of the joint $P(X \times Y)$ risk bound. -/
theorem sInf_structuredWdroPrimalReal_joint_le_euclideanSubset {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hX : IsCompact X) (hY : IsCompact Y) [Nonempty X] (L_G : ℝ≥0)
    {ε : ℝ} (hε : 0 ≤ ε) {μ₀ : Measure (X × Y)} [IsFiniteMeasure μ₀] :
    sInf ((fun G : Y → X ↦ structuredWdroPrimalReal (fun _ ↦ Set.univ)
      (fun p : (X × Y) × (X × Y) ↦
        ‖(p.2.1 : EuclideanSpace ℝ (Fin n)) - p.1.1‖ ^ 2 +
          ‖(p.2.2 : EuclideanSpace ℝ (Fin m)) - p.1.2‖ ^ 2)
      ε μ₀ (fun s : X × Y ↦ ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2)) ''
      {G : Y → X | LipschitzWith L_G G}) ≤
      sInf ((fun G : Y → X ↦
        (Real.sqrt (∫ s : X × Y, ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2 ∂μ₀) +
          Real.sqrt (ε * (1 + (L_G : ℝ) ^ 2))) ^ 2) ''
        {G : Y → X | LipschitzWith L_G G}) := by
  refine sInf_structuredWdroPrimalReal_le_of_pointwise_quad
    ⟨fun _ ↦ Classical.arbitrary X, LipschitzWith.const' _⟩ (L := fun _ ↦ 1 + (L_G : ℝ) ^ 2)
    (fun _ _ ↦ by positivity) (fun _ hG ↦ (continuous_subsetReconLoss hG.continuous).measurable)
    (fun _ _ _ ↦ sq_nonneg _) (fun _ hG ↦ integrable_subsetReconLoss_of_compact hX hY hG.continuous)
    (structuredWdroBall_subset_nonempty (isKernelInFamily_univ_id μ₀) hε)
    (fun _ hG _ _ ↦ Eventually.of_forall fun s ↦ Eventually.of_forall fun r ↦
      quadLoss_sub_mul_jointCost_le_of_bound L_G.coe_nonneg (lt_add_one _)
        (subset_lipschitz_norm hG s.2 r.2))
    (fun _ hG ↦ structuredWdroPrimalReal_joint_le_euclideanSubset hX hY hG hε)

private lemma ae_quad_subset_condYX {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    {G : Y → X} {L_G : ℝ≥0} (hG : LipschitzWith L_G G)
    {lam : ℝ} (hlam : (L_G : ℝ) ^ 2 < lam) {ε : ℝ} {μ₀ : Measure (X × Y)}
    {π : Kernel (X × Y) (X × Y)}
    (hπ : π ∈ structuredWdroBall condYGivenXFamily
      (fun p : (X × Y) × (X × Y) ↦
        ‖(p.2.1 : EuclideanSpace ℝ (Fin n)) - p.1.1‖ ^ 2 +
          ‖(p.2.2 : EuclideanSpace ℝ (Fin m)) - p.1.2‖ ^ 2) ε μ₀) :
    ∀ᵐ s ∂μ₀, ∀ᵐ r ∂(π s),
      ‖(G r.2 : EuclideanSpace ℝ (Fin n)) - r.1‖ ^ 2 -
          lam * (‖(r.1 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2 +
            ‖(r.2 : EuclideanSpace ℝ (Fin m)) - s.2‖ ^ 2) ≤
        (lam / (lam - (L_G : ℝ) ^ 2)) * ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2 := by
  filter_upwards [ae_fst_eq_of_condYGivenXFamily (mem_structuredWdroBall_iff.mp hπ).1] with s hs
  filter_upwards [hs] with r hr
  rw [← hr, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    norm_sub_rev (r.2 : EuclideanSpace ℝ (Fin m)) (s.2 : EuclideanSpace ℝ (Fin m))]
  exact quadLoss_sub_mul_condYXCost_le_of_bound L_G.coe_nonneg hlam
    (by simpa only [norm_sub_rev] using subset_lipschitz_norm hG s.2 r.2)

/-- Compact Euclidean subset specialization of the conditional $P(Y|X)$ risk bound on
$X \subseteq \mathbb{R}^n$ and $Y \subseteq \mathbb{R}^m$. -/
theorem structuredWdroPrimalReal_condYX_le_euclideanSubset {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hX : IsCompact X) (hY : IsCompact Y) {G : Y → X} {L_G : ℝ≥0} (hG : LipschitzWith L_G G)
    {ε : ℝ} (hε : 0 ≤ ε) {μ₀ : Measure (X × Y)} [IsFiniteMeasure μ₀] :
    structuredWdroPrimalReal condYGivenXFamily
        (fun p : (X × Y) × (X × Y) ↦
          ‖(p.2.1 : EuclideanSpace ℝ (Fin n)) - p.1.1‖ ^ 2 +
            ‖(p.2.2 : EuclideanSpace ℝ (Fin m)) - p.1.2‖ ^ 2)
        ε μ₀ (fun s : X × Y ↦ ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2) ≤
      (Real.sqrt (∫ s : X × Y, ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2 ∂μ₀) +
        (L_G : ℝ) * Real.sqrt ε) ^ 2 := by
  have hsqrt : Real.sqrt (ε * (L_G : ℝ) ^ 2) = (L_G : ℝ) * Real.sqrt ε := by
    rw [Real.sqrt_mul hε, Real.sqrt_sq L_G.coe_nonneg, mul_comm]
  rw [← hsqrt]
  exact structuredWdroPrimalReal_le_of_pointwise_quad (L := (L_G : ℝ) ^ 2) (sq_nonneg _) hε
    (continuous_subsetReconLoss hG.continuous).measurable (fun _ ↦ sq_nonneg _)
    (integrable_subsetReconLoss_of_compact hX hY hG.continuous)
    (structuredWdroBall_subset_nonempty (isKernelInFamily_condYGivenX_id μ₀) hε)
    (fun _ hlam _ hπ ↦ ae_quad_subset_condYX hG hlam hπ)

/-- Infimal compact Euclidean subset specialization of the conditional $P(Y|X)$ risk bound. -/
theorem sInf_structuredWdroPrimalReal_condYX_le_euclideanSubset {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hX : IsCompact X) (hY : IsCompact Y) [Nonempty X] (L_G : ℝ≥0)
    {ε : ℝ} (hε : 0 ≤ ε) {μ₀ : Measure (X × Y)} [IsFiniteMeasure μ₀] :
    sInf ((fun G : Y → X ↦ structuredWdroPrimalReal condYGivenXFamily
      (fun p : (X × Y) × (X × Y) ↦
        ‖(p.2.1 : EuclideanSpace ℝ (Fin n)) - p.1.1‖ ^ 2 +
          ‖(p.2.2 : EuclideanSpace ℝ (Fin m)) - p.1.2‖ ^ 2)
      ε μ₀ (fun s : X × Y ↦ ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2)) ''
      {G : Y → X | LipschitzWith L_G G}) ≤
      sInf ((fun G : Y → X ↦
        (Real.sqrt (∫ s : X × Y, ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2 ∂μ₀) +
          (L_G : ℝ) * Real.sqrt ε) ^ 2) ''
        {G : Y → X | LipschitzWith L_G G}) :=
  sInf_structuredWdroPrimalReal_le_of_pointwise_quad
    ⟨fun _ ↦ Classical.arbitrary X, LipschitzWith.const' _⟩ (L := fun _ ↦ (L_G : ℝ) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (fun _ hG ↦ (continuous_subsetReconLoss hG.continuous).measurable)
    (fun _ _ _ ↦ sq_nonneg _) (fun _ hG ↦ integrable_subsetReconLoss_of_compact hX hY hG.continuous)
    (structuredWdroBall_subset_nonempty (isKernelInFamily_condYGivenX_id μ₀) hε)
    (fun _ hG _ hπ ↦ ae_quad_subset_condYX hG (lt_add_one _) hπ)
    (fun _ hG ↦ structuredWdroPrimalReal_condYX_le_euclideanSubset hX hY hG hε)

/-- Compact Euclidean subset equality between `OptimalTransport.bkmCondWdroBall` and
`OptimalTransport.structuredWdroBall condYGivenXFamily`. -/
theorem bkmCondWdroBall_eq_structuredWdroBall_euclideanSubset {n m : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin m)))
    {ε : ℝ} (hε : 0 ≤ ε) (μ₀ : Measure (X × Y)) :
    bkmCondWdroBall (X := X) (Y := Y)
        (fun q : Y × Y ↦ ENNReal.ofReal (‖(q.1 : EuclideanSpace ℝ (Fin m)) - q.2‖ ^ 2)) ε μ₀ =
      structuredWdroBall condYGivenXFamily
        (fun p : (X × Y) × (X × Y) ↦
          ‖(p.2.1 : EuclideanSpace ℝ (Fin n)) - p.1.1‖ ^ 2 +
            ‖(p.2.2 : EuclideanSpace ℝ (Fin m)) - p.1.2‖ ^ 2)
        ε μ₀ := by
  refine bkmCondWdroBall_eq_structuredWdroBall_of_eq
    (continuous_subsetProdSqCost X Y).measurable (continuous_subsetFiberSqCost Y).measurable
    (fun _ ↦ sq_nonneg _) (fun x y v ↦ ?_) hε μ₀
  simp [norm_sub_rev]

/-- Compact Euclidean subset specialization of the Blanchet–Kang–Murthy $c_{Y|X}$ risk bound. -/
theorem bkm_condCost_primal_le_euclideanSubset {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hX : IsCompact X) (hY : IsCompact Y) {G : Y → X} {L_G : ℝ≥0} (hG : LipschitzWith L_G G)
    {ε : ℝ} (hε : 0 ≤ ε) {μ₀ : Measure (X × Y)} [IsFiniteMeasure μ₀] :
    bkmCondWdroPrimalReal (X := X) (Y := Y)
        (fun q : Y × Y ↦ ENNReal.ofReal (‖(q.1 : EuclideanSpace ℝ (Fin m)) - q.2‖ ^ 2)) ε μ₀
        (fun s : X × Y ↦ ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2) ≤
      (Real.sqrt (∫ s : X × Y, ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2 ∂μ₀) +
        (L_G : ℝ) * Real.sqrt ε) ^ 2 := by
  rw [bkmCondWdroPrimalReal_def, bkmCondWdroBall_eq_structuredWdroBall_euclideanSubset X Y hε μ₀,
    ← structuredWdroPrimalReal_def]
  exact structuredWdroPrimalReal_condYX_le_euclideanSubset hX hY hG hε

/-- Infimal compact Euclidean subset specialization of the Blanchet–Kang–Murthy $c_{Y|X}$ risk
bound. -/
theorem sInf_bkm_condCost_primal_le_euclideanSubset {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hX : IsCompact X) (hY : IsCompact Y) [Nonempty X] (L_G : ℝ≥0)
    {ε : ℝ} (hε : 0 ≤ ε) {μ₀ : Measure (X × Y)} [IsFiniteMeasure μ₀] :
    sInf ((fun G : Y → X ↦ bkmCondWdroPrimalReal (X := X) (Y := Y)
      (fun q : Y × Y ↦ ENNReal.ofReal (‖(q.1 : EuclideanSpace ℝ (Fin m)) - q.2‖ ^ 2)) ε μ₀
      (fun s : X × Y ↦ ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2)) ''
      {G : Y → X | LipschitzWith L_G G}) ≤
      sInf ((fun G : Y → X ↦
        (Real.sqrt (∫ s : X × Y, ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2 ∂μ₀) +
          (L_G : ℝ) * Real.sqrt ε) ^ 2) ''
        {G : Y → X | LipschitzWith L_G G}) := by
  simp_rw [bkmCondWdroPrimalReal_def,
    bkmCondWdroBall_eq_structuredWdroBall_euclideanSubset X Y hε μ₀,
    ← structuredWdroPrimalReal_def]
  exact sInf_structuredWdroPrimalReal_condYX_le_euclideanSubset hX hY L_G hε

/-- Every Markov kernel in `OptimalTransport.bkmCondWdroBall` pushes $\mu_0$ forward to a
distribution within conditional Wasserstein radius $\varepsilon$ of $\mu_0$ on compact Euclidean
subsets $X \subseteq \mathbb{R}^n$ and $Y \subseteq \mathbb{R}^m$. -/
theorem condWasserstein_kernelPushforward_le_of_mem_bkmCondWdroBall_euclideanSubset {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hX : IsCompact X) (hY : IsCompact Y) [Nonempty Y]
    {ε : ℝ} {μ₀ : Measure (X × Y)} [IsProbabilityMeasure μ₀]
    {π : Kernel (X × Y) (X × Y)} [IsMarkovKernel π]
    (hπ : π ∈ bkmCondWdroBall (X := X) (Y := Y)
      (fun q : Y × Y ↦ ENNReal.ofReal (‖(q.1 : EuclideanSpace ℝ (Fin m)) - q.2‖ ^ 2)) ε μ₀) :
    @condWasserstein X Y _ _ ⟨inferInstance, inferInstance, hY.isClosed.polishSpace⟩ _
        (fun q : Y × Y ↦ ENNReal.ofReal (‖(q.1 : EuclideanSpace ℝ (Fin m)) - q.2‖ ^ 2))
        μ₀ (kernelPushforward π μ₀) _ _ ≤ ENNReal.ofReal ε := by
  rw [mem_bkmCondWdroBall_iff] at hπ
  have hcoup : TauCeti.IsCoupling (μ₀ ⊗ₘ π) μ₀ (kernelPushforward π μ₀) :=
    ⟨Measure.fst_compProd μ₀ π, snd_compProd_eq_kernelPushforward π μ₀⟩
  have hcost_meas : Measurable (condTransportCostYX (X := X) (fun q : Y × Y ↦
      ENNReal.ofReal (‖(q.1 : EuclideanSpace ℝ (Fin m)) - q.2‖ ^ 2))) :=
    measurable_condTransportCostYX
      (ENNReal.measurable_ofReal.comp (continuous_subsetFiberSqCost Y).measurable)
  have hjoint_le : condWassersteinJoint
      (fun q : Y × Y ↦ ENNReal.ofReal (‖(q.1 : EuclideanSpace ℝ (Fin m)) - q.2‖ ^ 2))
      μ₀ (kernelPushforward π μ₀) ≤ ENNReal.ofReal ε :=
    (condWassersteinJoint_le_lintegral hcoup).trans <|
      (Measure.lintegral_compProd hcost_meas).le.trans hπ.2
  have h_fst : μ₀.map Prod.fst = (kernelPushforward π μ₀).map Prod.fst :=
    (condWassersteinJoint_lt_top_iff_euclideanSubset hX hY μ₀ (kernelPushforward π μ₀)).mp
      (hjoint_le.trans_lt ENNReal.ofReal_lt_top)
  rw [← condWassersteinJoint_eq_condWasserstein_euclideanSubset hX hY h_fst]
  exact hjoint_le

private lemma ae_quad_subset_condXY {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (G : Y → X) {lam : ℝ} (hlam : 1 < lam) {ε : ℝ} {μ₀ : Measure (X × Y)}
    {π : Kernel (X × Y) (X × Y)}
    (hπ : π ∈ structuredWdroBall condXGivenYFamily
      (fun p : (X × Y) × (X × Y) ↦
        ‖(p.2.1 : EuclideanSpace ℝ (Fin n)) - p.1.1‖ ^ 2 +
          ‖(p.2.2 : EuclideanSpace ℝ (Fin m)) - p.1.2‖ ^ 2) ε μ₀) :
    ∀ᵐ s ∂μ₀, ∀ᵐ r ∂(π s),
      ‖(G r.2 : EuclideanSpace ℝ (Fin n)) - r.1‖ ^ 2 -
          lam * (‖(r.1 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2 +
            ‖(r.2 : EuclideanSpace ℝ (Fin m)) - s.2‖ ^ 2) ≤
        (lam / (lam - 1)) * ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2 := by
  filter_upwards [ae_snd_eq_of_condXGivenYFamily (mem_structuredWdroBall_iff.mp hπ).1] with s hs
  filter_upwards [hs] with r hr
  rw [← hr, sub_self, norm_zero, zero_pow two_ne_zero, add_zero,
    norm_sub_rev (r.1 : EuclideanSpace ℝ (Fin n)) (s.1 : EuclideanSpace ℝ (Fin n))]
  exact quadLoss_sub_mul_condXYCost_le (fun _ : Unit ↦ (G s.2 : EuclideanSpace ℝ (Fin n))) hlam
    (s.1 : EuclideanSpace ℝ (Fin n)) () (r.1 : EuclideanSpace ℝ (Fin n))

/-- Compact Euclidean subset specialization of the conditional $P(X|Y)$ risk bound on
$X \subseteq \mathbb{R}^n$ and $Y \subseteq \mathbb{R}^m$. -/
theorem structuredWdroPrimalReal_condXY_le_euclideanSubset {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hX : IsCompact X) (hY : IsCompact Y) {G : Y → X} (hG : Continuous G)
    {ε : ℝ} (hε : 0 ≤ ε) {μ₀ : Measure (X × Y)} [IsFiniteMeasure μ₀] :
    structuredWdroPrimalReal condXGivenYFamily
        (fun p : (X × Y) × (X × Y) ↦
          ‖(p.2.1 : EuclideanSpace ℝ (Fin n)) - p.1.1‖ ^ 2 +
            ‖(p.2.2 : EuclideanSpace ℝ (Fin m)) - p.1.2‖ ^ 2)
        ε μ₀ (fun s : X × Y ↦ ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2) ≤
      (Real.sqrt (∫ s : X × Y, ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2 ∂μ₀) +
        Real.sqrt ε) ^ 2 := by
  have h1 : Real.sqrt (ε * 1) = Real.sqrt ε := by rw [mul_one]
  rw [← h1]
  exact structuredWdroPrimalReal_le_of_pointwise_quad (L := 1) zero_le_one hε
    (continuous_subsetReconLoss hG).measurable (fun _ ↦ sq_nonneg _)
    (integrable_subsetReconLoss_of_compact hX hY hG)
    (structuredWdroBall_subset_nonempty (isKernelInFamily_condXGivenY_id μ₀) hε)
    (fun _ hlam _ hπ ↦ ae_quad_subset_condXY G hlam hπ)

/-- Infimal compact Euclidean subset specialization of the conditional $P(X|Y)$ risk bound. -/
theorem sInf_structuredWdroPrimalReal_condXY_le_euclideanSubset {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hX : IsCompact X) (hY : IsCompact Y) [Nonempty X] (L_G : ℝ≥0)
    {ε : ℝ} (hε : 0 ≤ ε) {μ₀ : Measure (X × Y)} [IsFiniteMeasure μ₀] :
    sInf ((fun G : Y → X ↦ structuredWdroPrimalReal condXGivenYFamily
      (fun p : (X × Y) × (X × Y) ↦
        ‖(p.2.1 : EuclideanSpace ℝ (Fin n)) - p.1.1‖ ^ 2 +
          ‖(p.2.2 : EuclideanSpace ℝ (Fin m)) - p.1.2‖ ^ 2)
      ε μ₀ (fun s : X × Y ↦ ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2)) ''
      {G : Y → X | LipschitzWith L_G G}) ≤
      sInf ((fun G : Y → X ↦
        (Real.sqrt (∫ s : X × Y, ‖(G s.2 : EuclideanSpace ℝ (Fin n)) - s.1‖ ^ 2 ∂μ₀) +
          Real.sqrt ε) ^ 2) ''
        {G : Y → X | LipschitzWith L_G G}) :=
  sInf_structuredWdroPrimalReal_le_of_pointwise_quad
    ⟨fun _ ↦ Classical.arbitrary X, LipschitzWith.const' _⟩ (L := fun _ ↦ 1)
    (fun _ _ ↦ zero_le_one) (fun _ hG ↦ (continuous_subsetReconLoss hG.continuous).measurable)
    (fun _ _ _ ↦ sq_nonneg _) (fun _ hG ↦ integrable_subsetReconLoss_of_compact hX hY hG.continuous)
    (structuredWdroBall_subset_nonempty (isKernelInFamily_condXGivenY_id μ₀) hε)
    (fun G _ _ hπ ↦ ae_quad_subset_condXY G (lt_add_one 1) hπ)
    (fun _ hG ↦ structuredWdroPrimalReal_condXY_le_euclideanSubset hX hY hG.continuous hε)

end CompactSubsetSpecializations

/-! ### Non-degenerate intended-domain joint non-vacuity witness -/

section NonVacuity

private lemma e2_norm_sq_eq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma integral_twoPoint_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a b : α) {f : α → ℝ} (hf : StronglyMeasurable f) :
    ∫ s, f s ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) =
      (f a + f b) / 2 := by
  have hint1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  have hint2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  have hhalf : (2⁻¹ : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hf, integral_dirac' _ _ hf, hhalf]
  ring

/-- Joint intended-domain non-vacuity witness on $\mathbb{R}^2 \times \mathbb{R}^2$: the
two-point probability measure $\mu_0 = \tfrac{1}{2}\delta_{((0,0),(1,0))} +
\tfrac{1}{2}\delta_{((1,2),(0,2))}$, linear operator $G(y) = 2y$ with exact Lipschitz constant
$L_G = 2$, and Wasserstein radius $\varepsilon = \tfrac{1}{4}$ jointly satisfy every hypothesis
and conclusion of the joint, $P(Y|X)$, Blanchet–Kang–Murthy $c_{Y|X}$, and $P(X|Y)$ risk
bounds, with positive empirical risk $\frac{9}{2}$ and strictly larger adversarial risk
$\frac{13}{2}$ attained by a non-identity perturbation kernel in the $P(Y|X)$ ball. -/
theorem nondegenerate_regularizationBounds_witness :
    ∃ (μ₀ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
      (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (π : Kernel (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure μ₀ ∧
      LipschitzWith (2 : ℝ≥0) G ∧
      (∀ y₁ y₂, G (y₁ + y₂) = G y₁ + G y₂) ∧
      (∀ (c : ℝ) (y : EuclideanSpace ℝ (Fin 2)), G (c • y) = c • G y) ∧
      Integrable (fun s ↦ ‖s.1‖ ^ 2 + ‖s.2‖ ^ 2) μ₀ ∧
      ∫ s, euclideanReconLoss G s ∂μ₀ = 9 / 2 ∧
      π ∈ structuredWdroBall condYGivenXFamily prodEuclideanSqCost (1 / 4) μ₀ ∧
      π ∈ bkmCondWdroBall (fun q ↦ ENNReal.ofReal (‖q.1 - q.2‖ ^ 2)) (1 / 4) μ₀ ∧
      expectedKernelLoss π μ₀ (euclideanReconLoss G) = 13 / 2 ∧
      structuredWdroPrimalReal (fun _ ↦ Set.univ) prodEuclideanSqCost (1 / 4) μ₀
          (euclideanReconLoss G) ≤
        (Real.sqrt (9 / 2) + Real.sqrt ((1 / 4 : ℝ) * (1 + ((2 : ℝ≥0) : ℝ) ^ 2))) ^ 2 ∧
      structuredWdroPrimalReal condYGivenXFamily prodEuclideanSqCost (1 / 4) μ₀
          (euclideanReconLoss G) ≤
        (Real.sqrt (9 / 2) + ((2 : ℝ≥0) : ℝ) * Real.sqrt (1 / 4)) ^ 2 ∧
      bkmCondWdroPrimalReal (fun q ↦ ENNReal.ofReal (‖q.1 - q.2‖ ^ 2)) (1 / 4) μ₀
          (euclideanReconLoss G) ≤
        (Real.sqrt (9 / 2) + ((2 : ℝ≥0) : ℝ) * Real.sqrt (1 / 4)) ^ 2 ∧
      structuredWdroPrimalReal condXGivenYFamily prodEuclideanSqCost (1 / 4) μ₀
          (euclideanReconLoss G) ≤
        (Real.sqrt (9 / 2) + Real.sqrt (1 / 4)) ^ 2 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let δ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (x₀, y₀) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (x₁, y₁)
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ (2 : ℝ) • y
  let T := fun s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ (s.1, s.2 + δ)
  have hT_meas : Measurable T := measurable_fst.prodMk (measurable_snd.add_const δ)
  let π := Kernel.deterministic T hT_meas
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, ENNReal.inv_two_add_inv_two]⟩
  have hG_lip : LipschitzWith (2 : ℝ≥0) G := by
    rw [lipschitzWith_iff_dist_le_mul]; intro a b; rw [dist_eq_norm, dist_eq_norm]
    change ‖(2 : ℝ) • a - (2 : ℝ) • b‖ ≤ ((2 : ℝ≥0) : ℝ) * ‖a - b‖
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hμ₀_mom : Integrable (fun s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖s.1‖ ^ 2 + ‖s.2‖ ^ 2) μ₀ :=
    Integrable.add_measure
      ((integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num)))
      ((integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num)))
  have hloss_sm : StronglyMeasurable (euclideanReconLoss G) :=
    (continuous_euclideanReconLoss hG_lip.continuous).stronglyMeasurable
  have hloss_int_eq : ∫ s, euclideanReconLoss G s ∂μ₀ = 9 / 2 := by
    have hl0 : euclideanReconLoss G (x₀, y₀) = 4 := by
      rw [euclideanReconLoss_mk, e2_norm_sq_eq]; simp [G, x₀, y₀]; norm_num
    have hl1 : euclideanReconLoss G (x₁, y₁) = 5 := by
      rw [euclideanReconLoss_mk, e2_norm_sq_eq]; simp [G, x₁, y₁]; norm_num
    dsimp only [μ₀]; rw [integral_twoPoint_dirac _ _ hloss_sm, hl0, hl1]; norm_num
  have hδ_sq : ‖δ‖ ^ 2 = 1 / 4 := by rw [e2_norm_sq_eq]; simp [δ]; norm_num
  have hπ_ball : π ∈ structuredWdroBall condYGivenXFamily prodEuclideanSqCost (1 / 4) μ₀ := by
    rw [mem_structuredWdroBall_iff]
    have hK : IsKernelInFamily condYGivenXFamily μ₀ π := by
      rw [isKernelInFamily_iff]; refine ⟨inferInstance, Eventually.of_forall fun s ↦ ?_⟩
      let P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
        ⟨π s, inferInstance⟩
      change P ∈ condYGivenXFamily s; rw [mem_condYGivenXFamily_iff_map_fst]
      apply ProbabilityMeasure.toMeasure_injective; rw [ProbabilityMeasure.toMeasure_map]
      change (Kernel.deterministic T hT_meas s).map Prod.fst =
        (diracProba s.1 : Measure (EuclideanSpace ℝ (Fin 2)))
      rw [Kernel.deterministic_apply, Measure.map_dirac' measurable_fst]; rfl
    have hcost_int_s : ∀ s, ∫ r, prodEuclideanSqCost (s, r) ∂(π s) = 1 / 4 := fun s ↦ by
      have hsm : StronglyMeasurable (fun r ↦ prodEuclideanSqCost (s, r)) :=
        (continuous_prodEuclideanSqCost.comp
          (continuous_const.prodMk continuous_id)).stronglyMeasurable
      change ∫ r, prodEuclideanSqCost (s, r) ∂(Kernel.deterministic T hT_meas s) = 1 / 4
      rw [Kernel.deterministic_apply, integral_dirac' _ _ hsm, prodEuclideanSqCost_mk]; simp [hδ_sq]
    refine ⟨hK, Eventually.of_forall fun s ↦ ?_, ?_, ?_⟩
    · change Integrable (fun r ↦ prodEuclideanSqCost (s, r)) (Kernel.deterministic T hT_meas s)
      rw [Kernel.deterministic_apply]; exact integrable_dirac (by simp)
    · simp_rw [hcost_int_s]; exact integrable_const _
    · simp_rw [hcost_int_s]; simp
  have hπ_bkm : π ∈ bkmCondWdroBall (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (‖q.1 - q.2‖ ^ 2)) (1 / 4) μ₀ := by
    rw [bkmCondWdroBall_eq_structuredWdroBall (by norm_num) μ₀]; exact hπ_ball
  have hexp_loss : expectedKernelLoss π μ₀ (euclideanReconLoss G) = 13 / 2 := by
    have hinner : ∀ s, ∫ r, euclideanReconLoss G r ∂(π s) = euclideanReconLoss G (T s) := fun s ↦ by
      change ∫ r, euclideanReconLoss G r ∂(Kernel.deterministic T hT_meas s) = _
      rw [Kernel.deterministic_apply, integral_dirac' _ _ hloss_sm]
    have hT0 : euclideanReconLoss G (T (x₀, y₀)) = 9 := by
      rw [euclideanReconLoss_mk, e2_norm_sq_eq]; simp [G, x₀, y₀, δ]; norm_num
    have hT1 : euclideanReconLoss G (T (x₁, y₁)) = 4 := by
      rw [euclideanReconLoss_mk, e2_norm_sq_eq]; simp [G, x₁, y₁, δ]; norm_num
    have hTs_sm : StronglyMeasurable (fun s ↦ euclideanReconLoss G (T s)) :=
      hloss_sm.comp_measurable hT_meas
    rw [expectedKernelLoss_def]; simp_rw [hinner]
    dsimp only [μ₀]; rw [integral_twoPoint_dirac _ _ hTs_sm, hT0, hT1]; norm_num
  have h04 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  refine ⟨μ₀, G, π, hμ₀_prob, hG_lip, fun y₁ y₂ ↦ smul_add 2 y₁ y₂,
    fun c y ↦ smul_comm 2 c y, hμ₀_mom, hloss_int_eq, hπ_ball, hπ_bkm, hexp_loss,
    hloss_int_eq ▸ structuredWdroPrimalReal_joint_le hG_lip h04 hμ₀_mom,
    hloss_int_eq ▸ structuredWdroPrimalReal_condYX_le hG_lip h04 hμ₀_mom,
    hloss_int_eq ▸ bkm_condCost_primal_le hG_lip h04 hμ₀_mom,
    hloss_int_eq ▸ structuredWdroPrimalReal_condXY_le hG_lip h04 hμ₀_mom⟩

end NonVacuity

end OptimalTransport

end Papers.arxiv_2606_30230
