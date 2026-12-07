module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Chen, "Synchronization of Frequency
   Modulated Multi-Agent Systems", arXiv:2108.06719 (v1), https://arxiv.org/abs/2108.06719.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Papers.arxiv_2108_06719.Defs

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Nonlinear Frequency Observer Gain Design and Error Transformation

Formalizes Section III (``, lines 395–560 and 736–811) of Zhiyong Chen,
*Synchronization of Frequency Modulated Multi-Agent Systems*, `arXiv:2108.06719v1`, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2108_06719.kVec`, `Papers.arxiv_2108_06719.observerGainK`,
  `Papers.arxiv_2108_06719.observerGainKFDeriv`,
  `Papers.arxiv_2108_06719.hasFDerivAt_observerGainK`: nonlinear observer gain operator
  $K(\hat x) = K_o f(\hat x)^\top / \|f(\hat x)\|^2$, right-inverse identity, operator-norm
  bounds, and Fréchet derivative formula.
* `Papers.arxiv_2108_06719.observerKappa`, `Papers.arxiv_2108_06719.observerMu`,
  `Papers.arxiv_2108_06719.observerNu`,
  `Papers.arxiv_2108_06719.hasDerivWithinAt_observerNu_and_tildeX`: explicit observer injection
  laws $(\mu, \kappa)$ and transformed error ODEs in $(\nu, \tilde x)$ coordinates.
* `Papers.arxiv_2108_06719.exists_observer_annulus_bounds`: compact-annulus Lipschitz and
  operator-norm bounds $\alpha, \theta, b_x, b_K > 0$.
* `Papers.arxiv_2108_06719.planarSkewMatrix`,
  `Papers.arxiv_2108_06719.no_twoArg_kappa_error_reduction_example1`,
  `Papers.arxiv_2108_06719.carrierFreq_smul_add_observerKappa`: two-argument $\kappa$
  counterexample on Example 1's carrier and measured-carrier algebraic equivalence.
* `Papers.arxiv_2108_06719.norm_eq_of_skewSymm_fmOscillator`,
  `Papers.arxiv_2108_06719.exists_observer_lyapunov_planar`,
  `Papers.arxiv_2108_06719.exists_observer_lyapunov_planar_scaled`: skew-symmetric oscillator
  norm conservation and planar observer Lyapunov construction.

## Source correspondence

* `FMMAS.tex`, Section III (``):
  - `\eqref{Kdef}` (lines 452–468) and lines 509–520: `kVec`, `observerGainK`,
    `observerGainK_apply_self`, `opNorm_observerGainK_le`, `observerGainKFDeriv`,
    `hasFDerivAt_observerGainK`.
  - `\eqref{nu}`–`\eqref{tildexdynamics}` (lines 478–535): `observerKappa`, `observerMu`,
    `observerNu`, `hasDerivWithinAt_observerNu_and_tildeX`.
  - `\eqref{bx}`–`\eqref{bK}` (lines 538–554): `exists_observer_annulus_bounds`.
  - `\eqref{observer}` (line 410) vs. line 534 and Example 1 line 1576: `planarSkewMatrix`,
    `no_twoArg_kappa_error_reduction_example1`, `carrierFreq_smul_add_observerKappa`.
  - Remark 3.3 (lines 736–747): `norm_eq_of_skewSymm_fmOscillator`.
  - Corollary 3.1 (``, lines 754–810): `exists_observer_lyapunov_planar`,
    `exists_observer_lyapunov_planar_scaled`.
-/

public section

namespace Papers.arxiv_2108_06719

open Filter Matrix Set Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Observer Gain Operator $K(\hat x)$ and Its Fréchet Derivative -/

/-- Euclidean column vector in $\mathbb{R}^p$ represented by $K_o \in \mathbb{R}^{p \times 1}$. -/
noncomputable def kVec {p : ℕ} (K_o : Matrix (Fin p) (Fin 1) ℝ) : EuclideanSpace ℝ (Fin p) :=
  K_o.toEuclideanLin (WithLp.toLp 2 fun _ ↦ 1)

theorem kVec_def {p : ℕ} (K_o : Matrix (Fin p) (Fin 1) ℝ) :
    kVec K_o = K_o.toEuclideanLin (WithLp.toLp 2 fun _ ↦ 1) := by rfl

@[simp]
theorem toEuclideanLin_kVec {p r : ℕ} (P : Matrix (Fin r) (Fin p) ℝ)
    (K_o : Matrix (Fin p) (Fin 1) ℝ) : P.toEuclideanLin (kVec K_o) = kVec (P * K_o) := by
  ext i
  change (P *ᵥ (K_o *ᵥ fun _ : Fin 1 ↦ (1 : ℝ))) i = ((P * K_o) *ᵥ fun _ : Fin 1 ↦ (1 : ℝ)) i
  rw [Matrix.mulVec_mulVec]

theorem toEuclideanLin_mul_eq_smul_kVec {p r : ℕ} (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (E : Matrix (Fin 1) (Fin r) ℝ) (σ : EuclideanSpace ℝ (Fin r)) :
    (K_o * E).toEuclideanLin σ = ((E.toEuclideanLin σ).ofLp 0) • kVec K_o := by
  have hE : E.toEuclideanLin σ =
      ((E.toEuclideanLin σ).ofLp 0) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext i; fin_cases i; simp
  have hmul : (K_o * E).toEuclideanLin σ = K_o.toEuclideanLin (E.toEuclideanLin σ) := by
    ext i; change ((K_o * E) *ᵥ σ.ofLp) i = (K_o *ᵥ (E *ᵥ σ.ofLp)) i; rw [Matrix.mulVec_mulVec]
  conv_lhs => rw [hmul, hE]
  rw [LinearMap.map_smul, kVec_def]

private noncomputable def rankOneMap {p q : ℕ} (k : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin q))
    (EuclideanSpace ℝ (Fin p))).flip k).comp (innerSL ℝ)

@[simp]
private theorem rankOneMap_apply {p q : ℕ} (k : EuclideanSpace ℝ (Fin p))
    (w v : EuclideanSpace ℝ (Fin q)) : rankOneMap k w v = ⟪w, v⟫ • k := by rfl

private theorem opNorm_rankOneMap_apply_le {p q : ℕ} (k : EuclideanSpace ℝ (Fin p))
    (w : EuclideanSpace ℝ (Fin q)) : ‖rankOneMap k w‖ ≤ ‖k‖ * ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg k) (norm_nonneg w))
    fun v ↦ ?_
  rw [rankOneMap_apply, norm_smul, Real.norm_eq_abs]
  calc |⟪w, v⟫| * ‖k‖ ≤ (‖w‖ * ‖v‖) * ‖k‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm w v) (norm_nonneg k)
    _ = ‖k‖ * ‖w‖ * ‖v‖ := by ring

/-- Nonlinear observer gain operator $K(\hat x) = K_o f(\hat x)^\top / \|f(\hat x)\|^2$ mapping
$v \in \mathbb{R}^q$ to $(\langle f(\hat x), v \rangle / \|f(\hat x)\|^2) K_o$. -/
noncomputable def observerGainK {p q : ℕ} (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) (xHat : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  rankOneMap (kVec K_o) ((‖f xHat‖ ^ 2)⁻¹ • f xHat)

theorem observerGainK_def {p q : ℕ} (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) (xHat : EuclideanSpace ℝ (Fin q)) :
    observerGainK K_o f xHat =
      (‖f xHat‖ ^ 2)⁻¹ • (innerSL ℝ (f xHat)).smulRight (kVec K_o) := by
  ext v; simp [observerGainK, smul_smul]

@[simp]
theorem observerGainK_apply {p q : ℕ} (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (xHat v : EuclideanSpace ℝ (Fin q)) :
    observerGainK K_o f xHat v = (⟪f xHat, v⟫ / ‖f xHat‖ ^ 2) • kVec K_o := by
  simp [observerGainK, div_eq_inv_mul, smul_smul]

theorem observerGainK_apply_self {p q : ℕ} (K_o : Matrix (Fin p) (Fin 1) ℝ)
    {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)} {xHat : EuclideanSpace ℝ (Fin q)}
    (hf : f xHat ≠ 0) : observerGainK K_o f xHat (f xHat) = kVec K_o := by
  rw [observerGainK_apply, real_inner_self_eq_norm_sq,
    div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hf)), one_smul]

theorem observerGainK_apply_smul_self {p q : ℕ} (K_o : Matrix (Fin p) (Fin 1) ℝ)
    {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)} {xHat : EuclideanSpace ℝ (Fin q)}
    (hf : f xHat ≠ 0) (s : ℝ) : observerGainK K_o f xHat (s • f xHat) = s • kVec K_o := by
  rw [map_smul, observerGainK_apply_self K_o hf]

theorem observerGainK_apply_toEuclideanLin_smul_self {p q r : ℕ}
    (K_o : Matrix (Fin p) (Fin 1) ℝ) (E : Matrix (Fin 1) (Fin r) ℝ)
    {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)} {xHat : EuclideanSpace ℝ (Fin q)}
    (hf : f xHat ≠ 0) (σ : EuclideanSpace ℝ (Fin r)) :
    observerGainK K_o f xHat (((E.toEuclideanLin σ).ofLp 0) • f xHat) =
      (K_o * E).toEuclideanLin σ := by
  rw [observerGainK_apply_smul_self K_o hf, toEuclideanLin_mul_eq_smul_kVec]

@[simp]
theorem toEuclideanCLM_comp_observerGainK {p q : ℕ} (P : Matrix (Fin p) (Fin p) ℝ)
    (K_o : Matrix (Fin p) (Fin 1) ℝ) (f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (xHat : EuclideanSpace ℝ (Fin q)) :
    (toEuclideanCLM (𝕜 := ℝ) P).comp (observerGainK K_o f xHat) =
      observerGainK (P * K_o) f xHat := by
  ext v i; simp [Matrix.toEuclideanCLM_apply P, observerGainK_apply]

theorem opNorm_observerGainK_le {p q : ℕ} (K_o : Matrix (Fin p) (Fin 1) ℝ)
    {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)} {xHat : EuclideanSpace ℝ (Fin q)}
    (hf : f xHat ≠ 0) : ‖observerGainK K_o f xHat‖ ≤ ‖kVec K_o‖ / ‖f xHat‖ := by
  have hpos : 0 < ‖f xHat‖ := norm_pos_iff.mpr hf
  calc ‖observerGainK K_o f xHat‖
      ≤ ‖kVec K_o‖ * ‖(‖f xHat‖ ^ 2)⁻¹ • f xHat‖ := opNorm_rankOneMap_apply_le (kVec K_o) _
    _ = ‖kVec K_o‖ * ((‖f xHat‖ ^ 2)⁻¹ * ‖f xHat‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hpos))]
    _ = ‖kVec K_o‖ / ‖f xHat‖ := by field_simp [hpos.ne']

theorem opNorm_toEuclideanCLM_comp_observerGainK_le {p q : ℕ}
    (P : Matrix (Fin p) (Fin p) ℝ) (K_o : Matrix (Fin p) (Fin 1) ℝ)
    {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)} {xHat : EuclideanSpace ℝ (Fin q)}
    (hf : f xHat ≠ 0) :
    ‖(toEuclideanCLM (𝕜 := ℝ) P).comp (observerGainK K_o f xHat)‖ ≤
      ‖(P * K_o).toEuclideanLin (WithLp.toLp 2 fun _ ↦ 1)‖ / ‖f xHat‖ := by
  rw [toEuclideanCLM_comp_observerGainK, ← kVec_def]; exact opNorm_observerGainK_le (P * K_o) hf

/-- Fréchet derivative operator of $\hat x \mapsto K(\hat x)$ at $\hat x$, sending a tangent
vector $\dot{\hat x} \in \mathbb{R}^q$ and $v \in \mathbb{R}^q$ to
$((\|f(\hat x)\|^2 \langle Df(\hat x)\dot{\hat x}, v \rangle -
  2 \langle f(\hat x), Df(\hat x)\dot{\hat x} \rangle \langle f(\hat x), v \rangle) /
  \|f(\hat x)\|^4) K_o$. -/
noncomputable def observerGainKFDeriv {p q : ℕ} (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) (xHat : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (rankOneMap (kVec K_o)).comp ((‖f xHat‖ ^ 4)⁻¹ •
    (‖f xHat‖ ^ 2 • fderiv ℝ f xHat -
      (2 : ℝ) • ((innerSL ℝ (f xHat)).comp (fderiv ℝ f xHat)).smulRight (f xHat)))

@[simp]
theorem observerGainKFDeriv_apply {p q : ℕ} (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (xHat xHatDot v : EuclideanSpace ℝ (Fin q)) :
    observerGainKFDeriv K_o f xHat xHatDot v =
      ((‖f xHat‖ ^ 2 * ⟪fderiv ℝ f xHat xHatDot, v⟫ -
        2 * ⟪f xHat, fderiv ℝ f xHat xHatDot⟫ * ⟪f xHat, v⟫) / ‖f xHat‖ ^ 4) • kVec K_o := by
  simp only [observerGainKFDeriv, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
    FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, rankOneMap_apply, real_inner_smul_left, inner_sub_left, smul_smul]
  congr 1; ring

/-- Fréchet differentiability of $\hat x \mapsto K(\hat x)$ at any point with $f(\hat x) \neq 0$
when $f \in C^1$. -/
theorem hasFDerivAt_observerGainK {p q : ℕ} (K_o : Matrix (Fin p) (Fin 1) ℝ)
    {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)} (hf : ContDiff ℝ 1 f)
    {xHat : EuclideanSpace ℝ (Fin q)} (hx : f xHat ≠ 0) :
    HasFDerivAt (observerGainK K_o f) (observerGainKFDeriv K_o f xHat) xHat := by
  have hf_diff : HasFDerivAt f (fderiv ℝ f xHat) xHat :=
    (hf.differentiable one_ne_zero xHat).hasFDerivAt
  have hnorm_ne : ‖f xHat‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hsq : HasFDerivAt (fun y ↦ ‖f y‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ (f xHat)).comp (fderiv ℝ f xHat)) xHat := by
    rw [show (fun y ↦ ‖f y‖ ^ 2) = fun y ↦ ⟪f y, f y⟫ from
      funext fun y ↦ (real_inner_self_eq_norm_sq (f y)).symm]
    refine (hf_diff.inner (𝕜 := ℝ) hf_diff).congr_fderiv ?_
    ext dy; simp [fderivInnerCLM, real_inner_comm (f xHat), two_mul]
  have hinv : HasFDerivAt (fun y ↦ (‖f y‖ ^ 2)⁻¹)
      (-((‖f xHat‖ ^ 2) ^ 2)⁻¹ • ((2 : ℝ) • (innerSL ℝ (f xHat)).comp (fderiv ℝ f xHat)))
      xHat := by
    refine ((hasDerivAt_inv hnorm_ne).hasFDerivAt.comp xHat hsq).congr_fderiv ?_
    ext dy; simp; ring
  have hquot : HasFDerivAt (fun y ↦ (‖f y‖ ^ 2)⁻¹ • f y)
      ((‖f xHat‖ ^ 4)⁻¹ • (‖f xHat‖ ^ 2 • fderiv ℝ f xHat -
        (2 : ℝ) • ((innerSL ℝ (f xHat)).comp (fderiv ℝ f xHat)).smulRight (f xHat))) xHat := by
    refine (hinv.smul hf_diff).congr_fderiv ?_
    ext dy i
    simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have h4 : ‖f xHat‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hx)
    field_simp [hnorm_ne, h4]; ring
  exact (rankOneMap (kVec K_o)).hasFDerivAt.comp xHat hquot

/-! ### 2. Explicit Observer Injections $\kappa, \mu$ and Transformed Error ODEs -/

/-- Explicit observer state-injection law
$\kappa(x, \hat x, \hat\sigma) = -\beta \tilde x - f(x) E K(\hat x) \tilde x -
  [f(\hat x) - f(x)] \hat\omega$ with $\tilde x = \hat x - x$ and
$\hat\omega = E \hat\sigma + \omega_c$. -/
noncomputable def observerKappa {p q : ℕ}
    (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ) (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) (β : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin q)) (σHat : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin q) :=
  -β • (xHat - x) -
    ((E.toEuclideanLin (observerGainK K_o f xHat (xHat - x))).ofLp 0) • f x -
    carrierFreq E ω_c σHat • (f xHat - f x)

theorem observerKappa_def {p q : ℕ}
    (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ) (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) (β : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin q)) (σHat : EuclideanSpace ℝ (Fin p)) :
    observerKappa E ω_c K_o f β x xHat σHat =
      -β • (xHat - x) -
        ((E.toEuclideanLin (observerGainK K_o f xHat (xHat - x))).ofLp 0) • f x -
        carrierFreq E ω_c σHat • (f xHat - f x) := by rfl

@[simp]
theorem observerKappa_self {p q : ℕ}
    (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ) (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin q)) (σHat : EuclideanSpace ℝ (Fin p)) :
    observerKappa E ω_c K_o f β x x σHat = 0 := by simp [observerKappa]

private noncomputable def observerKPrime {p q : ℕ}
    (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ) (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) (β : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin q)) (σHat : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  observerGainKFDeriv K_o f xHat
    (carrierFreq E ω_c σHat • f xHat + f_o x + observerKappa E ω_c K_o f β x xHat σHat)

private noncomputable def observerBarMu {p q : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (E : Matrix (Fin 1) (Fin p) ℝ) (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (x xHat : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin p) :=
  -(S - K_o * E).toEuclideanLin (observerGainK K_o f xHat (xHat - x)) -
    observerGainK K_o f xHat
      (((E.toEuclideanLin (observerGainK K_o f xHat (xHat - x))).ofLp 0) • (f xHat - f x))

/-- Explicit observer frequency-state injection law
$\mu(x, \hat x, \hat\sigma) = K(\hat x)\kappa + K(\hat x)[f(\hat x) - f(x)]\hat\omega +
K'(x, \hat x, \hat\sigma)\tilde x + \bar\mu(x, \hat x)$. -/
noncomputable def observerMu {p q : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) (β : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin q)) (σHat : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  observerGainK K_o f xHat (observerKappa E ω_c K_o f β x xHat σHat) +
    observerGainK K_o f xHat (carrierFreq E ω_c σHat • (f xHat - f x)) +
    observerKPrime E ω_c K_o f f_o β x xHat σHat (xHat - x) + observerBarMu S E K_o f x xHat

theorem observerMu_def {p q : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) (β : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin q)) (σHat : EuclideanSpace ℝ (Fin p)) :
    observerMu S E ω_c K_o f f_o β x xHat σHat =
      observerGainK K_o f xHat (observerKappa E ω_c K_o f β x xHat σHat) +
        observerGainK K_o f xHat (carrierFreq E ω_c σHat • (f xHat - f x)) +
        observerGainKFDeriv K_o f xHat
          (carrierFreq E ω_c σHat • f xHat + f_o x + observerKappa E ω_c K_o f β x xHat σHat)
          (xHat - x) +
        (-(S - K_o * E).toEuclideanLin (observerGainK K_o f xHat (xHat - x)) -
          observerGainK K_o f xHat
            (((E.toEuclideanLin (observerGainK K_o f xHat (xHat - x))).ofLp 0) •
              (f xHat - f x))) := by rfl

@[simp]
theorem observerMu_self {p q : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin q)) (σHat : EuclideanSpace ℝ (Fin p)) :
    observerMu S E ω_c K_o f f_o β x x σHat = 0 := by simp [observerMu, observerBarMu]

/-- Transformed frequency-estimation error variable
$\nu(t) = (\hat\sigma(t) - \sigma(t)) - K(\hat x(t))(\hat x(t) - x(t))$. -/
noncomputable def observerNu {p q : ℕ} (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (x : ℝ → EuclideanSpace ℝ (Fin q)) (σ : ℝ → EuclideanSpace ℝ (Fin p))
    (hat_x : ℝ → EuclideanSpace ℝ (Fin q)) (hat_σ : ℝ → EuclideanSpace ℝ (Fin p))
    (t : ℝ) : EuclideanSpace ℝ (Fin p) :=
  (hat_σ t - σ t) - observerGainK K_o f (hat_x t) (hat_x t - x t)

theorem observerNu_def {p q : ℕ} (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (x : ℝ → EuclideanSpace ℝ (Fin q)) (σ : ℝ → EuclideanSpace ℝ (Fin p))
    (hat_x : ℝ → EuclideanSpace ℝ (Fin q)) (hat_σ : ℝ → EuclideanSpace ℝ (Fin p)) :
    observerNu K_o f x σ hat_x hat_σ =
      fun t ↦ (hat_σ t - σ t) - observerGainK K_o f (hat_x t) (hat_x t - x t) := by rfl

@[simp]
theorem observerNu_apply {p q : ℕ} (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (x : ℝ → EuclideanSpace ℝ (Fin q)) (σ : ℝ → EuclideanSpace ℝ (Fin p))
    (hat_x : ℝ → EuclideanSpace ℝ (Fin q)) (hat_σ : ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    observerNu K_o f x σ hat_x hat_σ t =
      (hat_σ t - σ t) - observerGainK K_o f (hat_x t) (hat_x t - x t) := by rfl

/-- Exact transformed error ODEs for the observer error coordinates
$\tilde x(t) = \hat x(t) - x(t)$ and
$\nu(t) = (\hat\sigma(t) - \sigma(t)) - K(\hat x(t)) \tilde x(t)$ on $[0, \infty)$. -/
theorem hasDerivWithinAt_observerNu_and_tildeX {p m q : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin m) ℝ}
    {E : Matrix (Fin 1) (Fin p) ℝ} {ω_c : ℝ} {K_o : Matrix (Fin p) (Fin 1) ℝ}
    {f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)} {β : ℝ}
    {σ : ℝ → EuclideanSpace ℝ (Fin p)} {χ : ℝ → EuclideanSpace ℝ (Fin m)}
    {x hat_x : ℝ → EuclideanSpace ℝ (Fin q)} {hat_σ : ℝ → EuclideanSpace ℝ (Fin p)}
    (hf : ContDiff ℝ 1 f) (hOsc : IsFMOscillator S B E ω_c f f_o σ χ x)
    (hObs : IsFrequencyObserver S E ω_c f f_o
      (observerMu S E ω_c K_o f f_o β) (observerKappa E ω_c K_o f β) x hat_σ hat_x) :
    (hat_x 0 - x 0 = 0 ∧ observerNu K_o f x σ hat_x hat_σ 0 = hat_σ 0 - σ 0) ∧
    (∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ hat_x s - x s)
        (((E.toEuclideanLin (observerNu K_o f x σ hat_x hat_σ t)).ofLp 0) • f (x t) -
          β • (hat_x t - x t)) (Ici 0) t) ∧
    (∀ t ∈ Ici (0 : ℝ), f (hat_x t) ≠ 0 →
      HasDerivWithinAt (observerNu K_o f x σ hat_x hat_σ)
        ((S - K_o * E).toEuclideanLin (observerNu K_o f x σ hat_x hat_σ t) +
          observerGainK K_o f (hat_x t)
            (((E.toEuclideanLin (observerNu K_o f x σ hat_x hat_σ t)).ofLp 0) •
              (f (hat_x t) - f (x t))) -
          B.toEuclideanLin (χ t)) (Ici 0) t) := by
  rw [isFMOscillator_iff] at hOsc; rw [isFrequencyObserver_iff] at hObs
  rcases hOsc with ⟨hσ, hx⟩; rcases hObs with ⟨hx0, hhat_σ, hhat_x⟩
  have htilde0 : hat_x 0 - x 0 = 0 := sub_eq_zero.mpr hx0
  have hnu0 : observerNu K_o f x σ hat_x hat_σ 0 = hat_σ 0 - σ 0 := by simp [observerNu, htilde0]
  have htilde_raw : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ hat_x s - x s)
        (((E.toEuclideanLin (hat_σ t - σ t)).ofLp 0) • f (x t) +
          carrierFreq E ω_c (hat_σ t) • (f (hat_x t) - f (x t)) +
          observerKappa E ω_c K_o f β (x t) (hat_x t) (hat_σ t)) (Ici 0) t := fun t ht ↦ by
    refine ((hhat_x t ht).sub (hx t ht)).congr_deriv ?_
    rw [← carrierFreq_sub E ω_c (hat_σ t) (σ t), sub_smul, smul_sub]; abel
  have htilde : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ hat_x s - x s)
        (((E.toEuclideanLin (observerNu K_o f x σ hat_x hat_σ t)).ofLp 0) • f (x t) -
          β • (hat_x t - x t)) (Ici 0) t := fun t ht ↦ by
    refine (htilde_raw t ht).congr_deriv ?_
    simp only [observerKappa, observerNu_apply, map_sub, PiLp.sub_apply, sub_smul, neg_smul]; abel
  refine ⟨⟨htilde0, hnu0⟩, htilde, fun t ht hft ↦ ?_⟩
  have hK : HasDerivWithinAt (fun s ↦ observerGainK K_o f (hat_x s))
      (observerKPrime E ω_c K_o f f_o β (x t) (hat_x t) (hat_σ t)) (Ici 0) t :=
    (hasFDerivAt_observerGainK K_o hf hft).comp_hasDerivWithinAt t (hhat_x t ht)
  have hKtilde := hK.clm_apply (htilde_raw t ht)
  have hσ_diff : HasDerivWithinAt (fun s ↦ hat_σ s - σ s)
      (S.toEuclideanLin (hat_σ t - σ t) +
        observerMu S E ω_c K_o f f_o β (x t) (hat_x t) (hat_σ t) -
        B.toEuclideanLin (χ t)) (Ici 0) t := by
    refine ((hhat_σ t ht).sub (hσ t ht)).congr_deriv ?_; rw [map_sub]; abel
  refine (hσ_diff.sub hKtilde).congr_deriv ?_
  simp only [observerMu, observerBarMu, observerNu_apply, map_add, map_sub, LinearMap.sub_apply,
    PiLp.sub_apply, smul_sub, sub_smul, observerGainK_apply_toEuclideanLin_smul_self K_o E hft]
  abel

/-! ### 3. Compact-Annulus Lipschitz and Gain Bounds $\alpha, \theta, b_x, b_K$ -/

private theorem abs_toEuclideanLin_fin_one_le {p : ℕ} (E : Matrix (Fin 1) (Fin p) ℝ)
    (ν : EuclideanSpace ℝ (Fin p)) : |(E.toEuclideanLin ν).ofLp 0| ≤ ‖E‖ * ‖ν‖ := by
  have h1 : |(E.toEuclideanLin ν).ofLp 0| = ‖E.toEuclideanLin ν‖ := by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  rw [h1, Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.le_opNorm
    ((toEuclideanLin (𝕜 := ℝ) (m := Fin 1) (n := Fin p)).trans
      LinearMap.toContinuousLinearMap E) ν

/-- Existence of positive observer bounds $\alpha, \theta, b_x, b_K > 0$ on the compact
oscillation annulus $\underline\alpha \le \|x\| \le \bar\alpha$,
$\|\tilde x\| \le b_x \le \underline\alpha / 2$. -/
theorem exists_observer_annulus_bounds {p q : ℕ}
    {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (hf_diff : ContDiff ℝ 1 f) (hf_ne : ∀ v, v ≠ 0 → f v ≠ 0)
    {α_low α_high : ℝ} (hα_pos : 0 < α_low) (hα_le : α_low ≤ α_high)
    (E : Matrix (Fin 1) (Fin p) ℝ) (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (P : Matrix (Fin p) (Fin p) ℝ) :
    ∃ α θ b_x b_K : ℝ,
      0 < α ∧ 0 < θ ∧ 0 < b_x ∧ 0 < b_K ∧ b_x ≤ α_low / 2 ∧
      (∀ x xTilde : EuclideanSpace ℝ (Fin q),
        α_low ≤ ‖x‖ → ‖x‖ ≤ α_high → ‖xTilde‖ ≤ α_low / 2 →
          f (x + xTilde) ≠ 0 ∧
          (∀ ν : EuclideanSpace ℝ (Fin p),
            ‖((E.toEuclideanLin ν).ofLp 0) • (f (x + xTilde) - f x)‖ ≤ θ * ‖ν‖ * ‖xTilde‖) ∧
          (∀ ν : EuclideanSpace ℝ (Fin p),
            ‖((E.toEuclideanLin ν).ofLp 0) • f x‖ ≤ θ * α * ‖ν‖)) ∧
      (∀ x xTilde : EuclideanSpace ℝ (Fin q),
        α_low ≤ ‖x‖ → ‖x‖ ≤ α_high → ‖xTilde‖ ≤ b_x →
          8 * θ * ‖(toEuclideanCLM (𝕜 := ℝ) P).comp (observerGainK K_o f (x + xTilde))‖ *
            ‖xTilde‖ ≤ 1 ∧ ‖observerGainK K_o f (x + xTilde)‖ ≤ b_K) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨1, 1, α_low / 2, 1, zero_lt_one, zero_lt_one, half_pos hα_pos, zero_lt_one,
      le_rfl, ?_, ?_⟩ <;>
      · intro x _ hx _ _; rw [Subsingleton.elim x 0, norm_zero] at hx; linarith
  · let R : ℝ := α_high + α_low / 2
    have hR_pos : 0 < R := by dsimp [R]; linarith
    let B_R : Set (EuclideanSpace ℝ (Fin q)) := Metric.closedBall 0 R
    have hB_compact : IsCompact B_R := isCompact_closedBall 0 R
    obtain ⟨K_lip, hK_lip⟩ :=
      hf_diff.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R) hB_compact
    let L₁ : ℝ := max 1 (K_lip : ℝ)
    let M₀ : ℝ := ‖f 0‖ + (K_lip : ℝ) * R
    have hM₀ : ∀ y ∈ B_R, ‖f y‖ ≤ M₀ := fun y hy ↦ by
      have hsub := hK_lip.norm_sub_le hy (Metric.mem_closedBall_self hR_pos.le)
      have hyR : ‖y‖ ≤ R := by simpa [B_R, dist_zero_right] using hy
      calc ‖f y‖ ≤ ‖f 0‖ + ‖f y - f 0‖ := norm_le_insert' (f y) (f 0)
        _ ≤ ‖f 0‖ + (K_lip : ℝ) * ‖y - 0‖ := by linarith
        _ = ‖f 0‖ + (K_lip : ℝ) * ‖y‖ := by simp
        _ ≤ M₀ := by dsimp [M₀]; gcongr
    let α : ℝ := max 1 M₀
    let θ : ℝ := max 1 (‖E‖ * L₁)
    have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hE_le_θ : ‖E‖ ≤ θ :=
      (mul_one ‖E‖).symm.le.trans ((mul_le_mul_of_nonneg_left (le_max_left 1 _)
        (norm_nonneg E)).trans (le_max_right 1 _))
    let A : Set (EuclideanSpace ℝ (Fin q)) := B_R ∩ {z | α_low / 2 ≤ ‖z‖}
    have hA_compact : IsCompact A :=
      hB_compact.inter_right (isClosed_le continuous_const continuous_norm)
    have hA_nonempty : A.Nonempty := by
      let e₀ : EuclideanSpace ℝ (Fin q) := EuclideanSpace.single ⟨0, hq⟩ (1 : ℝ)
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      refine ⟨α_low • e₀, ?_, ?_⟩
      · simp only [B_R, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hα_pos, he₀, mul_one, R]; linarith
      · change α_low / 2 ≤ ‖α_low • e₀‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, he₀, mul_one]; linarith
    obtain ⟨z_min, hz_min_A, hz_min⟩ :=
      hA_compact.exists_isMinOn hA_nonempty (continuous_norm.comp hf_diff.continuous).continuousOn
    let m_f : ℝ := ‖f z_min‖
    have hm_f_pos : 0 < m_f := norm_pos_iff.mpr (hf_ne z_min fun h0 ↦ by
      have hle : α_low / 2 ≤ ‖z_min‖ := hz_min_A.2; rw [h0, norm_zero] at hle; linarith)
    let C_PK : ℝ := max 1 (‖kVec (P * K_o)‖ / m_f)
    have hC_PK_pos : 0 < C_PK := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    let b_x : ℝ := min (α_low / 2) (1 / (8 * θ * C_PK))
    have hb_x_pos : 0 < b_x := lt_min (half_pos hα_pos) (div_pos zero_lt_one (by positivity))
    let b_K : ℝ := max 1 (‖kVec K_o‖ / m_f)
    have hmem : ∀ x xTilde : EuclideanSpace ℝ (Fin q),
        α_low ≤ ‖x‖ → ‖x‖ ≤ α_high → ‖xTilde‖ ≤ α_low / 2 →
          x ∈ B_R ∧ x + xTilde ∈ A ∧ f (x + xTilde) ≠ 0 := fun x xTilde hx_lo hx_hi hxt ↦ by
      have hxB : x ∈ B_R := by
        simp only [B_R, Metric.mem_closedBall, dist_zero_right, R]; linarith
      have hsumB : x + xTilde ∈ B_R := by
        simp only [B_R, Metric.mem_closedBall, dist_zero_right, R]
        linarith [norm_add_le x xTilde]
      have hsum_lo : α_low / 2 ≤ ‖x + xTilde‖ := by
        have htri : ‖x‖ ≤ ‖x + xTilde‖ + ‖xTilde‖ := by
          simpa using norm_add_le (x + xTilde) (-xTilde)
        linarith
      exact ⟨hxB, ⟨hsumB, hsum_lo⟩, hf_ne _ fun h0 ↦ by rw [h0, norm_zero] at hsum_lo; linarith⟩
    refine ⟨α, θ, b_x, b_K, lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀), hθ_pos, hb_x_pos,
      lt_of_lt_of_le zero_lt_one (le_max_left 1 _), min_le_left _ _, ?_, ?_⟩
    · intro x xTilde hx_lo hx_hi hxt
      obtain ⟨hxB, ⟨hsumB, _⟩, hf_sum_ne⟩ := hmem x xTilde hx_lo hx_hi hxt
      refine ⟨hf_sum_ne, fun ν ↦ ?_, fun ν ↦ ?_⟩
      · have hlip : ‖f (x + xTilde) - f x‖ ≤ L₁ * ‖xTilde‖ := by
          calc ‖f (x + xTilde) - f x‖ ≤ (K_lip : ℝ) * ‖(x + xTilde) - x‖ :=
                hK_lip.norm_sub_le hsumB hxB
            _ = (K_lip : ℝ) * ‖xTilde‖ := by simp
            _ ≤ L₁ * ‖xTilde‖ := mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _)
        rw [norm_smul, Real.norm_eq_abs]
        calc |(E.toEuclideanLin ν).ofLp 0| * ‖f (x + xTilde) - f x‖
            ≤ (‖E‖ * ‖ν‖) * (L₁ * ‖xTilde‖) :=
              mul_le_mul (abs_toEuclideanLin_fin_one_le E ν) hlip (norm_nonneg _)
                (mul_nonneg (norm_nonneg E) (norm_nonneg ν))
          _ = (‖E‖ * L₁) * ‖ν‖ * ‖xTilde‖ := by ring
          _ ≤ θ * ‖ν‖ * ‖xTilde‖ := by gcongr; exact le_max_right 1 _
      · have hfx : ‖f x‖ ≤ α := (hM₀ x hxB).trans (le_max_right 1 M₀)
        rw [norm_smul, Real.norm_eq_abs]
        calc |(E.toEuclideanLin ν).ofLp 0| * ‖f x‖
            ≤ (‖E‖ * ‖ν‖) * α :=
              mul_le_mul (abs_toEuclideanLin_fin_one_le E ν) hfx (norm_nonneg _)
                (mul_nonneg (norm_nonneg E) (norm_nonneg ν))
          _ ≤ (θ * ‖ν‖) * α := by gcongr
          _ = θ * α * ‖ν‖ := by ring
    · intro x xTilde hx_lo hx_hi hxt_bx
      obtain ⟨_, hsumA, hf_sum_ne⟩ := hmem x xTilde hx_lo hx_hi (hxt_bx.trans (min_le_left _ _))
      have hmf_le : m_f ≤ ‖f (x + xTilde)‖ := hz_min hsumA
      have hPK : ‖(toEuclideanCLM (𝕜 := ℝ) P).comp (observerGainK K_o f (x + xTilde))‖ ≤
          C_PK := by
        rw [toEuclideanCLM_comp_observerGainK]
        exact (opNorm_observerGainK_le (P * K_o) hf_sum_ne).trans
          ((div_le_div_of_nonneg_left (norm_nonneg _) hm_f_pos hmf_le).trans (le_max_right 1 _))
      have hK_le : ‖observerGainK K_o f (x + xTilde)‖ ≤ b_K :=
        (opNorm_observerGainK_le K_o hf_sum_ne).trans
          ((div_le_div_of_nonneg_left (norm_nonneg _) hm_f_pos hmf_le).trans (le_max_right 1 _))
      have hxt_inv : ‖xTilde‖ ≤ 1 / (8 * θ * C_PK) := hxt_bx.trans (min_le_right _ _)
      refine ⟨?_, hK_le⟩
      calc 8 * θ * ‖(toEuclideanCLM (𝕜 := ℝ) P).comp (observerGainK K_o f (x + xTilde))‖ *
            ‖xTilde‖
          ≤ 8 * θ * C_PK * (1 / (8 * θ * C_PK)) :=
            mul_le_mul (by gcongr) hxt_inv (norm_nonneg _) (by positivity)
        _ = 1 := by field_simp [hθ_pos.ne', hC_PK_pos.ne']

/-! ### 4. Two-Argument $\kappa$ Discrepancy Counterexample and Measured-Carrier Identity -/

/-- Canonical planar skew-symmetric generator
$J = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$. -/
def planarSkewMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]

theorem planarSkewMatrix_def : planarSkewMatrix = Matrix.of ![![0, 1], ![-1, 0]] := by rfl

theorem planarSkewMatrix_transpose : planarSkewMatrixᵀ = -planarSkewMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarSkewMatrix]

/-- For the planar oscillator parameters $E = [4.5, 0]$, $\omega_c = 3$, and $f(v) = J v$,
given any $\beta \in \mathbb{R}$, $K_o \in \mathbb{R}^{2 \times 1}$, and $\hat x \neq x$, no
$\hat\sigma$-independent vector $\kappa_{\mathrm{val}} \in \mathbb{R}^2$ reduces the error
velocity $\hat\omega f(\hat x) - \omega f(x) + \kappa_{\mathrm{val}}$ to
$f(x) E \nu - \beta (\hat x - x)$ across all $(\sigma, \hat\sigma)$. -/
theorem no_twoArg_kappa_error_reduction_example1 (β : ℝ) (K_o : Matrix (Fin 2) (Fin 1) ℝ)
    {x xHat : EuclideanSpace ℝ (Fin 2)} (hne : xHat ≠ x) :
    let E : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(4.5 : ℝ), 0]]
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun v ↦ planarSkewMatrix.toEuclideanLin v
    ¬∃ κ_val : EuclideanSpace ℝ (Fin 2), ∀ σ σHat : EuclideanSpace ℝ (Fin 2),
      carrierFreq E 3 σHat • f xHat - carrierFreq E 3 σ • f x + κ_val =
        ((E.toEuclideanLin (σHat - σ - observerGainK K_o f xHat (xHat - x))).ofLp 0) • f x -
          β • (xHat - x) := by
  dsimp only; rintro ⟨κ_val, hκ⟩
  let E : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(4.5 : ℝ), 0]]
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ planarSkewMatrix.toEuclideanLin v
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have h0 := hκ 0 0; have he := hκ e₀ e₀; simp only [sub_self] at h0 he
  have hdiff : (carrierFreq E 3 e₀ • f xHat - carrierFreq E 3 e₀ • f x + κ_val) -
      (carrierFreq E 3 0 • f xHat - carrierFreq E 3 0 • f x + κ_val) = 0 := by
    rw [he, h0, sub_self]
  have hsmul : (carrierFreq E 3 e₀ - carrierFreq E 3 0) • (f xHat - f x) = 0 := by
    calc (carrierFreq E 3 e₀ - carrierFreq E 3 0) • (f xHat - f x)
        = (carrierFreq E 3 e₀ • f xHat - carrierFreq E 3 e₀ • f x + κ_val) -
            (carrierFreq E 3 0 • f xHat - carrierFreq E 3 0 • f x + κ_val) := by
          rw [sub_smul, smul_sub, smul_sub]; abel
      _ = 0 := hdiff
  have hcf : carrierFreq E 3 e₀ - carrierFreq E 3 0 = (4.5 : ℝ) := by
    rw [carrierFreq_sub, sub_zero]
    change (E *ᵥ e₀.ofLp) 0 = 4.5; simp [E, e₀, Matrix.mulVec, dotProduct]
  rw [hcf] at hsmul
  have hfx_eq : planarSkewMatrix.toEuclideanLin (xHat - x) = 0 := by
    rw [LinearMap.map_sub]; exact (smul_eq_zero.mp hsmul).resolve_left (by norm_num)
  apply hne (sub_eq_zero.mp ?_)
  have h0_coord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hfx_eq
  have h1_coord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hfx_eq
  change (planarSkewMatrix *ᵥ (xHat - x).ofLp) 0 = 0 at h0_coord
  change (planarSkewMatrix *ᵥ (xHat - x).ofLp) 1 = 0 at h1_coord
  simp [planarSkewMatrix, Matrix.mulVec, dotProduct] at h0_coord h1_coord
  ext i; fin_cases i <;> simp <;> linarith

/-- Measured-carrier algebraic identity: replacing $f(\hat x) \hat\omega + \kappa(x, \hat x,
\hat\sigma)$ by $f(x) \hat\omega + \kappa_2(x, \hat x)$ with
$\kappa_2(x, \hat x) = -\beta(\hat x - x) - f(x) E K(\hat x)(\hat x - x)$ produces the identical
observer vector field. -/
theorem carrierFreq_smul_add_observerKappa {p q : ℕ}
    (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ) (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) (β : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin q)) (σHat : EuclideanSpace ℝ (Fin p)) :
    carrierFreq E ω_c σHat • f xHat + observerKappa E ω_c K_o f β x xHat σHat =
      carrierFreq E ω_c σHat • f x +
        (-β • (xHat - x) -
          ((E.toEuclideanLin (observerGainK K_o f xHat (xHat - x))).ofLp 0) • f x) := by
  simp only [observerKappa, smul_sub]; abel

/-! ### 5. Skew-Symmetric Norm Conservation and Planar Observer Lyapunov Solution -/

private theorem inner_toEuclideanLin_eq_zero_of_skewSymm {q : ℕ}
    {J : Matrix (Fin q) (Fin q) ℝ} (hJ : Jᵀ = -J) (v : EuclideanSpace ℝ (Fin q)) :
    ⟪v, J.toEuclideanLin v⟫ = 0 := by
  have hinner : ⟪v, J.toEuclideanLin v⟫ = v.ofLp ⬝ᵥ (J *ᵥ v.ofLp) := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  have hskew : v.ofLp ⬝ᵥ (J *ᵥ v.ofLp) = -(v.ofLp ⬝ᵥ (J *ᵥ v.ofLp)) := by
    calc v.ofLp ⬝ᵥ (J *ᵥ v.ofLp) = (J *ᵥ v.ofLp) ⬝ᵥ v.ofLp := dotProduct_comm _ _
      _ = (v.ofLp ᵥ* Jᵀ) ⬝ᵥ v.ofLp := by
          rw [← Matrix.mulVec_transpose Jᵀ, Matrix.transpose_transpose]
      _ = v.ofLp ⬝ᵥ (Jᵀ *ᵥ v.ofLp) := (Matrix.dotProduct_mulVec v.ofLp Jᵀ v.ofLp).symm
      _ = -(v.ofLp ⬝ᵥ (J *ᵥ v.ofLp)) := by rw [hJ, Matrix.neg_mulVec, dotProduct_neg]
  linarith

/-- Any trajectory of a skew-symmetric frequency-modulated oscillator
$\dot x(t) = \omega(t) J x(t)$ ($J^\top = -J$) on $[0, \infty)$ has constant Euclidean norm
$\|x(t)\| = \|x(0)\|$ regardless of how $\omega(t)$ varies. -/
theorem norm_eq_of_skewSymm_fmOscillator {q : ℕ} {J : Matrix (Fin q) (Fin q) ℝ} (hJ : Jᵀ = -J)
    {ω : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin q)}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (ω t • J.toEuclideanLin (x t)) (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), ‖x t‖ = ‖x 0‖ := by
  have hderiv_zero : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ ↦ ‖x τ‖ ^ 2) 0 (Ici 0) s := by
    intro s hs
    rw [show (fun τ ↦ ‖x τ‖ ^ 2) = fun τ ↦ ⟪x τ, x τ⟫ from
      funext fun τ ↦ (real_inner_self_eq_norm_sq (x τ)).symm]
    refine ((hx s hs).inner (𝕜 := ℝ) (hx s hs)).congr_deriv ?_
    rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm (x s),
      inner_toEuclideanLin_eq_zero_of_skewSymm hJ (x s)]; ring
  have hdiff : DifferentiableOn ℝ (fun τ ↦ ‖x τ‖ ^ 2) (Ici 0) :=
    fun s hs ↦ (hderiv_zero s hs).differentiableWithinAt
  have hfderiv : ∀ s ∈ Ici (0 : ℝ), fderivWithin ℝ (fun τ ↦ ‖x τ‖ ^ 2) (Ici 0) s = 0 := by
    intro s hs
    exact ((hderiv_zero s hs).hasFDerivWithinAt.congr_fderiv (by ext; simp)).fderivWithin
      (uniqueDiffOn_Ici 0 s hs)
  intro t ht
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((convex_Ici 0).is_const_of_fderivWithin_eq_zero hdiff hfderiv ht (le_rfl : (0 : ℝ) ∈ Ici 0))

private theorem spectralCond_add_inv_fin_two {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) :
    hP.spectralCond + hP.spectralCond⁻¹ = P.trace ^ 2 / P.det - 2 := by
  have hdot_eq (c : Fin 2 → ℝ) : dotProduct c (P *ᵥ c) =
      RCLike.re ⟪WithLp.toLp 2 c, P.toEuclideanLin (WithLp.toLp 2 c)⟫ ∧
      dotProduct c c = ‖(WithLp.toLp 2 c : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
    refine ⟨?_, ?_⟩
    · rw [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    · rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hmem_Icc (i : Fin 2) : hP.isHermitian.eigenvalues i ∈
      Set.Icc hP.isHermitian.isSymm.minEigenvalue hP.isHermitian.isSymm.maxEigenvalue := by
    have hv_ne : (⇑(hP.isHermitian.eigenvectorBasis i) : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
      have h1 := hP.isHermitian.eigenvectorBasis.orthonormal.1 i
      have h2 : hP.isHermitian.eigenvectorBasis i = 0 := by ext k; exact congrFun h0 k
      simp [h2] at h1
    exact hP.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne
      (hP.isHermitian.mulVec_eigenvectorBasis i)
  have hmax : hP.isHermitian.isSymm.maxEigenvalue = hP.isHermitian.maxEigenvalue := by
    refine le_antisymm
      (hP.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_) ?_
    · rw [(hdot_eq c).1, (hdot_eq c).2]
      exact hP.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq (WithLp.toLp 2 c)
    · obtain ⟨i, hi⟩ := hP.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
      exact hi ▸ (hmem_Icc i).2
  have hmin : hP.isHermitian.isSymm.minEigenvalue = hP.isHermitian.minEigenvalue := by
    refine le_antisymm ?_
      (hP.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_)
    · obtain ⟨i, hi⟩ := hP.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
      exact hi ▸ (hmem_Icc i).1
    · rw [(hdot_eq c).1, (hdot_eq c).2]
      exact hP.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (WithLp.toLp 2 c)
  have htr : hP.isHermitian.isSymm.maxEigenvalue + hP.isHermitian.isSymm.minEigenvalue =
      P.trace := by rw [hmax, hmin]; simpa using hP.isHermitian.add_eigenvalues_fin_two
  have hdet : hP.isHermitian.isSymm.maxEigenvalue * hP.isHermitian.isSymm.minEigenvalue =
      P.det := by rw [hmax, hmin]; simpa using hP.isHermitian.mul_eigenvalues_fin_two
  rw [Matrix.PosDef.spectralCond_def, ← htr, ← hdet]
  field_simp [hP.maxEigenvalue_pos.ne', hP.isSymm_minEigenvalue_pos.ne']; ring

/-- For the planar harmonic exosystem $S = \begin{bmatrix} 0 & \varsigma \\ -\varsigma & 0
\end{bmatrix}$ ($\varsigma > 0$), $E = \begin{bmatrix} 1 & 0 \end{bmatrix}$,
$B = \begin{bmatrix} 1 \\ 1 \end{bmatrix}$, and any $\gamma_o > 0$, there exist an observer gain
$K_o \in \mathbb{R}^{2 \times 1}$ and a symmetric positive-definite matrix
$P \in \mathbb{R}^{2 \times 2}$ satisfying $P (S - K_o E) + (S - K_o E)^\top P = -I$ and
$\|P B\| \sqrt{\varpi(P)} < \gamma_o$. -/
theorem exists_observer_lyapunov_planar {ς γ_o : ℝ} (hς : 0 < ς) (hγ_o : 0 < γ_o) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, ς], ![-ς, 0]]
    let E : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]
    ∃ (K_o : Matrix (Fin 2) (Fin 1) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.PosDef),
      P * (S - K_o * E) + (S - K_o * E)ᵀ * P = -1 ∧
      ‖P * B‖ * Real.sqrt hP.spectralCond < γ_o := by
  dsimp only
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, ς], ![-ς, 0]]
  let E : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]
  let ρ : ℝ := max 1 ((2 + 2 * ς ^ 2 + 2 * ς) / (γ_o ^ 2 * ς))
  have hρ_one : 1 ≤ ρ := le_max_left 1 _
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ_one
  have hρ_bound : (2 + 2 * ς ^ 2 + 2 * ς) / (γ_o ^ 2 * ς) ≤ ρ := le_max_right 1 _
  let K_o : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![ρ + ς], ![ρ - ς]]
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(2 * ς)⁻¹, -(2 * ς)⁻¹], ![-(2 * ς)⁻¹, (ρ + 2 * ς) / (2 * ρ * ς)]]
  have hP_herm : P.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hP : P.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hP_herm, fun v hv ↦ ?_⟩
    have hquad : star v ⬝ᵥ (P *ᵥ v) = (2 * ς)⁻¹ * (v 0 - v 1) ^ 2 + ρ⁻¹ * (v 1) ^ 2 := by
      simp [P, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; field_simp [hς.ne', hρ_pos.ne']; ring
    rw [hquad]
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (by ext i; fin_cases i <;> assumption)
      have hsq_pos : 0 < (v 0 - v 1) ^ 2 := by rw [hv1, sub_zero]; exact sq_pos_of_ne_zero hv0
      have h1 : 0 < (2 * ς)⁻¹ * (v 0 - v 1) ^ 2 := by positivity
      linarith [show 0 ≤ ρ⁻¹ * (v 1) ^ 2 by positivity]
    · have hsq_pos : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hv1
      have h2 : 0 < ρ⁻¹ * (v 1) ^ 2 := by positivity
      linarith [show 0 ≤ (2 * ς)⁻¹ * (v 0 - v 1) ^ 2 by positivity]
  have hLyap : P * (S - K_o * E) + (S - K_o * E)ᵀ * P = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp [P, S, K_o, E, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hς.ne', hρ_pos.ne']; ring
  have hPB_entry : P * B = Matrix.of ![![(0 : ℝ)], ![ρ⁻¹]] := by
    ext i j; fin_cases j; fin_cases i
    · simp [P, B, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [P, B, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hς.ne', hρ_pos.ne']; ring
  have hPB_norm : ‖P * B‖ ≤ ρ⁻¹ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hρ_pos.le) fun u ↦ ?_
    have hu : ‖(P * B).toEuclideanLin u‖ ^ 2 = (ρ⁻¹ * ‖u‖) ^ 2 := by
      rw [hPB_entry, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      change ((Matrix.of ![![(0 : ℝ)], ![ρ⁻¹]] *ᵥ u.ofLp) 0) ^ 2 +
        ((Matrix.of ![![(0 : ℝ)], ![ρ⁻¹]] *ᵥ u.ofLp) 1) ^ 2 = ρ⁻¹ ^ 2 * (u.ofLp 0) ^ 2
      simp [Matrix.mulVec, dotProduct]; ring
    exact ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hu).le
  have hcond_pos : 0 < hP.spectralCond := lt_of_lt_of_le zero_lt_one hP.one_le_spectralCond
  have hcond_lt : hP.spectralCond < (2 * ρ + 2 * ς ^ 2 / ρ + 2 * ς) / ς := by
    have htr : P.trace = (ρ + ς) / (ρ * ς) := by
      simp [P, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; field_simp [hς.ne', hρ_pos.ne']; ring
    have hdet : P.det = 1 / (2 * ρ * ς) := by
      rw [Matrix.det_fin_two]; simp [P]; field_simp [hς.ne', hρ_pos.ne']; ring
    have hident := spectralCond_add_inv_fin_two hP
    rw [htr, hdet] at hident
    have hinv_pos : 0 < hP.spectralCond⁻¹ := inv_pos.mpr hcond_pos
    have hrhs : ((ρ + ς) / (ρ * ς)) ^ 2 / (1 / (2 * ρ * ς)) - 2 =
        (2 * ρ + 2 * ς ^ 2 / ρ + 2 * ς) / ς := by field_simp [hς.ne', hρ_pos.ne']; ring
    linarith
  have hprod_sq : (‖P * B‖ * Real.sqrt hP.spectralCond) ^ 2 < γ_o ^ 2 := by
    have hPB_sq : ‖P * B‖ ^ 2 ≤ ρ⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hPB_norm 2
    have hcond_nn : 0 ≤ hP.spectralCond := hcond_pos.le
    rw [mul_pow, Real.sq_sqrt hcond_nn]
    have hinv_le1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ_one
    have hinv2_le1 : ρ⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_pos.mpr hρ_pos]
    calc ‖P * B‖ ^ 2 * hP.spectralCond
        ≤ ρ⁻¹ ^ 2 * hP.spectralCond := mul_le_mul_of_nonneg_right hPB_sq hcond_nn
      _ < ρ⁻¹ ^ 2 * ((2 * ρ + 2 * ς ^ 2 / ρ + 2 * ς) / ς) :=
          mul_lt_mul_of_pos_left hcond_lt (by positivity)
      _ = (2 + 2 * ς ^ 2 * ρ⁻¹ ^ 2 + 2 * ς * ρ⁻¹) / (ρ * ς) := by field_simp [hς.ne', hρ_pos.ne']
      _ ≤ (2 + 2 * ς ^ 2 + 2 * ς) / (ρ * ς) :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ς]) (by positivity)
      _ ≤ γ_o ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          have hmul := (div_le_iff₀ (by positivity)).mp hρ_bound
          nlinarith
  exact ⟨K_o, P, hP, hLyap, lt_of_pow_lt_pow_left₀ 2 hγ_o.le hprod_sq⟩

/-- Scaled output-row variant of the planar observer Lyapunov construction for
$E = \begin{bmatrix} e_0 & 0 \end{bmatrix}$ with $e_0 \neq 0$, obtained by rescaling $K_o$ by
$e_0^{-1}$. -/
theorem exists_observer_lyapunov_planar_scaled {ς e₀ γ_o : ℝ}
    (hς : 0 < ς) (he₀ : e₀ ≠ 0) (hγ_o : 0 < γ_o) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, ς], ![-ς, 0]]
    let E : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![e₀, 0]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]
    ∃ (K_o : Matrix (Fin 2) (Fin 1) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.PosDef),
      P * (S - K_o * E) + (S - K_o * E)ᵀ * P = -1 ∧
      ‖P * B‖ * Real.sqrt hP.spectralCond < γ_o := by
  dsimp only
  obtain ⟨K₁, P, hP, hLyap, hCond⟩ := exists_observer_lyapunov_planar hς hγ_o
  refine ⟨e₀⁻¹ • K₁, P, hP, ?_, hCond⟩
  have hKE : (e₀⁻¹ • K₁) * Matrix.of ![![e₀, 0]] = K₁ * Matrix.of ![![(1 : ℝ), 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> field_simp [he₀]
  rw [hKE]; exact hLyap

end Papers.arxiv_2108_06719
