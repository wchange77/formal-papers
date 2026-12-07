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

public import Papers.arxiv_2108_06719.LyapunovISS
public import Papers.arxiv_2108_06719.ObserverDesign

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Frequency Observer Convergence and Input-to-State Stability

Formalizes Section III, Lemma 3.1 (``, lines 419–710) of Zhiyong Chen,
*Synchronization of Frequency Modulated Multi-Agent Systems*, `arXiv:2108.06719v1`, under standard
Lean axioms, plus reusable finite-horizon tube and global composite Lyapunov ISS inequalities.

## Main declarations

* `observerBeta`, `observerLyapunovV`, `observerLyapunovV_bounds`: gain parameter $\beta$ and
  composite observer Lyapunov function $V(\nu, \tilde x)$ with Rayleigh bounds.
* `observer_finite_horizon_tube`: finite-horizon $[0, T]$ invariance of $\|\tilde x(t)\| < b_x$,
  $f(\hat x(t)) \neq 0$, $\|K(\hat x(t))\| \le b_K$, and strict $\hat\sigma(t) - \sigma(t)$ tube.
* `observer_global_lyapunov_and_gain`: global $[0, \infty)$ tube, composite and $\tilde x$
  Lyapunov differential inequalities, and ISS $\limsup$ gain.
* `exists_frequency_observer_gain`, `exists_frequency_observer_twoArg_skewSymm`: Lemma 3.1
  (``) and skew-symmetric two-argument variant for $f(v) = J v$.

## Source correspondence

* `FMMAS.tex`, Section III (``, lines 419–710):
  `\eqref{beta}`–`\eqref{beta3}`, `\eqref{xbound}`–`\eqref{nubound2}`,
  `\eqref{dV1}`–`\eqref{sigmachi2}`, and Lemma 3.1.

## Formalization notes

* `\eqref{beta}` (line 556) and line 638 write $\rho$ for $\|PB\|$ from `\eqref{nubound2}`.
* Lines 575–590 and 663–688 (`\eqref{dV10}`, `\eqref{dV1}`, `\eqref{dbarV2}`, `\eqref{beta3}`)
  omit a factor of $1/2$ when differentiating $V_1(\nu) = \nu^\top P\nu/2$; `\eqref{nubound2}` and
  the final ISS gain $4\|PB\|\sqrt{\varpi(P)}$ hold unchanged, and `observerBeta` enforces both
  `\eqref{beta3}` and
  $\beta \ge \frac{1}{8\lambda_{\min}(P)} + 2\lambda_{\min}(P)\theta^2\alpha^2$.
* The hypothesis $\omega_c > 0$ is unnecessary in Lemma 3.1, and for skew-symmetric $f(v) = J v$
  the two-argument `IsFrequencyObserverTwoArg` also satisfies Lemma 3.1.
-/

public section

namespace Papers.arxiv_2108_06719

open Filter Matrix Set Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Observer Gain Parameter $\beta$ and Composite Lyapunov Function -/

private lemma minEigenvalue_eq_zero_of_isEmpty {p : ℕ} [IsEmpty (Fin p)]
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) :
    hP.isHermitian.isSymm.minEigenvalue = 0 := by
  rw [Matrix.IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]

private lemma maxEigenvalue_eq_zero_of_isEmpty {p : ℕ} [IsEmpty (Fin p)]
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) :
    hP.isHermitian.isSymm.maxEigenvalue = 0 := by
  rw [Matrix.IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]

private lemma spectralCond_eq_zero_of_isEmpty {p : ℕ} [IsEmpty (Fin p)]
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) :
    hP.spectralCond = 0 := by
  rw [Matrix.PosDef.spectralCond_def, maxEigenvalue_eq_zero_of_isEmpty hP, zero_div]

/-- Explicit observer gain parameter $\beta$ exceeding the finite-horizon tube threshold
$(\varpi(P) b_o^2 + 8 \|P B\|^2 b_\chi^2 \varpi(P)) / (4 b_x^2) + \theta^2 \alpha^2$, the gain
threshold $b_K^2 / 4 + \theta^2 \alpha^2$, and the composite Lyapunov dissipation thresholds
$\frac{1}{8 \lambda_{\min}(P)} + 2 \lambda_{\min}(P) \theta^2 \alpha^2$ and
$\frac{1}{4 \lambda_{\min}(P)} + \lambda_{\min}(P) \theta^2 \alpha^2$. -/
noncomputable def observerBeta {p m : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (B : Matrix (Fin p) (Fin m) ℝ) (α θ b_x b_K b_o b_χ : ℝ) : ℝ :=
  max ((hP.spectralCond * b_o ^ 2 + 8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond) /
        (4 * b_x ^ 2) + θ ^ 2 * α ^ 2 + 1)
    (max (b_K ^ 2 / 4 + θ ^ 2 * α ^ 2 + 1)
      (max (1 / (8 * hP.isHermitian.isSymm.minEigenvalue) +
            2 * hP.isHermitian.isSymm.minEigenvalue * θ ^ 2 * α ^ 2)
        (1 / (4 * hP.isHermitian.isSymm.minEigenvalue) +
          hP.isHermitian.isSymm.minEigenvalue * θ ^ 2 * α ^ 2)))

theorem observerBeta_def {p m : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (B : Matrix (Fin p) (Fin m) ℝ) (α θ b_x b_K b_o b_χ : ℝ) :
    observerBeta hP B α θ b_x b_K b_o b_χ = max
      ((hP.spectralCond * b_o ^ 2 + 8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond) /
        (4 * b_x ^ 2) + θ ^ 2 * α ^ 2 + 1)
      (max (b_K ^ 2 / 4 + θ ^ 2 * α ^ 2 + 1)
        (max (1 / (8 * hP.isHermitian.isSymm.minEigenvalue) +
              2 * hP.isHermitian.isSymm.minEigenvalue * θ ^ 2 * α ^ 2)
          (1 / (4 * hP.isHermitian.isSymm.minEigenvalue) +
            hP.isHermitian.isSymm.minEigenvalue * θ ^ 2 * α ^ 2))) := by rfl

theorem observerBeta_gt_tube {p m : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (B : Matrix (Fin p) (Fin m) ℝ) (α θ b_x b_K b_o b_χ : ℝ) :
    (hP.spectralCond * b_o ^ 2 + 8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond) /
        (4 * b_x ^ 2) + θ ^ 2 * α ^ 2 <
      observerBeta hP B α θ b_x b_K b_o b_χ :=
  lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)

theorem observerBeta_gt_gain {p m : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (B : Matrix (Fin p) (Fin m) ℝ) (α θ b_x b_K b_o b_χ : ℝ) :
    b_K ^ 2 / 4 + θ ^ 2 * α ^ 2 < observerBeta hP B α θ b_x b_K b_o b_χ :=
  lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_right _ _))

theorem observerBeta_ge_composite {p m : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (B : Matrix (Fin p) (Fin m) ℝ) (α θ b_x b_K b_o b_χ : ℝ) :
    1 / (8 * hP.isHermitian.isSymm.minEigenvalue) +
        2 * hP.isHermitian.isSymm.minEigenvalue * θ ^ 2 * α ^ 2 ≤
      observerBeta hP B α θ b_x b_K b_o b_χ :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem observerBeta_ge_lyap {p m : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (B : Matrix (Fin p) (Fin m) ℝ) (α θ b_x b_K b_o b_χ : ℝ) :
    1 / (4 * hP.isHermitian.isSymm.minEigenvalue) +
        hP.isHermitian.isSymm.minEigenvalue * θ ^ 2 * α ^ 2 ≤
      observerBeta hP B α θ b_x b_K b_o b_χ :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Composite observer Lyapunov function
$V_{\mathrm{obs}}(\nu, \tilde x) = \frac{1}{2} \langle \nu, P \nu \rangle +
\frac{1}{2} \lambda_{\min}(P) \|\tilde x\|^2$. -/
noncomputable def observerLyapunovV {p q : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (ν : EuclideanSpace ℝ (Fin p)) (xTilde : EuclideanSpace ℝ (Fin q)) : ℝ :=
  (1 / 2 : ℝ) * ⟪ν, P.toEuclideanLin ν⟫ +
    (1 / 2 : ℝ) * hP.isHermitian.isSymm.minEigenvalue * ‖xTilde‖ ^ 2

theorem observerLyapunovV_def {p q : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (ν : EuclideanSpace ℝ (Fin p)) (xTilde : EuclideanSpace ℝ (Fin q)) :
    observerLyapunovV hP ν xTilde = (1 / 2 : ℝ) * ⟪ν, P.toEuclideanLin ν⟫ +
      (1 / 2 : ℝ) * hP.isHermitian.isSymm.minEigenvalue * ‖xTilde‖ ^ 2 := by rfl

/-- Quadratic Rayleigh bounds for the composite observer Lyapunov function in terms of the stacked
pair vector $\mathrm{col}(\nu, \tilde x)$. -/
theorem observerLyapunovV_bounds {p q : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (ν : EuclideanSpace ℝ (Fin p)) (xTilde : EuclideanSpace ℝ (Fin q)) :
    (1 / 2 : ℝ) * hP.isHermitian.isSymm.minEigenvalue * ‖pairVec ν xTilde‖ ^ 2 ≤
        observerLyapunovV hP ν xTilde ∧
      observerLyapunovV hP ν xTilde ≤
        (1 / 2 : ℝ) * hP.isHermitian.isSymm.maxEigenvalue * ‖pairVec ν xTilde‖ ^ 2 := by
  by_cases hp : Nonempty (Fin p)
  · have ⟨hmin, hmax⟩ := inner_toEuclideanLin_bounds hP ν
    rw [observerLyapunovV_def, norm_pairVec_sq]
    refine ⟨?_, ?_⟩ <;>
      nlinarith [hP.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue, sq_nonneg ‖xTilde‖]
  · have : IsEmpty (Fin p) := not_nonempty_iff.mp hp
    have hν0 : ν = 0 := by ext i; exact isEmptyElim i
    rw [observerLyapunovV_def, minEigenvalue_eq_zero_of_isEmpty hP,
      maxEigenvalue_eq_zero_of_isEmpty hP, hν0]
    simp

/-! ### 2. Internal Quadratic-Form and Lyapunov Derivative Core -/

private lemma posDef_isSymm {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) :
    P.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial, hP.isHermitian.eq]

private lemma inner_posDef_lyap_eq {p : ℕ} {P A : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (hLyap : P * A + Aᵀ * P = -1) (v : EuclideanSpace ℝ (Fin p)) :
    ⟪v, P.toEuclideanLin (A.toEuclideanLin v)⟫ = -(1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  have hsym : v.ofLp ⬝ᵥ ((Aᵀ * P) *ᵥ v.ofLp) = v.ofLp ⬝ᵥ ((P * A) *ᵥ v.ofLp) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm, ← vecMul_transpose]
    rw [(posDef_isSymm hP).eq, ← dotProduct_mulVec, mulVec_mulVec]
  have hone : v.ofLp ⬝ᵥ ((-1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ v.ofLp) = -‖v‖ ^ 2 := by
    rw [← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply,
      show (-1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = -v by
        ext i; change ((-1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ v.ofLp) i = (-v).ofLp i
        rw [neg_mulVec, one_mulVec]; rfl, inner_neg_right, real_inner_self_eq_norm_sq]
  have hsum : 2 * ⟪v, P.toEuclideanLin (A.toEuclideanLin v)⟫ =
      v.ofLp ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ v.ofLp) := by
    rw [add_mulVec, dotProduct_add, hsym, ← toEuclideanCLM_apply, inner_toEuclideanCLM]
    change 2 * (v.ofLp ⬝ᵥ (P *ᵥ (A *ᵥ v.ofLp))) = _; rw [mulVec_mulVec]; ring
  rw [hLyap, hone] at hsum; linarith

private lemma hasDerivWithinAt_half_norm_sq_Ici {q : ℕ} {z : ℝ → EuclideanSpace ℝ (Fin q)}
    {z' : EuclideanSpace ℝ (Fin q)} {t : ℝ} (hz : HasDerivWithinAt z z' (Ici 0) t) :
    HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * ‖z τ‖ ^ 2) ⟪z t, z'⟫ (Ici 0) t := by
  have hsq : HasDerivWithinAt (fun τ ↦ ‖z τ‖ ^ 2) (2 * ⟪z t, z'⟫) (Ici 0) t := by
    rw [show (fun τ ↦ ‖z τ‖ ^ 2) = fun τ ↦ ⟪z τ, z τ⟫ from
      funext fun τ ↦ (real_inner_self_eq_norm_sq (z τ)).symm]
    exact (hz.inner ℝ hz).congr_deriv (by rw [real_inner_comm z' (z t), two_mul])
  exact (hsq.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

private lemma observer_lyapunov_deriv_ineqs {p m q : ℕ} [Nonempty (Fin p)]
    {S P : Matrix (Fin p) (Fin p) ℝ} (B : Matrix (Fin p) (Fin m) ℝ)
    {E : Matrix (Fin 1) (Fin p) ℝ} {K_o : Matrix (Fin p) (Fin 1) ℝ}
    (hP : P.PosDef) (hLyap : P * (S - K_o * E) + (S - K_o * E)ᵀ * P = -1)
    {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)} {α θ : ℝ} (β : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin q)) (ν : EuclideanSpace ℝ (Fin p))
    (χ : EuclideanSpace ℝ (Fin m))
    (hLip : ‖((E.toEuclideanLin ν).ofLp 0) • (f xHat - f x)‖ ≤ θ * ‖ν‖ * ‖xHat - x‖)
    (hfx : ‖((E.toEuclideanLin ν).ofLp 0) • f x‖ ≤ θ * α * ‖ν‖)
    (hSm : 8 * θ * ‖(toEuclideanCLM (𝕜 := ℝ) P).comp (observerGainK K_o f xHat)‖ *
      ‖xHat - x‖ ≤ 1) :
    let ν' := (S - K_o * E).toEuclideanLin ν +
      observerGainK K_o f xHat (((E.toEuclideanLin ν).ofLp 0) • (f xHat - f x)) -
      B.toEuclideanLin χ
    let V₁' := ⟪ν, P.toEuclideanLin ν'⟫
    let V₂' := ⟪xHat - x, ((E.toEuclideanLin ν).ofLp 0) • f x - β • (xHat - x)⟫
    V₁' ≤ -(1 / 4 : ℝ) * ‖ν‖ ^ 2 + 2 * ‖P * B‖ ^ 2 * ‖χ‖ ^ 2 ∧
    V₂' ≤ -(β - θ ^ 2 * α ^ 2) * ‖xHat - x‖ ^ 2 + (1 / 4 : ℝ) * ‖ν‖ ^ 2 ∧
    V₁' + hP.isHermitian.isSymm.minEigenvalue * V₂' ≤ -(1 / 8 : ℝ) * ‖ν‖ ^ 2 -
      hP.isHermitian.isSymm.minEigenvalue *
        (β - 2 * hP.isHermitian.isSymm.minEigenvalue * θ ^ 2 * α ^ 2) * ‖xHat - x‖ ^ 2 +
      2 * ‖P * B‖ ^ 2 * ‖χ‖ ^ 2 := by
  dsimp only
  let K_P := (toEuclideanCLM (𝕜 := ℝ) P).comp (observerGainK K_o f xHat)
  let δf := ((E.toEuclideanLin ν).ofLp 0) • (f xHat - f x)
  have hmap : P.toEuclideanLin ((S - K_o * E).toEuclideanLin ν + observerGainK K_o f xHat δf -
      B.toEuclideanLin χ) = P.toEuclideanLin ((S - K_o * E).toEuclideanLin ν) + K_P δf -
      (P * B).toEuclideanLin χ := by
    rw [map_sub, map_add, ContinuousLinearMap.comp_apply, toEuclideanCLM_apply]
    congr 1; ext i; change (P *ᵥ (B *ᵥ χ.ofLp)) i = ((P * B) *ᵥ χ.ofLp) i; rw [mulVec_mulVec]
  have h1 := inner_posDef_lyap_eq hP hLyap ν
  have h2 : ⟪ν, K_P δf⟫ ≤ (1 / 8 : ℝ) * ‖ν‖ ^ 2 := by
    have h := (real_inner_le_norm ν (K_P δf)).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm K_P δf) (norm_nonneg ν))
    have h' : ‖ν‖ * (‖K_P‖ * ‖δf‖) ≤ (θ * ‖K_P‖ * ‖xHat - x‖) * ‖ν‖ ^ 2 := by
      calc ‖ν‖ * (‖K_P‖ * ‖δf‖) ≤ ‖ν‖ * (‖K_P‖ * (θ * ‖ν‖ * ‖xHat - x‖)) := by gcongr
        _ = (θ * ‖K_P‖ * ‖xHat - x‖) * ‖ν‖ ^ 2 := by ring
    exact h.trans (h'.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
  have h3 : -⟪ν, (P * B).toEuclideanLin χ⟫ ≤
      (1 / 8 : ℝ) * ‖ν‖ ^ 2 + 2 * ‖P * B‖ ^ 2 * ‖χ‖ ^ 2 := by
    have hcs : -⟪ν, (P * B).toEuclideanLin χ⟫ ≤ ‖ν‖ * ‖(P * B).toEuclideanLin χ‖ := by
      simpa only [inner_neg_left, norm_neg] using
        real_inner_le_norm (-ν) ((P * B).toEuclideanLin χ)
    nlinarith [norm_nonneg ν, norm_toEuclideanLin_le (P * B) χ,
      sq_nonneg (‖ν‖ - 4 * ‖P * B‖ * ‖χ‖)]
  have hV1 : ⟪ν, P.toEuclideanLin ((S - K_o * E).toEuclideanLin ν + observerGainK K_o f xHat δf -
      B.toEuclideanLin χ)⟫ ≤ -(1 / 4 : ℝ) * ‖ν‖ ^ 2 + 2 * ‖P * B‖ ^ 2 * ‖χ‖ ^ 2 := by
    rw [hmap, inner_sub_right, inner_add_right, h1]; linarith
  have hxt_cross : ⟪xHat - x, ((E.toEuclideanLin ν).ofLp 0) • f x⟫ ≤
      ‖xHat - x‖ * (θ * α * ‖ν‖) :=
    (real_inner_le_norm (xHat - x) _).trans (mul_le_mul_of_nonneg_left hfx (norm_nonneg _))
  have hxt_eq : ⟪xHat - x, ((E.toEuclideanLin ν).ofLp 0) • f x - β • (xHat - x)⟫ =
      ⟪xHat - x, ((E.toEuclideanLin ν).ofLp 0) • f x⟫ - β * ‖xHat - x‖ ^ 2 := by
    rw [inner_sub_right]; congr 1; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hV2 : ⟪xHat - x, ((E.toEuclideanLin ν).ofLp 0) • f x - β • (xHat - x)⟫ ≤
      -(β - θ ^ 2 * α ^ 2) * ‖xHat - x‖ ^ 2 + (1 / 4 : ℝ) * ‖ν‖ ^ 2 := by
    rw [hxt_eq]; nlinarith [sq_nonneg (2 * θ * α * ‖xHat - x‖ - ‖ν‖)]
  have hVobs_cross : hP.isHermitian.isSymm.minEigenvalue *
      ⟪xHat - x, ((E.toEuclideanLin ν).ofLp 0) • f x - β • (xHat - x)⟫ ≤
      -hP.isHermitian.isSymm.minEigenvalue * β * ‖xHat - x‖ ^ 2 +
        2 * hP.isHermitian.isSymm.minEigenvalue ^ 2 * θ ^ 2 * α ^ 2 * ‖xHat - x‖ ^ 2 +
        (1 / 8 : ℝ) * ‖ν‖ ^ 2 := by
    rw [hxt_eq]
    nlinarith [mul_le_mul_of_nonneg_left hxt_cross hP.isSymm_minEigenvalue_pos.le,
      sq_nonneg (4 * hP.isHermitian.isSymm.minEigenvalue * θ * α * ‖xHat - x‖ - ‖ν‖)]
  exact ⟨hV1, hV2, by linarith⟩

/-! ### 3. Finite-Horizon Tube Theorem (`[0, T]`) -/

private abbrev AnnulusProp {p q : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) (E : Matrix (Fin 1) (Fin p) ℝ)
    (K_o : Matrix (Fin p) (Fin 1) ℝ) (f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (α_low α_high α θ b_x b_K : ℝ) : Prop :=
  (∀ x xTilde : EuclideanSpace ℝ (Fin q), α_low ≤ ‖x‖ → ‖x‖ ≤ α_high → ‖xTilde‖ ≤ α_low / 2 →
    f (x + xTilde) ≠ 0 ∧ (∀ ν : EuclideanSpace ℝ (Fin p),
      ‖((E.toEuclideanLin ν).ofLp 0) • (f (x + xTilde) - f x)‖ ≤ θ * ‖ν‖ * ‖xTilde‖) ∧
      (∀ ν : EuclideanSpace ℝ (Fin p), ‖((E.toEuclideanLin ν).ofLp 0) • f x‖ ≤ θ * α * ‖ν‖)) ∧
  (∀ x xTilde : EuclideanSpace ℝ (Fin q), α_low ≤ ‖x‖ → ‖x‖ ≤ α_high → ‖xTilde‖ ≤ b_x →
    8 * θ * ‖(toEuclideanCLM (𝕜 := ℝ) P).comp (observerGainK K_o f (x + xTilde))‖ * ‖xTilde‖ ≤ 1
      ∧ ‖observerGainK K_o f (x + xTilde)‖ ≤ b_K)

private lemma annulus_at {p q : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} {E : Matrix (Fin 1) (Fin p) ℝ}
    {K_o : Matrix (Fin p) (Fin 1) ℝ} {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {α_low α_high α θ b_x b_K : ℝ} (hAnn : AnnulusProp P E K_o f α_low α_high α θ b_x b_K)
    (hbx_le : b_x ≤ α_low / 2) {x xHat : EuclideanSpace ℝ (Fin q)} (ν : EuclideanSpace ℝ (Fin p))
    (hlo : α_low ≤ ‖x‖) (hhi : ‖x‖ ≤ α_high) (hxt : ‖xHat - x‖ ≤ b_x) :
    f xHat ≠ 0 ∧ ‖((E.toEuclideanLin ν).ofLp 0) • (f xHat - f x)‖ ≤ θ * ‖ν‖ * ‖xHat - x‖ ∧
      ‖((E.toEuclideanLin ν).ofLp 0) • f x‖ ≤ θ * α * ‖ν‖ ∧
      8 * θ * ‖(toEuclideanCLM (𝕜 := ℝ) P).comp (observerGainK K_o f xHat)‖ * ‖xHat - x‖ ≤ 1 ∧
      ‖observerGainK K_o f xHat‖ ≤ b_K := by
  have ⟨hfne, hLip, hfx⟩ := hAnn.1 x (xHat - x) hlo hhi (hxt.trans hbx_le)
  have ⟨hSm, hK⟩ := hAnn.2 x (xHat - x) hlo hhi hxt
  rw [add_sub_cancel] at hfne hLip hSm hK; exact ⟨hfne, hLip ν, hfx ν, hSm, hK⟩

private lemma observer_tildeX_eq_zero_of_isEmpty {p q : ℕ} [IsEmpty (Fin p)]
    {E : Matrix (Fin 1) (Fin p) ℝ} {K_o : Matrix (Fin p) (Fin 1) ℝ}
    {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)} {β : ℝ} (hβ : 0 < β)
    {σ : ℝ → EuclideanSpace ℝ (Fin p)} {x hat_x : ℝ → EuclideanSpace ℝ (Fin q)}
    {hat_σ : ℝ → EuclideanSpace ℝ (Fin p)} (hx0 : hat_x 0 - x 0 = 0)
    (hxt_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ hat_x s - x s)
      (((E.toEuclideanLin (observerNu K_o f x σ hat_x hat_σ t)).ofLp 0) • f (x t) -
        β • (hat_x t - x t)) (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), hat_x t - x t = 0 := by
  let V₂ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖hat_x s - x s‖ ^ 2
  have hV₂d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V₂ (-(2 * β) * V₂ t) (Ici 0) t :=
    fun t ht ↦ by
      have hν0 : observerNu K_o f x σ hat_x hat_σ t = 0 := by ext i; exact isEmptyElim i
      have hE0 : ((E.toEuclideanLin (observerNu K_o f x σ hat_x hat_σ t)).ofLp 0) = 0 := by
        rw [hν0, map_zero]; rfl
      refine (hasDerivWithinAt_half_norm_sq_Ici (hxt_d t ht)).congr_deriv ?_
      rw [hE0, zero_smul, zero_sub, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      dsimp only [V₂]; ring
  intro t ht
  have hV₂_le : V₂ t ≤ V₂ 0 + 0 / (2 * β) :=
    le_add_div_of_hasDerivWithinAt_le_Icc_zero ht (by positivity) le_rfl (by simp [V₂, hx0])
      (fun r hr ↦ (hV₂d r hr.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun r hr ↦ hV₂d r hr.1) (fun r _ ↦ by rw [add_zero]) ⟨ht, le_rfl⟩
  have hV₂0 : V₂ 0 = 0 := by simp [V₂, hx0]
  rw [hV₂0, zero_div, add_zero] at hV₂_le
  have hsq : ‖hat_x t - x t‖ ^ 2 ≤ 0 := by dsimp [V₂] at hV₂_le; linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

private lemma observer_tube_from_derivs {p m q : ℕ} [Nonempty (Fin p)]
    {S P : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin m) ℝ}
    {E : Matrix (Fin 1) (Fin p) ℝ} {K_o : Matrix (Fin p) (Fin 1) ℝ}
    (hP : P.PosDef) (hLyap : P * (S - K_o * E) + (S - K_o * E)ᵀ * P = -1)
    {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {α_low α_high α θ b_x b_K b_o b_χ β T : ℝ} (hb_o : 0 ≤ b_o) (hb_χ : 0 ≤ b_χ) (hT : 0 ≤ T)
    (hbx_pos : 0 < b_x) (hbK_pos : 0 < b_K) (hbx_le : b_x ≤ α_low / 2)
    (hAnn : AnnulusProp P E K_o f α_low α_high α θ b_x b_K)
    (hβ₁ : (hP.spectralCond * b_o ^ 2 + 8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond) /
      (4 * b_x ^ 2) + θ ^ 2 * α ^ 2 < β)
    {σ : ℝ → EuclideanSpace ℝ (Fin p)} {χ : ℝ → EuclideanSpace ℝ (Fin m)}
    {x hat_x : ℝ → EuclideanSpace ℝ (Fin q)} {hat_σ : ℝ → EuclideanSpace ℝ (Fin p)}
    (hx0 : hat_x 0 - x 0 = 0) (hσ0 : ‖hat_σ 0 - σ 0‖ ≤ b_o)
    (hx_ann : ∀ t ∈ Ici (0 : ℝ), α_low ≤ ‖x t‖ ∧ ‖x t‖ ≤ α_high)
    (hχ : ∀ t ∈ Icc (0 : ℝ) T, ‖χ t‖ ≤ b_χ)
    (hxt_cont : ContinuousOn (fun s ↦ hat_x s - x s) (Icc 0 T))
    (hV₂d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ‖hat_x s - x s‖ ^ 2)
      ⟪hat_x t - x t, ((E.toEuclideanLin (observerNu K_o f x σ hat_x hat_σ t)).ofLp 0) • f (x t) -
        β • (hat_x t - x t)⟫ (Ici 0) t)
    (hνd : ∀ t ∈ Ici (0 : ℝ), f (hat_x t) ≠ 0 → HasDerivWithinAt
      (observerNu K_o f x σ hat_x hat_σ) ((S - K_o * E).toEuclideanLin
        (observerNu K_o f x σ hat_x hat_σ t) + observerGainK K_o f (hat_x t)
          (((E.toEuclideanLin (observerNu K_o f x σ hat_x hat_σ t)).ofLp 0) •
            (f (hat_x t) - f (x t))) - B.toEuclideanLin (χ t)) (Ici 0) t) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖hat_x t - x t‖ < b_x ∧ f (hat_x t) ≠ 0 ∧
      ‖observerGainK K_o f (hat_x t)‖ ≤ b_K ∧ ‖observerNu K_o f x σ hat_x hat_σ t‖ ^ 2 ≤
        hP.spectralCond * b_o ^ 2 + 8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond ∧
      ‖hat_σ t - σ t‖ < Real.sqrt (hP.spectralCond * b_o ^ 2 +
        8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond) + b_x * b_K := by
  let ν := observerNu K_o f x σ hat_x hat_σ
  let C_ν := hP.spectralCond * b_o ^ 2 + 8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond
  have hC_ν_nn : 0 ≤ C_ν := by have := zero_le_one.trans hP.one_le_spectralCond; positivity
  have hmax_pos := hP.maxEigenvalue_pos; have hmin_pos := hP.isSymm_minEigenvalue_pos
  have h_le : ∀ T₁ : ℝ, 0 ≤ T₁ → T₁ ≤ T → (∀ s ∈ Icc (0 : ℝ) T₁, ‖hat_x s - x s‖ ≤ b_x) →
      ∀ s ∈ Icc (0 : ℝ) T₁, ‖hat_x s - x s‖ < b_x ∧ f (hat_x s) ≠ 0 ∧
        ‖observerGainK K_o f (hat_x s)‖ ≤ b_K ∧ ‖ν s‖ ^ 2 ≤ C_ν := by
    intro T₁ hT₁ hT₁T hxt_le
    have hAnn_s (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T₁) := annulus_at hAnn hbx_le (ν s)
      (hx_ann s hs.1).1 (hx_ann s hs.1).2 (hxt_le s hs)
    let V₁ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ⟪ν s, P.toEuclideanLin (ν s)⟫
    let V₁' : ℝ → ℝ := fun s ↦ ⟪ν s, P.toEuclideanLin ((S - K_o * E).toEuclideanLin (ν s) +
      observerGainK K_o f (hat_x s)
        (((E.toEuclideanLin (ν s)).ofLp 0) • (f (hat_x s) - f (x s))) - B.toEuclideanLin (χ s))⟫
    have hV₁d : ∀ s ∈ Icc (0 : ℝ) T₁, HasDerivWithinAt V₁ (V₁' s) (Ici 0) s := fun s hs ↦
      hasDerivWithinAt_half_quadForm_Ici (posDef_isSymm hP) (hνd s hs.1 (hAnn_s s hs).1)
    have hV₁_le : ∀ s ∈ Ico (0 : ℝ) T₁,
        V₁' s ≤ -(1 / (2 * hP.isHermitian.isSymm.maxEigenvalue)) * V₁ s +
          2 * ‖P * B‖ ^ 2 * b_χ ^ 2 := fun s hs ↦ by
      have hs' := Ico_subset_Icc_self hs; have ⟨_, hLip, hfx, hSm, _⟩ := hAnn_s s hs'
      have hcore := (observer_lyapunov_deriv_ineqs B hP hLyap β (x s) (hat_x s) (ν s) (χ s)
        hLip hfx hSm).1
      have := (inner_toEuclideanLin_bounds hP (ν s)).2
      have hdiss : (1 / (2 * hP.isHermitian.isSymm.maxEigenvalue)) * V₁ s ≤
          (1 / 4 : ℝ) * ‖ν s‖ ^ 2 := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; dsimp [V₁]; linarith
      have hχsq : ‖χ s‖ ^ 2 ≤ b_χ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hb_χ).mpr (hχ s ⟨hs'.1, hs'.2.trans hT₁T⟩)
      exact hcore.trans (by linarith [mul_le_mul_of_nonneg_left hχsq (by positivity :
        0 ≤ 2 * ‖P * B‖ ^ 2)])
    have hν_sq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T₁) : ‖ν s‖ ^ 2 ≤ C_ν := by
      have hV₁0_nn : 0 ≤ V₁ 0 := by
        have := (inner_toEuclideanLin_bounds hP (ν 0)).1
        dsimp [V₁]; nlinarith [hmin_pos.le, sq_nonneg ‖ν 0‖]
      have hbound := le_add_div_of_hasDerivWithinAt_le_Icc_zero hT₁
        (by positivity : 0 < 1 / (2 * hP.isHermitian.isSymm.maxEigenvalue))
        (by positivity) hV₁0_nn
        (fun r hr ↦ (hV₁d r hr).continuousWithinAt.mono Icc_subset_Ici_self)
        (fun r hr ↦ hV₁d r (Ico_subset_Icc_self hr)) hV₁_le hs
      have := (inner_toEuclideanLin_bounds hP (ν s)).1
      have := (inner_toEuclideanLin_bounds hP (ν 0)).2
      have hsq0 : ‖ν 0‖ ^ 2 ≤ b_o ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hb_o).mpr (by simpa [ν, hx0] using hσ0)
      have := mul_le_mul_of_nonneg_left hsq0 hmax_pos.le
      have hdiv_eq : 2 * ‖P * B‖ ^ 2 * b_χ ^ 2 / (1 / (2 * hP.isHermitian.isSymm.maxEigenvalue)) =
          4 * hP.isHermitian.isSymm.maxEigenvalue * ‖P * B‖ ^ 2 * b_χ ^ 2 := by
        field_simp [hmax_pos.ne']; ring
      have hrhs : (1 / 2 : ℝ) * hP.isHermitian.isSymm.minEigenvalue * C_ν =
          (1 / 2 : ℝ) * hP.isHermitian.isSymm.maxEigenvalue * b_o ^ 2 +
            4 * hP.isHermitian.isSymm.maxEigenvalue * ‖P * B‖ ^ 2 * b_χ ^ 2 := by
        dsimp [C_ν]; rw [Matrix.PosDef.spectralCond_def]; field_simp [hmin_pos.ne']; ring
      dsimp [V₁] at hbound; rw [hdiv_eq] at hbound
      exact le_of_mul_le_mul_left (by linarith)
        (by positivity : 0 < hP.isHermitian.isSymm.minEigenvalue / 2)
    let V₂ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖hat_x s - x s‖ ^ 2
    let V₂' : ℝ → ℝ := fun s ↦
      ⟪hat_x s - x s, ((E.toEuclideanLin (ν s)).ofLp 0) • f (x s) - β • (hat_x s - x s)⟫
    have hμ₂ : 0 < 2 * (β - θ ^ 2 * α ^ 2) :=
      by linarith [show 0 ≤ C_ν / (4 * b_x ^ 2) by positivity]
    have hV₂_le : ∀ s ∈ Ico (0 : ℝ) T₁,
        V₂' s ≤ -(2 * (β - θ ^ 2 * α ^ 2)) * V₂ s + C_ν / 4 := fun s hs ↦ by
      have hs' := Ico_subset_Icc_self hs; have ⟨_, hLip, hfx, hSm, _⟩ := hAnn_s s hs'
      have := (observer_lyapunov_deriv_ineqs B hP hLyap β (x s) (hat_x s) (ν s) (χ s)
        hLip hfx hSm).2.1; have := hν_sq s hs'; dsimp [V₂, V₂'] at *; linarith
    intro s hs
    have hV2_s := le_add_div_of_hasDerivWithinAt_le_Icc_zero hT₁ hμ₂ (by positivity)
      (by simp [hx0]) (fun r hr ↦ (hV₂d r hr.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun r hr ↦ hV₂d r hr.1) hV₂_le hs
    rw [hx0, norm_zero] at hV2_s
    have hxt_sq_lt : ‖hat_x s - x s‖ ^ 2 < b_x ^ 2 := by
      have heq : 2 * (C_ν / 4 / (2 * (β - θ ^ 2 * α ^ 2))) = C_ν / (4 * (β - θ ^ 2 * α ^ 2)) := by
        field_simp [(by linarith : β - θ ^ 2 * α ^ 2 ≠ 0)]
      have hC_lt : C_ν < (β - θ ^ 2 * α ^ 2) * (4 * b_x ^ 2) :=
        (div_lt_iff₀ (by positivity : 0 < 4 * b_x ^ 2)).mp (by linarith)
      exact (show ‖hat_x s - x s‖ ^ 2 ≤ C_ν / (4 * (β - θ ^ 2 * α ^ 2)) by linarith).trans_lt
        ((div_lt_iff₀ (by linarith : 0 < 4 * (β - θ ^ 2 * α ^ 2))).mpr (by linarith))
    have ⟨hfne, _, _, _, hK⟩ := hAnn_s s hs
    exact ⟨(sq_lt_sq₀ (norm_nonneg _) hbx_pos.le).mp hxt_sq_lt, hfne, hK, hν_sq s hs⟩
  have hall_lt : ∀ t ∈ Icc (0 : ℝ) T, ‖hat_x t - x t‖ < b_x := fun t ht ↦ by
    by_contra hnot
    let S_bad : Set ℝ := {s ∈ Icc 0 T | b_x ≤ ‖hat_x s - x s‖}; let T₁ := sInf S_bad
    have hmem : T₁ ∈ S_bad :=
      (hxt_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
        ⟨t, ht, not_lt.mp hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have hT₁_pos : 0 < T₁ := lt_of_le_of_ne hmem.1.1 fun h0 ↦ by
      have hle := hmem.2; rw [← h0, hx0, norm_zero] at hle; linarith
    have hlt_left : ∀ s ∈ Ico (0 : ℝ) T₁, ‖hat_x s - x s‖ < b_x := fun s hs ↦ by
      by_contra hbad; exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hbad⟩)
    have hT₁_le : ‖hat_x T₁ - x T₁‖ ≤ b_x := by
      have : (𝓝[Ico 0 T₁] T₁).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hT₁_pos]; infer_instance
      have hsub : Ico (0 : ℝ) T₁ ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩
      exact le_of_tendsto ((hxt_cont.norm T₁ hmem.1).mono hsub)
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_left s hs).le)
    exact absurd hmem.2 (not_le_of_gt (h_le T₁ hmem.1.1 hmem.1.2 (fun s hs ↦
      hs.2.eq_or_lt.elim (fun heq ↦ heq ▸ hT₁_le) fun hlt ↦ (hlt_left s ⟨hs.1, hlt⟩).le)
      T₁ ⟨hmem.1.1, le_rfl⟩).1)
  have hmain := h_le T hT le_rfl fun s hs ↦ (hall_lt s hs).le
  intro t ht; obtain ⟨hxt, hfne, hK, hν⟩ := hmain t ht; refine ⟨hxt, hfne, hK, hν, ?_⟩
  have hKxt : ‖observerGainK K_o f (hat_x t) (hat_x t - x t)‖ < b_x * b_K := by
    have hle := ContinuousLinearMap.le_opNorm (observerGainK K_o f (hat_x t)) (hat_x t - x t)
    nlinarith [mul_le_mul_of_nonneg_right hK (norm_nonneg (hat_x t - x t)),
      mul_lt_mul_of_pos_left hxt hbK_pos]
  rw [show hat_σ t - σ t = ν t + observerGainK K_o f (hat_x t) (hat_x t - x t) by
    dsimp only [ν]; rw [observerNu_apply]; abel]
  exact (norm_add_le _ _).trans_lt
    (add_lt_add_of_le_of_lt (Real.le_sqrt_of_sq_le hν) hKxt)

/-- Finite-horizon `[0, T]` observer forward-invariance and error-tube theorem: under the annulus
bounds and the tube threshold on $\beta$, $\|\hat x(t) - x(t)\| < b_x$, $f(\hat x(t)) \neq 0$,
$\|K(\hat x(t))\| \le b_K$, and $\|\hat\sigma(t) - \sigma(t)\| < b_\sigma$ for all $t \in [0, T]$.
-/
theorem observer_finite_horizon_tube {p m q : ℕ} {S P : Matrix (Fin p) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin m) ℝ} {E : Matrix (Fin 1) (Fin p) ℝ} {ω_c : ℝ}
    {K_o : Matrix (Fin p) (Fin 1) ℝ} {f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (hf_diff : ContDiff ℝ 1 f) (hP : P.PosDef)
    (hLyap : P * (S - K_o * E) + (S - K_o * E)ᵀ * P = -1)
    {α_low α_high α θ b_x b_K b_o b_χ β T : ℝ} (hb_o : 0 ≤ b_o) (hb_χ : 0 ≤ b_χ) (hT : 0 ≤ T)
    (hbx_pos : 0 < b_x) (hbK_pos : 0 < b_K) (hbx_le : b_x ≤ α_low / 2)
    (hAnn₁ : ∀ x xTilde : EuclideanSpace ℝ (Fin q), α_low ≤ ‖x‖ → ‖x‖ ≤ α_high →
      ‖xTilde‖ ≤ α_low / 2 → f (x + xTilde) ≠ 0 ∧ (∀ ν : EuclideanSpace ℝ (Fin p),
        ‖((E.toEuclideanLin ν).ofLp 0) • (f (x + xTilde) - f x)‖ ≤ θ * ‖ν‖ * ‖xTilde‖) ∧
        (∀ ν : EuclideanSpace ℝ (Fin p), ‖((E.toEuclideanLin ν).ofLp 0) • f x‖ ≤ θ * α * ‖ν‖))
    (hAnn₂ : ∀ x xTilde : EuclideanSpace ℝ (Fin q), α_low ≤ ‖x‖ → ‖x‖ ≤ α_high → ‖xTilde‖ ≤ b_x →
      8 * θ * ‖(toEuclideanCLM (𝕜 := ℝ) P).comp (observerGainK K_o f (x + xTilde))‖ * ‖xTilde‖ ≤ 1
        ∧ ‖observerGainK K_o f (x + xTilde)‖ ≤ b_K)
    (hβ₁ : (hP.spectralCond * b_o ^ 2 + 8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond) /
      (4 * b_x ^ 2) + θ ^ 2 * α ^ 2 < β)
    {σ : ℝ → EuclideanSpace ℝ (Fin p)} {χ : ℝ → EuclideanSpace ℝ (Fin m)}
    {x hat_x : ℝ → EuclideanSpace ℝ (Fin q)} {hat_σ : ℝ → EuclideanSpace ℝ (Fin p)}
    (hOsc : IsFMOscillator S B E ω_c f f_o σ χ x) (hObs : IsFrequencyObserver S E ω_c f f_o
      (observerMu S E ω_c K_o f f_o β) (observerKappa E ω_c K_o f β) x hat_σ hat_x)
    (hx_ann : ∀ t ∈ Ici (0 : ℝ), α_low ≤ ‖x t‖ ∧ ‖x t‖ ≤ α_high)
    (hσ0 : ‖hat_σ 0 - σ 0‖ ≤ b_o) (hχ : ∀ t ∈ Icc (0 : ℝ) T, ‖χ t‖ ≤ b_χ) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖hat_x t - x t‖ < b_x ∧ f (hat_x t) ≠ 0 ∧
      ‖observerGainK K_o f (hat_x t)‖ ≤ b_K ∧ ‖observerNu K_o f x σ hat_x hat_σ t‖ ^ 2 ≤
        hP.spectralCond * b_o ^ 2 + 8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond ∧
      ‖hat_σ t - σ t‖ < Real.sqrt (hP.spectralCond * b_o ^ 2 +
        8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond) + b_x * b_K := by
  obtain ⟨⟨hx0, _⟩, hxt_d, hνd⟩ := hasDerivWithinAt_observerNu_and_tildeX hf_diff hOsc hObs
  by_cases hp : Nonempty (Fin p)
  · exact observer_tube_from_derivs hP hLyap hb_o hb_χ hT hbx_pos hbK_pos hbx_le ⟨hAnn₁, hAnn₂⟩ hβ₁
      hx0 hσ0 hx_ann hχ (fun s hs ↦ (hxt_d s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun t ht ↦ hasDerivWithinAt_half_norm_sq_Ici (hxt_d t ht)) hνd
  · have : IsEmpty (Fin p) := not_nonempty_iff.mp hp
    have hsc : hP.spectralCond = 0 := spectralCond_eq_zero_of_isEmpty hP
    have hβ_pos : 0 < β := by
      rw [hsc] at hβ₁
      simp only [zero_mul, mul_zero, add_zero, zero_div, zero_add] at hβ₁
      linarith [mul_nonneg (sq_nonneg θ) (sq_nonneg α)]
    have hxt0 := observer_tildeX_eq_zero_of_isEmpty hβ_pos hx0 hxt_d
    intro t ht
    have hxt : hat_x t - x t = 0 := hxt0 t ht.1
    have hhatx : hat_x t = x t := sub_eq_zero.mp hxt
    have hν0 : observerNu K_o f x σ hat_x hat_σ t = 0 := by ext i; exact isEmptyElim i
    have hσt : hat_σ t - σ t = 0 := by ext i; exact isEmptyElim i
    have hK0 : observerGainK K_o f (hat_x t) = 0 := by ext v i; exact isEmptyElim i
    refine ⟨by rwa [hxt, norm_zero], ?_, by rw [hK0, norm_zero]; exact hbK_pos.le,
      by rw [hν0, norm_zero, hsc]; simp, by rw [hσt, norm_zero]; positivity⟩
    have hfne := (hAnn₁ (x t) 0 (hx_ann t ht.1).1 (hx_ann t ht.1).2
      (by rw [norm_zero]; linarith)).1
    rwa [add_zero, ← hhatx] at hfne

/-! ### 4. Global `[0, ∞)` Observer Lyapunov Inequalities and ISS Gain -/

private lemma limsup_sub_le_of_isEmpty {p m : ℕ} [IsEmpty (Fin p)] {γ b_χ : ℝ} (hγ : 0 < γ)
    {σ hat_σ : ℝ → EuclideanSpace ℝ (Fin p)} {χ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hχ : ∀ t ∈ Ici (0 : ℝ), ‖χ t‖ ≤ b_χ) :
    Filter.limsup (fun t ↦ ‖hat_σ t - σ t‖) Filter.atTop ≤
      γ * Filter.limsup (fun t ↦ ‖χ t‖) Filter.atTop := by
  have hσ0 : (fun t ↦ ‖hat_σ t - σ t‖) = fun _ ↦ (0 : ℝ) := funext fun t ↦ by
    rw [show hat_σ t - σ t = 0 from by ext i; exact isEmptyElim i, norm_zero]
  have hχ_bdd : IsBoundedUnder (· ≤ ·) Filter.atTop (fun t ↦ ‖χ t‖) :=
    isBoundedUnder_of_eventually_le ((eventually_ge_atTop (0 : ℝ)).mono hχ)
  have hχ_nn : 0 ≤ Filter.limsup (fun t ↦ ‖χ t‖) Filter.atTop :=
    limsup_nonneg_of_eventually_nonneg (Eventually.of_forall fun t ↦ norm_nonneg (χ t)) hχ_bdd
  rw [hσ0, Filter.limsup_const]
  exact mul_nonneg hγ.le hχ_nn

private lemma observer_global_from_derivs {p m q : ℕ} [Nonempty (Fin p)]
    {S P : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin m) ℝ}
    {E : Matrix (Fin 1) (Fin p) ℝ} {K_o : Matrix (Fin p) (Fin 1) ℝ}
    (hP : P.PosDef) (hLyap : P * (S - K_o * E) + (S - K_o * E)ᵀ * P = -1)
    {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {α_low α_high α θ b_x b_K b_o b_χ β γ : ℝ} (hb_o : 0 ≤ b_o) (hb_χ : 0 ≤ b_χ) (hγ : 0 < γ)
    (hbx_pos : 0 < b_x) (hbK_pos : 0 < b_K) (hbx_le : b_x ≤ α_low / 2)
    (hAnn : AnnulusProp P E K_o f α_low α_high α θ b_x b_K)
    (hβ₁ : (hP.spectralCond * b_o ^ 2 + 8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond) /
      (4 * b_x ^ 2) + θ ^ 2 * α ^ 2 < β)
    (hβ₂ : b_K ^ 2 / 4 + θ ^ 2 * α ^ 2 < β)
    (hβ₃ : 1 / (8 * hP.isHermitian.isSymm.minEigenvalue) +
      2 * hP.isHermitian.isSymm.minEigenvalue * θ ^ 2 * α ^ 2 ≤ β)
    (hCond : ‖P * B‖ * Real.sqrt hP.spectralCond < γ / 8)
    {σ : ℝ → EuclideanSpace ℝ (Fin p)} {χ : ℝ → EuclideanSpace ℝ (Fin m)}
    {x hat_x : ℝ → EuclideanSpace ℝ (Fin q)} {hat_σ : ℝ → EuclideanSpace ℝ (Fin p)}
    (hx0 : hat_x 0 - x 0 = 0) (hσ0 : ‖hat_σ 0 - σ 0‖ ≤ b_o)
    (hx_ann : ∀ t ∈ Ici (0 : ℝ), α_low ≤ ‖x t‖ ∧ ‖x t‖ ≤ α_high)
    (hχ : ∀ t ∈ Ici (0 : ℝ), ‖χ t‖ ≤ b_χ)
    (hxt_cont : ∀ t ∈ Ici (0 : ℝ), ContinuousWithinAt (fun s ↦ hat_x s - x s) (Ici 0) t)
    (hV₂d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ‖hat_x s - x s‖ ^ 2)
      ⟪hat_x t - x t, ((E.toEuclideanLin (observerNu K_o f x σ hat_x hat_σ t)).ofLp 0) • f (x t) -
        β • (hat_x t - x t)⟫ (Ici 0) t)
    (hνd : ∀ t ∈ Ici (0 : ℝ), f (hat_x t) ≠ 0 → HasDerivWithinAt
      (observerNu K_o f x σ hat_x hat_σ) ((S - K_o * E).toEuclideanLin
        (observerNu K_o f x σ hat_x hat_σ t) + observerGainK K_o f (hat_x t)
          (((E.toEuclideanLin (observerNu K_o f x σ hat_x hat_σ t)).ofLp 0) •
            (f (hat_x t) - f (x t))) - B.toEuclideanLin (χ t)) (Ici 0) t) :
    let ν := observerNu K_o f x σ hat_x hat_σ
    let V_obs := fun t ↦ observerLyapunovV hP (ν t) (hat_x t - x t)
    let V₂ := fun t ↦ (1 / 2 : ℝ) * ‖hat_x t - x t‖ ^ 2
    (∀ t ∈ Ici (0 : ℝ), ‖hat_x t - x t‖ < b_x ∧ f (hat_x t) ≠ 0 ∧
      ‖observerGainK K_o f (hat_x t)‖ ≤ b_K ∧ ‖ν t‖ ^ 2 ≤
        hP.spectralCond * b_o ^ 2 + 8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond ∧
      ‖hat_σ t - σ t‖ < Real.sqrt (hP.spectralCond * b_o ^ 2 +
        8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond) + b_x * b_K) ∧
    (∀ t ∈ Ici (0 : ℝ),
      (1 / 2 : ℝ) * hP.isHermitian.isSymm.minEigenvalue * ‖pairVec (ν t) (hat_x t - x t)‖ ^ 2 ≤
        V_obs t ∧
      V_obs t ≤ (1 / 2 : ℝ) * hP.isHermitian.isSymm.maxEigenvalue *
        ‖pairVec (ν t) (hat_x t - x t)‖ ^ 2) ∧
    (∃ V_obs' : ℝ → ℝ, (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V_obs (V_obs' t) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ),
        V_obs' t ≤ -(1 / (8 : ℝ)) * ‖pairVec (ν t) (hat_x t - x t)‖ ^ 2 +
            2 * ‖P * B‖ ^ 2 * ‖χ t‖ ^ 2 ∧
          V_obs' t ≤ -(1 / (4 * hP.isHermitian.isSymm.maxEigenvalue)) * V_obs t +
            2 * ‖P * B‖ ^ 2 * ‖χ t‖ ^ 2)) ∧
    (∃ V₂' : ℝ → ℝ, (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V₂ (V₂' t) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ), V₂' t ≤ -2 * (β - θ ^ 2 * α ^ 2) * V₂ t + (1 / 4 : ℝ) * ‖ν t‖ ^ 2)) ∧
    Filter.limsup (fun t ↦ ‖hat_σ t - σ t‖) Filter.atTop ≤
      γ * Filter.limsup (fun t ↦ ‖χ t‖) Filter.atTop := by
  let ν := observerNu K_o f x σ hat_x hat_σ
  let V_obs : ℝ → ℝ := fun s ↦ observerLyapunovV hP (ν s) (hat_x s - x s)
  let V₂ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖hat_x s - x s‖ ^ 2
  let C_ν := hP.spectralCond * b_o ^ 2 + 8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond
  have htube : ∀ t ∈ Ici (0 : ℝ), ‖hat_x t - x t‖ < b_x ∧ f (hat_x t) ≠ 0 ∧
      ‖observerGainK K_o f (hat_x t)‖ ≤ b_K ∧ ‖ν t‖ ^ 2 ≤ C_ν ∧
      ‖hat_σ t - σ t‖ < Real.sqrt C_ν + b_x * b_K := fun t ht ↦
    observer_tube_from_derivs hP hLyap hb_o hb_χ ht hbx_pos hbK_pos hbx_le hAnn hβ₁ hx0
      hσ0 hx_ann (fun s hs ↦ hχ s hs.1)
      (fun s hs ↦ (hxt_cont s hs.1).mono Icc_subset_Ici_self) hV₂d hνd t ⟨ht, le_rfl⟩
  have hAnn_g (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) := annulus_at hAnn hbx_le (ν t)
    (hx_ann t ht).1 (hx_ann t ht).2 (htube t ht).1.le
  let ν' : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ (S - K_o * E).toEuclideanLin (ν t) +
    observerGainK K_o f (hat_x t)
      (((E.toEuclideanLin (ν t)).ofLp 0) • (f (hat_x t) - f (x t))) - B.toEuclideanLin (χ t)
  let V₂' : ℝ → ℝ := fun t ↦
    ⟪hat_x t - x t, ((E.toEuclideanLin (ν t)).ofLp 0) • f (x t) - β • (hat_x t - x t)⟫
  let V_obs' : ℝ → ℝ := fun t ↦
    ⟪ν t, P.toEuclideanLin (ν' t)⟫ + hP.isHermitian.isSymm.minEigenvalue * V₂' t
  have hmin_pos := hP.isSymm_minEigenvalue_pos; have hmax_pos := hP.maxEigenvalue_pos
  have hVobs_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V_obs (V_obs' t) (Ici 0) t := fun t ht ↦ by
    rw [show V_obs = fun s ↦ (1 / 2 : ℝ) * ⟪ν s, P.toEuclideanLin (ν s)⟫ +
        hP.isHermitian.isSymm.minEigenvalue * V₂ s by
      ext s; simp only [V_obs, V₂, observerLyapunovV_def]; ring]
    exact (hasDerivWithinAt_half_quadForm_Ici (posDef_isSymm hP)
      (hνd t ht (htube t ht).2.1)).add
      ((hV₂d t ht).const_mul hP.isHermitian.isSymm.minEigenvalue)
  have hVobs_le : ∀ t ∈ Ici (0 : ℝ),
      V_obs' t ≤ -(1 / (8 : ℝ)) * ‖pairVec (ν t) (hat_x t - x t)‖ ^ 2 +
          2 * ‖P * B‖ ^ 2 * ‖χ t‖ ^ 2 ∧
        V_obs' t ≤ -(1 / (4 * hP.isHermitian.isSymm.maxEigenvalue)) * V_obs t +
          2 * ‖P * B‖ ^ 2 * ‖χ t‖ ^ 2 :=
    fun t ht ↦ by
      have ⟨_, hLip, hfx, hSm, _⟩ := hAnn_g t ht
      have hcore := (observer_lyapunov_deriv_ineqs B hP hLyap β (x t) (hat_x t) (ν t) (χ t)
        hLip hfx hSm).2.2
      have hcomp : 1 / 8 ≤ hP.isHermitian.isSymm.minEigenvalue *
          (β - 2 * hP.isHermitian.isSymm.minEigenvalue * θ ^ 2 * α ^ 2) :=
        (div_le_iff₀' hmin_pos).mp (by rw [div_div]; linarith)
      have := mul_le_mul_of_nonneg_right hcomp (sq_nonneg ‖hat_x t - x t‖)
      have h1 : V_obs' t ≤ -(1 / 8 : ℝ) * ‖pairVec (ν t) (hat_x t - x t)‖ ^ 2 +
          2 * ‖P * B‖ ^ 2 * ‖χ t‖ ^ 2 := by rw [norm_pairVec_sq]; linarith
      have hup := (observerLyapunovV_bounds hP (ν t) (hat_x t - x t)).2
      have h2 : (1 / (4 * hP.isHermitian.isSymm.maxEigenvalue)) * V_obs t ≤
          (1 / 8 : ℝ) * ‖pairVec (ν t) (hat_x t - x t)‖ ^ 2 := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; dsimp [V_obs]; linarith
      exact ⟨h1, by linarith⟩
  have hV₂_le : ∀ t ∈ Ici (0 : ℝ),
      V₂' t ≤ -2 * (β - θ ^ 2 * α ^ 2) * V₂ t + (1 / 4 : ℝ) * ‖ν t‖ ^ 2 := fun t ht ↦ by
    have ⟨_, hLip, hfx, hSm, _⟩ := hAnn_g t ht
    have := (observer_lyapunov_deriv_ineqs B hP hLyap β (x t) (hat_x t) (ν t) (χ t)
      hLip hfx hSm).2.1; dsimp [V₂]; linarith
  have ⟨hzb, _, hub, _, hsup_z⟩ := iss_limsup_norm_le
    (by positivity : 0 < (1 / 2 : ℝ) * hP.isHermitian.isSymm.minEigenvalue)
    (by positivity : 0 < 1 / (4 * hP.isHermitian.isSymm.maxEigenvalue)) (by positivity)
    (fun t _ ↦ (observerLyapunovV_bounds hP (ν t) (hat_x t - x t)).1)
    hVobs_d (fun t ht ↦ (hVobs_le t ht).2) ⟨b_χ, hb_χ, hχ⟩
  have hgain_obs : Real.sqrt ((2 * ‖P * B‖ ^ 2) /
      (((1 / 2 : ℝ) * hP.isHermitian.isSymm.minEigenvalue) *
        (1 / (4 * hP.isHermitian.isSymm.maxEigenvalue)))) =
      4 * ‖P * B‖ * Real.sqrt hP.spectralCond := by
    rw [show (2 * ‖P * B‖ ^ 2) /
          (((1 / 2 : ℝ) * hP.isHermitian.isSymm.minEigenvalue) *
            (1 / (4 * hP.isHermitian.isSymm.maxEigenvalue))) =
          (4 * ‖P * B‖) ^ 2 * hP.spectralCond by
        rw [Matrix.PosDef.spectralCond_def]; field_simp [hmin_pos.ne', hmax_pos.ne']; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hχ_sup_nn := limsup_nonneg_of_eventually_nonneg
    (Eventually.of_forall fun t ↦ norm_nonneg (χ t)) hub
  have hsup_z_le : Filter.limsup (fun t ↦ ‖pairVec (ν t) (hat_x t - x t)‖) atTop ≤
      (γ / 2) * Filter.limsup (fun t ↦ ‖χ t‖) atTop := by
    have hdiv : 4 * ‖P * B‖ * Real.sqrt hP.spectralCond / γ ≤ 1 / 2 :=
      (div_le_iff₀ hγ).mpr (by linarith)
    have hcoeff : 4 * ‖P * B‖ * Real.sqrt hP.spectralCond ≤ γ / 2 := by
      nlinarith [div_mul_cancel₀ (4 * ‖P * B‖ * Real.sqrt hP.spectralCond) hγ.ne', hγ.le]
    rw [hgain_obs] at hsup_z; exact hsup_z.trans (mul_le_mul_of_nonneg_right hcoeff hχ_sup_nn)
  have hsup_ν_le_z := limsup_mono_of_eventually_le (Eventually.of_forall fun _ ↦ norm_nonneg _)
    hzb (Eventually.of_forall fun t ↦ norm_fst_le_norm_pairVec (ν t) (hat_x t - x t))
  have hμ₂ : 0 < 2 * (β - θ ^ 2 * α ^ 2) := by linarith [show 0 ≤ b_K ^ 2 / 4 by positivity]
  have ⟨hxtb, _, hνb, _, hsup_xt⟩ := iss_limsup_norm_le (c₁ := (1 / 2 : ℝ))
    (μ := 2 * (β - θ ^ 2 * α ^ 2)) (C := (1 / 4 : ℝ)) (by norm_num) hμ₂ (by norm_num)
    (fun _ _ ↦ le_rfl) hV₂d (fun t ht ↦ (hV₂_le t ht).trans_eq (by dsimp [V₂]; ring))
    ⟨Real.sqrt C_ν, Real.sqrt_nonneg _, fun t ht ↦ Real.le_sqrt_of_sq_le (htube t ht).2.2.2.1⟩
  have hν_sup_nn := limsup_nonneg_of_eventually_nonneg
    (Eventually.of_forall fun t ↦ norm_nonneg (ν t)) hνb
  have hgain_xt :
      Real.sqrt ((1 / 4 : ℝ) / ((1 / 2 : ℝ) * (2 * (β - θ ^ 2 * α ^ 2)))) ≤ 1 / b_K := by
    have hfrac : 1 / (4 * (β - θ ^ 2 * α ^ 2)) ≤ (1 / b_K) ^ 2 :=
      _root_.one_div_pow b_K 2 ▸ one_div_le_one_div_of_le (sq_pos_of_pos hbK_pos) (by linarith)
    rw [show (1 / 4 : ℝ) / ((1 / 2 : ℝ) * (2 * (β - θ ^ 2 * α ^ 2))) =
      1 / (4 * (β - θ ^ 2 * α ^ 2)) by field_simp [(by linarith : β - θ ^ 2 * α ^ 2 ≠ 0)]]
    exact (Real.sqrt_le_sqrt hfrac).trans_eq (Real.sqrt_sq (one_div_nonneg.mpr hbK_pos.le))
  let Kxt : ℝ → ℝ := fun t ↦ ‖observerGainK K_o f (hat_x t) (hat_x t - x t)‖
  have hxt_ev : ∀ᶠ t in atTop, Kxt t ≤ b_K * ‖hat_x t - x t‖ :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (htube t ht).2.2.1 (norm_nonneg _))
  have hbK_xt_bdd : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ b_K * ‖hat_x t - x t‖) :=
    let ⟨M, hM⟩ := hxtb; ⟨b_K * M, eventually_map.mpr
      ((eventually_map.mp hM).mono fun _ h ↦ mul_le_mul_of_nonneg_left h hbK_pos.le)⟩
  have hKxt_bdd : IsBoundedUnder (· ≤ ·) atTop Kxt :=
    let ⟨M, hM⟩ := hbK_xt_bdd; ⟨M, eventually_map.mpr
      (hxt_ev.mp ((eventually_map.mp hM).mono fun _ h₂ h₁ ↦ h₁.trans h₂))⟩
  have hsup_Kxt : Filter.limsup Kxt atTop ≤ Filter.limsup (fun t ↦ ‖ν t‖) atTop := by
    have hm := limsup_mono_of_eventually_le (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hbK_xt_bdd hxt_ev
    have hc := limsup_const_mul_nonneg hbK_pos.le
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hxtb
    have hmul := mul_le_mul_of_nonneg_left
      (hsup_xt.trans (mul_le_mul_of_nonneg_right hgain_xt hν_sup_nn)) hbK_pos.le
    rw [show b_K * ((1 / b_K) * Filter.limsup (fun t ↦ ‖ν t‖) atTop) =
      Filter.limsup (fun t ↦ ‖ν t‖) atTop by field_simp [hbK_pos.ne']] at hmul
    linarith
  have hsum_bdd : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ‖ν t‖ + Kxt t) :=
    let ⟨M₁, hM₁⟩ := hνb; let ⟨M₂, hM₂⟩ := hKxt_bdd
    ⟨M₁ + M₂, eventually_map.mpr ((eventually_map.mp hM₁).mp
      ((eventually_map.mp hM₂).mono fun _ h₂ h₁ ↦ add_le_add h₁ h₂))⟩
  have htri : ∀ᶠ t in atTop, ‖hat_σ t - σ t‖ ≤ ‖ν t‖ + Kxt t :=
    Eventually.of_forall fun t ↦ by
      rw [show hat_σ t - σ t = ν t + observerGainK K_o f (hat_x t) (hat_x t - x t) by
        dsimp only [ν]; rw [observerNu_apply]; abel]; exact norm_add_le _ _
  refine ⟨htube, fun t _ ↦ observerLyapunovV_bounds hP (ν t) (hat_x t - x t),
    ⟨V_obs', hVobs_d, hVobs_le⟩, ⟨V₂', hV₂d, hV₂_le⟩, ?_⟩
  have h1 := limsup_mono_of_eventually_le
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hsum_bdd htri
  have h2 := limsup_add_le_of_bdd (Eventually.of_forall fun _ ↦ norm_nonneg _) hνb
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hKxt_bdd
  nlinarith [mul_le_mul_of_nonneg_left hsup_ν_le_z (by norm_num : (0 : ℝ) ≤ 2),
    mul_le_mul_of_nonneg_left hsup_z_le (by norm_num : (0 : ℝ) ≤ 2)]

/-- Global $[0, \infty)$ observer forward invariance, composite and $\tilde x$ Lyapunov
differential inequalities, and ISS $\limsup$ gain
$\limsup_{t\to\infty}\|\hat\sigma(t) - \sigma(t)\| \le \gamma \limsup_{t\to\infty}\|\chi(t)\|$. -/
theorem observer_global_lyapunov_and_gain {p m q : ℕ} {S P : Matrix (Fin p) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin m) ℝ} {E : Matrix (Fin 1) (Fin p) ℝ} {ω_c : ℝ}
    {K_o : Matrix (Fin p) (Fin 1) ℝ} {f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (hf_diff : ContDiff ℝ 1 f) (hP : P.PosDef)
    (hLyap : P * (S - K_o * E) + (S - K_o * E)ᵀ * P = -1)
    {α_low α_high α θ b_x b_K b_o b_χ β γ : ℝ} (hb_o : 0 ≤ b_o) (hb_χ : 0 ≤ b_χ) (hγ : 0 < γ)
    (hbx_pos : 0 < b_x) (hbK_pos : 0 < b_K) (hbx_le : b_x ≤ α_low / 2)
    (hAnn₁ : ∀ x xTilde : EuclideanSpace ℝ (Fin q), α_low ≤ ‖x‖ → ‖x‖ ≤ α_high →
      ‖xTilde‖ ≤ α_low / 2 → f (x + xTilde) ≠ 0 ∧ (∀ ν : EuclideanSpace ℝ (Fin p),
        ‖((E.toEuclideanLin ν).ofLp 0) • (f (x + xTilde) - f x)‖ ≤ θ * ‖ν‖ * ‖xTilde‖) ∧
        (∀ ν : EuclideanSpace ℝ (Fin p), ‖((E.toEuclideanLin ν).ofLp 0) • f x‖ ≤ θ * α * ‖ν‖))
    (hAnn₂ : ∀ x xTilde : EuclideanSpace ℝ (Fin q), α_low ≤ ‖x‖ → ‖x‖ ≤ α_high → ‖xTilde‖ ≤ b_x →
      8 * θ * ‖(toEuclideanCLM (𝕜 := ℝ) P).comp (observerGainK K_o f (x + xTilde))‖ * ‖xTilde‖ ≤ 1
        ∧ ‖observerGainK K_o f (x + xTilde)‖ ≤ b_K)
    (hβ₁ : (hP.spectralCond * b_o ^ 2 + 8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond) /
      (4 * b_x ^ 2) + θ ^ 2 * α ^ 2 < β)
    (hβ₂ : b_K ^ 2 / 4 + θ ^ 2 * α ^ 2 < β)
    (hβ₃ : 1 / (8 * hP.isHermitian.isSymm.minEigenvalue) +
      2 * hP.isHermitian.isSymm.minEigenvalue * θ ^ 2 * α ^ 2 ≤ β)
    (hCond : ‖P * B‖ * Real.sqrt hP.spectralCond < γ / 8)
    {σ : ℝ → EuclideanSpace ℝ (Fin p)} {χ : ℝ → EuclideanSpace ℝ (Fin m)}
    {x hat_x : ℝ → EuclideanSpace ℝ (Fin q)} {hat_σ : ℝ → EuclideanSpace ℝ (Fin p)}
    (hOsc : IsFMOscillator S B E ω_c f f_o σ χ x) (hObs : IsFrequencyObserver S E ω_c f f_o
      (observerMu S E ω_c K_o f f_o β) (observerKappa E ω_c K_o f β) x hat_σ hat_x)
    (hx_ann : ∀ t ∈ Ici (0 : ℝ), α_low ≤ ‖x t‖ ∧ ‖x t‖ ≤ α_high)
    (hσ0 : ‖hat_σ 0 - σ 0‖ ≤ b_o) (hχ : ∀ t ∈ Ici (0 : ℝ), ‖χ t‖ ≤ b_χ) :
    let ν := observerNu K_o f x σ hat_x hat_σ
    let V_obs := fun t ↦ observerLyapunovV hP (ν t) (hat_x t - x t)
    let V₂ := fun t ↦ (1 / 2 : ℝ) * ‖hat_x t - x t‖ ^ 2
    (∀ t ∈ Ici (0 : ℝ), ‖hat_x t - x t‖ < b_x ∧ f (hat_x t) ≠ 0 ∧
      ‖observerGainK K_o f (hat_x t)‖ ≤ b_K ∧ ‖ν t‖ ^ 2 ≤
        hP.spectralCond * b_o ^ 2 + 8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond ∧
      ‖hat_σ t - σ t‖ < Real.sqrt (hP.spectralCond * b_o ^ 2 +
        8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond) + b_x * b_K) ∧
    (∀ t ∈ Ici (0 : ℝ),
      (1 / 2 : ℝ) * hP.isHermitian.isSymm.minEigenvalue * ‖pairVec (ν t) (hat_x t - x t)‖ ^ 2 ≤
        V_obs t ∧
      V_obs t ≤ (1 / 2 : ℝ) * hP.isHermitian.isSymm.maxEigenvalue *
        ‖pairVec (ν t) (hat_x t - x t)‖ ^ 2) ∧
    (∃ V_obs' : ℝ → ℝ, (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V_obs (V_obs' t) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ),
        V_obs' t ≤ -(1 / (8 : ℝ)) * ‖pairVec (ν t) (hat_x t - x t)‖ ^ 2 +
            2 * ‖P * B‖ ^ 2 * ‖χ t‖ ^ 2 ∧
          V_obs' t ≤ -(1 / (4 * hP.isHermitian.isSymm.maxEigenvalue)) * V_obs t +
            2 * ‖P * B‖ ^ 2 * ‖χ t‖ ^ 2)) ∧
    (∃ V₂' : ℝ → ℝ, (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V₂ (V₂' t) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ), V₂' t ≤ -2 * (β - θ ^ 2 * α ^ 2) * V₂ t + (1 / 4 : ℝ) * ‖ν t‖ ^ 2)) ∧
    Filter.limsup (fun t ↦ ‖hat_σ t - σ t‖) Filter.atTop ≤
      γ * Filter.limsup (fun t ↦ ‖χ t‖) Filter.atTop := by
  obtain ⟨⟨hx0, _⟩, hxt_d, hνd⟩ := hasDerivWithinAt_observerNu_and_tildeX hf_diff hOsc hObs
  by_cases hp : Nonempty (Fin p)
  · exact observer_global_from_derivs hP hLyap hb_o hb_χ hγ hbx_pos hbK_pos hbx_le ⟨hAnn₁, hAnn₂⟩
      hβ₁ hβ₂ hβ₃ hCond hx0 hσ0 hx_ann hχ (fun t ht ↦ (hxt_d t ht).continuousWithinAt)
      (fun t ht ↦ hasDerivWithinAt_half_norm_sq_Ici (hxt_d t ht)) hνd
  · have : IsEmpty (Fin p) := not_nonempty_iff.mp hp
    have hsc : hP.spectralCond = 0 := spectralCond_eq_zero_of_isEmpty hP
    have hmin0 : hP.isHermitian.isSymm.minEigenvalue = 0 := minEigenvalue_eq_zero_of_isEmpty hP
    have hβ_pos : 0 < β := by
      rw [hsc] at hβ₁
      simp only [zero_mul, mul_zero, add_zero, zero_div, zero_add] at hβ₁
      linarith [mul_nonneg (sq_nonneg θ) (sq_nonneg α)]
    have hxt0 := observer_tildeX_eq_zero_of_isEmpty hβ_pos hx0 hxt_d
    have hν0 : ∀ t, observerNu K_o f x σ hat_x hat_σ t = 0 := fun t ↦ by ext i; exact isEmptyElim i
    have hVobs0 : ∀ t,
        observerLyapunovV hP (observerNu K_o f x σ hat_x hat_σ t) (hat_x t - x t) = 0 :=
      fun t ↦ by rw [observerLyapunovV_def, hν0 t, hmin0]; simp
    refine ⟨fun t ht ↦ ?_, fun t _ ↦ observerLyapunovV_bounds hP _ _,
      ⟨fun _ ↦ 0, fun t _ ↦ ?_, fun t ht ↦ ?_⟩,
      ⟨fun t ↦ ⟪hat_x t - x t,
        ((E.toEuclideanLin (observerNu K_o f x σ hat_x hat_σ t)).ofLp 0) • f (x t) -
          β • (hat_x t - x t)⟫, fun t ht ↦ hasDerivWithinAt_half_norm_sq_Ici (hxt_d t ht),
        fun t ht ↦ by dsimp only; rw [hxt0 t ht, hν0 t]; simp⟩,
      limsup_sub_le_of_isEmpty hγ hχ⟩
    · have hxt : hat_x t - x t = 0 := hxt0 t ht
      have hhatx : hat_x t = x t := sub_eq_zero.mp hxt
      have hσt : hat_σ t - σ t = 0 := by ext i; exact isEmptyElim i
      have hK0 : observerGainK K_o f (hat_x t) = 0 := by ext v i; exact isEmptyElim i
      refine ⟨by rwa [hxt, norm_zero], ?_, by rw [hK0, norm_zero]; exact hbK_pos.le,
        by rw [hν0 t, norm_zero, hsc]; simp, by rw [hσt, norm_zero]; positivity⟩
      have hfne := (hAnn₁ (x t) 0 (hx_ann t ht).1 (hx_ann t ht).2
        (by rw [norm_zero]; linarith)).1
      rwa [add_zero, ← hhatx] at hfne
    · dsimp only
      rw [show (fun s ↦ observerLyapunovV hP (observerNu K_o f x σ hat_x hat_σ s)
          (hat_x s - x s)) = fun _ ↦ (0 : ℝ) from funext hVobs0]
      exact hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
    · dsimp only
      rw [hVobs0 t, hν0 t, hxt0 t ht, norm_pairVec_sq, norm_zero]
      refine ⟨?_, ?_⟩
      · rw [norm_zero, show (0 : ℝ) ^ 2 + 0 ^ 2 = 0 by norm_num, mul_zero, zero_add]; positivity
      · rw [mul_zero, zero_add]; positivity

/-! ### 5. Lemma 3.1 (``) and Skew-Symmetric Two-Argument Variant -/

/-- Existence of explicit nonlinear frequency observer gain laws $(\mu, \kappa)$: for any
bounded persistently exciting oscillator signal $\underline\alpha \le \|x(t)\| \le \bar\alpha$,
initial observer error $\|\hat\sigma(0) - \sigma(0)\| \le b_o$, bounded input
$\|\chi(t)\| \le b_\chi$, and Lyapunov gain solution $(K_o, P)$ satisfying
$P(S - K_o E) + (S - K_o E)^\top P = -I$ and $\|PB\|\sqrt{\varpi(P)} < \gamma / 8$,
the explicit observer laws $\mu, \kappa$ achieve
$\limsup_{t\to\infty}\|\hat\sigma(t) - \sigma(t)\| \le \gamma \limsup_{t\to\infty}\|\chi(t)\|$.
-/
theorem exists_frequency_observer_gain {p m q : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (hf_diff : ContDiff ℝ 1 f) (hf_ne : ∀ v, v ≠ 0 → f v ≠ 0)
    {b_χ α_low α_high b_o γ : ℝ} (hb_χ : 0 ≤ b_χ) (hα_low : 0 < α_low)
    (hα_high : α_low ≤ α_high) (hb_o : 0 < b_o) (hγ : 0 < γ)
    {K_o : Matrix (Fin p) (Fin 1) ℝ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (hLyap : P * (S - K_o * E) + (S - K_o * E)ᵀ * P = -1)
    (hCond : ‖P * B‖ * Real.sqrt hP.spectralCond < γ / 8) :
    ∃ (μ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
          EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (κ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
          EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)),
      ∀ (σ : ℝ → EuclideanSpace ℝ (Fin p)) (χ : ℝ → EuclideanSpace ℝ (Fin m))
        (x : ℝ → EuclideanSpace ℝ (Fin q))
        (hat_σ : ℝ → EuclideanSpace ℝ (Fin p)) (hat_x : ℝ → EuclideanSpace ℝ (Fin q)),
        IsFMOscillator S B E ω_c f f_o σ χ x →
        IsFrequencyObserver S E ω_c f f_o μ κ x hat_σ hat_x →
        (∀ t ∈ Ici (0 : ℝ), ‖χ t‖ ≤ b_χ) →
        (∀ t ∈ Ici (0 : ℝ), α_low ≤ ‖x t‖ ∧ ‖x t‖ ≤ α_high) → ‖hat_σ 0 - σ 0‖ ≤ b_o →
        Filter.limsup (fun t ↦ ‖hat_σ t - σ t‖) Filter.atTop ≤
          γ * Filter.limsup (fun t ↦ ‖χ t‖) Filter.atTop := by
  obtain ⟨α, θ, b_x, b_K, _, _, hbx_pos, hbK_pos, hbx_le, hAnn₁, hAnn₂⟩ :=
    exists_observer_annulus_bounds hf_diff hf_ne hα_low hα_high E K_o P
  let β := observerBeta hP B α θ b_x b_K b_o b_χ
  exact ⟨observerMu S E ω_c K_o f f_o β, observerKappa E ω_c K_o f β,
    fun σ χ x hat_σ hat_x hOsc hObs hχ hx_ann hσ0 ↦
      (observer_global_lyapunov_and_gain hf_diff hP hLyap hb_o.le hb_χ hγ hbx_pos hbK_pos hbx_le
        hAnn₁ hAnn₂ (observerBeta_gt_tube hP B α θ b_x b_K b_o b_χ)
        (observerBeta_gt_gain hP B α θ b_x b_K b_o b_χ)
        (observerBeta_ge_composite hP B α θ b_x b_K b_o b_χ) hCond hOsc hObs hx_ann hσ0
        hχ).2.2.2.2⟩

private noncomputable def observerKappaTwoArg {p q : ℕ} (E : Matrix (Fin 1) (Fin p) ℝ)
    (K_o : Matrix (Fin p) (Fin 1) ℝ) (f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (β : ℝ) (x xHat : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  -β • (xHat - x) - ((E.toEuclideanLin (observerGainK K_o f xHat (xHat - x))).ofLp 0) • f x

private noncomputable def observerMuTwoArg {p q : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ) (K_o : Matrix (Fin p) (Fin 1) ℝ)
    (f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) (β : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin q)) (σHat : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  observerGainK K_o f xHat (observerKappaTwoArg E K_o f β x xHat) +
    observerGainK K_o f xHat (carrierFreq E ω_c σHat • (f xHat - f x)) +
    observerGainKFDeriv K_o f xHat
      (carrierFreq E ω_c σHat • f xHat + f_o x + observerKappaTwoArg E K_o f β x xHat)
      (xHat - x) -
    (S - K_o * E).toEuclideanLin (observerGainK K_o f xHat (xHat - x)) -
    observerGainK K_o f xHat
      (((E.toEuclideanLin (observerGainK K_o f xHat (xHat - x))).ofLp 0) • (f xHat - f x))

private lemma inner_skewSymm_eq_zero {q : ℕ} {J : Matrix (Fin q) (Fin q) ℝ} (hJ : Jᵀ = -J)
    (v : EuclideanSpace ℝ (Fin q)) : ⟪v, J.toEuclideanLin v⟫ = 0 := by
  have h1 : v.ofLp ᵥ* Jᵀ = J *ᵥ v.ofLp := by rw [← mulVec_transpose Jᵀ, transpose_transpose]
  have hskew : v.ofLp ⬝ᵥ (J *ᵥ v.ofLp) = -(v.ofLp ⬝ᵥ (J *ᵥ v.ofLp)) := by
    conv_lhs => rw [dotProduct_comm, ← h1, ← dotProduct_mulVec, hJ, neg_mulVec, dotProduct_neg]
  rw [← toEuclideanCLM_apply, inner_toEuclideanCLM]; linarith

/-- For skew-symmetric linear carriers $f(v) = J v$ ($J^\top = -J$, $\forall v \neq 0,
J v \neq 0$), such as `planarSkewMatrix`, the literal two-argument observer
`IsFrequencyObserverTwoArg` also achieves the ISS observer gain bound
$\limsup_{t\to\infty}\|\hat\sigma(t) - \sigma(t)\| \le \gamma \limsup_{t\to\infty}\|\chi(t)\|$
because the uncancelled term $[f(\hat x) - f(x)] \hat\omega = \hat\omega J \tilde x$ is
orthogonal to $\tilde x$ in $\dot V_2$. -/
theorem exists_frequency_observer_twoArg_skewSymm {p m q : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ) (J : Matrix (Fin q) (Fin q) ℝ)
    (f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)) (hJ : Jᵀ = -J)
    (hf_ne : ∀ v : EuclideanSpace ℝ (Fin q), v ≠ 0 → J.toEuclideanLin v ≠ 0)
    {b_χ α_low α_high b_o γ : ℝ} (hb_χ : 0 ≤ b_χ) (hα_low : 0 < α_low)
    (hα_high : α_low ≤ α_high) (hb_o : 0 < b_o) (hγ : 0 < γ)
    {K_o : Matrix (Fin p) (Fin 1) ℝ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (hLyap : P * (S - K_o * E) + (S - K_o * E)ᵀ * P = -1)
    (hCond : ‖P * B‖ * Real.sqrt hP.spectralCond < γ / 8) :
    ∃ (μ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
          EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (κ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)),
      ∀ (σ : ℝ → EuclideanSpace ℝ (Fin p)) (χ : ℝ → EuclideanSpace ℝ (Fin m))
        (x : ℝ → EuclideanSpace ℝ (Fin q))
        (hat_σ : ℝ → EuclideanSpace ℝ (Fin p)) (hat_x : ℝ → EuclideanSpace ℝ (Fin q)),
        IsFMOscillator S B E ω_c (fun v ↦ J.toEuclideanLin v) f_o σ χ x →
        IsFrequencyObserverTwoArg S E ω_c (fun v ↦ J.toEuclideanLin v) f_o μ κ x hat_σ hat_x →
        (∀ t ∈ Ici (0 : ℝ), ‖χ t‖ ≤ b_χ) →
        (∀ t ∈ Ici (0 : ℝ), α_low ≤ ‖x t‖ ∧ ‖x t‖ ≤ α_high) → ‖hat_σ 0 - σ 0‖ ≤ b_o →
        Filter.limsup (fun t ↦ ‖hat_σ t - σ t‖) Filter.atTop ≤
          γ * Filter.limsup (fun t ↦ ‖χ t‖) Filter.atTop := by
  let f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) := fun v ↦ J.toEuclideanLin v
  have hf_diff : ContDiff ℝ 1 f := by
    rw [show f = (toEuclideanCLM (𝕜 := ℝ) J) from
      funext fun v ↦ (Matrix.toEuclideanCLM_apply J v).symm]
    exact (ContinuousLinearMap.contDiff _).of_le le_top
  obtain ⟨α, θ, b_x, b_K, _, _, hbx_pos, hbK_pos, hbx_le, hAnn₁, hAnn₂⟩ :=
    exists_observer_annulus_bounds hf_diff hf_ne hα_low hα_high E K_o P
  let β := observerBeta hP B α θ b_x b_K b_o b_χ
  refine ⟨observerMuTwoArg S E ω_c K_o f f_o β, observerKappaTwoArg E K_o f β,
    fun σ χ x hat_σ hat_x hOsc hObs hχ hx_ann hσ0 ↦ ?_⟩
  by_cases hp : Nonempty (Fin p)
  · rw [isFMOscillator_iff] at hOsc
    rw [isFrequencyObserverTwoArg_def, isFrequencyObserver_iff] at hObs
    rcases hOsc with ⟨hσ, hx⟩; rcases hObs with ⟨hx0, hhat_σ, hhat_x⟩
    have htilde0 : hat_x 0 - x 0 = 0 := sub_eq_zero.mpr hx0
    have htilde_raw : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ hat_x s - x s)
        (((E.toEuclideanLin (hat_σ t - σ t)).ofLp 0) • f (x t) +
          carrierFreq E ω_c (hat_σ t) • (f (hat_x t) - f (x t)) +
          observerKappaTwoArg E K_o f β (x t) (hat_x t)) (Ici 0) t := fun t ht ↦ by
      refine ((hhat_x t ht).sub (hx t ht)).congr_deriv ?_
      rw [← carrierFreq_sub E ω_c (hat_σ t) (σ t), sub_smul, smul_sub]; abel
    let ν := observerNu K_o f x σ hat_x hat_σ
    have hV₂d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ‖hat_x s - x s‖ ^ 2)
        ⟪hat_x t - x t, ((E.toEuclideanLin (ν t)).ofLp 0) • f (x t) - β • (hat_x t - x t)⟫
        (Ici 0) t := fun t ht ↦ by
      refine (hasDerivWithinAt_half_norm_sq_Ici (htilde_raw t ht)).congr_deriv ?_
      have hsplit : ((E.toEuclideanLin (hat_σ t - σ t)).ofLp 0) • f (x t) +
          carrierFreq E ω_c (hat_σ t) • (f (hat_x t) - f (x t)) +
          observerKappaTwoArg E K_o f β (x t) (hat_x t) =
          (((E.toEuclideanLin (ν t)).ofLp 0) • f (x t) - β • (hat_x t - x t)) +
            carrierFreq E ω_c (hat_σ t) • J.toEuclideanLin (hat_x t - x t) := by
        simp only [observerKappaTwoArg, ν, observerNu_apply, map_sub, PiLp.sub_apply, sub_smul,
          neg_smul, f]; abel
      rw [hsplit, inner_add_right, real_inner_smul_right, inner_skewSymm_eq_zero hJ, mul_zero,
        add_zero]
    have hνd : ∀ t ∈ Ici (0 : ℝ), f (hat_x t) ≠ 0 → HasDerivWithinAt ν
        ((S - K_o * E).toEuclideanLin (ν t) + observerGainK K_o f (hat_x t)
          (((E.toEuclideanLin (ν t)).ofLp 0) • (f (hat_x t) - f (x t))) - B.toEuclideanLin (χ t))
        (Ici 0) t := fun t ht hft ↦ by
      have hKtilde := ((hasFDerivAt_observerGainK K_o hf_diff hft).comp_hasDerivWithinAt t
        (hhat_x t ht)).clm_apply (htilde_raw t ht)
      have hσ_diff : HasDerivWithinAt (fun s ↦ hat_σ s - σ s) (S.toEuclideanLin (hat_σ t - σ t) +
          observerMuTwoArg S E ω_c K_o f f_o β (x t) (hat_x t) (hat_σ t) - B.toEuclideanLin (χ t))
          (Ici 0) t := by refine ((hhat_σ t ht).sub (hσ t ht)).congr_deriv ?_; rw [map_sub]; abel
      rw [show ν = fun s ↦ (hat_σ s - σ s) - observerGainK K_o f (hat_x s) (hat_x s - x s) from
        observerNu_def K_o f x σ hat_x hat_σ]
      refine (hσ_diff.sub hKtilde).congr_deriv ?_
      simp only [observerMuTwoArg, Function.comp_apply, map_add, map_sub, LinearMap.sub_apply,
        PiLp.sub_apply, smul_sub, sub_smul,
        observerGainK_apply_toEuclideanLin_smul_self K_o E hft]; abel
    exact (observer_global_from_derivs hP hLyap hb_o.le hb_χ hγ hbx_pos hbK_pos hbx_le
      ⟨hAnn₁, hAnn₂⟩ (observerBeta_gt_tube hP B α θ b_x b_K b_o b_χ)
      (observerBeta_gt_gain hP B α θ b_x b_K b_o b_χ)
      (observerBeta_ge_composite hP B α θ b_x b_K b_o b_χ) hCond htilde0 hσ0 hx_ann hχ
      (fun t ht ↦ (htilde_raw t ht).continuousWithinAt) hV₂d hνd).2.2.2.2
  · have : IsEmpty (Fin p) := not_nonempty_iff.mp hp
    exact limsup_sub_le_of_isEmpty hγ hχ

end Papers.arxiv_2108_06719
