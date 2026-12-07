module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Zhang,
   "An Adaptive Symplectic Proximal Point Algorithm: Faster Convergence and Improved Numerical
   Performance", arXiv:2610.02963, https://arxiv.org/abs/2610.02963.
   Original paper copyright (c) 2026 Yi Zhang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone

/-!
# Adaptive Symplectic Proximal Point Algorithm and Well-Definedness

Formalization of the Adaptive Symplectic Proximal Point Algorithm (ASPPA) for solving the monotone
inclusion problem $0 \in A(x^*)$ on a real Hilbert space $H$, together with its adaptive quadratic
step-size rule, loop-break semantics at $a_{k+1} = 0$, vector step identities, and well-definedness
under standard Lean axioms.

## Main declarations

All declarations below live in namespace `Papers.arxiv_2610_02963`:

- `asppaCoeffG1`, `asppaCoeffG2`, `asppaCoeffG3`, `asppaQuad`, `asppaNextPhi`: coefficients,
  quadratic function $f_{k+1}$, and larger-root update formula for the adaptive parameter
  $\varphi_{k+1}$.
- `asppaCoeffG1_pos`, `asppaQuad_eq_expanded`, `asppaQuad_eval_add_one`,
  `asppaQuad_asppaNextPhi_eq_zero`, `lt_asppaNextPhi_of_asppaQuad_neg`,
  `le_asppaNextPhi_of_asppaQuad_nonpos`: algebraic identities and root comparison properties for
  $f_{k+1}$.
- `asppaX`, `asppaZ`, `asppaPhi`, `asppaA`, `asppaHalted`, `asppaTildeX`, `asppaStepQuad`:
  iterate sequences $(x_k, z_k, \varphi_k, a_k)$, loop-break indicator, extrapolated point
  $\tilde{x}_{k+1}$, and per-step quadratic polynomial $f_{k+1}$ together with active, halted,
  and unconditional transition identities.
- `asppaA_mem_apply`, `asppaX_mem_zeroSet_of_halted_eq_true`,
  `asppaA_succ_ne_zero_of_notMem_zeroSet`, `asppaPhi_nonneg`,
  `asppaStepQuad_eval_add_one_lt_zero`, `asppaPhi_add_one_le_succ`,
  `asppaStepQuad_asppaPhi_succ_eq_zero`, `natCast_le_asppaPhi`, `asppaPhi_pos_of_pos`,
  `exists_ge_add_one_asppaStepQuad_eq_zero_of_asppaA_succ_ne_zero`,
  `exists_ge_add_one_asppaStepQuad_eq_zero`,
  `asppaStepQuad_asppaPhi_succ_eq_zero_of_notMem_zeroSet`: graph-inclusion invariant
  $a_k \in A(x_k)$, parameter growth $\varphi_{k+1} \ge \varphi_k + 1$, and well-definedness of
  the adaptive root update.

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2610.02963`):
- `\label{eq:main}`: monotone inclusion $x^* \in \mathrm{zero}(A)$, modeled via
  `MonotoneOperator.zeroSet` and `MonotoneOperator.IsMaximalMonotone`.
- `\label{al:sppa}`: `asppaCoeffG1`, `asppaCoeffG2`, `asppaCoeffG3`, `asppaQuad`, `asppaX`,
  `asppaZ`, `asppaPhi`, `asppaA`, `asppaHalted`, `asppaTildeX`, `asppaStepQuad`.
- `\label{lem:proper}` and Eq. (3.1): `asppaNextPhi`, `asppaQuad_eq_expanded`,
  `asppaQuad_eval_add_one`, `asppaStepQuad_eval_add_one_lt_zero`, `asppaPhi_add_one_le_succ`,
  `exists_ge_add_one_asppaStepQuad_eq_zero_of_asppaA_succ_ne_zero`,
  `exists_ge_add_one_asppaStepQuad_eq_zero`,
  `asppaStepQuad_asppaPhi_succ_eq_zero_of_notMem_zeroSet`.
- `\label{eq:xdiff}` and `\label{eq:zdiff}`: `asppaX_eq_of_halted_eq_false`, `asppaZ_succ_eq`,
  together with `asppaPhi_smul_asppaX_succ_sub` and `r_smul_asppaZ_sub_asppaX`.

## Formalization Notes

None.
-/

public section

open MonotoneOperator
open scoped InnerProductSpace

namespace Papers.arxiv_2610_02963

/-! ### Adaptive Quadratic Step-Size Polynomial and Root Formula -/

section CoeffG1

variable {H : Type*} [NormedAddCommGroup H]

/-- Leading quadratic coefficient $g_{k+1}^1 = \frac{(r+1)c+1}{2r^2} \|a_{k+1}\|^2$ in the
adaptive parameter equation of ASPPA. -/
@[expose] noncomputable def asppaCoeffG1 (r c : ℝ) (aNext : H) : ℝ :=
  ((r + 1) * c + 1) / (2 * r ^ 2) * ‖aNext‖ ^ 2

/-- Definitional unfolding of `asppaCoeffG1`. -/
theorem asppaCoeffG1_def (r c : ℝ) (aNext : H) :
    asppaCoeffG1 r c aNext = ((r + 1) * c + 1) / (2 * r ^ 2) * ‖aNext‖ ^ 2 := rfl

/-- When $r > 1$, $c > 0$, and $a_{\mathrm{next}} \ne 0$, the leading quadratic coefficient
`asppaCoeffG1 r c aNext` is strictly positive. -/
theorem asppaCoeffG1_pos {r c : ℝ} {aNext : H} (hr : 1 < r) (hc : 0 < c) (ha : aNext ≠ 0) :
    0 < asppaCoeffG1 r c aNext := by
  rw [asppaCoeffG1_def]
  have hnum : 0 < (r + 1) * c + 1 := by nlinarith
  have hden : 0 < 2 * r ^ 2 := by positivity
  exact mul_pos (div_pos hnum hden) (sq_pos_of_pos (norm_pos_iff.mpr ha))

end CoeffG1

section Quadratic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Linear coefficient $g_{k+1}^2$ in the adaptive parameter equation of ASPPA. -/
@[expose] noncomputable def asppaCoeffG2 (r c α φk : ℝ) (z xNext aNext : H) : ℝ :=
  (r * (1 - 2 * c * φk) + 2 * α * (r - 1 - c) * φk) / (2 * r ^ 2) * ‖aNext‖ ^ 2 +
    ⟪aNext, xNext - z⟫_ℝ

/-- Definitional unfolding of `asppaCoeffG2`. -/
theorem asppaCoeffG2_def (r c α φk : ℝ) (z xNext aNext : H) :
    asppaCoeffG2 r c α φk z xNext aNext =
      (r * (1 - 2 * c * φk) + 2 * α * (r - 1 - c) * φk) / (2 * r ^ 2) * ‖aNext‖ ^ 2 +
        ⟪aNext, xNext - z⟫_ℝ := rfl

/-- Constant coefficient $g_{k+1}^3$ in the adaptive parameter equation of ASPPA. -/
@[expose] noncomputable def asppaCoeffG3 (r c α φk : ℝ) (x z a xNext aNext : H) : ℝ :=
  ((r - 1) * φk ^ 2 * c - (φk + 2 * r) * (φk + r)) / (2 * r ^ 2) * ‖aNext‖ ^ 2 -
    (φk + 1) * ⟪aNext, xNext - z⟫_ℝ -
    φk * (φk + r) / r ^ 2 * ⟪aNext - a, xNext - x⟫_ℝ -
    φk * (φk + r) / (2 * r ^ 2) * ‖aNext - a‖ ^ 2 -
    α * (2 * (r - 1 - c) * φk ^ 2 - 2 * r ^ 2 + (r + 1) * (c + 1)) / (2 * r ^ 2) * ‖aNext‖ ^ 2

/-- Definitional unfolding of `asppaCoeffG3`. -/
theorem asppaCoeffG3_def (r c α φk : ℝ) (x z a xNext aNext : H) :
    asppaCoeffG3 r c α φk x z a xNext aNext =
      ((r - 1) * φk ^ 2 * c - (φk + 2 * r) * (φk + r)) / (2 * r ^ 2) * ‖aNext‖ ^ 2 -
        (φk + 1) * ⟪aNext, xNext - z⟫_ℝ -
        φk * (φk + r) / r ^ 2 * ⟪aNext - a, xNext - x⟫_ℝ -
        φk * (φk + r) / (2 * r ^ 2) * ‖aNext - a‖ ^ 2 -
        α * (2 * (r - 1 - c) * φk ^ 2 - 2 * r ^ 2 + (r + 1) * (c + 1)) / (2 * r ^ 2) *
          ‖aNext‖ ^ 2 := rfl

/-- Single-step quadratic function $f_{k+1}(\varphi) = g_{k+1}^1 \varphi^2 + g_{k+1}^2 \varphi +
g_{k+1}^3$ determining the adaptive parameter update in ASPPA. -/
@[expose] noncomputable def asppaQuad (r c α φk : ℝ) (x z a xNext aNext : H) (φ : ℝ) : ℝ :=
  asppaCoeffG1 r c aNext * φ ^ 2 +
    asppaCoeffG2 r c α φk z xNext aNext * φ +
    asppaCoeffG3 r c α φk x z a xNext aNext

/-- Definitional unfolding of `asppaQuad`. -/
theorem asppaQuad_def (r c α φk : ℝ) (x z a xNext aNext : H) (φ : ℝ) :
    asppaQuad r c α φk x z a xNext aNext φ =
      asppaCoeffG1 r c aNext * φ ^ 2 +
        asppaCoeffG2 r c α φk z xNext aNext * φ +
        asppaCoeffG3 r c α φk x z a xNext aNext := rfl

/-- Larger quadratic root $\frac{-g_{k+1}^2 + \sqrt{(g_{k+1}^2)^2 - 4 g_{k+1}^1 g_{k+1}^3}}
{2 g_{k+1}^1}$ used to update $\varphi_{k+1}$ when $a_{k+1} \ne 0$. -/
@[expose] noncomputable def asppaNextPhi (r c α φk : ℝ) (x z a xNext aNext : H) : ℝ :=
  (-asppaCoeffG2 r c α φk z xNext aNext +
      Real.sqrt (asppaCoeffG2 r c α φk z xNext aNext ^ 2 -
        4 * asppaCoeffG1 r c aNext * asppaCoeffG3 r c α φk x z a xNext aNext)) /
    (2 * asppaCoeffG1 r c aNext)

/-- Definitional unfolding of `asppaNextPhi`. -/
theorem asppaNextPhi_def (r c α φk : ℝ) (x z a xNext aNext : H) :
    asppaNextPhi r c α φk x z a xNext aNext =
      (-asppaCoeffG2 r c α φk z xNext aNext +
          Real.sqrt (asppaCoeffG2 r c α φk z xNext aNext ^ 2 -
            4 * asppaCoeffG1 r c aNext * asppaCoeffG3 r c α φk x z a xNext aNext)) /
        (2 * asppaCoeffG1 r c aNext) := rfl

/-- Expanded Lyapunov-difference representation of `asppaQuad` in terms of $\varphi - \varphi_k$. -/
theorem asppaQuad_eq_expanded (r c α φk : ℝ) (x z a xNext aNext : H) (φ : ℝ) :
    asppaQuad r c α φk x z a xNext aNext φ =
      (φ * (φ + r) / (2 * r ^ 2) + φ * (φ - φk) * c / r ^ 2 +
          (r - 1) * (φ - φk) ^ 2 * c / (2 * r ^ 2) -
          (φk + 2 * r) * (φk + r) / (2 * r ^ 2)) * ‖aNext‖ ^ 2 +
        (φ - φk - 1) * ⟪aNext, xNext - z⟫_ℝ -
        φk * (φk + r) / r ^ 2 * ⟪aNext - a, xNext - x⟫_ℝ -
        φk * (φk + r) / (2 * r ^ 2) * ‖aNext - a‖ ^ 2 +
        α * (2 * (r - 1 - c) * (φ - φk) * φk + 2 * r ^ 2 - (r + 1) * (c + 1)) /
          (2 * r ^ 2) * ‖aNext‖ ^ 2 := by
  rw [asppaQuad_def, asppaCoeffG1_def, asppaCoeffG2_def, asppaCoeffG3_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Evaluation of `asppaQuad` at $\varphi = \varphi_k + 1$, eliminating the mixed inner product
$\langle a_{\mathrm{next}}, x_{\mathrm{next}} - z \rangle$. -/
theorem asppaQuad_eval_add_one (r c α φk : ℝ) (x z a xNext aNext : H) :
    asppaQuad r c α φk x z a xNext aNext (φk + 1) =
      -((1 - α) * (2 * (r - 1 - c) * φk + 2 * r ^ 2 - (r + 1) * (c + 1)) / (2 * r ^ 2)) *
          ‖aNext‖ ^ 2 -
        φk * (φk + r) / (2 * r ^ 2) * ‖aNext - a‖ ^ 2 -
        φk * (φk + r) / r ^ 2 * ⟪aNext - a, xNext - x⟫_ℝ := by
  rw [asppaQuad_eq_expanded]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma four_mul_asppaCoeffG1_mul_asppaQuad (r c α φk : ℝ) (x z a xNext aNext : H)
    (φ : ℝ) :
    4 * asppaCoeffG1 r c aNext * asppaQuad r c α φk x z a xNext aNext φ =
      (2 * asppaCoeffG1 r c aNext * φ + asppaCoeffG2 r c α φk z xNext aNext) ^ 2 -
        (asppaCoeffG2 r c α φk z xNext aNext ^ 2 -
          4 * asppaCoeffG1 r c aNext * asppaCoeffG3 r c α φk x z a xNext aNext) := by
  rw [asppaQuad_def]
  ring

private lemma two_mul_asppaCoeffG1_mul_asppaNextPhi_add {r c : ℝ} (α φk : ℝ)
    (x z a xNext : H) {aNext : H} (hr : 1 < r) (hc : 0 < c) (ha : aNext ≠ 0) :
    2 * asppaCoeffG1 r c aNext * asppaNextPhi r c α φk x z a xNext aNext +
        asppaCoeffG2 r c α φk z xNext aNext =
      Real.sqrt (asppaCoeffG2 r c α φk z xNext aNext ^ 2 -
        4 * asppaCoeffG1 r c aNext * asppaCoeffG3 r c α φk x z a xNext aNext) := by
  have hg1 : 2 * asppaCoeffG1 r c aNext ≠ 0 :=
    (mul_pos zero_lt_two (asppaCoeffG1_pos hr hc ha)).ne'
  rw [asppaNextPhi_def, mul_div_cancel₀ _ hg1]
  ring

/-- If $r > 1$, $c > 0$, $a_{\mathrm{next}} \ne 0$, and `asppaQuad` takes a strictly negative value
at some point $\varphi_0$, then `asppaNextPhi` is an exact root of `asppaQuad`. -/
theorem asppaQuad_asppaNextPhi_eq_zero {r c α φk φ₀ : ℝ} {x z a xNext aNext : H}
    (hr : 1 < r) (hc : 0 < c) (ha : aNext ≠ 0)
    (hφ₀ : asppaQuad r c α φk x z a xNext aNext φ₀ < 0) :
    asppaQuad r c α φk x z a xNext aNext (asppaNextPhi r c α φk x z a xNext aNext) = 0 := by
  have hg1 : 0 < asppaCoeffG1 r c aNext := asppaCoeffG1_pos hr hc ha
  have hid0 := four_mul_asppaCoeffG1_mul_asppaQuad r c α φk x z a xNext aNext φ₀
  have hdisc : 0 ≤ asppaCoeffG2 r c α φk z xNext aNext ^ 2 -
      4 * asppaCoeffG1 r c aNext * asppaCoeffG3 r c α φk x z a xNext aNext := by
    nlinarith [sq_nonneg (2 * asppaCoeffG1 r c aNext * φ₀ + asppaCoeffG2 r c α φk z xNext aNext)]
  have hid := four_mul_asppaCoeffG1_mul_asppaQuad r c α φk x z a xNext aNext
    (asppaNextPhi r c α φk x z a xNext aNext)
  rw [two_mul_asppaCoeffG1_mul_asppaNextPhi_add α φk x z a xNext hr hc ha,
    Real.sq_sqrt hdisc, sub_self] at hid
  nlinarith

/-- If $r > 1$, $c > 0$, $a_{\mathrm{next}} \ne 0$, and `asppaQuad` is strictly negative at
$\varphi_0$, then $\varphi_0$ is strictly smaller than the larger root `asppaNextPhi`. -/
theorem lt_asppaNextPhi_of_asppaQuad_neg {r c α φk φ₀ : ℝ} {x z a xNext aNext : H}
    (hr : 1 < r) (hc : 0 < c) (ha : aNext ≠ 0)
    (hφ₀ : asppaQuad r c α φk x z a xNext aNext φ₀ < 0) :
    φ₀ < asppaNextPhi r c α φk x z a xNext aNext := by
  have hg1 : 0 < asppaCoeffG1 r c aNext := asppaCoeffG1_pos hr hc ha
  have hid0 := four_mul_asppaCoeffG1_mul_asppaQuad r c α φk x z a xNext aNext φ₀
  have heq := two_mul_asppaCoeffG1_mul_asppaNextPhi_add α φk x z a xNext hr hc ha
  set Δ : ℝ := asppaCoeffG2 r c α φk z xNext aNext ^ 2 -
    4 * asppaCoeffG1 r c aNext * asppaCoeffG3 r c α φk x z a xNext aNext
  have hdisc : 0 ≤ Δ := by
    nlinarith [sq_nonneg (2 * asppaCoeffG1 r c aNext * φ₀ + asppaCoeffG2 r c α φk z xNext aNext)]
  have hsq : (2 * asppaCoeffG1 r c aNext * φ₀ + asppaCoeffG2 r c α φk z xNext aNext) ^ 2 <
      Real.sqrt Δ ^ 2 := by
    rw [Real.sq_sqrt hdisc]
    nlinarith
  have hlt : 2 * asppaCoeffG1 r c aNext * φ₀ + asppaCoeffG2 r c α φk z xNext aNext <
      Real.sqrt Δ := by
    nlinarith [Real.sqrt_nonneg Δ]
  have hmul : 2 * asppaCoeffG1 r c aNext * φ₀ <
      2 * asppaCoeffG1 r c aNext * asppaNextPhi r c α φk x z a xNext aNext := by
    linarith
  exact lt_of_mul_lt_mul_left hmul (mul_pos zero_lt_two hg1).le

/-- Comparison principle for the larger root `asppaNextPhi`: if $r > 1$, $c > 0$,
$a_{\mathrm{next}} \ne 0$, and `asppaQuad` is nonpositive at $\varphi_1$, then
$\varphi_1 \le \text{asppaNextPhi}$. -/
theorem le_asppaNextPhi_of_asppaQuad_nonpos {r c α φk φ₁ : ℝ} {x z a xNext aNext : H}
    (hr : 1 < r) (hc : 0 < c) (ha : aNext ≠ 0)
    (hφ₁ : asppaQuad r c α φk x z a xNext aNext φ₁ ≤ 0) :
    φ₁ ≤ asppaNextPhi r c α φk x z a xNext aNext := by
  have hg1 : 0 < asppaCoeffG1 r c aNext := asppaCoeffG1_pos hr hc ha
  have hid1 := four_mul_asppaCoeffG1_mul_asppaQuad r c α φk x z a xNext aNext φ₁
  have heq := two_mul_asppaCoeffG1_mul_asppaNextPhi_add α φk x z a xNext hr hc ha
  set Δ : ℝ := asppaCoeffG2 r c α φk z xNext aNext ^ 2 -
    4 * asppaCoeffG1 r c aNext * asppaCoeffG3 r c α φk x z a xNext aNext
  have hdisc : 0 ≤ Δ := by
    nlinarith [sq_nonneg (2 * asppaCoeffG1 r c aNext * φ₁ + asppaCoeffG2 r c α φk z xNext aNext)]
  have hsq : (2 * asppaCoeffG1 r c aNext * φ₁ + asppaCoeffG2 r c α φk z xNext aNext) ^ 2 ≤
      Real.sqrt Δ ^ 2 := by
    rw [Real.sq_sqrt hdisc]
    nlinarith
  have hle : 2 * asppaCoeffG1 r c aNext * φ₁ + asppaCoeffG2 r c α φk z xNext aNext ≤
      Real.sqrt Δ := by
    nlinarith [Real.sqrt_nonneg Δ]
  have hmul : 2 * asppaCoeffG1 r c aNext * φ₁ ≤
      2 * asppaCoeffG1 r c aNext * asppaNextPhi r c α φk x z a xNext aNext := by
    linarith
  exact le_of_mul_le_mul_left hmul (mul_pos zero_lt_two hg1)

end Quadratic

/-! ### ASPPA Iteration and Loop-Break Transition API -/

section Iteration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def asppaStep (A : H → Set H) (r c α : ℝ)
    (s : H × H × ℝ × H × Bool) : H × H × ℝ × H × Bool := by
  classical
  exact
    if s.2.2.2.2 then
      (s.1, s.2.1, 2 * s.2.2.1 + 1, 0, true)
    else
      let tildeX : H := (s.2.2.1 / (s.2.2.1 + r)) • s.1 + (r / (s.2.2.1 + r)) • s.2.1
      let xNext : H := resolvent A 1 tildeX
      let aNext : H := tildeX - xNext
      if aNext = 0 then
        (xNext, s.2.1, 2 * s.2.2.1 + 1, 0, true)
      else
        let φNext : ℝ := asppaNextPhi r c α s.2.2.1 s.1 s.2.1 s.2.2.2.1 xNext aNext
        let zNext : H := s.2.1 - (c * (φNext - s.2.2.1) / r) • aNext
        (xNext, zNext, φNext, aNext, false)

private noncomputable def asppaIter (A : H → Set H) (r c α : ℝ) (x₀ : H) :
    ℕ → H × H × ℝ × H × Bool
  | 0 => (x₀, x₀, 0, 0, false)
  | k + 1 => asppaStep A r c α (asppaIter A r c α x₀ k)

/-- Primary iterate sequence $x_k$ generated by the Adaptive Symplectic Proximal Point Algorithm
starting from $x_0$, freezing at $x_{k+1}$ once the loop breaks at $a_{k+1} = 0$. -/
noncomputable def asppaX (A : H → Set H) (r c α : ℝ) (x₀ : H) (k : ℕ) : H :=
  (asppaIter A r c α x₀ k).1

/-- Auxiliary sequence $z_k$ generated by ASPPA starting from $z_0 = x_0$. -/
noncomputable def asppaZ (A : H → Set H) (r c α : ℝ) (x₀ : H) (k : ℕ) : H :=
  (asppaIter A r c α x₀ k).2.1

/-- Adaptive acceleration parameter sequence $\varphi_k$ generated by ASPPA starting from
$\varphi_0 = 0$. -/
noncomputable def asppaPhi (A : H → Set H) (r c α : ℝ) (x₀ : H) (k : ℕ) : ℝ :=
  (asppaIter A r c α x₀ k).2.2.1

/-- Yosida-like residual sequence $a_k$ generated by ASPPA starting from $a_0 = 0$, with
$a_{k+1} = \tilde{x}_{k+1} - x_{k+1}$ during active steps and $a_m = 0$ after loop termination. -/
noncomputable def asppaA (A : H → Set H) (r c α : ℝ) (x₀ : H) (k : ℕ) : H :=
  (asppaIter A r c α x₀ k).2.2.2.1

/-- Loop-break indicator of ASPPA at step $k$: `false` initially and while $a_j \ne 0$ for all
$1 \le j \le k$, becoming `true` permanently once $a_{k+1} = 0$ triggers loop termination. -/
noncomputable def asppaHalted (A : H → Set H) (r c α : ℝ) (x₀ : H) (k : ℕ) : Bool :=
  (asppaIter A r c α x₀ k).2.2.2.2

/-- Extrapolated proximal input $\tilde{x}_{k+1} = \frac{\varphi_k}{\varphi_k + r} x_k +
\frac{r}{\varphi_k + r} z_k$ at step $k$ of ASPPA. -/
@[expose] noncomputable def asppaTildeX (A : H → Set H) (r c α : ℝ) (x₀ : H) (k : ℕ) : H :=
  (asppaPhi A r c α x₀ k / (asppaPhi A r c α x₀ k + r)) • asppaX A r c α x₀ k +
    (r / (asppaPhi A r c α x₀ k + r)) • asppaZ A r c α x₀ k

/-- Definitional unfolding of `asppaTildeX`. -/
theorem asppaTildeX_def (A : H → Set H) (r c α : ℝ) (x₀ : H) (k : ℕ) :
    asppaTildeX A r c α x₀ k =
      (asppaPhi A r c α x₀ k / (asppaPhi A r c α x₀ k + r)) • asppaX A r c α x₀ k +
        (r / (asppaPhi A r c α x₀ k + r)) • asppaZ A r c α x₀ k := rfl

/-- Step-$(k+1)$ quadratic function $f_{k+1}(\varphi)$ instantiated along the ASPPA trajectory at
iteration $k$. -/
@[expose] noncomputable def asppaStepQuad (A : H → Set H) (r c α : ℝ) (x₀ : H) (k : ℕ)
    (φ : ℝ) : ℝ :=
  asppaQuad r c α (asppaPhi A r c α x₀ k) (asppaX A r c α x₀ k) (asppaZ A r c α x₀ k)
    (asppaA A r c α x₀ k) (asppaX A r c α x₀ (k + 1)) (asppaA A r c α x₀ (k + 1)) φ

/-- Definitional unfolding of `asppaStepQuad`. -/
theorem asppaStepQuad_def (A : H → Set H) (r c α : ℝ) (x₀ : H) (k : ℕ) (φ : ℝ) :
    asppaStepQuad A r c α x₀ k φ =
      asppaQuad r c α (asppaPhi A r c α x₀ k) (asppaX A r c α x₀ k) (asppaZ A r c α x₀ k)
        (asppaA A r c α x₀ k) (asppaX A r c α x₀ (k + 1)) (asppaA A r c α x₀ (k + 1)) φ := rfl

/-- Initial value $x_0$ of `asppaX` at $k = 0$. -/
@[simp, grind =]
theorem asppaX_zero (A : H → Set H) (r c α : ℝ) (x₀ : H) :
    asppaX A r c α x₀ 0 = x₀ := by
  unfold asppaX asppaIter
  rfl

/-- Initial value $z_0 = x_0$ of `asppaZ` at $k = 0$. -/
@[simp, grind =]
theorem asppaZ_zero (A : H → Set H) (r c α : ℝ) (x₀ : H) :
    asppaZ A r c α x₀ 0 = x₀ := by
  unfold asppaZ asppaIter
  rfl

/-- Initial value $\varphi_0 = 0$ of `asppaPhi` at $k = 0$. -/
@[simp, grind =]
theorem asppaPhi_zero (A : H → Set H) (r c α : ℝ) (x₀ : H) :
    asppaPhi A r c α x₀ 0 = 0 := by
  unfold asppaPhi asppaIter
  rfl

/-- Initial value $a_0 = 0$ of `asppaA` at $k = 0$. -/
@[simp, grind =]
theorem asppaA_zero (A : H → Set H) (r c α : ℝ) (x₀ : H) :
    asppaA A r c α x₀ 0 = 0 := by
  unfold asppaA asppaIter
  rfl

/-- Initial value `false` of `asppaHalted` at $k = 0$. -/
@[simp, grind =]
theorem asppaHalted_zero (A : H → Set H) (r c α : ℝ) (x₀ : H) :
    asppaHalted A r c α x₀ 0 = false := by
  unfold asppaHalted asppaIter
  rfl

private lemma asppaIter_succ_of_halted_eq_true {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (h : asppaHalted A r c α x₀ k = true) :
    asppaIter A r c α x₀ (k + 1) =
      (asppaX A r c α x₀ k, asppaZ A r c α x₀ k, 2 * asppaPhi A r c α x₀ k + 1, 0, true) := by
  have hh : (asppaIter A r c α x₀ k).2.2.2.2 = true := h
  change asppaStep A r c α (asppaIter A r c α x₀ k) = _
  unfold asppaStep
  simp only [hh, ↓reduceIte]
  rfl

private lemma asppaIter_succ_of_halted_eq_false {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (h : asppaHalted A r c α x₀ k = false) :
    asppaIter A r c α x₀ (k + 1) =
      (let tildeX : H := asppaTildeX A r c α x₀ k
       let xNext : H := resolvent A 1 tildeX
       let aNext : H := tildeX - xNext
       by
         classical
         exact if aNext = 0 then
           (xNext, asppaZ A r c α x₀ k, 2 * asppaPhi A r c α x₀ k + 1, 0, true)
         else
           let φNext : ℝ := asppaNextPhi r c α (asppaPhi A r c α x₀ k) (asppaX A r c α x₀ k)
             (asppaZ A r c α x₀ k) (asppaA A r c α x₀ k) xNext aNext
           (xNext, asppaZ A r c α x₀ k - (c * (φNext - asppaPhi A r c α x₀ k) / r) • aNext,
             φNext, aNext, false)) := by
  have hh : (asppaIter A r c α x₀ k).2.2.2.2 = false := h
  change asppaStep A r c α (asppaIter A r c α x₀ k) = _
  unfold asppaStep
  simp only [hh, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- If ASPPA has already halted at step $k$, then $x_{k+1} = x_k$. -/
theorem asppaX_succ_of_halted_eq_true {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (h : asppaHalted A r c α x₀ k = true) :
    asppaX A r c α x₀ (k + 1) = asppaX A r c α x₀ k := by
  change (asppaIter A r c α x₀ (k + 1)).1 = asppaX A r c α x₀ k
  rw [asppaIter_succ_of_halted_eq_true h]

/-- If ASPPA has already halted at step $k$, then $z_{k+1} = z_k$. -/
theorem asppaZ_succ_of_halted_eq_true {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (h : asppaHalted A r c α x₀ k = true) :
    asppaZ A r c α x₀ (k + 1) = asppaZ A r c α x₀ k := by
  change (asppaIter A r c α x₀ (k + 1)).2.1 = asppaZ A r c α x₀ k
  rw [asppaIter_succ_of_halted_eq_true h]

/-- If ASPPA has already halted at step $k$, then $\varphi_{k+1} = 2 \varphi_k + 1$. -/
theorem asppaPhi_succ_of_halted_eq_true {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (h : asppaHalted A r c α x₀ k = true) :
    asppaPhi A r c α x₀ (k + 1) = 2 * asppaPhi A r c α x₀ k + 1 := by
  change (asppaIter A r c α x₀ (k + 1)).2.2.1 = 2 * asppaPhi A r c α x₀ k + 1
  rw [asppaIter_succ_of_halted_eq_true h]

/-- If ASPPA has already halted at step $k$, then $a_{k+1} = 0$. -/
theorem asppaA_succ_of_halted_eq_true {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (h : asppaHalted A r c α x₀ k = true) :
    asppaA A r c α x₀ (k + 1) = 0 := by
  change (asppaIter A r c α x₀ (k + 1)).2.2.2.1 = 0
  rw [asppaIter_succ_of_halted_eq_true h]

/-- Once ASPPA has halted at step $k$, it remains halted at step $k + 1$. -/
theorem asppaHalted_succ_of_halted_eq_true {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (h : asppaHalted A r c α x₀ k = true) :
    asppaHalted A r c α x₀ (k + 1) = true := by
  change (asppaIter A r c α x₀ (k + 1)).2.2.2.2 = true
  rw [asppaIter_succ_of_halted_eq_true h]

/-- On an active step (`asppaHalted A r c α x₀ k = false`), $x_{k+1} = J_A(\tilde{x}_{k+1})$. -/
theorem asppaX_succ_of_halted_eq_false {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (h : asppaHalted A r c α x₀ k = false) :
    asppaX A r c α x₀ (k + 1) = resolvent A 1 (asppaTildeX A r c α x₀ k) := by
  classical
  have hiter : asppaX A r c α x₀ (k + 1) = _ :=
    congrArg Prod.fst (asppaIter_succ_of_halted_eq_false h)
  dsimp only at hiter
  by_cases ha : asppaTildeX A r c α x₀ k - resolvent A 1 (asppaTildeX A r c α x₀ k) = 0 <;>
    simpa [ha] using hiter

/-- On an active step (`asppaHalted A r c α x₀ k = false`),
$a_{k+1} = \tilde{x}_{k+1} - x_{k+1}$. -/
theorem asppaA_succ_of_halted_eq_false {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (h : asppaHalted A r c α x₀ k = false) :
    asppaA A r c α x₀ (k + 1) = asppaTildeX A r c α x₀ k - asppaX A r c α x₀ (k + 1) := by
  classical
  rw [asppaX_succ_of_halted_eq_false h]
  have hiter : asppaA A r c α x₀ (k + 1) = _ :=
    congrArg (fun p ↦ p.2.2.2.1) (asppaIter_succ_of_halted_eq_false h)
  dsimp only at hiter
  by_cases ha : asppaTildeX A r c α x₀ k - resolvent A 1 (asppaTildeX A r c α x₀ k) = 0
  · rw [ha]
    simpa [ha] using hiter
  · simpa [ha] using hiter

/-- At step $k + 1$, the loop-break flag is `true` if and only if $a_{k+1} = 0$. -/
theorem asppaHalted_succ_eq_true_iff {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ} :
    asppaHalted A r c α x₀ (k + 1) = true ↔ asppaA A r c α x₀ (k + 1) = 0 := by
  classical
  cases h : asppaHalted A r c α x₀ k
  · have hh : asppaHalted A r c α x₀ (k + 1) = _ :=
      congrArg (fun p ↦ p.2.2.2.2) (asppaIter_succ_of_halted_eq_false h)
    have ha : asppaA A r c α x₀ (k + 1) = _ :=
      congrArg (fun p ↦ p.2.2.2.1) (asppaIter_succ_of_halted_eq_false h)
    dsimp only at hh ha
    by_cases hzero : asppaTildeX A r c α x₀ k - resolvent A 1 (asppaTildeX A r c α x₀ k) = 0
    · simp only [hzero, ↓reduceIte] at hh ha
      exact ⟨fun _ ↦ ha, fun _ ↦ hh⟩
    · simp only [hzero, ↓reduceIte] at hh ha
      rw [ha]
      exact ⟨fun htrue ↦ False.elim (Bool.false_ne_true (hh.symm.trans htrue)),
        fun h0 ↦ False.elim (hzero h0)⟩
  · exact ⟨fun _ ↦ asppaA_succ_of_halted_eq_true h,
      fun _ ↦ asppaHalted_succ_of_halted_eq_true h⟩

/-- At step $k + 1$, the loop-break flag is `false` if and only if $a_{k+1} \ne 0$. -/
theorem asppaHalted_succ_eq_false_iff {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ} :
    asppaHalted A r c α x₀ (k + 1) = false ↔ asppaA A r c α x₀ (k + 1) ≠ 0 := by
  rw [← Bool.not_eq_true, asppaHalted_succ_eq_true_iff]

/-- Whenever $a_{k+1} \ne 0$, step $k$ was active (`asppaHalted A r c α x₀ k = false`). -/
theorem asppaHalted_eq_false_of_asppaA_succ_ne_zero {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (ha : asppaA A r c α x₀ (k + 1) ≠ 0) :
    asppaHalted A r c α x₀ k = false := by
  cases h : asppaHalted A r c α x₀ k
  · rfl
  · exact False.elim (ha (asppaA_succ_of_halted_eq_true h))

/-- Whenever $a_{k+1} \ne 0$, the parameter $\varphi_{k+1}$ is updated by the larger root
`asppaNextPhi`. -/
theorem asppaPhi_succ_of_asppaA_succ_ne_zero {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (ha : asppaA A r c α x₀ (k + 1) ≠ 0) :
    asppaPhi A r c α x₀ (k + 1) =
      asppaNextPhi r c α (asppaPhi A r c α x₀ k) (asppaX A r c α x₀ k) (asppaZ A r c α x₀ k)
        (asppaA A r c α x₀ k) (asppaX A r c α x₀ (k + 1)) (asppaA A r c α x₀ (k + 1)) := by
  classical
  have hfalse : asppaHalted A r c α x₀ k = false :=
    asppaHalted_eq_false_of_asppaA_succ_ne_zero ha
  have hx := asppaX_succ_of_halted_eq_false hfalse
  have ha_eq := asppaA_succ_of_halted_eq_false hfalse
  have hne : asppaTildeX A r c α x₀ k - resolvent A 1 (asppaTildeX A r c α x₀ k) ≠ 0 := by
    rwa [← hx, ← ha_eq]
  have hphi : asppaPhi A r c α x₀ (k + 1) = _ :=
    congrArg (fun p ↦ p.2.2.1) (asppaIter_succ_of_halted_eq_false hfalse)
  dsimp only at hphi
  simp only [hne, ↓reduceIte] at hphi
  rw [hphi, ← hx, ← ha_eq]

/-- Whenever $a_{k+1} = 0$, the parameter sequence updates via $\varphi_{k+1} = 2 \varphi_k + 1$. -/
theorem asppaPhi_succ_of_asppaA_succ_eq_zero {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (ha : asppaA A r c α x₀ (k + 1) = 0) :
    asppaPhi A r c α x₀ (k + 1) = 2 * asppaPhi A r c α x₀ k + 1 := by
  classical
  cases h : asppaHalted A r c α x₀ k
  · have hx := asppaX_succ_of_halted_eq_false h
    have ha_eq := asppaA_succ_of_halted_eq_false h
    have hzero : asppaTildeX A r c α x₀ k - resolvent A 1 (asppaTildeX A r c α x₀ k) = 0 := by
      rwa [← hx, ← ha_eq]
    have hphi : asppaPhi A r c α x₀ (k + 1) = _ :=
      congrArg (fun p ↦ p.2.2.1) (asppaIter_succ_of_halted_eq_false h)
    dsimp only at hphi
    simpa [hzero] using hphi
  · exact asppaPhi_succ_of_halted_eq_true h

/-- Unconditional update law $z_{k+1} = z_k - \frac{c(\varphi_{k+1} - \varphi_k)}{r} a_{k+1}$,
valid at every iteration $k \in \mathbb{N}$ across both active and halted steps. -/
theorem asppaZ_succ_eq (A : H → Set H) (r c α : ℝ) (x₀ : H) (k : ℕ) :
    asppaZ A r c α x₀ (k + 1) =
      asppaZ A r c α x₀ k -
        (c * (asppaPhi A r c α x₀ (k + 1) - asppaPhi A r c α x₀ k) / r) •
          asppaA A r c α x₀ (k + 1) := by
  classical
  by_cases ha : asppaA A r c α x₀ (k + 1) = 0
  · rw [ha, smul_zero, sub_zero]
    cases h : asppaHalted A r c α x₀ k
    · have hx := asppaX_succ_of_halted_eq_false h
      have ha_eq := asppaA_succ_of_halted_eq_false h
      have hzero : asppaTildeX A r c α x₀ k - resolvent A 1 (asppaTildeX A r c α x₀ k) = 0 := by
        rwa [← hx, ← ha_eq]
      have hz : asppaZ A r c α x₀ (k + 1) = _ :=
        congrArg (fun p ↦ p.2.1) (asppaIter_succ_of_halted_eq_false h)
      dsimp only at hz
      simpa [hzero] using hz
    · exact asppaZ_succ_of_halted_eq_true h
  · have hfalse := asppaHalted_eq_false_of_asppaA_succ_ne_zero ha
    have hx := asppaX_succ_of_halted_eq_false hfalse
    have ha_eq := asppaA_succ_of_halted_eq_false hfalse
    have hne : asppaTildeX A r c α x₀ k - resolvent A 1 (asppaTildeX A r c α x₀ k) ≠ 0 := by
      rwa [← hx, ← ha_eq]
    have hz : asppaZ A r c α x₀ (k + 1) = _ :=
      congrArg (fun p ↦ p.2.1) (asppaIter_succ_of_halted_eq_false hfalse)
    dsimp only at hz
    simp only [hne, ↓reduceIte] at hz
    rw [hz, asppaPhi_succ_of_asppaA_succ_ne_zero ha, ← hx, ← ha_eq]

/-- If ASPPA is halted at step $k$, then $a_k = 0$. -/
theorem asppaA_eq_zero_of_halted_eq_true {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (h : asppaHalted A r c α x₀ k = true) :
    asppaA A r c α x₀ k = 0 := by
  cases k with
  | zero => exact False.elim (Bool.false_ne_true ((asppaHalted_zero A r c α x₀).symm.trans h))
  | succ n => exact asppaHalted_succ_eq_true_iff.mp h

/-- Monotonicity of the halted state: if ASPPA is halted at step $k$, it remains halted at every
step $m \ge k$. -/
theorem asppaHalted_eq_true_of_halted_eq_true_of_le {A : H → Set H} {r c α : ℝ} {x₀ : H}
    {k m : ℕ} (h : asppaHalted A r c α x₀ k = true) (hkm : k ≤ m) :
    asppaHalted A r c α x₀ m = true := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact asppaHalted_succ_of_halted_eq_true ih

/-- Once ASPPA is halted at step $k$, the iterate $x_m$ equals $x_k$ for all $m \ge k$. -/
theorem asppaX_eq_of_halted_eq_true_of_le {A : H → Set H} {r c α : ℝ} {x₀ : H} {k m : ℕ}
    (h : asppaHalted A r c α x₀ k = true) (hkm : k ≤ m) :
    asppaX A r c α x₀ m = asppaX A r c α x₀ k := by
  induction hkm with
  | refl => rfl
  | @step n hkn ih =>
    rw [asppaX_succ_of_halted_eq_true (asppaHalted_eq_true_of_halted_eq_true_of_le h hkn), ih]

/-- Once ASPPA is halted at step $k$, the auxiliary iterate $z_m$ equals $z_k$ for all $m \ge k$. -/
theorem asppaZ_eq_of_halted_eq_true_of_le {A : H → Set H} {r c α : ℝ} {x₀ : H} {k m : ℕ}
    (h : asppaHalted A r c α x₀ k = true) (hkm : k ≤ m) :
    asppaZ A r c α x₀ m = asppaZ A r c α x₀ k := by
  induction hkm with
  | refl => rfl
  | @step n hkn ih =>
    rw [asppaZ_succ_of_halted_eq_true (asppaHalted_eq_true_of_halted_eq_true_of_le h hkn), ih]

/-- Once ASPPA is halted at step $k$, the residual $a_m$ vanishes for all $m \ge k$. -/
theorem asppaA_eq_zero_of_halted_eq_true_of_le {A : H → Set H} {r c α : ℝ} {x₀ : H} {k m : ℕ}
    (h : asppaHalted A r c α x₀ k = true) (hkm : k ≤ m) :
    asppaA A r c α x₀ m = 0 :=
  asppaA_eq_zero_of_halted_eq_true (asppaHalted_eq_true_of_halted_eq_true_of_le h hkm)

private lemma add_smul_asppaA_succ_add_asppaX_succ {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (h : asppaHalted A r c α x₀ k = false) (hφr : asppaPhi A r c α x₀ k + r ≠ 0) :
    (asppaPhi A r c α x₀ k + r) • (asppaA A r c α x₀ (k + 1) + asppaX A r c α x₀ (k + 1)) =
      asppaPhi A r c α x₀ k • asppaX A r c α x₀ k + r • asppaZ A r c α x₀ k := by
  rw [asppaA_succ_of_halted_eq_false h, sub_add_cancel, asppaTildeX_def, smul_add, smul_smul,
    smul_smul, mul_div_cancel₀ _ hφr, mul_div_cancel₀ _ hφr]

/-- Active-step vector identity $\varphi_k (x_{k+1} - x_k) = r (z_k - x_{k+1}) -
(\varphi_k + r) a_{k+1}$ when $\varphi_k + r \ne 0$. -/
theorem asppaPhi_smul_asppaX_succ_sub {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (h : asppaHalted A r c α x₀ k = false) (hφr : asppaPhi A r c α x₀ k + r ≠ 0) :
    asppaPhi A r c α x₀ k • (asppaX A r c α x₀ (k + 1) - asppaX A r c α x₀ k) =
      r • (asppaZ A r c α x₀ k - asppaX A r c α x₀ (k + 1)) -
        (asppaPhi A r c α x₀ k + r) • asppaA A r c α x₀ (k + 1) := by
  have hsum := add_smul_asppaA_succ_add_asppaX_succ h hφr
  rw [smul_add, add_smul (asppaPhi A r c α x₀ k) r (asppaX A r c α x₀ (k + 1))] at hsum
  rw [smul_sub, smul_sub]
  calc
    asppaPhi A r c α x₀ k • asppaX A r c α x₀ (k + 1) -
        asppaPhi A r c α x₀ k • asppaX A r c α x₀ k =
      (asppaPhi A r c α x₀ k • asppaX A r c α x₀ k + r • asppaZ A r c α x₀ k) -
        ((asppaPhi A r c α x₀ k + r) • asppaA A r c α x₀ (k + 1) +
          r • asppaX A r c α x₀ (k + 1)) -
        asppaPhi A r c α x₀ k • asppaX A r c α x₀ k := by
          rw [← hsum]; abel
    _ = r • asppaZ A r c α x₀ k - r • asppaX A r c α x₀ (k + 1) -
          (asppaPhi A r c α x₀ k + r) • asppaA A r c α x₀ (k + 1) := by abel

/-- Active-step vector identity $r (z_k - x_k) = (\varphi_k + r) (a_{k+1} + x_{k+1} - x_k)$ when
$\varphi_k + r \ne 0$. -/
theorem r_smul_asppaZ_sub_asppaX {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (h : asppaHalted A r c α x₀ k = false) (hφr : asppaPhi A r c α x₀ k + r ≠ 0) :
    r • (asppaZ A r c α x₀ k - asppaX A r c α x₀ k) =
      (asppaPhi A r c α x₀ k + r) •
        (asppaA A r c α x₀ (k + 1) + asppaX A r c α x₀ (k + 1) - asppaX A r c α x₀ k) := by
  have hsum := add_smul_asppaA_succ_add_asppaX_succ h hφr
  rw [smul_sub, smul_sub, hsum, add_smul]
  abel

/-- Active-step representation $x_k = \frac{\varphi_k + r}{\varphi_k} x_{k+1} -
\frac{r}{\varphi_k} z_k + \frac{\varphi_k + r}{\varphi_k} a_{k+1}$ when $\varphi_k \ne 0$ and
$\varphi_k + r \ne 0$. -/
theorem asppaX_eq_of_halted_eq_false {A : H → Set H} {r c α : ℝ} {x₀ : H} {k : ℕ}
    (h : asppaHalted A r c α x₀ k = false) (hφ : asppaPhi A r c α x₀ k ≠ 0)
    (hφr : asppaPhi A r c α x₀ k + r ≠ 0) :
    asppaX A r c α x₀ k =
      ((asppaPhi A r c α x₀ k + r) / asppaPhi A r c α x₀ k) • asppaX A r c α x₀ (k + 1) -
        (r / asppaPhi A r c α x₀ k) • asppaZ A r c α x₀ k +
        ((asppaPhi A r c α x₀ k + r) / asppaPhi A r c α x₀ k) • asppaA A r c α x₀ (k + 1) := by
  have hsum := add_smul_asppaA_succ_add_asppaX_succ h hφr
  have hxk : asppaPhi A r c α x₀ k • asppaX A r c α x₀ k =
      (asppaPhi A r c α x₀ k + r) • asppaX A r c α x₀ (k + 1) -
        r • asppaZ A r c α x₀ k +
        (asppaPhi A r c α x₀ k + r) • asppaA A r c α x₀ (k + 1) := by
    rw [smul_add] at hsum
    calc
      asppaPhi A r c α x₀ k • asppaX A r c α x₀ k =
          (asppaPhi A r c α x₀ k • asppaX A r c α x₀ k + r • asppaZ A r c α x₀ k) -
            r • asppaZ A r c α x₀ k := by abel
      _ = (asppaPhi A r c α x₀ k + r) • asppaX A r c α x₀ (k + 1) -
            r • asppaZ A r c α x₀ k +
            (asppaPhi A r c α x₀ k + r) • asppaA A r c α x₀ (k + 1) := by
          rw [← hsum]; abel
  have hinv := congrArg ((asppaPhi A r c α x₀ k)⁻¹ • ·) hxk
  simpa only [inv_smul_smul₀ hφ, smul_add, smul_sub, smul_smul, inv_mul_eq_div] using hinv

/-- Step-level root comparison: if $r > 1$, $c > 0$, $a_{k+1} \ne 0$, and
`asppaStepQuad A r c α x₀ k φ ≤ 0`, then $\varphi \le \varphi_{k+1}$. -/
theorem le_asppaPhi_succ_of_asppaStepQuad_nonpos {A : H → Set H} {r c α φ : ℝ} {x₀ : H} {k : ℕ}
    (hr : 1 < r) (hc : 0 < c) (ha : asppaA A r c α x₀ (k + 1) ≠ 0)
    (hφ : asppaStepQuad A r c α x₀ k φ ≤ 0) :
    φ ≤ asppaPhi A r c α x₀ (k + 1) := by
  rw [asppaPhi_succ_of_asppaA_succ_ne_zero ha]
  exact le_asppaNextPhi_of_asppaQuad_nonpos hr hc ha hφ

end Iteration

/-! ### Graph-Inclusion Invariant and Well-Definedness of ASPPA -/

section WellDefinedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Unconditional graph-inclusion invariant: for any maximally monotone operator $A$ on a real
Hilbert space and every $k \ge 1$, the ASPPA residual satisfies $a_k \in A(x_k)$. -/
theorem asppaA_mem_apply {A : H → Set H} (hA : IsMaximalMonotone A) (r c α : ℝ) (x₀ : H)
    {k : ℕ} (hk : 1 ≤ k) :
    asppaA A r c α x₀ k ∈ A (asppaX A r c α x₀ k) := by
  induction hk with
  | refl =>
    have h0 : asppaHalted A r c α x₀ 0 = false := asppaHalted_zero A r c α x₀
    rw [asppaA_succ_of_halted_eq_false h0, asppaX_succ_of_halted_eq_false h0]
    have hmem := hA.sub_resolvent_mem zero_lt_one (asppaTildeX A r c α x₀ 0)
    rwa [inv_one, one_smul] at hmem
  | @step m hm ih =>
    cases h : asppaHalted A r c α x₀ m
    · rw [asppaA_succ_of_halted_eq_false h, asppaX_succ_of_halted_eq_false h]
      have hmem := hA.sub_resolvent_mem zero_lt_one (asppaTildeX A r c α x₀ m)
      rwa [inv_one, one_smul] at hmem
    · rw [asppaA_succ_of_halted_eq_true h, asppaX_succ_of_halted_eq_true h]
      rwa [asppaA_eq_zero_of_halted_eq_true h] at ih

/-- Whenever ASPPA is halted at step $k$, the iterate $x_k$ belongs to `zeroSet A`. -/
theorem asppaX_mem_zeroSet_of_halted_eq_true {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} {x₀ : H} {k : ℕ} (h : asppaHalted A r c α x₀ k = true) :
    asppaX A r c α x₀ k ∈ zeroSet A := by
  cases k with
  | zero => exact False.elim (Bool.false_ne_true ((asppaHalted_zero A r c α x₀).symm.trans h))
  | succ n =>
    rw [mem_zeroSet_iff, ← asppaHalted_succ_eq_true_iff.mp h]
    exact asppaA_mem_apply hA r c α x₀ (Nat.succ_pos n)

/-- If $x_{k+1} \notin \mathrm{zero}(A)$ for a maximally monotone operator $A$, then
$a_{k+1} \ne 0$. -/
theorem asppaA_succ_ne_zero_of_notMem_zeroSet {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} {x₀ : H} {k : ℕ} (hx : asppaX A r c α x₀ (k + 1) ∉ zeroSet A) :
    asppaA A r c α x₀ (k + 1) ≠ 0 := fun ha ↦
  hx (asppaX_mem_zeroSet_of_halted_eq_true hA (asppaHalted_succ_eq_true_iff.mpr ha))

private lemma stepQuad_eval_add_one_lt_zero_of_nonneg {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hcr : c < r - 1) (hα1 : α < 1) {x₀ : H} {k : ℕ}
    (hφk : 0 ≤ asppaPhi A r c α x₀ k) (ha : asppaA A r c α x₀ (k + 1) ≠ 0) :
    asppaStepQuad A r c α x₀ k (asppaPhi A r c α x₀ k + 1) < 0 := by
  rw [asppaStepQuad_def, asppaQuad_eval_add_one]
  set φk : ℝ := asppaPhi A r c α x₀ k
  have hr2 : 0 < 2 * r ^ 2 := by positivity
  have hc_term : 0 < 2 * (r - 1 - c) * φk + 2 * r ^ 2 - (r + 1) * (c + 1) := by
    have hbase : 0 < 2 * r ^ 2 - (r + 1) * (c + 1) := by nlinarith
    have hlin : 0 ≤ 2 * (r - 1 - c) * φk := mul_nonneg (by linarith) hφk
    linarith
  have hfirst : 0 < ((1 - α) * (2 * (r - 1 - c) * φk + 2 * r ^ 2 - (r + 1) * (c + 1)) /
      (2 * r ^ 2)) * ‖asppaA A r c α x₀ (k + 1)‖ ^ 2 :=
    mul_pos (div_pos (mul_pos (by linarith) hc_term) hr2)
      (sq_pos_of_pos (norm_pos_iff.mpr ha))
  have hφr : 0 ≤ φk * (φk + r) := mul_nonneg hφk (by linarith)
  have hsecond : 0 ≤ φk * (φk + r) / (2 * r ^ 2) *
      ‖asppaA A r c α x₀ (k + 1) - asppaA A r c α x₀ k‖ ^ 2 :=
    mul_nonneg (div_nonneg hφr hr2.le) (sq_nonneg _)
  have hthird : 0 ≤ φk * (φk + r) / r ^ 2 *
      ⟪asppaA A r c α x₀ (k + 1) - asppaA A r c α x₀ k,
        asppaX A r c α x₀ (k + 1) - asppaX A r c α x₀ k⟫_ℝ := by
    cases k with
    | zero =>
      simp [φk]
    | succ m =>
      have hmono : 0 ≤ ⟪asppaX A r c α x₀ (m + 2) - asppaX A r c α x₀ (m + 1),
          asppaA A r c α x₀ (m + 2) - asppaA A r c α x₀ (m + 1)⟫_ℝ :=
        hA.isSetMonotone (asppaA_mem_apply hA r c α x₀ (by omega))
          (asppaA_mem_apply hA r c α x₀ (by omega))
      rw [real_inner_comm] at hmono
      exact mul_nonneg (div_nonneg hφr (by positivity)) hmono
  linarith

private lemma add_one_le_succ_of_nonneg {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1) {x₀ : H} {k : ℕ}
    (hφk : 0 ≤ asppaPhi A r c α x₀ k) :
    asppaPhi A r c α x₀ k + 1 ≤ asppaPhi A r c α x₀ (k + 1) := by
  by_cases ha : asppaA A r c α x₀ (k + 1) = 0
  · rw [asppaPhi_succ_of_asppaA_succ_eq_zero ha]
    linarith
  · rw [asppaPhi_succ_of_asppaA_succ_ne_zero ha]
    exact (lt_asppaNextPhi_of_asppaQuad_neg hr hc0 ha
      (stepQuad_eval_add_one_lt_zero_of_nonneg hA hr hcr hα1 hφk ha)).le

/-- Under $r > 1$, $0 < c < r - 1$, and $\alpha < 1$, the adaptive parameter $\varphi_k$ is
nonnegative for all $k \in \mathbb{N}$. -/
theorem asppaPhi_nonneg {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1)
    (x₀ : H) (k : ℕ) :
    0 ≤ asppaPhi A r c α x₀ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep := add_one_le_succ_of_nonneg hA hr hc0 hcr hα1 ih
    linarith

/-- Under $r > 1$, $0 < c < r - 1$, and $\alpha < 1$, whenever $a_{k+1} \ne 0$, the quadratic
function $f_{k+1}$ is strictly negative at $\varphi_k + 1$. -/
theorem asppaStepQuad_eval_add_one_lt_zero {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1)
    {x₀ : H} {k : ℕ} (ha : asppaA A r c α x₀ (k + 1) ≠ 0) :
    asppaStepQuad A r c α x₀ k (asppaPhi A r c α x₀ k + 1) < 0 :=
  stepQuad_eval_add_one_lt_zero_of_nonneg hA hr hcr hα1
    (asppaPhi_nonneg hA hr hc0 hcr hα1 x₀ k) ha

/-- Under $r > 1$, $0 < c < r - 1$, and $\alpha < 1$, the adaptive parameter sequence satisfies
$\varphi_k + 1 \le \varphi_{k+1}$ at every iteration $k \in \mathbb{N}$. -/
theorem asppaPhi_add_one_le_succ {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1)
    (x₀ : H) (k : ℕ) :
    asppaPhi A r c α x₀ k + 1 ≤ asppaPhi A r c α x₀ (k + 1) :=
  add_one_le_succ_of_nonneg hA hr hc0 hcr hα1 (asppaPhi_nonneg hA hr hc0 hcr hα1 x₀ k)

/-- Under $r > 1$, $0 < c < r - 1$, and $\alpha < 1$, whenever $a_{k+1} \ne 0$, the updated
parameter $\varphi_{k+1}$ satisfies $f_{k+1}(\varphi_{k+1}) = 0$. -/
theorem asppaStepQuad_asppaPhi_succ_eq_zero {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1)
    {x₀ : H} {k : ℕ} (ha : asppaA A r c α x₀ (k + 1) ≠ 0) :
    asppaStepQuad A r c α x₀ k (asppaPhi A r c α x₀ (k + 1)) = 0 := by
  have hlt := asppaStepQuad_eval_add_one_lt_zero hA hr hc0 hcr hα1 ha
  rw [asppaStepQuad_def, asppaPhi_succ_of_asppaA_succ_ne_zero ha]
  exact asppaQuad_asppaNextPhi_eq_zero hr hc0 ha hlt

/-- Under $r > 1$, $0 < c < r - 1$, and $\alpha < 1$, the adaptive parameter satisfies
$k \le \varphi_k$ for all $k \in \mathbb{N}$. -/
theorem natCast_le_asppaPhi {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1)
    (x₀ : H) (k : ℕ) :
    (k : ℝ) ≤ asppaPhi A r c α x₀ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    push_cast
    linarith [asppaPhi_add_one_le_succ hA hr hc0 hcr hα1 x₀ m]

/-- Under $r > 1$, $0 < c < r - 1$, and $\alpha < 1$, the adaptive parameter $\varphi_k$ is
strictly positive for every $k \ge 1$. -/
theorem asppaPhi_pos_of_pos {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1)
    (x₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    0 < asppaPhi A r c α x₀ k := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith [natCast_le_asppaPhi hA hr hc0 hcr hα1 x₀ k]

/-- Well-definedness of the adaptive step-size equation when $a_{k+1} \ne 0$: under $r > 1$,
$0 < c < r - 1$, and $\alpha < 1$, there exists $\varphi \ge \varphi_k + 1$ such that
$f_{k+1}(\varphi) = 0$. -/
theorem exists_ge_add_one_asppaStepQuad_eq_zero_of_asppaA_succ_ne_zero
    {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1)
    {x₀ : H} {k : ℕ} (ha : asppaA A r c α x₀ (k + 1) ≠ 0) :
    ∃ φ : ℝ, asppaPhi A r c α x₀ k + 1 ≤ φ ∧ asppaStepQuad A r c α x₀ k φ = 0 :=
  ⟨asppaPhi A r c α x₀ (k + 1), asppaPhi_add_one_le_succ hA hr hc0 hcr hα1 x₀ k,
    asppaStepQuad_asppaPhi_succ_eq_zero hA hr hc0 hcr hα1 ha⟩

/-- Well-definedness of ASPPA: if $A$ is maximally monotone on a real Hilbert space, $r > 1$,
$0 < c < r - 1$, $\alpha < 1$, and $x_{k+1} \notin \mathrm{zero}(A)$, then there exists
$\varphi \ge \varphi_k + 1$ such that $f_{k+1}(\varphi) = 0$. -/
theorem exists_ge_add_one_asppaStepQuad_eq_zero
    {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1)
    {x₀ : H} {k : ℕ} (hx : asppaX A r c α x₀ (k + 1) ∉ zeroSet A) :
    ∃ φ : ℝ, asppaPhi A r c α x₀ k + 1 ≤ φ ∧ asppaStepQuad A r c α x₀ k φ = 0 :=
  exists_ge_add_one_asppaStepQuad_eq_zero_of_asppaA_succ_ne_zero hA hr hc0 hcr hα1
    (asppaA_succ_ne_zero_of_notMem_zeroSet hA hx)

/-- If $A$ is maximally monotone, $r > 1$, $0 < c < r - 1$, $\alpha < 1$, and
$x_{k+1} \notin \mathrm{zero}(A)$, then the ASPPA parameter $\varphi_{k+1}$ satisfies
$f_{k+1}(\varphi_{k+1}) = 0$. -/
theorem asppaStepQuad_asppaPhi_succ_eq_zero_of_notMem_zeroSet
    {A : H → Set H} (hA : IsMaximalMonotone A)
    {r c α : ℝ} (hr : 1 < r) (hc0 : 0 < c) (hcr : c < r - 1) (hα1 : α < 1)
    {x₀ : H} {k : ℕ} (hx : asppaX A r c α x₀ (k + 1) ∉ zeroSet A) :
    asppaStepQuad A r c α x₀ k (asppaPhi A r c α x₀ (k + 1)) = 0 :=
  asppaStepQuad_asppaPhi_succ_eq_zero hA hr hc0 hcr hα1
    (asppaA_succ_ne_zero_of_notMem_zeroSet hA hx)

end WellDefinedness

end Papers.arxiv_2610_02963
