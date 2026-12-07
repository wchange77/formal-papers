module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Tomasz Służalec, Paweł Maczuga,
   Askold Vilkha, Carlos Uriarte, Maciej Paszyński, "Collocation-based Robust Variational
   Physics-Informed Neural Networks (CRVPINN)", arXiv:2401.02300 (v1),
   https://arxiv.org/abs/2401.02300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02300.ModelExamples

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Section 3.6: Manufactured Stokes Solution

This module formalizes the manufactured Stokes PDE solution from Section 3.6
(`main.tex:940–973`) of *Collocation-based Robust Variational Physics-Informed Neural Networks
(CRVPINN)* (`arXiv:2401.02300v1`) under standard Lean axioms:

- `uStokes1Typo`, its divergence-free repair `uStokes1Sharp` (replacing `x₂² + x₂` by `x₂² - x₂`),
  `uStokes2`, `pStokes`, `fStokes1`, `fStokes2`, `gStokes1`, and `gStokes2`;
- counterexample `div_uStokesTypo_ne_zero` at `(1 / 2, 1 / 4) ∈ (0, 1)^2`;
- exact divergence-freeness `div_uStokesSharp_eq_zero`, homogeneous Dirichlet boundary vanishing,
  closed-form Laplacians/pressure partials, and strong PDE identity `strongStokes_eq_rhs`.
-/

namespace Papers.arxiv_2401_02300

public section

/-! ### 1. Section 3.6: Manufactured Stokes Solution -/

/-- Literal printed first velocity component `u₁` (`main.tex:953`) containing `(x₂² + x₂)`. -/
noncomputable def uStokes1Typo (x : ℝ × ℝ) : ℝ :=
  2 * Real.exp x.1 * (-1 + x.1) ^ 2 * x.1 ^ 2 * (x.2 ^ 2 + x.2) * (-1 + 2 * x.2)

/-- Sharp divergence-free first velocity component `u₁` replacing `(x₂² + x₂)` by
`(x₂² - x₂)`. -/
noncomputable def uStokes1Sharp (x : ℝ × ℝ) : ℝ :=
  2 * Real.exp x.1 * (-1 + x.1) ^ 2 * x.1 ^ 2 * (x.2 ^ 2 - x.2) * (-1 + 2 * x.2)

/-- Second velocity component `u₂` from the manufactured Stokes solution (`main.tex:954`). -/
noncomputable def uStokes2 (x : ℝ × ℝ) : ℝ :=
  -Real.exp x.1 * (-1 + x.1) * x.1 * (-2 + x.1 * (3 + x.1)) * (-1 + x.2) ^ 2 * x.2 ^ 2

/-- Pressure `p` from the manufactured Stokes solution (`main.tex:955–957`). -/
noncomputable def pStokes (x : ℝ × ℝ) : ℝ :=
  -424 + 156 * (2.718 : ℝ) +
    (x.2 ^ 2 - x.2) *
      (-456 +
        Real.exp x.1 *
          (456 + x.1 ^ 2 * (228 - 5 * (x.2 ^ 2 - x.2)) + 2 * x.1 * (-228 + (x.2 ^ 2 - x.2)) +
            2 * x.1 ^ 3 * (-36 + (x.2 ^ 2 - x.2)) + x.1 ^ 4 * (12 + (x.2 ^ 2 - x.2))))

/-- First Stokes forcing component `f₁ = -Δ u₁ + ∂p/∂x₁` (`main.tex:963`). -/
noncomputable def fStokes1 (x : ℝ × ℝ) : ℝ :=
  -laplacian2D uStokes1Sharp x + partialX pStokes x

/-- Second Stokes forcing component `f₂ = -Δ u₂ + ∂p/∂x₂` (`main.tex:964`). -/
noncomputable def fStokes2 (x : ℝ × ℝ) : ℝ :=
  -laplacian2D uStokes2 x + partialY pStokes x

/-- First Dirichlet boundary datum `g₁ = u₁` (`main.tex:970`). -/
noncomputable def gStokes1 (x : ℝ × ℝ) : ℝ := uStokes1Sharp x

/-- Second Dirichlet boundary datum `g₂ = u₂` (`main.tex:971`). -/
noncomputable def gStokes2 (x : ℝ × ℝ) : ℝ := uStokes2 x

theorem uStokes1Typo_def (x : ℝ × ℝ) :
    uStokes1Typo x =
      2 * Real.exp x.1 * (-1 + x.1) ^ 2 * x.1 ^ 2 * (x.2 ^ 2 + x.2) * (-1 + 2 * x.2) := by rfl

theorem uStokes1Sharp_def (x : ℝ × ℝ) :
    uStokes1Sharp x =
      2 * Real.exp x.1 * (-1 + x.1) ^ 2 * x.1 ^ 2 * (x.2 ^ 2 - x.2) * (-1 + 2 * x.2) := by rfl

theorem uStokes2_def (x : ℝ × ℝ) :
    uStokes2 x =
      -Real.exp x.1 * (-1 + x.1) * x.1 * (-2 + x.1 * (3 + x.1)) * (-1 + x.2) ^ 2 * x.2 ^ 2 := by
  rfl

theorem pStokes_def (x : ℝ × ℝ) :
    pStokes x =
      -424 + 156 * (2.718 : ℝ) +
        (x.2 ^ 2 - x.2) *
          (-456 +
            Real.exp x.1 *
              (456 + x.1 ^ 2 * (228 - 5 * (x.2 ^ 2 - x.2)) +
                2 * x.1 * (-228 + (x.2 ^ 2 - x.2)) +
                2 * x.1 ^ 3 * (-36 + (x.2 ^ 2 - x.2)) +
                x.1 ^ 4 * (12 + (x.2 ^ 2 - x.2)))) := by rfl

theorem fStokes1_def (x : ℝ × ℝ) :
    fStokes1 x = -laplacian2D uStokes1Sharp x + partialX pStokes x := by rfl

theorem fStokes2_def (x : ℝ × ℝ) :
    fStokes2 x = -laplacian2D uStokes2 x + partialY pStokes x := by rfl

theorem gStokes1_def (x : ℝ × ℝ) : gStokes1 x = uStokes1Sharp x := by rfl

theorem gStokes2_def (x : ℝ × ℝ) : gStokes2 x = uStokes2 x := by rfl

private lemma hasDerivAt_poly4 (a b c d e t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * s ^ 4 + b * s ^ 3 + c * s ^ 2 + d * s + e)
      (4 * a * t ^ 3 + 3 * b * t ^ 2 + 2 * c * t + d) t := by
  have h4 := ((hasDerivAt_id t).pow 4).const_mul a
  have h3 := ((hasDerivAt_id t).pow 3).const_mul b
  have h2 := ((hasDerivAt_id t).pow 2).const_mul c
  have h1 := (hasDerivAt_id t).const_mul d
  refine ((((h4.add h3).add h2).add h1).add (hasDerivAt_const t e)).congr_deriv ?_
  dsimp [id]; ring

private lemma hasDerivAt_exp_mul_poly4_add_const (a b c d e k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp s * (a * s ^ 4 + b * s ^ 3 + c * s ^ 2 + d * s + e) + k)
      (Real.exp t *
        (a * t ^ 4 + (4 * a + b) * t ^ 3 + (3 * b + c) * t ^ 2 + (2 * c + d) * t + (d + e)))
      t := by
  have h := ((Real.hasDerivAt_exp t).mul (hasDerivAt_poly4 a b c d e t)).add
    (hasDerivAt_const t k)
  exact h.congr_deriv (by ring)

private lemma partialX_uStokes1Typo_eq (x : ℝ × ℝ) :
    partialX uStokes1Typo x =
      2 * Real.exp x.1 * (-1 + x.1) * x.1 * (-2 + x.1 * (3 + x.1)) *
        (x.2 ^ 2 + x.2) * (-1 + 2 * x.2) := by
  rw [partialX_def]
  let c := 2 * (x.2 ^ 2 + x.2) * (-1 + 2 * x.2)
  have hfun : (fun t : ℝ ↦ uStokes1Typo (t, x.2)) =
      fun t : ℝ ↦ Real.exp t * (c * t ^ 4 + (-2 * c) * t ^ 3 + c * t ^ 2 + 0 * t + 0) + 0 := by
    ext t; simp only [uStokes1Typo_def, c]; ring
  rw [hfun]
  refine Eq.trans (hasDerivAt_exp_mul_poly4_add_const c (-2 * c) c 0 0 0 x.1).deriv ?_
  dsimp [c]; ring

private lemma partialX_uStokes1Sharp_eq (x : ℝ × ℝ) :
    partialX uStokes1Sharp x =
      2 * Real.exp x.1 * (-1 + x.1) * x.1 * (-2 + x.1 * (3 + x.1)) *
        (x.2 ^ 2 - x.2) * (-1 + 2 * x.2) := by
  rw [partialX_def]
  let c := 2 * (x.2 ^ 2 - x.2) * (-1 + 2 * x.2)
  have hfun : (fun t : ℝ ↦ uStokes1Sharp (t, x.2)) =
      fun t : ℝ ↦ Real.exp t * (c * t ^ 4 + (-2 * c) * t ^ 3 + c * t ^ 2 + 0 * t + 0) + 0 := by
    ext t; simp only [uStokes1Sharp_def, c]; ring
  rw [hfun]
  refine Eq.trans (hasDerivAt_exp_mul_poly4_add_const c (-2 * c) c 0 0 0 x.1).deriv ?_
  dsimp [c]; ring

private lemma partialY_uStokes2_eq (x : ℝ × ℝ) :
    partialY uStokes2 x =
      -2 * Real.exp x.1 * (-1 + x.1) * x.1 * (-2 + x.1 * (3 + x.1)) *
        (x.2 ^ 2 - x.2) * (-1 + 2 * x.2) := by
  rw [partialY_def]
  let c := -Real.exp x.1 * (-1 + x.1) * x.1 * (-2 + x.1 * (3 + x.1))
  have hfun : (fun s : ℝ ↦ uStokes2 (x.1, s)) =
      fun s : ℝ ↦ c * s ^ 4 + (-2 * c) * s ^ 3 + c * s ^ 2 + 0 * s + 0 := by
    ext s; simp only [uStokes2_def, c]; ring
  rw [hfun]
  refine Eq.trans (hasDerivAt_poly4 c (-2 * c) c 0 0 x.2).deriv ?_
  dsimp [c]; ring

/-- Counterexample witness for `main.tex:953`: the printed `uStokes1Typo` (with `x₂² + x₂`) does not
satisfy `∇ · u = 0` at the interior point `(1 / 2, 1 / 4) ∈ (0, 1)^2`. -/
theorem div_uStokesTypo_ne_zero :
    partialX uStokes1Typo (1 / 2, 1 / 4) + partialY uStokes2 (1 / 2, 1 / 4) ≠ 0 := by
  rw [partialX_uStokes1Typo_eq, partialY_uStokes2_eq]
  have hval :
      2 * Real.exp (1 / 2 : ℝ) * (-1 + (1 / 2 : ℝ)) * (1 / 2 : ℝ) *
          (-2 + (1 / 2 : ℝ) * (3 + (1 / 2 : ℝ))) *
          ((1 / 4 : ℝ) ^ 2 + 1 / 4) * (-1 + 2 * (1 / 4 : ℝ)) +
        -2 * Real.exp (1 / 2 : ℝ) * (-1 + (1 / 2 : ℝ)) * (1 / 2 : ℝ) *
          (-2 + (1 / 2 : ℝ) * (3 + (1 / 2 : ℝ))) *
          ((1 / 4 : ℝ) ^ 2 - 1 / 4) * (-1 + 2 * (1 / 4 : ℝ)) =
      -(1 / 32 : ℝ) * Real.exp (1 / 2 : ℝ) := by ring
  rw [hval]
  exact mul_ne_zero (by norm_num) (Real.exp_pos _).ne'

/-- Exact divergence-free property `∂u₁/∂x₁ + ∂u₂/∂x₂ = 0` everywhere on `ℝ × ℝ` for the sharp
manufactured velocity `(uStokes1Sharp, uStokes2)`. -/
theorem div_uStokesSharp_eq_zero (x : ℝ × ℝ) :
    partialX uStokes1Sharp x + partialY uStokes2 x = 0 := by
  rw [partialX_uStokes1Sharp_eq, partialY_uStokes2_eq]; ring

/-- Homogeneous Dirichlet boundary condition for `uStokes1Sharp` on `∂([0, 1]^2)`. -/
theorem uStokesSharp_eq_zero_boundary {x : ℝ × ℝ}
    (hx : x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1) : uStokes1Sharp x = 0 := by
  rcases hx with h | h | h | h <;> simp [uStokes1Sharp_def, h]

/-- Homogeneous Dirichlet boundary condition for `uStokes2` on `∂([0, 1]^2)`. -/
theorem uStokes2_eq_zero_boundary {x : ℝ × ℝ}
    (hx : x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1) : uStokes2 x = 0 := by
  rcases hx with h | h | h | h <;> simp [uStokes2_def, h]

/-- Closed-form Laplacian of `uStokes1Sharp`. -/
theorem laplacian2D_uStokes1Sharp (x : ℝ × ℝ) :
    laplacian2D uStokes1Sharp x =
      2 * Real.exp x.1 * (x.1 ^ 4 + 6 * x.1 ^ 3 + x.1 ^ 2 - 8 * x.1 + 2) *
          (x.2 ^ 2 - x.2) * (-1 + 2 * x.2) +
        12 * Real.exp x.1 * (-1 + x.1) ^ 2 * x.1 ^ 2 * (-1 + 2 * x.2) := by
  have hxx : partialX (partialX uStokes1Sharp) x =
      2 * Real.exp x.1 * (x.1 ^ 4 + 6 * x.1 ^ 3 + x.1 ^ 2 - 8 * x.1 + 2) *
        (x.2 ^ 2 - x.2) * (-1 + 2 * x.2) := by
    rw [partialX_def]
    let c := 2 * (x.2 ^ 2 - x.2) * (-1 + 2 * x.2)
    have hfun : (fun t : ℝ ↦ partialX uStokes1Sharp (t, x.2)) =
        fun t : ℝ ↦ Real.exp t * (c * t ^ 4 + (2 * c) * t ^ 3 + (-5 * c) * t ^ 2 +
          (2 * c) * t + 0) + 0 := by
      ext t; rw [partialX_uStokes1Sharp_eq]; dsimp [c]; ring
    rw [hfun]
    refine Eq.trans (hasDerivAt_exp_mul_poly4_add_const c (2 * c) (-5 * c) (2 * c) 0 0 x.1).deriv ?_
    dsimp [c]; ring
  have hy1 : ∀ s : ℝ, partialY uStokes1Sharp (x.1, s) =
      2 * Real.exp x.1 * (-1 + x.1) ^ 2 * x.1 ^ 2 * (6 * s ^ 2 - 6 * s + 1) := by
    intro s; rw [partialY_def]
    let c := 2 * Real.exp x.1 * (-1 + x.1) ^ 2 * x.1 ^ 2
    have hfun : (fun r : ℝ ↦ uStokes1Sharp (x.1, r)) =
        fun r : ℝ ↦ 0 * r ^ 4 + (2 * c) * r ^ 3 + (-3 * c) * r ^ 2 + c * r + 0 := by
      ext r; simp only [uStokes1Sharp_def, c]; ring
    rw [hfun]
    refine Eq.trans (hasDerivAt_poly4 0 (2 * c) (-3 * c) c 0 s).deriv ?_
    dsimp [c]; ring
  have hyy : partialY (partialY uStokes1Sharp) x =
      12 * Real.exp x.1 * (-1 + x.1) ^ 2 * x.1 ^ 2 * (-1 + 2 * x.2) := by
    rw [partialY_def]
    let c := 2 * Real.exp x.1 * (-1 + x.1) ^ 2 * x.1 ^ 2
    have hfun : (fun s : ℝ ↦ partialY uStokes1Sharp (x.1, s)) =
        fun s : ℝ ↦ 0 * s ^ 4 + 0 * s ^ 3 + (6 * c) * s ^ 2 + (-6 * c) * s + c := by
      ext s; rw [hy1 s]; dsimp [c]; ring
    rw [hfun]
    refine Eq.trans (hasDerivAt_poly4 0 0 (6 * c) (-6 * c) c x.2).deriv ?_
    dsimp [c]; ring
  rw [laplacian2D_def, hxx, hyy]

/-- Closed-form Laplacian of `uStokes2`. -/
theorem laplacian2D_uStokes2 (x : ℝ × ℝ) :
    laplacian2D uStokes2 x =
      -Real.exp x.1 * (x.1 ^ 4 + 10 * x.1 ^ 3 + 19 * x.1 ^ 2 - 6 * x.1 - 6) *
          (-1 + x.2) ^ 2 * x.2 ^ 2 -
        2 * Real.exp x.1 * (-1 + x.1) * x.1 * (-2 + x.1 * (3 + x.1)) *
          (6 * x.2 ^ 2 - 6 * x.2 + 1) := by
  have hx1 : ∀ t : ℝ, partialX uStokes2 (t, x.2) =
      -Real.exp t * (t ^ 4 + 6 * t ^ 3 + t ^ 2 - 8 * t + 2) * (-1 + x.2) ^ 2 * x.2 ^ 2 := by
    intro t; rw [partialX_def]
    let c := -((-1 + x.2) ^ 2 * x.2 ^ 2)
    have hfun : (fun s : ℝ ↦ uStokes2 (s, x.2)) =
        fun s : ℝ ↦ Real.exp s * (c * s ^ 4 + (2 * c) * s ^ 3 + (-5 * c) * s ^ 2 +
          (2 * c) * s + 0) + 0 := by
      ext s; simp only [uStokes2_def, c]; ring
    rw [hfun]
    refine Eq.trans (hasDerivAt_exp_mul_poly4_add_const c (2 * c) (-5 * c) (2 * c) 0 0 t).deriv ?_
    dsimp [c]; ring
  have hxx : partialX (partialX uStokes2) x =
      -Real.exp x.1 * (x.1 ^ 4 + 10 * x.1 ^ 3 + 19 * x.1 ^ 2 - 6 * x.1 - 6) *
        (-1 + x.2) ^ 2 * x.2 ^ 2 := by
    rw [partialX_def]
    let c := -((-1 + x.2) ^ 2 * x.2 ^ 2)
    have hfun : (fun t : ℝ ↦ partialX uStokes2 (t, x.2)) =
        fun t : ℝ ↦ Real.exp t * (c * t ^ 4 + (6 * c) * t ^ 3 + c * t ^ 2 +
          (-8 * c) * t + 2 * c) + 0 := by
      ext t; rw [hx1 t]; dsimp [c]; ring
    rw [hfun]
    refine Eq.trans
      (hasDerivAt_exp_mul_poly4_add_const c (6 * c) c (-8 * c) (2 * c) 0 x.1).deriv ?_
    dsimp [c]; ring
  have hyy : partialY (partialY uStokes2) x =
      -2 * Real.exp x.1 * (-1 + x.1) * x.1 * (-2 + x.1 * (3 + x.1)) *
        (6 * x.2 ^ 2 - 6 * x.2 + 1) := by
    rw [partialY_def]
    let c := -2 * Real.exp x.1 * (-1 + x.1) * x.1 * (-2 + x.1 * (3 + x.1))
    have hfun : (fun s : ℝ ↦ partialY uStokes2 (x.1, s)) =
        fun s : ℝ ↦ 0 * s ^ 4 + (2 * c) * s ^ 3 + (-3 * c) * s ^ 2 + c * s + 0 := by
      ext s; rw [partialY_uStokes2_eq]; dsimp [c]; ring
    rw [hfun]
    refine Eq.trans (hasDerivAt_poly4 0 (2 * c) (-3 * c) c 0 x.2).deriv ?_
    dsimp [c]; ring
  rw [laplacian2D_def, hxx, hyy]; ring

/-- Closed-form partial derivative `∂p/∂x₁` of `pStokes`. -/
theorem partialX_pStokes (x : ℝ × ℝ) :
    partialX pStokes x =
      Real.exp x.1 * (x.2 ^ 2 - x.2) *
        ((x.1 ^ 4 + 6 * x.1 ^ 3 + x.1 ^ 2 - 8 * x.1 + 2) * (x.2 ^ 2 - x.2) +
          12 * x.1 ^ 2 * (-1 + x.1) ^ 2) := by
  rw [partialX_def]
  let y := x.2 ^ 2 - x.2
  let k := -424 + 156 * (2.718 : ℝ) - 456 * y
  let a4 := y * (12 + y); let a3 := y * (2 * (-36 + y))
  let a2 := y * (228 - 5 * y); let a1 := y * (2 * (-228 + y)); let a0 := y * 456
  have hfun : (fun t : ℝ ↦ pStokes (t, x.2)) =
      fun t : ℝ ↦ Real.exp t * (a4 * t ^ 4 + a3 * t ^ 3 + a2 * t ^ 2 + a1 * t + a0) + k := by
    ext t; simp only [pStokes_def, y, k, a4, a3, a2, a1, a0]; ring
  rw [hfun]
  refine Eq.trans (hasDerivAt_exp_mul_poly4_add_const a4 a3 a2 a1 a0 k x.1).deriv ?_
  dsimp [y, a4, a3, a2, a1, a0]; ring

/-- Closed-form partial derivative `∂p/∂x₂` of `pStokes`. -/
theorem partialY_pStokes (x : ℝ × ℝ) :
    partialY pStokes x =
      2 * (-1 + 2 * x.2) *
        (-228 + Real.exp x.1 *
          (228 - 228 * x.1 + 114 * x.1 ^ 2 - 36 * x.1 ^ 3 + 6 * x.1 ^ 4 +
            (x.1 ^ 4 + 2 * x.1 ^ 3 - 5 * x.1 ^ 2 + 2 * x.1) * (x.2 ^ 2 - x.2))) := by
  rw [partialY_def]
  let c0 := -424 + 156 * (2.718 : ℝ)
  let c1 := -456 + Real.exp x.1 * (456 - 456 * x.1 + 228 * x.1 ^ 2 - 72 * x.1 ^ 3 + 12 * x.1 ^ 4)
  let c2 := Real.exp x.1 * (2 * x.1 - 5 * x.1 ^ 2 + 2 * x.1 ^ 3 + x.1 ^ 4)
  have hfun : (fun s : ℝ ↦ pStokes (x.1, s)) =
      fun s : ℝ ↦ c2 * s ^ 4 + (-2 * c2) * s ^ 3 + (c1 + c2) * s ^ 2 + (-c1) * s + c0 := by
    ext s; simp only [pStokes_def, c0, c1, c2]; ring
  rw [hfun]
  refine Eq.trans (hasDerivAt_poly4 c2 (-2 * c2) (c1 + c2) (-c1) c0 x.2).deriv ?_
  dsimp [c1, c2]; ring

/-- Strong manufactured Stokes PDE identity (`main.tex:943, 963–964`). -/
theorem strongStokes_eq_rhs (x : ℝ × ℝ) :
    -laplacian2D uStokes1Sharp x + partialX pStokes x = fStokes1 x ∧
      -laplacian2D uStokes2 x + partialY pStokes x = fStokes2 x :=
  ⟨rfl, rfl⟩

end

end Papers.arxiv_2401_02300
