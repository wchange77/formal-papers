module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Gradoni, Federico Panichi, Giorgio
   Turchetti, "Propagation of rays in 2D and 3D waveguides: a stability analysis with Lyapunov
   and Reversibility fast indicators", arXiv:2101.04589 (v1), https://arxiv.org/abs/2101.04589,
   DOI: https://doi.org/10.1063/5.0043782. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04589.Waveguide3DModel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 3D Cosine Waveguide Tangent Maps and Block-Diagonal Slice Decomposition

Formalization of the Section 6 decoupled 4D linearizations at elliptic and hyperbolic critical
points (`eq32`), anisotropic degeneracy removal (`cos x + A cos y`, `L1002`), and block-diagonal
4D tangent decomposition on the invariant `(x, v_x)` plane (`sliceYBlock3D`, `L1050`–`L1060`)
from Gradoni–Panichi–Turchetti (`arXiv:2101.04589v1`), proved under standard Lean axioms.

## Source Correspondence

`paper.tex`, Section 6 (`eq32`, lines 980–1010 and 1050–1060).
-/

namespace Papers.arxiv_2101_04589

public section

open Filter Matrix
open scoped Topology

section Cosine3DTangentMaps

private lemma hasFDerivAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c d : E → ℝ} {c' d' : E →L[ℝ] ℝ} {p : E}
    (hc : HasFDerivAt c c' p) (hd : HasFDerivAt d d' p) (hd0 : d p ≠ 0) :
    HasFDerivAt (fun z ↦ c z / d z) ((d p)⁻¹ • c' - (c p / d p ^ 2) • d') p := by
  refine ((hc.fun_mul ((hasDerivAt_inv hd0).comp_hasFDerivAt p hd)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)).congr_fderiv
    (ContinuousLinearMap.ext fun q ↦ ?_)
  simp [smul_eq_mul]; ring

/-- General 4D linearization theorem at a critical point `((xc, yc), (0, 0))` of `z = 1 + ε f(x,
y)` with uncoupled Hessian `(hxx, hyy)` (`hxy = 0`), producing decoupled symplectic blocks. -/
theorem hasFDerivAt_corrugated3DMap_crit {f fx fy : ℝ × ℝ → ℝ} {ε xc yc hxx hyy : ℝ}
    {τ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hf : HasStrictFDerivAt f
      (fx (xc, yc) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        fy (xc, yc) • ContinuousLinearMap.snd ℝ ℝ ℝ) (xc, yc))
    (hfx0 : fx (xc, yc) = 0) (hfy0 : fy (xc, yc) = 0)
    (hfx : HasFDerivAt fx (hxx • ContinuousLinearMap.fst ℝ ℝ ℝ) (xc, yc))
    (hfy : HasFDerivAt fy (hyy • ContinuousLinearMap.snd ℝ ℝ ℝ) (xc, yc))
    (hroot : ∀ᶠ z in 𝓝 ((xc, yc), (0, 0)),
      transitEq3D f ε z.1.1 z.1.2 z.2.1 z.2.2 (τ z) = 0)
    (hcont : ContinuousAt τ ((xc, yc), (0, 0))) :
    let τ₀ := τ ((xc, yc), (0, 0))
    HasFDerivAt (fun z ↦ corrugated3DMap fx fy ε (τ z) z)
      (prod4DMatrixCLM (diagSumBlocks (critBlockMat (ε * hxx) τ₀)
        (critBlockMat (ε * hyy) τ₀))) ((xc, yc), (0, 0)) := by
  dsimp only
  set z₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((xc, yc), (0, 0)); set τ₀ := τ z₀
  let dX : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let dY : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let dVX : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  let dVY : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  have hf_pt : HasStrictFDerivAt f
      (fx (xc + τ₀ * 0, yc + τ₀ * 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        fy (xc + τ₀ * 0, yc + τ₀ * 0) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (xc + τ₀ * 0, yc + τ₀ * 0) := by simpa [z₀] using hf
  have hnondeg : Real.sqrt (1 - (0 : ℝ) ^ 2 - (0 : ℝ) ^ 2) -
      ε * (0 * fx (xc + τ₀ * 0, yc + τ₀ * 0) + 0 * fy (xc + τ₀ * 0, yc + τ₀ * 0)) ≠ 0 := by
    norm_num
  have hτ_raw :=
    (hasStrictFDerivAt_transitTime3D (by norm_num) hf_pt hroot hcont hnondeg).hasFDerivAt
  have hτ : HasFDerivAt τ (0 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ) z₀ := by
    refine hτ_raw.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [hfx0, hfy0]
  have hx : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1.1) dX z₀ := dX.hasFDerivAt
  have hy : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1.2) dY z₀ := dY.hasFDerivAt
  have hvx : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.1) dVX z₀ := dVX.hasFDerivAt
  have hvy : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.2) dVY z₀ := dVY.hasFDerivAt
  have hqx : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1.1 + τ z * z.2.1)
      (dX + τ₀ • dVX) z₀ := by
    refine (hx.fun_add (hτ.fun_mul hvx)).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    dsimp only [z₀, τ₀]; simp
  have hqy : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1.2 + τ z * z.2.2)
      (dY + τ₀ • dVY) z₀ := by
    refine (hy.fun_add (hτ.fun_mul hvy)).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    dsimp only [z₀, τ₀]; simp
  have hq : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2))
      ((dX + τ₀ • dVX).prod (dY + τ₀ • dVY)) z₀ := hqx.prodMk hqy
  have hfxq : HasFDerivAt (fun z ↦ fx (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2))
      (hxx • (dX + τ₀ • dVX)) z₀ := by
    have hfx_pt : HasFDerivAt fx (hxx • ContinuousLinearMap.fst ℝ ℝ ℝ)
        (xc + τ₀ * 0, yc + τ₀ * 0) := by simpa using hfx
    refine (hfx_pt.comp z₀ hq).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp
  have hfyq : HasFDerivAt (fun z ↦ fy (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2))
      (hyy • (dY + τ₀ • dVY)) z₀ := by
    have hfy_pt : HasFDerivAt fy (hyy • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (xc + τ₀ * 0, yc + τ₀ * 0) := by simpa using hfy
    refine (hfy_pt.comp z₀ hq).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp
  have hvz : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ Real.sqrt (1 - z.2.1 ^ 2 - z.2.2 ^ 2))
      (0 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ) z₀ := by
    have hrad := ((hasFDerivAt_const (1 : ℝ) z₀).fun_sub (hvx.pow 2)).fun_sub (hvy.pow 2)
    refine (hrad.sqrt (by norm_num)).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [z₀]
  have hden : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ 1 + ε ^ 2 *
      (fx (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) ^ 2 +
        fy (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) ^ 2))
      (0 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ) z₀ := by
    have hsum := ((hfxq.pow 2).fun_add (hfyq.pow 2)).const_mul (ε ^ 2) |>.const_add 1
    refine hsum.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [z₀, hfx0, hfy0]
  have hs : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ε * fx (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) * z.2.1 +
        ε * fy (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) * z.2.2 -
          Real.sqrt (1 - z.2.1 ^ 2 - z.2.2 ^ 2))
      (0 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ) z₀ := by
    have h1 := ((hfxq.const_mul ε).fun_mul hvx).fun_add ((hfyq.const_mul ε).fun_mul hvy) |>.fun_sub
      hvz
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [z₀, hfx0, hfy0]
  have hvx₁ : HasFDerivAt (fun z ↦ (corrugated3DMap fx fy ε (τ z) z).2.1)
      (dVX + (2 * ε * hxx) • (dX + τ₀ • dVX)) z₀ := by
    have heq : (fun z ↦ (corrugated3DMap fx fy ε (τ z) z).2.1) = fun z ↦
        z.2.1 - 2 * (ε * fx (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2)) *
          (ε * fx (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) * z.2.1 +
            ε * fy (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) * z.2.2 -
              Real.sqrt (1 - z.2.1 ^ 2 - z.2.2 ^ 2)) /
          (1 + ε ^ 2 * (fx (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) ^ 2 +
            fy (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) ^ 2)) := by
      funext ⟨⟨x, y⟩, ⟨vx, vy⟩⟩; simp only [corrugated3DMap_apply]
    rw [heq]
    have hq1 := hasFDerivAt_fun_div (((hfxq.const_mul ε).const_mul 2).fun_mul hs) hden
      (by norm_num [z₀, hfx0, hfy0])
    refine (hvx.fun_sub hq1).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [z₀, hfx0, hfy0, dX, dVX]; ring
  have hvy₁ : HasFDerivAt (fun z ↦ (corrugated3DMap fx fy ε (τ z) z).2.2)
      (dVY + (2 * ε * hyy) • (dY + τ₀ • dVY)) z₀ := by
    have heq : (fun z ↦ (corrugated3DMap fx fy ε (τ z) z).2.2) = fun z ↦
        z.2.2 - 2 * (ε * fy (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2)) *
          (ε * fx (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) * z.2.1 +
            ε * fy (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) * z.2.2 -
              Real.sqrt (1 - z.2.1 ^ 2 - z.2.2 ^ 2)) /
          (1 + ε ^ 2 * (fx (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) ^ 2 +
            fy (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) ^ 2)) := by
      funext ⟨⟨x, y⟩, ⟨vx, vy⟩⟩; simp only [corrugated3DMap_apply]
    rw [heq]
    have hq2 := hasFDerivAt_fun_div (((hfyq.const_mul ε).const_mul 2).fun_mul hs) hden
      (by norm_num [z₀, hfx0, hfy0])
    refine (hvy.fun_sub hq2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [z₀, hfx0, hfy0, dY, dVY]; ring
  have hvz₁ : HasFDerivAt (fun z ↦ Real.sqrt (1 - (corrugated3DMap fx fy ε (τ z) z).2.1 ^ 2 -
      (corrugated3DMap fx fy ε (τ z) z).2.2 ^ 2))
      (0 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ) z₀ := by
    have hrad := ((hasFDerivAt_const (1 : ℝ) z₀).fun_sub (hvx₁.pow 2)).fun_sub (hvy₁.pow 2)
    have hev0 : (corrugated3DMap fx fy ε (τ z₀) z₀).2.1 = 0 ∧
        (corrugated3DMap fx fy ε (τ z₀) z₀).2.2 = 0 := by
      simp [corrugated3DMap_apply, z₀, hfx0, hfy0]
    refine (hrad.sqrt (by norm_num [hev0.1, hev0.2])).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [hev0.1, hev0.2]
  have hratio := hasFDerivAt_fun_div hvz hvz₁
    (by norm_num [corrugated3DMap_apply, z₀, hfx0, hfy0])
  have hx₁ : HasFDerivAt (fun z ↦ (corrugated3DMap fx fy ε (τ z) z).1.1)
      (dX + τ₀ • (dVX + (dVX + (2 * ε * hxx) • (dX + τ₀ • dVX)))) z₀ := by
    have heq : (fun z ↦ (corrugated3DMap fx fy ε (τ z) z).1.1) = fun z ↦
        z.1.1 + τ z * (z.2.1 + (corrugated3DMap fx fy ε (τ z) z).2.1 *
          (Real.sqrt (1 - z.2.1 ^ 2 - z.2.2 ^ 2) /
            Real.sqrt (1 - (corrugated3DMap fx fy ε (τ z) z).2.1 ^ 2 -
              (corrugated3DMap fx fy ε (τ z) z).2.2 ^ 2))) := by
      funext ⟨⟨x, y⟩, ⟨vx, vy⟩⟩; simp only [corrugated3DMap_apply]
    rw [heq]
    have hterm := hx.fun_add (hτ.fun_mul (hvx.fun_add (hvx₁.fun_mul hratio)))
    refine hterm.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [corrugated3DMap_apply, z₀, τ₀, hfx0, hfy0, dX, dVX]
  have hy₁ : HasFDerivAt (fun z ↦ (corrugated3DMap fx fy ε (τ z) z).1.2)
      (dY + τ₀ • (dVY + (dVY + (2 * ε * hyy) • (dY + τ₀ • dVY)))) z₀ := by
    have heq : (fun z ↦ (corrugated3DMap fx fy ε (τ z) z).1.2) = fun z ↦
        z.1.2 + τ z * (z.2.2 + (corrugated3DMap fx fy ε (τ z) z).2.2 *
          (Real.sqrt (1 - z.2.1 ^ 2 - z.2.2 ^ 2) /
            Real.sqrt (1 - (corrugated3DMap fx fy ε (τ z) z).2.1 ^ 2 -
              (corrugated3DMap fx fy ε (τ z) z).2.2 ^ 2))) := by
      funext ⟨⟨x, y⟩, ⟨vx, vy⟩⟩; simp only [corrugated3DMap_apply]
    rw [heq]
    have hterm := hy.fun_add (hτ.fun_mul (hvy.fun_add (hvy₁.fun_mul hratio)))
    refine hterm.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [corrugated3DMap_apply, z₀, τ₀, hfx0, hfy0, dY, dVY]
  refine ((hx₁.prodMk hy₁).prodMk (hvx₁.prodMk hvy₁)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨⟨dx, dy⟩, ⟨dvx, dvy⟩⟩ ↦ ?_)
  ext <;> simp [prod4DMatrixCLM_apply, diagSumBlocks_def, critBlockMat_def, dX, dY, dVX, dVY] <;>
    ring

private lemma hasFDerivAt_cosSurf3DX_crit {xc yc : ℝ} (hsx : Real.sin xc = 0)
    (hsy : Real.sin yc = 0) :
    HasFDerivAt cosSurf3DX
      ((-Real.cos xc * Real.cos yc) • ContinuousLinearMap.fst ℝ ℝ ℝ) (xc, yc) := by
  have h1 := (Real.hasDerivAt_sin xc).neg.comp_hasFDerivAt (xc, yc)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (xc, yc)))
  have h2 := (Real.hasDerivAt_cos yc).comp_hasFDerivAt (xc, yc)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (xc, yc)))
  have heq : cosSurf3DX = fun p : ℝ × ℝ ↦ -Real.sin p.1 * Real.cos p.2 := by
    ext p; exact cosSurf3DX_def p
  rw [heq]
  refine (h1.fun_mul h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [hsx, hsy]; ring

private lemma hasFDerivAt_cosSurf3DY_crit {xc yc : ℝ} (hsx : Real.sin xc = 0)
    (hsy : Real.sin yc = 0) :
    HasFDerivAt cosSurf3DY
      ((-Real.cos xc * Real.cos yc) • ContinuousLinearMap.snd ℝ ℝ ℝ) (xc, yc) := by
  have h1 := (Real.hasDerivAt_cos xc).neg.comp_hasFDerivAt (xc, yc)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (xc, yc)))
  have h2 := (Real.hasDerivAt_sin yc).comp_hasFDerivAt (xc, yc)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (xc, yc)))
  have heq : cosSurf3DY = fun p : ℝ × ℝ ↦ -Real.cos p.1 * Real.sin p.2 := by
    ext p; exact cosSurf3DY_def p
  rw [heq]
  refine (h1.fun_mul h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [hsx, hsy]; ring

/-- 4D Fréchet derivative of `cosWaveguide3D` at any elliptic critical point `((xc, yc), (0, 0))`
equals the decoupled symplectic block `diagSumBlocks (cosEllipticMatrix ε) (cosEllipticMatrix ε)`
(`eq32`), with both blocks in `Sp(1, ℝ)` and `sin²(ω/2) = ε (1 + ε)`. -/
theorem hasFDerivAt_cosWaveguide3D_elliptic {ε xc yc : ℝ} {τ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hsx : Real.sin xc = 0) (hsy : Real.sin yc = 0) (hcc : Real.cos xc * Real.cos yc = 1)
    (hroot : ∀ᶠ z in 𝓝 ((xc, yc), (0, 0)),
      transitEq3D cosSurf3D ε z.1.1 z.1.2 z.2.1 z.2.2 (τ z) = 0)
    (hcont : ContinuousAt τ ((xc, yc), (0, 0))) :
    HasFDerivAt (fun z ↦ cosWaveguide3D ε (τ z) z)
      (prod4DMatrixCLM (diagSumBlocks (cosEllipticMatrix ε) (cosEllipticMatrix ε)))
      ((xc, yc), (0, 0)) ∧
      diagSumBlocks (cosEllipticMatrix ε) (cosEllipticMatrix ε) ∈
        Matrix.symplecticGroup (Fin 2) ℝ := by
  have hτ0 : τ ((xc, yc), (0, 0)) = 1 + ε :=
    ((cosSurf3D_elliptic_fixed hsx hsy hcc ε (τ ((xc, yc), (0, 0)))).2.2.2.2.1).mp
      hroot.self_of_nhds
  have hcrit := hasFDerivAt_corrugated3DMap_crit (f := cosSurf3D) (fx := cosSurf3DX)
    (fy := cosSurf3DY) (ε := ε) (xc := xc) (yc := yc) (hxx := -1) (hyy := -1)
    (hasStrictFDerivAt_cosSurf3D (xc, yc)) (by simp [hsx]) (by simp [hsy])
    (by simpa [hcc, neg_mul] using hasFDerivAt_cosSurf3DX_crit hsx hsy)
    (by simpa [hcc, neg_mul] using hasFDerivAt_cosSurf3DY_crit hsx hsy)
    hroot hcont
  dsimp only at hcrit
  rw [hτ0] at hcrit
  have hmat : critBlockMat (ε * (-1)) (1 + ε) = cosEllipticMatrix ε := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hmat] at hcrit
  have heq : (fun z ↦ cosWaveguide3D ε (τ z) z) =
      fun z ↦ corrugated3DMap cosSurf3DX cosSurf3DY ε (τ z) z :=
    funext fun z ↦ cosWaveguide3D_def ε (τ z) z
  rw [heq]
  exact ⟨hcrit, diagSumBlocks_mem_symplecticGroup_iff.mpr
    ⟨cosEllipticMatrix_mem_symplecticGroup ε, cosEllipticMatrix_mem_symplecticGroup ε⟩⟩

/-- 4D Fréchet derivative of `cosWaveguide3D` at any hyperbolic critical point `((xc, yc), (0, 0))`
equals the decoupled symplectic block `diagSumBlocks (cosHyperbolicMatrix ε)
(cosHyperbolicMatrix ε)`. -/
theorem hasFDerivAt_cosWaveguide3D_hyperbolic {ε xc yc : ℝ} {τ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hsx : Real.sin xc = 0) (hsy : Real.sin yc = 0) (hcc : Real.cos xc * Real.cos yc = -1)
    (hroot : ∀ᶠ z in 𝓝 ((xc, yc), (0, 0)),
      transitEq3D cosSurf3D ε z.1.1 z.1.2 z.2.1 z.2.2 (τ z) = 0)
    (hcont : ContinuousAt τ ((xc, yc), (0, 0))) :
    HasFDerivAt (fun z ↦ cosWaveguide3D ε (τ z) z)
      (prod4DMatrixCLM (diagSumBlocks (cosHyperbolicMatrix ε) (cosHyperbolicMatrix ε)))
      ((xc, yc), (0, 0)) ∧
      diagSumBlocks (cosHyperbolicMatrix ε) (cosHyperbolicMatrix ε) ∈
        Matrix.symplecticGroup (Fin 2) ℝ := by
  have hτ0 : τ ((xc, yc), (0, 0)) = 1 - ε :=
    ((cosSurf3D_hyperbolic_fixed hsx hsy hcc ε (τ ((xc, yc), (0, 0)))).2.2.2.2.1).mp
      hroot.self_of_nhds
  have hcrit := hasFDerivAt_corrugated3DMap_crit (f := cosSurf3D) (fx := cosSurf3DX)
    (fy := cosSurf3DY) (ε := ε) (xc := xc) (yc := yc) (hxx := 1) (hyy := 1)
    (hasStrictFDerivAt_cosSurf3D (xc, yc)) (by simp [hsx]) (by simp [hsy])
    (by simpa [hcc, neg_mul] using hasFDerivAt_cosSurf3DX_crit hsx hsy)
    (by simpa [hcc, neg_mul] using hasFDerivAt_cosSurf3DY_crit hsx hsy)
    hroot hcont
  dsimp only at hcrit
  rw [hτ0] at hcrit
  have hmat : critBlockMat (ε * 1) (1 - ε) = cosHyperbolicMatrix ε := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hmat] at hcrit
  have heq : (fun z ↦ cosWaveguide3D ε (τ z) z) =
      fun z ↦ corrugated3DMap cosSurf3DX cosSurf3DY ε (τ z) z :=
    funext fun z ↦ cosWaveguide3D_def ε (τ z) z
  rw [heq]
  exact ⟨hcrit, diagSumBlocks_mem_symplecticGroup_iff.mpr
    ⟨cosHyperbolicMatrix_mem_symplecticGroup ε, cosHyperbolicMatrix_mem_symplecticGroup ε⟩⟩

/-- Non-degenerate anisotropic profile `f(x, y) = cos x + A cos y` (`L1002`). -/
noncomputable def anisoCosSurf3D (A : ℝ) (p : ℝ × ℝ) : ℝ := Real.cos p.1 + A * Real.cos p.2

/-- At `(0, 0)`, `anisoCosSurf3D A` has transit time `τ₀ = 1 + ε (1 + A)` and its 4D tangent map
splits into two `Sp(1, ℝ)` blocks with unequal traces (`2 (1 - 2 ε τ₀) ≠ 2 (1 - 2 ε A τ₀)`)
whenever `A ≠ 1`, `ε ≠ 0`, and `1 + ε (1 + A) ≠ 0`, removing the frequency degeneracy (`L1002`). -/
theorem hasFDerivAt_anisoCos3D_zero {ε A : ℝ} {τ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hroot : ∀ᶠ z in 𝓝 ((0, 0), (0, 0)),
      transitEq3D (anisoCosSurf3D A) ε z.1.1 z.1.2 z.2.1 z.2.2 (τ z) = 0)
    (hcont : ContinuousAt τ ((0, 0), (0, 0))) :
    let τ₀ := 1 + ε * (1 + A)
    let bx := critBlockMat (-ε) τ₀; let byy := critBlockMat (-(ε * A)) τ₀
    HasFDerivAt (fun z ↦ corrugated3DMap (fun p ↦ -Real.sin p.1)
        (fun p ↦ -(A * Real.sin p.2)) ε (τ z) z)
      (prod4DMatrixCLM (diagSumBlocks bx byy)) ((0, 0), (0, 0)) ∧
      diagSumBlocks bx byy ∈ Matrix.symplecticGroup (Fin 2) ℝ ∧
      bx.trace = 2 * (1 - 2 * ε * τ₀) ∧ byy.trace = 2 * (1 - 2 * ε * A * τ₀) ∧
      (ε ≠ 0 → A ≠ 1 → τ₀ ≠ 0 → bx.trace ≠ byy.trace) := by
  have hτ0 : τ ((0, 0), (0, 0)) = 1 + ε * (1 + A) := by
    have h0 := hroot.self_of_nhds
    simp only [transitEq3D_def, anisoCosSurf3D, mul_zero, add_zero, Real.cos_zero, mul_one,
      zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_one] at h0
    linarith
  have hf : HasStrictFDerivAt (anisoCosSurf3D A)
      ((-Real.sin (0 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(A * Real.sin (0 : ℝ))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    have heq : anisoCosSurf3D A = fun p : ℝ × ℝ ↦ Real.cos p.1 + A * Real.cos p.2 := rfl
    rw [heq]
    have h1 := (Real.hasStrictDerivAt_cos 0).comp_hasStrictFDerivAt (0, 0)
      (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0)))
    have h2 := ((Real.hasStrictDerivAt_cos 0).const_mul A).comp_hasStrictFDerivAt (0, 0)
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0)))
    refine (h1.fun_add h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp
  have hfx : HasFDerivAt (fun p : ℝ × ℝ ↦ -Real.sin p.1)
      ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
    have hd := (Real.hasDerivAt_sin 0).neg.comp_hasFDerivAt (0, 0)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0)))
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp
  have hfy : HasFDerivAt (fun p : ℝ × ℝ ↦ -(A * Real.sin p.2))
      ((-A : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    have hd := ((Real.hasDerivAt_sin 0).const_mul A).neg.comp_hasFDerivAt (0, 0)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0)))
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp
  have hcrit := hasFDerivAt_corrugated3DMap_crit hf (by simp) (by simp) hfx hfy hroot hcont
  dsimp only at hcrit
  rw [hτ0] at hcrit
  have hbx : critBlockMat (ε * (-1)) (1 + ε * (1 + A)) =
      critBlockMat (-ε) (1 + ε * (1 + A)) := by congr 1; ring
  have hby : critBlockMat (ε * (-A)) (1 + ε * (1 + A)) =
      critBlockMat (-(ε * A)) (1 + ε * (1 + A)) := by congr 1; ring
  rw [hbx, hby] at hcrit
  refine ⟨hcrit, diagSumBlocks_mem_symplecticGroup_iff.mpr
      ⟨critBlockMat_mem_symplecticGroup _ _, critBlockMat_mem_symplecticGroup _ _⟩, ?_, ?_, ?_⟩
  · simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, critBlockMat_def]; ring
  · simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, critBlockMat_def]; ring
  · intro hε hA hτne htr
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, critBlockMat_def, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply] at htr
    have hfac : ε * (1 - A) * (1 + ε * (1 + A)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with rfl | h1'
      · exact hε rfl
      · exact hA (sub_eq_zero.mp h1').symm
    · exact hτne h2

/-- Transverse `(y, v_y)` `2 × 2` tangent block along the `y = v_y = 0` invariant plane (`L1050`–
`L1060`), proven below to lie in `Sp(1, ℝ)` identically. -/
noncomputable def sliceYBlock3D (ε τ x vx : ℝ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  let qx := x + τ * vx; let vz := Real.sqrt (1 - vx ^ 2)
  let fx := -Real.sin qx; let fyy := -Real.cos qx
  let den := 1 + ε ^ 2 * fx ^ 2; let s := ε * fx * vx - vz
  let vx₁ := vx - 2 * (ε * fx) * s / den; let vz₁ := Real.sqrt (1 - vx₁ ^ 2)
  let c := -2 * ε * fyy * s / den
  let d := 1 + τ * c
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ 1 + τ * (vz / vz₁) * c)
    (Matrix.of fun _ _ ↦ τ * (1 + (vz / vz₁) * d))
    (Matrix.of fun _ _ ↦ c) (Matrix.of fun _ _ ↦ d)

theorem sliceYBlock3D_det_eq_one (ε τ x vx : ℝ) :
    (sliceYBlock3D ε τ x vx).det = 1 := by
  rw [← Matrix.det_reindex_self (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2), Matrix.det_fin_two]
  have h0 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = Sum.inl 0 := rfl
  have h1 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = Sum.inr 0 := rfl
  simp [Matrix.reindex_apply, h0, h1, sliceYBlock3D]; ring

theorem sliceYBlock3D_mem_symplecticGroup (ε τ x vx : ℝ) :
    sliceYBlock3D ε τ x vx ∈ Matrix.symplecticGroup (Fin 1) ℝ :=
  mem_symplecticGroup_fin_one_iff_det_eq_one.mpr (sliceYBlock3D_det_eq_one ε τ x vx)

/-- Along any point `((x₀, 0), (v₀, 0))` of the `y = v_y = 0` invariant plane with `|v₀| < 1` and
downward reflection, the 4D Fréchet derivative of `cosWaveguide3D` splits block-diagonally into
the 2D tangent matrix `corrugated2DJacobian` and the symplectic transverse block `sliceYBlock3D`,
which is strictly nonzero (`E_L^2(4D) ≥ E_L^2(2D) + 2 > E_L^2(2D)`, `L1050`–`L1060`). -/
theorem hasFDerivAt_cosWaveguide3D_y_zero_slice {ε x₀ v₀ : ℝ} {τ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hv₀ : |v₀| < 1)
    (hdown : reflectedVel2D (fun u ↦ -Real.sin u) ε (τ ((x₀, 0), (v₀, 0))) x₀ v₀ 1 < 0)
    (hroot : ∀ᶠ z in 𝓝 ((x₀, 0), (v₀, 0)),
      transitEq3D cosSurf3D ε z.1.1 z.1.2 z.2.1 z.2.2 (τ z) = 0)
    (hcont : ContinuousAt τ ((x₀, 0), (v₀, 0))) :
    let τ₀ := τ ((x₀, 0), (v₀, 0))
    let A := corrugated2DJacobian (fun u ↦ -Real.sin u) (fun u ↦ -Real.cos u) ε τ₀ (x₀, v₀)
    let B := sliceYBlock3D ε τ₀ x₀ v₀
    HasFDerivAt (fun z ↦ cosWaveguide3D ε (τ z) z)
      (prod4DMatrixCLM (diagSumBlocks A B)) ((x₀, 0), (v₀, 0)) ∧
      diagSumBlocks A B ∈ Matrix.symplecticGroup (Fin 2) ℝ ∧
      lyapunovErrorSq A + 2 ≤ lyapunovErrorSq (diagSumBlocks A B) ∧
      lyapunovErrorSq A < lyapunovErrorSq (diagSumBlocks A B) := by
  dsimp only
  set z₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((x₀, 0), (v₀, 0)); set τ₀ := τ z₀
  set A := corrugated2DJacobian (fun u ↦ -Real.sin u) (fun u ↦ -Real.cos u) ε τ₀ (x₀, v₀)
  set B := sliceYBlock3D ε τ₀ x₀ v₀
  let dX : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let dY : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let dVX : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  let dVY : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  obtain ⟨hv₁, hnondeg_pos⟩ := abs_corrugated2DMap_vel_lt_one_of_downward hv₀ hdown
  have hv0_sq : v₀ ^ 2 + (0 : ℝ) ^ 2 < 1 := by
    simpa using (sq_lt_one_iff_abs_lt_one v₀).mpr hv₀
  have hnondeg3D : Real.sqrt (1 - v₀ ^ 2 - (0 : ℝ) ^ 2) -
      ε * (v₀ * cosSurf3DX (x₀ + τ₀ * v₀, 0 + τ₀ * 0) +
        0 * cosSurf3DY (x₀ + τ₀ * v₀, 0 + τ₀ * 0)) ≠ 0 := by
    simpa [cosSurf3DX_apply, mul_assoc] using hnondeg_pos.ne'
  have hτ_raw := hasStrictFDerivAt_transitTime3D (f := cosSurf3D) (fx := cosSurf3DX)
    (fy := cosSurf3DY) hv0_sq (hasStrictFDerivAt_cosSurf3D _) hroot hcont hnondeg3D
  set vz₀ := Real.sqrt (1 - v₀ ^ 2); set qx := x₀ + τ₀ * v₀
  set fp := -Real.sin qx; set fpp := -Real.cos qx
  set denom := vz₀ - ε * v₀ * fp
  set τx := (ε * fp) / denom; set τv := (ε * τ₀ * fp + τ₀ * v₀ / vz₀) / denom
  have hx : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1.1) dX z₀ := dX.hasFDerivAt
  have hy : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1.2) dY z₀ := dY.hasFDerivAt
  have hvx : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.1) dVX z₀ := dVX.hasFDerivAt
  have hvy : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.2) dVY z₀ := dVY.hasFDerivAt
  have hτ : HasFDerivAt τ (τx • dX + τv • dVX) z₀ := by
    refine hτ_raw.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [τx, τv, denom, vz₀, qx, fp, cosSurf3DX_apply, cosSurf3DY_apply, z₀, τ₀, dX, dVX]
    ring
  have hqx_hit : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1.1 + τ z * z.2.1)
      ((1 + v₀ * τx) • dX + (τ₀ + v₀ * τv) • dVX) z₀ := by
    refine (hx.fun_add (hτ.fun_mul hvx)).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [z₀, τ₀, dX, dVX]; ring
  have hqy_hit : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1.2 + τ z * z.2.2)
      (dY + τ₀ • dVY) z₀ := by
    refine (hy.fun_add (hτ.fun_mul hvy)).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    dsimp only [z₀, τ₀]; simp
  have hfx : HasFDerivAt (fun z ↦ cosSurf3DX (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2))
      (fpp • ((1 + v₀ * τx) • dX + (τ₀ + v₀ * τv) • dVX)) z₀ := by
    have heq : (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
        cosSurf3DX (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2)) =
        fun z ↦ -Real.sin (z.1.1 + τ z * z.2.1) * Real.cos (z.1.2 + τ z * z.2.2) := by
      funext z; exact cosSurf3DX_def _
    rw [heq]
    have h1 := (Real.hasDerivAt_sin qx).neg.comp_hasFDerivAt z₀ hqx_hit
    have h2 := (Real.hasDerivAt_cos (z₀.1.2 + τ z₀ * z₀.2.2)).comp_hasFDerivAt z₀ hqy_hit
    refine (h1.fun_mul h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [z₀, τ₀, qx, fpp, dX, dVX]
  have hfy : HasFDerivAt (fun z ↦ cosSurf3DY (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2))
      (fpp • (dY + τ₀ • dVY)) z₀ := by
    have heq : (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
        cosSurf3DY (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2)) =
        fun z ↦ -Real.cos (z.1.1 + τ z * z.2.1) * Real.sin (z.1.2 + τ z * z.2.2) := by
      funext z; exact cosSurf3DY_def _
    rw [heq]
    have h1 := (Real.hasDerivAt_cos qx).neg.comp_hasFDerivAt z₀ hqx_hit
    have h2 := (Real.hasDerivAt_sin (z₀.1.2 + τ z₀ * z₀.2.2)).comp_hasFDerivAt z₀ hqy_hit
    refine (h1.fun_mul h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [z₀, τ₀, qx, fpp, dY, dVY]
  have hw0_pos : 0 < 1 - v₀ ^ 2 := by nlinarith [abs_lt.mp hv₀]
  have hvz0_pos : 0 < vz₀ := Real.sqrt_pos.mpr hw0_pos
  have hvz : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ Real.sqrt (1 - z.2.1 ^ 2 - z.2.2 ^ 2))
      ((-v₀ / vz₀) • dVX) z₀ := by
    have hrad := ((hasFDerivAt_const (1 : ℝ) z₀).fun_sub (hvx.pow 2)).fun_sub (hvy.pow 2)
    refine (hrad.sqrt (by simpa [z₀] using hw0_pos.ne')).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [z₀, vz₀, dVX]; ring
  have hden_pos : 0 < 1 + ε ^ 2 * fp ^ 2 := by positivity
  set den := 1 + ε ^ 2 * fp ^ 2
  have hden_eval : 1 + ε ^ 2 *
      (cosSurf3DX (z₀.1.1 + τ z₀ * z₀.2.1, z₀.1.2 + τ z₀ * z₀.2.2) ^ 2 +
        cosSurf3DY (z₀.1.1 + τ z₀ * z₀.2.1, z₀.1.2 + τ z₀ * z₀.2.2) ^ 2) = den := by
    simp [z₀, τ₀, qx, fp, cosSurf3DX_apply, cosSurf3DY_apply, den]
  set dqx := (1 + v₀ * τx) • dX + (τ₀ + v₀ * τv) • dVX
  have hden : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ 1 + ε ^ 2 *
      (cosSurf3DX (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) ^ 2 +
        cosSurf3DY (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) ^ 2))
      ((2 * ε ^ 2 * fp * fpp) • dqx) z₀ := by
    have hsum := ((hfx.pow 2).fun_add (hfy.pow 2)).const_mul (ε ^ 2) |>.const_add 1
    refine hsum.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [z₀, τ₀, qx, fp, cosSurf3DX_apply, cosSurf3DY_apply, dqx]; ring
  set s := ε * fp * v₀ - vz₀
  have hs : HasFDerivAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ε * cosSurf3DX (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) * z.2.1 +
        ε * cosSurf3DY (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) * z.2.2 -
          Real.sqrt (1 - z.2.1 ^ 2 - z.2.2 ^ 2))
      ((ε * v₀ * fpp) • dqx + (ε * fp + v₀ / vz₀) • dVX) z₀ := by
    have h1 := ((hfx.const_mul ε).fun_mul hvx).fun_add ((hfy.const_mul ε).fun_mul hvy) |>.fun_sub
      hvz
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [z₀, τ₀, qx, fp, cosSurf3DX_apply, cosSurf3DY_apply, dqx, dVX]; ring
  have hvx₁ : HasFDerivAt (fun z ↦ (cosWaveguide3D ε (τ z) z).2.1)
      ((A (Sum.inr 0) (Sum.inl 0)) • dX + (A (Sum.inr 0) (Sum.inr 0)) • dVX) z₀ := by
    have heq : (fun z ↦ (cosWaveguide3D ε (τ z) z).2.1) = fun z ↦
        z.2.1 - 2 * (ε * cosSurf3DX (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2)) *
          (ε * cosSurf3DX (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) * z.2.1 +
            ε * cosSurf3DY (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) * z.2.2 -
              Real.sqrt (1 - z.2.1 ^ 2 - z.2.2 ^ 2)) /
          (1 + ε ^ 2 * (cosSurf3DX (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) ^ 2 +
            cosSurf3DY (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) ^ 2)) := by
      funext ⟨⟨x, y⟩, ⟨vx, vy⟩⟩; simp only [cosWaveguide3D_apply, corrugated3DMap_apply]
    rw [heq]
    have hdiv := hasFDerivAt_fun_div (((hfx.const_mul ε).const_mul 2).fun_mul hs) hden
      (hden_eval.symm ▸ hden_pos.ne')
    refine (hvx.fun_sub hdiv).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, dqx, z₀, τ₀,
      cosSurf3DX_apply, cosSurf3DY_apply, mul_zero, add_zero, zero_pow two_ne_zero, sub_zero,
      corrugated2DJacobian_inr_inl, corrugated2DJacobian_inr_inr, A, τx, τv, denom, vz₀, fp, fpp,
      qx, dX, dVX, Real.sin_zero, Real.cos_zero, mul_one]
    field_simp [hden_pos.ne', hvz0_pos.ne', hnondeg_pos.ne']; ring
  have hvy₁ : HasFDerivAt (fun z ↦ (cosWaveguide3D ε (τ z) z).2.2)
      ((B (Sum.inr 0) (Sum.inl 0)) • dY + (B (Sum.inr 0) (Sum.inr 0)) • dVY) z₀ := by
    have heq : (fun z ↦ (cosWaveguide3D ε (τ z) z).2.2) = fun z ↦
        z.2.2 - 2 * (ε * cosSurf3DY (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2)) *
          (ε * cosSurf3DX (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) * z.2.1 +
            ε * cosSurf3DY (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) * z.2.2 -
              Real.sqrt (1 - z.2.1 ^ 2 - z.2.2 ^ 2)) /
          (1 + ε ^ 2 * (cosSurf3DX (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) ^ 2 +
            cosSurf3DY (z.1.1 + τ z * z.2.1, z.1.2 + τ z * z.2.2) ^ 2)) := by
      funext ⟨⟨x, y⟩, ⟨vx, vy⟩⟩; simp only [cosWaveguide3D_apply, corrugated3DMap_apply]
    rw [heq]
    have hdiv := hasFDerivAt_fun_div (((hfy.const_mul ε).const_mul 2).fun_mul hs) hden
      (hden_eval.symm ▸ hden_pos.ne')
    refine (hvy.fun_sub hdiv).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, z₀, τ₀,
      cosSurf3DX_apply, cosSurf3DY_apply, mul_zero, add_zero, zero_pow two_ne_zero, sub_zero,
      B, sliceYBlock3D, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
      fp, fpp, qx, vz₀, dY, dVY, Real.sin_zero, Real.cos_zero, mul_one]
    ring
  set vx₁ := v₀ - 2 * (ε ^ 2 * fp ^ 2 * v₀ - ε * fp * vz₀) / (1 + ε ^ 2 * fp ^ 2)
  have hv₁' : |vx₁| < 1 := by
    simpa only [corrugated2DMap_apply, qx, fp, vz₀] using hv₁
  have hw1_pos : 0 < 1 - vx₁ ^ 2 := by nlinarith [abs_lt.mp hv₁']
  set vz₁ := Real.sqrt (1 - vx₁ ^ 2)
  have hvz1_pos : 0 < vz₁ := Real.sqrt_pos.mpr hw1_pos
  have hvx₁_pt : (cosWaveguide3D ε (τ z₀) z₀).2.1 = vx₁ := by
    rw [show z₀ = ((x₀, 0), (v₀, 0)) from rfl, cosWaveguide3D_y_zero]
    dsimp only; rw [cosWaveguide2D_apply, corrugated2DMap_apply]
  have hvy₁_pt : (cosWaveguide3D ε (τ z₀) z₀).2.2 = 0 := by
    rw [show z₀ = ((x₀, 0), (v₀, 0)) from rfl, cosWaveguide3D_y_zero]
  have hvz₁ : HasFDerivAt (fun z ↦ Real.sqrt (1 - (cosWaveguide3D ε (τ z) z).2.1 ^ 2 -
      (cosWaveguide3D ε (τ z) z).2.2 ^ 2))
      ((-vx₁ / vz₁) • ((A (Sum.inr 0) (Sum.inl 0)) • dX +
        (A (Sum.inr 0) (Sum.inr 0)) • dVX)) z₀ := by
    have hrad := ((hasFDerivAt_const (1 : ℝ) z₀).fun_sub (hvx₁.pow 2)).fun_sub (hvy₁.pow 2)
    refine (hrad.sqrt (by rw [hvx₁_pt, hvy₁_pt]; simpa using hw1_pos.ne')).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ ?_)
    rw [hvx₁_pt, hvy₁_pt]; simp [vz₁]; ring
  have hratio := hasFDerivAt_fun_div hvz hvz₁
    (by rw [hvx₁_pt, hvy₁_pt]; simpa [vz₁] using hvz1_pos.ne')
  have hx₁ : HasFDerivAt (fun z ↦ (cosWaveguide3D ε (τ z) z).1.1)
      ((A (Sum.inl 0) (Sum.inl 0)) • dX + (A (Sum.inl 0) (Sum.inr 0)) • dVX) z₀ := by
    have heq : (fun z ↦ (cosWaveguide3D ε (τ z) z).1.1) = fun z ↦
        z.1.1 + τ z * (z.2.1 + (cosWaveguide3D ε (τ z) z).2.1 *
          (Real.sqrt (1 - z.2.1 ^ 2 - z.2.2 ^ 2) /
            Real.sqrt (1 - (cosWaveguide3D ε (τ z) z).2.1 ^ 2 -
              (cosWaveguide3D ε (τ z) z).2.2 ^ 2))) := by
      funext ⟨⟨x, y⟩, ⟨vx, vy⟩⟩; simp only [cosWaveguide3D_apply, corrugated3DMap_apply]
    rw [heq]
    have hterm := hx.fun_add (hτ.fun_mul (hvx.fun_add (hvx₁.fun_mul hratio)))
    refine hterm.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    have hA11 : A (Sum.inl 0) (Sum.inl 0) =
        1 + (v₀ + vx₁ * vz₀ / vz₁) * τx +
          τ₀ * vz₀ / (1 - vx₁ ^ 2) ^ (3 / 2 : ℝ) * A (Sum.inr 0) (Sum.inl 0) :=
      corrugated2DJacobian_inl_inl _ _ _ _ _ _
    have hA12 : A (Sum.inl 0) (Sum.inr 0) =
        τ₀ + (v₀ + vx₁ * vz₀ / vz₁) * τv +
          τ₀ * vz₀ / (1 - vx₁ ^ 2) ^ (3 / 2 : ℝ) * A (Sum.inr 0) (Sum.inr 0) -
          τ₀ * (v₀ / vz₀) * (vx₁ / vz₁) :=
      corrugated2DJacobian_inl_inr _ _ _ _ _ _
    have h32 : (1 - vx₁ ^ 2) ^ (3 / 2 : ℝ) = vz₁ ^ 3 := by
      have hsq : 1 - vx₁ ^ 2 = vz₁ ^ 2 := (Real.sq_sqrt hw1_pos.le).symm
      calc (1 - vx₁ ^ 2) ^ (3 / 2 : ℝ)
          = (1 - vx₁ ^ 2) ^ ((1 : ℝ) + (1 / 2 : ℝ)) := by norm_num
        _ = (1 - vx₁ ^ 2) * Real.sqrt (1 - vx₁ ^ 2) := by
            rw [Real.rpow_add hw1_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
        _ = vz₁ ^ 2 * vz₁ := congrArg (· * vz₁) hsq
        _ = vz₁ ^ 3 := by ring
    have hsq1 : vz₁ ^ 2 + vx₁ ^ 2 = 1 := by linarith [Real.sq_sqrt hw1_pos.le]
    rw [hA11, hA12, h32]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hvx₁_pt, hvy₁_pt,
      zero_pow two_ne_zero, sub_zero]
    rw [show z₀.2.1 = v₀ from rfl, show z₀.2.2 = 0 from rfl, show τ z₀ = τ₀ from rfl,
      zero_pow two_ne_zero, sub_zero, show Real.sqrt (1 - v₀ ^ 2) = vz₀ from rfl,
      show Real.sqrt (1 - vx₁ ^ 2) = vz₁ from rfl]
    dsimp only [dX, dVX, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
    have halg : ∀ (a₀ b₀ a₁ b₁ t₀ tx tv d₁ d₂ q₁ q₂ : ℝ),
        b₀ ≠ 0 → b₁ ≠ 0 → b₁ ^ 2 + a₁ ^ 2 = 1 →
        q₁ + (t₀ * (q₂ + (a₁ * (b₁⁻¹ * (-a₀ / b₀ * q₂) -
          b₀ / b₁ ^ 2 * (-a₁ / b₁ * (d₁ * q₁ + d₂ * q₂))) +
          b₀ / b₁ * (d₁ * q₁ + d₂ * q₂))) +
          (a₀ + a₁ * (b₀ / b₁)) * (tx * q₁ + tv * q₂)) =
        (1 + (a₀ + a₁ * b₀ / b₁) * tx + t₀ * b₀ / b₁ ^ 3 * d₁) * q₁ +
        (t₀ + (a₀ + a₁ * b₀ / b₁) * tv + t₀ * b₀ / b₁ ^ 3 * d₂ -
          t₀ * (a₀ / b₀) * (a₁ / b₁)) * q₂ := by
      intro a₀ b₀ a₁ b₁ t₀ tx tv d₁ d₂ q₁ q₂ hb0 hb1 hsq
      field_simp [hb0, hb1]; linear_combination (t₀ * b₀ ^ 2 * (d₁ * q₁ + d₂ * q₂)) * hsq
    exact halg v₀ vz₀ vx₁ vz₁ τ₀ τx τv (A (Sum.inr 0) (Sum.inl 0))
      (A (Sum.inr 0) (Sum.inr 0)) p.1.1 p.2.1 hvz0_pos.ne' hvz1_pos.ne' hsq1
  have hy₁ : HasFDerivAt (fun z ↦ (cosWaveguide3D ε (τ z) z).1.2)
      ((B (Sum.inl 0) (Sum.inl 0)) • dY + (B (Sum.inl 0) (Sum.inr 0)) • dVY) z₀ := by
    have heq : (fun z ↦ (cosWaveguide3D ε (τ z) z).1.2) = fun z ↦
        z.1.2 + τ z * (z.2.2 + (cosWaveguide3D ε (τ z) z).2.2 *
          (Real.sqrt (1 - z.2.1 ^ 2 - z.2.2 ^ 2) /
            Real.sqrt (1 - (cosWaveguide3D ε (τ z) z).2.1 ^ 2 -
              (cosWaveguide3D ε (τ z) z).2.2 ^ 2))) := by
      funext ⟨⟨x, y⟩, ⟨vx, vy⟩⟩; simp only [cosWaveguide3D_apply, corrugated3DMap_apply]
    rw [heq]
    have hterm := hy.fun_add (hτ.fun_mul (hvy.fun_add (hvy₁.fun_mul hratio)))
    refine hterm.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    have hvx1_s : v₀ - 2 * (ε * fp) * (ε * fp * v₀ - vz₀) / den = vx₁ := by
      dsimp only [vx₁, den]; ring
    have hvz1_s : Real.sqrt (1 - (v₀ - 2 * (ε * fp) * (ε * fp * v₀ - vz₀) / den) ^ 2) = vz₁ := by
      rw [hvx1_s]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hvx₁_pt, hvy₁_pt,
      zero_pow two_ne_zero, sub_zero]
    rw [show z₀.2.1 = v₀ from rfl, show z₀.2.2 = 0 from rfl, show τ z₀ = τ₀ from rfl,
      zero_pow two_ne_zero, sub_zero, show Real.sqrt (1 - v₀ ^ 2) = vz₀ from rfl,
      show Real.sqrt (1 - vx₁ ^ 2) = vz₁ from rfl]
    dsimp only [B, sliceYBlock3D, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, dY, dVY,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [show x₀ + τ₀ * v₀ = qx from rfl, show -Real.sin qx = fp from rfl,
      show Real.sqrt (1 - v₀ ^ 2) = vz₀ from rfl, show 1 + ε ^ 2 * fp ^ 2 = den from rfl, hvz1_s]
    ring
  have hderiv : HasFDerivAt (fun z ↦ cosWaveguide3D ε (τ z) z)
      (prod4DMatrixCLM (diagSumBlocks A B)) z₀ := by
    refine ((hx₁.prodMk hy₁).prodMk (hvx₁.prodMk hvy₁)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨⟨dx, dy⟩, ⟨dvx, dvy⟩⟩ ↦ ?_)
    ext <;> simp [prod4DMatrixCLM_apply, diagSumBlocks_def, dX, dY, dVX, dVY]
  have hAsp : A ∈ Matrix.symplecticGroup (Fin 1) ℝ := by
    apply corrugated2DJacobian_mem_symplecticGroup _ _ _ _ _ _ hv₀
    simpa [cosWaveguide2D_apply, τ₀] using hdown
  have hBsp : B ∈ Matrix.symplecticGroup (Fin 1) ℝ := sliceYBlock3D_mem_symplecticGroup _ _ _ _
  have hlyap := lyapunovErrorSq_lt_diagSumBlocks_of_symplectic A hBsp
  exact ⟨hderiv, diagSumBlocks_mem_symplecticGroup_iff.mpr ⟨hAsp, hBsp⟩, hlyap.1, hlyap.2⟩

end Cosine3DTangentMaps

end

end Papers.arxiv_2101_04589
