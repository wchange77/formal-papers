module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ragnar Groot Koerkamp, "PtrHash: Minimal
   Perfect Hashing at RAM Throughput", arXiv:2502.15539, https://arxiv.org/abs/2502.15539, DOI:
   https://doi.org/10.4230/LIPIcs.SEA.2025.21. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2502_15539.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PtrHash Bucket Assignment Functions

Formalization of Section 3.3 (*Bucket Assignment Functions*, `main.tex:542–599`) and Figure 2
(`main.tex:545–555`) of Ragnar Groot Koerkamp, *PtrHash: Minimal Perfect Hashing at RAM
Throughput* (`arXiv:2502.15539`).

## Main definitions

- `gammaLinear`: linear bucket function `γ₁(x) = x` (`main.tex:594`).
- `gammaSkew`: FCH/PTHash piecewise-linear 60%/30% skew function (`main.tex:564–567`).
- `gammaOptimal`: PHOBIC optimal bucket function `γ_p(x) = x + (1 - x) · ln(1 - x)`
  (`main.tex:571`).
- `gammaOptimalEps`: slope-bounded optimal function `γ_{p,ε}(x) = x + (1 - ε)(1 - x) ln(1 - x)`
  (`main.tex:580`).
- `gammaQuad`: quadratic 1st-order Taylor approximation `γ₂(x) = x²` (`main.tex:590`).
- `gammaPureCubic`: unregularized 2nd-order Taylor cubic `(x² + x³) / 2` (`main.tex:591`).
- `gammaCubic`: PtrHash regularized cubic `γ₃(x) = (255/256) · (x² + x³)/2 + (1/256) · x`
  (`main.tex:592–593`).

## Main results

- `gammaQuad_eq_taylor1`, `gammaPureCubic_eq_taylor2`, `gammaCubic_eq_eps_taylor2`: exact
  Taylor substitution derivations from `γ_p` and `γ_{p,1/256}`.
- `hasDerivAt_gammaOptimal`, `hasDerivAt_gammaOptimal_zero`, `hasDerivAt_gammaOptimalEps`,
  `deriv_gammaOptimalEps_ge`, `hasDerivAt_gammaCubic`, `deriv_gammaCubic_ge`: exact derivatives
  and lower slope bounds (`0` for `γ_p`, `ε` for `γ_{p,ε}`, `1/256` for `γ₃`).
- `strictMonoOn_*` and `*_mapsTo_Ico`: strict monotonicity and valid `[0, 1) → [0, 1)` mapping
  for all seven bucket functions.
- `gammaOptimal_le_gammaPureCubic_le_gammaQuad_le_gammaLinear` and
  `gammaOptimalEps_le_gammaCubic`: pointwise ordering hierarchy on `[0, 1)`.
- `hi64_self_eq_floor_gammaQuad` and `hi64_self_approx_gammaQuad`: 64-bit fixed-point evaluation
  of `γ₂(x) = x²` via `hi(X · X)` (`main.tex:596–599`).
- `hasDerivAt_inv_bucketFn`: expected bucket size density `(γ⁻¹)'(y) = (γ'(γ⁻¹(y)))⁻¹`
  (Figure 2, `main.tex:554`).
-/

public section

namespace Papers.arxiv_2502_15539

/-! ### Definitions of Bucket Assignment Functions (`main.tex:564–595`) -/

/-- Linear (trivial) bucket assignment function `γ₁(x) := x` (`main.tex:594`). -/
@[expose] def gammaLinear (x : ℝ) : ℝ :=
  x

/-- FCH/PTHash piecewise-linear skew function mapping `[0, 0.6)` linearly to `[0, 0.3)` and
`[0.6, 1)` linearly to `[0.3, 1)` (`main.tex:564–567`, Figure 2). -/
noncomputable def gammaSkew (x : ℝ) : ℝ :=
  if x < (3 : ℝ) / 5 then x / 2 else (3 : ℝ) / 10 + (7 : ℝ) / 4 * (x - (3 : ℝ) / 5)

/-- PHOBIC optimal bucket assignment function `γ_p(x) := x + (1 - x) ln(1 - x)` for target load
factor `α = 1` (`main.tex:571`). -/
noncomputable def gammaOptimal (x : ℝ) : ℝ :=
  x + (1 - x) * Real.log (1 - x)

/-- Slope-regularized PHOBIC bucket assignment function
`γ_{p,ε}(x) := x + (1 - ε)(1 - x) ln(1 - x)` (`main.tex:580`). -/
noncomputable def gammaOptimalEps (ε x : ℝ) : ℝ :=
  x + (1 - ε) * (1 - x) * Real.log (1 - x)

/-- Quadratic bucket assignment function `γ₂(x) := x²` from 1st-order Taylor expansion of
`ln(1 - x)` (`main.tex:590`). -/
@[expose] def gammaQuad (x : ℝ) : ℝ :=
  x ^ 2

/-- Unregularized cubic bucket assignment function `(x² + x³) / 2` from 2nd-order Taylor
expansion of `ln(1 - x)` (`main.tex:591`). -/
@[expose] noncomputable def gammaPureCubic (x : ℝ) : ℝ :=
  (x ^ 2 + x ^ 3) / 2

/-- PtrHash regularized cubic bucket assignment function
`γ₃(x) := (255 / 256) · (x² + x³) / 2 + (1 / 256) · x` with minimum slope `ε = 1 / 2⁸`
(`main.tex:592–593`). -/
@[expose] noncomputable def gammaCubic (x : ℝ) : ℝ :=
  ((255 : ℝ) / 256) * ((x ^ 2 + x ^ 3) / 2) + ((1 : ℝ) / 256) * x

/-! ### Taylor Substitution Identities (`main.tex:588–594`) -/

/-- Replacing `ln(1 - x)` by its 1st-order Taylor approximation `-x` in `γ_p` yields `γ₂(x) = x²`
(`main.tex:588–590`). -/
theorem gammaQuad_eq_taylor1 (x : ℝ) : x + (1 - x) * (-x) = gammaQuad x := by
  dsimp [gammaQuad]
  ring

/-- Replacing `ln(1 - x)` by its 2nd-order Taylor approximation `-x - x²/2` in `γ_p` yields
`(x² + x³) / 2` (`main.tex:590–591`). -/
theorem gammaPureCubic_eq_taylor2 (x : ℝ) :
    x + (1 - x) * (-x - x ^ 2 / 2) = gammaPureCubic x := by
  dsimp [gammaPureCubic]
  ring

/-- Replacing `ln(1 - x)` by `-x - x²/2` in `γ_{p, 1/2⁸}` yields PtrHash's regularized cubic
`γ₃` (`main.tex:580–593`). -/
theorem gammaCubic_eq_eps_taylor2 (x : ℝ) :
    x + (1 - (1 : ℝ) / 256) * (1 - x) * (-x - x ^ 2 / 2) = gammaCubic x := by
  dsimp [gammaCubic]
  ring

/-! ### Boundary Values -/

/-- `γ₁(0) = 0`. -/
@[simp] theorem gammaLinear_zero : gammaLinear 0 = 0 := rfl

/-- `γ₁(1) = 1`. -/
@[simp] theorem gammaLinear_one : gammaLinear 1 = 1 := rfl

/-- `γ_skew(0) = 0`. -/
@[simp] theorem gammaSkew_zero : gammaSkew 0 = 0 := by
  unfold gammaSkew
  norm_num

/-- `γ_skew(0.6) = 0.3` (60% of keys map to the first 30% of buckets, `main.tex:564–566`). -/
theorem gammaSkew_three_fifths : gammaSkew ((3 : ℝ) / 5) = (3 : ℝ) / 10 := by
  unfold gammaSkew
  norm_num

/-- `γ_skew(1) = 1`. -/
@[simp] theorem gammaSkew_one : gammaSkew 1 = 1 := by
  unfold gammaSkew
  norm_num

/-- `γ_p(0) = 0`. -/
@[simp] theorem gammaOptimal_zero : gammaOptimal 0 = 0 := by
  simp [gammaOptimal]

/-- `γ_{p,ε}(0) = 0`. -/
@[simp] theorem gammaOptimalEps_zero (ε : ℝ) : gammaOptimalEps ε 0 = 0 := by
  simp [gammaOptimalEps]

/-- `γ₂(0) = 0`. -/
@[simp] theorem gammaQuad_zero : gammaQuad 0 = 0 := by
  simp [gammaQuad]

/-- `γ₂(1) = 1`. -/
@[simp] theorem gammaQuad_one : gammaQuad 1 = 1 := by
  simp [gammaQuad]

/-- `γ_pureCubic(0) = 0`. -/
@[simp] theorem gammaPureCubic_zero : gammaPureCubic 0 = 0 := by
  simp [gammaPureCubic]

/-- `γ_pureCubic(1) = 1`. -/
@[simp] theorem gammaPureCubic_one : gammaPureCubic 1 = 1 := by
  norm_num [gammaPureCubic]

/-- `γ₃(0) = 0`. -/
@[simp] theorem gammaCubic_zero : gammaCubic 0 = 0 := by
  simp [gammaCubic]

/-- `γ₃(1) = 1`. -/
@[simp] theorem gammaCubic_one : gammaCubic 1 = 1 := by
  norm_num [gammaCubic]

/-! ### Exact Derivatives and Slope Lower Bounds (`main.tex:574–594`) -/

/-- Exact derivative `γ_p'(x) = -ln(1 - x)` on `(-∞, 1)` (`main.tex:571–574`). -/
theorem hasDerivAt_gammaOptimal {x : ℝ} (hx : x < 1) :
    HasDerivAt gammaOptimal (-Real.log (1 - x)) x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
    exact h.congr_deriv (by ring)
  have hdlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - x)) x :=
    hd1.log h1x
  have hdmul : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t))
      ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) x :=
    hd1.mul hdlog
  have hsum := (hasDerivAt_id' x).add hdmul
  have hval : 1 + ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) = -Real.log (1 - x) := by
    field_simp [h1x]
    ring
  exact hsum.congr_deriv hval

/-- The optimal bucket function `γ_p` has derivative `0` at `x = 0` (`main.tex:574`). -/
theorem hasDerivAt_gammaOptimal_zero : HasDerivAt gammaOptimal 0 0 := by
  simpa using hasDerivAt_gammaOptimal (x := 0) (by norm_num)

/-- Exact derivative `γ_{p,ε}'(x) = ε - (1 - ε) ln(1 - x)` on `(-∞, 1)` (`main.tex:578–580`). -/
theorem hasDerivAt_gammaOptimalEps (ε : ℝ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (gammaOptimalEps ε) (ε - (1 - ε) * Real.log (1 - x)) x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
    exact h.congr_deriv (by ring)
  have hdlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - x)) x :=
    hd1.log h1x
  have hdmul : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t))
      ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) x :=
    hd1.mul hdlog
  have hdscale := hdmul.const_mul (1 - ε)
  have hsum := (hasDerivAt_id' x).add hdscale
  have hval :
      1 + (1 - ε) * ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) =
        ε - (1 - ε) * Real.log (1 - x) := by
    field_simp [h1x]
    ring
  have hsum' : HasDerivAt (gammaOptimalEps ε)
      (1 + (1 - ε) * ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x)))) x :=
    hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      dsimp [gammaOptimalEps]
      ring)
  exact hsum'.congr_deriv hval

/-- For `ε ≤ 1` and `x ∈ [0, 1)`, the slope of `γ_{p,ε}` is at least `ε`, with equality at `x = 0`
(`main.tex:578–580`). -/
theorem deriv_gammaOptimalEps_ge {ε x : ℝ} (hε : ε ≤ 1) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ε ≤ ε - (1 - ε) * Real.log (1 - x) := by
  have hlog_le : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  nlinarith

/-- Exact derivative `γ₂'(x) = 2x`. -/
theorem hasDerivAt_gammaQuad (x : ℝ) : HasDerivAt gammaQuad (2 * x) x :=
  (hasDerivAt_pow 2 x).congr_deriv (by ring)

/-- Exact derivative of `(x² + x³) / 2` is `x + (3 / 2) x²`. -/
theorem hasDerivAt_gammaPureCubic (x : ℝ) :
    HasDerivAt gammaPureCubic (x + (3 : ℝ) / 2 * x ^ 2) x := by
  have h2 := hasDerivAt_pow 2 x
  have h3 := hasDerivAt_pow 3 x
  have hsum := (h2.add h3).div_const 2
  exact hsum.congr_deriv (by ring)

/-- Exact derivative of PtrHash's regularized cubic `γ₃` (`main.tex:592–593`). -/
theorem hasDerivAt_gammaCubic (x : ℝ) :
    HasDerivAt gammaCubic (((255 : ℝ) / 256) * (x + (3 : ℝ) / 2 * x ^ 2) + (1 : ℝ) / 256) x := by
  have h1 := (hasDerivAt_gammaPureCubic x).const_mul ((255 : ℝ) / 256)
  have h2 := (hasDerivAt_id' x).const_mul ((1 : ℝ) / 256)
  exact (h1.add h2).congr_deriv (by ring)

/-- The slope of `γ₃` is at least `1 / 2⁸ = 1 / 256` on `[0, ∞)` (`main.tex:581, 592–593`). -/
theorem deriv_gammaCubic_ge {x : ℝ} (hx : 0 ≤ x) :
    (1 : ℝ) / 256 ≤ ((255 : ℝ) / 256) * (x + (3 : ℝ) / 2 * x ^ 2) + (1 : ℝ) / 256 := by
  nlinarith [sq_nonneg x]

/-! ### Strict Monotonicity and `[0, 1) → [0, 1)` Mapping (`main.tex:354, 564–595`) -/

/-- `γ₁` is strictly increasing on `[0, 1)` and maps `[0, 1)` into `[0, 1)`. -/
theorem strictMonoOn_gammaLinear : StrictMonoOn gammaLinear (Set.Ico 0 1) :=
  fun _ _ _ _ h ↦ h

/-- `γ₁` maps `[0, 1)` into `[0, 1)`. -/
theorem gammaLinear_mapsTo_Ico : ∀ x ∈ Set.Ico (0 : ℝ) 1, gammaLinear x ∈ Set.Ico (0 : ℝ) 1 :=
  fun _ hx ↦ hx

/-- `γ_skew` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_gammaSkew : StrictMonoOn gammaSkew (Set.Ico 0 1) := by
  intro x _ y _ hxy
  unfold gammaSkew
  split_ifs with hx hy hy <;> linarith

/-- `γ_skew` maps `[0, 1)` into `[0, 1)`. -/
theorem gammaSkew_mapsTo_Ico : ∀ x ∈ Set.Ico (0 : ℝ) 1, gammaSkew x ∈ Set.Ico (0 : ℝ) 1 := by
  intro x hx
  unfold gammaSkew
  split_ifs with hlt <;> constructor <;> linarith [hx.1, hx.2]

/-- FCH/PTHash skew characterization: `[0, 0.6)` maps into `[0, 0.3)` and `[0.6, 1)` maps into
`[0.3, 1)` (`main.tex:564–567`). -/
theorem gammaSkew_maps_sixty_to_thirty :
    (∀ x ∈ Set.Ico (0 : ℝ) (3 / 5), gammaSkew x ∈ Set.Ico (0 : ℝ) (3 / 10)) ∧
      (∀ x ∈ Set.Ico ((3 : ℝ) / 5) 1, gammaSkew x ∈ Set.Ico ((3 : ℝ) / 10) 1) := by
  constructor
  · intro x hx
    unfold gammaSkew
    split_ifs with hlt
    · constructor <;> linarith [hx.1, hx.2]
    · exact absurd hx.2 hlt
  · intro x hx
    unfold gammaSkew
    split_ifs with hlt
    · linarith [hx.1]
    · constructor <;> linarith [hx.1, hx.2]

/-- `γ₂(x) = x²` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_gammaQuad : StrictMonoOn gammaQuad (Set.Ico 0 1) := by
  intro x hx y hy hxy
  dsimp [gammaQuad]
  nlinarith [hx.1, hy.1]

/-- `γ₂` maps `[0, 1)` into `[0, 1)`. -/
theorem gammaQuad_mapsTo_Ico : ∀ x ∈ Set.Ico (0 : ℝ) 1, gammaQuad x ∈ Set.Ico (0 : ℝ) 1 := by
  intro x hx
  dsimp [gammaQuad]
  exact ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩

/-- `(x² + x³) / 2` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_gammaPureCubic : StrictMonoOn gammaPureCubic (Set.Ico 0 1) := by
  intro x hx y hy hxy
  dsimp [gammaPureCubic]
  have h2 : x ^ 2 < y ^ 2 := by nlinarith [hx.1, hy.1]
  have h3 : x ^ 3 < y ^ 3 := by nlinarith [hx.1, hy.1, sq_nonneg x, sq_nonneg y]
  linarith

/-- `(x² + x³) / 2` maps `[0, 1)` into `[0, 1)`. -/
theorem gammaPureCubic_mapsTo_Ico :
    ∀ x ∈ Set.Ico (0 : ℝ) 1, gammaPureCubic x ∈ Set.Ico (0 : ℝ) 1 := by
  intro x hx
  dsimp [gammaPureCubic]
  have h2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  have h3 : x ^ 3 < 1 := by nlinarith [hx.1, hx.2, sq_nonneg x]
  have h0 : 0 ≤ x ^ 2 + x ^ 3 := by nlinarith [hx.1, sq_nonneg x]
  exact ⟨by linarith, by linarith⟩

/-- `γ₃` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_gammaCubic : StrictMonoOn gammaCubic (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have hpc := strictMonoOn_gammaPureCubic hx hy hxy
  dsimp [gammaCubic, gammaPureCubic] at hpc ⊢
  linarith

/-- `γ₃` maps `[0, 1)` into `[0, 1)`. -/
theorem gammaCubic_mapsTo_Ico : ∀ x ∈ Set.Ico (0 : ℝ) 1, gammaCubic x ∈ Set.Ico (0 : ℝ) 1 := by
  intro x hx
  have hpc := gammaPureCubic_mapsTo_Ico x hx
  dsimp [gammaCubic, gammaPureCubic] at hpc ⊢
  constructor <;> linarith [hx.1, hx.2, hpc.1, hpc.2]

/-- `γ_{p,ε}` is strictly increasing on `[0, 1)` for every `0 ≤ ε ≤ 1`. -/
theorem strictMonoOn_gammaOptimalEps {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    StrictMonoOn (gammaOptimalEps ε) (Set.Ico 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
  · intro x hx
    exact (hasDerivAt_gammaOptimalEps ε hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    rw [(hasDerivAt_gammaOptimalEps ε hx.2).deriv]
    have hlog : Real.log (1 - x) < 0 := Real.log_neg (by linarith [hx.2]) (by linarith [hx.1])
    by_cases h1 : ε = 1
    · subst h1; norm_num
    · have hpos : 0 < 1 - ε := sub_pos.mpr (lt_of_le_of_ne hε1 h1)
      nlinarith

/-- `γ_p` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_gammaOptimal : StrictMonoOn gammaOptimal (Set.Ico 0 1) := by
  have heq : gammaOptimal = gammaOptimalEps 0 := by
    ext x; simp [gammaOptimal, gammaOptimalEps]
  rw [heq]
  exact strictMonoOn_gammaOptimalEps (by norm_num) (by norm_num)

/-- `γ_{p,ε}` maps `[0, 1)` into `[0, 1)` for every `0 ≤ ε ≤ 1`. -/
theorem gammaOptimalEps_mapsTo_Ico {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ x ∈ Set.Ico (0 : ℝ) 1, gammaOptimalEps ε x ∈ Set.Ico (0 : ℝ) 1 := by
  intro x hx
  have hge : 0 ≤ gammaOptimalEps ε x := by
    by_cases hx0 : x = 0
    · subst hx0; simp [gammaOptimalEps]
    · have hpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hlt := strictMonoOn_gammaOptimalEps hε0 hε1
        (Set.left_mem_Ico.mpr zero_lt_one) hx hpos
      simpa [gammaOptimalEps_zero] using hlt.le
  have hlt1 : gammaOptimalEps ε x < 1 := by
    have hlog : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith [hx.2]) (by linarith [hx.1])
    have hprod : 0 ≤ (1 - ε) * (1 - x) := mul_nonneg (by linarith) (by linarith [hx.2])
    dsimp [gammaOptimalEps]
    nlinarith [hx.2, hprod, hlog]
  exact ⟨hge, hlt1⟩

/-- `γ_p` maps `[0, 1)` into `[0, 1)`. -/
theorem gammaOptimal_mapsTo_Ico : ∀ x ∈ Set.Ico (0 : ℝ) 1, gammaOptimal x ∈ Set.Ico (0 : ℝ) 1 := by
  have heq : gammaOptimal = gammaOptimalEps 0 := by
    ext x; simp [gammaOptimal, gammaOptimalEps]
  rw [heq]
  exact gammaOptimalEps_mapsTo_Ico (by norm_num) (by norm_num)

/-! ### Taylor Approximation Hierarchy on `[0, 1)` (`main.tex:588–594`) -/

/-- Second-order logarithmic upper bound `ln(1 - x) ≤ -x - x² / 2` for all `x ∈ [0, 1)`. -/
theorem log_one_sub_le_neg_sub_sq_div_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ -t - t ^ 2 / 2 - Real.log (1 - t)
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (t ^ 2 / (1 - t)) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht.2)
    have hdt : HasDerivAt (fun u : ℝ ↦ -u - u ^ 2 / 2) (-1 - t) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := (hasDerivAt_id' t).neg
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      exact h1.sub h2
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hdlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1 / (1 - t)) t :=
      hd1.log h1t
    have hsub := hdt.sub hdlog
    have hval : -1 - t - -1 / (1 - t) = t ^ 2 / (1 - t) := by
      field_simp [h1t]
      ring
    exact hsub.congr_deriv hval
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      exact (hderiv t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      rw [(hderiv t ⟨ht.1.le, ht.2⟩).deriv]
      exact div_nonneg (sq_nonneg t) (by linarith [ht.2])
  have hg0 : g 0 = 0 := by simp [g]
  have hge := hmono (Set.left_mem_Ico.mpr zero_lt_one) ⟨hx0, hx1⟩ hx0
  dsimp [g] at hge hg0
  linarith

/-- Pointwise ordering hierarchy `γ_p(x) ≤ (x² + x³)/2 ≤ γ₂(x) ≤ γ₁(x)` for all `x ∈ [0, 1)`
(`main.tex:588–594`, Figure 2). -/
theorem gammaOptimal_le_gammaPureCubic_le_gammaQuad_le_gammaLinear {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    gammaOptimal x ≤ gammaPureCubic x ∧
      gammaPureCubic x ≤ gammaQuad x ∧
      gammaQuad x ≤ gammaLinear x := by
  have hlog := log_one_sub_le_neg_sub_sq_div_two hx0 hx1
  refine ⟨?_, ?_, ?_⟩
  · rw [← gammaPureCubic_eq_taylor2, gammaOptimal]
    nlinarith
  · dsimp [gammaPureCubic, gammaQuad]
    nlinarith [sq_nonneg x]
  · dsimp [gammaQuad, gammaLinear]
    nlinarith

/-- Pointwise comparison between the regularized optimal function `γ_{p,1/256}` and PtrHash's
cubic approximation `γ₃` on `[0, 1)` (`main.tex:580–593`). -/
theorem gammaOptimalEps_le_gammaCubic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    gammaOptimalEps ((1 : ℝ) / 256) x ≤ gammaCubic x := by
  have hlog := log_one_sub_le_neg_sub_sq_div_two hx0 hx1
  rw [← gammaCubic_eq_eps_taylor2, gammaOptimalEps]
  have hcoeff : 0 ≤ (1 - (1 : ℝ) / 256) * (1 - x) := by linarith
  nlinarith

/-! ### 64-Bit Fixed-Point Computation and Inverse-Derivative Density (`main.tex:554, 596–599`) -/

/-- Exact 64-bit fixed-point evaluation of `γ₂(x) = x²` via `hi(X · X)` (`main.tex:596–599`). -/
theorem hi64_self_eq_floor_gammaQuad (X : BitVec 64) :
    hi64 X.toNat X.toNat =
      ⌊(2 : ℝ) ^ 64 * gammaQuad ((X.toNat : ℝ) / (2 : ℝ) ^ 64)⌋₊ := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ 64 := by positivity
  have hEq : (2 : ℝ) ^ 64 * gammaQuad ((X.toNat : ℝ) / (2 : ℝ) ^ 64) =
      ((X.toNat * X.toNat : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
    dsimp [gammaQuad]
    push_cast
    field_simp [hpos.ne']
  rw [hEq, hi64_eq_div]
  symm
  rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) hpos.le)]
  have hdiv := Nat.div_add_mod (X.toNat * X.toNat) (2 ^ 64)
  have hmod := Nat.mod_lt (X.toNat * X.toNat) (Nat.two_pow_pos 64)
  constructor
  · rw [le_div_iff₀ hpos]
    have hpow : (2 : ℝ) ^ 64 = ((2 ^ 64 : ℕ) : ℝ) := by norm_num
    rw [hpow, ← Nat.cast_mul]
    exact_mod_cast (by omega : X.toNat * X.toNat / 2 ^ 64 * 2 ^ 64 ≤ X.toNat * X.toNat)
  · rw [div_lt_iff₀ hpos]
    have hpow : (2 : ℝ) ^ 64 = ((2 ^ 64 : ℕ) : ℝ) := by norm_num
    rw [hpow, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_mul]
    have hlt : X.toNat * X.toNat < (X.toNat * X.toNat / 2 ^ 64 + 1) * 2 ^ 64 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact_mod_cast hlt

/-- Fixed-point evaluation of `x²` via `hi(X · X) / 2^64` rounds down with truncation error in
`[0, 2⁻⁶⁴)` (`main.tex:596–599`). -/
theorem hi64_self_approx_gammaQuad (X : BitVec 64) :
    0 ≤ gammaQuad ((X.toNat : ℝ) / (2 : ℝ) ^ 64) -
        (hi64 X.toNat X.toNat : ℝ) / (2 : ℝ) ^ 64 ∧
      gammaQuad ((X.toNat : ℝ) / (2 : ℝ) ^ 64) -
        (hi64 X.toNat X.toNat : ℝ) / (2 : ℝ) ^ 64 < ((2 : ℝ) ^ 64)⁻¹ := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ 64 := by positivity
  have hfloor := hi64_self_eq_floor_gammaQuad X
  have hnonneg : 0 ≤ (2 : ℝ) ^ 64 * gammaQuad ((X.toNat : ℝ) / (2 : ℝ) ^ 64) := by
    dsimp [gammaQuad]
    positivity
  have hle : (hi64 X.toNat X.toNat : ℝ) ≤
      (2 : ℝ) ^ 64 * gammaQuad ((X.toNat : ℝ) / (2 : ℝ) ^ 64) := by
    rw [hfloor]
    exact Nat.floor_le hnonneg
  have hlt : (2 : ℝ) ^ 64 * gammaQuad ((X.toNat : ℝ) / (2 : ℝ) ^ 64) <
      (hi64 X.toNat X.toNat : ℝ) + 1 := by
    rw [hfloor]
    exact Nat.lt_floor_add_one _
  constructor
  · have := (div_le_iff₀ hpos).mpr (by linarith : (hi64 X.toNat X.toNat : ℝ) ≤
      gammaQuad ((X.toNat : ℝ) / (2 : ℝ) ^ 64) * (2 : ℝ) ^ 64)
    linarith
  · have hdiff : gammaQuad ((X.toNat : ℝ) / (2 : ℝ) ^ 64) * (2 : ℝ) ^ 64 -
        (hi64 X.toNat X.toNat : ℝ) < 1 := by linarith
    have hdiv := (div_lt_div_iff_of_pos_right hpos).mpr hdiff
    rw [sub_div, mul_div_cancel_right₀ _ hpos.ne', one_div] at hdiv
    exact hdiv

/-- Expected bucket size density relation (Figure 2, `main.tex:554`): for a differentiable
bucket assignment function `γ` with local inverse `g` (continuous at `y`) and nonzero slope
`d = γ'(g(y))`, the inverse derivative satisfies `(γ⁻¹)'(y) = d⁻¹`. -/
theorem hasDerivAt_inv_bucketFn {γ g : ℝ → ℝ} {y d : ℝ}
    (hγ : HasDerivAt γ d (g y)) (hd : d ≠ 0) (hg_cont : ContinuousAt g y)
    (hinv : ∀ᶠ z in nhds y, γ (g z) = z) :
    HasDerivAt g d⁻¹ y :=
  HasDerivAt.of_local_left_inverse hg_cont hγ hd hinv

/-- For the linear bucket function `γ₁(x) = x`, `bucketFn` reduces exactly to
`hi(B · lo(P · h))` (`main.tex:360–362, 594`). -/
theorem bucketFn_gammaLinear (B P : ℕ) (h : BitVec 64) :
    bucketFn B gammaLinear P h = hi64 B (lo64 P h.toNat) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ 64 := by positivity
  have hEq : (2 : ℝ) ^ 64 * gammaLinear (relPos 64 P h.toNat) = (lo64 P h.toNat : ℝ) := by
    rw [gammaLinear, relPos_eq, mul_div_cancel₀ _ hpos.ne']
  rw [bucketFn_eq, hEq, Nat.floor_natCast]

end Papers.arxiv_2502_15539

end
