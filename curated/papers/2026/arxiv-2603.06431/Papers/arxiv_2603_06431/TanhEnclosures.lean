module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Gründler, Moritz Maibaum, Philipp
   Petersen, "Certified and accurate computation of function space norms of deep neural
   networks", arXiv:2603.06431v2, https://arxiv.org/abs/2603.06431. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.BoxEnclosure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2603_06431.FvalBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hyperbolic Tangent Interval Enclosures and Box Enclosure Helpers

Provides global Lipschitz (`γ = 1`) interval extensions, enclosures, and derivative bounds for
`Real.tanh`, together with box interval enclosure helpers for constant and coordinate-linear
functions, supporting joint non-vacuity witnesses in `arXiv:2603.06431`:

1. Derivatives (`tanhDeriv`, `tanhSecondDeriv`), derivative identities (`hasDerivAt_tanh`,
   `hasDerivAt_tanhDeriv`), monotonicity (`strictMono_tanh`, `monotone_tanh`), smoothness
   (`continuous_tanh`, `contDiff_tanh`), and uniform bounds (`abs_tanh_lt_one`,
   `abs_tanhDeriv_le_one`, `abs_tanhSecondDeriv_le_two`).
2. Global interval extensions, inclusion isotonicity, interval enclosures, and global Lipschitz
   (`IsGlobalIntervalHolder₁ · · 1`) bounds for `Real.tanh` (`tanhIntervalMap`, constant `1`),
   `tanhDeriv` (`tanhDerivIntervalMap`, constant `2`), and `tanhSecondDeriv`
   (`tanhSecondDerivIntervalMap`, constant `8`).
3. Box interval enclosure and box-Lipschitz helpers for constant (`constBoxEnclosure`) and
   coordinate-linear (`coordBoxEnclosure`) scalar functions.
-/

public section

namespace Papers.arxiv_2603_06431

open Set

/-! ### Derivatives, Monotonicity, Regularity, and Bounds for `Real.tanh` -/

/-- First derivative `1 - (Real.tanh x)^2` of `Real.tanh`. -/
@[expose] noncomputable def tanhDeriv (x : ℝ) : ℝ :=
  1 - (Real.tanh x) ^ 2

lemma tanhDeriv_def : tanhDeriv = fun x ↦ 1 - (Real.tanh x) ^ 2 := rfl

lemma tanhDeriv_apply (x : ℝ) : tanhDeriv x = 1 - (Real.tanh x) ^ 2 := rfl

/-- Second derivative `-2 * Real.tanh x * tanhDeriv x` of `Real.tanh`. -/
@[expose] noncomputable def tanhSecondDeriv (x : ℝ) : ℝ :=
  -2 * Real.tanh x * tanhDeriv x

lemma tanhSecondDeriv_def :
    tanhSecondDeriv = fun x ↦ -2 * Real.tanh x * tanhDeriv x := rfl

lemma tanhSecondDeriv_apply (x : ℝ) :
    tanhSecondDeriv x = -2 * Real.tanh x * tanhDeriv x := rfl

/-- `Real.tanh` is strictly monotone on `ℝ`. -/
theorem strictMono_tanh : StrictMono Real.tanh :=
  Real.tanh_strictMono

/-- `Real.tanh` is monotone on `ℝ`. -/
theorem monotone_tanh : Monotone Real.tanh :=
  Real.tanh_strictMono.monotone

/-- `Real.tanh` is continuous on `ℝ`. -/
theorem continuous_tanh : Continuous Real.tanh :=
  Real.continuous_tanh

/-- `Real.tanh` is smooth (`ContDiff ℝ n`) for every regularity order `n`. -/
theorem contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh :=
  Real.contDiff_tanh

/-- `Real.tanh` has derivative `tanhDeriv x = 1 - (Real.tanh x)^2` at every `x : ℝ`. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (tanhDeriv x) x := by
  rw [tanhDeriv_apply, Real.one_sub_tanh_sq]
  exact Real.hasDerivAt_tanh x

/-- `tanhDeriv` has derivative `tanhSecondDeriv x = -2 * Real.tanh x * tanhDeriv x` at every
`x : ℝ`. -/
theorem hasDerivAt_tanhDeriv (x : ℝ) : HasDerivAt tanhDeriv (tanhSecondDeriv x) x := by
  rw [tanhDeriv_def, tanhSecondDeriv_apply]
  have hsq : HasDerivAt (fun t : ℝ ↦ (Real.tanh t) ^ 2)
      ((2 : ℕ) * (Real.tanh x) ^ (2 - 1) * tanhDeriv x) x :=
    (hasDerivAt_tanh x).pow 2
  convert (hasDerivAt_const x (1 : ℝ)).sub hsq using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- Uniform strict bound `|Real.tanh x| < 1`. -/
theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 :=
  Real.abs_tanh_lt_one x

/-- Positivity of the first derivative `0 < tanhDeriv x`. -/
theorem tanhDeriv_pos (x : ℝ) : 0 < tanhDeriv x := by
  rw [tanhDeriv_apply, sub_pos]
  exact Real.tanh_sq_lt_one x

/-- Nonnegativity of the first derivative `0 ≤ tanhDeriv x`. -/
theorem tanhDeriv_nonneg (x : ℝ) : 0 ≤ tanhDeriv x :=
  (tanhDeriv_pos x).le

/-- Upper bound `tanhDeriv x ≤ 1`. -/
theorem tanhDeriv_le_one (x : ℝ) : tanhDeriv x ≤ 1 := by
  rw [tanhDeriv_apply]
  linarith [sq_nonneg (Real.tanh x)]

/-- Uniform bound `|tanhDeriv x| ≤ 1`. -/
theorem abs_tanhDeriv_le_one (x : ℝ) : |tanhDeriv x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [tanhDeriv_nonneg x], tanhDeriv_le_one x⟩

/-- Uniform bound `|tanhSecondDeriv x| ≤ 2`. -/
theorem abs_tanhSecondDeriv_le_two (x : ℝ) : |tanhSecondDeriv x| ≤ 2 := by
  rw [tanhSecondDeriv_apply, abs_mul, abs_mul]
  have h1 : |(-2 : ℝ)| = 2 := by norm_num
  have h2 : |Real.tanh x| ≤ 1 := (abs_tanh_lt_one x).le
  have h3 : |tanhDeriv x| ≤ 1 := abs_tanhDeriv_le_one x
  rw [h1]
  nlinarith [abs_nonneg (Real.tanh x), abs_nonneg (tanhDeriv x)]

/-! ### Global Interval Extensions, Enclosures, and Lipschitz Bounds -/

/-- Endpoint-evaluation interval map `I ↦ [tanh(I.fst), tanh(I.snd)]` for `Real.tanh`. -/
@[expose] noncomputable def tanhIntervalMap : NonemptyInterval ℝ → NonemptyInterval ℝ :=
  monotoneIntervalMap Real.tanh monotone_tanh

lemma tanhIntervalMap_def :
    tanhIntervalMap = monotoneIntervalMap Real.tanh monotone_tanh := rfl

lemma tanhIntervalMap_apply (I : NonemptyInterval ℝ) :
    tanhIntervalMap I = monotoneIntervalMap Real.tanh monotone_tanh I := rfl

@[simp]
lemma tanhIntervalMap_fst (I : NonemptyInterval ℝ) :
    (tanhIntervalMap I).fst = Real.tanh I.fst := rfl

@[simp]
lemma tanhIntervalMap_snd (I : NonemptyInterval ℝ) :
    (tanhIntervalMap I).snd = Real.tanh I.snd := rfl

lemma tanhIntervalMap_length (I : NonemptyInterval ℝ) :
    (tanhIntervalMap I).length = Real.tanh I.snd - Real.tanh I.fst := rfl

/-- `tanhIntervalMap` is a global interval extension of `Real.tanh`. -/
theorem isGlobalIntervalExtension₁_tanhIntervalMap :
    IsGlobalIntervalExtension₁ Real.tanh tanhIntervalMap :=
  (isGlobalIntervalEnclosure₁_monotone monotone_tanh).1

/-- `tanhIntervalMap` is globally inclusion monotonic. -/
theorem isGlobalInclusionMonotonic₁_tanhIntervalMap :
    IsGlobalInclusionMonotonic₁ tanhIntervalMap :=
  (isGlobalIntervalEnclosure₁_monotone monotone_tanh).2.1

/-- `tanhIntervalMap` is a global interval enclosure of `Real.tanh`. -/
theorem isGlobalIntervalEnclosure₁_tanhIntervalMap :
    IsGlobalIntervalEnclosure₁ Real.tanh tanhIntervalMap :=
  (isGlobalIntervalEnclosure₁_monotone monotone_tanh).2.2

/-- Uniform interval norm bound `‖tanhIntervalMap I‖ ≤ 1`. -/
theorem norm_tanhIntervalMap_le (I : NonemptyInterval ℝ) : ‖tanhIntervalMap I‖ ≤ 1 := by
  rw [NonemptyInterval.norm_eq, tanhIntervalMap_fst, tanhIntervalMap_snd]
  exact max_le (abs_tanh_lt_one I.fst).le (abs_tanh_lt_one I.snd).le

/-- `tanhIntervalMap` is globally Lipschitz (`IsGlobalIntervalHolder₁` with constant `1`, exponent
`1`). -/
theorem isGlobalIntervalHolder₁_tanhIntervalMap :
    IsGlobalIntervalHolder₁ tanhIntervalMap 1 1 := by
  refine (isGlobalIntervalHolder₁_iff tanhIntervalMap 1 1).mpr
    ⟨zero_lt_one, ⟨zero_lt_one, le_rfl⟩, fun I ↦ ?_⟩
  rw [one_mul, Real.rpow_one, tanhIntervalMap_length]
  rcases eq_or_lt_of_le I.fst_le_snd with hEq | hLt
  · simp [hEq]
  · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope Real.tanh tanhDeriv hLt
      continuous_tanh.continuousOn (fun t _ ↦ hasDerivAt_tanh t)
    have hlen : 0 < I.snd - I.fst := sub_pos.mpr hLt
    have hderiv_le : tanhDeriv ξ ≤ 1 := tanhDeriv_le_one ξ
    rw [eq_div_iff hlen.ne'] at hslope
    calc Real.tanh I.snd - Real.tanh I.fst
        = tanhDeriv ξ * (I.snd - I.fst) := hslope.symm
      _ ≤ 1 * (I.snd - I.fst) := mul_le_mul_of_nonneg_right hderiv_le hlen.le
      _ = I.snd - I.fst := one_mul _
      _ = I.length := rfl

/-- Natural interval extension `I ↦ [1, 1] - tanhIntervalMap I * tanhIntervalMap I` of
`tanhDeriv`. -/
@[expose] noncomputable def tanhDerivIntervalMap (I : NonemptyInterval ℝ) :
    NonemptyInterval ℝ :=
  NonemptyInterval.pure 1 - tanhIntervalMap I * tanhIntervalMap I

lemma tanhDerivIntervalMap_def :
    tanhDerivIntervalMap =
      fun I ↦ NonemptyInterval.pure 1 - tanhIntervalMap I * tanhIntervalMap I := rfl

lemma tanhDerivIntervalMap_apply (I : NonemptyInterval ℝ) :
    tanhDerivIntervalMap I = NonemptyInterval.pure 1 - tanhIntervalMap I * tanhIntervalMap I := rfl

/-- `tanhDerivIntervalMap` is a global interval extension of `tanhDeriv`. -/
theorem isGlobalIntervalExtension₁_tanhDerivIntervalMap :
    IsGlobalIntervalExtension₁ tanhDeriv tanhDerivIntervalMap := by
  rw [isGlobalIntervalExtension₁_iff]
  intro r
  have hext : tanhIntervalMap (NonemptyInterval.pure r) = NonemptyInterval.pure (Real.tanh r) :=
    (isGlobalIntervalExtension₁_iff Real.tanh tanhIntervalMap).mp
      isGlobalIntervalExtension₁_tanhIntervalMap r
  rw [tanhDerivIntervalMap_apply, hext, NonemptyInterval.pure_mul, NonemptyInterval.smul_pure,
    NonemptyInterval.pure_sub_pure, tanhDeriv_apply, sq]

/-- `tanhDerivIntervalMap` is globally inclusion monotonic. -/
theorem isGlobalInclusionMonotonic₁_tanhDerivIntervalMap :
    IsGlobalInclusionMonotonic₁ tanhDerivIntervalMap := by
  rw [isGlobalInclusionMonotonic₁_iff]
  intro I J hIJ
  have hmono : tanhIntervalMap I ≤ tanhIntervalMap J :=
    (isGlobalInclusionMonotonic₁_iff tanhIntervalMap).mp
      isGlobalInclusionMonotonic₁_tanhIntervalMap I J hIJ
  rw [tanhDerivIntervalMap_apply, tanhDerivIntervalMap_apply]
  exact NonemptyInterval.sub_mono_interval le_rfl (NonemptyInterval.mul_mono_interval hmono hmono)

/-- `tanhDerivIntervalMap` is a global interval enclosure of `tanhDeriv`. -/
theorem isGlobalIntervalEnclosure₁_tanhDerivIntervalMap :
    IsGlobalIntervalEnclosure₁ tanhDeriv tanhDerivIntervalMap :=
  isGlobalIntervalEnclosure₁_of_extension_of_mono
    isGlobalInclusionMonotonic₁_tanhDerivIntervalMap
    isGlobalIntervalExtension₁_tanhDerivIntervalMap

/-- Uniform interval norm bound `‖tanhDerivIntervalMap I‖ ≤ 2`. -/
theorem norm_tanhDerivIntervalMap_le (I : NonemptyInterval ℝ) :
    ‖tanhDerivIntervalMap I‖ ≤ 2 := by
  rw [tanhDerivIntervalMap_apply, sub_eq_add_neg]
  have hsq : ‖tanhIntervalMap I * tanhIntervalMap I‖ ≤ 1 := by
    calc ‖tanhIntervalMap I * tanhIntervalMap I‖
        ≤ ‖tanhIntervalMap I‖ * ‖tanhIntervalMap I‖ := NonemptyInterval.norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_tanhIntervalMap_le I) (norm_tanhIntervalMap_le I)
          (NonemptyInterval.norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc ‖NonemptyInterval.pure (1 : ℝ) + -(tanhIntervalMap I * tanhIntervalMap I)‖
      ≤ ‖NonemptyInterval.pure (1 : ℝ)‖ + ‖-(tanhIntervalMap I * tanhIntervalMap I)‖ :=
        NonemptyInterval.norm_add_le _ _
    _ = 1 + ‖tanhIntervalMap I * tanhIntervalMap I‖ := by
        rw [NonemptyInterval.norm_pure, abs_one, NonemptyInterval.norm_neg]
    _ ≤ 1 + 1 := by linarith
    _ = 2 := by norm_num

/-- `tanhDerivIntervalMap` is globally Lipschitz (`IsGlobalIntervalHolder₁` with constant `2`,
exponent `1`). -/
theorem isGlobalIntervalHolder₁_tanhDerivIntervalMap :
    IsGlobalIntervalHolder₁ tanhDerivIntervalMap 2 1 := by
  refine (isGlobalIntervalHolder₁_iff tanhDerivIntervalMap 2 1).mpr
    ⟨by norm_num, ⟨zero_lt_one, le_rfl⟩, fun I ↦ ?_⟩
  have hlen : (tanhIntervalMap I).length ≤ I.length := by
    have h := ((isGlobalIntervalHolder₁_iff tanhIntervalMap 1 1).mp
      isGlobalIntervalHolder₁_tanhIntervalMap).2.2 I
    simpa [one_mul, Real.rpow_one] using h
  rw [tanhDerivIntervalMap_apply, NonemptyInterval.length_sub, NonemptyInterval.length_pure,
    zero_add, Real.rpow_one]
  calc (tanhIntervalMap I * tanhIntervalMap I).length
      ≤ ‖tanhIntervalMap I‖ * (tanhIntervalMap I).length +
          ‖tanhIntervalMap I‖ * (tanhIntervalMap I).length :=
        NonemptyInterval.length_mul_le _ _
    _ ≤ 1 * I.length + 1 * I.length := by
        refine add_le_add ?_ ?_ <;>
          exact mul_le_mul (norm_tanhIntervalMap_le I) hlen
            (NonemptyInterval.length_nonneg _) zero_le_one
    _ = 2 * I.length := by ring

/-- Natural interval extension `I ↦ [-2, -2] * (tanhIntervalMap I * tanhDerivIntervalMap I)` of
`tanhSecondDeriv`. -/
@[expose] noncomputable def tanhSecondDerivIntervalMap (I : NonemptyInterval ℝ) :
    NonemptyInterval ℝ :=
  NonemptyInterval.pure (-2) * (tanhIntervalMap I * tanhDerivIntervalMap I)

lemma tanhSecondDerivIntervalMap_def :
    tanhSecondDerivIntervalMap =
      fun I ↦ NonemptyInterval.pure (-2) * (tanhIntervalMap I * tanhDerivIntervalMap I) := rfl

lemma tanhSecondDerivIntervalMap_apply (I : NonemptyInterval ℝ) :
    tanhSecondDerivIntervalMap I =
      NonemptyInterval.pure (-2) * (tanhIntervalMap I * tanhDerivIntervalMap I) := rfl

/-- `tanhSecondDerivIntervalMap` is a global interval extension of `tanhSecondDeriv`. -/
theorem isGlobalIntervalExtension₁_tanhSecondDerivIntervalMap :
    IsGlobalIntervalExtension₁ tanhSecondDeriv tanhSecondDerivIntervalMap := by
  rw [isGlobalIntervalExtension₁_iff]
  intro r
  have h1 : tanhIntervalMap (NonemptyInterval.pure r) = NonemptyInterval.pure (Real.tanh r) :=
    (isGlobalIntervalExtension₁_iff Real.tanh tanhIntervalMap).mp
      isGlobalIntervalExtension₁_tanhIntervalMap r
  have h2 : tanhDerivIntervalMap (NonemptyInterval.pure r) =
      NonemptyInterval.pure (tanhDeriv r) :=
    (isGlobalIntervalExtension₁_iff tanhDeriv tanhDerivIntervalMap).mp
      isGlobalIntervalExtension₁_tanhDerivIntervalMap r
  rw [tanhSecondDerivIntervalMap_apply, h1, h2]
  simp only [NonemptyInterval.pure_mul, NonemptyInterval.smul_pure]
  rw [tanhSecondDeriv_apply, mul_assoc]

/-- `tanhSecondDerivIntervalMap` is globally inclusion monotonic. -/
theorem isGlobalInclusionMonotonic₁_tanhSecondDerivIntervalMap :
    IsGlobalInclusionMonotonic₁ tanhSecondDerivIntervalMap := by
  rw [isGlobalInclusionMonotonic₁_iff]
  intro I J hIJ
  have h1 : tanhIntervalMap I ≤ tanhIntervalMap J :=
    (isGlobalInclusionMonotonic₁_iff tanhIntervalMap).mp
      isGlobalInclusionMonotonic₁_tanhIntervalMap I J hIJ
  have h2 : tanhDerivIntervalMap I ≤ tanhDerivIntervalMap J :=
    (isGlobalInclusionMonotonic₁_iff tanhDerivIntervalMap).mp
      isGlobalInclusionMonotonic₁_tanhDerivIntervalMap I J hIJ
  rw [tanhSecondDerivIntervalMap_apply, tanhSecondDerivIntervalMap_apply]
  exact NonemptyInterval.mul_mono_interval le_rfl (NonemptyInterval.mul_mono_interval h1 h2)

/-- `tanhSecondDerivIntervalMap` is a global interval enclosure of `tanhSecondDeriv`. -/
theorem isGlobalIntervalEnclosure₁_tanhSecondDerivIntervalMap :
    IsGlobalIntervalEnclosure₁ tanhSecondDeriv tanhSecondDerivIntervalMap :=
  isGlobalIntervalEnclosure₁_of_extension_of_mono
    isGlobalInclusionMonotonic₁_tanhSecondDerivIntervalMap
    isGlobalIntervalExtension₁_tanhSecondDerivIntervalMap

/-- Uniform interval norm bound `‖tanhSecondDerivIntervalMap I‖ ≤ 4`. -/
theorem norm_tanhSecondDerivIntervalMap_le (I : NonemptyInterval ℝ) :
    ‖tanhSecondDerivIntervalMap I‖ ≤ 4 := by
  rw [tanhSecondDerivIntervalMap_apply, NonemptyInterval.pure_mul, NonemptyInterval.norm_smul]
  have h2 : |(-2 : ℝ)| = 2 := by norm_num
  have hprod : ‖tanhIntervalMap I * tanhDerivIntervalMap I‖ ≤ 2 := by
    calc ‖tanhIntervalMap I * tanhDerivIntervalMap I‖
        ≤ ‖tanhIntervalMap I‖ * ‖tanhDerivIntervalMap I‖ := NonemptyInterval.norm_mul_le _ _
      _ ≤ 1 * 2 := mul_le_mul (norm_tanhIntervalMap_le I) (norm_tanhDerivIntervalMap_le I)
          (NonemptyInterval.norm_nonneg _) zero_le_one
      _ = 2 := by norm_num
  rw [h2]
  linarith

/-- `tanhSecondDerivIntervalMap` is globally Lipschitz (`IsGlobalIntervalHolder₁` with constant
`8`, exponent `1`). -/
theorem isGlobalIntervalHolder₁_tanhSecondDerivIntervalMap :
    IsGlobalIntervalHolder₁ tanhSecondDerivIntervalMap 8 1 := by
  refine (isGlobalIntervalHolder₁_iff tanhSecondDerivIntervalMap 8 1).mpr
    ⟨by norm_num, ⟨zero_lt_one, le_rfl⟩, fun I ↦ ?_⟩
  have hlen1 : (tanhIntervalMap I).length ≤ I.length := by
    have h := ((isGlobalIntervalHolder₁_iff tanhIntervalMap 1 1).mp
      isGlobalIntervalHolder₁_tanhIntervalMap).2.2 I
    simpa [one_mul, Real.rpow_one] using h
  have hlen2 : (tanhDerivIntervalMap I).length ≤ 2 * I.length := by
    have h := ((isGlobalIntervalHolder₁_iff tanhDerivIntervalMap 2 1).mp
      isGlobalIntervalHolder₁_tanhDerivIntervalMap).2.2 I
    simpa [Real.rpow_one] using h
  have hprod : (tanhIntervalMap I * tanhDerivIntervalMap I).length ≤ 4 * I.length := by
    calc (tanhIntervalMap I * tanhDerivIntervalMap I).length
        ≤ ‖tanhIntervalMap I‖ * (tanhDerivIntervalMap I).length +
            ‖tanhDerivIntervalMap I‖ * (tanhIntervalMap I).length :=
          NonemptyInterval.length_mul_le _ _
      _ ≤ 1 * (2 * I.length) + 2 * I.length := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (norm_tanhIntervalMap_le I) hlen2
              (NonemptyInterval.length_nonneg _) zero_le_one
          · exact mul_le_mul (norm_tanhDerivIntervalMap_le I) hlen1
              (NonemptyInterval.length_nonneg _) (by norm_num)
      _ = 4 * I.length := by ring
  rw [tanhSecondDerivIntervalMap_apply, NonemptyInterval.pure_mul, NonemptyInterval.length_smul,
    Real.rpow_one]
  have h2 : |(-2 : ℝ)| = 2 := by norm_num
  rw [h2]
  linarith

/-! ### Box Interval Enclosure Helpers for Constant and Coordinate-Linear Functions -/

/-- Constant box map `K ↦ [v, v]` is a box interval enclosure of `x ↦ v` on `Ω`. -/
theorem isBoxIntervalEnclosure₁_const (v : ℝ) {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ) :
    NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (fun _ ↦ v)
      (fun _ ↦ NonemptyInterval.pure v) := by
  refine (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mpr ⟨?_, fun _ _ _ _ ↦ ?_⟩
  · exact (NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mpr fun _ _ _ _ _ ↦ le_rfl
  · exact NonemptyInterval.mem_pure.mpr rfl

/-- Constant box map `K ↦ [v, v]` is box-Lipschitz (`IsBoxHolder₁` with constant `1`, exponent
`1`) on `Ω`. -/
theorem isBoxHolder₁_const (v : ℝ) {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ) :
    NonemptyInterval.IsBoxHolder₁ Ω (fun _ ↦ NonemptyInterval.pure v) 1 1 := by
  refine (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mpr
    ⟨zero_lt_one, ⟨zero_lt_one, le_rfl⟩, fun K _ ↦ ?_⟩
  rw [NonemptyInterval.length_pure, one_mul, Real.rpow_one]
  exact NonemptyInterval.boxWidth_nonneg K

/-- Combined box enclosure and box-Lipschitz (`1`, `1`) certificate for a constant function
`x ↦ v` via `K ↦ [v, v]`. -/
theorem constBoxEnclosure (v : ℝ) {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ) :
    NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (fun _ ↦ v)
        (fun _ ↦ NonemptyInterval.pure v) ∧
      NonemptyInterval.IsBoxHolder₁ Ω (fun _ ↦ NonemptyInterval.pure v) 1 1 :=
  ⟨isBoxIntervalEnclosure₁_const v Ω, isBoxHolder₁_const v Ω⟩

/-- Coordinate projection `K ↦ K i` is a box interval enclosure of `x ↦ x i` on `Ω`. -/
theorem isBoxIntervalEnclosure₁_coord {d : ℕ} (i : Fin d) (Ω : Fin d → NonemptyInterval ℝ) :
    NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (fun x ↦ x i) (fun K ↦ K i) := by
  refine (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mpr ⟨?_, fun _ _ x hx ↦ hx i⟩
  exact (NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mpr fun _ _ _ _ hKK' ↦ hKK' i

/-- Coordinate projection `K ↦ K i` is box-Lipschitz (`IsBoxHolder₁` with constant `1`, exponent
`1`) on `Ω`. -/
theorem isBoxHolder₁_coord {d : ℕ} (i : Fin d) (Ω : Fin d → NonemptyInterval ℝ) :
    NonemptyInterval.IsBoxHolder₁ Ω (fun K ↦ K i) 1 1 := by
  refine (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mpr
    ⟨zero_lt_one, ⟨zero_lt_one, le_rfl⟩, fun K _ ↦ ?_⟩
  rw [one_mul, Real.rpow_one]
  exact NonemptyInterval.length_apply_le_boxWidth K i

/-- Combined box enclosure and box-Lipschitz (`1`, `1`) certificate for a coordinate projection
`x ↦ x i` via `K ↦ K i`. -/
theorem coordBoxEnclosure {d : ℕ} (i : Fin d) (Ω : Fin d → NonemptyInterval ℝ) :
    NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (fun x ↦ x i) (fun K ↦ K i) ∧
      NonemptyInterval.IsBoxHolder₁ Ω (fun K ↦ K i) 1 1 :=
  ⟨isBoxIntervalEnclosure₁_coord i Ω, isBoxHolder₁_coord i Ω⟩

end Papers.arxiv_2603_06431

end
