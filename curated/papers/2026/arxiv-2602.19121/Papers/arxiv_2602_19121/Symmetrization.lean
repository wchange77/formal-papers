module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Függer, Thomas Nowak, "Asymptotic
   Subspace Consensus in Dynamic Networks", arXiv:2602.19121, https://arxiv.org/abs/2602.19121.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19121.Model
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concave Radius Bounds and Rotational Symmetrization Volumes

Formalization of the analytic and geometric preliminaries in Section 5.2 (`lem:concave:line`,
`lem:concave:line:zero`, and `lem:volumes`, `main.tex:698-889`) of Függer and Nowak,
"Asymptotic Subspace Consensus in Dynamic Networks" (`arXiv:2602.19121`).

## Main definitions

* `Papers.arxiv_2602_19121.unitBallVolConst`: the `m`-dimensional unit ball volume constant
  `C_m = π^(m / 2) / Γ(m / 2 + 1)`.
* `Papers.arxiv_2602_19121.symBody`: the rotational body `Sym(r) ⊆ ℝ^d` around the first
  coordinate axis (`main.tex:698-706`).
* `Papers.arxiv_2602_19121.splitFirstEquiv` and `Papers.arxiv_2602_19121.firstSlice`:
  volume-preserving splitting of `ℝ^(m + 1)` into `ℝ × ℝ^m` and its cross-sectional slices.

## Main results

* `Papers.arxiv_2602_19121.concave_line`: Lemma (`lem:concave:line`, `main.tex:722-775`).
* `Papers.arxiv_2602_19121.concave_line_zero`: Lemma (`lem:concave:line:zero`,
  `main.tex:780-811`).
* `Papers.arxiv_2602_19121.integral_concave_left_right` and
  `Papers.arxiv_2602_19121.symBody_volumes`: Lemma (`lem:volumes`, `main.tex:817-889`).
-/

namespace Papers.arxiv_2602_19121

open MeasureTheory

public section

/-! ### Unit-Ball Constant, Rotational Bodies `Sym(r)`, and Axis Splitting -/

/-- Volume constant `C_m = π^(m / 2) / Γ(m / 2 + 1)` of the unit ball in `ℝ^m`. -/
@[expose] noncomputable def unitBallVolConst (m : ℕ) : ℝ :=
  Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1)

/-- `unitBallVolConst m > 0` for every dimension `m : ℕ`. -/
theorem unitBallVolConst_pos (m : ℕ) : 0 < unitBallVolConst m := by
  unfold unitBallVolConst
  have hpi : 0 < Real.pi ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hgam : 0 < Real.Gamma ((m : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  exact div_pos hpi hgam

private theorem sqrt_pi_pow_eq (m : ℕ) : Real.sqrt Real.pi ^ m = Real.pi ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
  congr 1
  ring

/-- Volume of an open Euclidean ball in `Vec m` (`m ≥ 1`) in terms of `unitBallVolConst m`. -/
theorem volume_ball_vec_eq {m : ℕ} (hm : 0 < m) (x : Vec m) (ρ : ℝ) :
    volume (Metric.ball x ρ) = ENNReal.ofReal (unitBallVolConst m * (max ρ 0) ^ m) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [EuclideanSpace.volume_ball (Fin m) x ρ]
  simp only [Fintype.card_fin]
  rw [sqrt_pi_pow_eq m]
  change ENNReal.ofReal ρ ^ m * ENNReal.ofReal (unitBallVolConst m) = _
  rw [mul_comm]
  by_cases hρ : 0 ≤ ρ
  · rw [max_eq_left hρ, ← ENNReal.ofReal_pow hρ,
      ← ENNReal.ofReal_mul (unitBallVolConst_pos m).le]
  · push Not at hρ
    rw [max_eq_right hρ.le, ENNReal.ofReal_of_nonpos hρ.le, zero_pow hm.ne', zero_pow hm.ne',
      mul_zero, mul_zero, ENNReal.ofReal_zero]

/-- Rotational body `Sym(r) = ⋃_ξ Ball_ξ(r(ξ)) ⊆ ℝ^d` around the first coordinate axis
(`main.tex:698-706`), for `d ≥ 1`. -/
@[expose] def symBody {d : ℕ} (hd : 0 < d) (r : ℝ → ℝ) : Set (Vec d) :=
  {z : Vec d | ‖z - EuclideanSpace.single ⟨0, hd⟩ (z ⟨0, hd⟩)‖ < r (z ⟨0, hd⟩)}

/-- Volume-preserving measurable equivalence splitting off the first coordinate of `ℝ^(m + 1)`. -/
noncomputable def splitFirstEquiv (m : ℕ) : Vec (m + 1) ≃ᵐ ℝ × Vec m :=
  (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).trans <|
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin m → ℝ))

/-- `splitFirstEquiv m` preserves Lebesgue volume. -/
theorem measurePreserving_splitFirstEquiv (m : ℕ) :
    MeasurePreserving (splitFirstEquiv m) volume volume :=
  ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin m))).comp <|
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin (m + 1)))

/-- First component of `splitFirstEquiv m z` is `z 0`. -/
theorem splitFirstEquiv_fst {m : ℕ} (z : Vec (m + 1)) :
    (splitFirstEquiv m z).1 = z 0 := by
  rfl

/-- Remaining coordinates of `splitFirstEquiv m z`. -/
theorem splitFirstEquiv_snd_apply {m : ℕ} (z : Vec (m + 1)) (j : Fin m) :
    (splitFirstEquiv m z).2 j = z j.succ := by
  rfl

/-- First coordinate of `(splitFirstEquiv m).symm (ξ, y)` is `ξ`. -/
theorem splitFirstEquiv_symm_fst {m : ℕ} (ξ : ℝ) (y : Vec m) :
    ((splitFirstEquiv m).symm (ξ, y)) 0 = ξ :=
  congrArg Prod.fst ((splitFirstEquiv m).apply_symm_apply (ξ, y))

/-- Remaining coordinates of `(splitFirstEquiv m).symm (ξ, y)`. -/
theorem splitFirstEquiv_symm_succ {m : ℕ} (ξ : ℝ) (y : Vec m) (j : Fin m) :
    ((splitFirstEquiv m).symm (ξ, y)) j.succ = y j := by
  have h := congrArg Prod.snd ((splitFirstEquiv m).apply_symm_apply (ξ, y))
  exact congrFun (congrArg WithLp.ofLp h) j

/-- Linearity of `(splitFirstEquiv m).symm`. -/
theorem splitFirstEquiv_symm_linear {m : ℕ} (a b ξ₁ ξ₂ : ℝ) (y₁ y₂ : Vec m) :
    (splitFirstEquiv m).symm (a * ξ₁ + b * ξ₂, a • y₁ + b • y₂) =
      a • (splitFirstEquiv m).symm (ξ₁, y₁) + b • (splitFirstEquiv m).symm (ξ₂, y₂) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, splitFirstEquiv_symm_fst]
  · intro j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, splitFirstEquiv_symm_succ]

/-- Continuity of `y ↦ (splitFirstEquiv m).symm (ξ, y)` for fixed `ξ`. -/
theorem continuous_splitFirstEquiv_symm_right {m : ℕ} (ξ : ℝ) :
    Continuous fun y : Vec m ↦ (splitFirstEquiv m).symm (ξ, y) := by
  have htoLp : Continuous (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → Vec (m + 1)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)
  have hcoord : Continuous fun y : Vec m ↦
      fun i : Fin (m + 1) ↦ ((splitFirstEquiv m).symm (ξ, y)) i := by
    rw [continuous_pi_iff]
    intro i
    refine Fin.cases ?_ ?_ i
    · simp_rw [splitFirstEquiv_symm_fst]
      exact continuous_const
    · intro j
      simp_rw [splitFirstEquiv_symm_succ]
      exact PiLp.continuous_apply 2 _ j
  exact htoLp.comp hcoord

/-- Projection onto the last `m` coordinates is non-expansive. -/
theorem norm_le_splitFirstEquiv_symm {m : ℕ} (ξ : ℝ) (y : Vec m) :
    ‖y‖ ≤ ‖(splitFirstEquiv m).symm (ξ, y)‖ := by
  have hsq : ‖y‖ ^ 2 ≤ ‖(splitFirstEquiv m).symm (ξ, y)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    have hsum : ∑ j : Fin m, ‖((splitFirstEquiv m).symm (ξ, y)) j.succ‖ ^ 2 =
        ∑ j : Fin m, ‖y j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [splitFirstEquiv_symm_succ]
    rw [hsum]
    linarith [sq_nonneg ‖((splitFirstEquiv m).symm (ξ, y)) 0‖]
  nlinarith [norm_nonneg y, norm_nonneg ((splitFirstEquiv m).symm (ξ, y))]

/-- Distance to the first coordinate axis equals the norm of the remaining coordinates. -/
theorem norm_sub_single_zero_eq {m : ℕ} (z : Vec (m + 1)) :
    ‖z - EuclideanSpace.single (0 : Fin (m + 1)) (z 0)‖ = ‖(splitFirstEquiv m z).2‖ := by
  have hsq : ‖z - EuclideanSpace.single (0 : Fin (m + 1)) (z 0)‖ ^ 2 =
      ‖(splitFirstEquiv m z).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    have h0 : ‖(z - EuclideanSpace.single (0 : Fin (m + 1)) (z 0)) 0‖ ^ 2 = 0 := by
      simp [PiLp.sub_apply]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (z - EuclideanSpace.single (0 : Fin (m + 1)) (z 0)) j.succ =
        (splitFirstEquiv m z).2 j := by
      simp [PiLp.sub_apply, Fin.succ_ne_zero, splitFirstEquiv_snd_apply]
    rw [hj]
  nlinarith [norm_nonneg (z - EuclideanSpace.single (0 : Fin (m + 1)) (z 0)),
    norm_nonneg (splitFirstEquiv m z).2]

/-- Cross-sectional slice of `S ⊆ ℝ^(m + 1)` at first coordinate `ξ`. -/
@[expose] def firstSlice {m : ℕ} (S : Set (Vec (m + 1))) (ξ : ℝ) : Set (Vec m) :=
  {y : Vec m | (splitFirstEquiv m).symm (ξ, y) ∈ S}

/-- Membership in `firstSlice S ξ`. -/
theorem mem_firstSlice_iff {m : ℕ} {S : Set (Vec (m + 1))} {ξ : ℝ} {y : Vec m} :
    y ∈ firstSlice S ξ ↔ (splitFirstEquiv m).symm (ξ, y) ∈ S :=
  Iff.rfl

/-- Fubini/Tonelli formula for the volume of a measurable set via `firstSlice`. -/
theorem volume_eq_lintegral_firstSlice {m : ℕ} {S : Set (Vec (m + 1))}
    (hS : MeasurableSet S) :
    volume S = ∫⁻ ξ : ℝ, volume (firstSlice S ξ) := by
  have hmp := measurePreserving_splitFirstEquiv m
  have hpre : volume S = volume ((splitFirstEquiv m).symm ⁻¹' S) :=
    (hmp.symm.measure_preimage hS.nullMeasurableSet).symm
  rw [hpre]
  have hSm : MeasurableSet ((splitFirstEquiv m).symm ⁻¹' S) :=
    (splitFirstEquiv m).symm.measurable hS
  rw [show (volume : Measure (ℝ × Vec m)) = volume.prod volume from rfl,
    Measure.prod_apply hSm]
  rfl

/-! ### Lemmas `lem:concave:line` and `lem:concave:line:zero` (`main.tex:722-811`) -/

/-- **Lemma (`lem:concave:line`, `main.tex:722-775`)**:
For `a < b < c` and a concave function `r` on `[a, c]`, the unique affine function `f` agreeing
with `r` at `b` and `c` upper-bounds `r` on `[a, b]` and lower-bounds `r` on `[b, c]`. -/
theorem concave_line {a b c : ℝ} (hab : a < b) (hbc : b < c) {r : ℝ → ℝ}
    (hr : ConcaveOn ℝ (Set.Icc a c) r) :
    let f : ℝ → ℝ := fun ξ ↦ (r b - r c) / (c - b) * (c - ξ) + r c
    f b = r b ∧ f c = r c ∧
    (∀ ξ ∈ Set.Icc a b, r ξ ≤ f ξ) ∧
    (∀ ξ ∈ Set.Icc b c, f ξ ≤ r ξ) := by
  have hcb_pos : 0 < c - b := sub_pos.mpr hbc
  have hcb_ne : c - b ≠ 0 := hcb_pos.ne'
  refine ⟨by field_simp [hcb_ne]; ring, by simp, ?_, ?_⟩
  · intro ξ hξ
    have hcξ_pos : 0 < c - ξ := by linarith [hξ.2]
    have hcξ_ne : c - ξ ≠ 0 := hcξ_pos.ne'
    let t : ℝ := (b - ξ) / (c - ξ)
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hξ.2]) hcξ_pos.le
    have h1t0 : 0 ≤ 1 - t := by
      have : t ≤ 1 := (div_le_one hcξ_pos).mpr (by linarith)
      linarith
    have hcomb : (1 - t) * ξ + t * c = b := by
      dsimp only [t]
      field_simp [hcξ_ne]
      ring
    have hξIcc : ξ ∈ Set.Icc a c := ⟨hξ.1, hξ.2.trans hbc.le⟩
    have hcIcc : c ∈ Set.Icc a c := ⟨(hab.trans hbc).le, le_rfl⟩
    have hineq := hr.2 hξIcc hcIcc h1t0 ht0 (by ring)
    simp only [smul_eq_mul] at hineq
    rw [hcomb] at hineq
    have h1t_eq : 1 - t = (c - b) / (c - ξ) := by
      dsimp only [t]
      field_simp [hcξ_ne]
      ring
    have hrewrite : (c - b) / (c - ξ) * (r ξ - r c) + r c ≤ r b := by
      have : (1 - t) * r ξ + t * r c = (c - b) / (c - ξ) * (r ξ - r c) + r c := by
        rw [h1t_eq]
        dsimp only [t]
        field_simp [hcξ_ne]
        ring
      linarith
    have hmul : (c - b) * (r ξ - r c) ≤ (r b - r c) * (c - ξ) := by
      have := (div_le_iff₀ hcξ_pos).mp (show (c - b) * (r ξ - r c) / (c - ξ) ≤ r b - r c by
        rw [mul_div_right_comm]; linarith)
      linarith
    have hdiv : r ξ - r c ≤ (r b - r c) / (c - b) * (c - ξ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcb_pos]
      linarith
    linarith
  · intro ξ hξ
    let β : ℝ := (ξ - b) / (c - b)
    have hβ0 : 0 ≤ β := div_nonneg (by linarith [hξ.1]) hcb_pos.le
    have h1β0 : 0 ≤ 1 - β := by
      have : β ≤ 1 := (div_le_one hcb_pos).mpr (by linarith [hξ.2])
      linarith
    have hcomb : (1 - β) * b + β * c = ξ := by
      dsimp only [β]
      field_simp [hcb_ne]
      ring
    have hbIcc : b ∈ Set.Icc a c := ⟨hab.le, hbc.le⟩
    have hcIcc : c ∈ Set.Icc a c := ⟨(hab.trans hbc).le, le_rfl⟩
    have hineq := hr.2 hbIcc hcIcc h1β0 hβ0 (by ring)
    simp only [smul_eq_mul] at hineq
    rw [hcomb] at hineq
    have hf_eq : (r b - r c) / (c - b) * (c - ξ) + r c = (1 - β) * r b + β * r c := by
      dsimp only [β]
      field_simp [hcb_ne]
      ring
    linarith

/-- **Lemma (`lem:concave:line:zero`, `main.tex:780-811`)**:
For `a < b < c` and a non-negative concave function `r` on `[a, c]`, the unique affine function
`g` with `g b = r b` and `g c = 0` satisfies `r ξ ≤ g ξ` on `[a, b]` and `g ξ ≤ r ξ` on `[b, c]`. -/
theorem concave_line_zero {a b c : ℝ} (hab : a < b) (hbc : b < c) {r : ℝ → ℝ}
    (hr : ConcaveOn ℝ (Set.Icc a c) r) (hr_nonneg : ∀ ξ ∈ Set.Icc a c, 0 ≤ r ξ) :
    let g : ℝ → ℝ := fun ξ ↦ r b / (c - b) * (c - ξ)
    g b = r b ∧ g c = 0 ∧
    (∀ ξ ∈ Set.Icc a b, r ξ ≤ g ξ) ∧
    (∀ ξ ∈ Set.Icc b c, g ξ ≤ r ξ) := by
  have hcb_pos : 0 < c - b := sub_pos.mpr hbc
  have hcb_ne : c - b ≠ 0 := hcb_pos.ne'
  have hrc : 0 ≤ r c := hr_nonneg c ⟨(hab.trans hbc).le, le_rfl⟩
  obtain ⟨_, _, hle, hge⟩ := concave_line hab hbc hr
  refine ⟨by field_simp [hcb_ne], by simp, ?_, ?_⟩
  · intro ξ hξ
    have h1 := hle ξ hξ
    have hdiff : r b / (c - b) * (c - ξ) - ((r b - r c) / (c - b) * (c - ξ) + r c) =
        r c * (b - ξ) / (c - b) := by
      field_simp [hcb_ne]
      ring
    have hnn : 0 ≤ r c * (b - ξ) / (c - b) :=
      div_nonneg (mul_nonneg hrc (by linarith [hξ.2])) hcb_pos.le
    linarith
  · intro ξ hξ
    have h1 := hge ξ hξ
    have hdiff : ((r b - r c) / (c - b) * (c - ξ) + r c) - r b / (c - b) * (c - ξ) =
        r c * (ξ - b) / (c - b) := by
      field_simp [hcb_ne]
      ring
    have hnn : 0 ≤ r c * (ξ - b) / (c - b) :=
      div_nonneg (mul_nonneg hrc (by linarith [hξ.1])) hcb_pos.le
    linarith

/-! ### Lemma `lem:volumes` (`main.tex:817-889`) -/

private theorem concaveOn_Icc_bounded {h : ℝ} (hh : 0 < h) {r : ℝ → ℝ}
    (hr : ConcaveOn ℝ (Set.Icc 0 h) r) (hr_nonneg : ∀ ξ ∈ Set.Icc 0 h, 0 ≤ r ξ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ ∈ Set.Icc 0 h, r ξ ≤ B := by
  have hhalf_pos : 0 < h / 2 := by linarith
  have hhalf_lt : h / 2 < h := by linarith
  obtain ⟨_, _, hle1, _⟩ := concave_line_zero hhalf_pos hhalf_lt hr hr_nonneg
  let r_rev : ℝ → ℝ := fun t ↦ r (h - t)
  have hr_rev_conc : ConcaveOn ℝ (Set.Icc 0 h) r_rev := by
    refine ⟨convex_Icc 0 h, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : h - x ∈ Set.Icc 0 h := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy' : h - y ∈ Set.Icc 0 h := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hcomb : h - (a * x + b * y) = a * (h - x) + b * (h - y) := by
      calc
        h - (a * x + b * y) = (a + b) * h - (a * x + b * y) := by rw [hab, one_mul]
        _ = a * (h - x) + b * (h - y) := by ring
    simpa [r_rev, smul_eq_mul, hcomb] using hr.2 hx' hy' ha hb hab
  have hr_rev_nn : ∀ t ∈ Set.Icc 0 h, 0 ≤ r_rev t := fun t ht ↦
    hr_nonneg (h - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨_, _, hle2, _⟩ := concave_line_zero hhalf_pos hhalf_lt hr_rev_conc hr_rev_nn
  have hr_half_nn : 0 ≤ r (h / 2) := hr_nonneg (h / 2) ⟨hhalf_pos.le, hhalf_lt.le⟩
  refine ⟨2 * r (h / 2), by linarith, fun ξ hξ ↦ ?_⟩
  by_cases hle : ξ ≤ h / 2
  · have h1 := hle1 ξ ⟨hξ.1, hle⟩
    have hcalc : r (h / 2) / (h - h / 2) * (h - ξ) ≤ 2 * r (h / 2) := by
      have hdenom : h - h / 2 = h / 2 := by ring
      rw [hdenom]
      have hdiv : r (h / 2) / (h / 2) * (h - ξ) = 2 * r (h / 2) * ((h - ξ) / h) := by
        field_simp [hh.ne']
      rw [hdiv]
      have hfrac : (h - ξ) / h ≤ 1 := (div_le_one hh).mpr (by linarith [hξ.1])
      nlinarith
    linarith
  · push Not at hle
    have ht : h - ξ ∈ Set.Icc 0 (h / 2) := ⟨by linarith [hξ.2], by linarith⟩
    have h2 := hle2 (h - ξ) ht
    have hrew : r_rev (h - ξ) = r ξ := by simp [r_rev]
    have hrew2 : r_rev (h / 2) = r (h / 2) := by
      simp only [r_rev]
      congr 1
      ring
    rw [hrew, hrew2] at h2
    have hcalc : r (h / 2) / (h - h / 2) * (h - (h - ξ)) ≤ 2 * r (h / 2) := by
      have hdenom : h - h / 2 = h / 2 := by ring
      rw [hdenom]
      have hdiv : r (h / 2) / (h / 2) * (h - (h - ξ)) = 2 * r (h / 2) * (ξ / h) := by
        field_simp [hh.ne']
        ring
      rw [hdiv]
      have hfrac : ξ / h ≤ 1 := (div_le_one hh).mpr hξ.2
      nlinarith
    linarith

/-- Any non-negative measurable concave function on `[0, h]` has integrable `m`-th power on every
subinterval `[u, v] ⊆ [0, h]`. -/
theorem intervalIntegrable_pow_of_concave {h u v : ℝ} (hh : 0 < h)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ h) {r : ℝ → ℝ}
    (hr_meas : Measurable r) (hr_conc : ConcaveOn ℝ (Set.Icc 0 h) r)
    (hr_nn : ∀ ξ ∈ Set.Icc 0 h, 0 ≤ r ξ) (m : ℕ) :
    IntervalIntegrable (fun ξ ↦ r ξ ^ m) volume u v := by
  obtain ⟨B, _, hB⟩ := concaveOn_Icc_bounded hh hr_conc hr_nn
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
  have hsub : Set.Ioc u v ⊆ Set.Icc 0 h := fun ξ hξ ↦ ⟨hu.trans hξ.1.le, hξ.2.trans hv⟩
  have hbound : ∀ᵐ ξ ∂(volume.restrict (Set.Ioc u v)), ‖r ξ ^ m‖ ≤ B ^ m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    have hξ0h := hsub hξ
    rw [Real.norm_of_nonneg (pow_nonneg (hr_nn ξ hξ0h) m)]
    exact pow_le_pow_left₀ (hr_nn ξ hξ0h) (hB ξ hξ0h) m
  exact IntegrableOn.of_bound measure_Ioc_lt_top (hr_meas.pow_const m).aestronglyMeasurable
    (B ^ m) hbound

private theorem integral_sub_pow (h u v : ℝ) (m : ℕ) :
    ∫ ξ in u..v, (h - ξ) ^ m = ((h - u) ^ (m + 1) - (h - v) ^ (m + 1)) / (m + 1 : ℝ) := by
  let F : ℝ → ℝ := fun ξ ↦ -((h - ξ) ^ (m + 1) / (m + 1 : ℝ))
  have hderiv : ∀ ξ ∈ Set.uIcc u v, HasDerivAt F ((h - ξ) ^ m) ξ := by
    intro ξ _
    have h1 : HasDerivAt (fun x ↦ h - x) (-1) ξ := by
      simpa using (hasDerivAt_id ξ).const_sub h
    have h2 : HasDerivAt (fun x ↦ (h - x) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (h - ξ) ^ m * (-1)) ξ :=
      h1.pow (m + 1)
    have h3 : HasDerivAt F (-(((m + 1 : ℕ) : ℝ) * (h - ξ) ^ m * (-1) / (m + 1 : ℝ))) ξ :=
      (h2.div_const (m + 1 : ℝ)).neg
    have hne : (m + 1 : ℝ) ≠ 0 := by positivity
    convert h3 using 1
    push_cast
    field_simp [hne]
  have hint : IntervalIntegrable (fun ξ ↦ (h - ξ) ^ m) volume u v :=
    ((continuous_const.sub continuous_id).pow m).intervalIntegrable u v
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring

/-- Integral bounds of **Lemma (`lem:volumes`, `main.tex:817-889`)** (valid for all `d ≥ 1`). -/
theorem integral_concave_left_right {d : ℕ} (hd : 1 ≤ d) {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) {r : ℝ → ℝ}
    (hr_meas : Measurable r) (hr_conc : ConcaveOn ℝ (Set.Icc 0 h) r)
    (hr_nn : ∀ ξ ∈ Set.Icc 0 h, 0 ≤ r ξ) :
    let r₀ := r ((1 - α) * h)
    let C := unitBallVolConst (d - 1)
    (∫ ξ in (0 : ℝ)..((1 - α) * h), C * r ξ ^ (d - 1)) ≤
      C * (r₀ ^ (d - 1) * h / (α ^ (d - 1) * (d : ℝ))) * (1 - α ^ d) ∧
    C * (r₀ ^ (d - 1) * h / (α ^ (d - 1) * (d : ℝ))) * α ^ d ≤
      ∫ ξ in ((1 - α) * h)..h, C * r ξ ^ (d - 1) := by
  set m := d - 1
  have hmd : m + 1 = d := Nat.sub_add_cancel hd
  set b := (1 - α) * h
  have hb_pos : 0 < b := mul_pos (by linarith) hh
  have hb_lt : b < h := by nlinarith
  have hhb : h - b = α * h := by dsimp only [b]; ring
  set r₀ := r b
  have hr₀_nn : 0 ≤ r₀ := hr_nn b ⟨hb_pos.le, hb_lt.le⟩
  obtain ⟨_, _, hle, hge⟩ := concave_line_zero hb_pos hb_lt hr_conc hr_nn
  set g : ℝ → ℝ := fun ξ ↦ r₀ / (h - b) * (h - ξ)
  have hg_cont : Continuous fun ξ ↦ g ξ ^ m :=
    (continuous_const.mul (continuous_const.sub continuous_id)).pow m
  have hint_left : IntervalIntegrable (fun ξ ↦ r ξ ^ m) volume 0 b :=
    intervalIntegrable_pow_of_concave hh le_rfl hb_pos.le hb_lt.le hr_meas hr_conc hr_nn m
  have hint_right : IntervalIntegrable (fun ξ ↦ r ξ ^ m) volume b h :=
    intervalIntegrable_pow_of_concave hh hb_pos.le hb_lt.le le_rfl hr_meas hr_conc hr_nn m
  have hCpos : 0 < unitBallVolConst m := unitBallVolConst_pos m
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hleft_int : (∫ ξ in (0 : ℝ)..b, r ξ ^ m) ≤
      (r₀ ^ m * h / (α ^ m * (d : ℝ))) * (1 - α ^ d) := by
    calc
      ∫ ξ in (0 : ℝ)..b, r ξ ^ m
          ≤ ∫ ξ in (0 : ℝ)..b, g ξ ^ m := by
            apply intervalIntegral.integral_mono_on hb_pos.le hint_left
              (hg_cont.intervalIntegrable 0 b)
            intro ξ hξ
            exact pow_le_pow_left₀ (hr_nn ξ ⟨hξ.1, hξ.2.trans hb_lt.le⟩) (hle ξ hξ) m
      _ = (r₀ / (α * h)) ^ m * ∫ ξ in (0 : ℝ)..b, (h - ξ) ^ m := by
            have heq : (fun ξ ↦ g ξ ^ m) = fun ξ ↦ (r₀ / (α * h)) ^ m * (h - ξ) ^ m := by
              funext ξ
              dsimp only [g]
              rw [hhb, mul_pow]
            rw [heq, intervalIntegral.integral_const_mul]
      _ = (r₀ / (α * h)) ^ m * ((h ^ (m + 1) - (α * h) ^ (m + 1)) / (m + 1 : ℝ)) := by
            rw [integral_sub_pow, sub_zero, hhb]
      _ = (r₀ ^ m * h / (α ^ m * (d : ℝ))) * (1 - α ^ d) := by
            have hmd' : (m + 1 : ℝ) = (d : ℝ) := by exact_mod_cast hmd
            rw [hmd', hmd, div_pow, mul_pow, mul_pow]
            have hhd : h ^ d = h ^ m * h := by rw [← hmd, pow_succ]
            rw [hhd]
            have hαm_ne : α ^ m ≠ 0 := pow_ne_zero m hα0.ne'
            have hhm_ne : h ^ m ≠ 0 := pow_ne_zero m hh.ne'
            field_simp [hαm_ne, hhm_ne, hd_ne]
  have hright_int : (r₀ ^ m * h / (α ^ m * (d : ℝ))) * α ^ d ≤
      ∫ ξ in b..h, r ξ ^ m := by
    calc
      (r₀ ^ m * h / (α ^ m * (d : ℝ))) * α ^ d
          = (r₀ / (α * h)) ^ m * (((α * h) ^ (m + 1) - 0 ^ (m + 1)) / (m + 1 : ℝ)) := by
            have hmd' : (m + 1 : ℝ) = (d : ℝ) := by exact_mod_cast hmd
            rw [hmd', hmd, zero_pow (show d ≠ 0 by omega), sub_zero, div_pow, mul_pow, mul_pow]
            have hhd : h ^ d = h ^ m * h := by rw [← hmd, pow_succ]
            rw [hhd]
            have hαm_ne : α ^ m ≠ 0 := pow_ne_zero m hα0.ne'
            have hhm_ne : h ^ m ≠ 0 := pow_ne_zero m hh.ne'
            field_simp [hαm_ne, hhm_ne, hd_ne]
      _ = (r₀ / (α * h)) ^ m * ∫ ξ in b..h, (h - ξ) ^ m := by
            rw [integral_sub_pow, hhb, sub_self]
      _ = ∫ ξ in b..h, g ξ ^ m := by
            have heq : (fun ξ ↦ g ξ ^ m) = fun ξ ↦ (r₀ / (α * h)) ^ m * (h - ξ) ^ m := by
              funext ξ
              dsimp only [g]
              rw [hhb, mul_pow]
            rw [heq, intervalIntegral.integral_const_mul]
      _ ≤ ∫ ξ in b..h, r ξ ^ m := by
            apply intervalIntegral.integral_mono_on hb_lt.le
              (hg_cont.intervalIntegrable b h) hint_right
            intro ξ hξ
            have hg_nn : 0 ≤ g ξ := by
              dsimp only [g]
              exact mul_nonneg (div_nonneg hr₀_nn (by linarith)) (by linarith [hξ.2])
            exact pow_le_pow_left₀ hg_nn (hge ξ hξ) m
  constructor
  · rw [intervalIntegral.integral_const_mul]
    calc
      unitBallVolConst m * ∫ ξ in (0 : ℝ)..b, r ξ ^ m
          ≤ unitBallVolConst m * ((r₀ ^ m * h / (α ^ m * (d : ℝ))) * (1 - α ^ d)) :=
            mul_le_mul_of_nonneg_left hleft_int hCpos.le
      _ = unitBallVolConst m * (r₀ ^ m * h / (α ^ m * (d : ℝ))) * (1 - α ^ d) := by ring
  · rw [intervalIntegral.integral_const_mul]
    calc
      unitBallVolConst m * (r₀ ^ m * h / (α ^ m * (d : ℝ))) * α ^ d
          = unitBallVolConst m * ((r₀ ^ m * h / (α ^ m * (d : ℝ))) * α ^ d) := by ring
      _ ≤ unitBallVolConst m * ∫ ξ in b..h, r ξ ^ m :=
            mul_le_mul_of_nonneg_left hright_int hCpos.le

private theorem volume_real_symBody_indicator {m : ℕ} (hm : 0 < m) {u v : ℝ} (huv : u ≤ v)
    {r : ℝ → ℝ} (hr_meas : Measurable r)
    (hr_int : IntervalIntegrable (fun ξ ↦ unitBallVolConst m * r ξ ^ m) volume u v)
    (hr_nn : ∀ ξ ∈ Set.Icc u v, 0 ≤ r ξ) :
    let r_cut : ℝ → ℝ := fun ξ ↦ if ξ ∈ Set.Icc u v then r ξ else 0
    volume.real (symBody (Nat.succ_pos m) r_cut) =
      ∫ ξ in u..v, unitBallVolConst m * r ξ ^ m := by
  intro r_cut
  have h0eq : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
  have hrcut_meas : Measurable r_cut :=
    Measurable.ite measurableSet_Icc hr_meas measurable_const
  have hS_eq : symBody (Nat.succ_pos m) r_cut =
      {z : Vec (m + 1) | ‖(splitFirstEquiv m z).2‖ < r_cut (z 0)} := by
    ext z
    simp only [symBody, Set.mem_ofPred_eq, h0eq, norm_sub_single_zero_eq]
  have hS_meas : MeasurableSet (symBody (Nat.succ_pos m) r_cut) := by
    rw [hS_eq]
    have hnorm_meas : Measurable fun z : Vec (m + 1) ↦ ‖(splitFirstEquiv m z).2‖ :=
      continuous_norm.measurable.comp (measurable_snd.comp (splitFirstEquiv m).measurable)
    have hr_comp : Measurable fun z : Vec (m + 1) ↦ r_cut (z 0) :=
      hrcut_meas.comp (PiLp.continuous_apply 2 _ 0).measurable
    exact measurableSet_lt hnorm_meas hr_comp
  have hslice_eq : ∀ ξ : ℝ,
      firstSlice (symBody (Nat.succ_pos m) r_cut) ξ = Metric.ball (0 : Vec m) (r_cut ξ) := by
    intro ξ
    ext y
    rw [hS_eq]
    simp only [firstSlice, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
      splitFirstEquiv_symm_fst, MeasurableEquiv.apply_symm_apply]
  have hvol : volume (symBody (Nat.succ_pos m) r_cut) =
      ENNReal.ofReal (∫ ξ in u..v, unitBallVolConst m * r ξ ^ m) := by
    rw [volume_eq_lintegral_firstSlice hS_meas]
    simp_rw [hslice_eq, volume_ball_vec_eq hm]
    have hind : (fun ξ ↦ ENNReal.ofReal (unitBallVolConst m * max (r_cut ξ) 0 ^ m)) =
        (Set.Icc u v).indicator (fun ξ ↦ ENNReal.ofReal (unitBallVolConst m * r ξ ^ m)) := by
      funext ξ
      by_cases hξ : ξ ∈ Set.Icc u v
      · simp only [Set.indicator_of_mem hξ, r_cut, hξ, ↓reduceIte, max_eq_left (hr_nn ξ hξ)]
      · simp only [Set.indicator_of_notMem hξ, r_cut, hξ, ↓reduceIte, max_self,
          zero_pow hm.ne', mul_zero, ENNReal.ofReal_zero]
    rw [hind, lintegral_indicator measurableSet_Icc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, intervalIntegral.integral_of_le huv]
    symm
    refine MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp hr_int) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    exact mul_nonneg (unitBallVolConst_pos m).le (pow_nonneg (hr_nn ξ ⟨hξ.1.le, hξ.2⟩) m)
  rw [measureReal_def, hvol, ENNReal.toReal_ofReal]
  apply intervalIntegral.integral_nonneg huv
  intro ξ hξ
  exact mul_nonneg (unitBallVolConst_pos m).le (pow_nonneg (hr_nn ξ hξ) m)

/-- **Lemma (`lem:volumes`, `main.tex:817-889`)**:
For `d ≥ 2`, `h > 0`, `α ∈ (0, 1)`, and a non-negative measurable function `r` concave on `[0, h]`,
the left and right rotational bodies `Sym(r_left)` and `Sym(r_right)` satisfy the exact integral
formulas and upper/lower volume bounds of Lemma `lem:volumes`. -/
theorem symBody_volumes {d : ℕ} (hd : 2 ≤ d) {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) {r : ℝ → ℝ}
    (hr_meas : Measurable r) (hr_conc : ConcaveOn ℝ (Set.Icc 0 h) r)
    (hr_nn : ∀ ξ ∈ Set.Icc 0 h, 0 ≤ r ξ) :
    let r_left : ℝ → ℝ := fun ξ ↦ if ξ ∈ Set.Icc 0 ((1 - α) * h) then r ξ else 0
    let r_right : ℝ → ℝ := fun ξ ↦ if ξ ∈ Set.Icc ((1 - α) * h) h then r ξ else 0
    let r₀ := r ((1 - α) * h)
    let C := unitBallVolConst (d - 1)
    volume.real (symBody (by omega : 0 < d) r_left) =
      ∫ ξ in (0 : ℝ)..((1 - α) * h), C * r ξ ^ (d - 1) ∧
    volume.real (symBody (by omega : 0 < d) r_left) ≤
      C * (r₀ ^ (d - 1) * h / (α ^ (d - 1) * (d : ℝ))) * (1 - α ^ d) ∧
    volume.real (symBody (by omega : 0 < d) r_right) =
      ∫ ξ in ((1 - α) * h)..h, C * r ξ ^ (d - 1) ∧
    C * (r₀ ^ (d - 1) * h / (α ^ (d - 1) * (d : ℝ))) * α ^ d ≤
      volume.real (symBody (by omega : 0 < d) r_right) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 0 < m := by omega
  have hb0 : 0 ≤ (1 - α) * h := mul_nonneg (by linarith) hh.le
  have hbh : (1 - α) * h ≤ h := by nlinarith
  have hint_l : IntervalIntegrable (fun ξ ↦ unitBallVolConst m * r ξ ^ m) volume
      0 ((1 - α) * h) :=
    (intervalIntegrable_pow_of_concave hh le_rfl hb0 hbh hr_meas hr_conc hr_nn m).const_mul _
  have hint_r : IntervalIntegrable (fun ξ ↦ unitBallVolConst m * r ξ ^ m) volume
      ((1 - α) * h) h :=
    (intervalIntegrable_pow_of_concave hh hb0 hbh le_rfl hr_meas hr_conc hr_nn m).const_mul _
  have hvl := volume_real_symBody_indicator hm hb0 hr_meas hint_l
    (fun ξ hξ ↦ hr_nn ξ ⟨hξ.1, hξ.2.trans hbh⟩)
  have hvr := volume_real_symBody_indicator hm hbh hr_meas hint_r
    (fun ξ hξ ↦ hr_nn ξ ⟨hb0.trans hξ.1, hξ.2⟩)
  obtain ⟨hle, hge⟩ := integral_concave_left_right (by omega : 1 ≤ m + 1) hh hα0 hα1
    hr_meas hr_conc hr_nn
  simp only [Nat.add_sub_cancel] at hle hge ⊢
  exact ⟨hvl, hvl ▸ hle, hvr, hvr ▸ hge⟩

end

end Papers.arxiv_2602_19121
