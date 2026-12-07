module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sasha Glendinning, Susana N. Gomes,
   Marie-Therese Wolfram, "What is the optimal way to lie? From microscopic to kinetic
   descriptions of consensus control", arXiv:2512.11617, https://arxiv.org/abs/2512.11617v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11617.Defs
public import Papers.arxiv_2512_11617.BoundedConfidenceMicro
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Fin.VecNotation

/-!
# Closed-Loop Consensus Convergence for Microscopic Bounded Confidence Control

This module completes the formalization of Proposition 5.1 (`prop:nu-cond-boundedcon`, line 917)
in Section 5.1 (`sec:bounded-conf-micro`) of Glendinning, Gomes, and Wolfram (`arXiv:2512.11617`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for the true closed-loop
microscopic dynamics `bcMicroStep`.

## Main declarations

- `bcMicroStep_maxDeviation_le`: one-step non-expansiveness of `bcMaxDeviation` along
  `bcMicroStep` for any `0 ≤ R`, `0 < Δt ≤ 1`, and `0 < ν`.
- `prop_nu_cond_boundedcon_within_radius`: geometric consensus convergence and global liar
  communication `|y_i^n - x_i^n| ≤ R` in the initial regime `max_{i ≠ 0} |x_i^0 - x_d| ≤ R`
  (`main.tex:944`).
- `prop_nu_cond_boundedcon`: full two-regime closed-loop Proposition 5.1
  (`prop:nu-cond-boundedcon`), proving non-expansiveness, convergence `x_i^n → x_d` for all
  `i ≠ 0`, and finite-time entry into `|y_i^n - x_i^n| ≤ R` whenever `0 < ν < ν̃(R)` and
  `0 < Δt < 2N / (2N + 1)`.
- `prop_nu_cond_boundedcon_witness`: unconditional non-vacuity witness instantiating
  `prop_nu_cond_boundedcon` on `N = 3`, `R = 1 / 5`, `Δt = 1 / 2`, `x_d = 0`,
  `x^0 = (0, 4/5, 11/20)`, and `ν = 1 / 20`.

## Source correspondence

- `main.tex`, Section 5.1 (`prop:nu-cond-boundedcon`, lines
  917–971).

## Formalization notes

None (see `BoundedConfidenceMicro` for the refutation and repair of the
monotonicity discrepancy at `main.tex:972`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_11617

open scoped BigOperators

private lemma abs_stepNoLie_sub_le {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {R dt xd : ℝ} {x : Fin N → ℝ} {i : Fin N}
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hi : i ∈ Finset.univ.erase 0) :
    |bcStepNoLie R dt x i - xd| ≤ bcMaxDeviation hN xd x := by
  have hseg : ∀ j ∈ Finset.univ.erase 0, x j ∈ segment ℝ xd (x j) :=
    fun j _ ↦ right_mem_segment _ _ _
  have h := bcMaxDeviation_step_le_of_segment (R := R) (x := x) (y := x) hN hdt0 hdt1 hseg
  have hi_le : |bcStepWithLie R dt x (x i) i - xd| ≤ bcMaxDeviation hN xd x :=
    (Finset.le_sup' (fun j ↦ |bcStepWithLie R dt x (x j) j - xd|) hi).trans h
  have heq : bcStepNoLie R dt x i = bcStepWithLie R dt x (x i) i := by
    rw [bcStepNoLie_def, bcStepWithLie_def, sub_self, zero_add]
  rwa [heq]

private lemma projIntervalOn_sub_eq {a b y xd : ℝ} (hab : a ≤ b) :
    projIntervalOn a b hab y - xd = projIntervalOn (a - xd) (b - xd) (by linarith) (y - xd) := by
  rcases le_total y a with hle | hge
  · rw [projIntervalOn_of_le_left hab hle,
      projIntervalOn_of_le_left (a := a - xd) (b := b - xd) (by linarith) (by linarith)]
  · rcases le_total y b with hle2 | hge2
    · rw [projIntervalOn_of_mem hab ⟨hge, hle2⟩,
        projIntervalOn_of_mem (a := a - xd) (b := b - xd) (by linarith) ⟨by linarith, by linarith⟩]
    · rw [projIntervalOn_of_right_le hab hge2,
        projIntervalOn_of_right_le (a := a - xd) (b := b - xd) (by linarith) (by linarith)]

private lemma projIntervalOn_nonpos_of_nonpos {a b z : ℝ} (hab : a ≤ b) (ha : a ≤ 0) (hz : z ≤ 0) :
    projIntervalOn a b hab z ≤ 0 := by
  rcases le_total z a with hle | hge
  · rw [projIntervalOn_of_le_left hab hle]; exact ha
  · rcases le_total z b with hle2 | hge2
    · rw [projIntervalOn_of_mem hab ⟨hge, hle2⟩]; exact hz
    · rw [projIntervalOn_of_right_le hab hge2]; linarith

private lemma projIntervalOn_nonneg_of_nonneg {a b z : ℝ} (hab : a ≤ b) (hb : 0 ≤ b) (hz : 0 ≤ z) :
    0 ≤ projIntervalOn a b hab z := by
  rcases le_total z a with hle | hge
  · rw [projIntervalOn_of_le_left hab hle]; linarith
  · rcases le_total z b with hle2 | hge2
    · rw [projIntervalOn_of_mem hab ⟨hge, hle2⟩]; exact hz
    · rw [projIntervalOn_of_right_le hab hge2]; exact hb

private lemma abs_projLie_sub_bound_of_le_R {R c ν d w M : ℝ}
    (hR : 0 ≤ R) (hc : 0 < c) (hν : 0 < ν) (hd : |d| ≤ R) (hw : |w| ≤ (1 - c) * M) :
    let zTilde := -(c / (ν + c ^ 2)) * w
    let z := projIntervalOn (d - R) (d + R) (by linarith) zTilde
    |w + c * z| ≤ (1 - c) * M := by
  dsimp only
  set zTilde := -(c / (ν + c ^ 2)) * w
  set z := projIntervalOn (d - R) (d + R) (by linarith) zTilde
  have hd_bounds := abs_le.mp hd
  have hden : 0 < ν + c ^ 2 := by positivity
  have hunproj : w + c * zTilde = (ν / (ν + c ^ 2)) * w := by
    dsimp [zTilde]; field_simp [hden.ne']; ring
  rcases le_or_gt 0 w with hw0 | hw0
  · have hzT_le : zTilde ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [div_pos hc hden]) hw0
    have hz_le : z ≤ 0 := projIntervalOn_nonpos_of_nonpos (by linarith) (by linarith) hzT_le
    have hz_ge : zTilde ≤ z := by
      dsimp only [z]; rcases le_total zTilde (d - R) with hle | hge
      · rw [projIntervalOn_of_le_left (a := d - R) (b := d + R) (by linarith) hle]; exact hle
      · rw [projIntervalOn_of_mem (a := d - R) (b := d + R) (by linarith) ⟨hge, by linarith⟩]
    have hlow : 0 ≤ w + c * z := by
      have : 0 ≤ (ν / (ν + c ^ 2)) * w := mul_nonneg (div_nonneg hν.le hden.le) hw0
      nlinarith
    have hhigh : w + c * z ≤ (1 - c) * M := by have := (abs_le.mp hw).2; nlinarith
    rwa [abs_of_nonneg hlow]
  · have hzT_gt : 0 < zTilde := mul_pos_of_neg_of_neg (by linarith [div_pos hc hden]) hw0
    have hz_ge : 0 ≤ z := projIntervalOn_nonneg_of_nonneg (by linarith) (by linarith) hzT_gt.le
    have hz_le : z ≤ zTilde := by
      dsimp only [z]; rcases le_total zTilde (d + R) with hle | hge
      · rw [projIntervalOn_of_mem (a := d - R) (b := d + R) (by linarith) ⟨by linarith, hle⟩]
      · rw [projIntervalOn_of_right_le (a := d - R) (b := d + R) (by linarith) hge]; exact hge
    have hhigh : w + c * z ≤ 0 := by
      have : (ν / (ν + c ^ 2)) * w ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hν.le hden.le) hw0.le
      nlinarith
    have hlow : -((1 - c) * M) ≤ w + c * z := by have := (abs_le.mp hw).1; nlinarith
    rw [abs_of_nonpos hhigh]; linarith

private lemma abs_projLie_sub_outer {R c ν d Ai w M : ℝ}
    (hR : 0 < R) (hc : 0 < c) (hν : 0 < ν) (hD_gt : R < |d|) (hD_le : |d| ≤ M)
    (hw_abs : |w| ≤ (1 - c) * M) (hnoLie : |d + c * Ai| ≤ M) (hw_def : w = (1 - c) * d + c * Ai) :
    let zTilde := -(c / (ν + c ^ 2)) * w
    let z := projIntervalOn (d - R) (d + R) (by linarith) zTilde
    |w + c * z| ≤ max ((1 - c) * M) (max (M - c * R) R) := by
  dsimp only
  set zTilde := -(c / (ν + c ^ 2)) * w
  set z := projIntervalOn (d - R) (d + R) (by linarith) zTilde
  have hden : 0 < ν + c ^ 2 := by positivity
  have hM0 : 0 ≤ M := (abs_nonneg d).trans hD_le
  have hunproj : w + c * zTilde = (ν / (ν + c ^ 2)) * w := by
    dsimp [zTilde]; field_simp [hden.ne']; ring
  rcases lt_or_gt_of_ne (abs_pos.mp (hR.trans hD_gt)) with hd_neg | hd_pos
  · have hd_lt : d < -R := by rw [abs_of_neg hd_neg] at hD_gt; linarith
    rcases le_or_gt 0 w with hw0 | hw0
    · have hzT_le : zTilde ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [div_pos hc hden]) hw0
      have hz_le : z ≤ 0 := projIntervalOn_nonpos_of_nonpos (by linarith) (by linarith) hzT_le
      have hhigh : w + c * z ≤ (1 - c) * M := by have := (abs_le.mp hw_abs).2; nlinarith
      rcases le_total zTilde (d + R) with hle2 | hge2
      · have hz_ge : zTilde ≤ z := by
          dsimp only [z]; rcases le_total zTilde (d - R) with hle1 | hge1
          · rw [projIntervalOn_of_le_left (a := d - R) (b := d + R) (by linarith) hle1]; exact hle1
          · rw [projIntervalOn_of_mem (a := d - R) (b := d + R) (by linarith) ⟨hge1, hle2⟩]
        have hlow : 0 ≤ w + c * z := by
          have : 0 ≤ (ν / (ν + c ^ 2)) * w := mul_nonneg (div_nonneg hν.le hden.le) hw0
          nlinarith
        rw [abs_of_nonneg hlow]; exact hhigh.trans (le_max_left _ _)
      · have hz_eq : z = d + R := by
          dsimp only [z]; exact projIntervalOn_of_right_le (a := d - R) (b :=
            d + R) (by linarith) hge2
        have hlow : -(M - c * R) ≤ w + c * z := by
          have h_m : -M ≤ d + c * Ai := (abs_le.mp hnoLie).1
          have hid : w + c * (d + R) = d + c * Ai + c * R := by rw [hw_def]; ring
          rw [hz_eq, hid]; linarith
        have hm1 := le_max_left (M - c * R) R
        have hm2 := le_max_right ((1 - c) * M) (max (M - c * R) R)
        exact abs_le.mpr ⟨by linarith, hhigh.trans (le_max_left _ _)⟩
    · have hzT_gt : 0 < zTilde := mul_pos_of_neg_of_neg (by linarith [div_pos hc hden]) hw0
      have hz_eq : z = d + R := by
        dsimp only [z]
        exact projIntervalOn_of_right_le (a := d - R) (b := d + R) (by linarith) (by linarith)
      have hhigh : w + c * z ≤ 0 := by
        have hcz : c * z < 0 := mul_neg_of_pos_of_neg hc (by rw [hz_eq]; linarith)
        linarith
      have hlow : -(M - c * R) ≤ w + c * z := by
        have h_m : -M ≤ d + c * Ai := (abs_le.mp hnoLie).1
        have hid : w + c * (d + R) = d + c * Ai + c * R := by rw [hw_def]; ring
        rw [hz_eq, hid]; linarith
      exact abs_le.mpr
        ⟨by linarith [le_max_left (M - c * R) R, le_max_right ((1 - c) * M) (max (M - c * R) R)],
         by linarith [le_max_right (M - c * R) R, le_max_right ((1 - c) * M) (max (M - c * R) R)]⟩
  · have hd_gt : R < d := by rw [abs_of_pos hd_pos] at hD_gt; linarith
    rcases le_or_gt 0 w with hw0 | hw0
    · have hzT_le : zTilde ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [div_pos hc hden]) hw0
      have hz_eq : z = d - R := by
        dsimp only [z]
        exact projIntervalOn_of_le_left (a := d - R) (b := d + R) (by linarith) (by linarith)
      have hlow : 0 ≤ w + c * z := by
        have hcz : 0 < c * z := mul_pos hc (by rw [hz_eq]; linarith)
        linarith
      have hhigh : w + c * z ≤ M - c * R := by
        have h_m : d + c * Ai ≤ M := (abs_le.mp hnoLie).2
        have hid : w + c * (d - R) = d + c * Ai - c * R := by rw [hw_def]; ring
        rw [hz_eq, hid]; linarith
      exact abs_le.mpr
        ⟨by linarith [le_max_right (M - c * R) R, le_max_right ((1 - c) * M) (max (M - c * R) R)],
         by linarith [le_max_left (M - c * R) R, le_max_right ((1 - c) * M) (max (M - c * R) R)]⟩
    · have hzT_gt : 0 < zTilde := mul_pos_of_neg_of_neg (by linarith [div_pos hc hden]) hw0
      have hz_ge : 0 ≤ z := projIntervalOn_nonneg_of_nonneg (by linarith) (by linarith) hzT_gt.le
      have hlow : -((1 - c) * M) ≤ w + c * z := by have := (abs_le.mp hw_abs).1; nlinarith
      rcases le_total (d - R) zTilde with hge1 | hle1
      · have hz_le : z ≤ zTilde := by
          dsimp only [z]; rcases le_total zTilde (d + R) with hle2 | hge2
          · rw [projIntervalOn_of_mem (a := d - R) (b := d + R) (by linarith) ⟨hge1, hle2⟩]
          · rw [projIntervalOn_of_right_le (a := d - R) (b := d + R) (by linarith) hge2]; exact hge2
        have hhigh : w + c * z ≤ 0 := by
          have : (ν / (ν + c ^ 2)) * w ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (div_nonneg hν.le hden.le) hw0.le
          nlinarith
        rw [abs_of_nonpos hhigh]
        exact (by linarith : -(w + c * z) ≤ (1 - c) * M).trans (le_max_left _ _)
      · have hz_eq : z = d - R := by
          dsimp only [z]; exact projIntervalOn_of_le_left (a := d - R) (b :=
            d + R) (by linarith) hle1
        have hhigh : w + c * z ≤ M - c * R := by
          have h_m : d + c * Ai ≤ M := (abs_le.mp hnoLie).2
          have hid : w + c * (d - R) = d + c * Ai - c * R := by rw [hw_def]; ring
          rw [hz_eq, hid]; linarith
        exact abs_le.mpr ⟨by linarith [le_max_left ((1 - c) * M) (max (M - c * R) R)],
          by linarith [le_max_left (M - c * R) R, le_max_right ((1 - c) * M) (max (M - c * R) R)]⟩

private lemma abs_bcMicroStep_sub_cases {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {R dt ν xd : ℝ} (hR : 0 ≤ R) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hν : 0 < ν)
    (x : Fin N → ℝ) {i : Fin N} (hi : i ∈ Finset.univ.erase 0) :
    let c := dt / (N : ℝ)
    let M := bcMaxDeviation hN xd x
    let d := x i - xd
    let Ai := bcPeerInteraction R x i
    let yTilde := bcUnconstrainedLie (N : ℝ) dt ν xd (x i) Ai
    let yiProj := projIntervalOn (x i - R) (x i + R) (by linarith) yTilde
    (|d| ≤ R → |bcMicroStep R hR dt ν xd x i - xd| ≤ (1 - c) * M) ∧
      (R < |d| → bcShouldLie (N : ℝ) dt ν xd (x i) yiProj Ai →
        |bcMicroStep R hR dt ν xd x i - xd| ≤ max ((1 - c) * M) (max (M - c * R) R)) ∧
      (R < |d| → ¬ bcShouldLie (N : ℝ) dt ν xd (x i) yiProj Ai →
        bcMicroStep R hR dt ν xd x i - xd = d + c * Ai) := by
  dsimp only
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hc : 0 < dt / (N : ℝ) := div_pos hdt0 hNpos
  set c := dt / (N : ℝ)
  set M := bcMaxDeviation hN xd x
  set d := x i - xd
  set Ai := bcPeerInteraction R x i
  set w := (1 - c) * d + c * Ai
  have hw : |w| ≤ (1 - c) * M := by
    have h0 := abs_bcStepWithLie_sub_bound (R := R) (x := x) (xd := xd) (y := xd) hN hdt0 hdt1 hi
    have heq : bcStepWithLie R dt x xd i - xd = w := by
      rw [bcStepWithLie_def]; dsimp only [w, d, c]; ring
    simpa [heq] using h0
  set yTilde := bcUnconstrainedLie (N : ℝ) dt ν xd (x i) Ai
  set yiProj := projIntervalOn (x i - R) (x i + R) (by linarith) yTilde
  have hproj_eq :
      bcStepWithLie R dt x yiProj i - xd =
        w + c * projIntervalOn (d - R) (d + R) (by linarith) (-(c / (ν + c ^ 2)) * w) := by
    have hsub : yiProj - xd =
        projIntervalOn (d - R) (d + R) (by linarith) (-(c / (ν + c ^ 2)) * w) := by
      dsimp only [yiProj, yTilde]
      rw [projIntervalOn_sub_eq, bcUnconstrainedLie_def]
      congr 1 <;> (dsimp only [d, w, c]; ring)
    rw [bcStepWithLie_def, ← hsub]; dsimp only [w, d, c]; ring
  refine ⟨fun hdR ↦ ?_, fun hD_gt hlie ↦ ?_, fun hD_gt hnolie ↦ ?_⟩
  · by_cases hlie : bcShouldLie (N : ℝ) dt ν xd (x i) yiProj Ai
    · have hstep := bcMicroStep_eq_stepWithLie_of_shouldLie R hR dt ν xd x hi0 hlie
      dsimp only at hstep; rw [hstep, hproj_eq]
      exact abs_projLie_sub_bound_of_le_R hR hc hν hdR hw
    · have hstep := bcMicroStep_eq_of_not_shouldLie R hR dt ν xd x hi0 hlie
      have hdist : |xd - x i| ≤ R := by rwa [abs_sub_comm]
      rw [hstep, ite_eq_left_iff.mpr (fun h ↦ absurd hdist h)]
      have h0 := abs_bcStepWithLie_sub_bound (R := R) (x := x) (xd := xd) (y := xd) hN hdt0 hdt1 hi
      simp only [sub_self, abs_zero, mul_zero, add_zero] at h0
      exact h0
  · have hstep := bcMicroStep_eq_stepWithLie_of_shouldLie R hR dt ν xd x hi0 hlie
    dsimp only at hstep; rw [hstep, hproj_eq]
    have hR_pos : 0 < R := by
      by_contra hR0
      have hReq : R = 0 := le_antisymm (not_lt.mp hR0) hR
      have hyP : yiProj = x i := by
        have hmem : yiProj ∈ Set.Icc (x i - R) (x i + R) := projIntervalOn_mem (by linarith) yTilde
        simp only [hReq, sub_zero, add_zero, Set.mem_Icc] at hmem
        exact le_antisymm hmem.2 hmem.1
      rw [bcShouldLie_def, hyP, sub_self, zero_add] at hlie
      have : 0 ≤ 2 * ν * (x i - xd) ^ 2 := by positivity
      linarith
    have hnoLie : |d + c * Ai| ≤ M := by
      have h := abs_stepNoLie_sub_le (R := R) (x := x) (xd := xd) hN hdt0 hdt1 hi
      have heq : bcStepNoLie R dt x i - xd = d + c * Ai := by
        rw [bcStepNoLie_def]; dsimp only [d, c]; ring
      rwa [heq] at h
    exact abs_projLie_sub_outer hR_pos hc hν hD_gt (abs_sub_le_bcMaxDeviation hN xd x hi) hw
      hnoLie rfl
  · have hstep := bcMicroStep_eq_of_not_shouldLie R hR dt ν xd x hi0 hnolie
    have hdist_gt : R < |xd - x i| := by rwa [abs_sub_comm]
    rw [hstep, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hdist_gt)), bcStepNoLie_def]
    dsimp only [d, c]; ring

/-- One-step non-expansiveness of the maximum deviation `bcMaxDeviation` along the true
closed-loop microscopic dynamics `bcMicroStep` for any `0 ≤ R`, `0 < Δt ≤ 1`, and `0 < ν`. -/
theorem bcMicroStep_maxDeviation_le {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {R dt ν xd : ℝ} (hR : 0 ≤ R) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hν : 0 < ν)
    (x : Fin N → ℝ) :
    bcMaxDeviation hN xd (bcMicroStep R hR dt ν xd x) ≤ bcMaxDeviation hN xd x := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hc : 0 < dt / (N : ℝ) := div_pos hdt0 hNpos
  set M := bcMaxDeviation hN xd x
  rw [bcMaxDeviation_def, Finset.sup'_le_iff]
  intro i hi
  obtain ⟨h_in, h_lie, h_nolie⟩ := abs_bcMicroStep_sub_cases hN hR hdt0 hdt1 hν x hi
  have hM0 : 0 ≤ M := bcMaxDeviation_nonneg hN xd x
  by_cases hdR : |x i - xd| ≤ R
  · exact (h_in hdR).trans (by nlinarith)
  · have hD_gt : R < |x i - xd| := lt_of_not_ge hdR
    by_cases hlie : bcShouldLie (N : ℝ) dt ν xd (x i)
        (projIntervalOn (x i - R) (x i + R) (by linarith)
          (bcUnconstrainedLie (N : ℝ) dt ν xd (x i) (bcPeerInteraction R x i)))
        (bcPeerInteraction R x i)
    · exact (h_lie hD_gt hlie).trans
        (max_le (by nlinarith) (max_le (by nlinarith)
          (hD_gt.le.trans (abs_sub_le_bcMaxDeviation hN xd x hi))))
    · rw [h_nolie hD_gt hlie]
      have h := abs_stepNoLie_sub_le (R := R) (x := x) (xd := xd) hN hdt0 hdt1 hi
      rw [bcStepNoLie_def, add_sub_right_comm] at h; exact h

private lemma bcMicroStep_within_radius_step {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {R dt ν xd : ℝ} (hR : 0 ≤ R) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hν : 0 < ν)
    {x : Fin N → ℝ} (hxR : bcMaxDeviation hN xd x ≤ R) :
    bcMaxDeviation hN xd (bcMicroStep R hR dt ν xd x) ≤
        (1 - dt / (N : ℝ)) * bcMaxDeviation hN xd x ∧
      ∀ i ∈ Finset.univ.erase 0, |bcMicroControl R hR dt ν xd x i - x i| ≤ R := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [bcMaxDeviation_def, Finset.sup'_le_iff]
    intro i hi
    exact (abs_bcMicroStep_sub_cases hN hR hdt0 hdt1 hν x hi).1
      ((abs_sub_le_bcMaxDeviation hN xd x hi).trans hxR)
  · rcases bcMicroControl_mem_or_eq_xd R hR dt ν xd x i with hmem | heq
    · exact abs_sub_le_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    · rw [heq, abs_sub_comm]; exact (abs_sub_le_bcMaxDeviation hN xd x hi).trans hxR

private lemma noLie_outer_same_sign_bounds {N_val R dt ν xd xi Ai : ℝ}
    (hN : 0 < N_val) (hR : 0 < R) (hdt0 : 0 < dt) (hdt1 : dt < 2 * N_val / (2 * N_val + 1))
    (hν : 0 < ν) (hD_gt : R < |xi - xd|)
    (hA_lb : -N_val * R ≤ Real.sign (xi - xd) * Ai)
    (hsame : 0 ≤ Real.sign (xi - xd) * ((1 - dt / N_val) * (xi - xd) + (dt / N_val) * Ai))
    (hnolie :
      let yTilde := bcUnconstrainedLie N_val dt ν xd xi Ai
      let yiProj := projIntervalOn (xi - R) (xi + R) (by linarith) yTilde
      ¬ bcShouldLie N_val dt ν xd xi yiProj Ai) :
    (dt / N_val) * R / ν < |xi - xd| - R ∧
      nuTilde N_val dt R xd xi Ai ≤ ν ∧
      |xi - xd + (dt / N_val) * Ai| = |xi - xd| + (dt / N_val) * (Real.sign (xi - xd) * Ai) ∧
      0 ≤ R * |xi - xd| - (dt / N_val) * R * ((1 / 2 : ℝ) * R - Real.sign (xi - xd) * Ai) := by
  dsimp only at hnolie
  set c := dt / N_val
  set d := xi - xd
  set w := (1 - c) * d + c * Ai
  have hc_pos : 0 < c := div_pos hdt0 hN
  have hden : 0 < ν + c ^ 2 := by positivity
  have hyProj_eq :
      projIntervalOn (xi - R) (xi + R) (by linarith) (bcUnconstrainedLie N_val dt ν xd xi Ai) =
        xi - Real.sign d * R := by
    rw [bcUnconstrainedLie_def]
    have hyT_eq : xd - (c / (ν + c ^ 2)) * ((1 - c) * d + c * Ai) =
        xi - (d + (c / (ν + c ^ 2)) * w) := by dsimp only [d, w]; ring
    change projIntervalOn (xi - R) (xi + R) (by linarith)
      (xd - (c / (ν + c ^ 2)) * ((1 - c) * d + c * Ai)) = xi - Real.sign d * R
    rw [hyT_eq]
    rcases lt_or_gt_of_ne (abs_pos.mp (hR.trans hD_gt)) with hd_neg | hd_pos
    · rw [Real.sign_of_neg hd_neg] at hsame ⊢
      have hw_le : w ≤ 0 := by dsimp only [w, d, c]; linarith
      have hd_lt : d < -R := by rw [abs_of_neg hd_neg] at hD_gt; linarith
      have : 0 ≤ (c / (ν + c ^ 2)) * (-w) := mul_nonneg (div_pos hc_pos hden).le (by linarith)
      rw [projIntervalOn_of_right_le (a := xi - R) (b := xi + R) (by linarith) (by linarith)]; ring
    · rw [Real.sign_of_pos hd_pos] at hsame ⊢
      have hw_ge : 0 ≤ w := by dsimp only [w, d, c]; linarith
      have hd_gt : R < d := by rw [abs_of_pos hd_pos] at hD_gt; linarith
      have : 0 ≤ (c / (ν + c ^ 2)) * w := mul_nonneg (div_pos hc_pos hden).le hw_ge
      rw [projIntervalOn_of_le_left (a := xi - R) (b := xi + R) (by linarith) (by linarith)]; ring
  have hiff := bcShouldLie_boundary_iff_lt_nuTilde (ν := ν) (AK := Ai) hN hdt0 hR hD_gt
  dsimp only at hiff
  have hnot_lt : ¬ ν < nuTilde N_val dt R xd xi Ai := by rw [← hiff, ← hyProj_eq]; exact hnolie
  have hnu_le : nuTilde N_val dt R xd xi Ai ≤ ν := not_lt.mp hnot_lt
  set D := |d|
  set S := Real.sign d * Ai
  have h2N1 : 0 < 2 * N_val + 1 := by linarith
  have hdt_bound : dt * (2 * N_val + 1) < 2 * N_val := (lt_div_iff₀ h2N1).mp hdt1
  have hnum_lb : R * (D - R) < (R * D - c * R * ((1 / 2 : ℝ) * R - S)) := by
    have hS_bound : c * R * ((1 / 2 : ℝ) * R - S) ≤
        (dt * (2 * N_val + 1) / (2 * N_val)) * R ^ 2 := by
      have : (1 / 2 : ℝ) * R - S ≤ (1 / 2 : ℝ) * R + N_val * R := by linarith
      have h1 : c * R * ((1 / 2 : ℝ) * R - S) ≤ c * R * ((1 / 2 : ℝ) * R + N_val * R) :=
        mul_le_mul_of_nonneg_left this (mul_nonneg hc_pos.le hR.le)
      have h2 : c * R * ((1 / 2 : ℝ) * R + N_val * R) =
          (dt * (2 * N_val + 1) / (2 * N_val)) * R ^ 2 := by
        dsimp [c]; field_simp [hN.ne']; ring
      linarith
    have hR2 : (dt * (2 * N_val + 1) / (2 * N_val)) * R ^ 2 < R ^ 2 := by
      have : dt * (2 * N_val + 1) / (2 * N_val) < 1 := (div_lt_one (by linarith)).mpr hdt_bound
      nlinarith [sq_pos_of_pos hR]
    linarith [show R * (D - R) = R * D - R ^ 2 by ring]
  have hnum_pos : 0 < R * D - c * R * ((1 / 2 : ℝ) * R - S) := by
    linarith [mul_pos hR (sub_pos.mpr hD_gt)]
  have hDR_gt : c * R / ν < D - R := by
    rw [div_lt_iff₀ hν]
    have hnu_eq : nuTilde N_val dt R xd xi Ai =
        c * ((R * D - c * R * ((1 / 2 : ℝ) * R - S)) / (R - D) ^ 2) := rfl
    rw [hnu_eq, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_ne_zero (by linarith))] at hnu_le
    have hsq : (R - D) ^ 2 = (D - R) ^ 2 := by ring
    rw [hsq] at hnu_le
    have h1 : c * (R * (D - R)) < c * (R * D - c * R * ((1 / 2 : ℝ) * R - S)) :=
      mul_lt_mul_of_pos_left hnum_lb hc_pos
    have h2 : c * (R * (D - R)) = (D - R) * (c * R) := by ring
    nlinarith
  have habs_eq : |d + c * Ai| = D + c * S := by
    rcases lt_or_gt_of_ne (abs_pos.mp (hR.trans hD_gt)) with hd_neg | hd_pos
    · rw [Real.sign_of_neg hd_neg] at hsame
      dsimp only [D, S]; rw [abs_of_neg hd_neg, Real.sign_of_neg hd_neg]
      have hw_le : (1 - c) * d + c * Ai ≤ 0 := by dsimp only [d, c]; linarith
      have hcd : c * d < 0 := mul_neg_of_pos_of_neg hc_pos hd_neg
      have : d + c * Ai ≤ 0 := by linarith
      rw [abs_of_nonpos this]; ring
    · rw [Real.sign_of_pos hd_pos] at hsame
      dsimp only [D, S]; rw [abs_of_pos hd_pos, Real.sign_of_pos hd_pos]
      have hw_ge : 0 ≤ (1 - c) * d + c * Ai := by dsimp only [d, c]; linarith
      have hcd : 0 < c * d := mul_pos hc_pos hd_pos
      have : 0 ≤ d + c * Ai := by linarith
      rw [abs_of_nonneg this]; ring
  exact ⟨hDR_gt, hnu_le, habs_eq, hnum_pos.le⟩

private lemma noLie_outer_opp_sign_bound {N_val R dt d Ai M : ℝ}
    (hN : 0 < N_val) (hR : 0 < R) (hdt0 : 0 < dt) (hD_gt : R < |d|) (hD_le : |d| ≤ M)
    (hA_lb : -N_val * R ≤ Real.sign d * Ai)
    (hopp : Real.sign d * ((1 - dt / N_val) * d + (dt / N_val) * Ai) < 0) :
    |d + (dt / N_val) * Ai| ≤ max ((dt / N_val) * M) (dt * R) := by
  set c := dt / N_val
  set w := (1 - c) * d + c * Ai
  have hc_pos : 0 < c := div_pos hdt0 hN
  have hcN : c * N_val = dt := div_mul_cancel₀ dt hN.ne'
  rcases lt_or_gt_of_ne (abs_pos.mp (hR.trans hD_gt)) with hd_neg | hd_pos
  · rw [Real.sign_of_neg hd_neg] at hopp
    have hw_pos : 0 < w := by dsimp only [w, c]; linarith
    have hd_lt : d < -R := by rw [abs_of_neg hd_neg] at hD_gt; linarith
    have hA_ub : Ai ≤ N_val * R := by rw [Real.sign_of_neg hd_neg] at hA_lb; linarith
    have hlow : -(c * M) ≤ d + c * Ai := by
      have : -M ≤ d := (abs_le.mp hD_le).1
      have : d + c * Ai = w + c * d := by dsimp only [w]; ring
      nlinarith
    have hhigh : d + c * Ai ≤ dt * R := by
      have : c * Ai ≤ dt * R := by nlinarith
      linarith
    exact abs_le.mpr ⟨by linarith [le_max_left (c * M) (dt * R)],
      by linarith [le_max_right (c * M) (dt * R)]⟩
  · rw [Real.sign_of_pos hd_pos] at hopp
    have hw_neg : w < 0 := by dsimp only [w, c]; linarith
    have hd_gt : R < d := by rw [abs_of_pos hd_pos] at hD_gt; linarith
    have hA_lb' : -N_val * R ≤ Ai := by rw [Real.sign_of_pos hd_pos] at hA_lb; linarith
    have hhigh : d + c * Ai ≤ c * M := by
      have : d ≤ M := (abs_le.mp hD_le).2
      have : d + c * Ai = w + c * d := by dsimp only [w]; ring
      nlinarith
    have hlow : -(dt * R) ≤ d + c * Ai := by
      have : -(dt * R) ≤ c * Ai := by nlinarith
      linarith
    exact abs_le.mpr ⟨by linarith [le_max_right (c * M) (dt * R)],
      by linarith [le_max_left (c * M) (dt * R)]⟩

private lemma nuTilde_outer_linear_step {R c ν M₀ M D S : ℝ}
    (hR : 0 < R) (hc : 0 < c) (hc_half : c < 1 / 2) (hν : 0 < ν)
    (hMR : R < M) (hMM₀ : M ≤ M₀) (hDR : R < D) (hDM : D ≤ M)
    (hDR_gt : c * R / ν < D - R)
    (hnum : 0 ≤ R * D - c * R * ((1 / 2 : ℝ) * R - S))
    (hnu_le : c * ((R * D - c * R * ((1 / 2 : ℝ) * R - S)) / (R - D) ^ 2) ≤ ν)
    (hν_ub : ν < c * R * (M₀ - (1 / 2 : ℝ) * c * R) / (M₀ - R) ^ 2) :
    let γ := c * R * (M₀ - (1 / 2 : ℝ) * c * R) / (M₀ - R) ^ 2 - ν
    (D + c * S) - R ≤ (1 - γ / ν) * (M - R) := by
  dsimp only
  set ν₀ := c * R * (M₀ - (1 / 2 : ℝ) * c * R) / (M₀ - R) ^ 2
  set γ := ν₀ - ν
  have hγ : 0 < γ := sub_pos.mpr hν_ub
  have hMR_pos : 0 < M - R := sub_pos.mpr hMR
  have hM₀R_pos : 0 < M₀ - R := sub_pos.mpr (hMR.trans_le hMM₀)
  have hcr_pos : 0 < c * R := mul_pos hc hR
  have hmono_M :
      (M₀ - (1 / 2 : ℝ) * c * R) / (M₀ - R) ^ 2 ≤ (M - (1 / 2 : ℝ) * c * R) / (M - R) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hM₀R_pos) (sq_pos_of_pos hMR_pos)]
    have hdecomp :
        (M - (1 / 2 : ℝ) * c * R) * (M₀ - R) ^ 2 - (M₀ - (1 / 2 : ℝ) * c * R) * (M - R) ^ 2 =
          (M₀ - M) * ((M - R) * (M₀ - R) + (1 - (1 / 2 : ℝ) * c) * R * ((M - R) + (M₀ - R))) := by
      ring
    have hp1 : 0 ≤ (M - R) * (M₀ - R) := mul_nonneg hMR_pos.le hM₀R_pos.le
    have hp2 : 0 ≤ (1 - (1 / 2 : ℝ) * c) * R * ((M - R) + (M₀ - R)) :=
      mul_nonneg (mul_nonneg (by linarith) hR.le) (by linarith)
    have hprod : 0 ≤
        (M₀ - M) * ((M - R) * (M₀ - R) + (1 - (1 / 2 : ℝ) * c) * R * ((M - R) + (M₀ - R))) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hν₀_le : ν₀ ≤ c * R * (M - (1 / 2 : ℝ) * c * R) / (M - R) ^ 2 := by
    dsimp only [ν₀]; rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hmono_M hcr_pos.le
  have hnu_ge : c * R * (D - (1 / 2 : ℝ) * c * R + c * S) / (M - R) ^ 2 ≤
      c * ((R * D - c * R * ((1 / 2 : ℝ) * R - S)) / (R - D) ^ 2) := by
    have hnum_pos : 0 ≤ c * R * (D - (1 / 2 : ℝ) * c * R + c * S) := by
      have : c * R * (D - (1 / 2 : ℝ) * c * R + c * S) =
          c * (R * D - c * R * ((1 / 2 : ℝ) * R - S)) := by ring
      linarith [mul_nonneg hc.le hnum]
    have hsq_le : (R - D) ^ 2 ≤ (M - R) ^ 2 := by
      have : (R - D) ^ 2 = (D - R) ^ 2 := by ring
      rw [this]; nlinarith
    have hrew : c * ((R * D - c * R * ((1 / 2 : ℝ) * R - S)) / (R - D) ^ 2) =
        c * R * (D - (1 / 2 : ℝ) * c * R + c * S) / (R - D) ^ 2 := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_left hnum_pos (sq_pos_of_ne_zero (by linarith)) hsq_le
  have hquad_step : D + c * S ≤ M - (γ / (c * R)) * (M - R) ^ 2 := by
    have h1 : c * R * (D - (1 / 2 : ℝ) * c * R + c * S) / (M - R) ^ 2 ≤
        c * R * (M - (1 / 2 : ℝ) * c * R) / (M - R) ^ 2 - γ := by dsimp only [γ]; linarith
    rw [div_sub' (sq_pos_of_pos hMR_pos).ne',
      div_le_div_iff_of_pos_right (sq_pos_of_pos hMR_pos)] at h1
    have h2 : (c * R) * (D + c * S) ≤ (c * R) * (M - (γ / (c * R)) * (M - R) ^ 2) := by
      have h3 : (c * R) * (M - (γ / (c * R)) * (M - R) ^ 2) = c * R * M - γ * (M - R) ^ 2 := by
        field_simp [hcr_pos.ne']
      linarith
    exact le_of_mul_le_mul_left h2 hcr_pos
  have h1 : (γ / ν) * (M - R) ≤ (γ / (c * R)) * (M - R) ^ 2 := by
    have h2 : (γ / (c * R)) * (M - R) ^ 2 = (γ / ν) * ((ν / (c * R)) * (M - R)) * (M - R) := by
      field_simp [hcr_pos.ne', hν.ne']
    have h3 : 1 ≤ (ν / (c * R)) * (M - R) := by
      rw [div_mul_eq_mul_div, one_le_div hcr_pos]
      have h4 := (div_lt_iff₀ hν).mp hDR_gt
      nlinarith
    have h4 : 0 ≤ (γ / ν) * (M - R) := mul_nonneg (div_nonneg hγ.le hν.le) hMR_pos.le
    nlinarith
  linarith

private lemma dt_bounds_of_lt_ratio {N : ℕ} (hN : 2 ≤ N) {dt : ℝ}
    (hdt1 : dt < 2 * (N : ℝ) / (2 * (N : ℝ) + 1)) :
    dt < 1 ∧ dt / (N : ℝ) < 1 / 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hdt_bound : dt * (2 * (N : ℝ) + 1) < 2 * (N : ℝ) := (lt_div_iff₀ (by linarith)).mp hdt1
  refine ⟨by nlinarith, ?_⟩
  have : (dt / (N : ℝ)) * (2 * (N : ℝ) + 1) < 2 := by field_simp [hNpos.ne']; linarith
  nlinarith

private lemma bcMicroStep_outer_contraction {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {R dt ν xd M₀ : ℝ} (hR : 0 < R) (hdt0 : 0 < dt)
    (hdt1 : dt < 2 * (N : ℝ) / (2 * (N : ℝ) + 1)) (hν : 0 < ν)
    (hM₀ : R < M₀) (hν_ub : ν < (dt / (N : ℝ)) * R * (M₀ - (1 / 2 : ℝ) * (dt / (N : ℝ)) * R) /
      (M₀ - R) ^ 2) :
    ∃ q₁ : ℝ, 0 ≤ q₁ ∧ q₁ < 1 ∧
      ∀ x : Fin N → ℝ, R < bcMaxDeviation hN xd x → bcMaxDeviation hN xd x ≤ M₀ →
        bcMaxDeviation hN xd (bcMicroStep R hR.le dt ν xd x) - R ≤
          q₁ * (bcMaxDeviation hN xd x - R) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨hdt_lt1, hc_half⟩ := dt_bounds_of_lt_ratio hN hdt1
  set c := dt / (N : ℝ)
  have hc_pos : 0 < c := div_pos hdt0 hNpos
  set ν₀ := c * R * (M₀ - (1 / 2 : ℝ) * c * R) / (M₀ - R) ^ 2
  set γ := ν₀ - ν
  have hγ : 0 < γ := sub_pos.mpr hν_ub
  set q₁ := max (max (1 - c) (1 - c * R / M₀)) (max (1 / 2 : ℝ) (1 - γ / ν))
  have hq₁_nonneg : 0 ≤ q₁ := le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hq₁_lt1 : q₁ < 1 := by
    refine max_lt (max_lt (by linarith) ?_) (max_lt (by norm_num) ?_)
    · have : 0 < c * R / M₀ := div_pos (mul_pos hc_pos hR) (by linarith); linarith
    · have : 0 < γ / ν := div_pos hγ hν; linarith
  refine ⟨q₁, hq₁_nonneg, hq₁_lt1, fun x hMR hMM₀ ↦ ?_⟩
  set M := bcMaxDeviation hN xd x
  have hMR_pos : 0 < M - R := sub_pos.mpr hMR
  rw [sub_le_iff_le_add, bcMaxDeviation_def, Finset.sup'_le_iff]
  intro i hi
  rw [← sub_le_iff_le_add]
  obtain ⟨h_in, h_lie, h_nolie⟩ := abs_bcMicroStep_sub_cases hN hR.le hdt0 hdt_lt1.le hν x hi
  set d := x i - xd; set Ai := bcPeerInteraction R x i; set w := (1 - c) * d + c * Ai
  by_cases hdR : |d| ≤ R
  · have h0 : |bcMicroStep R hR.le dt ν xd x i - xd| ≤ (1 - c) * M := h_in hdR
    exact (by nlinarith : |bcMicroStep R hR.le dt ν xd x i - xd| - R ≤
      (1 - c) * (M - R)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hMR_pos.le)
  · have hD_gt : R < |d| := lt_of_not_ge hdR
    have hD_le : |d| ≤ M := abs_sub_le_bcMaxDeviation hN xd x hi
    have hA_lb : -(N : ℝ) * R ≤ Real.sign d * Ai :=
      neg_mul_le_sign_mul_bcPeerInteraction_of_gt hR hD_gt
    by_cases hlie : bcShouldLie (N : ℝ) dt ν xd (x i)
        (projIntervalOn (x i - R) (x i + R) (by linarith)
          (bcUnconstrainedLie (N : ℝ) dt ν xd (x i) Ai)) Ai
    · set qA := max (1 - c) (1 - c * R / M₀)
      have hqA_nn : 0 ≤ qA * (M - R) := by
        have hle1 : c * R / M₀ ≤ 1 := (div_le_one (by linarith)).mpr (by nlinarith)
        exact mul_nonneg ((by linarith : 0 ≤ 1 - c * R / M₀).trans (le_max_right _ _)) hMR_pos.le
      have hdiv : c * R / M₀ * (M - R) ≤ c * R := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        linarith [mul_le_mul_of_nonneg_left (by linarith : M - R ≤ M₀) (mul_pos hc_pos hR).le]
      have hsub : max ((1 - c) * M) (max (M - c * R) R) ≤ R + qA * (M - R) := by
        have hqA1 : (1 - c) * (M - R) ≤ qA * (M - R) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hMR_pos.le
        have hqA2 : (1 - c * R / M₀) * (M - R) ≤ qA * (M - R) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hMR_pos.le
        exact max_le (by nlinarith) (max_le (by linarith) (by linarith))
      have hqA : qA * (M - R) ≤ q₁ * (M - R) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hMR_pos.le
      linarith [h_lie hD_gt hlie]
    · rw [h_nolie hD_gt hlie]
      by_cases hsame : 0 ≤ Real.sign d * w
      · obtain ⟨hDR_gt, hnu_le, habs_eq, hnum⟩ :=
          noLie_outer_same_sign_bounds hNpos hR hdt0 hdt1 hν hD_gt hA_lb hsame hlie
        rw [habs_eq]
        exact (nuTilde_outer_linear_step hR hc_pos hc_half hν hMR hMM₀ hD_gt hD_le
          hDR_gt hnum hnu_le hν_ub).trans (mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_right _ _)) hMR_pos.le)
      · push Not at hsame
        have hopp : |d + dt / (N : ℝ) * Ai| ≤ max ((dt / (N : ℝ)) * M) (dt * R) :=
          noLie_outer_opp_sign_bound hNpos hR hdt0 hD_gt hD_le hA_lb hsame
        have hq2 : (1 / 2 : ℝ) * (M - R) ≤ q₁ * (M - R) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hMR_pos.le
        have hmax_le : max ((dt / (N : ℝ)) * M) (dt * R) ≤ R + (1 / 2 : ℝ) * (M - R) :=
          max_le (by dsimp only [c] at hc_half; nlinarith) (by nlinarith)
        linarith

private lemma bcMicroStep_enter_radius {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {R dt ν xd : ℝ} (hR : 0 < R) (hdt0 : 0 < dt)
    (hdt1 : dt < 2 * (N : ℝ) / (2 * (N : ℝ) + 1)) (hν : 0 < ν)
    {y : Fin N → ℝ} (hMR : R < bcMaxDeviation hN xd y)
    (hM_close : bcMaxDeviation hN xd y ≤ R + min ((dt / (N : ℝ)) * R / 2)
      (min ((dt / (N : ℝ)) * R) ((dt / (N : ℝ)) * R / ν))) :
    bcMaxDeviation hN xd (bcMicroStep R hR.le dt ν xd y) ≤ R := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨hdt_lt1, hc_half⟩ := dt_bounds_of_lt_ratio hN hdt1
  set c := dt / (N : ℝ)
  have hc_pos : 0 < c := div_pos hdt0 hNpos
  set M := bcMaxDeviation hN xd y
  have hδ1 : M ≤ R + c * R / 2 :=
    hM_close.trans (by linarith [min_le_left (c * R / 2) (min (c * R) (c * R / ν))])
  have hδ2 : M ≤ R + c * R :=
    hM_close.trans
      (by linarith [(min_le_right (c * R / 2) (min (c * R) (c * R / ν))).trans (min_le_left _ _)])
  have hδ3 : M ≤ R + c * R / ν :=
    hM_close.trans
      (by linarith [(min_le_right (c * R / 2) (min (c * R) (c * R / ν))).trans (min_le_right _ _)])
  rw [bcMaxDeviation_def, Finset.sup'_le_iff]
  intro i hi
  obtain ⟨h_in, h_lie, h_nolie⟩ := abs_bcMicroStep_sub_cases hN hR.le hdt0 hdt_lt1.le hν y hi
  set d := y i - xd; set Ai := bcPeerInteraction R y i; set w := (1 - c) * d + c * Ai
  by_cases hdR : |d| ≤ R
  · exact (h_in hdR).trans (by nlinarith)
  · have hD_gt : R < |d| := lt_of_not_ge hdR
    have hD_le : |d| ≤ M := abs_sub_le_bcMaxDeviation hN xd y hi
    have hA_lb : -(N : ℝ) * R ≤ Real.sign d * Ai :=
      neg_mul_le_sign_mul_bcPeerInteraction_of_gt hR hD_gt
    by_cases hlie : bcShouldLie (N : ℝ) dt ν xd (y i)
        (projIntervalOn (y i - R) (y i + R) (by linarith)
          (bcUnconstrainedLie (N : ℝ) dt ν xd (y i) Ai)) Ai
    · exact (h_lie hD_gt hlie).trans (max_le (by nlinarith) (max_le (by linarith) le_rfl))
    · rw [h_nolie hD_gt hlie]
      by_cases hsame : 0 ≤ Real.sign d * w
      · exfalso
        obtain ⟨hDR_gt, _, _, _⟩ :=
          noLie_outer_same_sign_bounds hNpos hR hdt0 hdt1 hν hD_gt hA_lb hsame hlie
        linarith
      · push Not at hsame
        exact (noLie_outer_opp_sign_bound hNpos hR hdt0 hD_gt hD_le hA_lb hsame).trans
          (max_le (by nlinarith) (by nlinarith))

/-- **Proposition 5.1 (trivial initial regime)** (`prop:nu-cond-boundedcon`, line 944): when
all truth-telling agents initially lie within the liar's confidence radius (`|x_j^0 - x_d| ≤ R`),
`0 < Δt ≤ 1`, and `0 < ν`, the closed-loop dynamics `bcMicroStep` achieve geometric consensus at
`x_d` with `|y_i^n - x_i^n| ≤ R` at every time step. -/
theorem prop_nu_cond_boundedcon_within_radius {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {R dt ν xd : ℝ} {x : ℕ → Fin N → ℝ}
    (hR : 0 ≤ R) (hdt0 : 0 < dt) (hdt1 : dt ≤ 1) (hν0 : 0 < ν)
    (hwithin : ∀ j ∈ Finset.univ.erase 0, |x 0 j - xd| ≤ R)
    (hstep : ∀ n i, x (n + 1) i = bcMicroStep R hR dt ν xd (x n) i) :
    (∀ n, bcMaxDeviation hN xd (x n) ≤ (1 - dt / (N : ℝ)) ^ n * bcMaxDeviation hN xd (x 0)) ∧
      (∀ i ∈ Finset.univ.erase 0, Filter.Tendsto (fun n ↦ x n i) Filter.atTop (nhds xd)) ∧
      ∀ n, ∀ i ∈ Finset.univ.erase 0,
        |bcMicroControl R hR dt ν xd (x n) i - x n i| ≤ R := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hc_pos : 0 < dt / (N : ℝ) := div_pos hdt0 hNpos
  have hc_lt1 : dt / (N : ℝ) < 1 := (div_lt_one hNpos).mpr (by linarith)
  have hq0 : 0 ≤ 1 - dt / (N : ℝ) := by linarith
  have hq1 : 1 - dt / (N : ℝ) < 1 := by linarith
  have hMn_le : ∀ n, bcMaxDeviation hN xd (x n) ≤ R := by
    intro n; induction n with
    | zero => rw [bcMaxDeviation_def, Finset.sup'_le_iff]; exact hwithin
    | succ n ih =>
      rw [show x (n + 1) = bcMicroStep R hR dt ν xd (x n) from funext (hstep n)]
      exact (bcMicroStep_maxDeviation_le hN hR hdt0 hdt1 hν0 (x n)).trans ih
  have hdecay : ∀ n,
      bcMaxDeviation hN xd (x n) ≤ (1 - dt / (N : ℝ)) ^ n * bcMaxDeviation hN xd (x 0) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [show x (n + 1) = bcMicroStep R hR dt ν xd (x n) from funext (hstep n)]
      exact (bcMicroStep_within_radius_step hN hR hdt0 hdt1 hν0 (hMn_le n)).1.trans
        ((mul_le_mul_of_nonneg_left ih hq0).trans (le_of_eq (by ring)))
  refine ⟨hdecay, fun i hi ↦ ?_,
    fun n ↦ (bcMicroStep_within_radius_step hN hR hdt0 hdt1 hν0 (hMn_le n)).2⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun n ↦ (abs_sub_le_bcMaxDeviation hN xd (x n) hi).trans (hdecay n))
    (by simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (bcMaxDeviation hN xd (x 0)))

/-- **Full Closed-Loop Proposition 5.1** (`prop:nu-cond-boundedcon`, line 917): for `N ≥ 2`,
`0 < R`, `0 < Δt < 2N / (2N + 1)`, and `0 < ν < ν̃(R)` where `k` maximizes `|x_j^0 - x_d|`
over truth-telling agents (`|x_k^0 - x_d| > R`), the closed-loop microscopic dynamics `bcMicroStep`
1. never increase the maximum deviation `max_{i ≠ 0} |x_i^n - x_d|`,
2. drive every truth-telling agent `x_i^n` (`i ≠ 0`) to `x_d` as `n → ∞`, and
3. enter the global communication regime `|y_i^n - x_i^n| ≤ R` for all `i ≠ 0` after finitely
   many steps `N₀`. -/
theorem prop_nu_cond_boundedcon {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {R dt ν xd : ℝ} {x : ℕ → Fin N → ℝ} {k : Fin N}
    (hR : 0 < R) (hdt0 : 0 < dt) (hdt1 : dt < 2 * (N : ℝ) / (2 * (N : ℝ) + 1))
    (hk : k ∈ Finset.univ.erase 0)
    (hmax : ∀ j ∈ Finset.univ.erase 0, |x 0 j - xd| ≤ |x 0 k - xd|)
    (hK : R < |x 0 k - xd|)
    (hν0 : 0 < ν)
    (hν_lt : ν < nuTilde (N : ℝ) dt R xd (x 0 k) (bcPeerInteraction R (x 0) k))
    (hstep : ∀ n i, x (n + 1) i = bcMicroStep R hR.le dt ν xd (x n) i) :
    (∀ n, bcMaxDeviation hN xd (x (n + 1)) ≤ bcMaxDeviation hN xd (x n)) ∧
      (∀ i ∈ Finset.univ.erase 0, Filter.Tendsto (fun n ↦ x n i) Filter.atTop (nhds xd)) ∧
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ i ∈ Finset.univ.erase 0,
        |bcMicroControl R hR.le dt ν xd (x n) i - x n i| ≤ R := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hdt_lt1 : dt < 1 := (dt_bounds_of_lt_ratio hN hdt1).1
  have hnonexp : ∀ n, bcMaxDeviation hN xd (x (n + 1)) ≤ bcMaxDeviation hN xd (x n) := fun n ↦ by
    rw [show x (n + 1) = bcMicroStep R hR.le dt ν xd (x n) from funext (hstep n)]
    exact bcMicroStep_maxDeviation_le hN hR.le hdt0 hdt_lt1.le hν0 (x n)
  have hmono : Antitone (fun n ↦ bcMaxDeviation hN xd (x n)) := antitone_nat_of_succ_le hnonexp
  set M₀ := bcMaxDeviation hN xd (x 0)
  have hM₀_eq : M₀ = |x 0 k - xd| := by
    refine le_antisymm ?_ (abs_sub_le_bcMaxDeviation hN xd (x 0) hk)
    dsimp only [M₀]; rw [bcMaxDeviation_def, Finset.sup'_le_iff]; exact hmax
  have hM₀_gt : R < M₀ := hM₀_eq.symm ▸ hK
  have hA₀_nonpos : Real.sign (x 0 k - xd) * bcPeerInteraction R (x 0) k ≤ 0 := by
    rw [bcPeerInteraction_def, Finset.mul_sum]
    refine Finset.sum_nonpos fun j hj ↦ ?_
    by_cases hdist : |x 0 j - x 0 k| ≤ R
    · rw [boundedConfidenceKernel_of_le hdist, one_mul]
      have hkj := hmax j hj
      rcases lt_trichotomy (x 0 k - xd) 0 with hlt | heq | hgt
      · simp only [Real.sign_of_neg hlt, neg_one_mul]; rw [abs_of_neg hlt,
        abs_le] at hkj; linarith [hkj.1]
      · exfalso; simp [heq] at hK; linarith
      · simp only [Real.sign_of_pos hgt, one_mul]; rw [abs_of_pos hgt,
        abs_le] at hkj; linarith [hkj.2]
    · rw [boundedConfidenceKernel_of_gt (lt_of_not_ge hdist), zero_mul, mul_zero]
  set c := dt / (N : ℝ)
  have hc_pos : 0 < c := div_pos hdt0 hNpos
  have hν_ub : ν < c * R * (M₀ - (1 / 2 : ℝ) * c * R) / (M₀ - R) ^ 2 := by
    refine hν_lt.trans_le ?_
    rw [nuTilde_def, hM₀_eq]
    have hden_pos : 0 < (|x 0 k - xd| - R) ^ 2 := sq_pos_of_ne_zero (by linarith)
    have hsq : (R - |x 0 k - xd|) ^ 2 = (|x 0 k - xd| - R) ^ 2 := by ring
    rw [← mul_div_assoc, hsq]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have : c * R * ((1 / 2 : ℝ) * R) ≤
        c * R * ((1 / 2 : ℝ) * R - Real.sign (x 0 k - xd) * bcPeerInteraction R (x 0) k) := by
      gcongr; linarith
    dsimp only [c]; nlinarith
  obtain ⟨q₁, hq₁_nonneg, hq₁_lt1, houter⟩ :=
    bcMicroStep_outer_contraction hN hR hdt0 hdt1 hν0 hM₀_gt hν_ub
  set δ_entry := min (c * R / 2) (min (c * R) (c * R / ν))
  have hδ_pos : 0 < δ_entry :=
    lt_min (div_pos (mul_pos hc_pos hR) (by norm_num))
      (lt_min (mul_pos hc_pos hR) (div_pos (mul_pos hc_pos hR) hν0))
  have hex_within : ∃ N₀ : ℕ, bcMaxDeviation hN xd (x N₀) ≤ R := by
    have htend : Filter.Tendsto (fun n : ℕ ↦ q₁ ^ n * (M₀ - R)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₁_nonneg hq₁_lt1).mul_const (M₀ - R)
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend δ_entry hδ_pos
    have hm_lt : q₁ ^ m * (M₀ - R) < δ_entry := by
      have h0 := hm m (le_refl m)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (pow_nonneg hq₁_nonneg m) (by linarith))] at h0
      exact h0
    by_cases halready : ∃ n ≤ m, bcMaxDeviation hN xd (x n) ≤ R
    · obtain ⟨n, _, hn⟩ := halready; exact ⟨n, hn⟩
    · push Not at halready
      have hpow : ∀ n ≤ m, bcMaxDeviation hN xd (x n) - R ≤ q₁ ^ n * (M₀ - R) := by
        intro n
        induction n with
        | zero => intro _; simp [M₀]
        | succ n ih =>
          intro hnm
          rw [show x (n + 1) = bcMicroStep R hR.le dt ν xd (x n) from funext (hstep n)]
          calc
            bcMaxDeviation hN xd (bcMicroStep R hR.le dt ν xd (x n)) - R
              ≤ q₁ * (bcMaxDeviation hN xd (x n) - R) :=
                houter (x n) (halready n (by omega)) (hmono (Nat.zero_le n))
            _ ≤ q₁ * (q₁ ^ n * (M₀ - R)) := mul_le_mul_of_nonneg_left (ih (by omega)) hq₁_nonneg
            _ = q₁ ^ (n + 1) * (M₀ - R) := by ring
      refine ⟨m + 1, ?_⟩
      rw [show x (m + 1) = bcMicroStep R hR.le dt ν xd (x m) from funext (hstep m)]
      exact bcMicroStep_enter_radius hN hR hdt0 hdt1 hν0 (halready m (le_refl m))
        (by linarith [hpow m (le_refl m)])
  obtain ⟨N₀, hN₀⟩ := hex_within
  have hwithin_N₀ : ∀ j ∈ Finset.univ.erase 0, |x N₀ j - xd| ≤ R := fun j hj ↦
    (abs_sub_le_bcMaxDeviation hN xd (x N₀) hj).trans hN₀
  have hshift := prop_nu_cond_boundedcon_within_radius hN (x := fun k ↦ x (N₀ + k))
    hR.le hdt0 hdt_lt1.le hν0 hwithin_N₀ (fun k i ↦ by
      rw [show N₀ + (k + 1) = (N₀ + k) + 1 by omega]; exact hstep (N₀ + k) i)
  refine ⟨hnonexp, fun i hi ↦ ?_, ⟨N₀, fun n hn ↦ ?_⟩⟩
  · have ht : Filter.Tendsto (fun k ↦ x (k + N₀) i) Filter.atTop (nhds xd) := by
      simpa [Nat.add_comm] using hshift.2.1 i hi
    exact (Filter.tendsto_add_atTop_iff_nat N₀).mp ht
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hshift.2.2 k

/-- Unconditional non-vacuity witness instantiating all hypotheses and conclusions of
`prop_nu_cond_boundedcon` on `N = 3`, `R = 1 / 5`, `dt = 1 / 2`, `xd = 0`,
`x 0 = ![0, 4 / 5, 11 / 20]`, and `ν = 1 / 20`. -/
theorem prop_nu_cond_boundedcon_witness :
    let hN : 2 ≤ (3 : ℕ) := by decide
    let R : ℝ := 1 / 5
    let hR : 0 < R := by norm_num
    let dt : ℝ := 1 / 2
    let ν : ℝ := 1 / 20
    let xd : ℝ := 0
    let x : ℕ → Fin 3 → ℝ :=
      Nat.rec ![0, 4 / 5, 11 / 20] (fun _ prev ↦ bcMicroStep R hR.le dt ν xd prev)
    (∀ n, bcMaxDeviation hN xd (x (n + 1)) ≤ bcMaxDeviation hN xd (x n)) ∧
      (∀ i ∈ Finset.univ.erase 0, Filter.Tendsto (fun n ↦ x n i) Filter.atTop (nhds xd)) ∧
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ i ∈ Finset.univ.erase 0,
        |bcMicroControl R hR.le dt ν xd (x n) i - x n i| ≤ R := by
  dsimp only
  have hN : 2 ≤ (3 : ℕ) := by decide
  have hR : (0 : ℝ) < 1 / 5 := by norm_num
  have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  set x : ℕ → Fin 3 → ℝ :=
    Nat.rec ![0, 4 / 5, 11 / 20] (fun _ prev ↦ bcMicroStep (1 / 5) hR.le (1 / 2) (1 / 20) 0 prev)
  have hx0_1 : x 0 1 = 4 / 5 := rfl
  have hx0_2 : x 0 2 = 11 / 20 := rfl
  have hA0 : bcPeerInteraction (1 / 5) (x 0) 1 = 0 := by
    rw [bcPeerInteraction_def, herase, Finset.sum_pair (by decide), hx0_1, hx0_2,
      boundedConfidenceKernel_def, boundedConfidenceKernel_def]
    norm_num
  refine prop_nu_cond_boundedcon hN (R := 1 / 5) (dt := 1 / 2) (ν := 1 / 20) (xd := 0) (x := x)
    (k := 1) hR (by norm_num) (by norm_num) (by decide) ?_ ?_ (by norm_num) ?_ (fun _ _ ↦ rfl)
  · intro j hj
    rw [herase, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> norm_num [hx0_1, hx0_2]
  · rw [hx0_1]; norm_num
  · rw [hA0, hx0_1, nuTilde_def]
    norm_num [Real.sign_of_pos]

end Papers.arxiv_2512_11617
