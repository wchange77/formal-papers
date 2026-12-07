module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and Christina Fragouli,
"Top-P Sensor Selection for Target Localization", arXiv:2604.07020 (v2),
https://arxiv.org/abs/2604.07020. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Log-Distance Linear Spline Propagation Model (`arXiv:2604.07020`, Section IV-B)

Formalizes the piecewise-linear log-distance spline propagation model and online Gaussian
likelihood evaluation from Section IV-B (*Modeling via Spline Fitting*, `\label{subsec:spline}`) of
Kaan Buyukkalayci, Kyle Pak, Merve Karakas, Xinlin Li, and Christina Fragouli,
*Top-P Sensor Selection for Target Localization* (`arXiv:2604.07020v2`).

## Main declarations

* `Papers.«arxiv-2604.07020».splineLocalMean`, `splineLocalMean_def`,
  `continuousOn_splineLocalMean`: per-bin log-distance path-loss mean
  `P0 - η * 10 * log₁₀ d`.
* `Papers.«arxiv-2604.07020».LogLinearSpline`: continuous `L`-bin log-distance linear spline
  with strictly increasing positive knots `b₀ < ... < b_L`, per-bin parameters `(P_{o,w}, η_w)`,
  positive residual variances `σ²_w`, and continuity at all interior bin boundaries.
* `Papers.«arxiv-2604.07020».splineLookupBin`, `Papers.«arxiv-2604.07020».splineEval`,
  `splineEval_eq_on_closedBin`, `continuousOn_splineEval`: constructive bin lookup, spline
  evaluation, global continuity on `(0, ∞)`, and piecewise linearity in `u = log₁₀ d`
  (`splineEval_ten_rpow`, `continuous_splineEval_ten_rpow`).
* `Papers.«arxiv-2604.07020».splineGaussianLikelihood`, `splineGaussianLikelihood_pos`:
  online per-sensor Gaussian likelihood `N(z; μ_{w*}(d), σ²_{w*})`.
* `Papers.«arxiv-2604.07020».exists_nondegenerate_logLinearSpline_eight`: intended-domain
  witness for the 8-bin experimental spline configuration.

## Source correspondence

* Section IV-B (`\label{subsec:spline}`):
  `\mu_{i,w}(d)`, knot continuity, global spline continuity in `\log_{10}(d)`, and online
  Gaussian likelihood `p(z_i \mid h)`.

-/

public section

namespace Papers.arxiv_2604_07020

open ProbabilityTheory
open scoped Real

/-! ### Local log-distance propagation model -/

/-- Local log-distance mean received signal strength `P0 - η * 10 * log₁₀ d` on a distance bin. -/
noncomputable def splineLocalMean (P0 η d : ℝ) : ℝ :=
  P0 - η * 10 * Real.logb 10 d

/-- Definitional equation for `splineLocalMean`. -/
lemma splineLocalMean_def (P0 η d : ℝ) :
    splineLocalMean P0 η d = P0 - η * 10 * Real.logb 10 d := by rfl

@[simp]
lemma splineLocalMean_one (P0 η : ℝ) :
    splineLocalMean P0 η 1 = P0 := by
  simp [splineLocalMean]

@[simp]
lemma splineLocalMean_zero_param (d : ℝ) :
    splineLocalMean 0 0 d = 0 := by
  simp [splineLocalMean]

@[simp]
lemma splineLocalMean_add (P0₁ P0₂ η₁ η₂ d : ℝ) :
    splineLocalMean (P0₁ + P0₂) (η₁ + η₂) d =
      splineLocalMean P0₁ η₁ d + splineLocalMean P0₂ η₂ d := by
  simp [splineLocalMean]
  ring

@[simp]
lemma splineLocalMean_smul (c P0 η d : ℝ) :
    splineLocalMean (c * P0) (c * η) d = c * splineLocalMean P0 η d := by
  simp [splineLocalMean]
  ring

/-- The local log-distance mean function `d ↦ P0 - η * 10 * log₁₀ d` is continuous on `(0, ∞)`. -/
theorem continuousOn_splineLocalMean (P0 η : ℝ) :
    ContinuousOn (splineLocalMean P0 η) (Set.Ioi 0) := by
  have hlog : ContinuousOn (fun d : ℝ ↦ Real.logb 10 d) (Set.Ioi 0) := by
    simpa [Real.logb] using
      (Real.continuousOn_log.mono fun d hd ↦ ne_of_gt hd).div_const (Real.log 10)
  have hcont : ContinuousOn (fun d : ℝ ↦ P0 - η * 10 * Real.logb 10 d) (Set.Ioi 0) :=
    continuousOn_const.sub (continuousOn_const.mul hlog)
  exact hcont

/-! ### Continuous log-linear spline structure and bin lookup -/

/-- Continuous log-distance piecewise-linear received signal strength spline with `L` bins,
positive strictly increasing bin boundaries `knots : Fin (L + 1) → ℝ`, per-bin intercepts
`P0`, path-loss exponents `η`, positive residual variances `var`, and continuity across all
interior knots. -/
@[ext]
structure LogLinearSpline (L : ℕ) where
  /-- Strictly increasing positive bin boundary distances `b₀ < b₁ < ... < b_L`. -/
  knots : Fin (L + 1) → ℝ
  /-- Positivity of every knot distance. -/
  knot_pos : ∀ w, 0 < knots w
  /-- Strict monotonicity of the knot sequence. -/
  knot_strictMono : StrictMono knots
  /-- Per-bin reference power intercepts `P_{o,w}`. -/
  intercept : Fin L → ℝ
  /-- Per-bin path-loss exponents `η_w`. -/
  slope : Fin L → ℝ
  /-- Per-bin residual measurement variances `σ²_w`. -/
  var : Fin L → ℝ
  /-- Positivity of every per-bin variance. -/
  var_pos : ∀ w, 0 < var w
  /-- Continuity of the piecewise-linear log-distance mean at every interior knot. -/
  continuous_at_knots : ∀ (w : Fin L) (hw : w.1 + 1 < L),
    splineLocalMean (intercept w) (slope w) (knots ⟨w.1 + 1, by omega⟩) =
      splineLocalMean (intercept ⟨w.1 + 1, hw⟩) (slope ⟨w.1 + 1, hw⟩)
        (knots ⟨w.1 + 1, by omega⟩)

/-- Constructive bin lookup returning the largest bin index `w : Fin L` with
`knots w.castSucc ≤ d`, defaulting to `⟨0, hL⟩` when `d < knots 0`. -/
noncomputable def splineLookupBin {L : ℕ} (hL : 0 < L)
    (knots : Fin (L + 1) → ℝ) (d : ℝ) : Fin L :=
  if hd : d < knots 0 then
    ⟨0, hL⟩
  else
    (Finset.univ.filter fun w : Fin L ↦ knots w.castSucc ≤ d).max'
      ⟨⟨0, hL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hd⟩⟩

/-- Definitional equation for `splineLookupBin`. -/
lemma splineLookupBin_def {L : ℕ} (hL : 0 < L)
    (knots : Fin (L + 1) → ℝ) (d : ℝ) :
    splineLookupBin hL knots d =
      if hd : d < knots 0 then
        ⟨0, hL⟩
      else
        (Finset.univ.filter fun w : Fin L ↦ knots w.castSucc ≤ d).max'
          ⟨⟨0, hL⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, not_lt.mp hd⟩⟩ := by rfl

/-- When `d < knots 0`, `splineLookupBin` defaults to the first bin `⟨0, hL⟩`. -/
@[simp]
theorem splineLookupBin_eq_zero_of_lt {L : ℕ} (hL : 0 < L)
    (knots : Fin (L + 1) → ℝ) {d : ℝ} (hd : d < knots 0) :
    splineLookupBin hL knots d = ⟨0, hL⟩ := by
  rw [splineLookupBin_def, dite_eq_left hd]

/-- When `d ∈ [knots w.castSucc, knots w.succ)` for a strictly increasing knot sequence,
`splineLookupBin` selects bin `w`. -/
theorem splineLookupBin_eq_of_mem_Ico {L : ℕ} (hL : 0 < L)
    {knots : Fin (L + 1) → ℝ} (hk : StrictMono knots) {w : Fin L} {d : ℝ}
    (hd : d ∈ Set.Ico (knots w.castSucc) (knots w.succ)) :
    splineLookupBin hL knots d = w := by
  have h0 : knots 0 ≤ d := le_trans (hk.monotone (Fin.zero_le _)) hd.1
  have hnot : ¬ d < knots 0 := not_lt.mpr h0
  rw [splineLookupBin_def, dite_eq_right hnot]
  refine (Finset.max'_eq_iff _ _ _).mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hd.1⟩, fun b hb ↦ ?_⟩
  have hbd : knots b.castSucc ≤ d := (Finset.mem_filter.mp hb).2
  by_contra hbw
  have hwb : w < b := lt_of_not_ge hbw
  have hle : w.succ ≤ b.castSucc := Fin.le_iff_val_le_val.mpr hwb
  have hknot : knots w.succ ≤ knots b.castSucc := hk.monotone hle
  linarith [hd.2]

/-- When `knots (⟨L - 1, _⟩ : Fin L).castSucc ≤ d` for a strictly increasing knot
sequence, `splineLookupBin` selects the last bin `⟨L - 1, _⟩`. -/
theorem splineLookupBin_eq_last_of_castSucc_le {L : ℕ} (hL : 0 < L)
    {knots : Fin (L + 1) → ℝ} (hk : StrictMono knots) {d : ℝ}
    (hd : knots (⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).castSucc ≤ d) :
    splineLookupBin hL knots d = ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ := by
  let wLast : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
  have hwLast : knots wLast.castSucc ≤ d := hd
  have h0 : knots 0 ≤ d := le_trans (hk.monotone (Fin.zero_le _)) hwLast
  have hnot : ¬ d < knots 0 := not_lt.mpr h0
  rw [splineLookupBin_def, dite_eq_right hnot]
  refine (Finset.max'_eq_iff _ _ _).mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ wLast, hwLast⟩, fun b _ ↦ ?_⟩
  exact Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt b.2)

/-- When `knots (Fin.last L) ≤ d` for a strictly increasing knot sequence,
`splineLookupBin` selects the last bin `⟨L - 1, _⟩`. -/
@[simp]
theorem splineLookupBin_eq_last_of_le {L : ℕ} (hL : 0 < L)
    {knots : Fin (L + 1) → ℝ} (hk : StrictMono knots) {d : ℝ}
    (hd : knots (Fin.last L) ≤ d) :
    splineLookupBin hL knots d = ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ :=
  splineLookupBin_eq_last_of_castSucc_le hL hk
    (le_trans (hk.monotone (Fin.le_last _)) hd)

/-! ### Global spline evaluation, continuity, and log-domain linearity -/

/-- Evaluate the continuous log-distance piecewise-linear spline `sp` at distance `d`. -/
noncomputable def splineEval {L : ℕ} (hL : 0 < L)
    (sp : LogLinearSpline L) (d : ℝ) : ℝ :=
  splineLocalMean (sp.intercept (splineLookupBin hL sp.knots d))
    (sp.slope (splineLookupBin hL sp.knots d)) d

/-- Definitional equation for `splineEval`. -/
lemma splineEval_def {L : ℕ} (hL : 0 < L) (sp : LogLinearSpline L) (d : ℝ) :
    splineEval hL sp d =
      splineLocalMean (sp.intercept (splineLookupBin hL sp.knots d))
        (sp.slope (splineLookupBin hL sp.knots d)) d := by rfl

@[simp]
lemma splineEval_of_lt {L : ℕ} (hL : 0 < L) (sp : LogLinearSpline L)
    {d : ℝ} (hd : d < sp.knots 0) :
    splineEval hL sp d =
      splineLocalMean (sp.intercept ⟨0, hL⟩) (sp.slope ⟨0, hL⟩) d := by
  rw [splineEval_def, splineLookupBin_eq_zero_of_lt hL sp.knots hd]

@[simp]
lemma splineEval_of_last_le {L : ℕ} (hL : 0 < L) (sp : LogLinearSpline L)
    {d : ℝ} (hd : sp.knots (Fin.last L) ≤ d) :
    splineEval hL sp d =
      splineLocalMean (sp.intercept ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)
        (sp.slope ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) d := by
  rw [splineEval_def, splineLookupBin_eq_last_of_le hL sp.knot_strictMono hd]

/-- When `d ∈ [sp.knots w.castSucc, sp.knots w.succ)`, `splineEval` reduces to the
`w`-th local log-distance linear model. -/
lemma splineEval_of_mem_Ico {L : ℕ} (hL : 0 < L) (sp : LogLinearSpline L)
    {w : Fin L} {d : ℝ} (hd : d ∈ Set.Ico (sp.knots w.castSucc) (sp.knots w.succ)) :
    splineEval hL sp d = splineLocalMean (sp.intercept w) (sp.slope w) d := by
  rw [splineEval_def, splineLookupBin_eq_of_mem_Ico hL sp.knot_strictMono hd]

/-- On every closed bin `[b_w, b_{w+1}]`, `splineEval` agrees with the `w`-th local
log-distance linear model, including at the right endpoint `b_{w+1}` by knot continuity. -/
theorem splineEval_eq_on_closedBin {L : ℕ} (hL : 0 < L) (sp : LogLinearSpline L)
    (w : Fin L) (d : ℝ) (hd : d ∈ Set.Icc (sp.knots w.castSucc) (sp.knots w.succ)) :
    splineEval hL sp d = splineLocalMean (sp.intercept w) (sp.slope w) d := by
  rcases lt_or_eq_of_le hd.2 with hlt | rfl
  · rw [splineEval_def, splineLookupBin_eq_of_mem_Ico hL sp.knot_strictMono ⟨hd.1, hlt⟩]
  · by_cases hw : w.1 + 1 < L
    · let w' : Fin L := ⟨w.1 + 1, hw⟩
      have hcast : w'.castSucc = w.succ := Fin.ext rfl
      have hmem : sp.knots w.succ ∈ Set.Ico (sp.knots w'.castSucc) (sp.knots w'.succ) := by
        rw [hcast]
        exact ⟨le_rfl, sp.knot_strictMono (hcast ▸ Fin.castSucc_lt_succ (i := w'))⟩
      rw [splineEval_def, splineLookupBin_eq_of_mem_Ico hL sp.knot_strictMono hmem]
      exact (sp.continuous_at_knots w hw).symm
    · have hlast : w.succ = Fin.last L := Fin.ext (by simp; omega)
      have hwlast : w = ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ := Fin.ext (by simp; omega)
      rw [splineEval_of_last_le hL sp (le_of_eq (congrArg sp.knots hlast.symm)), ← hwlast]

/-- Global continuity of the piecewise-linear log-distance spline on `(0, ∞)`. -/
theorem continuousOn_splineEval {L : ℕ} (hL : 0 < L) (sp : LogLinearSpline L) :
    ContinuousOn (splineEval hL sp) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let S : Unit ⊕ Fin L ⊕ Unit → Set (Set.Ioi (0 : ℝ))
    | Sum.inl () => Subtype.val ⁻¹' Set.Iic (sp.knots 0)
    | Sum.inr (Sum.inl w) => Subtype.val ⁻¹' Set.Icc (sp.knots w.castSucc) (sp.knots w.succ)
    | Sum.inr (Sum.inr ()) => Subtype.val ⁻¹' Set.Ici (sp.knots (Fin.last L))
  have hclosed : ∀ i, IsClosed (S i) := by
    rintro (⟨⟩ | ⟨w⟩ | ⟨⟩)
    · exact isClosed_Iic.preimage continuous_subtype_val
    · exact isClosed_Icc.preimage continuous_subtype_val
    · exact isClosed_Ici.preimage continuous_subtype_val
  have hcov : (⋃ i, S i) = Set.univ := by
    ext ⟨x, hx⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx0 : x ≤ sp.knots 0
    · exact ⟨Sum.inl (), hx0⟩
    · by_cases hxL : sp.knots (Fin.last L) ≤ x
      · exact ⟨Sum.inr (Sum.inr ()), hxL⟩
      · have hnot0 : ¬ x < sp.knots 0 := not_lt.mpr (le_of_not_ge hx0)
        let filt := Finset.univ.filter fun u : Fin L ↦ sp.knots u.castSucc ≤ x
        have hfilt_ne : filt.Nonempty :=
          ⟨⟨0, hL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot0⟩⟩
        let w : Fin L := filt.max' hfilt_ne
        refine ⟨Sum.inr (Sum.inl w), ?_, ?_⟩
        · exact (Finset.mem_filter.mp (Finset.max'_mem filt hfilt_ne)).2
        · by_cases hw : w.1 + 1 < L
          · let w' : Fin L := ⟨w.1 + 1, hw⟩
            have hnot_w' : ¬ sp.knots w'.castSucc ≤ x := by
              intro hle
              have hw'_mem : w' ∈ filt := Finset.mem_filter.mpr ⟨Finset.mem_univ w', hle⟩
              have hw'_le : w' ≤ w := Finset.le_max' filt w' hw'_mem
              exact Nat.not_lt_of_ge (Fin.le_iff_val_le_val.mp hw'_le) (Nat.lt_succ_self w.1)
            have hcast : w'.castSucc = w.succ := Fin.ext rfl
            exact hcast ▸ (lt_of_not_ge hnot_w').le
          · have hlast : w.succ = Fin.last L := Fin.ext (by simp; omega)
            exact hlast ▸ (lt_of_not_ge hxL).le
  refine (locallyFinite_of_finite S).continuous hcov hclosed ?_
  rintro (⟨⟩ | ⟨w⟩ | ⟨⟩)
  · have hcont : ContinuousOn ((Set.Ioi (0 : ℝ)).domRestrict
        (splineLocalMean (sp.intercept ⟨0, hL⟩) (sp.slope ⟨0, hL⟩))) (S (Sum.inl ())) :=
      (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_splineLocalMean (sp.intercept ⟨0, hL⟩) (sp.slope ⟨0, hL⟩))).continuousOn
    refine hcont.congr fun ⟨x, _⟩ hx ↦ ?_
    rcases lt_or_eq_of_le hx with hlt | rfl
    · exact splineEval_of_lt hL sp hlt
    · exact splineEval_eq_on_closedBin hL sp ⟨0, hL⟩ (sp.knots 0)
        ⟨le_rfl, (sp.knot_strictMono (Fin.castSucc_lt_succ (i := ⟨0, hL⟩))).le⟩
  · have hcont : ContinuousOn ((Set.Ioi (0 : ℝ)).domRestrict
        (splineLocalMean (sp.intercept w) (sp.slope w))) (S (Sum.inr (Sum.inl w))) :=
      (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_splineLocalMean (sp.intercept w) (sp.slope w))).continuousOn
    exact hcont.congr fun ⟨x, _⟩ hx ↦ splineEval_eq_on_closedBin hL sp w x hx
  · have hcont : ContinuousOn ((Set.Ioi (0 : ℝ)).domRestrict
        (splineLocalMean (sp.intercept ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)
          (sp.slope ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩))) (S (Sum.inr (Sum.inr ()))) :=
      (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_splineLocalMean
          (sp.intercept ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)
          (sp.slope ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩))).continuousOn
    exact hcont.congr fun ⟨x, _⟩ hx ↦ splineEval_of_last_le hL sp hx

/-- In log-distance coordinates `u = log₁₀ d`, on each bin `[log₁₀ b_w, log₁₀ b_{w+1}]`,
`splineEval hL sp ((10 : ℝ) ^ u)` is affine: `intercept w - slope w * 10 * u`. -/
theorem splineEval_ten_rpow_eq_on_closedBin {L : ℕ} (hL : 0 < L) (sp : LogLinearSpline L)
    (w : Fin L) {u : ℝ}
    (hu : u ∈ Set.Icc (Real.logb 10 (sp.knots w.castSucc)) (Real.logb 10 (sp.knots w.succ))) :
    splineEval hL sp ((10 : ℝ) ^ u) = sp.intercept w - sp.slope w * 10 * u := by
  have hpow_le : ∀ {b : ℝ}, 0 < b → (Real.logb 10 b ≤ u ↔ b ≤ (10 : ℝ) ^ u) := by
    intro b hb
    rw [Real.logb_le_iff_le_rpow (by norm_num) hb]
  have hle_pow : ∀ {b : ℝ}, 0 < b → (u ≤ Real.logb 10 b ↔ (10 : ℝ) ^ u ≤ b) := by
    intro b hb
    rw [Real.le_logb_iff_rpow_le (by norm_num) hb]
  have hd_mem : (10 : ℝ) ^ u ∈ Set.Icc (sp.knots w.castSucc) (sp.knots w.succ) :=
    ⟨(hpow_le (sp.knot_pos w.castSucc)).mp hu.1, (hle_pow (sp.knot_pos w.succ)).mp hu.2⟩
  rw [splineEval_eq_on_closedBin hL sp w ((10 : ℝ) ^ u) hd_mem, splineLocalMean_def]
  have hlog : Real.logb 10 ((10 : ℝ) ^ u) = u := by
    have h10 : Real.log (10 : ℝ) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    rw [Real.logb, Real.log_rpow (by norm_num), mul_div_cancel_right₀ _ h10]
  rw [hlog]

/-- In log-distance coordinates `u = log₁₀ d`, `u ↦ splineEval hL sp ((10 : ℝ) ^ u)` is globally
continuous on `ℝ`. -/
theorem continuous_splineEval_ten_rpow {L : ℕ} (hL : 0 < L) (sp : LogLinearSpline L) :
    Continuous (fun u : ℝ ↦ splineEval hL sp ((10 : ℝ) ^ u)) :=
  (continuousOn_splineEval hL sp).comp_continuous
    (continuous_const.rpow continuous_id fun _ ↦ Or.inl (by norm_num))
    (fun u ↦ Real.rpow_pos_of_pos (by norm_num) u)

/-! ### Online Gaussian likelihood evaluation -/

/-- Online per-sensor Gaussian likelihood `p(z_i ∣ h)` under the fitted log-linear spline
model: looks up the active distance bin `w⋆` for `‖h - sensorPos i‖` and evaluates the
univariate Gaussian PDF with mean `splineEval hL (sp i) ‖h - sensorPos i‖` and bin
residual variance `(sp i).var w⋆`. -/
noncomputable def splineGaussianLikelihood {d s L : ℕ} (hL : 0 < L)
    (sp : Fin s → LogLinearSpline L)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (z : ℝ) (i : Fin s) : ℝ :=
  gaussianPDFReal (splineEval hL (sp i) ‖h - sensorPos i‖)
    ⟨(sp i).var (splineLookupBin hL (sp i).knots ‖h - sensorPos i‖),
      ((sp i).var_pos _).le⟩ z

/-- Definitional equation for `splineGaussianLikelihood`. -/
lemma splineGaussianLikelihood_def {d s L : ℕ} (hL : 0 < L)
    (sp : Fin s → LogLinearSpline L)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (z : ℝ) (i : Fin s) :
    splineGaussianLikelihood hL sp sensorPos h z i =
      gaussianPDFReal (splineEval hL (sp i) ‖h - sensorPos i‖)
        ⟨(sp i).var (splineLookupBin hL (sp i).knots ‖h - sensorPos i‖),
          ((sp i).var_pos _).le⟩ z := by rfl

@[simp]
lemma splineGaussianLikelihood_of_lt {d s L : ℕ} (hL : 0 < L)
    (sp : Fin s → LogLinearSpline L)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (z : ℝ) (i : Fin s)
    (hd : ‖h - sensorPos i‖ < (sp i).knots 0) :
    splineGaussianLikelihood hL sp sensorPos h z i =
      gaussianPDFReal
        (splineLocalMean ((sp i).intercept ⟨0, hL⟩) ((sp i).slope ⟨0, hL⟩) ‖h - sensorPos i‖)
        ⟨(sp i).var ⟨0, hL⟩, ((sp i).var_pos ⟨0, hL⟩).le⟩ z := by
  rw [splineGaussianLikelihood_def, splineLookupBin_eq_zero_of_lt hL (sp i).knots hd,
    splineEval_of_lt hL (sp i) hd]

@[simp]
lemma splineGaussianLikelihood_of_last_le {d s L : ℕ} (hL : 0 < L)
    (sp : Fin s → LogLinearSpline L)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (z : ℝ) (i : Fin s)
    (hd : (sp i).knots (Fin.last L) ≤ ‖h - sensorPos i‖) :
    splineGaussianLikelihood hL sp sensorPos h z i =
      gaussianPDFReal
        (splineLocalMean ((sp i).intercept ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)
          ((sp i).slope ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) ‖h - sensorPos i‖)
        ⟨(sp i).var ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩, ((sp i).var_pos _).le⟩ z := by
  rw [splineGaussianLikelihood_def,
    splineLookupBin_eq_last_of_le hL (sp i).knot_strictMono hd,
    splineEval_of_last_le hL (sp i) hd]

/-- Evaluation of `splineGaussianLikelihood` when `‖h - sensorPos i‖` lies in bin `w`. -/
lemma splineGaussianLikelihood_of_mem_Ico {d s L : ℕ} (hL : 0 < L)
    (sp : Fin s → LogLinearSpline L)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (z : ℝ) (i : Fin s) {w : Fin L}
    (hd : ‖h - sensorPos i‖ ∈ Set.Ico ((sp i).knots w.castSucc) ((sp i).knots w.succ)) :
    splineGaussianLikelihood hL sp sensorPos h z i =
      gaussianPDFReal
        (splineLocalMean ((sp i).intercept w) ((sp i).slope w) ‖h - sensorPos i‖)
        ⟨(sp i).var w, ((sp i).var_pos w).le⟩ z := by
  rw [splineGaussianLikelihood_def,
    splineLookupBin_eq_of_mem_Ico hL (sp i).knot_strictMono hd,
    splineEval_of_mem_Ico hL (sp i) hd]

/-- The online spline-based Gaussian likelihood is strictly positive everywhere. -/
theorem splineGaussianLikelihood_pos {d s L : ℕ} (hL : 0 < L)
    (sp : Fin s → LogLinearSpline L)
    (sensorPos : Fin s → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (z : ℝ) (i : Fin s) :
    0 < splineGaussianLikelihood hL sp sensorPos h z i := by
  rw [splineGaussianLikelihood_def]
  exact gaussianPDFReal_pos _ _ _ (Subtype.coe_ne_coe.mp ((sp i).var_pos _).ne')

/-! ### Non-degenerate intended-domain witness -/

private noncomputable def cumulativeSplineShift {L : ℕ}
    (knots : Fin (L + 1) → ℝ) (slopes : Fin L → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    if hk : k + 1 < L then
      cumulativeSplineShift knots slopes k +
        (slopes ⟨k + 1, hk⟩ - slopes ⟨k, by omega⟩) * 10 *
          Real.logb 10 (knots ⟨k + 1, by omega⟩)
    else
      cumulativeSplineShift knots slopes k

/-- Intended-domain witness for `LogLinearSpline 8` (matching the 8-bin experimental spline
configuration), with strictly increasing positive knots, genuinely distinct per-bin slopes
and intercepts, and exact continuity across all seven interior knots. -/
theorem exists_nondegenerate_logLinearSpline_eight :
    ∃ sp : LogLinearSpline 8,
      (∀ w : Fin 8, sp.slope w = 2 + (w.1 : ℝ) / 2) ∧
      (∀ w : Fin 8, sp.var w = 1 + (w.1 : ℝ) / 4) := by
  let knots : Fin 9 → ℝ := fun w ↦ (w.1 : ℝ) + 1
  let slopes : Fin 8 → ℝ := fun w ↦ 2 + (w.1 : ℝ) / 2
  let var : Fin 8 → ℝ := fun w ↦ 1 + (w.1 : ℝ) / 4
  let intercept : Fin 8 → ℝ := fun w ↦ 30 + cumulativeSplineShift knots slopes w.1
  have hk_pos : ∀ w, 0 < knots w := fun w ↦ by positivity
  have hk_mono : StrictMono knots := fun a b hab ↦
    add_lt_add_left (Nat.cast_lt.mpr hab) 1
  have hvar : ∀ w, 0 < var w := fun w ↦ by positivity
  have hcont : ∀ (w : Fin 8) (hw : w.1 + 1 < 8),
      splineLocalMean (intercept w) (slopes w) (knots ⟨w.1 + 1, by omega⟩) =
        splineLocalMean (intercept ⟨w.1 + 1, hw⟩) (slopes ⟨w.1 + 1, hw⟩)
          (knots ⟨w.1 + 1, by omega⟩) := by
    intro w hw
    have hshift : cumulativeSplineShift knots slopes (w.1 + 1) =
        cumulativeSplineShift knots slopes w.1 +
          (slopes ⟨w.1 + 1, hw⟩ - slopes w) * 10 *
            Real.logb 10 (knots ⟨w.1 + 1, by omega⟩) := by
      rw [cumulativeSplineShift, dite_eq_left hw]
    simp only [intercept, splineLocalMean_def, hshift]
    ring
  exact ⟨⟨knots, hk_pos, hk_mono, intercept, slopes, var, hvar, hcont⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

end Papers.arxiv_2604_07020
