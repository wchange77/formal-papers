module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Schleimer, Henry Segerman, "Squares
   that Look Round: Transforming Spherical Images", arXiv:1605.01396 (v1),
   https://arxiv.org/abs/1605.01396. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Straight and Twisted Droste Effects on the Riemann Sphere

This module formalizes the Droste effect constructions on the Riemann sphere `OnePoint ℂ` from
Saul Schleimer and Henry Segerman, *Squares that Look Round: Transforming Spherical Images*
(`arXiv:1605.01396v1`).

## Main declarations

- `Papers.arxiv_1605_01396.drosteAnnulus`,
  `Papers.arxiv_1605_01396.drosteClosedAnnulus`: half-open and closed concentric Droste
  annuli `{z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ < r₂}` and `{z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}`.
- `Papers.arxiv_1605_01396.straightDrosteExponent`,
  `Papers.arxiv_1605_01396.existsUnique_zpow_mem_drosteAnnulus`: unique integer radial scaling
  exponent `⌊log(‖z‖ / r₁) / log(r₂ / r₁)⌋` tiling `ℂ \ {0}` by copies of `drosteAnnulus r₁ r₂`.
- `Papers.arxiv_1605_01396.straightDrostePullback`,
  `Papers.arxiv_1605_01396.straightDrosteImage`,
  `Papers.arxiv_1605_01396.straightDrosteImage_selfSimilar`: straight Droste pullback on
  `OnePoint ℂ` and its discrete radial scaling invariance under `z ↦ (r₂ / r₁) ^ m * z`.
- `Papers.arxiv_1605_01396.logStrip`,
  `Papers.arxiv_1605_01396.exp_mem_drosteAnnulus_iff`,
  `Papers.arxiv_1605_01396.straightDrosteImage_exp_periodic`: unwrapping of the Droste
  annulus under `Complex.exp` to the vertical strip `{w | log r₁ ≤ w.re ∧ w.re < log r₂}` and
  doubly periodic invariance on `ℂ` under the lattice `ℤ · log(r₂ / r₁) ⊕ ℤ · 2πi`.
- `Papers.arxiv_1605_01396.twistedDrosteSlope`,
  `Papers.arxiv_1605_01396.twistedDrostePullback`,
  `Papers.arxiv_1605_01396.twistedDrosteImage`,
  `Papers.arxiv_1605_01396.twistedDrosteImage_exp_branch_independent`,
  `Papers.arxiv_1605_01396.twistedDrosteImage_spiral_selfSimilar`,
  `Papers.arxiv_1605_01396.twistedDrosteImage_zero_eq_straight`: De Smit–Lenstra twisted
  Droste pullback via a tilted fundamental rectangle in the logarithmic plane, branch-cut
  independence of `I_twist ∘ exp`, complex spiral self-similarity, and reduction at `n = 0` to
  the straight Droste effect.

## Source correspondence

- `spherical_image_effects.tex`, Section *"The Droste effect"* and Figure 5 (`arXiv:1605.01396v1`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1605_01396

open scoped Real OnePoint

/-! ### Droste Annuli and Radial Tiling of `ℂ \ {0}` -/

/-- The half-open Droste annulus `{z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ < r₂}` bounded between inner radius
`r₁` and outer radius `r₂`. -/
def drosteAnnulus (r₁ r₂ : ℝ) : Set ℂ :=
  {z | r₁ ≤ ‖z‖ ∧ ‖z‖ < r₂}

/-- The closed Droste annulus `{z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}` including both boundary circles. -/
def drosteClosedAnnulus (r₁ r₂ : ℝ) : Set ℂ :=
  {z | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}

@[simp]
theorem mem_drosteAnnulus_iff {r₁ r₂ : ℝ} {z : ℂ} :
    z ∈ drosteAnnulus r₁ r₂ ↔ r₁ ≤ ‖z‖ ∧ ‖z‖ < r₂ :=
  Iff.rfl

@[simp]
theorem mem_drosteClosedAnnulus_iff {r₁ r₂ : ℝ} {z : ℂ} :
    z ∈ drosteClosedAnnulus r₁ r₂ ↔ r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂ :=
  Iff.rfl

/-- Every point in the half-open Droste annulus lies in the closed Droste annulus. -/
theorem drosteAnnulus_subset_closedAnnulus {r₁ r₂ : ℝ} :
    drosteAnnulus r₁ r₂ ⊆ drosteClosedAnnulus r₁ r₂ :=
  fun _ hz ↦ ⟨hz.1, hz.2.le⟩

/-- When `0 ≤ r₁ < r₂`, the Droste annulus is nonempty (containing the real point `r₁`). -/
theorem drosteAnnulus_nonempty {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) :
    (drosteAnnulus r₁ r₂).Nonempty := by
  refine ⟨(r₁ : ℂ), ?_⟩
  rw [mem_drosteAnnulus_iff, Complex.norm_real, Real.norm_of_nonneg hr₁]
  exact ⟨le_rfl, hr⟩

/-- The integer radial scaling exponent `⌊log(‖z‖ / r₁) / log(r₂ / r₁)⌋` indexing which
`(r₂ / r₁) ^ k` copy of `drosteAnnulus r₁ r₂` contains `z`. -/
noncomputable def straightDrosteExponent (r₁ r₂ : ℝ) (z : ℂ) : ℤ :=
  ⌊Real.log (‖z‖ / r₁) / Real.log (r₂ / r₁)⌋

/-- Unfolding lemma for `straightDrosteExponent`. -/
theorem straightDrosteExponent_def (r₁ r₂ : ℝ) (z : ℂ) :
    straightDrosteExponent r₁ r₂ z = ⌊Real.log (‖z‖ / r₁) / Real.log (r₂ / r₁)⌋ :=
  rfl

private lemma one_lt_ratio {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    1 < r₂ / r₁ :=
  (one_lt_div hr₁).mpr hr

private lemma log_ratio_pos {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    0 < Real.log (r₂ / r₁) :=
  Real.log_pos (one_lt_ratio hr₁ hr)

private lemma norm_zpow_ratio_mul {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (k : ℤ) (z : ℂ) :
    ‖((r₂ / r₁ : ℝ) : ℂ) ^ (-k) * z‖ = (r₂ / r₁) ^ (-k) * ‖z‖ := by
  have hlam : 0 < r₂ / r₁ := div_pos (hr₁.trans hr) hr₁
  rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hlam.le]

/-- Equivalence characterizing `((r₂ / r₁) ^ (-k) * z) ∈ drosteAnnulus r₁ r₂` in terms of
logarithmic floor inequalities. -/
theorem mem_drosteAnnulus_zpow_mul_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {z : ℂ} (hz : z ≠ 0) (k : ℤ) :
    ((r₂ / r₁ : ℝ) : ℂ) ^ (-k) * z ∈ drosteAnnulus r₁ r₂ ↔
      (k : ℝ) ≤ Real.log (‖z‖ / r₁) / Real.log (r₂ / r₁) ∧
        Real.log (‖z‖ / r₁) / Real.log (r₂ / r₁) < (k : ℝ) + 1 := by
  have hlam : 0 < r₂ / r₁ := div_pos (hr₁.trans hr) hr₁
  have hlog_lam : 0 < Real.log (r₂ / r₁) := log_ratio_pos hr₁ hr
  have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hratio_pos : 0 < ‖z‖ / r₁ := div_pos hz_norm hr₁
  have hpow_pos : 0 < (r₂ / r₁) ^ (-k) := zpow_pos hlam _
  rw [mem_drosteAnnulus_iff, norm_zpow_ratio_mul hr₁ hr, le_div_iff₀ hlog_lam,
    div_lt_iff₀ hlog_lam]
  have hleft :
      r₁ ≤ (r₂ / r₁) ^ (-k) * ‖z‖ ↔ (k : ℝ) * Real.log (r₂ / r₁) ≤ Real.log (‖z‖ / r₁) := by
    rw [← div_le_iff₀' hpow_pos, zpow_neg, div_inv_eq_mul, ← le_div_iff₀' hr₁,
      ← Real.log_zpow, Real.log_le_log_iff (zpow_pos hlam k) hratio_pos]
  have hright :
      (r₂ / r₁) ^ (-k) * ‖z‖ < r₂ ↔ Real.log (‖z‖ / r₁) < ((k : ℝ) + 1) * Real.log (r₂ / r₁) := by
    have hmul : r₂ * (r₂ / r₁) ^ k = r₁ * (r₂ / r₁) ^ (k + 1) := by
      rw [zpow_add_one₀ hlam.ne', mul_comm ((r₂ / r₁) ^ k), ← mul_assoc,
        mul_div_cancel₀ _ hr₁.ne']
    have hcast : (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) := by push_cast; rfl
    rw [← lt_div_iff₀' hpow_pos, zpow_neg, div_inv_eq_mul, hmul, ← div_lt_iff₀' hr₁,
      hcast, ← Real.log_zpow, Real.log_lt_log_iff hratio_pos (zpow_pos hlam (k + 1))]
  exact and_congr hleft hright

/-- Scaling `z ≠ 0` by `(r₂ / r₁) ^ (-straightDrosteExponent r₁ r₂ z)` places it inside the
half-open Droste annulus `drosteAnnulus r₁ r₂`. -/
theorem zpow_neg_straightDrosteExponent_mem_drosteAnnulus {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) {z : ℂ} (hz : z ≠ 0) :
    ((r₂ / r₁ : ℝ) : ℂ) ^ (-(straightDrosteExponent r₁ r₂ z)) * z ∈ drosteAnnulus r₁ r₂ := by
  rw [mem_drosteAnnulus_zpow_mul_iff hr₁ hr hz, straightDrosteExponent_def]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

/-- Any integer `k` satisfying `(r₂ / r₁) ^ (-k) * z ∈ drosteAnnulus r₁ r₂` must equal
`straightDrosteExponent r₁ r₂ z`. -/
theorem eq_straightDrosteExponent_of_zpow_mem {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {z : ℂ} {k : ℤ} (hk : ((r₂ / r₁ : ℝ) : ℂ) ^ (-k) * z ∈ drosteAnnulus r₁ r₂) :
    k = straightDrosteExponent r₁ r₂ z := by
  have hz : z ≠ 0 := by
    rintro rfl
    rw [mul_zero, mem_drosteAnnulus_iff, norm_zero] at hk
    linarith [hk.1]
  rw [mem_drosteAnnulus_zpow_mul_iff hr₁ hr hz] at hk
  exact (Int.floor_eq_iff.mpr hk).symm

/-- For `0 < r₁ < r₂` and `z ≠ 0`, there is a unique integer `k` such that
`(r₂ / r₁) ^ (-k) * z` belongs to the half-open Droste annulus `drosteAnnulus r₁ r₂`. -/
theorem existsUnique_zpow_mem_drosteAnnulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {z : ℂ} (hz : z ≠ 0) :
    ∃! k : ℤ, ((r₂ / r₁ : ℝ) : ℂ) ^ (-k) * z ∈ drosteAnnulus r₁ r₂ :=
  ⟨straightDrosteExponent r₁ r₂ z,
    zpow_neg_straightDrosteExponent_mem_drosteAnnulus hr₁ hr hz,
    fun _ hk ↦ eq_straightDrosteExponent_of_zpow_mem hr₁ hr hk⟩

/-- Distinct integer translates `(r₂ / r₁) ^ m * drosteAnnulus r₁ r₂` of the Droste annulus
are pairwise disjoint. -/
theorem drosteAnnulus_disjoint_zpow_mul {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {m₁ m₂ : ℤ} (hm : m₁ ≠ m₂) :
    Disjoint ((fun z : ℂ ↦ ((r₂ / r₁ : ℝ) : ℂ) ^ m₁ * z) '' drosteAnnulus r₁ r₂)
      ((fun z : ℂ ↦ ((r₂ / r₁ : ℝ) : ℂ) ^ m₂ * z) '' drosteAnnulus r₁ r₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
  dsimp only at heq
  have hlam : ((r₂ / r₁ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos (hr₁.trans hr) hr₁).ne'
  have hw₁_eq : ((r₂ / r₁ : ℝ) : ℂ) ^ (-m₁) * (((r₂ / r₁ : ℝ) : ℂ) ^ m₁ * w₁) ∈
      drosteAnnulus r₁ r₂ := by
    rw [← mul_assoc, ← zpow_add₀ hlam, neg_add_cancel, zpow_zero, one_mul]
    exact hw₁
  have hw₂_eq : ((r₂ / r₁ : ℝ) : ℂ) ^ (-m₂) * (((r₂ / r₁ : ℝ) : ℂ) ^ m₁ * w₁) ∈
      drosteAnnulus r₁ r₂ := by
    rw [← heq, ← mul_assoc, ← zpow_add₀ hlam, neg_add_cancel, zpow_zero, one_mul]
    exact hw₂
  have hk₁ := eq_straightDrosteExponent_of_zpow_mem hr₁ hr hw₁_eq
  have hk₂ := eq_straightDrosteExponent_of_zpow_mem hr₁ hr hw₂_eq
  exact hm (hk₁.trans hk₂.symm)

/-! ### Straight Droste Pullback and Discrete Radial Self-Similarity -/

/-- The straight Droste pullback map on the Riemann sphere `OnePoint ℂ`: it fixes `0` and `∞`
and rescales every `z ∈ ℂ \ {0}` by `(r₂ / r₁) ^ (-straightDrosteExponent r₁ r₂ z)` into the
fundamental Droste annulus `drosteAnnulus r₁ r₂`. -/
noncomputable def straightDrostePullback (r₁ r₂ : ℝ) : OnePoint ℂ → OnePoint ℂ
  | ∞ => ∞
  | OnePoint.some z =>
    if z = 0 then ((0 : ℂ) : OnePoint ℂ)
    else (((r₂ / r₁ : ℝ) : ℂ) ^ (-(straightDrosteExponent r₁ r₂ z)) * z : OnePoint ℂ)

@[simp]
theorem straightDrostePullback_infty (r₁ r₂ : ℝ) :
    straightDrostePullback r₁ r₂ ∞ = ∞ :=
  rfl

@[simp]
theorem straightDrostePullback_zero (r₁ r₂ : ℝ) :
    straightDrostePullback r₁ r₂ ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `straightDrostePullback` at a nonzero complex point `z`. -/
theorem straightDrostePullback_coe_of_ne_zero {r₁ r₂ : ℝ} {z : ℂ} (hz : z ≠ 0) :
    straightDrostePullback r₁ r₂ (z : OnePoint ℂ) =
      (((r₂ / r₁ : ℝ) : ℂ) ^ (-(straightDrosteExponent r₁ r₂ z)) * z : OnePoint ℂ) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hz

/-- Evaluation of `straightDrostePullback` at an arbitrary complex point `z`. -/
theorem straightDrostePullback_coe_eq_mul (r₁ r₂ : ℝ) (z : ℂ) :
    straightDrostePullback r₁ r₂ (z : OnePoint ℂ) =
      (((r₂ / r₁ : ℝ) : ℂ) ^ (-(straightDrosteExponent r₁ r₂ z)) * z : OnePoint ℂ) := by
  by_cases hz : z = 0
  · subst hz
    simp
  · exact straightDrostePullback_coe_of_ne_zero hz

/-- The straight Droste image obtained by pulling back a spherical image `I : OnePoint ℂ → C`
along `straightDrostePullback r₁ r₂`. -/
noncomputable def straightDrosteImage (r₁ r₂ : ℝ) {C : Type*} (I : OnePoint ℂ → C) :
    OnePoint ℂ → C :=
  I ∘ straightDrostePullback r₁ r₂

@[simp]
theorem straightDrosteImage_apply (r₁ r₂ : ℝ) {C : Type*} (I : OnePoint ℂ → C)
    (p : OnePoint ℂ) :
    straightDrosteImage r₁ r₂ I p = I (straightDrostePullback r₁ r₂ p) :=
  rfl

/-- For every nonzero `z : ℂ`, `straightDrostePullback r₁ r₂ z` lies in the image of
`drosteAnnulus r₁ r₂` in `OnePoint ℂ`. -/
theorem straightDrostePullback_mem_annulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {z : ℂ} (hz : z ≠ 0) :
    straightDrostePullback r₁ r₂ (z : OnePoint ℂ) ∈
      (((↑) : ℂ → OnePoint ℂ) '' drosteAnnulus r₁ r₂) := by
  rw [straightDrostePullback_coe_of_ne_zero hz]
  exact ⟨_, zpow_neg_straightDrosteExponent_mem_drosteAnnulus hr₁ hr hz, rfl⟩

/-- On the fundamental Droste annulus `drosteAnnulus r₁ r₂`, `straightDrostePullback r₁ r₂`
restricts to the identity map. -/
theorem straightDrostePullback_eq_self {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {z : ℂ} (hz : z ∈ drosteAnnulus r₁ r₂) :
    straightDrostePullback r₁ r₂ (z : OnePoint ℂ) = (z : OnePoint ℂ) := by
  have hk : straightDrosteExponent r₁ r₂ z = 0 := by
    symm
    apply eq_straightDrosteExponent_of_zpow_mem hr₁ hr
    simpa only [neg_zero, zpow_zero, one_mul] using hz
  rw [straightDrostePullback_coe_eq_mul, hk, neg_zero, zpow_zero, one_mul]

/-- `straightDrostePullback r₁ r₂` is idempotent on `OnePoint ℂ`. -/
theorem straightDrostePullback_idempotent {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (p : OnePoint ℂ) :
    straightDrostePullback r₁ r₂ (straightDrostePullback r₁ r₂ p) =
      straightDrostePullback r₁ r₂ p := by
  cases p with
  | infty => rfl
  | coe z =>
    by_cases hz : z = 0
    · subst hz; simp
    · rcases straightDrostePullback_mem_annulus hr₁ hr hz with ⟨w, hw, hweq⟩
      rw [← hweq]
      exact straightDrostePullback_eq_self hr₁ hr hw

/-- Scaling a nonzero point `z` by `(r₂ / r₁) ^ m` shifts `straightDrosteExponent r₁ r₂`
by `m`. -/
theorem straightDrosteExponent_zpow_mul {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    straightDrosteExponent r₁ r₂ (((r₂ / r₁ : ℝ) : ℂ) ^ m * z) =
      straightDrosteExponent r₁ r₂ z + m := by
  have hlam : ((r₂ / r₁ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos (hr₁.trans hr) hr₁).ne'
  symm
  apply eq_straightDrosteExponent_of_zpow_mem hr₁ hr
  have hmul :
      ((r₂ / r₁ : ℝ) : ℂ) ^ (-(straightDrosteExponent r₁ r₂ z + m)) *
          (((r₂ / r₁ : ℝ) : ℂ) ^ m * z) =
        ((r₂ / r₁ : ℝ) : ℂ) ^ (-(straightDrosteExponent r₁ r₂ z)) * z := by
    rw [← mul_assoc, ← zpow_add₀ hlam]
    congr 2
    ring
  rw [hmul]
  exact zpow_neg_straightDrosteExponent_mem_drosteAnnulus hr₁ hr hz

/-- `straightDrostePullback r₁ r₂` is invariant under radial scaling by integer powers
`(r₂ / r₁) ^ m`. -/
theorem straightDrostePullback_zpow_mul {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (m : ℤ) (z : ℂ) :
    straightDrostePullback r₁ r₂ ((((r₂ / r₁ : ℝ) : ℂ) ^ m * z : ℂ) : OnePoint ℂ) =
      straightDrostePullback r₁ r₂ (z : OnePoint ℂ) := by
  by_cases hz : z = 0
  · subst hz
    simp
  · have hlam : ((r₂ / r₁ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (div_pos (hr₁.trans hr) hr₁).ne'
    rw [straightDrostePullback_coe_eq_mul, straightDrostePullback_coe_eq_mul,
      straightDrosteExponent_zpow_mul hr₁ hr m hz]
    congr 1
    rw [← mul_assoc, ← zpow_add₀ hlam]
    congr 2
    ring

/-- Radial self-similarity of the straight Droste image: for every `m : ℤ` and `z : ℂ`,
`straightDrosteImage r₁ r₂ I ((r₂ / r₁) ^ m * z) = straightDrosteImage r₁ r₂ I z`. -/
theorem straightDrosteImage_selfSimilar {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {C : Type*} (I : OnePoint ℂ → C) (m : ℤ) (z : ℂ) :
    straightDrosteImage r₁ r₂ I ((((r₂ / r₁ : ℝ) : ℂ) ^ m * z : ℂ) : OnePoint ℂ) =
      straightDrosteImage r₁ r₂ I (z : OnePoint ℂ) := by
  simp only [straightDrosteImage_apply]
  rw [straightDrostePullback_zpow_mul hr₁ hr m z]

/-! ### Logarithmic Strip Unwrapping and Double Periodicity -/

/-- The infinite vertical logarithmic strip `{w : ℂ | Real.log r₁ ≤ w.re ∧ w.re < Real.log r₂}`
of width `Real.log (r₂ / r₁)`, corresponding to `drosteAnnulus r₁ r₂` under `Complex.exp`. -/
def logStrip (r₁ r₂ : ℝ) : Set ℂ :=
  {w | Real.log r₁ ≤ w.re ∧ w.re < Real.log r₂}

@[simp]
theorem mem_logStrip_iff {r₁ r₂ : ℝ} {w : ℂ} :
    w ∈ logStrip r₁ r₂ ↔ Real.log r₁ ≤ w.re ∧ w.re < Real.log r₂ :=
  Iff.rfl

/-- `Complex.exp w` lies in `drosteAnnulus r₁ r₂` if and only if `w` lies in the vertical strip
`logStrip r₁ r₂`. -/
theorem exp_mem_drosteAnnulus_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (w : ℂ) :
    Complex.exp w ∈ drosteAnnulus r₁ r₂ ↔ w ∈ logStrip r₁ r₂ := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  rw [mem_drosteAnnulus_iff, mem_logStrip_iff, Complex.norm_exp,
    Real.log_le_iff_le_exp hr₁, Real.lt_log_iff_exp_lt hr₂]

private lemma exp_int_mul_log_eq_zpow {lam : ℝ} (hlam : 0 < lam) (a : ℤ) :
    Complex.exp ((a : ℂ) * Real.log lam) = ((lam : ℂ) ^ a) := by
  rw [Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log hlam]

private lemma exp_int_mul_two_pi_I (b : ℤ) :
    Complex.exp ((b : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
  rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

/-- Double periodicity of the straight Droste image in logarithmic coordinates: for all
`a b : ℤ`, `straightDrosteImage r₁ r₂ I (exp (w + a * log(r₂ / r₁) + b * (2πi)))` equals
`straightDrosteImage r₁ r₂ I (exp w)`. -/
theorem straightDrosteImage_exp_periodic {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {C : Type*} (I : OnePoint ℂ → C) (w : ℂ) (a b : ℤ) :
    straightDrosteImage r₁ r₂ I
        ((Complex.exp (w + (a : ℂ) * Real.log (r₂ / r₁) +
          (b : ℂ) * (2 * Real.pi * Complex.I)) : ℂ) : OnePoint ℂ) =
      straightDrosteImage r₁ r₂ I ((Complex.exp w : ℂ) : OnePoint ℂ) := by
  have hlam : 0 < r₂ / r₁ := div_pos (hr₁.trans hr) hr₁
  have hexp :
      Complex.exp (w + (a : ℂ) * Real.log (r₂ / r₁) +
          (b : ℂ) * (2 * Real.pi * Complex.I)) =
        ((r₂ / r₁ : ℝ) : ℂ) ^ a * Complex.exp w := by
    rw [Complex.exp_add, Complex.exp_add, exp_int_mul_log_eq_zpow hlam a,
      exp_int_mul_two_pi_I b, mul_one, mul_comm]
  rw [hexp]
  exact straightDrosteImage_selfSimilar hr₁ hr I a (Complex.exp w)

/-! ### De Smit–Lenstra Twisted Droste Effect -/

/-- The complex rotation-and-scaling factor `((n : ℂ) * Real.log lam + 2πi) / (2πi)` mapping
the vertical period `2πi` to the tilted fundamental-rectangle vector `n * log lam + 2πi` in the
De Smit–Lenstra twisted Droste construction. -/
noncomputable def twistedDrosteSlope (lam : ℝ) (n : ℤ) : ℂ :=
  ((n : ℂ) * Real.log lam + 2 * Real.pi * Complex.I) / (2 * Real.pi * Complex.I)

/-- Unfolding lemma for `twistedDrosteSlope`. -/
theorem twistedDrosteSlope_def (lam : ℝ) (n : ℤ) :
    twistedDrosteSlope lam n =
      ((n : ℂ) * Real.log lam + 2 * Real.pi * Complex.I) / (2 * Real.pi * Complex.I) :=
  rfl

private lemma two_pi_I_ne_zero : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
  simp [Real.pi_ne_zero]

/-- Multiplying `twistedDrosteSlope lam n` by `2πi` yields `n * log lam + 2πi`. -/
theorem twistedDrosteSlope_mul_two_pi_I (lam : ℝ) (n : ℤ) :
    twistedDrosteSlope lam n * (2 * Real.pi * Complex.I) =
      (n : ℂ) * Real.log lam + 2 * Real.pi * Complex.I :=
  div_mul_cancel₀ _ two_pi_I_ne_zero

/-- For any `lam : ℝ` and twist integer `n : ℤ`, `twistedDrosteSlope lam n` is nonzero. -/
theorem twistedDrosteSlope_ne_zero (lam : ℝ) (n : ℤ) :
    twistedDrosteSlope lam n ≠ 0 := by
  rw [twistedDrosteSlope_def]
  refine div_ne_zero ?_ two_pi_I_ne_zero
  intro hzero
  have him := congr_arg Complex.im hzero
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.ofReal_im, Complex.ofReal_re, mul_zero, Complex.intCast_im, zero_mul, add_zero,
    Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, mul_one, zero_add,
    Complex.zero_im] at him
  linarith [Real.pi_pos]

/-- When `n = 0`, `twistedDrosteSlope lam 0` equals `1`. -/
@[simp]
theorem twistedDrosteSlope_zero (lam : ℝ) :
    twistedDrosteSlope lam 0 = 1 := by
  rw [twistedDrosteSlope_def, Int.cast_zero, zero_mul, zero_add]
  exact div_self two_pi_I_ne_zero

/-- The De Smit–Lenstra twisted Droste pullback on `OnePoint ℂ` of twist order `n : ℤ`: it
fixes `0` and `∞` and sends `z ∈ ℂ \ {0}` to
`straightDrostePullback r₁ r₂ (exp (twistedDrosteSlope (r₂ / r₁) n * log z))`. -/
noncomputable def twistedDrostePullback (r₁ r₂ : ℝ) (n : ℤ) : OnePoint ℂ → OnePoint ℂ
  | ∞ => ∞
  | OnePoint.some z =>
    if z = 0 then ((0 : ℂ) : OnePoint ℂ)
    else straightDrostePullback r₁ r₂
      (Complex.exp (twistedDrosteSlope (r₂ / r₁) n * Complex.log z))

@[simp]
theorem twistedDrostePullback_infty (r₁ r₂ : ℝ) (n : ℤ) :
    twistedDrostePullback r₁ r₂ n ∞ = ∞ :=
  rfl

@[simp]
theorem twistedDrostePullback_zero (r₁ r₂ : ℝ) (n : ℤ) :
    twistedDrostePullback r₁ r₂ n ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `twistedDrostePullback` at a nonzero complex point `z`. -/
theorem twistedDrostePullback_coe_of_ne_zero {r₁ r₂ : ℝ} (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    twistedDrostePullback r₁ r₂ n (z : OnePoint ℂ) =
      straightDrostePullback r₁ r₂
        (Complex.exp (twistedDrosteSlope (r₂ / r₁) n * Complex.log z)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hz

/-- The twisted Droste image obtained by pulling back `I : OnePoint ℂ → C` along
`twistedDrostePullback r₁ r₂ n`. -/
noncomputable def twistedDrosteImage (r₁ r₂ : ℝ) (n : ℤ) {C : Type*} (I : OnePoint ℂ → C) :
    OnePoint ℂ → C :=
  I ∘ twistedDrostePullback r₁ r₂ n

@[simp]
theorem twistedDrosteImage_apply (r₁ r₂ : ℝ) (n : ℤ) {C : Type*} (I : OnePoint ℂ → C)
    (p : OnePoint ℂ) :
    twistedDrosteImage r₁ r₂ n I p = I (twistedDrostePullback r₁ r₂ n p) :=
  rfl

/-- For every nonzero `z : ℂ`, `twistedDrostePullback r₁ r₂ n z` lands in the image of
`drosteAnnulus r₁ r₂` inside `OnePoint ℂ`. -/
theorem twistedDrostePullback_mem_annulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    twistedDrostePullback r₁ r₂ n (z : OnePoint ℂ) ∈
      (((↑) : ℂ → OnePoint ℂ) '' drosteAnnulus r₁ r₂) := by
  rw [twistedDrostePullback_coe_of_ne_zero n hz]
  exact straightDrostePullback_mem_annulus hr₁ hr (Complex.exp_ne_zero _)

/-- Branch independence of the twisted Droste pullback on logarithmic coordinates: for all
`0 < r₁ < r₂`, `n : ℤ`, and arbitrary `w : ℂ` (even outside the principal logarithm strip),
`twistedDrosteImage r₁ r₂ n I (exp w) = straightDrosteImage r₁ r₂ I (exp (slope * w))`. -/
theorem twistedDrosteImage_exp_branch_independent {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (n : ℤ) {C : Type*} (I : OnePoint ℂ → C) (w : ℂ) :
    twistedDrosteImage r₁ r₂ n I ((Complex.exp w : ℂ) : OnePoint ℂ) =
      straightDrosteImage r₁ r₂ I
        ((Complex.exp (twistedDrosteSlope (r₂ / r₁) n * w) : ℂ) : OnePoint ℂ) := by
  rw [twistedDrosteImage_apply,
    twistedDrostePullback_coe_of_ne_zero n (Complex.exp_ne_zero w)]
  have hlog : Complex.exp (Complex.log (Complex.exp w)) = Complex.exp w :=
    Complex.exp_log (Complex.exp_ne_zero w)
  obtain ⟨b, hb⟩ := Complex.exp_eq_exp_iff_exists_int.mp hlog
  have harg :
      twistedDrosteSlope (r₂ / r₁) n * Complex.log (Complex.exp w) =
        twistedDrosteSlope (r₂ / r₁) n * w +
          ((b * n : ℤ) : ℂ) * Real.log (r₂ / r₁) +
          (b : ℂ) * (2 * Real.pi * Complex.I) := by
    calc
      twistedDrosteSlope (r₂ / r₁) n * Complex.log (Complex.exp w)
          = twistedDrosteSlope (r₂ / r₁) n * (w + (b : ℂ) * (2 * Real.pi * Complex.I)) := by
            rw [hb]
      _ = twistedDrosteSlope (r₂ / r₁) n * w +
            (b : ℂ) * (twistedDrosteSlope (r₂ / r₁) n * (2 * Real.pi * Complex.I)) := by
            ring
      _ = twistedDrosteSlope (r₂ / r₁) n * w +
            (b : ℂ) * ((n : ℂ) * Real.log (r₂ / r₁) + 2 * Real.pi * Complex.I) := by
            rw [twistedDrosteSlope_mul_two_pi_I]
      _ = twistedDrosteSlope (r₂ / r₁) n * w +
            ((b * n : ℤ) : ℂ) * Real.log (r₂ / r₁) +
            (b : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast
            ring
  rw [harg]
  exact straightDrosteImage_exp_periodic hr₁ hr I
    (twistedDrosteSlope (r₂ / r₁) n * w) (b * n) b

/-- The complex spiral zoom-and-twist multiplier `exp (Real.log lam / twistedDrosteSlope lam n)`
generating the discrete spiral self-similarity group of the twisted Droste image. -/
noncomputable def twistedDrosteMultiplier (lam : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (Real.log lam / twistedDrosteSlope lam n)

/-- Unfolding lemma for `twistedDrosteMultiplier`. -/
theorem twistedDrosteMultiplier_def (lam : ℝ) (n : ℤ) :
    twistedDrosteMultiplier lam n =
      Complex.exp (Real.log lam / twistedDrosteSlope lam n) :=
  rfl

/-- `twistedDrosteMultiplier lam n` is always nonzero. -/
theorem twistedDrosteMultiplier_ne_zero (lam : ℝ) (n : ℤ) :
    twistedDrosteMultiplier lam n ≠ 0 :=
  Complex.exp_ne_zero _

/-- At twist order `n = 0` with `0 < lam`, `twistedDrosteMultiplier lam 0` reduces to the real
radial scaling factor `(lam : ℂ)`. -/
theorem twistedDrosteMultiplier_zero {lam : ℝ} (hlam : 0 < lam) :
    twistedDrosteMultiplier lam 0 = (lam : ℂ) := by
  rw [twistedDrosteMultiplier_def, twistedDrosteSlope_zero, div_one, ← Complex.ofReal_exp,
    Real.exp_log hlam]

/-- Complex spiral self-similarity of the twisted Droste image: for all `0 < r₁ < r₂`,
`n m : ℤ`, and `z ≠ 0`, multiplying `z` by `(twistedDrosteMultiplier (r₂ / r₁) n) ^ m` leaves
`twistedDrosteImage r₁ r₂ n I` invariant. -/
theorem twistedDrosteImage_spiral_selfSimilar {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (n : ℤ) {C : Type*} (I : OnePoint ℂ → C) (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    twistedDrosteImage r₁ r₂ n I
        (((twistedDrosteMultiplier (r₂ / r₁) n) ^ m * z : ℂ) : OnePoint ℂ) =
      twistedDrosteImage r₁ r₂ n I (z : OnePoint ℂ) := by
  have hslope : twistedDrosteSlope (r₂ / r₁) n ≠ 0 :=
    twistedDrosteSlope_ne_zero (r₂ / r₁) n
  have hmul_eq :
      (twistedDrosteMultiplier (r₂ / r₁) n) ^ m * z =
        Complex.exp (Complex.log z +
          (m : ℂ) * (Real.log (r₂ / r₁) / twistedDrosteSlope (r₂ / r₁) n)) := by
    conv_lhs => rw [twistedDrosteMultiplier_def, ← Complex.exp_int_mul, ← Complex.exp_log hz]
    rw [← Complex.exp_add, add_comm]
  rw [hmul_eq, twistedDrosteImage_exp_branch_independent hr₁ hr n I]
  have harg :
      twistedDrosteSlope (r₂ / r₁) n *
          (Complex.log z +
            (m : ℂ) * (Real.log (r₂ / r₁) / twistedDrosteSlope (r₂ / r₁) n)) =
        twistedDrosteSlope (r₂ / r₁) n * Complex.log z +
          (m : ℂ) * Real.log (r₂ / r₁) +
          (0 : ℤ) * (2 * Real.pi * Complex.I) := by
    have hcancel :
        twistedDrosteSlope (r₂ / r₁) n *
            ((m : ℂ) * (Real.log (r₂ / r₁) / twistedDrosteSlope (r₂ / r₁) n)) =
          (m : ℂ) * Real.log (r₂ / r₁) := by
      calc
        twistedDrosteSlope (r₂ / r₁) n *
            ((m : ℂ) * (Real.log (r₂ / r₁) / twistedDrosteSlope (r₂ / r₁) n))
            = (m : ℂ) * (twistedDrosteSlope (r₂ / r₁) n *
                (Real.log (r₂ / r₁) / twistedDrosteSlope (r₂ / r₁) n)) := by ring
        _ = (m : ℂ) * Real.log (r₂ / r₁) := by
            rw [mul_div_cancel₀ _ hslope]
    rw [mul_add, hcancel, Int.cast_zero, zero_mul, add_zero]
  rw [harg, straightDrosteImage_exp_periodic hr₁ hr I _ m 0,
    ← twistedDrosteImage_exp_branch_independent hr₁ hr n I (Complex.log z),
    Complex.exp_log hz]

/-- At twist order `n = 0`, the twisted Droste image coincides everywhere on `OnePoint ℂ` with
the straight Droste image. -/
theorem twistedDrosteImage_zero_eq_straight {r₁ r₂ : ℝ} {C : Type*} (I : OnePoint ℂ → C) :
    twistedDrosteImage r₁ r₂ 0 I = straightDrosteImage r₁ r₂ I := by
  funext p
  cases p with
  | infty => rfl
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      simp
    · simp only [twistedDrosteImage_apply, straightDrosteImage_apply,
        twistedDrostePullback_coe_of_ne_zero 0 hz, twistedDrosteSlope_zero, one_mul,
        Complex.exp_log hz]

end Papers.arxiv_1605_01396
