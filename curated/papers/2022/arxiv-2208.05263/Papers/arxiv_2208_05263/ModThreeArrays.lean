module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shidong Zhang, Zhengchun Zhou, Guolong Cui,
   Xiaohu Tang, Pingzhi Fan, "Enhanced Low-Redundancy Restricted Array for Direction of Arrival
   Estimation", arXiv:2208.05263 (v1), https://arxiv.org/abs/2208.05263. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05263.Weights
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# New `(4r+3)`-Type Restricted Arrays (Section III-C)

Formalizes Section III-C (lines 1031–1140), the `(4r+3)`-Type-93 core from Table I
(`\label{table:redundancy thickapprox2}`, row 3, line 326), and Table II (`\label{new repre}`,
rows 1–2, lines 390–391) of Shidong Zhang, Zhengchun Zhou, Guolong Cui, Xiaohu Tang, and Pingzhi
Fan, "Enhanced Low-Redundancy Restricted Array for Direction of Arrival Estimation"
(`arXiv:2208.05263v1`).

## Main declarations
- `Papers.arxiv_2208_05263.linebarger4r3Spacings`, `linebarger4r3Pattern`,
  `isHoleFree_linebarger4r3`, `uDOF_linebarger4r3`, `weight_linebarger4r3`: `(4r+3)` core array.
- `Papers.arxiv_2208_05263.new4r3Type1Spacings`, `new4r3Type2Spacings`, `new4r3Type1Pattern`,
  `new4r3Type2Pattern`, `new4r3Type1Positions`, `new4r3Type2Positions`, `sensorFinset_new4r3Type1`,
  `sensorFinset_new4r3Type2`: spacing and sensor-position representations of `(4r+3)`-Type 1 and 2.
- `Papers.arxiv_2208_05263.isHoleFree_new4r3Type1`, `isHoleFree_new4r3Type2`,
  `uDOF_new4r3Type1`, `uDOF_new4r3Type2`, `redundancyRatio_new4r3Type1_lt`,
  `redundancyRatio_new4r3Type2_lt`, `modThreeR`, `modThreeK`,
  `tendsto_redundancyRatio_new4r3Type1`, `tendsto_redundancyRatio_new4r3Type2`,
  `weight_new4r3Type1`, `weight_new4r3Type2`, `weight_new4r3_small`: hole-freeness, uDOFs,
  redundancy-ratio `< 3 / 2` bound and `3 / 2` limit, and co-array weights `\omega(1), \omega(2),
  \omega(3)`.

## Source correspondence
- Table I (`\label{table:redundancy thickapprox2}`, row 3, `(4r+3)`-Type-93, line 326):
  `linebarger4r3Spacings`, `linebarger4r3Pattern`, `isHoleFree_linebarger4r3`,
  `uDOF_linebarger4r3`, `weight_linebarger4r3`.
- Section III-C, Eqs. (41)–(44) (`\label{spacing-rep31}`, lines 1038–1068) and Table II
  (`\label{new repre}`, rows 1–2, lines 390–391): `new4r3Type1Spacings`, `new4r3Type2Spacings`,
  `new4r3Type1Positions`, `new4r3Type2Positions`, `sensorFinset_new4r3Type1`,
  `sensorFinset_new4r3Type2`.
- Section III-C, Lemma 3 (`\label{hole-free2}`, line 1073), Theorem 5 (`\label{thm-DOF}` [second],
  lines 1082–1088), and Theorem 6, Eq. (45) (`\label{mutual2}`,
  lines 1107–1112): `isHoleFree_new4r3Type1`, `isHoleFree_new4r3Type2`, `uDOF_new4r3Type1`,
  `uDOF_new4r3Type2`, `redundancyRatio_new4r3Type1_lt`, `redundancyRatio_new4r3Type2_lt`,
  `tendsto_redundancyRatio_new4r3Type1`, `tendsto_redundancyRatio_new4r3Type2`,
  `weight_new4r3Type1`, `weight_new4r3Type2`, `weight_new4r3_small`.

## Formalization Notes
- In `arXiv:2208.05263v1`, Eq. (44) (`\label{position-rep32}`, line 1064) prints
  `10r^2 + 4kr + -3r + 3k - 10` at the start of the `2r + 1` progression after
  `10r^2 + 4rk - 5r + 3k - 10`, whereas adding `2r + 1` gives `10r^2 + 4rk - 3r + 3k - 9`
  (`not_mem_new4r3Type2Positions_typo`, `sensorFinset_new4r3Type2`).
- In `arXiv:2208.05263v1`, Table II (`\label{new repre}`, rows 1–2, lines 390–391) prints `r ≥ 1`
  alongside `w(3) = 2r - 4`, which requires Section III-C's threshold `r ≥ 3` (line 1035;
  `weight_new4r3_small`, `weight_new4r3Type1`, `weight_new4r3Type2`).
-/

public section

namespace Papers.arxiv_2208_05263

/-! ### Linebarger `(4r+3)`-Type-93 Core Array (Table I, Row 3, Line 326) -/

/-- Spacing list `\{1^r, (2r+2)^{r+1}, (4r+3)^{\max(2r+k-3,0)}, (2r+1)^r, r+1, 1^r\}`. -/
def linebarger4r3Spacings (r : ℕ) (k : ℤ) : List ℤ :=
  List.replicate r 1 ++ List.replicate (r + 1) (2 * (r : ℤ) + 2) ++
    List.replicate (2 * (r : ℤ) + k - 3).toNat (4 * (r : ℤ) + 3) ++
    List.replicate r (2 * (r : ℤ) + 1) ++ [(r : ℤ) + 1] ++ List.replicate r 1
theorem linebarger4r3Spacings_def (r : ℕ) (k : ℤ) :
    linebarger4r3Spacings r k = List.replicate r 1 ++ List.replicate (r + 1) (2 * (r : ℤ) + 2) ++
      List.replicate (2 * (r : ℤ) + k - 3).toNat (4 * (r : ℤ) + 3) ++
      List.replicate r (2 * (r : ℤ) + 1) ++ [(r : ℤ) + 1] ++ List.replicate r 1 := by rfl
/-- Structured `SpacingPattern` of `linebarger4r3Spacings r k` with base `4r + 3`. -/
def linebarger4r3Pattern (r : ℕ) (k : ℤ) : SpacingPattern :=
  ⟨List.replicate r 1 ++ List.replicate (r + 1) (2 * (r : ℤ) + 2), 4 * (r : ℤ) + 3,
    (2 * (r : ℤ) + k - 3).toNat,
    List.replicate r (2 * (r : ℤ) + 1) ++ [(r : ℤ) + 1] ++ List.replicate r 1⟩
theorem linebarger4r3Pattern_def (r : ℕ) (k : ℤ) :
    linebarger4r3Pattern r k = ⟨List.replicate r 1 ++ List.replicate (r + 1) (2 * (r : ℤ) + 2),
      4 * (r : ℤ) + 3, (2 * (r : ℤ) + k - 3).toNat,
      List.replicate r (2 * (r : ℤ) + 1) ++ [(r : ℤ) + 1] ++ List.replicate r 1⟩ := by rfl
@[simp, grind =] theorem base_linebarger4r3Pattern (r : ℕ) (k : ℤ) :
    (linebarger4r3Pattern r k).base = 4 * (r : ℤ) + 3 := by rfl
@[simp, grind =] theorem toSpacings_linebarger4r3Pattern (r : ℕ) (k : ℤ) :
    (linebarger4r3Pattern r k).toSpacings = linebarger4r3Spacings r k := by
  simp [SpacingPattern.toSpacings_def, linebarger4r3Pattern, linebarger4r3Spacings,
    List.append_assoc]
/-- `linebarger4r3Pattern r k` satisfies the side-count identity `s_1 + s_2 = (4r + 3) - 1`. -/
theorem isIshiguroDongPattern_linebarger4r3 (r : ℕ) (k : ℤ) :
    (linebarger4r3Pattern r k).IsIshiguroDongPattern := by
  rw [SpacingPattern.isIshiguroDongPattern_iff]; simp [linebarger4r3Pattern]; omega
/-- Every inter-sensor spacing in `linebarger4r3Spacings r k` is at least `1`. -/
theorem one_le_of_mem_linebarger4r3Spacings {r : ℕ} {k : ℤ} {x : ℤ}
    (hx : x ∈ linebarger4r3Spacings r k) : 1 ≤ x := by
  simp only [linebarger4r3Spacings, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
  rcases hx with ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩ <;> omega
/-- `linebarger4r3Spacings r k` has `6r + k` distinct sensor positions when `1 ≤ r` and `1 ≤ k`. -/
theorem card_sensorFinset_linebarger4r3 {r : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ((sensorFinset (linebarger4r3Spacings r k)).card : ℤ) = 6 * (r : ℤ) + k := by
  rw [card_sensorFinset_of_one_le (fun _ ↦ one_le_of_mem_linebarger4r3Spacings)]
  simp [linebarger4r3Spacings]; omega
/-- The aperture of `linebarger4r3Spacings r k` is `12r^2 + 4rk + 2r + 3k - 6` (`1 ≤ r, 1 ≤ k`). -/
theorem aperture_linebarger4r3 {r : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    aperture (linebarger4r3Spacings r k) = 12 * (r : ℤ) ^ 2 + 4 * r * k + 2 * r + 3 * k - 6 := by
  have hm : ((2 * (r : ℤ) + k - 3).toNat : ℤ) = 2 * r + k - 3 := by omega
  rw [aperture_def]; simp [linebarger4r3Spacings, hm]; ring
private theorem scanl_linebarger4r3_toFinset {r : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k) (a : ℤ) :
    (List.scanl (· + ·) a (linebarger4r3Spacings r k)).toFinset =
      arithProg a 1 r ∪ arithProg (a + r) (2 * r + 2) (r + 1) ∪
        arithProg (a + 2 * r ^ 2 + 5 * r + 2) (4 * r + 3) (2 * (r : ℤ) + k - 3).toNat ∪
        arithProg (a + 10 * r ^ 2 + 4 * r * k - r + 3 * k - 7) (2 * r + 1) r ∪
        arithProg (a + 12 * r ^ 2 + 4 * r * k + r + 3 * k - 6) 1 r := by
  have hm : ((2 * (r : ℤ) + k - 3).toNat : ℤ) = 2 * r + k - 3 := by omega
  simp only [linebarger4r3Spacings, scanl_add_append_toFinset, scanl_add_replicate_toFinset,
    scanl_add_singleton_toFinset, List.sum_append, List.sum_replicate, List.sum_singleton,
    nsmul_eq_mul, hm, ← add_assoc]; push_cast; set R : ℤ := (r : ℤ)
  rw [show a + R * 1 = a + R by ring, show a + R + (R + 1) * (2 * R + 2) =
      a + 2 * R ^ 2 + 5 * R + 2 by ring, show a + 2 * R ^ 2 + 5 * R + 2 +
      (2 * R + k - 3) * (4 * R + 3) = a + 10 * R ^ 2 + 4 * R * k - R + 3 * k - 7 by ring,
    show a + 10 * R ^ 2 + 4 * R * k - R + 3 * k - 7 + R * (2 * R + 1) =
      a + 12 * R ^ 2 + 4 * R * k + 3 * k - 7 by ring, show a + 12 * R ^ 2 + 4 * R * k +
      3 * k - 7 + R + 1 = a + 12 * R ^ 2 + 4 * R * k + R + 3 * k - 6 by ring]
  have hE : a + 12 * R ^ 2 + 4 * R * k + 3 * k - 7 ∈
      arithProg (a + 10 * R ^ 2 + 4 * R * k - R + 3 * k - 7) (2 * R + 1) r :=
    mem_arithProg_int_iff.mpr ⟨R, by omega, le_rfl, by ring⟩
  have hF := start_mem_arithProg (a + 12 * R ^ 2 + 4 * R * k + R + 3 * k - 6) 1 r
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ by rcases h with (((((h | h) | h) | h) | (rfl | rfl)) | h) <;> simp_all, by tauto⟩
private def apertureCore4r3 (r : ℕ) (k : ℤ) : ℤ := 12 * (r : ℤ) ^ 2 + 4 * r * k + 2 * r + 3 * k - 6
private theorem mem_core_sub {r : ℕ} {k u v x : ℤ}
    (hu : u ∈ sensorFinset (linebarger4r3Spacings r k))
    (hv : v ∈ sensorFinset (linebarger4r3Spacings r k)) (h : u - v = x) :
    x ∈ diffCoarray (sensorFinset (linebarger4r3Spacings r k)) := h ▸ sub_mem_diffCoarray hu hv
private theorem mem_linebarger_blocks {r : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    let R : ℤ := (r : ℤ); let S := sensorFinset (linebarger4r3Spacings r k)
    (∀ a : ℤ, 0 ≤ a ∧ a ≤ R → a ∈ S) ∧
    (∀ b : ℤ, 0 ≤ b ∧ b ≤ R + 1 → R + (2 * R + 2) * b ∈ S) ∧
    (∀ q : ℤ, 0 ≤ q ∧ q ≤ 2 * R + k - 3 → 2 * R ^ 2 + 5 * R + 2 + (4 * R + 3) * q ∈ S) ∧
    (∀ d : ℤ, 0 ≤ d ∧ d ≤ R + 1 → apertureCore4r3 r k - (2 * R + 1) * d ∈ S) ∧
    (∀ f : ℤ, 0 ≤ f ∧ f ≤ R → apertureCore4r3 r k - f ∈ S) := by
  intro R S; have hS := scanl_linebarger4r3_toFinset hr hk 0
  simp only [zero_add, ← positionsOfSpacings_def, ← sensorFinset_def] at hS
  simp only [S, hS, Finset.mem_union]
  refine ⟨fun a h ↦ ?_, fun b h ↦ ?_, fun q h ↦ ?_, fun d h ↦ ?_, fun f h ↦ ?_⟩
  · left; left; left; left; exact mem_arithProg_int_iff.mpr ⟨a, h.1, h.2, by ring⟩
  · left; left; left; right; exact mem_arithProg_int_iff.mpr ⟨b, h.1, by push_cast; omega, rfl⟩
  · left; left; right; exact mem_arithProg_int_iff.mpr ⟨q, h.1, by omega, rfl⟩
  · rcases eq_or_lt_of_le h.1 with rfl | _
    · right
      exact mem_arithProg_int_iff.mpr ⟨R, by omega, le_rfl, by simp [apertureCore4r3, R]; ring⟩
    · left; right; exact mem_arithProg_int_iff.mpr
        ⟨R + 1 - d, by omega, by omega, by simp [apertureCore4r3, R]; ring⟩
  · right; exact mem_arithProg_int_iff.mpr
      ⟨R - f, by omega, by omega, by simp [apertureCore4r3, R]; ring⟩

private theorem ext_CB {r : ℕ} {k x : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k) (b0 q : ℤ)
    (hbq : 0 ≤ b0 ∧ b0 ≤ r + 1 ∧ 0 ≤ q ∧ q ≤ 3 * r + k - 2 - b0)
    (hx : (4 * (r : ℤ) + 3) * q + (2 * r + 2) * b0 = x) :
    x ∈ diffCoarray (sensorFinset (linebarger4r3Spacings r k)) := by
  obtain ⟨_, hB, hC, hD, _⟩ := mem_linebarger_blocks hr hk
  by_cases hqM : q ≤ 2 * r + k - 3
  · exact mem_core_sub (hC q ⟨hbq.2.2.1, hqM⟩) (hB (r + 1 - b0) (by omega)) (by rw [← hx]; ring)
  · exact mem_core_sub (hD (3 * r + k - 2 - q) (by omega)) (hB (3 * r + k - 2 - q - b0) (by omega))
      (by simp [apertureCore4r3, ← hx]; ring)
private theorem ext_DC {r : ℕ} {k x : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k) (d0 q : ℤ)
    (hdq : 0 ≤ d0 ∧ d0 ≤ r + 1 ∧ 0 ≤ q ∧ q ≤ 3 * r + k - 2 - d0)
    (hx : (4 * (r : ℤ) + 3) * q + (2 * r + 1) * d0 = x) :
    x ∈ diffCoarray (sensorFinset (linebarger4r3Spacings r k)) := by
  obtain ⟨_, hB, hC, hD, _⟩ := mem_linebarger_blocks hr hk
  by_cases hqM : q ≤ 2 * r + k - 3
  · exact mem_core_sub (hD (r + 1 - d0) (by omega)) (hC (2 * r + k - 3 - q) (by omega))
      (by simp [apertureCore4r3, ← hx]; ring)
  · exact mem_core_sub (hD (3 * r + k - 2 - q - d0) (by omega)) (hB (3 * r + k - 2 - q) (by omega))
      (by simp [apertureCore4r3, ← hx]; ring)

private theorem cov_small_linebarger4r3 {r : ℕ} {k x : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * (r : ℤ) ^ 2 + 3 * r + 1) :
    x ∈ diffCoarray (sensorFinset (linebarger4r3Spacings r k)) := by
  obtain ⟨hA, hB, _, hD, hF⟩ := mem_linebarger_blocks hr hk
  set R : ℤ := (r : ℤ); set t := x / (2 * R + 1); set s := x % (2 * R + 1)
  have hdiv : (2 * R + 1) * t + s = x := Int.mul_ediv_add_emod x (2 * R + 1)
  have hs : 0 ≤ s ∧ s < 2 * R + 1 ∧ 0 ≤ t :=
    ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega),
      Int.ediv_nonneg (by omega) (by omega)⟩
  by_cases hs0 : s = 0
  · exact ext_DC hr hk t 0 ⟨hs.2.2, by nlinarith, le_rfl, by nlinarith⟩ (by nlinarith)
  · have hs_pos : 1 ≤ s := by omega
    have htR : t ≤ R := by nlinarith
    by_cases hs_hi : R + 1 ≤ s
    · exact mem_core_sub (hF (2 * R + 1 - s) (by omega)) (hD (t + 1) (by omega)) (by nlinarith)
    · by_cases hts : t ≤ s
      · exact mem_core_sub (hB t (by omega)) (hA (R + t - s) (by omega)) (by nlinarith)
      · by_cases h2s : t ≤ 2 * s
        · exact ext_CB hr hk (2 * s - t) (t - s) (by omega) (by nlinarith)
        · exact ext_DC hr hk (t - 2 * s) s (by omega) (by nlinarith)
private theorem cov_large_linebarger4r3 {r : ℕ} {k x : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hx1 : apertureCore4r3 r k - (2 * (r : ℤ) ^ 2 + 5 * r + 2) ≤ x)
    (hx2 : x ≤ apertureCore4r3 r k) :
    x ∈ diffCoarray (sensorFinset (linebarger4r3Spacings r k)) := by
  obtain ⟨hA, hB, _, hD, hF⟩ := mem_linebarger_blocks hr hk
  set R : ℤ := (r : ℤ); set y := apertureCore4r3 r k - x
  by_cases hy_top : y = 2 * R ^ 2 + 5 * R + 2
  · exact mem_core_sub (hF 0 (by omega)) (hB (R + 1) (by omega)) (by nlinarith)
  · have hy_ub : y ≤ 2 * R ^ 2 + 5 * R + 1 := by omega
    set t := y / (2 * R + 1); set s := y % (2 * R + 1)
    have hdiv := Int.mul_ediv_add_emod y (2 * R + 1)
    have hs : 0 ≤ s ∧ s < 2 * R + 1 :=
      ⟨Int.emod_nonneg y (by omega), Int.emod_lt_of_pos y (by omega)⟩
    have ht : 0 ≤ t ∧ t ≤ R + 1 := ⟨Int.ediv_nonneg (by omega) (by omega), by nlinarith⟩
    by_cases ht0 : t = 0
    · by_cases hsR : s ≤ R
      · exact mem_core_sub (hF 0 (by omega)) (hA s (by omega)) (by nlinarith)
      · exact mem_core_sub (hF (s - R) (by omega)) (hA R (by omega)) (by nlinarith)
    · by_cases hsR : s ≤ R
      · exact mem_core_sub (hD t ht) (hA s (by omega)) (by nlinarith)
      · by_cases hwt : s - R ≤ t
        · exact mem_core_sub (hD (t - (s - R)) (by omega)) (hB (s - R) (by omega)) (by nlinarith)
        · exact mem_core_sub (hF (s - R - t) (by omega)) (hB t ht) (by nlinarith)

private theorem cov_mid_even_linebarger4r3 {r h : ℕ} {k x : ℤ} (hr : 1 ≤ r) (hrh : r = 2 * h)
    (hk : 1 ≤ k) (hx1 : 2 * (r : ℤ) ^ 2 + 3 * r + 2 ≤ x)
    (hx2 : x ≤ apertureCore4r3 r k - (2 * (r : ℤ) ^ 2 + 5 * r + 3)) :
    x ∈ diffCoarray (sensorFinset (linebarger4r3Spacings r k)) := by
  obtain ⟨hA, _, hC, _, hF⟩ := mem_linebarger_blocks hr hk
  set c : ℤ := 4 * (r : ℤ) + 3; set Q := x / c; set rem := x % c; set H : ℤ := (h : ℤ)
  have hdiv := Int.mul_ediv_add_emod x c; have hR : (r : ℤ) = 2 * H := by omega
  have hrem : 0 ≤ rem ∧ rem < c := ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
  have hL : apertureCore4r3 r k = c * (3 * r + k - 2) + r := by simp [apertureCore4r3, c]; ring
  have hQ : H ≤ Q ∧ Q ≤ 2 * r + k - 3 + H := ⟨by nlinarith, by nlinarith⟩
  by_cases h1 : rem ≤ H
  · have : H + 1 ≤ Q := by nlinarith
    exact ext_CB hr hk (2 * rem) (Q - rem) (by omega) (by nlinarith)
  · by_cases h2 : rem ≤ 3 * H + 1
    · exact mem_core_sub (hF (3 * H + 1 - rem) (by omega)) (hC (2 * r + k - 3 - (Q - H)) (by omega))
        (by simp only [apertureCore4r3]; nlinarith)
    · have : Q ≤ 2 * r + k - 3 + H - 1 := by nlinarith
      by_cases h3 : rem ≤ 4 * H + 1
      · exact ext_DC hr hk (2 * (4 * H + 1 - rem) + 1) (Q - (4 * H + 1 - rem)) (by omega)
          (by nlinarith)
      · by_cases h4 : rem ≤ 5 * H + 1
        · exact ext_CB hr hk (2 * (rem - 4 * H - 2) + 1) (Q - (rem - 4 * H - 2)) (by omega)
            (by nlinarith)
        · by_cases h5 : rem ≤ 7 * H + 2
          · exact mem_core_sub (hC (Q - H) (by omega)) (hA (7 * H + 2 - rem) (by omega))
              (by nlinarith)
          · exact ext_DC hr hk (2 * (8 * H + 3 - rem)) (Q - (8 * H + 3 - rem) + 1) (by omega)
              (by nlinarith)
private theorem cov_mid_odd_linebarger4r3 {r h : ℕ} {k x : ℤ} (hr : 1 ≤ r) (hrh : r = 2 * h + 1)
    (hk : 1 ≤ k) (hx1 : 2 * (r : ℤ) ^ 2 + 3 * r + 2 ≤ x)
    (hx2 : x ≤ apertureCore4r3 r k - (2 * (r : ℤ) ^ 2 + 5 * r + 3)) :
    x ∈ diffCoarray (sensorFinset (linebarger4r3Spacings r k)) := by
  obtain ⟨hA, _, hC, _, hF⟩ := mem_linebarger_blocks hr hk
  set c : ℤ := 4 * (r : ℤ) + 3; set Q := x / c; set rem := x % c; set H : ℤ := (h : ℤ)
  have hdiv := Int.mul_ediv_add_emod x c; have hR : (r : ℤ) = 2 * H + 1 := by omega
  have hrem : 0 ≤ rem ∧ rem < c := ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
  have hL : apertureCore4r3 r k = c * (3 * r + k - 2) + r := by simp [apertureCore4r3, c]; ring
  have hQ : H ≤ Q ∧ Q ≤ 2 * r + k - 3 + H := ⟨by nlinarith, by nlinarith⟩
  by_cases h5 : rem ≤ 7 * H + 6
  · by_cases h4 : rem ≤ 5 * H + 4
    · have : H + 1 ≤ Q := by nlinarith
      by_cases h1 : rem ≤ H + 1
      · exact ext_CB hr hk (2 * rem) (Q - rem) (by omega) (by nlinarith)
      · by_cases h2 : rem ≤ 3 * H + 2
        · exact mem_core_sub (hC (Q - H - 1) (by omega)) (hA (3 * H + 2 - rem) (by omega))
            (by nlinarith)
        · by_cases h3 : rem ≤ 4 * H + 3
          · exact ext_DC hr hk (2 * (4 * H + 3 - rem) + 1) (Q - (4 * H + 3 - rem)) (by omega)
              (by nlinarith)
          · exact ext_CB hr hk (2 * (rem - 4 * H - 4) + 1) (Q - (rem - 4 * H - 4)) (by omega)
              (by nlinarith)
    · exact mem_core_sub (hF (7 * H + 6 - rem) (by omega)) (hC (2 * r + k - 3 - (Q - H)) (by omega))
        (by simp only [apertureCore4r3]; nlinarith)
  · have : Q ≤ 2 * r + k - 3 + H - 1 := by nlinarith
    exact ext_DC hr hk (2 * (8 * H + 7 - rem)) (Q - (8 * H + 7 - rem) + 1) (by omega) (by nlinarith)

/-- `sensorFinset (linebarger4r3Spacings r k)` is hole-free on its aperture for `1 ≤ r, 1 ≤ k`. -/
theorem isHoleFree_linebarger4r3 {r : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    IsHoleFree (sensorFinset (linebarger4r3Spacings r k))
      (aperture (linebarger4r3Spacings r k)) := by
  have hap := aperture_linebarger4r3 hr hk; rw [hap]
  refine isHoleFree_of_pos_diffs (zero_mem_sensorFinset _) (fun s hs ↦ ?_) (fun x hx1 hx2 ↦ ?_)
  · obtain ⟨h1, h2⟩ := bounds_of_mem_sensorFinset
      (fun _ hx ↦ by have := one_le_of_mem_linebarger4r3Spacings hx; omega) hs
    rw [← aperture_def, hap] at h2; exact ⟨h1, h2⟩
  · by_cases hsm : x ≤ 2 * (r : ℤ) ^ 2 + 3 * r + 1
    · exact cov_small_linebarger4r3 hr hk hx1 hsm
    · by_cases hlg : apertureCore4r3 r k - (2 * (r : ℤ) ^ 2 + 5 * r + 2) ≤ x
      · exact cov_large_linebarger4r3 hr hk hlg hx2
      · rcases Nat.even_or_odd' r with ⟨h, hrh | hrh⟩
        · exact cov_mid_even_linebarger4r3 hr hrh hk (by omega) (by omega)
        · exact cov_mid_odd_linebarger4r3 hr hrh hk (by omega) (by omega)
/-- Restricted and general uDOF of `linebarger4r3Spacings r k` (`1 ≤ r`, `1 ≤ k`, `N = 6r + k`). -/
theorem uDOF_linebarger4r3 {r N : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hN : (N : ℤ) = 6 * (r : ℤ) + k) :
    (uDOF (aperture (linebarger4r3Spacings r k)) : ℚ) =
        (2 * (N : ℚ) ^ 2 + 2 * N - 2 * (k : ℚ) ^ 2 + 16 * k - 33) / 3 ∧
      generalUDOF (sensorFinset (linebarger4r3Spacings r k)) =
        uDOF (aperture (linebarger4r3Spacings r k)) := by
  have hNq : (N : ℚ) = 6 * (r : ℚ) + k := by exact_mod_cast hN
  have hL : 0 ≤ aperture (linebarger4r3Spacings r k) := by
    rw [aperture_linebarger4r3 hr hk]; nlinarith
  refine ⟨?_, generalUDOF_eq_uDOF ⟨0, zero_mem_sensorFinset _⟩ (isHoleFree_linebarger4r3 hr hk) hL⟩
  rw [aperture_linebarger4r3 hr hk, uDOF_def, hNq]; push_cast; ring

/-! ### Section III-C: Eqs. (41)–(44), Spacing and Location Arrays of `(4r+3)`-Type 1 and 2 -/

/-- Spacing list `\{r+1, 1^r, (2r+2)^{r+1}, (4r+3)^{\max(2r+k-4,0)}, (2r+1)^r, r+1, 1^r\}`. -/
def new4r3Type1Spacings (r : ℕ) (k : ℤ) : List ℤ :=
  [(r : ℤ) + 1] ++ List.replicate r 1 ++ List.replicate (r + 1) (2 * (r : ℤ) + 2) ++
    List.replicate (2 * (r : ℤ) + k - 4).toNat (4 * (r : ℤ) + 3) ++
    List.replicate r (2 * (r : ℤ) + 1) ++ [(r : ℤ) + 1] ++ List.replicate r 1
theorem new4r3Type1Spacings_def (r : ℕ) (k : ℤ) :
    new4r3Type1Spacings r k = [(r : ℤ) + 1] ++ List.replicate r 1 ++
      List.replicate (r + 1) (2 * (r : ℤ) + 2) ++
      List.replicate (2 * (r : ℤ) + k - 4).toNat (4 * (r : ℤ) + 3) ++
      List.replicate r (2 * (r : ℤ) + 1) ++ [(r : ℤ) + 1] ++ List.replicate r 1 := by rfl
/-- Spacing list `\{1^r, (2r+2)^{r+1}, (4r+3)^{\max(2r+k-4,0)}, (2r+1)^r, r+1, 1^r, r+1\}`. -/
def new4r3Type2Spacings (r : ℕ) (k : ℤ) : List ℤ :=
  List.replicate r 1 ++ List.replicate (r + 1) (2 * (r : ℤ) + 2) ++
    List.replicate (2 * (r : ℤ) + k - 4).toNat (4 * (r : ℤ) + 3) ++
    List.replicate r (2 * (r : ℤ) + 1) ++ [(r : ℤ) + 1] ++ List.replicate r 1 ++ [(r : ℤ) + 1]
theorem new4r3Type2Spacings_def (r : ℕ) (k : ℤ) :
    new4r3Type2Spacings r k = List.replicate r 1 ++ List.replicate (r + 1) (2 * (r : ℤ) + 2) ++
      List.replicate (2 * (r : ℤ) + k - 4).toNat (4 * (r : ℤ) + 3) ++
      List.replicate r (2 * (r : ℤ) + 1) ++ [(r : ℤ) + 1] ++ List.replicate r 1 ++
      [(r : ℤ) + 1] := by rfl
private theorem new4r3Type1_eq_cons_core (r : ℕ) (k : ℤ) :
    new4r3Type1Spacings r k = ((r : ℤ) + 1) :: linebarger4r3Spacings r (k - 1) := by
  simp [new4r3Type1Spacings, linebarger4r3Spacings,
    show 2 * (r : ℤ) + (k - 1) - 3 = 2 * r + k - 4 by ring]
private theorem new4r3Type2_eq_core_append (r : ℕ) (k : ℤ) :
    new4r3Type2Spacings r k = linebarger4r3Spacings r (k - 1) ++ [(r : ℤ) + 1] := by
  simp [new4r3Type2Spacings, linebarger4r3Spacings,
    show 2 * (r : ℤ) + (k - 1) - 3 = 2 * r + k - 4 by ring]
/-- Structured `SpacingPattern` of `new4r3Type1Spacings r k` with base `4r + 3`. -/
def new4r3Type1Pattern (r : ℕ) (k : ℤ) : SpacingPattern :=
  ⟨[(r : ℤ) + 1] ++ List.replicate r 1 ++ List.replicate (r + 1) (2 * (r : ℤ) + 2), 4 * (r : ℤ) + 3,
    (2 * (r : ℤ) + k - 4).toNat,
    List.replicate r (2 * (r : ℤ) + 1) ++ [(r : ℤ) + 1] ++ List.replicate r 1⟩
theorem new4r3Type1Pattern_def (r : ℕ) (k : ℤ) :
    new4r3Type1Pattern r k = ⟨[(r : ℤ) + 1] ++ List.replicate r 1 ++
      List.replicate (r + 1) (2 * (r : ℤ) + 2), 4 * (r : ℤ) + 3, (2 * (r : ℤ) + k - 4).toNat,
      List.replicate r (2 * (r : ℤ) + 1) ++ [(r : ℤ) + 1] ++ List.replicate r 1⟩ := by rfl
/-- Structured `SpacingPattern` of `new4r3Type2Spacings r k` with base `4r + 3`. -/
def new4r3Type2Pattern (r : ℕ) (k : ℤ) : SpacingPattern :=
  ⟨List.replicate r 1 ++ List.replicate (r + 1) (2 * (r : ℤ) + 2), 4 * (r : ℤ) + 3,
    (2 * (r : ℤ) + k - 4).toNat,
    List.replicate r (2 * (r : ℤ) + 1) ++ [(r : ℤ) + 1] ++ List.replicate r 1 ++ [(r : ℤ) + 1]⟩
theorem new4r3Type2Pattern_def (r : ℕ) (k : ℤ) :
    new4r3Type2Pattern r k = ⟨List.replicate r 1 ++ List.replicate (r + 1) (2 * (r : ℤ) + 2),
      4 * (r : ℤ) + 3, (2 * (r : ℤ) + k - 4).toNat, List.replicate r (2 * (r : ℤ) + 1) ++
      [(r : ℤ) + 1] ++ List.replicate r 1 ++ [(r : ℤ) + 1]⟩ := by rfl
@[simp, grind =] theorem base_new4r3Type1Pattern (r : ℕ) (k : ℤ) :
    (new4r3Type1Pattern r k).base = 4 * (r : ℤ) + 3 := by rfl
@[simp, grind =] theorem base_new4r3Type2Pattern (r : ℕ) (k : ℤ) :
    (new4r3Type2Pattern r k).base = 4 * (r : ℤ) + 3 := by rfl
@[simp, grind =] theorem toSpacings_new4r3Type1Pattern (r : ℕ) (k : ℤ) :
    (new4r3Type1Pattern r k).toSpacings = new4r3Type1Spacings r k := by
  simp [SpacingPattern.toSpacings_def, new4r3Type1Pattern, new4r3Type1Spacings, List.append_assoc]
@[simp, grind =] theorem toSpacings_new4r3Type2Pattern (r : ℕ) (k : ℤ) :
    (new4r3Type2Pattern r k).toSpacings = new4r3Type2Spacings r k := by
  simp [SpacingPattern.toSpacings_def, new4r3Type2Pattern, new4r3Type2Spacings, List.append_assoc]
/-- `new4r3Type1Pattern r k` satisfies the balanced side-count relation `s_1 + s_2 = 4r + 3`. -/
theorem isBalancedBasePattern_new4r3Type1 (r : ℕ) (k : ℤ) :
    (new4r3Type1Pattern r k).IsBalancedBasePattern := by
  rw [SpacingPattern.isBalancedBasePattern_iff]; simp [new4r3Type1Pattern]; omega
/-- `new4r3Type2Pattern r k` satisfies the balanced side-count relation `s_1 + s_2 = 4r + 3`. -/
theorem isBalancedBasePattern_new4r3Type2 (r : ℕ) (k : ℤ) :
    (new4r3Type2Pattern r k).IsBalancedBasePattern := by
  rw [SpacingPattern.isBalancedBasePattern_iff]; simp [new4r3Type2Pattern]; omega
/-- Every inter-sensor spacing in `new4r3Type1Spacings r k` is at least `1`. -/
theorem one_le_of_mem_new4r3Type1Spacings {r : ℕ} {k : ℤ} {x : ℤ}
    (hx : x ∈ new4r3Type1Spacings r k) : 1 ≤ x := by
  rw [new4r3Type1_eq_cons_core, List.mem_cons] at hx
  exact hx.elim (fun _ ↦ by omega) one_le_of_mem_linebarger4r3Spacings
/-- Every inter-sensor spacing in `new4r3Type2Spacings r k` is at least `1`. -/
theorem one_le_of_mem_new4r3Type2Spacings {r : ℕ} {k : ℤ} {x : ℤ}
    (hx : x ∈ new4r3Type2Spacings r k) : 1 ≤ x := by
  rw [new4r3Type2_eq_core_append, List.mem_append, List.mem_singleton] at hx
  exact hx.elim one_le_of_mem_linebarger4r3Spacings (fun _ ↦ by omega)
/-- `new4r3Type1Spacings r k` has `6r + k` distinct sensor positions when `1 ≤ r` and `2 ≤ k`. -/
theorem card_sensorFinset_new4r3Type1 {r : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    ((sensorFinset (new4r3Type1Spacings r k)).card : ℤ) = 6 * (r : ℤ) + k := by
  rw [card_sensorFinset_of_one_le (fun _ ↦ one_le_of_mem_new4r3Type1Spacings),
    new4r3Type1_eq_cons_core, List.length_cons]; simp [linebarger4r3Spacings]; omega
/-- `new4r3Type2Spacings r k` has `6r + k` distinct sensor positions when `1 ≤ r` and `2 ≤ k`. -/
theorem card_sensorFinset_new4r3Type2 {r : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    ((sensorFinset (new4r3Type2Spacings r k)).card : ℤ) = 6 * (r : ℤ) + k := by
  rw [card_sensorFinset_of_one_le (fun _ ↦ one_le_of_mem_new4r3Type2Spacings),
    new4r3Type2_eq_core_append]; simp [linebarger4r3Spacings]; omega
/-- The aperture of `new4r3Type1Spacings r k` is `12r^2 + 4rk - r + 3k - 8` (`1 ≤ r, 2 ≤ k`). -/
theorem aperture_new4r3Type1 {r : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    aperture (new4r3Type1Spacings r k) = 12 * (r : ℤ) ^ 2 + 4 * r * k - r + 3 * k - 8 := by
  rw [new4r3Type1_eq_cons_core, aperture_cons, aperture_linebarger4r3 hr (by omega)]; ring
/-- The aperture of `new4r3Type2Spacings r k` is `12r^2 + 4rk - r + 3k - 8` (`1 ≤ r, 2 ≤ k`). -/
theorem aperture_new4r3Type2 {r : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    aperture (new4r3Type2Spacings r k) = 12 * (r : ℤ) ^ 2 + 4 * r * k - r + 3 * k - 8 := by
  rw [new4r3Type2_eq_core_append, aperture_append, aperture_linebarger4r3 hr (by omega),
    aperture_def, List.sum_singleton]; ring
/-- Closed-form arithmetic-progression union for sensor positions of `new4r3Type1Spacings r k`. -/
def new4r3Type1Positions (r : ℕ) (k : ℤ) : Finset ℤ :=
  {0} ∪ arithProg ((r : ℤ) + 1) 1 r ∪ arithProg (4 * (r : ℤ) + 3) (2 * (r : ℤ) + 2) r ∪
    arithProg (2 * (r : ℤ) ^ 2 + 10 * r + 6) (4 * r + 3) (2 * (r : ℤ) + k - 5).toNat ∪
    arithProg (10 * (r : ℤ) ^ 2 + 4 * k * r - 2 * r + 3 * k - 8) (2 * r + 1) (r - 1) ∪
    arithProg (12 * (r : ℤ) ^ 2 + 4 * r * k - 2 * r + 3 * k - 8) 1 r
theorem new4r3Type1Positions_def (r : ℕ) (k : ℤ) :
    new4r3Type1Positions r k = {0} ∪ arithProg ((r : ℤ) + 1) 1 r ∪
      arithProg (4 * (r : ℤ) + 3) (2 * (r : ℤ) + 2) r ∪
      arithProg (2 * (r : ℤ) ^ 2 + 10 * r + 6) (4 * r + 3) (2 * (r : ℤ) + k - 5).toNat ∪
      arithProg (10 * (r : ℤ) ^ 2 + 4 * k * r - 2 * r + 3 * k - 8) (2 * r + 1) (r - 1) ∪
      arithProg (12 * (r : ℤ) ^ 2 + 4 * r * k - 2 * r + 3 * k - 8) 1 r := by rfl
/-- Closed-form arithmetic-progression union for sensor positions of `new4r3Type2Spacings r k`. -/
def new4r3Type2Positions (r : ℕ) (k : ℤ) : Finset ℤ :=
  arithProg 0 1 r ∪ arithProg (3 * (r : ℤ) + 2) (2 * (r : ℤ) + 2) r ∪
    arithProg (2 * (r : ℤ) ^ 2 + 9 * r + 5) (4 * r + 3) (2 * (r : ℤ) + k - 5).toNat ∪
    arithProg (10 * (r : ℤ) ^ 2 + 4 * k * r - 3 * r + 3 * k - 9) (2 * r + 1) (r - 1) ∪
    arithProg (12 * (r : ℤ) ^ 2 + 4 * r * k - 3 * r + 3 * k - 9) 1 r ∪
    {12 * (r : ℤ) ^ 2 + 4 * k * r - r + 3 * k - 8}
theorem new4r3Type2Positions_def (r : ℕ) (k : ℤ) :
    new4r3Type2Positions r k = arithProg 0 1 r ∪ arithProg (3 * (r : ℤ) + 2) (2 * (r : ℤ) + 2) r ∪
      arithProg (2 * (r : ℤ) ^ 2 + 9 * r + 5) (4 * r + 3) (2 * (r : ℤ) + k - 5).toNat ∪
      arithProg (10 * (r : ℤ) ^ 2 + 4 * k * r - 3 * r + 3 * k - 9) (2 * r + 1) (r - 1) ∪
      arithProg (12 * (r : ℤ) ^ 2 + 4 * r * k - 3 * r + 3 * k - 9) 1 r ∪
      {12 * (r : ℤ) ^ 2 + 4 * k * r - r + 3 * k - 8} := by rfl

private theorem arithProg_succ_absorb {A : Finset ℤ} {a d : ℤ} {n : ℕ} (ha : a ∈ A) :
    A ∪ arithProg a d (n + 1) = A ∪ arithProg (a + d) d n := by
  rw [← scanl_add_replicate_toFinset, List.replicate_succ, scanl_add_cons_toFinset,
    scanl_add_replicate_toFinset]; ext x; simp only [Finset.mem_union, Finset.mem_insert]
  exact ⟨fun h ↦ h.elim Or.inl fun h ↦ h.elim (fun hEq ↦ Or.inl (hEq ▸ ha)) Or.inr,
    fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr)⟩
private theorem scanl_linebarger4r3_split {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : 2 ≤ k) (a : ℤ) :
    (List.scanl (· + ·) a (linebarger4r3Spacings r (k - 1))).toFinset =
      arithProg a 1 r ∪ arithProg (a + 3 * r + 2) (2 * r + 2) r ∪
        arithProg (a + 2 * r ^ 2 + 9 * r + 5) (4 * r + 3) (2 * (r : ℤ) + k - 5).toNat ∪
        arithProg (a + 10 * r ^ 2 + 4 * k * r - 3 * r + 3 * k - 9) (2 * r + 1) (r - 1) ∪
        arithProg (a + 12 * r ^ 2 + 4 * r * k - 3 * r + 3 * k - 9) 1 r := by
  rw [scanl_linebarger4r3_toFinset (by omega) (by omega) a]
  set R : ℤ := (r : ℤ); set aD := a + 10 * R ^ 2 + 4 * R * (k - 1) - R + 3 * (k - 1) - 7
  have hm_s : (2 * R + (k - 1) - 3).toNat = (2 * R + k - 5).toNat + 1 := by omega
  have hr_s : arithProg aD (2 * R + 1) r = arithProg aD (2 * R + 1) ((r - 1) + 1) := by
    congr 1; omega
  rw [arithProg_succ_absorb (mem_arithProg_int_iff.mpr ⟨R, by omega, le_rfl, by ring⟩), hm_s,
    arithProg_succ_absorb (Finset.mem_union_right _
      (mem_arithProg_int_iff.mpr ⟨R, by omega, le_rfl, by ring⟩)), hr_s,
    arithProg_succ_absorb (Finset.mem_union_right _
      (mem_arithProg_int_iff.mpr ⟨2 * R + k - 5, by omega, by omega, by dsimp [aD]; ring⟩))]
  dsimp [aD]; ring_nf
private theorem core_shift_holeFree {r : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    (linebarger4r3Spacings r (k - 1)).sum = 12 * (r : ℤ) ^ 2 + 4 * r * k - 2 * r + 3 * k - 9 ∧
      IsHoleFree (sensorFinset (linebarger4r3Spacings r (k - 1)))
        (12 * (r : ℤ) ^ 2 + 4 * r * k - 2 * r + 3 * k - 9) := by
  have hs : (linebarger4r3Spacings r (k - 1)).sum =
      12 * (r : ℤ) ^ 2 + 4 * r * k - 2 * r + 3 * k - 9 := by
    rw [← aperture_def, aperture_linebarger4r3 hr (by omega)]; ring
  exact ⟨hs, by rw [← hs, ← aperture_def]; exact isHoleFree_linebarger4r3 hr (by omega)⟩

/-- `sensorFinset (new4r3Type1Spacings r k)` equals `new4r3Type1Positions r k` (`2 ≤ r, 2 ≤ k`). -/
theorem sensorFinset_new4r3Type1 {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    sensorFinset (new4r3Type1Spacings r k) = new4r3Type1Positions r k := by
  rw [sensorFinset_def, positionsOfSpacings_def, new4r3Type1_eq_cons_core, scanl_add_cons_toFinset,
    zero_add, scanl_linebarger4r3_split hr hk ((r : ℤ) + 1), new4r3Type1Positions]
  ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; ring_nf; tauto
/-- `sensorFinset (new4r3Type2Spacings r k)` equals `new4r3Type2Positions r k` (`2 ≤ r, 2 ≤ k`). -/
theorem sensorFinset_new4r3Type2 {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    sensorFinset (new4r3Type2Spacings r k) = new4r3Type2Positions r k := by
  rw [sensorFinset_def, positionsOfSpacings_def, new4r3Type2_eq_core_append,
    scanl_add_append_toFinset, zero_add, (core_shift_holeFree (by omega) hk).1,
    scanl_add_singleton_toFinset, scanl_linebarger4r3_split hr hk 0, new4r3Type2Positions]
  simp only [zero_add]
  have hL : 12 * (r : ℤ) ^ 2 + 4 * r * k - 2 * r + 3 * k - 9 ∈
      arithProg (12 * (r : ℤ) ^ 2 + 4 * r * k - 3 * r + 3 * k - 9) 1 r :=
    mem_arithProg_int_iff.mpr ⟨r, by omega, le_rfl, by ring⟩
  rw [show 12 * (r : ℤ) ^ 2 + 4 * r * k - 2 * r + 3 * k - 9 + ((r : ℤ) + 1) =
      12 * (r : ℤ) ^ 2 + 4 * k * r - r + 3 * k - 8 by ring]
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ h.elim Or.inl fun h ↦ h.elim (fun hEq ↦ Or.inl (Or.inr (hEq ▸ hL))) Or.inr,
    fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr)⟩
/-- Integer `10r^2 + 4kr - 3r + 3k - 10` is not in `sensorFinset (new4r3Type2Spacings r k)` when
`1 ≤ r` and `2 ≤ k`. -/
theorem not_mem_new4r3Type2Positions_typo {r : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    (10 * (r : ℤ) ^ 2 + 4 * k * r - 3 * r + 3 * k - 10) ∉
      sensorFinset (new4r3Type2Spacings r k) := by
  have hm4 : ((2 * (r : ℤ) + (k - 1) - 3).toNat : ℤ) = 2 * r + k - 4 := by omega
  rw [sensorFinset_def, positionsOfSpacings_def, new4r3Type2_eq_core_append,
    scanl_add_append_toFinset, zero_add, (core_shift_holeFree hr hk).1,
    scanl_add_singleton_toFinset, scanl_linebarger4r3_toFinset hr (by omega) 0]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_arithProg_int_iff,
    zero_add, hm4]
  rintro (((((⟨i, hi1, hi2, h⟩ | ⟨i, hi1, hi2, h⟩) | ⟨i, hi1, hi2, h⟩) |
      ⟨i, hi1, hi2, h⟩) | ⟨i, hi1, hi2, h⟩) | (h | h))
  · nlinarith
  · push_cast at hi2; nlinarith
  · nlinarith
  · rcases eq_or_lt_of_le hi1 with rfl | _ <;> nlinarith
  all_goals nlinarith

/-! ### Lemma 3 and Theorem 5: Hole-Freeness, uDOFs -/

/-- `sensorFinset (new4r3Type1Spacings r k)` is hole-free on its aperture for `1 ≤ r, 2 ≤ k`. -/
theorem isHoleFree_new4r3Type1 {r : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    IsHoleFree (sensorFinset (new4r3Type1Spacings r k)) (aperture (new4r3Type1Spacings r k)) := by
  obtain ⟨hsum, hcore⟩ := core_shift_holeFree hr hk
  rw [show aperture (new4r3Type1Spacings r k) =
      (12 * (r : ℤ) ^ 2 + 4 * r * k - 2 * r + 3 * k - 9) + (r + 1) by
    rw [aperture_new4r3Type1 hr hk]; ring, new4r3Type1_eq_cons_core]
  refine isHoleFree_cons_of_core (by omega)
    (fun _ hx ↦ by have := one_le_of_mem_linebarger4r3Spacings hx; omega) hsum hcore fun x _ _ ↦ ?_
  have hmem : x ∈ sensorFinset (((r : ℤ) + 1) :: linebarger4r3Spacings r (k - 1)) := by
    rw [sensorFinset_def, positionsOfSpacings_def, scanl_add_cons_toFinset, zero_add,
      scanl_linebarger4r3_toFinset hr (by omega) ((r : ℤ) + 1)]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_arithProg_int_iff.mpr
      ⟨x - (12 * (r : ℤ) ^ 2 + 4 * r * k - 2 * r + 3 * k - 8), by omega, by omega, by ring⟩))
  convert sub_mem_diffCoarray hmem (zero_mem_sensorFinset _) using 1; ring
/-- `sensorFinset (new4r3Type2Spacings r k)` is hole-free on its aperture for `1 ≤ r, 2 ≤ k`. -/
theorem isHoleFree_new4r3Type2 {r : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    IsHoleFree (sensorFinset (new4r3Type2Spacings r k)) (aperture (new4r3Type2Spacings r k)) := by
  obtain ⟨hsum, hcore⟩ := core_shift_holeFree hr hk
  set Lcore : ℤ := 12 * (r : ℤ) ^ 2 + 4 * r * k - 2 * r + 3 * k - 9
  rw [show aperture (new4r3Type2Spacings r k) = Lcore + (r + 1) by
    rw [aperture_new4r3Type2 hr hk]; dsimp [Lcore]; ring, new4r3Type2_eq_core_append]
  refine isHoleFree_append_singleton_of_core (by omega)
    (fun _ hx ↦ by have := one_le_of_mem_linebarger4r3Spacings hx; omega) hsum hcore fun x _ _ ↦ ?_
  set D := linebarger4r3Spacings r (k - 1) ++ [(r : ℤ) + 1]
  have hL_mem : Lcore + (r + 1) ∈ sensorFinset D := by
    rw [show Lcore + ((r : ℤ) + 1) = D.sum by simp [D, hsum]]; exact sum_mem_sensorFinset D
  have ha_mem : Lcore + (r + 1) - x ∈ sensorFinset D := by
    rw [sensorFinset_def, positionsOfSpacings_def, scanl_add_append_toFinset,
      scanl_linebarger4r3_toFinset hr (by omega) 0]
    simp only [Finset.mem_union, zero_add]; left; left; left; left; left
    exact mem_arithProg_int_iff.mpr ⟨Lcore + (r + 1) - x, by omega, by omega, by ring⟩
  convert sub_mem_diffCoarray hL_mem ha_mem using 1; ring
private def aperture4r3 (r : ℕ) (k : ℤ) : ℤ := 12 * (r : ℤ) ^ 2 + 4 * r * k - r + 3 * k - 8
private theorem uDOF_of_4r3 {D : List ℤ} {r N : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    (hN : (N : ℤ) = 6 * r + k) (hap : aperture D = aperture4r3 r k)
    (hhf : IsHoleFree (sensorFinset D) (aperture D)) :
    (uDOF (aperture D) : ℚ) = (2 * (N : ℚ) ^ 2 - N - 2 * (k : ℚ) ^ 2 + 19 * k - 45) / 3 ∧
      generalUDOF (sensorFinset D) = uDOF (aperture D) := by
  have hNq : (N : ℚ) = 6 * (r : ℚ) + k := by exact_mod_cast hN
  have hL : 0 ≤ aperture D := by rw [hap, aperture4r3]; nlinarith
  refine ⟨?_, generalUDOF_eq_uDOF ⟨0, zero_mem_sensorFinset _⟩ hhf hL⟩
  rw [hap, uDOF_def, aperture4r3, hNq]; push_cast; ring
/-- Restricted and general uDOF of `new4r3Type1Spacings r k` (`1 ≤ r`, `2 ≤ k`, `N = 6r + k`). -/
theorem uDOF_new4r3Type1 {r N : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    (hN : (N : ℤ) = 6 * (r : ℤ) + k) :
    (uDOF (aperture (new4r3Type1Spacings r k)) : ℚ) =
        (2 * (N : ℚ) ^ 2 - N - 2 * (k : ℚ) ^ 2 + 19 * k - 45) / 3 ∧
      generalUDOF (sensorFinset (new4r3Type1Spacings r k)) =
        uDOF (aperture (new4r3Type1Spacings r k)) := by
  exact uDOF_of_4r3 hr hk hN (aperture_new4r3Type1 hr hk) (isHoleFree_new4r3Type1 hr hk)
/-- Restricted and general uDOF of `new4r3Type2Spacings r k` (`1 ≤ r`, `2 ≤ k`, `N = 6r + k`). -/
theorem uDOF_new4r3Type2 {r N : ℕ} {k : ℤ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    (hN : (N : ℤ) = 6 * (r : ℤ) + k) :
    (uDOF (aperture (new4r3Type2Spacings r k)) : ℚ) =
        (2 * (N : ℚ) ^ 2 - N - 2 * (k : ℚ) ^ 2 + 19 * k - 45) / 3 ∧
      generalUDOF (sensorFinset (new4r3Type2Spacings r k)) =
        uDOF (aperture (new4r3Type2Spacings r k)) := by
  exact uDOF_of_4r3 hr hk hN (aperture_new4r3Type2 hr hk) (isHoleFree_new4r3Type2 hr hk)
private theorem redundancyRatio_aperture4r3_lt {r N : ℕ} {k : ℤ} (hr : 3 ≤ r)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 7) (hN : (N : ℤ) = 6 * r + k) :
    redundancyRatio N (aperture4r3 r k) < 3 / 2 := by
  have hL_pos : (0 : ℤ) < aperture4r3 r k := by simp only [aperture4r3]; nlinarith
  have hk_quad : 0 ≤ (k - 2) * (8 - k) := mul_nonneg (by omega) (by omega)
  have hineq_int : 2 * (N : ℤ) * (N - 1) < 3 * (2 * aperture4r3 r k) := by
    rw [hN]; simp only [aperture4r3]; nlinarith
  have hineq_rat : 2 * (N : ℚ) * (N - 1) < 3 * (2 * (aperture4r3 r k : ℚ)) := by
    exact_mod_cast hineq_int
  rw [redundancyRatio_def, div_lt_iff₀ (by positivity)]; linarith
/-- Redundancy ratio `< 3 / 2` for `new4r3Type1Spacings r k` when `3 ≤ r` and `2 ≤ k ≤ 7`. -/
theorem redundancyRatio_new4r3Type1_lt {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk1 : 2 ≤ k) (hk2 : k ≤ 7) :
    redundancyRatio (sensorFinset (new4r3Type1Spacings r k)).card
      (aperture (new4r3Type1Spacings r k)) < 3 / 2 := by
  rw [aperture_new4r3Type1 (by omega) hk1]
  exact redundancyRatio_aperture4r3_lt hr hk1 hk2 (card_sensorFinset_new4r3Type1 (by omega) hk1)
/-- Redundancy ratio `< 3 / 2` for `new4r3Type2Spacings r k` when `3 ≤ r` and `2 ≤ k ≤ 7`. -/
theorem redundancyRatio_new4r3Type2_lt {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk1 : 2 ≤ k) (hk2 : k ≤ 7) :
    redundancyRatio (sensorFinset (new4r3Type2Spacings r k)).card
      (aperture (new4r3Type2Spacings r k)) < 3 / 2 := by
  rw [aperture_new4r3Type2 (by omega) hk1]
  exact redundancyRatio_aperture4r3_lt hr hk1 hk2 (card_sensorFinset_new4r3Type2 (by omega) hk1)
/-- Quotient parameter `r = (N - 2) / 6` decomposing `N = 6r + k` with `2 ≤ k ≤ 7` (`2 ≤ N`). -/
def modThreeR (N : ℕ) : ℕ := (N - 2) / 6
theorem modThreeR_def (N : ℕ) : modThreeR N = (N - 2) / 6 := by rfl
/-- Shifted remainder `k = N - 6 * modThreeR N` lying in `[2, 7]` whenever `2 ≤ N`. -/
def modThreeK (N : ℕ) : ℤ := (N : ℤ) - 6 * (modThreeR N : ℤ)
theorem modThreeK_def (N : ℕ) : modThreeK N = (N : ℤ) - 6 * (modThreeR N : ℤ) := by rfl
private theorem modThree_props {N : ℕ} (hN : 20 ≤ N) :
    3 ≤ modThreeR N ∧ 2 ≤ modThreeK N ∧ modThreeK N ≤ 7 ∧
      6 * (modThreeR N : ℤ) + modThreeK N = N := by simp only [modThreeK, modThreeR]; omega
private theorem tendsto_redundancyRatio_4r3_core : Filter.Tendsto
    (fun N : ℕ ↦ (redundancyRatio N (aperture4r3 (modThreeR N) (modThreeK N)) : ℝ))
    Filter.atTop (nhds (3 / 2 : ℝ)) := by
  suffices hdiff : Filter.Tendsto (fun N : ℕ ↦ (3 / 2 : ℝ) -
      (redundancyRatio N (aperture4r3 (modThreeR N) (modThreeK N)) : ℝ)) Filter.atTop (nhds 0) by
    simpa using (tendsto_const_nhds (x := (3 / 2 : ℝ))).sub hdiff
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨20, fun N hN ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨20, fun N hN ↦ ?_⟩) (tendsto_const_div_atTop_nhds_zero_nat 3)
  · obtain ⟨hr, hk1, hk2, h6r⟩ := modThree_props hN
    have hlt := Rat.cast_lt (K := ℝ).mpr (redundancyRatio_aperture4r3_lt hr hk1 hk2 h6r.symm)
    push_cast at hlt; linarith
  · obtain ⟨_, hk1, hk2, h6r⟩ := modThree_props hN
    have h6rR : (N : ℝ) = 6 * (modThreeR N : ℝ) + (modThreeK N : ℝ) := by exact_mod_cast h6r.symm
    have hk : (2 : ℝ) ≤ (modThreeK N : ℝ) ∧ (modThreeK N : ℝ) ≤ 7 ∧ (20 : ℝ) ≤ (N : ℝ) :=
      ⟨by exact_mod_cast hk1, by exact_mod_cast hk2, by exact_mod_cast hN⟩
    set Lr : ℝ := (aperture4r3 (modThreeR N) (modThreeK N) : ℝ)
    have h6L : 6 * Lr = 2 * (N : ℝ) ^ 2 - N - 2 * (modThreeK N : ℝ) ^ 2 +
        19 * (modThreeK N : ℝ) - 48 := by
      dsimp [Lr]; simp only [aperture4r3]; push_cast; rw [h6rR]; ring
    have hq : 0 ≤ ((modThreeK N : ℝ) - 2) * (7 - (modThreeK N : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    have hLr : 0 < Lr := by nlinarith
    rw [redundancyRatio_def]; push_cast; change (3 / 2 : ℝ) - N * (N - 1) / (2 * Lr) ≤ _
    rw [show (3 / 2 : ℝ) - N * (N - 1) / (2 * Lr) = (3 * Lr - N * (N - 1)) / (2 * Lr) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
/-- The redundancy ratio of `new4r3Type1Spacings (modThreeR N) (modThreeK N)` tends to `3 / 2`. -/
theorem tendsto_redundancyRatio_new4r3Type1 :
    Filter.Tendsto (fun N : ℕ ↦ (redundancyRatio
        (sensorFinset (new4r3Type1Spacings (modThreeR N) (modThreeK N))).card
        (aperture (new4r3Type1Spacings (modThreeR N) (modThreeK N))) : ℝ))
      Filter.atTop (nhds (3 / 2 : ℝ)) := by
  refine tendsto_redundancyRatio_4r3_core.congr' (Filter.eventually_atTop.mpr ⟨20, fun N hN ↦ ?_⟩)
  obtain ⟨hr, hk1, _, h6r⟩ := modThree_props hN
  have hc := card_sensorFinset_new4r3Type1 (by omega : 1 ≤ modThreeR N) hk1
  dsimp only; rw [show (sensorFinset _).card = N by omega, aperture_new4r3Type1 (by omega) hk1]; rfl
/-- The redundancy ratio of `new4r3Type2Spacings (modThreeR N) (modThreeK N)` tends to `3 / 2`. -/
theorem tendsto_redundancyRatio_new4r3Type2 :
    Filter.Tendsto (fun N : ℕ ↦ (redundancyRatio
        (sensorFinset (new4r3Type2Spacings (modThreeR N) (modThreeK N))).card
        (aperture (new4r3Type2Spacings (modThreeR N) (modThreeK N))) : ℝ))
      Filter.atTop (nhds (3 / 2 : ℝ)) := by
  refine tendsto_redundancyRatio_4r3_core.congr' (Filter.eventually_atTop.mpr ⟨20, fun N hN ↦ ?_⟩)
  obtain ⟨hr, hk1, _, h6r⟩ := modThree_props hN
  have hc := card_sensorFinset_new4r3Type2 (by omega : 1 ≤ modThreeR N) hk1
  dsimp only; rw [show (sensorFinset _).card = N by omega, aperture_new4r3Type2 (by omega) hk1]; rfl

/-! ### Theorem 6 (`\label{mutual2}`, Eq. (45)): Co-array Weights and Small-`r` Sharpness -/

private theorem countAdjPairs_sep {a b m : ℤ} (ha : a ≤ 3) (hb : b ≤ 3) (hm : 4 ≤ m)
    (A B : List ℤ) :
    countAdjPairs a b (A ++ m :: B) = countAdjPairs a b A + countAdjPairs a b B := by
  induction A with
  | nil => cases B <;> simp [countAdjPairs_cons_cons]; omega
  | cons x A' ih => cases A' with
    | nil =>
      rw [List.singleton_append, countAdjPairs_cons_cons, countAdjPairs_singleton, zero_add,
        show m :: B = [] ++ m :: B from rfl, ih, countAdjPairs_nil, zero_add]; split_ifs <;> omega
    | cons y A'' => simp only [List.cons_append, countAdjPairs_cons_cons] at ih ⊢; omega
private theorem countAdjTriples_sep {a b c m : ℤ} (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3)
    (hm : 4 ≤ m) (A B : List ℤ) :
    countAdjTriples a b c (A ++ m :: B) = countAdjTriples a b c A + countAdjTriples a b c B := by
  induction A with
  | nil => rcases B with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [countAdjTriples_cons_cons_cons]; omega
  | cons x A' ih =>
    rcases A' with _ | ⟨y, _ | ⟨z, A''⟩⟩
    · rcases B with _ | ⟨u, B'⟩; · simp
      rw [List.singleton_append, countAdjTriples_cons_cons_cons, countAdjTriples_singleton,
        zero_add, show m :: u :: B' = [] ++ m :: u :: B' from rfl, ih, countAdjTriples_nil]
      split_ifs <;> omega
    · simp only [List.cons_append, List.nil_append, countAdjTriples_cons_cons_cons,
        countAdjTriples_pair, countAdjTriples_singleton, zero_add] at ih ⊢; rw [ih]
      split_ifs <;> omega
    · simp only [List.cons_append, countAdjTriples_cons_cons_cons] at ih ⊢; omega
private theorem countAdj_mid_ge4 {M : List ℤ} (hM_ne : M ≠ []) (hM : ∀ x ∈ M, 4 ≤ x)
    {a b c : ℤ} (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3) (L R : List ℤ) :
    countAdjPairs a b (L ++ M ++ R) = countAdjPairs a b L + countAdjPairs a b R ∧
      countAdjTriples a b c (L ++ M ++ R) = countAdjTriples a b c L + countAdjTriples a b c R := by
  rcases M with _ | ⟨m, M'⟩; · contradiction
  have hm := hM m List.mem_cons_self
  have hM' : ∀ x ∈ M', 4 ≤ x := fun x hx ↦ hM x (List.mem_cons_of_mem m hx)
  clear hM_ne hM
  rw [List.append_assoc, List.cons_append, countAdjPairs_sep ha hb hm,
    countAdjTriples_sep ha hb hc hm]
  suffices h : countAdjPairs a b (M' ++ R) = countAdjPairs a b R ∧
      countAdjTriples a b c (M' ++ R) = countAdjTriples a b c R by rw [h.1, h.2]; exact ⟨rfl, rfl⟩
  induction M' with
  | nil => exact ⟨rfl, rfl⟩
  | cons m₂ M'' ih =>
    have hm₂ := hM' m₂ List.mem_cons_self
    obtain ⟨ih2, ih3⟩ := ih (fun x hx ↦ hM' x (List.mem_cons_of_mem m₂ hx))
    rw [List.cons_append, show m₂ :: (M'' ++ R) = [] ++ m₂ :: (M'' ++ R) from rfl,
      countAdjPairs_sep ha hb hm₂, countAdjTriples_sep ha hb hc hm₂, countAdjPairs_nil,
      countAdjTriples_nil, zero_add, zero_add, ih2, ih3]; exact ⟨rfl, rfl⟩
private theorem weights_split_mid_4r3 {L M R : List ℤ} (hpos : ∀ x ∈ L ++ M ++ R, 1 ≤ x)
    (hM_ne : M ≠ []) (hM_ge : ∀ x ∈ M, 4 ≤ x) :
    weight (sensorFinset (L ++ M ++ R)) 1 = L.count 1 + R.count 1 ∧
      weight (sensorFinset (L ++ M ++ R)) 2 =
        L.count 2 + R.count 2 + countAdjPairs 1 1 L + countAdjPairs 1 1 R ∧
      weight (sensorFinset (L ++ M ++ R)) 3 = L.count 3 + R.count 3 + countAdjPairs 1 2 L +
        countAdjPairs 1 2 R + countAdjPairs 2 1 L + countAdjPairs 2 1 R +
        countAdjTriples 1 1 1 L + countAdjTriples 1 1 1 R := by
  have hcnt : ∀ {d : ℤ}, d ≤ 3 → M.count d = 0 := fun hd ↦
    List.count_eq_zero.mpr fun hmem ↦ by have := hM_ge _ hmem; omega
  obtain ⟨hp11, ht111⟩ := countAdj_mid_ge4 hM_ne hM_ge (a := 1) (b := 1) (c := 1)
    (by omega) (by omega) (by omega) L R
  have hp12 := (countAdj_mid_ge4 hM_ne hM_ge (a := 1) (b := 2) (by omega) (by omega) le_rfl L R).1
  have hp21 := (countAdj_mid_ge4 hM_ne hM_ge (a := 2) (b := 1) (by omega) (by omega) le_rfl L R).1
  refine ⟨?_, ?_, ?_⟩
  · rw [weight_sensorFinset_one hpos, List.count_append, List.count_append, hcnt (by omega)]; omega
  · rw [weight_sensorFinset_two hpos, List.count_append, List.count_append, hcnt (by omega), hp11]
    omega
  · rw [weight_sensorFinset_three hpos, List.count_append, List.count_append, hcnt (by omega),
      hp12, hp21, ht111]; omega
/-- Weights `(2r, 2r - 2, 2r - 4)` at lags `1, 2, 3` of `linebarger4r3Spacings r k` (`3 ≤ r`). -/
theorem weight_linebarger4r3 {r : ℕ} (hr : 3 ≤ r) (k : ℤ) :
    weight (sensorFinset (linebarger4r3Spacings r k)) 1 = 2 * r ∧
      weight (sensorFinset (linebarger4r3Spacings r k)) 2 = 2 * r - 2 ∧
      weight (sensorFinset (linebarger4r3Spacings r k)) 3 = 2 * r - 4 := by
  set M := List.replicate (r + 1) (2 * (r : ℤ) + 2) ++
    List.replicate (2 * (r : ℤ) + k - 3).toNat (4 * (r : ℤ) + 3) ++
    List.replicate r (2 * (r : ℤ) + 1) ++ [(r : ℤ) + 1]
  have hM : ∀ x ∈ M, 4 ≤ x := fun x hx ↦ by
    simp only [M, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | rfl <;> omega
  have hD : linebarger4r3Spacings r k = List.replicate r 1 ++ M ++ List.replicate r 1 := by
    simp [linebarger4r3Spacings, M, List.append_assoc]
  have hpos : ∀ x ∈ linebarger4r3Spacings r k, 1 ≤ x := fun _ ↦ one_le_of_mem_linebarger4r3Spacings
  rw [hD] at hpos ⊢; obtain ⟨w1, w2, w3⟩ := weights_split_mid_4r3 hpos (by simp [M]) hM
  rw [w1, w2, w3]; simp [List.count_replicate]; omega
private theorem weights_cons_or_snoc_core {D : List ℤ} {r : ℕ} (hr : 3 ≤ r) (k : ℤ)
    (hpos : ∀ x ∈ D, 1 ≤ x) (hD : D = [] ++ [(r : ℤ) + 1] ++ linebarger4r3Spacings r (k - 1) ∨
      D = linebarger4r3Spacings r (k - 1) ++ [(r : ℤ) + 1] ++ []) :
    weight (sensorFinset D) 1 = 2 * r ∧ weight (sensorFinset D) 2 = 2 * r - 2 ∧
      weight (sensorFinset D) 3 = 2 * r - 4 := by
  obtain ⟨u1, u2, u3⟩ := weight_linebarger4r3 hr (k - 1)
  have hp : ∀ x ∈ linebarger4r3Spacings r (k - 1), 1 ≤ x :=
    fun _ ↦ one_le_of_mem_linebarger4r3Spacings
  rw [weight_sensorFinset_one hp] at u1; rw [weight_sensorFinset_two hp] at u2
  rw [weight_sensorFinset_three hp] at u3
  rcases hD with hD | hD <;> {
    rw [hD] at hpos ⊢
    obtain ⟨w1, w2, w3⟩ := weights_split_mid_4r3 hpos (by simp) (fun x hx ↦ by simp at hx; omega)
    rw [w1, w2, w3]; simp only [List.count_nil, countAdjPairs_nil, countAdjTriples_nil]; omega }
/-- Weights `(2r, 2r - 2, 2r - 4)` at lags `1, 2, 3` of `new4r3Type1Spacings r k` (`3 ≤ r`). -/
theorem weight_new4r3Type1 {r : ℕ} (hr : 3 ≤ r) (k : ℤ) :
    weight (sensorFinset (new4r3Type1Spacings r k)) 1 = 2 * r ∧
      weight (sensorFinset (new4r3Type1Spacings r k)) 2 = 2 * r - 2 ∧
      weight (sensorFinset (new4r3Type1Spacings r k)) 3 = 2 * r - 4 := by
  exact weights_cons_or_snoc_core hr k (fun _ ↦ one_le_of_mem_new4r3Type1Spacings)
    (Or.inl (by simp [new4r3Type1_eq_cons_core]))
/-- Weights `(2r, 2r - 2, 2r - 4)` at lags `1, 2, 3` of `new4r3Type2Spacings r k` (`3 ≤ r`). -/
theorem weight_new4r3Type2 {r : ℕ} (hr : 3 ≤ r) (k : ℤ) :
    weight (sensorFinset (new4r3Type2Spacings r k)) 1 = 2 * r ∧
      weight (sensorFinset (new4r3Type2Spacings r k)) 2 = 2 * r - 2 ∧
      weight (sensorFinset (new4r3Type2Spacings r k)) 3 = 2 * r - 4 := by
  exact weights_cons_or_snoc_core hr k (fun _ ↦ one_le_of_mem_new4r3Type2Spacings)
    (Or.inr (by simp [new4r3Type2_eq_core_append]))
private theorem eval_small_4r3 {D M' : List ℤ} (L : List ℤ) (m : ℤ) (R : List ℤ) (w : ℕ × ℕ × ℕ)
    (hpos : ∀ x ∈ D, 1 ≤ x) (hM : ∀ x ∈ m :: M', 4 ≤ x) (hD : D = L ++ (m :: M') ++ R)
    (hw : (L.count 1 + R.count 1, L.count 2 + R.count 2 + countAdjPairs 1 1 L + countAdjPairs 1 1 R,
      L.count 3 + R.count 3 + countAdjPairs 1 2 L + countAdjPairs 1 2 R +
        countAdjPairs 2 1 L + countAdjPairs 2 1 R + countAdjTriples 1 1 1 L +
        countAdjTriples 1 1 1 R) = w) :
    (weight (sensorFinset D) 1, weight (sensorFinset D) 2, weight (sensorFinset D) 3) = w := by
  rw [hD] at hpos ⊢; obtain ⟨u1, u2, u3⟩ := weights_split_mid_4r3 hpos (by simp) hM
  rw [u1, u2, u3, hw]
/-- Weights `(2, 2, 3)` at `r = 1` and `(4, 2, 2)` at `r = 2` for `new4r3Type{1,2}Spacings r k`. -/
theorem weight_new4r3_small (k : ℤ) :
    (weight (sensorFinset (new4r3Type1Spacings 1 k)) 1,
      weight (sensorFinset (new4r3Type1Spacings 1 k)) 2,
      weight (sensorFinset (new4r3Type1Spacings 1 k)) 3) = (2, 2, 3) ∧
    (weight (sensorFinset (new4r3Type2Spacings 1 k)) 1,
      weight (sensorFinset (new4r3Type2Spacings 1 k)) 2,
      weight (sensorFinset (new4r3Type2Spacings 1 k)) 3) = (2, 2, 3) ∧
    (weight (sensorFinset (new4r3Type1Spacings 2 k)) 1,
      weight (sensorFinset (new4r3Type1Spacings 2 k)) 2,
      weight (sensorFinset (new4r3Type1Spacings 2 k)) 3) = (4, 2, 2) ∧
    (weight (sensorFinset (new4r3Type2Spacings 2 k)) 1,
      weight (sensorFinset (new4r3Type2Spacings 2 k)) 2,
      weight (sensorFinset (new4r3Type2Spacings 2 k)) 3) = (4, 2, 2) := by
  have hm1 : ∀ x ∈ (4 : ℤ) :: (4 :: List.replicate (2 * (1 : ℤ) + k - 4).toNat 7), 4 ≤ x := by
    intro x hx; simp only [List.mem_cons, List.mem_replicate] at hx; omega
  have hm2 : ∀ x ∈ (6 : ℤ) :: (List.replicate 2 6 ++
      List.replicate (2 * (2 : ℤ) + k - 4).toNat 11 ++ List.replicate 2 5), 4 ≤ x := by
    intro x hx; simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx; omega
  exact ⟨eval_small_4r3 [2, 1] 4 [3, 2, 1] (2, 2, 3) (fun _ ↦ one_le_of_mem_new4r3Type1Spacings)
      hm1 (by simp [new4r3Type1Spacings, List.append_assoc]) (by simp),
    eval_small_4r3 [1] 4 [3, 2, 1, 2] (2, 2, 3) (fun _ ↦ one_le_of_mem_new4r3Type2Spacings)
      hm1 (by simp [new4r3Type2Spacings, List.append_assoc]) (by simp),
    eval_small_4r3 [3, 1, 1] 6 [3, 1, 1] (4, 2, 2) (fun _ ↦ one_le_of_mem_new4r3Type1Spacings)
      hm2 (by simp [new4r3Type1Spacings, List.replicate_succ, List.append_assoc]) (by simp),
    eval_small_4r3 [1, 1] 6 [3, 1, 1, 3] (4, 2, 2) (fun _ ↦ one_le_of_mem_new4r3Type2Spacings)
      hm2 (by simp [new4r3Type2Spacings, List.replicate_succ, List.append_assoc]) (by simp)⟩

end Papers.arxiv_2208_05263
