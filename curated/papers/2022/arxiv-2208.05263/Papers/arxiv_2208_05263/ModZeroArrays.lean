module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shidong Zhang, Zhengchun Zhou, Guolong Cui,
   Xiaohu Tang, Pingzhi Fan, "Enhanced Low-Redundancy Restricted Array for Direction of Arrival
   Estimation", arXiv:2208.05263 (v1), https://arxiv.org/abs/2208.05263. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2208_05263.Weights
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# New `(4r)`-Type Restricted Arrays, uDOFs, Redundancy Ratio, and Weights
Formalizes Section III-A, Table II (rows 8–10), and Appendix A of Shidong Zhang et al., "Enhanced
Low-Redundancy Restricted Array for Direction of Arrival Estimation" (`arXiv:2208.05263v1`).
## Main declarations
- `new4rType1Spacings`–`new4rType3Spacings`, `new4rType1Pattern`–`new4rType3Pattern`,
  `new4rType1Positions`–`new4rType3Positions`: spacing patterns and closed-form position sets.
- `isHoleFree_new4rType1`–`isHoleFree_new4rType3`, `lagBlock4r`, `example1_lagBlock_subsets`:
  hole-free difference co-arrays and positive lag-block covering.
- `uDOF_new4rType1`–`uDOF_new4rType3`, `redundancyRatio_new4rType1_lt`, `weight_new4rType1`–`3`,
  `tendsto_redundancyRatio_new4rType1`, `new4rType1_low_redundancy_unit_weight_one`.
## Source correspondence
- Table II (`\label{new repre}`, rows 8–10) & Section III-A, Eqs. (11)–(16)
  (`\label{spacing-rep01}`..`\label{spacing-rep03}`,
  `\label{position-rep01}`..`\label{position-rep03}`): `new4rType1Spacings`–`new4rType3Spacings`,
  `new4rType1Positions`–`new4rType3Positions`, `sensorFinset_new4rType1`–`sensorFinset_new4rType3`.
- Lemma 1 & Appendix A (`\label{appendix A}`, Example 1):
  `isHoleFree_new4rType1`–`isHoleFree_new4rType3`, `lagBlock4r`, `example1_lagBlock_subsets`.
- Theorem 1 (`\label{thm-DOF}`, Eq. (17); proof displays Eqs. (18)–(19)):
  `uDOF_new4rType1`–`uDOF_new4rType3`, `redundancyRatio_new4rType1_lt`,
  `tendsto_redundancyRatio_new4rType1`–`tendsto_redundancyRatio_new4rType3`.
- Theorem 2 (`\label{mutual}`, Eqs. (20)–(22); proof displays Eqs. (23)–(24)):
  `weight_new4rType1`–`weight_new4rType3`.
## Formalization Notes
- `arXiv:2208.05263v1`, Eq. (16) (`\label{position-rep03}`, line 651): `2r - 2, 2r - 1` precedes
  `4r - 2` rather than `2r - 1, 2r` (`two_mul_not_mem_new4rType3Positions`).
- `arXiv:2208.05263v1`, Appendix A, Example 1 (line 1803):
  `T_8 \cup T_8 \cup T_{10}` repeats `T_8` in place of `T_9` (`fifty_not_mem_example1_block4_typo`).
-/
public section
namespace Papers.arxiv_2208_05263
/-! ### Section III-A (Eqs. (11), (13), (15); Table II rows 8–10): Spacings, Counts, Apertures -/
/-- Inter-sensor spacing list `\mathbb{D}_{New}^{0,1}` of the `(4r)`-Type 1 array. -/
def new4rType1Spacings (r : ℕ) (k : ℤ) : List ℤ :=
  [(1 : ℤ)] ++ List.replicate (r - 2) 2 ++ [3] ++ List.replicate r (2 * (r : ℤ) - 1) ++
    List.replicate (2 * ↑r + k - 1).toNat (4 * (r : ℤ)) ++
    List.replicate (r - 1) (2 * (r : ℤ) + 1) ++ [2, 2 * (r : ℤ) - 1] ++ List.replicate (r - 1) 2
theorem new4rType1Spacings_def (r : ℕ) (k : ℤ) : new4rType1Spacings r k =
    [(1 : ℤ)] ++ List.replicate (r - 2) 2 ++ [3] ++ List.replicate r (2 * (r : ℤ) - 1) ++
      List.replicate (2 * ↑r + k - 1).toNat (4 * (r : ℤ)) ++
      List.replicate (r - 1) (2 * (r : ℤ) + 1) ++ [2, 2 * (r : ℤ) - 1] ++
      List.replicate (r - 1) 2 := by rfl
/-- Inter-sensor spacing list `\mathbb{D}_{New}^{0,2}` of the `(4r)`-Type 2 array. -/
def new4rType2Spacings (r : ℕ) (k : ℤ) : List ℤ :=
  [(1 : ℤ)] ++ List.replicate (r - 1) 2 ++ [1] ++ List.replicate r (2 * (r : ℤ) - 1) ++
    List.replicate (2 * ↑r + k - 1).toNat (4 * (r : ℤ)) ++
    List.replicate r (2 * (r : ℤ) + 1) ++ List.replicate (r - 1) 2
theorem new4rType2Spacings_def (r : ℕ) (k : ℤ) : new4rType2Spacings r k =
    [(1 : ℤ)] ++ List.replicate (r - 1) 2 ++ [1] ++ List.replicate r (2 * (r : ℤ) - 1) ++
      List.replicate (2 * ↑r + k - 1).toNat (4 * (r : ℤ)) ++
      List.replicate r (2 * (r : ℤ) + 1) ++ List.replicate (r - 1) 2 := by rfl
/-- Inter-sensor spacing list `\mathbb{D}_{New}^{0,3}` of the `(4r)`-Type 3 array. -/
def new4rType3Spacings (r : ℕ) (k : ℤ) : List ℤ :=
  List.replicate (r - 1) (2 : ℤ) ++ [1] ++ List.replicate r (2 * (r : ℤ) - 1) ++
    List.replicate (2 * ↑r + k - 1).toNat (4 * (r : ℤ)) ++
    List.replicate r (2 * (r : ℤ) + 1) ++ List.replicate (r - 1) 2 ++ [1]
theorem new4rType3Spacings_def (r : ℕ) (k : ℤ) : new4rType3Spacings r k =
    List.replicate (r - 1) (2 : ℤ) ++ [1] ++ List.replicate r (2 * (r : ℤ) - 1) ++
      List.replicate (2 * ↑r + k - 1).toNat (4 * (r : ℤ)) ++
      List.replicate r (2 * (r : ℤ) + 1) ++ List.replicate (r - 1) 2 ++ [1] := by rfl
/-- Structured `SpacingPattern` realization of the `(4r)`-Type 1 array with base `4r`. -/
def new4rType1Pattern (r : ℕ) (k : ℤ) : SpacingPattern :=
  ⟨[(1 : ℤ)] ++ List.replicate (r - 2) 2 ++ [3] ++ List.replicate r (2 * (r : ℤ) - 1), 4 * ↑r,
    (2 * ↑r + k - 1).toNat,
    List.replicate (r - 1) (2 * (r : ℤ) + 1) ++ [2, 2 * (r : ℤ) - 1] ++ List.replicate (r - 1) 2⟩
theorem new4rType1Pattern_def (r : ℕ) (k : ℤ) : new4rType1Pattern r k =
    ⟨[(1 : ℤ)] ++ List.replicate (r - 2) 2 ++ [3] ++ List.replicate r (2 * (r : ℤ) - 1), 4 * ↑r,
      (2 * ↑r + k - 1).toNat, List.replicate (r - 1) (2 * (r : ℤ) + 1) ++ [2, 2 * (r : ℤ) - 1] ++
        List.replicate (r - 1) 2⟩ := by rfl
/-- Structured `SpacingPattern` realization of the `(4r)`-Type 2 array with base `4r`. -/
def new4rType2Pattern (r : ℕ) (k : ℤ) : SpacingPattern :=
  ⟨[(1 : ℤ)] ++ List.replicate (r - 1) 2 ++ [1] ++ List.replicate r (2 * (r : ℤ) - 1), 4 * ↑r,
    (2 * ↑r + k - 1).toNat, List.replicate r (2 * (r : ℤ) + 1) ++ List.replicate (r - 1) 2⟩
theorem new4rType2Pattern_def (r : ℕ) (k : ℤ) : new4rType2Pattern r k =
    ⟨[(1 : ℤ)] ++ List.replicate (r - 1) 2 ++ [1] ++ List.replicate r (2 * (r : ℤ) - 1), 4 * ↑r,
      (2 * ↑r + k - 1).toNat, List.replicate r (2 * (r : ℤ) + 1) ++ List.replicate (r - 1) 2⟩ :=
  by rfl
/-- Structured `SpacingPattern` realization of the `(4r)`-Type 3 array with base `4r`. -/
def new4rType3Pattern (r : ℕ) (k : ℤ) : SpacingPattern :=
  ⟨List.replicate (r - 1) (2 : ℤ) ++ [1] ++ List.replicate r (2 * (r : ℤ) - 1), 4 * ↑r,
    (2 * ↑r + k - 1).toNat, List.replicate r (2 * (r : ℤ) + 1) ++ List.replicate (r - 1) 2 ++ [1]⟩
theorem new4rType3Pattern_def (r : ℕ) (k : ℤ) : new4rType3Pattern r k =
    ⟨List.replicate (r - 1) (2 : ℤ) ++ [1] ++ List.replicate r (2 * (r : ℤ) - 1), 4 * ↑r,
      (2 * ↑r + k - 1).toNat,
      List.replicate r (2 * (r : ℤ) + 1) ++ List.replicate (r - 1) 2 ++ [1]⟩ := by rfl
@[simp, grind =] theorem base_new4rType1Pattern (r : ℕ) (k : ℤ) :
    (new4rType1Pattern r k).base = 4 * (r : ℤ) := by rfl
@[simp, grind =] theorem base_new4rType2Pattern (r : ℕ) (k : ℤ) :
    (new4rType2Pattern r k).base = 4 * (r : ℤ) := by rfl
@[simp, grind =] theorem base_new4rType3Pattern (r : ℕ) (k : ℤ) :
    (new4rType3Pattern r k).base = 4 * (r : ℤ) := by rfl
@[simp, grind =] theorem toSpacings_new4rType1Pattern (r : ℕ) (k : ℤ) :
    (new4rType1Pattern r k).toSpacings = new4rType1Spacings r k := by
  simp [SpacingPattern.toSpacings_def, new4rType1Pattern, new4rType1Spacings, List.append_assoc]
@[simp, grind =] theorem toSpacings_new4rType2Pattern (r : ℕ) (k : ℤ) :
    (new4rType2Pattern r k).toSpacings = new4rType2Spacings r k := by
  simp [SpacingPattern.toSpacings_def, new4rType2Pattern, new4rType2Spacings, List.append_assoc]
@[simp, grind =] theorem toSpacings_new4rType3Pattern (r : ℕ) (k : ℤ) :
    (new4rType3Pattern r k).toSpacings = new4rType3Spacings r k := by
  simp [SpacingPattern.toSpacings_def, new4rType3Pattern, new4rType3Spacings, List.append_assoc]
/-- For `3 ≤ r` and any `k : ℤ`, `new4rType1Pattern r k` is a balanced base pattern. -/
theorem isBalancedBasePattern_new4rType1 {r : ℕ} (hr : 3 ≤ r) (k : ℤ) :
    (new4rType1Pattern r k).IsBalancedBasePattern := by
  rw [SpacingPattern.isBalancedBasePattern_iff]; simp [new4rType1Pattern]; omega
/-- For `3 ≤ r` and any `k : ℤ`, `new4rType2Pattern r k` is a balanced base pattern. -/
theorem isBalancedBasePattern_new4rType2 {r : ℕ} (hr : 3 ≤ r) (k : ℤ) :
    (new4rType2Pattern r k).IsBalancedBasePattern := by
  rw [SpacingPattern.isBalancedBasePattern_iff]; simp [new4rType2Pattern]; omega
/-- For `3 ≤ r` and any `k : ℤ`, `new4rType3Pattern r k` is a balanced base pattern. -/
theorem isBalancedBasePattern_new4rType3 {r : ℕ} (hr : 3 ≤ r) (k : ℤ) :
    (new4rType3Pattern r k).IsBalancedBasePattern := by
  rw [SpacingPattern.isBalancedBasePattern_iff]; simp [new4rType3Pattern]; omega
private theorem cast_nat_int {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    ((2 * ↑r + k - 1).toNat : ℤ) = 2 * ↑r + k - 1 ∧ ((2 * ↑r + k - 2).toNat : ℤ) = 2 * ↑r + k - 2 ∧
    ((r - 1 : ℕ) : ℤ) = ↑r - 1 ∧ ((r - 2 : ℕ) : ℤ) = ↑r - 2 :=
  ⟨Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), by omega, by omega⟩
private def core0Spacings (r : ℕ) (k : ℤ) : List ℤ :=
  List.replicate (r - 1) (2 : ℤ) ++ [1] ++ List.replicate r (2 * (r : ℤ) - 1) ++
    List.replicate (2 * ↑r + k - 1).toNat (4 * (r : ℤ)) ++
    List.replicate r (2 * (r : ℤ) + 1) ++ List.replicate (r - 1) 2
private theorem new4rType2_eq_cons (r : ℕ) (k : ℤ) :
    new4rType2Spacings r k = 1 :: core0Spacings r k := by simp [new4rType2Spacings, core0Spacings]
private theorem new4rType3_eq_append (r : ℕ) (k : ℤ) :
    new4rType3Spacings r k = core0Spacings r k ++ [1] := rfl
private theorem one_le_core0 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) {x : ℤ} (hx : x ∈ core0Spacings r k) :
    1 ≤ x := by
  simp only [core0Spacings, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
  rcases hx with (((((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> omega
/-- Every spacing in `new4rType1Spacings r k` is at least `1` when `3 ≤ r`. -/
theorem one_le_of_mem_new4rType1Spacings {r : ℕ} {k : ℤ} (hr : 3 ≤ r) {x : ℤ}
    (hx : x ∈ new4rType1Spacings r k) : 1 ≤ x := by
  simp only [new4rType1Spacings, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc] at hx
  rcases hx with rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | ⟨_, rfl⟩ <;>
    omega
/-- Every spacing in `new4rType2Spacings r k` is at least `1` when `3 ≤ r`. -/
theorem one_le_of_mem_new4rType2Spacings {r : ℕ} {k : ℤ} (hr : 3 ≤ r) {x : ℤ}
    (hx : x ∈ new4rType2Spacings r k) : 1 ≤ x :=
  (List.mem_cons.mp (new4rType2_eq_cons r k ▸ hx)).elim (by omega) (one_le_core0 hr)
/-- Every spacing in `new4rType3Spacings r k` is at least `1` when `3 ≤ r`. -/
theorem one_le_of_mem_new4rType3Spacings {r : ℕ} {k : ℤ} (hr : 3 ≤ r) {x : ℤ}
    (hx : x ∈ new4rType3Spacings r k) : 1 ≤ x :=
  (List.mem_append.mp (new4rType3_eq_append r k ▸ hx)).elim (one_le_core0 hr)
    fun h ↦ by simp at h; omega
/-- For `3 ≤ r` and `-2 ≤ k`, `sensorFinset (new4rType1Spacings r k)` has `6r + k` sensors. -/
theorem card_sensorFinset_new4rType1 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    ((sensorFinset (new4rType1Spacings r k)).card : ℤ) = 6 * ↑r + k := by
  rw [card_sensorFinset_of_one_le fun _ ↦ one_le_of_mem_new4rType1Spacings hr]
  simp [new4rType1Spacings]; omega
/-- For `3 ≤ r` and `-2 ≤ k`, `sensorFinset (new4rType2Spacings r k)` has `6r + k` sensors. -/
theorem card_sensorFinset_new4rType2 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    ((sensorFinset (new4rType2Spacings r k)).card : ℤ) = 6 * ↑r + k := by
  rw [card_sensorFinset_of_one_le fun _ ↦ one_le_of_mem_new4rType2Spacings hr]
  simp [new4rType2Spacings]; omega
/-- For `3 ≤ r` and `-2 ≤ k`, `sensorFinset (new4rType3Spacings r k)` has `6r + k` sensors. -/
theorem card_sensorFinset_new4rType3 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    ((sensorFinset (new4rType3Spacings r k)).card : ℤ) = 6 * ↑r + k := by
  rw [card_sensorFinset_of_one_le fun _ ↦ one_le_of_mem_new4rType3Spacings hr]
  simp [new4rType3Spacings]; omega
private theorem aperture_core0 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    aperture (core0Spacings r k) = 12 * ↑r ^ 2 + 4 * ↑r * k - 3 := by
  obtain ⟨hm, _, hr1, _⟩ := cast_nat_int hr hk; simp only [core0Spacings, aperture_append,
    aperture_replicate, aperture_cons, aperture_nil, hm, hr1]; ring
/-- For `3 ≤ r` and `-2 ≤ k`, `new4rType1Spacings r k` has aperture `12r^2 + 4rk - 2`. -/
theorem aperture_new4rType1 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    aperture (new4rType1Spacings r k) = 12 * ↑r ^ 2 + 4 * ↑r * k - 2 := by
  obtain ⟨hm, _, hr1, hr2⟩ := cast_nat_int hr hk; simp only [new4rType1Spacings, aperture_append,
    aperture_replicate, aperture_cons, aperture_nil, hm, hr1, hr2]; ring
/-- For `3 ≤ r` and `-2 ≤ k`, `new4rType2Spacings r k` has aperture `12r^2 + 4rk - 2`. -/
theorem aperture_new4rType2 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    aperture (new4rType2Spacings r k) = 12 * ↑r ^ 2 + 4 * ↑r * k - 2 := by
  rw [new4rType2_eq_cons, aperture_cons, aperture_core0 hr hk]; ring
/-- For `3 ≤ r` and `-2 ≤ k`, `new4rType3Spacings r k` has aperture `12r^2 + 4rk - 2`. -/
theorem aperture_new4rType3 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    aperture (new4rType3Spacings r k) = 12 * ↑r ^ 2 + 4 * ↑r * k - 2 := by
  rw [new4rType3_eq_append, aperture_append, aperture_cons, aperture_nil, aperture_core0 hr hk]
  ring
/-! ### Closed-Form Sensor Position Representations (Eqs. (12), (14), and Repaired Eq. (16)) -/
private theorem union_arithProg_eq {S : Finset ℤ} {a d : ℤ} {m m' : ℕ} (hm : m = m' + 1)
    (ha : a ∈ S) : S ∪ arithProg a d m = S ∪ arithProg (a + d) d m' := by
  subst hm; rw [← scanl_add_replicate_toFinset, List.replicate_succ, scanl_add_cons_toFinset,
    scanl_add_replicate_toFinset, Finset.union_insert,
    Finset.insert_eq_of_mem (Finset.mem_union_left _ ha)]
private theorem join_arithProg {S : Finset ℤ} {a₁ d₁ a₂ d₂ : ℤ} {m₁ m₂ m₂' : ℕ} (hm : m₂ = m₂' + 1)
    (hjoin : a₁ + d₁ * (m₁ : ℤ) = a₂) : S ∪ arithProg a₁ d₁ m₁ ∪ arithProg a₂ d₂ m₂ =
      S ∪ arithProg a₁ d₁ m₁ ∪ arithProg (a₂ + d₂) d₂ m₂' :=
  union_arithProg_eq hm (Finset.mem_union_right _ (hjoin ▸ end_mem_arithProg a₁ d₁ m₁))
private theorem union_insert_of_mem {S T : Finset ℤ} {a : ℤ} (ha : a ∈ S) :
    S ∪ insert a T = S ∪ T := by
  rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ ha)]
private theorem union_pair_union_of_mem {S T : Finset ℤ} {a b : ℤ} (ha : a ∈ S) (hb : b ∈ T) :
    S ∪ {a, b} ∪ T = S ∪ T := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind
/-- Closed-form sensor location set `\mathbb{S}_{New}^{0,1}` of the `(4r)`-Type 1 array. -/
def new4rType1Positions (r : ℕ) (k : ℤ) : Finset ℤ := {0} ∪ arithProg 1 2 (r - 2) ∪
  arithProg (2 * ↑r) (2 * ↑r - 1) r ∪
  arithProg (2 * ↑r ^ 2 + 5 * ↑r) (4 * ↑r) (2 * ↑r + k - 2).toNat ∪
  arithProg (10 * ↑r ^ 2 + (4 * k - 1) * ↑r + 1) (2 * ↑r + 1) (r - 2) ∪
  {12 * ↑r ^ 2 + (4 * k - 4) * ↑r + 1, 12 * ↑r ^ 2 + (4 * k - 2) * ↑r} ∪
  arithProg (12 * ↑r ^ 2 + (4 * k - 2) * ↑r + 2) 2 (r - 2)
theorem new4rType1Positions_def (r : ℕ) (k : ℤ) : new4rType1Positions r k = {0} ∪
    arithProg 1 2 (r - 2) ∪ arithProg (2 * ↑r) (2 * ↑r - 1) r ∪
    arithProg (2 * ↑r ^ 2 + 5 * ↑r) (4 * ↑r) (2 * ↑r + k - 2).toNat ∪
    arithProg (10 * ↑r ^ 2 + (4 * k - 1) * ↑r + 1) (2 * ↑r + 1) (r - 2) ∪
    {12 * ↑r ^ 2 + (4 * k - 4) * ↑r + 1, 12 * ↑r ^ 2 + (4 * k - 2) * ↑r} ∪
    arithProg (12 * ↑r ^ 2 + (4 * k - 2) * ↑r + 2) 2 (r - 2) := by rfl
/-- Closed-form sensor location set `\mathbb{S}_{New}^{0,2}` of the `(4r)`-Type 2 array. -/
def new4rType2Positions (r : ℕ) (k : ℤ) : Finset ℤ := {0} ∪ arithProg 1 2 (r - 1) ∪
  arithProg (2 * ↑r) (2 * ↑r - 1) r ∪
  arithProg (2 * ↑r ^ 2 + 5 * ↑r) (4 * ↑r) (2 * ↑r + k - 2).toNat ∪
  arithProg (10 * ↑r ^ 2 + (4 * k - 1) * ↑r + 1) (2 * ↑r + 1) (r - 1) ∪
  arithProg (12 * ↑r ^ 2 + (4 * k - 2) * ↑r + 2) 2 (r - 2)
theorem new4rType2Positions_def (r : ℕ) (k : ℤ) : new4rType2Positions r k = {0} ∪
    arithProg 1 2 (r - 1) ∪ arithProg (2 * ↑r) (2 * ↑r - 1) r ∪
    arithProg (2 * ↑r ^ 2 + 5 * ↑r) (4 * ↑r) (2 * ↑r + k - 2).toNat ∪
    arithProg (10 * ↑r ^ 2 + (4 * k - 1) * ↑r + 1) (2 * ↑r + 1) (r - 1) ∪
    arithProg (12 * ↑r ^ 2 + (4 * k - 2) * ↑r + 2) 2 (r - 2) := by rfl
/-- Closed-form sensor location set `\mathbb{S}_{New}^{0,3}` of the `(4r)`-Type 3 array. -/
def new4rType3Positions (r : ℕ) (k : ℤ) : Finset ℤ := arithProg 0 2 (r - 1) ∪
  arithProg (2 * ↑r - 1) (2 * ↑r - 1) r ∪
  arithProg (2 * ↑r ^ 2 + 5 * ↑r - 1) (4 * ↑r) (2 * ↑r + k - 2).toNat ∪
  arithProg (10 * ↑r ^ 2 + (4 * k - 1) * ↑r) (2 * ↑r + 1) (r - 1) ∪
  arithProg (12 * ↑r ^ 2 + (4 * k - 2) * ↑r + 1) 2 (r - 2) ∪ {12 * ↑r ^ 2 + 4 * k * ↑r - 2}
theorem new4rType3Positions_def (r : ℕ) (k : ℤ) : new4rType3Positions r k = arithProg 0 2 (r - 1) ∪
    arithProg (2 * ↑r - 1) (2 * ↑r - 1) r ∪
    arithProg (2 * ↑r ^ 2 + 5 * ↑r - 1) (4 * ↑r) (2 * ↑r + k - 2).toNat ∪
    arithProg (10 * ↑r ^ 2 + (4 * k - 1) * ↑r) (2 * ↑r + 1) (r - 1) ∪
    arithProg (12 * ↑r ^ 2 + (4 * k - 2) * ↑r + 1) 2 (r - 2) ∪
    {12 * ↑r ^ 2 + 4 * k * ↑r - 2} := by rfl
private theorem scanl_core0_toFinset {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) (s : ℤ) :
    (List.scanl (· + ·) s (core0Spacings r k)).toFinset =
      arithProg s 2 (r - 1) ∪ arithProg (s + 2 * ↑r - 1) (2 * ↑r - 1) r ∪
        arithProg (s + 2 * ↑r ^ 2 + ↑r - 1) (4 * ↑r) (2 * ↑r + k - 1).toNat ∪
        arithProg (s + 10 * ↑r ^ 2 + (4 * k - 3) * ↑r - 1) (2 * ↑r + 1) r ∪
        arithProg (s + 12 * ↑r ^ 2 + (4 * k - 2) * ↑r - 1) 2 (r - 1) := by
  obtain ⟨hm, _, hr1, _⟩ := cast_nat_int hr hk; simp only [core0Spacings, scanl_add_append_toFinset,
    scanl_add_replicate_toFinset, scanl_add_singleton_toFinset, List.sum_append, List.sum_replicate,
    List.sum_singleton, nsmul_eq_mul, ← add_assoc, hm, hr1]
  rw [union_pair_union_of_mem (by rw [← hr1, mul_comm]; exact end_mem_arithProg s 2 (r - 1))
    (start_mem_arithProg _ _ _)]; ring_nf
private theorem scanl_core0_joined {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) (s : ℤ) :
    (List.scanl (· + ·) s (core0Spacings r k)).toFinset =
      arithProg s 2 (r - 1) ∪ arithProg (s + 2 * ↑r - 1) (2 * ↑r - 1) r ∪
        arithProg (s + 2 * ↑r ^ 2 + 5 * ↑r - 1) (4 * ↑r) (2 * ↑r + k - 2).toNat ∪
        arithProg (s + 10 * ↑r ^ 2 + (4 * k - 1) * ↑r) (2 * ↑r + 1) (r - 1) ∪
        arithProg (s + 12 * ↑r ^ 2 + (4 * k - 2) * ↑r + 1) 2 (r - 2) := by
  obtain ⟨_, hm2, hr1, _⟩ := cast_nat_int hr hk; rw [scanl_core0_toFinset hr hk s,
    join_arithProg (d₂ := 4 * ↑r) (m₂' := (2 * ↑r + k - 2).toNat) (by omega) (by ring),
    join_arithProg (d₂ := 2 * ↑r + 1) (m₂' := r - 1) (by omega) (by rw [hm2]; ring),
    join_arithProg (a₂ := s + 12 * ↑r ^ 2 + (4 * k - 2) * ↑r - 1) (m₂' := r - 2) (by omega)
      (by rw [hr1]; ring)]; ring_nf
/-- For `3 ≤ r` and `-2 ≤ k`, `sensorFinset (new4rType1Spacings r k) = new4rType1Positions r k`. -/
theorem sensorFinset_new4rType1 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    sensorFinset (new4rType1Spacings r k) = new4rType1Positions r k := by
  obtain ⟨hm, hm2, hr1, hr2⟩ := cast_nat_int hr hk; rw [sensorFinset_def, positionsOfSpacings_def]
  simp only [new4rType1Spacings, scanl_add_append_toFinset, scanl_add_replicate_toFinset,
    scanl_add_cons_toFinset, List.scanl_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, nsmul_eq_mul, zero_add,
    add_zero, ← add_assoc, hm, hr1, hr2]
  have h1 : ({0, 1} : Finset ℤ) ∪ arithProg 1 2 (r - 2) = {0} ∪ arithProg 1 2 (r - 2) := by
    have := start_mem_arithProg 1 2 (r - 2); ext x; simp
  rw [h1, union_pair_union_of_mem (Finset.mem_union_right _
      (by rw [← hr2, mul_comm]; exact end_mem_arithProg 1 2 (r - 2))) (start_mem_arithProg _ _ _),
    join_arithProg (d₂ := 4 * ↑r) (m₂' := (2 * ↑r + k - 2).toNat) (by omega) (by ring),
    join_arithProg (d₂ := 2 * ↑r + 1) (m₂' := r - 2) (by omega) (by rw [hm2]; ring),
    union_insert_of_mem (Finset.mem_union_right _
      (by convert end_mem_arithProg _ (2 * ↑r + 1) (r - 2) using 1; rw [hr2]; ring)),
    union_arithProg_eq (a := _ + (2 * ↑r - 1)) (m' := r - 2) (by omega)
      (Finset.mem_union_right _ (by simp))]; simp only [new4rType1Positions]; ring_nf
/-- For `3 ≤ r` and `-2 ≤ k`, `sensorFinset (new4rType2Spacings r k) = new4rType2Positions r k`. -/
theorem sensorFinset_new4rType2 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    sensorFinset (new4rType2Spacings r k) = new4rType2Positions r k := by
  rw [sensorFinset_def, positionsOfSpacings_def, new4rType2_eq_cons, scanl_add_cons_toFinset,
    zero_add, scanl_core0_joined hr hk 1, ← Finset.singleton_union]
  simp only [← Finset.union_assoc, new4rType2Positions]; ring_nf
/-- For `3 ≤ r` and `-2 ≤ k`, `sensorFinset (new4rType3Spacings r k) = new4rType3Positions r k`. -/
theorem sensorFinset_new4rType3 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    sensorFinset (new4rType3Spacings r k) = new4rType3Positions r k := by
  obtain ⟨_, _, _, hr2⟩ := cast_nat_int hr hk; rw [sensorFinset_def, positionsOfSpacings_def,
    new4rType3_eq_append, scanl_add_append_toFinset, zero_add, ← aperture_def, aperture_core0 hr hk,
    scanl_add_singleton_toFinset, scanl_core0_joined hr hk 0, union_insert_of_mem
      (Finset.mem_union_right _ (by convert end_mem_arithProg _ 2 (r - 2) using 1; rw [hr2]; ring))]
  simp only [new4rType3Positions]; ring_nf
/-- For `3 ≤ r` and `-2 ≤ k`, `2r` is absent from `sensorFinset (new4rType3Spacings r k)`. -/
theorem two_mul_not_mem_new4rType3Positions {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    (2 * (r : ℤ)) ∉ sensorFinset (new4rType3Spacings r k) := by
  obtain ⟨_, hm2, hr1, hr2⟩ := cast_nat_int hr hk; rw [sensorFinset_new4rType3 hr hk]
  simp only [new4rType3Positions, Finset.mem_union, Finset.mem_singleton, mem_arithProg_int_iff,
    hm2, hr1, hr2]
  rintro (((((⟨i, _, _, h⟩ | ⟨i, hi1, _, h⟩) | ⟨i, _, _, h⟩) | ⟨i, _, _, h⟩) | ⟨i, _, _, h⟩) | h)
  exacts [by omega, by rcases eq_or_lt_of_le hi1 with rfl | _ <;> nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith]
/-! ### Appendix A Lag-Block Partition and Lemma 1 -/
/-- Consecutive positive lag block `\mathbb{F}_i` of step `4r` for `(4r)`-Type arrays. -/
def lagBlock4r (r : ℕ) (k i : ℤ) : Finset ℤ :=
  if i = 3 * ↑r + k - 1 then Finset.Icc (4 * ↑r * i + 1) (4 * ↑r * (i + 1) - 2)
  else Finset.Icc (4 * ↑r * i + 1) (4 * ↑r * (i + 1))
theorem lagBlock4r_def (r : ℕ) (k i : ℤ) : lagBlock4r r k i = if i = 3 * ↑r + k - 1 then
    Finset.Icc (4 * ↑r * i + 1) (4 * ↑r * (i + 1) - 2) else
    Finset.Icc (4 * ↑r * i + 1) (4 * ↑r * (i + 1)) := by rfl
/-- For `3 ≤ r` and any `k : ℤ`, the blocks `lagBlock4r r k i` (`0 ≤ i ≤ 3r+k-1`) cover `[1, L]`. -/
theorem biUnion_lagBlock4r {r : ℕ} (hr : 3 ≤ r) (k : ℤ) :
    (Finset.Icc 0 (3 * ↑r + k - 1)).biUnion (lagBlock4r r k) =
      Finset.Icc 1 (12 * ↑r ^ 2 + 4 * ↑r * k - 2) := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_Icc, lagBlock4r]; constructor
  · rintro ⟨i, ⟨hi0, hi1⟩, hx⟩; split_ifs at hx with htop <;> rw [Finset.mem_Icc] at hx
    exacts [⟨by nlinarith, by nlinarith⟩,
      ⟨by nlinarith, by have := lt_of_le_of_ne hi1 htop; nlinarith⟩]
  · rintro ⟨hx1, hx2⟩; set c : ℤ := 4 * ↑r; set i : ℤ := (x - 1) / c
    have hdiv := Int.mul_ediv_add_emod (x - 1) c
    have hmod : 0 ≤ (x - 1) % c ∧ (x - 1) % c < c :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    refine ⟨i, ⟨Int.ediv_nonneg (by omega) (by omega), by nlinarith⟩, ?_⟩
    split_ifs <;> rw [Finset.mem_Icc] <;> exact ⟨by nlinarith, by nlinarith⟩
private theorem sub_mem_co {S : Finset ℤ} {u v d : ℤ} (hu : u ∈ S) (hv : v ∈ S) (h : u - v = d) :
    d ∈ diffCoarray S := h ▸ sub_mem_diffCoarray hu hv
private theorem mem_2R {D : Finset ℤ} {R s w s' w' x : ℤ} (hx : x ∈ D) (hs : s = s') (hw : w = w')
    (h : 2 * R * s' + w' = x) : 2 * R * s + w ∈ D := by rwa [hs, hw, h]
private theorem sub_mem_2R {S : Finset ℤ} {R s w s' w' u v : ℤ} (hu : u ∈ S) (hv : v ∈ S)
    (hs : s = s') (hw : w = w') (h : u - v = 2 * R * s' + w') :
    2 * R * s + w ∈ diffCoarray S := mem_2R (sub_mem_diffCoarray hu hv) hs hw h.symm
private def sharedGridBlocks (S : Finset ℤ) (R M H₀ : ℤ) : Prop :=
  (∀ i : ℤ, 0 ≤ i → i ≤ R → H₀ - (2 * R - 1) * i ∈ S) ∧
  (∀ q : ℤ, 0 ≤ q → q ≤ M → H₀ + 4 * R * q ∈ S) ∧
  (∀ j : ℤ, 0 ≤ j → j ≤ R → (H₀ + 4 * R * M) + (2 * R + 1) * j ∈ S) ∧
  (∀ f : ℤ, 0 ≤ f → f ≤ R - 1 → (H₀ + 4 * R * M) + (2 * R ^ 2 + R) + 2 * f ∈ S)
private def auxEdgeDiffs (D : Finset ℤ) (R M : ℤ) : Prop :=
  (∀ a t : ℤ, 0 ≤ a → a ≤ R → 0 ≤ t → t ≤ R - 1 → (2 * R - 1) * (a + 1) - 2 * t ∈ D) ∧
  (∀ q t : ℤ, 0 ≤ q → q ≤ M → 0 ≤ t → t ≤ R - 1 → 4 * R * q + (2 * R ^ 2 + R - 1 - 2 * t) ∈ D) ∧
  (∀ j t : ℤ, 0 ≤ j → j ≤ R → 0 ≤ t → t ≤ R - 1 →
    4 * R * M + (2 * R ^ 2 + R - 1) + (2 * R + 1) * j - 2 * t ∈ D) ∧
  (∀ f : ℤ, 1 ≤ f → f ≤ R - 1 → 4 * R * M + 2 * (2 * R ^ 2 + R) - 1 + 2 * f ∈ D)
private theorem mem_diffCoarray_of_shared_blocks {S : Finset ℤ} {R M H₀ x : ℤ} (hR : 3 ≤ R)
    (hM : R ≤ M) (hx1 : 1 ≤ x) (hx2 : x ≤ 4 * R * M + 4 * R ^ 2 + 4 * R - 3)
    (hmiss_x : ∀ i : ℤ, 0 ≤ i → i ≤ R - 2 → x ≠ 4 * R * M + 4 * R ^ 2 + 4 * R - 4 - 2 * i)
    (hgrid : sharedGridBlocks S R M H₀) (haux : auxEdgeDiffs (diffCoarray S) R M) :
    x ∈ diffCoarray S := by
  obtain ⟨hLB, hMC, hRE, hRF⟩ := hgrid; obtain ⟨hf2, hf5, hf8, hf10⟩ := haux
  have hdiv := Int.mul_ediv_add_emod x (2 * R)
  have hs0 : 0 ≤ x / (2 * R) := Int.ediv_nonneg (by omega) (by omega)
  have hw0 := Int.emod_nonneg x (b := 2 * R) (by omega)
  have hw2R := Int.emod_lt_of_pos x (b := 2 * R) (by omega)
  generalize x / (2 * R) = s at hdiv hs0; generalize x % (2 * R) = w at hdiv hw0 hw2R
  have htop : s ≤ 2 * M + 2 * R + 1 ∧ 1 ≤ s + w := ⟨by nlinarith, by nlinarith⟩
  have htop_w : s = 2 * M + 2 * R + 1 → w ≤ 2 * R - 3 := fun _ ↦ by nlinarith
  have hmiss : ∀ i : ℤ, 0 ≤ i → i ≤ R - 2 → ¬(s = 2 * M + 2 * R + 1 ∧ w = 2 * R - 4 - 2 * i) :=
    fun i hi0 hi1 ⟨hsEq, hwEq⟩ ↦ hmiss_x i hi0 hi1 (by rw [← hdiv, hsEq, hwEq]; ring)
  rw [← hdiv]; clear hx1 hx2 hmiss_x hdiv x; by_cases hpar : (s - w) % 2 = 0
  · clear hf2 hf8 hmiss; by_cases hA : w ≤ R ∧ w ≤ s ∧ s ≤ 2 * M + w
    · exact sub_mem_2R (hRE w hw0 hA.1) (hMC (M - (s - w) / 2) (by omega) (by omega))
        (s' := w + 2 * ((s - w) / 2)) (by omega) rfl (by ring)
    · by_cases hB : s ≤ R ∧ s ≤ w
      · exact sub_mem_2R (hRF ((w - s) / 2) (by omega) (by omega))
          (hRE (R - s) (by omega) (by omega)) (w' := s + 2 * ((w - s) / 2)) rfl (by omega) (by ring)
      · by_cases hC : R < w ∧ (w - R) % 2 = 0 ∧ R ≤ s ∧ s ≤ 2 * M + R
        · refine sub_mem_2R (hRF ((w - R) / 2) ?_ ?_) (hMC (M - (s - R) / 2) ?_ ?_)
            (s' := R + 2 * ((s - R) / 2)) (w' := R + 2 * ((w - R) / 2)) ?_ ?_ (by ring) <;> omega
        · by_cases hD : R < w ∧ (w - R) % 2 = 1 ∧ R - 1 ≤ s ∧ s ≤ 2 * M + R - 1
          · refine mem_2R (hf5 ((s - (R - 1)) / 2) ((3 * R - 1 - w) / 2) ?_ ?_ ?_ ?_)
              (s' := R - 1 + 2 * ((s - (R - 1)) / 2)) (w' := 3 * R - 1 - 2 * ((3 * R - 1 - w) / 2))
              ?_ ?_ (by ring); all_goals omega
          · obtain ⟨b, rfl⟩ : ∃ b : ℤ, s = 2 * M + b := ⟨s - 2 * M, by ring⟩; clear hMC hf5
            by_cases hE : w ≤ R ∧ 0 ≤ b ∧ b ≤ 2 * R - w
            · refine sub_mem_2R (hRE ((b + w) / 2) ?_ ?_) (hLB ((b - w) / 2) ?_ ?_)
                (s' := 2 * M + (b - w) / 2 + (b + w) / 2) (w' := (b + w) / 2 - (b - w) / 2) ?_ ?_
                (by ring); all_goals clear hLB hRE hRF hf10; omega
            · clear hRE; by_cases hF : R ≤ b ∧ b ≤ 2 * R ∧ 2 * R - b ≤ w ∧ w + b ≤ 4 * R - 2
              · refine sub_mem_2R (hRF ((w + b - 2 * R) / 2) ?_ ?_) (hLB (b - R) ?_ ?_)
                  (w' := 2 * R - b + 2 * ((w + b - 2 * R) / 2)) rfl ?_ (by ring)
                all_goals clear hLB hRF hf10; omega
              · clear hLB hRF; have hb : b = 2 * R + 1 := by clear hf10; omega
                have := htop_w (by omega); refine mem_2R (hf10 ((w + 1) / 2) ?_ ?_)
                  (s' := 2 * M + (2 * R + 1)) (w' := 2 * ((w + 1) / 2) - 1) ?_ ?_ (by ring)
                all_goals clear hf10; omega
  · clear hf10; by_cases hA : R ≤ w ∧ 2 * R - 1 - w ≤ s ∧ s ≤ 2 * M + 2 * R - 1 - w
    · refine sub_mem_2R (hMC ((s - (2 * R - 1 - w)) / 2) ?_ ?_) (hLB (2 * R - w) ?_ ?_)
        (s' := 2 * R - 1 - w + 2 * ((s - (2 * R - 1 - w)) / 2)) ?_ rfl (by ring); all_goals omega
    · by_cases hB : s ≤ R ∧ w ≤ 2 * R - 1 - s
      · exact mem_2R (hf2 s ((2 * R - 1 - s - w) / 2) hs0 hB.1 (by omega) (by omega))
          (w' := 2 * R - 1 - s - 2 * ((2 * R - 1 - s - w) / 2)) rfl (by omega) (by ring)
      · by_cases hC : 1 ≤ s ∧ s ≤ R + 1 ∧ s - 1 ≤ w + 2 * R ∧ w + 2 * R ≤ s + 2 * R - 3
        · refine sub_mem_2R (hRF ((w + 2 * R - s + 1) / 2) ?_ ?_) (hRE (R - (s - 1)) ?_ ?_)
            (w' := s - 1 + 2 * ((w + 2 * R - s + 1) / 2) - 2 * R) rfl ?_ (by ring); all_goals omega
        · by_cases hD : w < R ∧ (R - 1 - w) % 2 = 0 ∧ R ≤ s ∧ s ≤ 2 * M + R
          · refine mem_2R (hf5 ((s - R) / 2) ((R - 1 - w) / 2) ?_ ?_ ?_ ?_)
              (s' := R + 2 * ((s - R) / 2)) (w' := R - 1 - 2 * ((R - 1 - w) / 2)) ?_ ?_
              (by ring) <;> omega
          · by_cases hE : w < R - 1 ∧ (R - w) % 2 = 0 ∧ R + 1 ≤ s ∧ s ≤ 2 * M + R + 1
            · refine sub_mem_2R (hRF ((w + R) / 2) ?_ ?_) (hMC (M - (s - (R + 1)) / 2) ?_ ?_)
                (s' := R + 1 + 2 * ((s - (R + 1)) / 2)) (w' := 2 * ((w + R) / 2) - R) ?_ ?_
                (by ring); all_goals omega
            · obtain ⟨b, rfl⟩ : ∃ b, s = 2 * M + b := ⟨s - 2 * M, by ring⟩; clear hMC hRF hf2 hf5
              by_cases hF : 0 ≤ b + 1 ∧ w - 2 * R ≤ b + 1 ∧ b + 1 ≤ w ∧ 2 * R - w ≤ b + 1
              · refine sub_mem_2R (hRE ((b + 1 + w - 2 * R) / 2) ?_ ?_)
                  (hLB ((b + 1 + 2 * R - w) / 2) ?_ ?_)
                  (s' := 2 * M + (b + 1 + 2 * R - w) / 2 + (b + 1 + w - 2 * R) / 2 - 1)
                  (w' := 2 * R + (b + 1 + w - 2 * R) / 2 - (b + 1 + 2 * R - w) / 2) ?_ ?_ (by ring)
                all_goals clear hLB hRE hf8 hmiss; omega
              · clear hLB hRE; have hbw : b - 1 - w = 2 * ((b - 1 - w) / 2) := by
                  clear hA hB hC hD hE hF hf8 hmiss htop_w; omega
                have hb_ne : b ≠ 2 * R + 1 := fun hbEq ↦ by
                  have := htop_w (by clear hf8 hmiss; omega)
                  exact hmiss (((b - 1 - w) / 2) - 2) (by clear hf8 hmiss; omega)
                    (by clear hf8 hmiss; omega) ⟨by omega, by omega⟩
                clear hmiss htop_w; refine mem_2R (hf8 (b - R) ((b - 1 - w) / 2) ?_ ?_ ?_ ?_)
                  (w' := b - 1 - 2 * ((b - 1 - w) / 2)) rfl ?_ (by ring); all_goals clear hf8; omega
private theorem core0_mem_blocks {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    (∀ t : ℤ, 0 ≤ t → t ≤ ↑r - 1 → 2 * t ∈ sensorFinset (core0Spacings r k)) ∧
    sharedGridBlocks (sensorFinset (core0Spacings r k)) ↑r (2 * ↑r + k - 1) (2 * ↑r ^ 2 + ↑r - 1) :=
  by obtain ⟨hm, _, hr1, _⟩ := cast_nat_int hr hk; have hS := scanl_core0_toFinset hr hk 0
     simp only [zero_add, ← positionsOfSpacings_def, ← sensorFinset_def] at hS
     refine ⟨fun t ht0 ht1 ↦ ?_, fun i hi0 hi1 ↦ ?_, fun q hq0 hq1 ↦ ?_, fun j hj0 hj1 ↦ ?_,
       fun f hf0 hf1 ↦ ?_⟩ <;> rw [hS] <;> simp only [Finset.mem_union, mem_arithProg_int_iff]
     exacts [.inl (.inl (.inl (.inl ⟨t, ht0, by omega, by ring⟩))),
       .inl (.inl (.inl (.inr ⟨↑r - i, by omega, by omega, by ring⟩))),
       .inl (.inl (.inr ⟨q, hq0, by omega, by ring⟩)), .inl (.inr ⟨j, hj0, hj1, by ring⟩),
       .inr ⟨f, hf0, by omega, by ring⟩]
private theorem mem_diffCoarray_core0 {r : ℕ} {k x : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) (hx1 : 1 ≤ x)
    (hx2 : x ≤ 12 * ↑r ^ 2 + 4 * ↑r * k - 3)
    (hmiss : ∀ i : ℤ, 0 ≤ i → i ≤ ↑r - 2 → x ≠ 12 * ↑r ^ 2 + 4 * ↑r * k - 4 - 2 * i) :
    x ∈ diffCoarray (sensorFinset (core0Spacings r k)) := by
  obtain ⟨hLA, hLB, hMC, hRE, hRF⟩ := core0_mem_blocks hr hk
  exact mem_diffCoarray_of_shared_blocks (by omega) (by omega) hx1 (by linarith)
    (fun i hi0 hi1 ↦ by convert hmiss i hi0 hi1 using 2; ring) ⟨hLB, hMC, hRE, hRF⟩
    ⟨fun a t ha0 ha1 ht0 ht1 ↦ sub_mem_co (hLB (↑r - a) (by omega) (by omega)) (hLA t ht0 ht1)
      (by ring), fun q t hq0 hq1 ht0 ht1 ↦ sub_mem_co (hMC q hq0 hq1) (hLA t ht0 ht1) (by ring),
    fun j t hj0 hj1 ht0 ht1 ↦ sub_mem_co (hRE j hj0 hj1) (hLA t ht0 ht1) (by ring),
    fun f hf1 hf2 ↦ sub_mem_co (hRF f (by omega) hf2) (hLA 0 (by omega) (by omega)) (by ring)⟩
private theorem bounds_of_one_le {D : List ℤ} (hpos : ∀ x ∈ D, 1 ≤ x) {s : ℤ}
    (hs : s ∈ sensorFinset D) : 0 ≤ s ∧ s ≤ aperture D := by
  rw [aperture_def]; exact bounds_of_mem_sensorFinset (fun y hy ↦ by have := hpos y hy; omega) hs
/-- For `3 ≤ r` and `-2 ≤ k`, `(4r)`-Type 1 has hole-free co-array `[-L, L]` (`L = 12r^2+4rk-2`). -/
theorem isHoleFree_new4rType1 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    IsHoleFree (sensorFinset (new4rType1Spacings r k)) (12 * ↑r ^ 2 + 4 * ↑r * k - 2) := by
  obtain ⟨_, hm2, _, hr2⟩ := cast_nat_int hr hk
  set R : ℤ := ↑r; set M : ℤ := 2 * R + k - 1; set H : ℤ := 2 * R ^ 2 + R
  set S := sensorFinset (new4rType1Spacings r k); have h0 : 0 ∈ S := zero_mem_sensorFinset _
  have ⟨hLA, hLB, hMC1, hRP, hRF0, hRFs, hREm⟩ : (∀ t : ℤ, 0 ≤ t → t ≤ R - 2 → 1 + 2 * t ∈ S) ∧
      (∀ i : ℤ, 0 ≤ i → i ≤ R → H - (2 * R - 1) * i ∈ S) ∧
      (∀ q : ℤ, 1 ≤ q → q ≤ M → H + 4 * R * q ∈ S) ∧ (H + 4 * R * M) + H - 2 * R + 1 ∈ S ∧
      (H + 4 * R * M) + H ∈ S ∧ (∀ f : ℤ, 1 ≤ f → f ≤ R - 1 → (H + 4 * R * M) + H + 2 * f ∈ S) ∧
      (∀ j : ℤ, 1 ≤ j → j ≤ R - 1 → (H + 4 * R * M) + (2 * R + 1) * j ∈ S) := by
    refine ⟨fun t ht0 ht1 ↦ ?_, fun i hi0 hi1 ↦ ?_, fun q hq1 hq2 ↦ ?_, ?_, ?_,
      fun f hf1 hf2 ↦ ?_, fun j hj1 hj2 ↦ ?_⟩ <;> dsimp only [S] <;>
      rw [sensorFinset_new4rType1 hr hk, new4rType1Positions] <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_arithProg_int_iff]
    exacts [.inl (.inl (.inl (.inl (.inl (.inr ⟨t, ht0, by omega, rfl⟩))))),
      .inl (.inl (.inl (.inl (.inr ⟨R - i, by omega, by omega, by ring⟩)))),
      .inl (.inl (.inl (.inr ⟨q - 1, by omega, by omega, by ring⟩))), .inl (.inr (.inl (by ring))),
      .inl (.inr (.inr (by ring))), .inr ⟨f - 1, by omega, by omega, by ring⟩,
      .inl (.inl (.inr ⟨j - 1, by omega, by omega, by ring⟩))]
  have hMC (q) (hq0 : 0 ≤ q) (hq1 : q ≤ M) : H + 4 * R * q ∈ S :=
    if h : q = 0 then by simpa [h] using hLB 0 le_rfl (by omega) else hMC1 q (by omega) hq1
  have hRF (f) (hf0 : 0 ≤ f) (hf1 : f ≤ R - 1) : (H + 4 * R * M) + H + 2 * f ∈ S :=
    if h : f = 0 then by simpa [h] using hRF0 else hRFs f (by omega) hf1
  have hRE (j) (hj0 : 0 ≤ j) (hj1 : j ≤ R) : (H + 4 * R * M) + (2 * R + 1) * j ∈ S :=
    if h0j : j = 0 then by simpa [h0j] using hMC M (by omega) le_rfl
    else if hRj : j = R then by convert hRF0 using 1; subst hRj; ring
    else hREm j (by omega) (by omega)
  refine isHoleFree_of_pos_diffs h0 (fun s hs ↦ aperture_new4rType1 hr hk ▸ bounds_of_one_le
    (fun _ hy ↦ one_le_of_mem_new4rType1Spacings hr hy) hs) (fun x hx1 hx2 ↦ ?_)
  by_cases htop : ∃ f : ℤ, 0 ≤ f ∧ f ≤ R - 1 ∧ x = (H + 4 * R * M) + H + 2 * f
  · obtain ⟨f, hf0, hf1, rfl⟩ := htop; exact sub_mem_co (hRF f hf0 hf1) h0 (by ring)
  · push Not at htop; refine mem_diffCoarray_of_shared_blocks (H₀ := H) (by omega) (by omega) hx1
      (by by_contra hgt; exact htop (R - 1) (by omega) le_rfl (by dsimp [H, M]; linarith))
      (fun i hi0 hi1 hEq ↦ htop (R - 2 - i) (by omega) (by omega) (by rw [hEq]; ring))
      ⟨hLB, hMC, hRE, hRF⟩ ⟨fun a t ha0 ha1 ht0 ht1 ↦ ?_, fun q t hq0 hq1 ht0 ht1 ↦ ?_,
        fun j t hj0 hj1 ht0 ht1 ↦ ?_, fun f hf1 hf2 ↦
          sub_mem_co (hRF f (by omega) hf2) (hLA 0 (by omega) (by omega)) (by ring)⟩
    · rcases eq_or_lt_of_le ht1 with rfl | _
      · exact if h : a = 0 then sub_mem_co (hLA 0 (by omega) (by omega)) h0 (by subst h; ring)
          else sub_mem_co (hLB (R + 1 - a) (by omega) (by omega)) h0 (by ring)
      · exact sub_mem_co (hLB (R - a) (by omega) (by omega)) (hLA t ht0 (by omega)) (by ring)
    · rcases eq_or_lt_of_le ht1 with rfl | _
      exacts [sub_mem_co hRP (hMC (M - q) (by omega) (by omega)) (by ring),
        sub_mem_co (hMC q hq0 hq1) (hLA t ht0 (by omega)) (by ring)]
    · rcases eq_or_lt_of_le ht1 with rfl | _
      · exact if h0j : j = 0 then sub_mem_co hRP (hMC 0 (by omega) (by omega)) (by subst h0j; ring)
          else if hRj : j = R then sub_mem_co hRP h0 (by subst hRj; ring)
          else sub_mem_co (hRF j (by omega) (by omega)) (hLB (j - 1) (by omega) (by omega))
            (by ring)
      · exact sub_mem_co (hRE j hj0 hj1) (hLA t ht0 (by omega)) (by ring)
/-- For `3 ≤ r` and `-2 ≤ k`, `(4r)`-Type 2 has hole-free co-array `[-L, L]` (`L = 12r^2+4rk-2`). -/
theorem isHoleFree_new4rType2 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    IsHoleFree (sensorFinset (new4rType2Spacings r k)) (12 * ↑r ^ 2 + 4 * ↑r * k - 2) := by
  obtain ⟨_, _, _, _, hRF⟩ := core0_mem_blocks hr hk
  have hshift : insert (0 : ℤ) ((sensorFinset (core0Spacings r k)).image (1 + ·)) =
      sensorFinset (new4rType2Spacings r k) := by
    rw [new4rType2_eq_cons, sensorFinset_def, sensorFinset_def, positionsOfSpacings_def,
      positionsOfSpacings_def, scanl_add_cons_toFinset, zero_add, show (1 : ℤ) = 1 + 0 by ring,
      scanl_add_shift_toFinset]; simp only [add_zero]
  refine isHoleFree_of_pos_diffs (zero_mem_sensorFinset _) (fun s hs ↦ aperture_new4rType2 hr hk ▸
    bounds_of_one_le (fun _ hy ↦ one_le_of_mem_new4rType2Spacings hr hy) hs) (fun x hx1 hx2 ↦ ?_)
  by_cases htop : ∃ f : ℤ, 0 ≤ f ∧ f ≤ ↑r - 1 ∧ x = 12 * ↑r ^ 2 + (4 * k - 2) * ↑r + 2 * f
  · obtain ⟨f, hf0, hf1, rfl⟩ := htop; have h := hRF f hf0 hf1; rw [← hshift]
    exact sub_mem_co (u := 12 * ↑r ^ 2 + (4 * k - 2) * ↑r + 2 * f)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, h, by ring⟩))
      (Finset.mem_insert_self 0 _) (by ring)
  · push Not at htop; rw [← hshift]; apply diffCoarray_mono (Finset.subset_insert 0 _)
    rw [diffCoarray_translate]; exact mem_diffCoarray_core0 hr hk hx1
      (by by_contra hgt; exact htop (↑r - 1) (by omega) le_rfl (by linarith))
      fun i hi0 hi1 hEq ↦ htop (↑r - 2 - i) (by omega) (by omega) (by linarith)
/-- For `3 ≤ r` and `-2 ≤ k`, `(4r)`-Type 3 has hole-free co-array `[-L, L]` (`L = 12r^2+4rk-2`). -/
theorem isHoleFree_new4rType3 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    IsHoleFree (sensorFinset (new4rType3Spacings r k)) (12 * ↑r ^ 2 + 4 * ↑r * k - 2) := by
  obtain ⟨hLA, _⟩ := core0_mem_blocks hr hk
  have hsub : sensorFinset (core0Spacings r k) ⊆ sensorFinset (new4rType3Spacings r k) := by
    rw [new4rType3_eq_append, sensorFinset_def, sensorFinset_def, positionsOfSpacings_def,
      positionsOfSpacings_def, scanl_add_append_toFinset]; exact Finset.subset_union_left
  refine isHoleFree_of_pos_diffs (zero_mem_sensorFinset _) (fun s hs ↦ aperture_new4rType3 hr hk ▸
    bounds_of_one_le (fun _ hy ↦ one_le_of_mem_new4rType3Spacings hr hy) hs) (fun x hx1 hx2 ↦ ?_)
  by_cases htop : ∃ t : ℤ, 0 ≤ t ∧ t ≤ ↑r - 1 ∧ x = (12 * ↑r ^ 2 + 4 * ↑r * k - 2) - 2 * t
  · obtain ⟨t, ht0, ht1, rfl⟩ := htop
    exact sub_mem_diffCoarray (aperture_new4rType3 hr hk ▸ aperture_def _ ▸ sum_mem_sensorFinset _)
      (hsub (hLA t ht0 ht1))
  · push Not at htop; exact diffCoarray_mono hsub (mem_diffCoarray_core0 hr hk hx1
      (by by_contra hgt; exact htop 0 (by omega) (by omega) (by linarith))
      fun i hi0 hi1 hEq ↦ htop (i + 1) (by omega) (by omega) (by linarith))
/-! ### Appendix A: Positive Difference Sets `T_j` and Example 1 -/
/-- For `3 ≤ r` and `-2 ≤ k`, the positive difference sets `T_j` of `(4r)`-Type 1 cover `[1, L]`. -/
theorem biUnion_posDiffSet_new4rType1 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    (Finset.Icc 1 ((positionsOfSpacings (new4rType1Spacings r k)).length - 1)).biUnion
      (posDiffSet (positionsOfSpacings (new4rType1Spacings r k))) =
      Finset.Icc 1 (12 * ↑r ^ 2 + 4 * ↑r * k - 2) := by
  have hpair := pairwise_lt_positionsOfSpacings (D := new4rType1Spacings r k) fun _ ↦
    one_le_of_mem_new4rType1Spacings hr
  have hf := isHoleFree_new4rType1 hr hk; set D := new4rType1Spacings r k
  ext d; simp only [Finset.mem_biUnion, Finset.mem_Icc]; constructor
  · rintro ⟨j, ⟨hj1, hj2⟩, hd⟩
    obtain ⟨m, hm, hjm, rfl⟩ := (mem_posDiffSet_iff hj1 (by omega)).mp hd
    have hlt := List.pairwise_iff_getElem.mp hpair (j - 1) m (by omega) hm (by omega)
    have hco := sensorFinset_def D ▸ posDiffSet_subset_diffCoarray (positionsOfSpacings D) j hd
    rw [isHoleFree_iff.mp hf, Finset.mem_Icc] at hco; exact ⟨by omega, hco.2⟩
  · rintro ⟨hd1, hd2⟩; obtain ⟨u, hu, v, hv, huv⟩ := mem_diffCoarray_iff.mp
      ((isHoleFree_iff.mp hf).symm ▸ Finset.mem_Icc.mpr ⟨by omega, hd2⟩)
    rw [sensorFinset_def, List.mem_toFinset, List.mem_iff_getElem] at hu hv
    obtain ⟨⟨m, hm, rfl⟩, ⟨j₀, hj₀, rfl⟩⟩ := hu, hv
    have hjlt : j₀ < m := lt_of_le_of_ne (not_lt.mp fun h ↦ by
      have := List.pairwise_iff_getElem.mp hpair m j₀ hm hj₀ h; omega) (by rintro rfl; omega)
    exact ⟨j₀ + 1, ⟨by omega, by omega⟩,
      (mem_posDiffSet_iff (by omega) (by omega)).mpr ⟨m, hm, by omega, huv⟩⟩
/-- Explicit 18-sensor position list of `new4rType1Spacings 3 0`. -/
theorem positionsOfSpacings_new4rType1_three_zero : positionsOfSpacings (new4rType1Spacings 3 0) =
      [0, 1, 3, 6, 11, 16, 21, 33, 45, 57, 69, 81, 88, 95, 97, 102, 104, 106] := by
  simp [positionsOfSpacings_def, new4rType1Spacings]
/-- The 18-sensor array `sensorFinset (new4rType1Spacings 3 0)` is hole-free with aperture `106`. -/
theorem isHoleFree_new4rType1_three_zero : IsHoleFree (sensorFinset (new4rType1Spacings 3 0)) 106 :=
  by simpa using isHoleFree_new4rType1 (r := 3) (k := 0) (by decide) (by decide)
private def flatPosDiffs (s : List ℤ) (J : List ℕ) : List ℤ :=
  J.flatMap fun j ↦ if hj : 1 ≤ j ∧ j < s.length then
    (s.drop j).map fun x ↦ x - s[j - 1]'(by omega) else []
private theorem mem_posDiff_flat {s : List ℤ} {J : List ℕ} (hJ : ∀ j ∈ J, 1 ≤ j ∧ j < s.length)
    {d : ℤ} : d ∈ J.toFinset.biUnion (posDiffSet s) ↔ d ∈ flatPosDiffs s J := by
  simp only [Finset.mem_biUnion, List.mem_toFinset, flatPosDiffs, List.mem_flatMap]
  refine exists_congr fun j ↦ and_congr_right fun hjJ ↦ ?_; obtain ⟨hj1, hj2⟩ := hJ j hjJ
  split_ifs; swap; · omega
  rw [mem_posDiffSet_iff hj1 hj2, List.mem_map]; simp only [List.mem_iff_getElem, List.length_drop,
    List.getElem_drop]
  exact ⟨fun ⟨m, hm, hj, h⟩ ↦ ⟨_, ⟨m - j, by omega, rfl⟩, by simpa [Nat.add_sub_of_le hj] using h⟩,
    fun ⟨_, ⟨i, hi, rfl⟩, h⟩ ↦ ⟨j + i, by omega, by omega, h⟩⟩
/-- Lag-block inclusions `lagBlock4r 3 0 i` (`0 ≤ i ≤ 8`) for `new4rType1Spacings 3 0`. -/
theorem example1_lagBlock_subsets :
    let F := lagBlock4r 3 0
    let P (J : List ℕ) :=
      J.toFinset.biUnion (posDiffSet (positionsOfSpacings (new4rType1Spacings 3 0)))
    F 0 ⊆ P [1, 2, 3, 7, 12, 13, 16] ∧ F 1 ⊆ P [1, 2, 3, 5, 6, 7, 11, 12] ∧
    F 2 ⊆ P [1, 2, 3, 4, 5, 6, 7, 10, 11, 12] ∧ F 3 ⊆ P [1, 2, 3, 4, 5, 6, 7, 9, 10, 11] ∧
    F 4 ⊆ P [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ∧ F 5 ⊆ P [1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
    F 6 ⊆ P [1, 2, 3, 4, 5, 6, 7, 8] ∧ F 7 ⊆ P [1, 2, 3, 4, 5, 6] ∧ F 8 ⊆ P [1, 2, 3, 4] := by
  dsimp only; rw [positionsOfSpacings_new4rType1_three_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact fun d hd ↦ (mem_posDiff_flat (by decide)).mpr (by revert d hd; decide)
/-- Lag `50` is absent from `\bigcup_{j \in \{1..8, 10\}} T_j` for `new4rType1Spacings 3 0`. -/
theorem fifty_not_mem_example1_block4_typo :
    (50 : ℤ) ∉ ([1, 2, 3, 4, 5, 6, 7, 8, 10] : List ℕ).toFinset.biUnion
      (posDiffSet (positionsOfSpacings (new4rType1Spacings 3 0))) := by
  rw [positionsOfSpacings_new4rType1_three_zero, mem_posDiff_flat (by decide)]; decide
/-! ### Theorem 1 (`\label{thm-DOF}`, Eqs. (17)–(19)): Closed-Form uDOFs and Redundancy Ratio -/
private theorem uDOF_ap {r : ℕ} {k L : ℤ} {N : ℕ} (hL : L = 12 * ↑r ^ 2 + 4 * ↑r * k - 2)
    (hN : (N : ℤ) = 6 * ↑r + k) : (uDOF L : ℚ) = 2 * ↑N ^ 2 / 3 - 2 * ↑k ^ 2 / 3 - 3 := by
  rw [uDOF_def, hL, (by exact_mod_cast hN : (N : ℚ) = 6 * ↑r + ↑k)]; push_cast; ring
/-- Uniform DOFs `2N^2/3 - 2k^2/3 - 3` of `(4r)`-Type 1 for `3 ≤ r`, `-2 ≤ k`, and `N = 6r + k`. -/
theorem uDOF_new4rType1 {r : ℕ} {k : ℤ} {N : ℕ} (hr : 3 ≤ r) (hk : -2 ≤ k)
    (hN : (N : ℤ) = 6 * ↑r + k) : (uDOF (aperture (new4rType1Spacings r k)) : ℚ) =
      2 * ↑N ^ 2 / 3 - 2 * ↑k ^ 2 / 3 - 3 := uDOF_ap (aperture_new4rType1 hr hk) hN
/-- Uniform DOFs `2N^2/3 - 2k^2/3 - 3` of `(4r)`-Type 2 for `3 ≤ r`, `-2 ≤ k`, and `N = 6r + k`. -/
theorem uDOF_new4rType2 {r : ℕ} {k : ℤ} {N : ℕ} (hr : 3 ≤ r) (hk : -2 ≤ k)
    (hN : (N : ℤ) = 6 * ↑r + k) : (uDOF (aperture (new4rType2Spacings r k)) : ℚ) =
      2 * ↑N ^ 2 / 3 - 2 * ↑k ^ 2 / 3 - 3 := uDOF_ap (aperture_new4rType2 hr hk) hN
/-- Uniform DOFs `2N^2/3 - 2k^2/3 - 3` of `(4r)`-Type 3 for `3 ≤ r`, `-2 ≤ k`, and `N = 6r + k`. -/
theorem uDOF_new4rType3 {r : ℕ} {k : ℤ} {N : ℕ} (hr : 3 ≤ r) (hk : -2 ≤ k)
    (hN : (N : ℤ) = 6 * ↑r + k) : (uDOF (aperture (new4rType3Spacings r k)) : ℚ) =
      2 * ↑N ^ 2 / 3 - 2 * ↑k ^ 2 / 3 - 3 := uDOF_ap (aperture_new4rType3 hr hk) hN
/-- For `3 ≤ r` and `-2 ≤ k`, `generalUDOF` equals `uDOF` of the aperture for `(4r)`-Type 1. -/
theorem generalUDOF_new4rType1 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    generalUDOF (sensorFinset (new4rType1Spacings r k)) =
      uDOF (aperture (new4rType1Spacings r k)) :=
  aperture_new4rType1 hr hk ▸ generalUDOF_eq_uDOF ⟨0, zero_mem_sensorFinset _⟩
    (isHoleFree_new4rType1 hr hk) (by nlinarith)
/-- For `3 ≤ r` and `-2 ≤ k`, `generalUDOF` equals `uDOF` of the aperture for `(4r)`-Type 2. -/
theorem generalUDOF_new4rType2 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    generalUDOF (sensorFinset (new4rType2Spacings r k)) =
      uDOF (aperture (new4rType2Spacings r k)) :=
  aperture_new4rType2 hr hk ▸ generalUDOF_eq_uDOF ⟨0, zero_mem_sensorFinset _⟩
    (isHoleFree_new4rType2 hr hk) (by nlinarith)
/-- For `3 ≤ r` and `-2 ≤ k`, `generalUDOF` equals `uDOF` of the aperture for `(4r)`-Type 3. -/
theorem generalUDOF_new4rType3 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -2 ≤ k) :
    generalUDOF (sensorFinset (new4rType3Spacings r k)) =
      uDOF (aperture (new4rType3Spacings r k)) :=
  aperture_new4rType3 hr hk ▸ generalUDOF_eq_uDOF ⟨0, zero_mem_sensorFinset _⟩
    (isHoleFree_new4rType3 hr hk) (by nlinarith)
private theorem rr_lt_ap {r : ℕ} {k L : ℤ} {N : ℕ} (hr : 3 ≤ r) (hk1 : -2 ≤ k) (hk2 : k ≤ 3)
    (hL : L = 12 * ↑r ^ 2 + 4 * ↑r * k - 2) (hN : (N : ℤ) = 6 * ↑r + k) :
    redundancyRatio N L < 3 / 2 := by
  rw [redundancyRatio_def, div_lt_div_iff₀ (mod_cast show 0 < 2 * L by nlinarith) zero_lt_two]
  exact_mod_cast show (N : ℤ) * ((N : ℤ) - 1) * 2 < 3 * (2 * L) by rw [hN, hL]; nlinarith
/-- Redundancy ratio bound `R < 3 / 2` for `(4r)`-Type 1 (`3 ≤ r`, `-2 ≤ k ≤ 3`, `N = 6r + k`). -/
theorem redundancyRatio_new4rType1_lt {r : ℕ} {k : ℤ} {N : ℕ} (hr : 3 ≤ r) (hk1 : -2 ≤ k)
    (hk2 : k ≤ 3) (hN : (N : ℤ) = 6 * ↑r + k) :
    redundancyRatio N (aperture (new4rType1Spacings r k)) < 3 / 2 :=
  rr_lt_ap hr hk1 hk2 (aperture_new4rType1 hr hk1) hN
/-- Redundancy ratio bound `R < 3 / 2` for `(4r)`-Type 2 (`3 ≤ r`, `-2 ≤ k ≤ 3`, `N = 6r + k`). -/
theorem redundancyRatio_new4rType2_lt {r : ℕ} {k : ℤ} {N : ℕ} (hr : 3 ≤ r) (hk1 : -2 ≤ k)
    (hk2 : k ≤ 3) (hN : (N : ℤ) = 6 * ↑r + k) :
    redundancyRatio N (aperture (new4rType2Spacings r k)) < 3 / 2 :=
  rr_lt_ap hr hk1 hk2 (aperture_new4rType2 hr hk1) hN
/-- Redundancy ratio bound `R < 3 / 2` for `(4r)`-Type 3 (`3 ≤ r`, `-2 ≤ k ≤ 3`, `N = 6r + k`). -/
theorem redundancyRatio_new4rType3_lt {r : ℕ} {k : ℤ} {N : ℕ} (hr : 3 ≤ r) (hk1 : -2 ≤ k)
    (hk2 : k ≤ 3) (hN : (N : ℤ) = 6 * ↑r + k) :
    redundancyRatio N (aperture (new4rType3Spacings r k)) < 3 / 2 :=
  rr_lt_ap hr hk1 hk2 (aperture_new4rType3 hr hk1) hN
/-- Quotient parameter `r = (N + 2) / 6` expressing `N = 6r + k` with `-2 ≤ k ≤ 3`. -/
def modZeroR (N : ℕ) : ℕ := (N + 2) / 6
theorem modZeroR_def (N : ℕ) : modZeroR N = (N + 2) / 6 := by rfl
/-- Remainder parameter `k = N - 6r ∈ [-2, 3]` expressing `N = 6r + k`. -/
def modZeroK (N : ℕ) : ℤ := (N : ℤ) - 6 * (modZeroR N : ℤ)
theorem modZeroK_def (N : ℕ) : modZeroK N = (N : ℤ) - 6 * (modZeroR N : ℤ) := by rfl
/-- Combined `(r, k)` index pair for an `N`-sensor `(4r)`-Type array. -/
def modZeroIndex (N : ℕ) : ℕ × ℤ := (modZeroR N, modZeroK N)
theorem modZeroIndex_def (N : ℕ) : modZeroIndex N = (modZeroR N, modZeroK N) := by rfl
@[simp, grind =] theorem fst_modZeroIndex (N : ℕ) : (modZeroIndex N).1 = modZeroR N := by rfl
@[simp, grind =] theorem snd_modZeroIndex (N : ℕ) : (modZeroIndex N).2 = modZeroK N := by rfl
/-- For `16 ≤ N`, the quotient parameter satisfies `3 ≤ modZeroR N`. -/
theorem three_le_modZeroR {N : ℕ} (hN : 16 ≤ N) : 3 ≤ modZeroR N := by simp [modZeroR]; omega
/-- For every `N : ℕ`, the remainder `modZeroK N` lies in `[-2, 3]`. -/
theorem modZeroK_bounds (N : ℕ) : -2 ≤ modZeroK N ∧ modZeroK N ≤ 3 := by
  simp [modZeroK, modZeroR]; omega
@[simp, grind =] theorem six_mul_modZeroR_add_modZeroK (N : ℕ) :
    6 * (modZeroR N : ℤ) + modZeroK N = (N : ℤ) := by simp [modZeroK]
/-- As `N → ∞`, the redundancy ratio of `(4r)`-Type 1 converges to `3 / 2`. -/
theorem tendsto_redundancyRatio_new4rType1 : Filter.Tendsto (fun N : ℕ ↦
      (redundancyRatio N (aperture (new4rType1Spacings (modZeroR N) (modZeroK N))) : ℝ))
      Filter.atTop (nhds (3 / 2 : ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)))
    tendsto_const_nhds (Filter.eventually_atTop.mpr ⟨18, fun N hN ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨18, fun N hN ↦ ?_⟩)
  · have hr := three_le_modZeroR (N := N) (by omega); obtain ⟨hk1, hk2⟩ := modZeroK_bounds N
    set L : ℤ := aperture (new4rType1Spacings (modZeroR N) (modZeroK N))
    have h6L : 6 * L = 2 * (N : ℤ) ^ 2 - 2 * (modZeroK N) ^ 2 - 12 := by
      dsimp only [L]; rw [aperture_new4rType1 hr hk1, ← six_mul_modZeroR_add_modZeroK N]; ring
    have hpos : (0 : ℝ) < 2 * (L : ℝ) := by exact_mod_cast (show (0 : ℤ) < 2 * L by nlinarith)
    rw [redundancyRatio_def]; push_cast
    rw [div_sub_div _ _ two_ne_zero (by positivity), div_le_div_iff₀ (by positivity) hpos]
    exact_mod_cast show (3 * (N : ℤ) - 2 * 2) * (2 * L) ≤ ↑N * (↑N - 1) * (2 * ↑N) by
      have : 0 ≤ (N : ℤ) * (modZeroK N) ^ 2 := mul_nonneg (by omega) (sq_nonneg _); nlinarith
  · exact le_of_lt (by simpa using (Rat.cast_lt (K := ℝ)).mpr (redundancyRatio_new4rType1_lt
      (three_le_modZeroR (by omega)) (modZeroK_bounds N).1 (modZeroK_bounds N).2
      (six_mul_modZeroR_add_modZeroK N).symm))
private theorem tendsto_ap {D : ℕ → ℤ → List ℤ}
    (h : ∀ {r k}, 3 ≤ r → -2 ≤ k → aperture (D r k) = 12 * ↑r ^ 2 + 4 * ↑r * k - 2) :
    Filter.Tendsto (fun N ↦ (redundancyRatio N (aperture (D (modZeroR N) (modZeroK N))) : ℝ))
      Filter.atTop (nhds (3 / 2 : ℝ)) :=
  tendsto_redundancyRatio_new4rType1.congr' <| Filter.eventually_atTop.mpr ⟨16, fun N hN ↦ by
    dsimp only; rw [aperture_new4rType1 (three_le_modZeroR hN) (modZeroK_bounds N).1,
      h (three_le_modZeroR hN) (modZeroK_bounds N).1]⟩
/-- As `N → ∞`, the redundancy ratio of `(4r)`-Type 2 converges to `3 / 2`. -/
theorem tendsto_redundancyRatio_new4rType2 : Filter.Tendsto (fun N : ℕ ↦
      (redundancyRatio N (aperture (new4rType2Spacings (modZeroR N) (modZeroK N))) : ℝ))
      Filter.atTop (nhds (3 / 2 : ℝ)) := tendsto_ap aperture_new4rType2
/-- As `N → ∞`, the redundancy ratio of `(4r)`-Type 3 converges to `3 / 2`. -/
theorem tendsto_redundancyRatio_new4rType3 : Filter.Tendsto (fun N : ℕ ↦
      (redundancyRatio N (aperture (new4rType3Spacings (modZeroR N) (modZeroK N))) : ℝ))
      Filter.atTop (nhds (3 / 2 : ℝ)) := tendsto_ap aperture_new4rType3
/-! ### Theorem 2 (`\label{mutual}`, Eqs. (20)–(22)): Weights `\omega(1), \omega(2), \omega(3)` -/
private theorem countAdjPairs_cons_of_ne {a b x : ℤ} (hxa : x ≠ a) (L : List ℤ) :
    countAdjPairs a b (x :: L) = countAdjPairs a b L := by cases L <;> simp [hxa]
private theorem countAdjPairs_replicate_gt {a b d : ℤ} (hda : d ≠ a) (m : ℕ) (L : List ℤ) :
    countAdjPairs a b (List.replicate m d ++ L) = countAdjPairs a b L := by
  induction m <;> simp_all [List.replicate_succ, countAdjPairs_cons_of_ne]
private theorem countAdjPairs_snoc {a b d e : ℤ} {m : ℕ} (hm : 1 ≤ m) (M : List ℤ) :
    countAdjPairs a b (M ++ List.replicate m d ++ [e]) =
      countAdjPairs a b (M ++ List.replicate m d) + if d = a ∧ e = b then 1 else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm; rw [List.replicate_succ', ← List.append_assoc]
  induction M ++ List.replicate n d with
  | nil => simp | cons _ xs _ => cases xs <;> simp_all [add_assoc]
private theorem weights_one_two_three {D : List ℤ} (hpos : ∀ x ∈ D, 1 ≤ x)
    (hp11 : countAdjPairs 1 1 D = 0) :
    weight (sensorFinset D) 1 = D.count 1 ∧ weight (sensorFinset D) 2 = D.count 2 ∧
      weight (sensorFinset D) 3 = D.count 3 + countAdjPairs 1 2 D + countAdjPairs 2 1 D := by
  have h111 : countAdjTriples 1 1 1 D = 0 := by
    clear hpos; induction D with | nil => simp | cons x rest ih => ?_
    rcases rest with _ | ⟨y, _ | ⟨z, rest'⟩⟩ <;> simp
    rw [countAdjPairs_cons_cons, Nat.add_eq_zero_iff] at hp11
    exact ⟨by rintro rfl rfl rfl; simp at hp11, ih hp11.2⟩
  simp [weight_sensorFinset_one hpos, weight_sensorFinset_two hpos, weight_sensorFinset_three hpos,
    hp11, h111]
private theorem cnt_rep (n : ℕ) (x c : ℤ) :
    (List.replicate n x).count c = if x = c then n else 0 := by simp [List.count_replicate]
private theorem cnt_cons (x : ℤ) (l : List ℤ) (c : ℤ) :
    (x :: l).count c = (if x = c then 1 else 0) + l.count c := by simp [List.count_cons, add_comm]
private theorem core0_counts {r : ℕ} {k : ℤ} (hr : 3 ≤ r) :
    (core0Spacings r k).count 1 = 1 ∧ (core0Spacings r k).count 2 = 2 * r - 2 ∧
    (core0Spacings r k).count 3 = 0 ∧ countAdjPairs 1 1 (core0Spacings r k) = 0 ∧
    countAdjPairs 1 2 (core0Spacings r k) = 0 ∧ countAdjPairs 2 1 (core0Spacings r k) = 1 := by
  have hp (a b) (ha : a ≤ 2) (hb : b ≤ 2) : countAdjPairs a b (core0Spacings r k) =
      (if 2 = a ∧ 2 = b then 2 * r - 4 else 0) + (if 2 = a ∧ 1 = b then 1 else 0) := by
    simp only [core0Spacings, List.append_assoc, List.cons_append, List.nil_append]
    rw [countAdjPairs_replicate_append a b 2 (by omega), countAdjPairs_cons_cons,
      countAdjPairs_cons_replicate_append a b 1 _ (by omega),
      countAdjPairs_replicate_gt (by omega), countAdjPairs_replicate_gt (by omega),
      countAdjPairs_replicate_gt (by omega), countAdjPairs_replicate]; split_ifs <;> omega
  refine ⟨?_, ?_, ?_, by simpa using hp 1 1 (by decide) (by decide),
    by simpa using hp 1 2 (by decide) (by decide),
    by simpa using hp 2 1 (by decide) (by decide)⟩ <;>
  (simp only [core0Spacings, List.count_append, cnt_rep, cnt_cons, List.count_nil]; split_ifs <;>
    omega)
/-- Weights `\omega(1) = 1`, `\omega(2) = 2r - 2`, `\omega(3) = 2` of `(4r)`-Type 1 (`3 ≤ r`). -/
theorem weight_new4rType1 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) :
    let S := sensorFinset (new4rType1Spacings r k)
    weight S 1 = 1 ∧ weight S 2 = 2 * r - 2 ∧ weight S 3 = 2 := by
  dsimp only; have hp (a b) (ha : a ≤ 2) (hb : b ≤ 2) : countAdjPairs a b (new4rType1Spacings r k) =
      (if 1 = a ∧ 2 = b then 1 else 0) + (if 2 = a ∧ 2 = b then 2 * r - 5 else 0) := by
    simp only [new4rType1Spacings, List.append_assoc, List.cons_append, List.nil_append]
    rw [countAdjPairs_cons_replicate_append a b 1 2 (by omega),
      countAdjPairs_replicate_append a b 2 (by omega), countAdjPairs_cons_cons,
      countAdjPairs_cons_of_ne (by omega), countAdjPairs_replicate_gt (by omega),
      countAdjPairs_replicate_gt (by omega), countAdjPairs_replicate_gt (by omega),
      countAdjPairs_cons_cons, countAdjPairs_cons_of_ne (by omega), countAdjPairs_replicate]
    split_ifs <;> omega
  obtain ⟨hw1, hw2, hw3⟩ := weights_one_two_three (fun _ ↦ one_le_of_mem_new4rType1Spacings hr)
    (by simpa using hp 1 1 (by omega) (by omega))
  rw [hw1, hw2, hw3, show countAdjPairs 1 2 _ = 1 by simpa using hp 1 2 (by omega) (by omega),
    show countAdjPairs 2 1 _ = 0 by simpa using hp 2 1 (by omega) (by omega)]
  simp only [new4rType1Spacings, List.count_append, cnt_rep, cnt_cons, List.count_nil]
  refine ⟨?_, ?_, ?_⟩ <;> (split_ifs <;> omega)
/-- Weights `\omega(1) = 2`, `\omega(2) = 2r - 2`, `\omega(3) = 2` of `(4r)`-Type 2 (`3 ≤ r`). -/
theorem weight_new4rType2 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) :
    let S := sensorFinset (new4rType2Spacings r k)
    weight S 1 = 2 ∧ weight S 2 = 2 * r - 2 ∧ weight S 3 = 2 := by
  dsimp only; obtain ⟨hc1, hc2, hc3, hp11c, hp12c, hp21c⟩ := core0_counts (k := k) hr
  have hh (a b : ℤ) : countAdjPairs a b (new4rType2Spacings r k) =
      (if 1 = a ∧ 2 = b then 1 else 0) + countAdjPairs a b (core0Spacings r k) := by
    rw [new4rType2_eq_cons]; unfold core0Spacings; simpa [List.append_assoc] using
      countAdjPairs_cons_replicate_append a b 1 2 (m := r - 1) (by omega) _
  obtain ⟨w1, w2, w3⟩ := weights_one_two_three
    (fun _ ↦ one_le_of_mem_new4rType2Spacings (k := k) hr) (by simp [hh, hp11c])
  rw [w1, w2, w3, hh, hh]; simp [hp12c, hp21c, new4rType2_eq_cons, hc1, hc2, hc3]
/-- Weights `\omega(1) = 2`, `\omega(2) = 2r - 2`, `\omega(3) = 2` of `(4r)`-Type 3 (`3 ≤ r`). -/
theorem weight_new4rType3 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) :
    let S := sensorFinset (new4rType3Spacings r k)
    weight S 1 = 2 ∧ weight S 2 = 2 * r - 2 ∧ weight S 3 = 2 := by
  dsimp only; obtain ⟨hc1, hc2, hc3, hp11c, hp12c, hp21c⟩ := core0_counts (k := k) hr
  have ht (a b : ℤ) : countAdjPairs a b (new4rType3Spacings r k) =
      countAdjPairs a b (core0Spacings r k) + if 2 = a ∧ 1 = b then 1 else 0 := by
    rw [new4rType3_eq_append]; unfold core0Spacings
    exact countAdjPairs_snoc (m := r - 1) (by omega) _
  obtain ⟨w1, w2, w3⟩ := weights_one_two_three
    (fun _ ↦ one_le_of_mem_new4rType3Spacings (k := k) hr) (by simp [ht, hp11c])
  rw [w1, w2, w3, ht, ht]; simp [hp12c, hp21c, new4rType3_eq_append, hc1, hc2, hc3]
/-- For `N ≥ 18`, `(4r)`-Type 1 has `N` sensors, is hole-free, `R < 3 / 2`, and `\omega(1) = 1`. -/
theorem new4rType1_low_redundancy_unit_weight_one {N : ℕ} (hN : 18 ≤ N) :
    let S := sensorFinset (new4rType1Spacings (modZeroR N) (modZeroK N))
    let L := aperture (new4rType1Spacings (modZeroR N) (modZeroK N))
    S.card = N ∧ IsHoleFree S L ∧ redundancyRatio N L < 3 / 2 ∧ weight S 1 = 1 := by
  dsimp only; obtain ⟨hk1, hk2⟩ := modZeroK_bounds N
  have hr : 3 ≤ modZeroR N := three_le_modZeroR (by omega)
  have hcard := card_sensorFinset_new4rType1 hr hk1; have h6 := six_mul_modZeroR_add_modZeroK N
  exact ⟨by omega, aperture_new4rType1 hr hk1 ▸ isHoleFree_new4rType1 hr hk1,
    redundancyRatio_new4rType1_lt hr hk1 hk2 h6.symm, (weight_new4rType1 hr).1⟩
end Papers.arxiv_2208_05263
