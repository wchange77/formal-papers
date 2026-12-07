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
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# New `(4r+1)`-Type Restricted Arrays, uDOFs, Redundancy Ratio, and Weights
Formalizes Section III-B and Table II (rows 3–7) of Shidong Zhang et al. (`arXiv:2208.05263v1`).
## Main declarations
- `new4r1Type1Spacings`–`new4r1Type5Spacings`, `new4r1Type1Pattern`–`new4r1Type5Pattern`,
  `new4r1Type1Positions`–`new4r1Type5Positions`, `common4r1Positions`.
- `isHoleFree_new4r1Type1`–`isHoleFree_new4r1Type5`, `not_isHoleFree_new4r1Type4_two_zero`.
- `uDOF_and_redundancyRatio_new4r1`, `uDOF_and_redundancyRatio_new4r1Type4`,
  `tendsto_redundancyRatio_new4r1`, `weights_new4r1Type1`–`weights_new4r1Type5`,
  `weights_new4r1_small`, `counterexamples_weight_new4r1`.
## Source correspondence
- Table II (`\label{new repre}`, rows 3–7) & Section III-B, Eqs. (25)–(34)
  (`\label{spacing-rep11}`–`\label{spacing-rep15}`,
  `\label{position-rep11}`–`\label{position-rep15}`): `new4r1Type1Spacings`–`new4r1Type5Spacings`,
  `new4r1Type1Positions`–`new4r1Type5Positions`, `sensorFinset_new4r1Spacings`.
- Lemma 2: `isHoleFree_new4r1Type1`–`isHoleFree_new4r1Type5`.
- Theorem 3 (`\label{thm-DOF1}`, Eq. (35)): `uDOF_and_redundancyRatio_new4r1`,
  `uDOF_and_redundancyRatio_new4r1Type4`, `tendsto_redundancyRatio_new4r1`.
- Theorem 4 (`\label{mutual1}`, Eqs. (36)–(40), `\label{new-mutual11}`–`\label{new-mutual15}`):
  `weights_new4r1Type1`–`weights_new4r1Type5`, `weights_new4r1_small`.
## Formalization Notes
1. `arXiv:2208.05263v1`, Lemma 2 & Theorem 3 (`\label{thm-DOF1}`, Eq. (35)):
   Types 1–3, 5 hold for `r ≥ 2`; Type 4 requires `r ≥ 3` (`N ≥ 18`, Table II `\label{new repre}`
   row 6) and omits lag `43` at `r = 2, k = 0` (`not_isHoleFree_new4r1Type4_two_zero`).
2. `arXiv:2208.05263v1`, Theorem 4 (`\label{mutual1}`, Eqs. (36)–(40),
   `\label{new-mutual11}`–`\label{new-mutual15}`): Types 1, 2 hold for `r ≥ 5` (Type 1 has weights
   `(2r - 2, 2r - 3, 2r - 5)`); Types 3, 5 hold for `r ≥ 4`; Type 4 holds for `r ≥ 3`
   (`weights_new4r1_small`, `counterexamples_weight_new4r1`). -/
public section
namespace Papers.arxiv_2208_05263
/-! ### Spacings and Locations of `(4r+1)`-Types 1–5 (Eqs. (25)–(34); Table II rows 3–7) -/
/-- Inter-sensor spacing list `\mathbb{D}^{1,1}_{New}` of the `(4r+1)`-Type 1 array. -/
def new4r1Type1Spacings (r : ℕ) (k : ℤ) : List ℤ := List.replicate (r - 1) 1 ++
  List.replicate (r + 1) (2 * (r : ℤ) + 1) ++
  List.replicate (2 * ↑r + k - 2).toNat (4 * (r : ℤ) + 1) ++
  List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ) - 1, 2] ++ List.replicate (r - 1) 1
theorem new4r1Type1Spacings_def (r : ℕ) (k : ℤ) : new4r1Type1Spacings r k =
    List.replicate (r - 1) 1 ++ List.replicate (r + 1) (2 * (r : ℤ) + 1) ++
    List.replicate (2 * ↑r + k - 2).toNat (4 * (r : ℤ) + 1) ++
    List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ) - 1, 2] ++ List.replicate (r - 1) 1 := by rfl
/-- Inter-sensor spacing list `\mathbb{D}^{1,2}_{New}` of the `(4r+1)`-Type 2 array. -/
def new4r1Type2Spacings (r : ℕ) (k : ℤ) : List ℤ := List.replicate (r - 1) 1 ++
  [(r : ℤ) - 1, (r : ℤ) + 2] ++ List.replicate r (2 * (r : ℤ) + 1) ++
  List.replicate (2 * ↑r + k - 2).toNat (4 * (r : ℤ) + 1) ++
  List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ) + 1] ++ List.replicate (r - 1) 1
theorem new4r1Type2Spacings_def (r : ℕ) (k : ℤ) : new4r1Type2Spacings r k =
    List.replicate (r - 1) 1 ++ [(r : ℤ) - 1, (r : ℤ) + 2] ++
    List.replicate r (2 * (r : ℤ) + 1) ++ List.replicate (2 * ↑r + k - 2).toNat (4 * (r : ℤ) + 1) ++
    List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ) + 1] ++ List.replicate (r - 1) 1 := by rfl
/-- Inter-sensor spacing list `\mathbb{D}^{1,3}_{New}` of the `(4r+1)`-Type 3 array. -/
def new4r1Type3Spacings (r : ℕ) (k : ℤ) : List ℤ := List.replicate (r - 1) 1 ++
  [(r : ℤ), (r : ℤ) + 1] ++ List.replicate r (2 * (r : ℤ) + 1) ++
  List.replicate (2 * ↑r + k - 2).toNat (4 * (r : ℤ) + 1) ++
  List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ) + 1] ++ List.replicate (r - 1) 1
theorem new4r1Type3Spacings_def (r : ℕ) (k : ℤ) : new4r1Type3Spacings r k =
    List.replicate (r - 1) 1 ++ [(r : ℤ), (r : ℤ) + 1] ++ List.replicate r (2 * (r : ℤ) + 1) ++
    List.replicate (2 * ↑r + k - 2).toNat (4 * (r : ℤ) + 1) ++
    List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ) + 1] ++ List.replicate (r - 1) 1 := by rfl
/-- Inter-sensor spacing list `\mathbb{D}^{1,4}_{New}` of the `(4r+1)`-Type 4 array. -/
def new4r1Type4Spacings (r : ℕ) (k : ℤ) : List ℤ := List.replicate (r - 1) 1 ++
  [3, 2 * (r : ℤ) - 2] ++ List.replicate r (2 * (r : ℤ) + 1) ++
  List.replicate (2 * ↑r + k - 2).toNat (4 * (r : ℤ) + 1) ++
  List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ) + 1] ++ List.replicate (r - 1) 1
theorem new4r1Type4Spacings_def (r : ℕ) (k : ℤ) : new4r1Type4Spacings r k =
    List.replicate (r - 1) 1 ++ [3, 2 * (r : ℤ) - 2] ++ List.replicate r (2 * (r : ℤ) + 1) ++
    List.replicate (2 * ↑r + k - 2).toNat (4 * (r : ℤ) + 1) ++
    List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ) + 1] ++ List.replicate (r - 1) 1 := by rfl
/-- Inter-sensor spacing list `\mathbb{D}^{1,5}_{New}` of the `(4r+1)`-Type 5 array. -/
def new4r1Type5Spacings (r : ℕ) (k : ℤ) : List ℤ := List.replicate (r - 1) 1 ++
  List.replicate (r + 1) (2 * (r : ℤ) + 1) ++
  List.replicate (2 * ↑r + k - 2).toNat (4 * (r : ℤ) + 1) ++
  List.replicate r (2 * (r : ℤ)) ++ [1, (r : ℤ)] ++ List.replicate (r - 1) 1
theorem new4r1Type5Spacings_def (r : ℕ) (k : ℤ) : new4r1Type5Spacings r k =
    List.replicate (r - 1) 1 ++ List.replicate (r + 1) (2 * (r : ℤ) + 1) ++
    List.replicate (2 * ↑r + k - 2).toNat (4 * (r : ℤ) + 1) ++
    List.replicate r (2 * (r : ℤ)) ++ [1, (r : ℤ)] ++ List.replicate (r - 1) 1 := by rfl
/-- Structured `SpacingPattern` for the `(4r+1)`-Type 1 array with base `4r + 1`. -/
def new4r1Type1Pattern (r : ℕ) (k : ℤ) : SpacingPattern := ⟨List.replicate (r - 1) 1 ++
  List.replicate (r + 1) (2 * (r : ℤ) + 1), 4 * ↑r + 1, (2 * ↑r + k - 2).toNat,
  List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ) - 1, 2] ++ List.replicate (r - 1) 1⟩
theorem new4r1Type1Pattern_def (r : ℕ) (k : ℤ) : new4r1Type1Pattern r k = ⟨List.replicate (r - 1) 1
    ++ List.replicate (r + 1) (2 * (r : ℤ) + 1), 4 * ↑r + 1, (2 * ↑r + k - 2).toNat,
    List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ) - 1, 2] ++ List.replicate (r - 1) 1⟩ := by rfl
/-- Structured `SpacingPattern` for the `(4r+1)`-Type 2 array with base `4r + 1`. -/
def new4r1Type2Pattern (r : ℕ) (k : ℤ) : SpacingPattern :=
  ⟨List.replicate (r - 1) 1 ++ [(r : ℤ) - 1, (r : ℤ) + 2] ++ List.replicate r (2 * (r : ℤ) + 1),
    4 * ↑r + 1, (2 * ↑r + k - 2).toNat,
    List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ) + 1] ++ List.replicate (r - 1) 1⟩
theorem new4r1Type2Pattern_def (r : ℕ) (k : ℤ) : new4r1Type2Pattern r k = ⟨List.replicate (r - 1) 1
    ++ [(r : ℤ) - 1, (r : ℤ) + 2] ++ List.replicate r (2 * (r : ℤ) + 1), 4 * ↑r + 1,
    (2 * ↑r + k - 2).toNat,
    List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ) + 1] ++ List.replicate (r - 1) 1⟩ := by rfl
/-- Structured `SpacingPattern` for the `(4r+1)`-Type 3 array with base `4r + 1`. -/
def new4r1Type3Pattern (r : ℕ) (k : ℤ) : SpacingPattern :=
  ⟨List.replicate (r - 1) 1 ++ [(r : ℤ), (r : ℤ) + 1] ++ List.replicate r (2 * (r : ℤ) + 1),
    4 * ↑r + 1, (2 * ↑r + k - 2).toNat,
    List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ) + 1] ++ List.replicate (r - 1) 1⟩
theorem new4r1Type3Pattern_def (r : ℕ) (k : ℤ) : new4r1Type3Pattern r k = ⟨List.replicate (r - 1) 1
    ++ [(r : ℤ), (r : ℤ) + 1] ++ List.replicate r (2 * (r : ℤ) + 1), 4 * ↑r + 1,
    (2 * ↑r + k - 2).toNat,
    List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ) + 1] ++ List.replicate (r - 1) 1⟩ := by rfl
/-- Structured `SpacingPattern` for the `(4r+1)`-Type 4 array with base `4r + 1`. -/
def new4r1Type4Pattern (r : ℕ) (k : ℤ) : SpacingPattern :=
  ⟨List.replicate (r - 1) 1 ++ [3, 2 * (r : ℤ) - 2] ++ List.replicate r (2 * (r : ℤ) + 1),
    4 * ↑r + 1, (2 * ↑r + k - 2).toNat,
    List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ) + 1] ++ List.replicate (r - 1) 1⟩
theorem new4r1Type4Pattern_def (r : ℕ) (k : ℤ) : new4r1Type4Pattern r k = ⟨List.replicate (r - 1) 1
    ++ [3, 2 * (r : ℤ) - 2] ++ List.replicate r (2 * (r : ℤ) + 1), 4 * ↑r + 1,
    (2 * ↑r + k - 2).toNat,
    List.replicate r (2 * (r : ℤ)) ++ [(r : ℤ) + 1] ++ List.replicate (r - 1) 1⟩ := by rfl
/-- Structured `SpacingPattern` for the `(4r+1)`-Type 5 array with base `4r + 1`. -/
def new4r1Type5Pattern (r : ℕ) (k : ℤ) : SpacingPattern := ⟨List.replicate (r - 1) 1 ++
  List.replicate (r + 1) (2 * (r : ℤ) + 1), 4 * ↑r + 1, (2 * ↑r + k - 2).toNat,
  List.replicate r (2 * (r : ℤ)) ++ [1, (r : ℤ)] ++ List.replicate (r - 1) 1⟩
theorem new4r1Type5Pattern_def (r : ℕ) (k : ℤ) : new4r1Type5Pattern r k = ⟨List.replicate (r - 1) 1
    ++ List.replicate (r + 1) (2 * (r : ℤ) + 1), 4 * ↑r + 1, (2 * ↑r + k - 2).toNat,
    List.replicate r (2 * (r : ℤ)) ++ [1, (r : ℤ)] ++ List.replicate (r - 1) 1⟩ := by rfl
/-- Base `4r + 1`, balance condition, and flattened spacings for `(4r+1)`-Types 1–5 (`2 ≤ r`). -/
theorem isBalancedBasePattern_new4r1Patterns {r : ℕ} (hr : 2 ≤ r) (k : ℤ) :
    (∀ P ∈ [new4r1Type1Pattern r k, new4r1Type2Pattern r k, new4r1Type3Pattern r k,
        new4r1Type4Pattern r k, new4r1Type5Pattern r k],
      P.base = 4 * (r : ℤ) + 1 ∧ P.IsBalancedBasePattern) ∧
    (new4r1Type1Pattern r k).toSpacings = new4r1Type1Spacings r k ∧
    (new4r1Type2Pattern r k).toSpacings = new4r1Type2Spacings r k ∧
    (new4r1Type3Pattern r k).toSpacings = new4r1Type3Spacings r k ∧
    (new4r1Type4Pattern r k).toSpacings = new4r1Type4Spacings r k ∧
    (new4r1Type5Pattern r k).toSpacings = new4r1Type5Spacings r k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, SpacingPattern.toSpacings_def,
    SpacingPattern.isBalancedBasePattern_iff, new4r1Type1Pattern, new4r1Type2Pattern,
    new4r1Type3Pattern, new4r1Type4Pattern, new4r1Type5Pattern, new4r1Type1Spacings,
    new4r1Type2Spacings, new4r1Type3Spacings, new4r1Type4Spacings, new4r1Type5Spacings,
    List.append_assoc, and_true]; rintro P (rfl | rfl | rfl | rfl | rfl) <;>
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      true_and] <;> omega
private def gen4r1 (r : ℕ) (k : ℤ) (L R : List ℤ) : List ℤ := List.replicate (r - 1) 1 ++ L ++
  List.replicate r (2 * (r : ℤ) + 1) ++ List.replicate (2 * ↑r + k - 2).toNat (4 * (r : ℤ) + 1) ++
  List.replicate r (2 * (r : ℤ)) ++ R ++ List.replicate (r - 1) 1
private theorem type1_gen (r : ℕ) (k : ℤ) :
    new4r1Type1Spacings r k = gen4r1 r k [2 * (r : ℤ) + 1] [(r : ℤ) - 1, 2] := by
  simp [new4r1Type1Spacings, gen4r1, List.replicate_succ, List.append_assoc]
private theorem type5_gen (r : ℕ) (k : ℤ) :
    new4r1Type5Spacings r k = gen4r1 r k [2 * (r : ℤ) + 1] [1, (r : ℤ)] := by
  simp [new4r1Type5Spacings, gen4r1, List.replicate_succ, List.append_assoc]
private theorem one_le_gen4r1 {r : ℕ} (hr : 2 ≤ r) {k : ℤ} {D L R : List ℤ}
    (hD : D = gen4r1 r k L R) (hL : ∀ x ∈ L, 1 ≤ x) (hR : ∀ x ∈ R, 1 ≤ x) : ∀ x ∈ D, 1 ≤ x := by
  subst hD; intro x hx; simp only [gen4r1, List.mem_append, List.mem_replicate, or_assoc] at hx
  rcases hx with ⟨_, rfl⟩ | hx | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx | ⟨_, rfl⟩
  all_goals first | omega | exact hL x hx | exact hR x hx
private theorem mk_gen {r : ℕ} {k : ℤ} {D L R : List ℤ} (_hr : 2 ≤ r) (hEq : D = gen4r1 r k L R)
    (h : (∀ x ∈ L, 1 ≤ x) ∧ (∀ x ∈ R, 1 ≤ x) ∧ L.length + R.length = 3 ∧ L.sum = 2 * ↑r + 1 ∧
      R.sum = ↑r + 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        List.length_cons, List.length_nil, List.sum_cons, List.sum_nil]
      refine ⟨?_, ?_, trivial, ?_, ?_⟩ <;> (try constructor) <;> omega) :
    ∃ L R, D = gen4r1 r k L R ∧ (∀ x ∈ L, 1 ≤ x) ∧ (∀ x ∈ R, 1 ≤ x) ∧
      L.length + R.length = 3 ∧ L.sum = 2 * ↑r + 1 ∧ R.sum = ↑r + 1 := ⟨L, R, hEq, h⟩
private theorem exists_gen4r1 {r : ℕ} (hr : 2 ≤ r) (k : ℤ) {D : List ℤ}
    (hD : D ∈ [new4r1Type1Spacings r k, new4r1Type2Spacings r k, new4r1Type3Spacings r k,
      new4r1Type4Spacings r k, new4r1Type5Spacings r k]) :
    ∃ L R, D = gen4r1 r k L R ∧ (∀ x ∈ L, 1 ≤ x) ∧ (∀ x ∈ R, 1 ≤ x) ∧ L.length + R.length = 3 ∧
      L.sum = 2 * ↑r + 1 ∧ R.sum = ↑r + 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl
  exacts [mk_gen hr (type1_gen r k), mk_gen hr rfl, mk_gen hr rfl, mk_gen hr rfl,
    mk_gen hr (type5_gen r k)]
/-- Spacing positivity (`∀ x ∈ D, 1 ≤ x`) for all five `(4r+1)`-Type arrays (`2 ≤ r`, any `k`). -/
theorem one_le_of_mem_new4r1Spacings {r : ℕ} (hr : 2 ≤ r) (k : ℤ) :
    ∀ D ∈ [new4r1Type1Spacings r k, new4r1Type2Spacings r k, new4r1Type3Spacings r k,
        new4r1Type4Spacings r k, new4r1Type5Spacings r k], ∀ x ∈ D, 1 ≤ x := by
  intro D hD; rcases exists_gen4r1 hr k hD with ⟨_, _, h, a, b, -⟩; exact one_le_gen4r1 hr h a b
/-- Sensor count `6r + k` and aperture `12r^2+4rk+k-2` of `(4r+1)`-Types 1–5 (`2 ≤ r, -1 ≤ k`). -/
theorem card_and_aperture_new4r1Spacings {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    ∀ D ∈ [new4r1Type1Spacings r k, new4r1Type2Spacings r k, new4r1Type3Spacings r k,
        new4r1Type4Spacings r k, new4r1Type5Spacings r k],
      ((sensorFinset D).card : ℤ) = 6 * (r : ℤ) + k ∧
        aperture D = 12 * (r : ℤ) ^ 2 + 4 * (r : ℤ) * k + k - 2 := by
  intro D hD; obtain ⟨L, R, hEq, hL, hR, hlen, hLs, hRs⟩ := exists_gen4r1 hr k hD; refine ⟨?_, ?_⟩
  · rw [card_sensorFinset_of_one_le (one_le_gen4r1 hr hEq hL hR), hEq]
    simp only [gen4r1, List.length_append, List.length_replicate]; omega
  · rw [hEq, aperture_def]; simp only [gen4r1, List.sum_append, List.sum_replicate, nsmul_eq_mul,
      hLs, hRs, Int.toNat_of_nonneg (by omega : 0 ≤ 2 * ↑r + k - 2),
      show ((r - 1 : ℕ) : ℤ) = ↑r - 1 by omega]; ring
/-- Closed-form sensor location set `\mathbb{S}^{1,1}_{New}` of the `(4r+1)`-Type 1 array. -/
def new4r1Type1Positions (r : ℕ) (k : ℤ) : Finset ℤ := arithProg 0 1 (r - 1) ∪
  arithProg (3 * ↑r) (2 * ↑r + 1) r ∪
  arithProg (2 * ↑r ^ 2 + 4 * ↑r) (4 * ↑r + 1) (2 * ↑r + k - 2).toNat ∪
  arithProg (10 * ↑r ^ 2 + (4 * k - 2) * ↑r + k - 2) (2 * ↑r) r ∪
  {12 * ↑r ^ 2 + (4 * k - 1) * ↑r + k - 3} ∪
  arithProg (12 * ↑r ^ 2 + (4 * k - 1) * ↑r + k - 1) 1 (r - 1)
theorem new4r1Type1Positions_def (r : ℕ) (k : ℤ) : new4r1Type1Positions r k =
    arithProg 0 1 (r - 1) ∪ arithProg (3 * ↑r) (2 * ↑r + 1) r ∪
    arithProg (2 * ↑r ^ 2 + 4 * ↑r) (4 * ↑r + 1) (2 * ↑r + k - 2).toNat ∪
    arithProg (10 * ↑r ^ 2 + (4 * k - 2) * ↑r + k - 2) (2 * ↑r) r ∪
    {12 * ↑r ^ 2 + (4 * k - 1) * ↑r + k - 3} ∪
    arithProg (12 * ↑r ^ 2 + (4 * k - 1) * ↑r + k - 1) 1 (r - 1) := by rfl
/-- Closed-form sensor location set `\mathbb{S}^{1,2}_{New}` of the `(4r+1)`-Type 2 array. -/
def new4r1Type2Positions (r : ℕ) (k : ℤ) : Finset ℤ :=
  arithProg 0 1 (r - 1) ∪ {2 * (r : ℤ) - 2} ∪ arithProg (3 * ↑r) (2 * ↑r + 1) r ∪
    arithProg (2 * ↑r ^ 2 + 4 * ↑r) (4 * ↑r + 1) (2 * ↑r + k - 2).toNat ∪
    arithProg (10 * ↑r ^ 2 + (4 * k - 2) * ↑r + k - 2) (2 * ↑r) r ∪
    arithProg (12 * ↑r ^ 2 + (4 * k - 1) * ↑r + k - 1) 1 (r - 1)
theorem new4r1Type2Positions_def (r : ℕ) (k : ℤ) : new4r1Type2Positions r k =
    arithProg 0 1 (r - 1) ∪ {2 * (r : ℤ) - 2} ∪ arithProg (3 * ↑r) (2 * ↑r + 1) r ∪
    arithProg (2 * ↑r ^ 2 + 4 * ↑r) (4 * ↑r + 1) (2 * ↑r + k - 2).toNat ∪
    arithProg (10 * ↑r ^ 2 + (4 * k - 2) * ↑r + k - 2) (2 * ↑r) r ∪
    arithProg (12 * ↑r ^ 2 + (4 * k - 1) * ↑r + k - 1) 1 (r - 1) := by rfl
/-- Closed-form sensor location set `\mathbb{S}^{1,3}_{New}` of the `(4r+1)`-Type 3 array. -/
def new4r1Type3Positions (r : ℕ) (k : ℤ) : Finset ℤ :=
  arithProg 0 1 (r - 1) ∪ {2 * (r : ℤ) - 1} ∪ arithProg (3 * ↑r) (2 * ↑r + 1) r ∪
    arithProg (2 * ↑r ^ 2 + 4 * ↑r) (4 * ↑r + 1) (2 * ↑r + k - 2).toNat ∪
    arithProg (10 * ↑r ^ 2 + (4 * k - 2) * ↑r + k - 2) (2 * ↑r) r ∪
    arithProg (12 * ↑r ^ 2 + (4 * k - 1) * ↑r + k - 1) 1 (r - 1)
theorem new4r1Type3Positions_def (r : ℕ) (k : ℤ) : new4r1Type3Positions r k =
    arithProg 0 1 (r - 1) ∪ {2 * (r : ℤ) - 1} ∪ arithProg (3 * ↑r) (2 * ↑r + 1) r ∪
    arithProg (2 * ↑r ^ 2 + 4 * ↑r) (4 * ↑r + 1) (2 * ↑r + k - 2).toNat ∪
    arithProg (10 * ↑r ^ 2 + (4 * k - 2) * ↑r + k - 2) (2 * ↑r) r ∪
    arithProg (12 * ↑r ^ 2 + (4 * k - 1) * ↑r + k - 1) 1 (r - 1) := by rfl
/-- Closed-form sensor location set `\mathbb{S}^{1,4}_{New}` of the `(4r+1)`-Type 4 array. -/
def new4r1Type4Positions (r : ℕ) (k : ℤ) : Finset ℤ :=
  arithProg 0 1 (r - 1) ∪ {(r : ℤ) + 2} ∪ arithProg (3 * ↑r) (2 * ↑r + 1) r ∪
    arithProg (2 * ↑r ^ 2 + 4 * ↑r) (4 * ↑r + 1) (2 * ↑r + k - 2).toNat ∪
    arithProg (10 * ↑r ^ 2 + (4 * k - 2) * ↑r + k - 2) (2 * ↑r) r ∪
    arithProg (12 * ↑r ^ 2 + (4 * k - 1) * ↑r + k - 1) 1 (r - 1)
theorem new4r1Type4Positions_def (r : ℕ) (k : ℤ) : new4r1Type4Positions r k =
    arithProg 0 1 (r - 1) ∪ {(r : ℤ) + 2} ∪ arithProg (3 * ↑r) (2 * ↑r + 1) r ∪
    arithProg (2 * ↑r ^ 2 + 4 * ↑r) (4 * ↑r + 1) (2 * ↑r + k - 2).toNat ∪
    arithProg (10 * ↑r ^ 2 + (4 * k - 2) * ↑r + k - 2) (2 * ↑r) r ∪
    arithProg (12 * ↑r ^ 2 + (4 * k - 1) * ↑r + k - 1) 1 (r - 1) := by rfl
/-- Closed-form sensor location set `\mathbb{S}^{1,5}_{New}` of the `(4r+1)`-Type 5 array. -/
def new4r1Type5Positions (r : ℕ) (k : ℤ) : Finset ℤ := arithProg 0 1 (r - 1) ∪
  arithProg (3 * ↑r) (2 * ↑r + 1) r ∪
  arithProg (2 * ↑r ^ 2 + 4 * ↑r) (4 * ↑r + 1) (2 * ↑r + k - 2).toNat ∪
  arithProg (10 * ↑r ^ 2 + (4 * k - 2) * ↑r + k - 2) (2 * ↑r) r ∪
  {12 * ↑r ^ 2 + (4 * k - 2) * ↑r + k - 1} ∪
  arithProg (12 * ↑r ^ 2 + (4 * k - 1) * ↑r + k - 1) 1 (r - 1)
theorem new4r1Type5Positions_def (r : ℕ) (k : ℤ) : new4r1Type5Positions r k =
    arithProg 0 1 (r - 1) ∪ arithProg (3 * ↑r) (2 * ↑r + 1) r ∪
    arithProg (2 * ↑r ^ 2 + 4 * ↑r) (4 * ↑r + 1) (2 * ↑r + k - 2).toNat ∪
    arithProg (10 * ↑r ^ 2 + (4 * k - 2) * ↑r + k - 2) (2 * ↑r) r ∪
    {12 * ↑r ^ 2 + (4 * k - 2) * ↑r + k - 1} ∪
    arithProg (12 * ↑r ^ 2 + (4 * k - 1) * ↑r + k - 1) 1 (r - 1) := by rfl
/-! ### Shared `(N - 1)`-Sensor Core and Lemma 2 -/
/-- Shared `(N - 1)`-sensor core common to all five `(4r+1)`-Type position sets. -/
def common4r1Positions (r : ℕ) (k : ℤ) : Finset ℤ := arithProg 0 1 (r - 1) ∪
  arithProg (3 * ↑r) (2 * ↑r + 1) r ∪
  arithProg (2 * ↑r ^ 2 + 4 * ↑r) (4 * ↑r + 1) (2 * ↑r + k - 2).toNat ∪
  arithProg (10 * ↑r ^ 2 + (4 * k - 2) * ↑r + k - 2) (2 * ↑r) r ∪
  arithProg (12 * ↑r ^ 2 + (4 * k - 1) * ↑r + k - 1) 1 (r - 1)
theorem common4r1Positions_def (r : ℕ) (k : ℤ) : common4r1Positions r k = arithProg 0 1 (r - 1) ∪
    arithProg (3 * ↑r) (2 * ↑r + 1) r ∪
    arithProg (2 * ↑r ^ 2 + 4 * ↑r) (4 * ↑r + 1) (2 * ↑r + k - 2).toNat ∪
    arithProg (10 * ↑r ^ 2 + (4 * k - 2) * ↑r + k - 2) (2 * ↑r) r ∪
    arithProg (12 * ↑r ^ 2 + (4 * k - 1) * ↑r + k - 1) 1 (r - 1) := by rfl
/-- Decomposition of `new4r1Type{1..5}Positions` as `insert p_t (common4r1Positions r k)`. -/
theorem new4r1Positions_eq_insert (r : ℕ) (k : ℤ) :
    new4r1Type1Positions r k = insert ((12 * (r : ℤ) ^ 2 + 4 * (r : ℤ) * k + k - 2) - (r : ℤ) - 1)
      (common4r1Positions r k) ∧
    new4r1Type2Positions r k = insert (2 * (r : ℤ) - 2) (common4r1Positions r k) ∧
    new4r1Type3Positions r k = insert (2 * (r : ℤ) - 1) (common4r1Positions r k) ∧
    new4r1Type4Positions r k = insert ((r : ℤ) + 2) (common4r1Positions r k) ∧
    new4r1Type5Positions r k = insert ((12 * (r : ℤ) ^ 2 + 4 * (r : ℤ) * k + k - 2) - 2 * (r : ℤ) +
      1) (common4r1Positions r k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext x <;> simp only [new4r1Type1Positions, new4r1Type2Positions,
    new4r1Type3Positions, new4r1Type4Positions, new4r1Type5Positions, common4r1Positions,
    show 12 * ↑r ^ 2 + (4 * k - 1) * ↑r + k - 3 = (12 * ↑r ^ 2 + 4 * ↑r * k + k - 2) - ↑r - 1
      by ring, show 12 * ↑r ^ 2 + (4 * k - 2) * ↑r + k - 1 =
      (12 * ↑r ^ 2 + 4 * ↑r * k + k - 2) - 2 * ↑r + 1 by ring,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
private theorem absorb_five {A Lf B C D Rf E : Finset ℤ} {p a b d e : ℤ} (ha : a ∈ A)
    (hb : b ∈ B) (hd : d ∈ D) (he : e ∈ E) (hU : Lf ∪ Rf = {p, a, b, d, e}) :
    A ∪ (Lf ∪ (B ∪ (C ∪ (D ∪ (Rf ∪ E))))) = insert p (A ∪ B ∪ C ∪ D ∪ E) := by
  have hU' := Finset.ext_iff.mp hU; ext x; specialize hU' x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hU' ⊢; grind
private theorem sensorFinset_gen4r1 {r : ℕ} {k p : ℤ} {D L R : List ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k)
    (hD : D = gen4r1 r k L R) (hLR : (∃ a b, L = [a, b] ∧ a + b = 2 * ↑r + 1 ∧
      R = [(r : ℤ) + 1] ∧ p = ↑r - 1 + a) ∨ (∃ c d, L = [2 * (r : ℤ) + 1] ∧ R = [c, d] ∧
      c + d = ↑r + 1 ∧ p = 12 * ↑r ^ 2 + (4 * k - 2) * ↑r + k - 2 + c)) :
    sensorFinset D = insert p (common4r1Positions r k) := by
  have hsum : L.sum = 2 * ↑r + 1 ∧ R.sum = ↑r + 1 := by
    rcases hLR with ⟨_, _, rfl, hab, rfl, -⟩ | ⟨_, _, rfl, rfl, hcd, -⟩ <;> [simp [hab]; simp [hcd]]
  subst hD; rw [sensorFinset_def, positionsOfSpacings_def, gen4r1, common4r1Positions]
  simp only [List.append_assoc, scanl_add_append_toFinset, List.sum_replicate, nsmul_eq_mul,
    scanl_add_replicate_toFinset, hsum.1, hsum.2]; set Rz : ℤ := ↑r
  set S₀ : ℤ := 10 * Rz ^ 2 + (4 * k - 2) * Rz + k - 2
  set S₁ : ℤ := 12 * Rz ^ 2 + (4 * k - 2) * Rz + k - 2; set S₂ : ℤ := S₁ + (Rz + 1)
  rw [Int.toNat_of_nonneg (by omega), show ((r - 1 : ℕ) : ℤ) = Rz - 1 by omega,
    show (0 : ℤ) + (Rz - 1) * 1 = Rz - 1 by ring, show Rz - 1 + (2 * Rz + 1) = 3 * Rz by ring,
    show 3 * Rz + Rz * (2 * Rz + 1) = 2 * Rz ^ 2 + 4 * Rz by ring,
    show 2 * Rz ^ 2 + 4 * Rz + (2 * Rz + k - 2) * (4 * Rz + 1) = S₀ by simp only [S₀]; ring,
    show S₀ + Rz * (2 * Rz) = S₁ by simp only [S₀, S₁]; ring,
    show 12 * Rz ^ 2 + (4 * k - 1) * Rz + k - 1 = S₂ by simp only [S₁, S₂]; ring]
  refine absorb_five (a := Rz - 1) (d := S₁)
    (by convert end_mem_arithProg 0 1 (r - 1) using 1; omega) (start_mem_arithProg _ _ _)
    (by convert end_mem_arithProg S₀ (2 * Rz) r using 1; simp only [S₀, S₁]; ring)
    (start_mem_arithProg _ _ _) ?_
  rcases hLR with ⟨a, b, rfl, hab, rfl, hp⟩ | ⟨c, d, rfl, rfl, hcd, hp⟩
  · have he : p + b = 3 * Rz := by rw [hp]; linear_combination hab
    ext x; simp only [List.scanl_cons, List.scanl_nil, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, ← hp, he]; tauto
  · have he : Rz - 1 + (2 * Rz + 1) = 3 * Rz ∧ p + d = S₂ :=
      ⟨by ring, by rw [hp]; simp only [S₂]; linear_combination hcd⟩
    ext x; simp only [List.scanl_cons, List.scanl_nil, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, ← hp, he]; tauto
/-- For `2 ≤ r` and `-1 ≤ k`, `sensorFinset` equals `new4r1Type{1..5}Positions` for Types 1–5. -/
theorem sensorFinset_new4r1Spacings {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    sensorFinset (new4r1Type1Spacings r k) = new4r1Type1Positions r k ∧
      sensorFinset (new4r1Type2Spacings r k) = new4r1Type2Positions r k ∧
      sensorFinset (new4r1Type3Spacings r k) = new4r1Type3Positions r k ∧
      sensorFinset (new4r1Type4Spacings r k) = new4r1Type4Positions r k ∧
      sensorFinset (new4r1Type5Spacings r k) = new4r1Type5Positions r k := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := new4r1Positions_eq_insert r k
  exact ⟨(sensorFinset_gen4r1 hr hk (type1_gen r k) (.inr ⟨_, _, rfl, rfl, by ring, by ring⟩)).trans
      h1.symm,
    (sensorFinset_gen4r1 hr hk rfl (.inl ⟨_, _, rfl, by ring, rfl, by ring⟩)).trans h2.symm,
    (sensorFinset_gen4r1 hr hk rfl (.inl ⟨_, _, rfl, by ring, rfl, by ring⟩)).trans h3.symm,
    (sensorFinset_gen4r1 hr hk rfl (.inl ⟨_, _, rfl, by ring, rfl, by ring⟩)).trans h4.symm,
    (sensorFinset_gen4r1 hr hk (type5_gen r k) (.inr ⟨_, _, rfl, rfl, by ring, by ring⟩)).trans
      h5.symm⟩
private def aperture4r1 (r : ℕ) (k : ℤ) : ℤ := 12 * ↑r ^ 2 + 4 * ↑r * k + k - 2
private theorem mem_A {r : ℕ} {k : ℤ} (a : ℤ) (hr : 2 ≤ r := by omega)
    (ha : 0 ≤ a ∧ a ≤ ↑r - 1 := by omega) : a ∈ common4r1Positions r k := by
  simp only [common4r1Positions, Finset.mem_union, mem_arithProg_int_iff]
  exact .inl (.inl (.inl (.inl ⟨a, ha.1, by omega, by ring⟩)))
private theorem mem_B {r : ℕ} {k : ℤ} (b : ℤ) (hb : 0 ≤ b ∧ b ≤ ↑r := by omega) :
    3 * ↑r + (2 * ↑r + 1) * b ∈ common4r1Positions r k := by
  simp only [common4r1Positions, Finset.mem_union, mem_arithProg_int_iff]
  exact .inl (.inl (.inl (.inr ⟨b, hb.1, hb.2, rfl⟩)))
private theorem mem_C {r : ℕ} {k : ℤ} (q : ℤ) (hq : 0 ≤ q ∧ q ≤ 2 * ↑r + k - 2 := by omega) :
    2 * ↑r ^ 2 + 4 * ↑r + (4 * ↑r + 1) * q ∈ common4r1Positions r k := by
  simp only [common4r1Positions, Finset.mem_union, mem_arithProg_int_iff]
  exact .inl (.inl (.inr ⟨q, hq.1, by omega, rfl⟩))
private theorem mem_D {r : ℕ} {k : ℤ} (d : ℤ) (hd : 1 ≤ d ∧ d ≤ ↑r + 1 := by omega) :
    aperture4r1 r k - 2 * ↑r * d ∈ common4r1Positions r k := by
  simp only [common4r1Positions, Finset.mem_union, mem_arithProg_int_iff]
  exact .inl (.inr ⟨↑r + 1 - d, by omega, by omega, by simp only [aperture4r1]; ring⟩)
private theorem mem_E {r : ℕ} {k : ℤ} (e : ℤ) (hr : 2 ≤ r := by omega)
    (he : 0 ≤ e ∧ e ≤ ↑r - 1 := by omega) : aperture4r1 r k - e ∈ common4r1Positions r k := by
  simp only [common4r1Positions, Finset.mem_union, mem_arithProg_int_iff]
  exact .inr ⟨↑r - 1 - e, by omega, by omega, by simp only [aperture4r1]; ring⟩
private theorem diff_common {r : ℕ} {k u v x : ℤ} (hu : u ∈ common4r1Positions r k)
    (hv : v ∈ common4r1Positions r k) (h : u - v = x) : x ∈ diffCoarray (common4r1Positions r k) :=
  h ▸ sub_mem_diffCoarray hu hv
private theorem diff_ext_CB {r : ℕ} {k x : ℤ} (b0 q : ℤ)
    (hx : (4 * ↑r + 1) * q + (2 * ↑r + 1) * b0 = x) (hb : 0 ≤ b0 ∧ b0 ≤ ↑r := by omega)
    (hq : 0 ≤ q ∧ q ≤ 2 * ↑r + k - 2 + ↑r - b0 := by omega) :
    x ∈ diffCoarray (common4r1Positions r k) := if hqM : q ≤ 2 * ↑r + k - 2 then
    diff_common (mem_C q) (mem_B (↑r - b0)) (by rw [← hx]; ring)
  else diff_common (mem_D (3 * ↑r + k - 1 - q)) (mem_B (3 * ↑r + k - 2 - q - b0))
    (by rw [← hx]; simp only [aperture4r1]; ring)
private theorem diff_ext_DC {r : ℕ} {k x : ℤ} (d0 q : ℤ)
    (hx : (4 * ↑r + 1) * q + 2 * ↑r * d0 = x) (hd : 0 ≤ d0 ∧ d0 ≤ ↑r := by omega)
    (hq : 0 ≤ q ∧ q ≤ 2 * ↑r + k - 2 + ↑r - d0 := by omega) :
    x ∈ diffCoarray (common4r1Positions r k) := if hqM : q ≤ 2 * ↑r + k - 2 then
    diff_common (mem_D (↑r + 1 - d0)) (mem_C (2 * ↑r + k - 2 - q))
      (by rw [← hx]; simp only [aperture4r1]; ring)
  else diff_common (mem_D (3 * ↑r + k - 1 - q - d0)) (mem_B (3 * ↑r + k - 2 - q))
    (by rw [← hx]; simp only [aperture4r1]; ring)
private theorem cov_small_common4r1 {r : ℕ} {k x : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) (hx1 : 1 ≤ x)
    (hx2 : x ≤ 2 * ↑r ^ 2 + ↑r) (hxr : x ≠ ↑r) : x ∈ diffCoarray (common4r1Positions r k) := by
  set Rz : ℤ := ↑r; set t := x / (2 * Rz); set s := x % (2 * Rz)
  have hdiv : 2 * Rz * t + s = x := Int.mul_ediv_add_emod x (2 * Rz)
  have hs : 0 ≤ s ∧ s < 2 * Rz := ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
  have ht : 0 ≤ t ∧ t ≤ Rz := ⟨Int.ediv_nonneg (by omega) (by omega), by nlinarith⟩
  exact if ht_zero : t = 0 then by
    have hsx : s = x := by rw [← hdiv, ht_zero]; ring
    exact if hsR : s ≤ Rz - 1 then diff_common (mem_A s) (mem_A 0) (by omega)
      else diff_common (mem_E (2 * Rz - s)) (mem_D 1) (by omega)
  else if hs_zero : s = 0 then diff_common (mem_E 0) (mem_D t) (by rw [← hdiv, hs_zero]; ring)
  else if hs_hi : Rz + 1 ≤ s then
    diff_common (mem_E (2 * Rz - s)) (mem_D (t + 1)) (by rw [← hdiv]; ring)
  else if hts : t ≤ s then
    diff_common (mem_B (t - 1)) (mem_A (Rz + t - 1 - s)) (by rw [← hdiv]; ring)
  else if h2s : 2 * s ≤ t then diff_ext_DC (t - 2 * s) s (by rw [← hdiv]; ring)
  else diff_ext_CB (2 * s - t) (t - s) (by rw [← hdiv]; ring)
private theorem cov_large_common4r1 {r : ℕ} {k x : ℤ} (hr : 2 ≤ r)
    (hx1 : aperture4r1 r k - 2 * ↑r ^ 2 - 3 * ↑r ≤ x) (hx2 : x ≤ aperture4r1 r k)
    (hxtop : x ≠ aperture4r1 r k - 2 * ↑r + 1) : x ∈ diffCoarray (common4r1Positions r k) := by
  set Rz : ℤ := ↑r; set y := aperture4r1 r k - x; set t := y / (2 * Rz); set s := y % (2 * Rz)
  have hdiv : 2 * Rz * t + s = y := Int.mul_ediv_add_emod y (2 * Rz)
  have hx_eq : x = aperture4r1 r k - (2 * Rz * t + s) := by omega
  have hs : 0 ≤ s ∧ s < 2 * Rz := ⟨Int.emod_nonneg y (by omega), Int.emod_lt_of_pos y (by omega)⟩
  have ht : 0 ≤ t ∧ t ≤ Rz + 1 := ⟨Int.ediv_nonneg (by omega) (by omega), by nlinarith⟩
  exact if ht_zero : t = 0 then by
    have hsy : s = y := by rw [← hdiv, ht_zero]; ring
    exact if hyR : y ≤ Rz - 1 then diff_common (mem_E 0) (mem_A y) (by omega)
      else diff_common (mem_E (y - (Rz - 1))) (mem_A (Rz - 1)) (by omega)
  else if hsR : s ≤ Rz - 1 then diff_common (mem_D t) (mem_A s) (by rw [hx_eq]; ring)
  else if htw : t - 1 ≤ s - Rz then
    diff_common (mem_E (s - Rz - (t - 1))) (mem_B (t - 1)) (by rw [hx_eq]; ring)
  else diff_common (mem_D (t - 1 - (s - Rz))) (mem_B (s - Rz)) (by rw [hx_eq]; ring)
private theorem cov_mid_common4r1 {r : ℕ} {k x : ℤ} (hr : 2 ≤ r) (hx1 : 2 * ↑r ^ 2 + ↑r + 1 ≤ x)
    (hx2 : x ≤ aperture4r1 r k - 2 * ↑r ^ 2 - 3 * ↑r - 1) :
    x ∈ diffCoarray (common4r1Positions r k) := by
  set c : ℤ := 4 * ↑r + 1; set Q := x / c; set s := x % c; set M : ℤ := 2 * ↑r + k - 2
  have hdiv : c * Q + s = x := Int.mul_ediv_add_emod x c
  have hs : 0 ≤ s ∧ s < c := ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
  have hL : aperture4r1 r k = c * (M + ↑r + 1) + (↑r - 1) := by simp only [aperture4r1, c, M]; ring
  rcases Nat.even_or_odd' r with ⟨u, hru | hru⟩
  · set H : ℤ := ↑u; have hR : (r : ℤ) = 2 * H := by omega
    have hcx : x = (8 * H + 1) * Q + s := by rw [← hdiv]; simp only [c, hR]; ring
    have hQ : H ≤ Q ∧ Q ≤ M + H := ⟨by nlinarith, by nlinarith⟩; rw [hcx]
    exact if h1 : s ≤ H then diff_ext_CB (2 * s) (Q - s) (by rw [hR]; ring)
    else if h2 : s ≤ 3 * H then diff_common (mem_E (3 * H - s)) (mem_C (M - (Q - H)))
      (by simp only [aperture4r1, M, hR]; ring)
    else if h3 : s ≤ 4 * H then diff_ext_DC (8 * H - 2 * s + 1) (Q - 4 * H + s) (by rw [hR]; ring)
    else if h4 : s ≤ 5 * H then
      diff_ext_CB (2 * s - 8 * H - 1) (Q - s + 4 * H + 1) (by rw [hR]; ring)
    else if h5 : s ≤ 7 * H then diff_common (mem_C (Q - H)) (mem_A (7 * H - s)) (by rw [hR]; ring)
    else diff_ext_DC (2 * (8 * H + 1 - s)) (Q - (8 * H + 1 - s) + 1) (by rw [hR]; ring)
      (hq := ⟨by omega, by nlinarith⟩)
  · set H : ℤ := ↑u; have hR : (r : ℤ) = 2 * H + 1 := by omega
    have hcx : x = (8 * H + 5) * Q + s := by rw [← hdiv]; simp only [c, hR]; ring
    have hQ : H ≤ Q ∧ Q ≤ M + H + 1 := ⟨by nlinarith, by nlinarith⟩; rw [hcx]
    by_cases h4 : s ≤ 5 * H + 3
    · have hQ1 : H + 1 ≤ Q := by nlinarith
      exact if h1 : s ≤ H then diff_ext_CB (2 * s) (Q - s) (by rw [hR]; ring)
      else if h2 : s ≤ 3 * H + 1 then
        diff_common (mem_C (Q - H - 1)) (mem_A (3 * H + 1 - s)) (by rw [hR]; ring)
      else by
        have hQ2 : Q ≤ M + H := by nlinarith
        exact if h3 : s ≤ 4 * H + 2 then
          diff_ext_DC (2 * (4 * H + 2 - s) + 1) (Q - (4 * H + 2 - s)) (by rw [hR]; ring)
        else diff_ext_CB (2 * (s - 4 * H - 3) + 1) (Q - (s - 4 * H - 3)) (by rw [hR]; ring)
    · have hQ2 : Q ≤ M + H := by nlinarith
      exact if h5 : s ≤ 7 * H + 4 then diff_common (mem_E (7 * H + 4 - s)) (mem_C (M - (Q - H)))
        (by simp only [aperture4r1, M, hR]; ring)
      else diff_ext_DC (2 * (8 * H + 5 - s)) (Q - (8 * H + 5 - s) + 1) (by rw [hR]; ring)
/-- For `2 ≤ r, -1 ≤ k`, `common4r1Positions r k` covers `[1, L] \ {r, L - 2r + 1}`. -/
theorem mem_diffCoarray_common4r1Positions {r : ℕ} {k x : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 12 * (r : ℤ) ^ 2 + 4 * (r : ℤ) * k + k - 2) (hxr : x ≠ (r : ℤ))
    (hxtop : x ≠ 12 * (r : ℤ) ^ 2 + 4 * (r : ℤ) * k + k - 2 - 2 * (r : ℤ) + 1) :
    x ∈ diffCoarray (common4r1Positions r k) :=
  if hsmall : x ≤ 2 * ↑r ^ 2 + ↑r then cov_small_common4r1 hr hk hx1 hsmall hxr
  else if hlarge : aperture4r1 r k - 2 * ↑r ^ 2 - 3 * ↑r ≤ x then
    cov_large_common4r1 hr hlarge hx2 hxtop
  else cov_mid_common4r1 hr (by omega) (by simp only [aperture4r1] at hlarge ⊢; omega)
private theorem sub_ins_l {S : Finset ℤ} {p a d : ℤ} (ha : a ∈ S)
    (h : p - a = d := by (try unfold aperture4r1); ring) : d ∈ diffCoarray (insert p S) :=
  h ▸ sub_mem_diffCoarray (Finset.mem_insert_self p S) (Finset.mem_insert_of_mem ha)
private theorem sub_ins_r {S : Finset ℤ} {p b d : ℤ} (hb : b ∈ S)
    (h : b - p = d := by (try unfold aperture4r1); ring) : d ∈ diffCoarray (insert p S) :=
  h ▸ sub_mem_diffCoarray (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self p S)
private theorem isHoleFree_of_insert_common4r1 {D : List ℤ} {r : ℕ} {k p : ℤ} (hr : 2 ≤ r)
    (hk : -1 ≤ k) (hmem : D ∈ [new4r1Type1Spacings r k, new4r1Type2Spacings r k,
      new4r1Type3Spacings r k, new4r1Type4Spacings r k, new4r1Type5Spacings r k])
    (hset : sensorFinset D = insert p (common4r1Positions r k))
    (hlag_r : (r : ℤ) ∈ diffCoarray (insert p (common4r1Positions r k)))
    (hlag_top : aperture4r1 r k - 2 * ↑r + 1 ∈ diffCoarray (insert p (common4r1Positions r k))) :
    IsHoleFree (sensorFinset D) (12 * ↑r ^ 2 + 4 * ↑r * k + k - 2) := by
  have hpos := one_le_of_mem_new4r1Spacings hr k D hmem
  have hap := (card_and_aperture_new4r1Spacings hr hk D hmem).2
  refine isHoleFree_of_pos_diffs (zero_mem_sensorFinset D) (fun s hs ↦ ?_) (fun x hx1 hx2 ↦ ?_)
  · obtain ⟨h0, hsum⟩ := bounds_of_mem_sensorFinset (fun x hx ↦ by have := hpos x hx; omega) hs
    rw [← aperture_def, hap] at hsum; exact ⟨h0, hsum⟩
  · rw [hset]; exact if hxr : x = ↑r then hxr ▸ hlag_r
    else if hxtop : x = aperture4r1 r k - 2 * ↑r + 1 then hxtop ▸ hlag_top
    else diffCoarray_mono (Finset.subset_insert _ _)
      (mem_diffCoarray_common4r1Positions hr hk hx1 hx2 hxr hxtop)
/-- For `2 ≤ r` and `-1 ≤ k`, `(4r+1)`-Type 1 is hole-free with aperture `12r^2 + 4rk + k - 2`. -/
theorem isHoleFree_new4r1Type1 {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    IsHoleFree (sensorFinset (new4r1Type1Spacings r k)) (12 * ↑r ^ 2 + 4 * ↑r * k + k - 2) :=
  isHoleFree_of_insert_common4r1 hr hk (by simp)
    ((sensorFinset_new4r1Spacings hr hk).1.trans (new4r1Positions_eq_insert r k).1)
    (sub_ins_r (mem_E 1)) (sub_ins_l (mem_A (↑r - 2)))
/-- For `2 ≤ r` and `-1 ≤ k`, `(4r+1)`-Type 2 is hole-free with aperture `12r^2 + 4rk + k - 2`. -/
theorem isHoleFree_new4r1Type2 {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    IsHoleFree (sensorFinset (new4r1Type2Spacings r k)) (12 * ↑r ^ 2 + 4 * ↑r * k + k - 2) :=
  isHoleFree_of_insert_common4r1 hr hk (by simp)
    ((sensorFinset_new4r1Spacings hr hk).2.1.trans (new4r1Positions_eq_insert r k).2.1)
    (sub_ins_l (mem_A (↑r - 2))) (sub_ins_r (mem_E 1))
/-- For `2 ≤ r` and `-1 ≤ k`, `(4r+1)`-Type 3 is hole-free with aperture `12r^2 + 4rk + k - 2`. -/
theorem isHoleFree_new4r1Type3 {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    IsHoleFree (sensorFinset (new4r1Type3Spacings r k)) (12 * ↑r ^ 2 + 4 * ↑r * k + k - 2) :=
  isHoleFree_of_insert_common4r1 hr hk (by simp)
    ((sensorFinset_new4r1Spacings hr hk).2.2.1.trans (new4r1Positions_eq_insert r k).2.2.1)
    (sub_ins_l (mem_A (↑r - 1))) (sub_ins_r (mem_E 0))
/-- For `3 ≤ r` and `-1 ≤ k`, `(4r+1)`-Type 4 is hole-free with aperture `12r^2 + 4rk + k - 2`. -/
theorem isHoleFree_new4r1Type4 {r : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk : -1 ≤ k) :
    IsHoleFree (sensorFinset (new4r1Type4Spacings r k)) (12 * ↑r ^ 2 + 4 * ↑r * k + k - 2) :=
  isHoleFree_of_insert_common4r1 (by omega) hk (by simp)
    ((sensorFinset_new4r1Spacings (by omega) hk).2.2.2.1.trans
      (new4r1Positions_eq_insert r k).2.2.2.1) (sub_ins_l (mem_A 2)) (sub_ins_r (mem_E (↑r - 3)))
/-- For `2 ≤ r` and `-1 ≤ k`, `(4r+1)`-Type 5 is hole-free with aperture `12r^2 + 4rk + k - 2`. -/
theorem isHoleFree_new4r1Type5 {r : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk : -1 ≤ k) :
    IsHoleFree (sensorFinset (new4r1Type5Spacings r k)) (12 * ↑r ^ 2 + 4 * ↑r * k + k - 2) :=
  isHoleFree_of_insert_common4r1 hr hk (by simp)
    ((sensorFinset_new4r1Spacings hr hk).2.2.2.2.trans (new4r1Positions_eq_insert r k).2.2.2.2)
    (sub_ins_r (mem_E (↑r - 1))) (sub_ins_l (mem_A 0))
/-- At `r = 2, k = 0` (`N = 12, L = 46`), lag `43` is missing so Type 4 is not hole-free. -/
theorem not_isHoleFree_new4r1Type4_two_zero :
    (43 : ℤ) ∉ diffCoarray (sensorFinset (new4r1Type4Spacings 2 0)) ∧
      ¬ IsHoleFree (sensorFinset (new4r1Type4Spacings 2 0)) 46 := by
  have h43 : (43 : ℤ) ∉ diffCoarray (sensorFinset (new4r1Type4Spacings 2 0)) := by
    have hS : List.scanl (· + ·) 0 (new4r1Type4Spacings 2 0) =
        [0, 1, 4, 6, 11, 16, 25, 34, 38, 42, 45, 46] := by simp [new4r1Type4Spacings]
    rw [mem_diffCoarray_iff]; rintro ⟨u, hu, v, hv, huv⟩
    rw [sensorFinset_def, positionsOfSpacings_def, List.mem_toFinset, hS] at hu hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact ⟨h43, fun h ↦ h43 (isHoleFree_iff.mp h ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
/-! ### Theorem 3 (`\label{thm-DOF1}`, Eq. (35)): Uniform DOFs and Redundancy Ratio -/
private theorem uDOF_and_redundancy_4r1 {D : List ℤ} {r N : ℕ} {k : ℤ} (hr : 2 ≤ r)
    (hk1 : -1 ≤ k) (hk2 : k ≤ 4) (hN : (N : ℤ) = 6 * ↑r + k)
    (hmem : D ∈ [new4r1Type1Spacings r k, new4r1Type2Spacings r k, new4r1Type3Spacings r k,
      new4r1Type4Spacings r k, new4r1Type5Spacings r k])
    (hhf : IsHoleFree (sensorFinset D) (12 * ↑r ^ 2 + 4 * ↑r * k + k - 2)) :
    (uDOF (aperture D) : ℚ) = (2 * ↑N ^ 2 - 2 * ↑k ^ 2 + 6 * ↑k - 9) / 3 ∧
      (generalUDOF (sensorFinset D) : ℚ) = (2 * ↑N ^ 2 - 2 * ↑k ^ 2 + 6 * ↑k - 9) / 3 ∧
      redundancyRatio (sensorFinset D).card (aperture D) < 3 / 2 := by
  obtain ⟨hcard, hap⟩ := card_and_aperture_new4r1Spacings hr hk1 D hmem
  have hu : (uDOF (aperture D) : ℚ) = (2 * ↑N ^ 2 - 2 * ↑k ^ 2 + 6 * ↑k - 9) / 3 := by
    rw [hap, uDOF_def]; push_cast; rw [show (N : ℚ) = 6 * r + k by exact_mod_cast hN]; ring
  have hLr : (0 : ℚ) < (aperture4r1 r k : ℚ) := by
    exact_mod_cast show (0 : ℤ) < aperture4r1 r k by simp only [aperture4r1]; nlinarith
  have hineq : 2 * ((sensorFinset D).card : ℚ) * (((sensorFinset D).card : ℚ) - 1) <
      3 * (2 * (aperture4r1 r k : ℚ)) := by
    exact_mod_cast show 2 * ((sensorFinset D).card : ℤ) * (((sensorFinset D).card : ℤ) - 1) <
      3 * (2 * aperture4r1 r k) by rw [hcard]; simp only [aperture4r1]; nlinarith
  exact ⟨hu, by rw [generalUDOF_eq_uDOF ⟨0, zero_mem_sensorFinset D⟩ hhf (by nlinarith), ← hap, hu],
    by rw [redundancyRatio_def, hap, ← aperture4r1, div_lt_iff₀ (by positivity)]; linarith⟩
/-- Exact `uDOF`, `generalUDOF`, and `R < 3 / 2` of `(4r+1)`-Types 1–3, 5 (`2 ≤ r, -1 ≤ k ≤ 4`). -/
theorem uDOF_and_redundancyRatio_new4r1 {r N : ℕ} {k : ℤ} (hr : 2 ≤ r) (hk1 : -1 ≤ k)
    (hk2 : k ≤ 4) (hN : (N : ℤ) = 6 * (r : ℤ) + k) :
    ∀ D ∈ [new4r1Type1Spacings r k, new4r1Type2Spacings r k, new4r1Type3Spacings r k,
        new4r1Type5Spacings r k],
      (uDOF (aperture D) : ℚ) = (2 * (N : ℚ) ^ 2 - 2 * (k : ℚ) ^ 2 + 6 * (k : ℚ) - 9) / 3 ∧
        (generalUDOF (sensorFinset D) : ℚ) =
          (2 * (N : ℚ) ^ 2 - 2 * (k : ℚ) ^ 2 + 6 * (k : ℚ) - 9) / 3 ∧
        redundancyRatio (sensorFinset D).card (aperture D) < 3 / 2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro D (rfl | rfl | rfl | rfl)
  exacts [uDOF_and_redundancy_4r1 hr hk1 hk2 hN (by simp) (isHoleFree_new4r1Type1 hr hk1),
    uDOF_and_redundancy_4r1 hr hk1 hk2 hN (by simp) (isHoleFree_new4r1Type2 hr hk1),
    uDOF_and_redundancy_4r1 hr hk1 hk2 hN (by simp) (isHoleFree_new4r1Type3 hr hk1),
    uDOF_and_redundancy_4r1 hr hk1 hk2 hN (by simp) (isHoleFree_new4r1Type5 hr hk1)]
/-- Exact `uDOF`, `generalUDOF`, and `R < 3 / 2` for `(4r+1)`-Type 4 (`3 ≤ r`, `-1 ≤ k ≤ 4`). -/
theorem uDOF_and_redundancyRatio_new4r1Type4 {r N : ℕ} {k : ℤ} (hr : 3 ≤ r) (hk1 : -1 ≤ k)
    (hk2 : k ≤ 4) (hN : (N : ℤ) = 6 * (r : ℤ) + k) :
    (uDOF (aperture (new4r1Type4Spacings r k)) : ℚ) =
        (2 * (N : ℚ) ^ 2 - 2 * (k : ℚ) ^ 2 + 6 * (k : ℚ) - 9) / 3 ∧
      (generalUDOF (sensorFinset (new4r1Type4Spacings r k)) : ℚ) =
        (2 * (N : ℚ) ^ 2 - 2 * (k : ℚ) ^ 2 + 6 * (k : ℚ) - 9) / 3 ∧
      redundancyRatio (sensorFinset (new4r1Type4Spacings r k)).card
        (aperture (new4r1Type4Spacings r k)) < 3 / 2 :=
  uDOF_and_redundancy_4r1 (by omega) hk1 hk2 hN (by simp) (isHoleFree_new4r1Type4 hr hk1)
/-- Quotient parameter `r = (N + 1) / 6` decomposing `N = 6r + k` with `-1 ≤ k ≤ 4`. -/
def modOneR (N : ℕ) : ℕ := (N + 1) / 6
theorem modOneR_def (N : ℕ) : modOneR N = (N + 1) / 6 := by rfl
/-- Remainder parameter `k = N - 6r ∈ [-1, 4]` for `(4r+1)`-Type arrays. -/
def modOneK (N : ℕ) : ℤ := (N : ℤ) - 6 * (modOneR N : ℤ)
theorem modOneK_def (N : ℕ) : modOneK N = (N : ℤ) - 6 * (modOneR N : ℤ) := by rfl
/-- Decomposition identity `6 * modOneR N + modOneK N = N` and remainder bounds `[-1, 4]`. -/
theorem modOneK_bounds (N : ℕ) : 6 * (modOneR N : ℤ) + modOneK N = (N : ℤ) ∧
    -1 ≤ modOneK N ∧ modOneK N ≤ 4 := by simp only [modOneK, modOneR]; omega
/-- As `N → ∞`, the redundancy ratio converges to `3 / 2` for all five `(4r+1)`-Type families. -/
theorem tendsto_redundancyRatio_new4r1 :
    ∀ f ∈ [new4r1Type1Spacings, new4r1Type2Spacings, new4r1Type3Spacings, new4r1Type4Spacings,
        new4r1Type5Spacings], Filter.Tendsto (fun N : ℕ ↦ (redundancyRatio
          (sensorFinset (f (modOneR N) (modOneK N))).card
          (aperture (f (modOneR N) (modOneK N))) : ℝ)) Filter.atTop (nhds (3 / 2 : ℝ)) := by
  have hb : ∀ N : ℕ, 11 ≤ N →
      0 ≤ (3 / 2 : ℝ) - (redundancyRatio N (aperture4r1 (modOneR N) (modOneK N)) : ℝ) ∧
        (3 / 2 : ℝ) - (redundancyRatio N (aperture4r1 (modOneR N) (modOneK N)) : ℝ) ≤ 3 / N := by
    intro N hN; obtain ⟨h6r_i, hk1, hk2⟩ := modOneK_bounds N
    set L : ℝ := (aperture4r1 (modOneR N) (modOneK N) : ℝ)
    have hbds : (2 : ℝ) ≤ modOneR N ∧ (-1 : ℝ) ≤ modOneK N ∧ (modOneK N : ℝ) ≤ 4 ∧ (11 : ℝ) ≤ N :=
      ⟨mod_cast show 2 ≤ modOneR N by rw [modOneR]; omega, mod_cast hk1, mod_cast hk2, mod_cast hN⟩
    have h6r : (N : ℝ) = 6 * modOneR N + modOneK N := by exact_mod_cast h6r_i.symm
    have h6L : 6 * L = 2 * (N : ℝ) ^ 2 - 2 * (modOneK N : ℝ) ^ 2 + 6 * (modOneK N : ℝ) - 12 := by
      simp only [L, aperture4r1]; push_cast; rw [h6r]; ring
    have hLr : (0 : ℝ) < L := by nlinarith
    have hsub : (3 / 2 : ℝ) - (redundancyRatio N (aperture4r1 (modOneR N) (modOneK N)) : ℝ) =
        (3 * L - (N : ℝ) * ((N : ℝ) - 1)) / (2 * L) := by
      rw [redundancyRatio_def]; push_cast; change 3 / 2 - (N : ℝ) * ((N : ℝ) - 1) / (2 * L) = _
      field_simp [show (2 : ℝ) * L ≠ 0 by positivity]
    rw [hsub]; exact ⟨div_nonneg (by nlinarith) (by positivity),
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)⟩
  have hcore : Filter.Tendsto (fun N ↦ ↑(redundancyRatio N (aperture4r1 (modOneR N) (modOneK N))))
      Filter.atTop (nhds (3 / 2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (3 / 2 : ℝ))).sub (squeeze_zero'
      (Filter.eventually_atTop.mpr ⟨11, fun N hN ↦ (hb N hN).1⟩)
      (Filter.eventually_atTop.mpr ⟨11, fun N hN ↦ (hb N hN).2⟩)
      (tendsto_const_div_atTop_nhds_zero_nat 3))
  intro f hf; refine hcore.congr' (Filter.eventually_atTop.mpr ⟨11, fun N hN ↦ ?_⟩)
  dsimp only; set rN := modOneR N; set kN := modOneK N
  have hr : 2 ≤ rN := by simp only [rN, modOneR]; omega
  obtain ⟨h6r, hk1, _⟩ := modOneK_bounds N; have hmem : f rN kN ∈ [new4r1Type1Spacings rN kN,
      new4r1Type2Spacings rN kN, new4r1Type3Spacings rN kN, new4r1Type4Spacings rN kN,
      new4r1Type5Spacings rN kN] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨hcard, hap⟩ := card_and_aperture_new4r1Spacings hr hk1 _ hmem
  rw [show (sensorFinset (f rN kN)).card = N by omega, hap, ← aperture4r1]
/-! ### Theorem 4 (`\label{mutual1}`, Eqs. (36)–(40)): Co-array Weights and Counterexamples -/
private def partW (X : List ℤ) : ℕ × ℕ × ℕ := (X.count 1, X.count 2 + countAdjPairs 1 1 X,
  X.count 3 + countAdjPairs 1 2 X + countAdjPairs 2 1 X + countAdjTriples 1 1 1 X)
private def stepW (x y z : ℤ) : ℕ × ℕ × ℕ := (if x = 1 then 1 else 0,
  (if x = 2 then 1 else 0) + (if x = 1 ∧ y = 1 then 1 else 0), (if x = 3 then 1 else 0) +
    (if x = 1 ∧ y = 2 then 1 else 0) + (if x = 2 ∧ y = 1 then 1 else 0) +
    if x = 1 ∧ y = 1 ∧ z = 1 then 1 else 0)
private theorem partW_cons3 (x y z : ℤ) (xs : List ℤ) :
    partW (x :: y :: z :: xs) = stepW x y z + partW (y :: z :: xs) := by
  simp only [partW, stepW, List.count_cons, beq_iff_eq, countAdjPairs_cons_cons,
    countAdjTriples_cons_cons_cons, Prod.mk_add_mk, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
private theorem partW_cons_ge4 {m : ℤ} (hm : 4 ≤ m) (s : List ℤ) : partW (m :: s) = partW s := by
  rcases s with _ | ⟨y, _ | ⟨z, rest⟩⟩ <;> simp only [partW, List.count_cons, beq_iff_eq,
    eq_false (by omega : m ≠ 1), eq_false (by omega : m ≠ 2), eq_false (by omega : m ≠ 3),
    countAdjPairs_cons_cons, countAdjPairs_singleton, countAdjPairs_nil,
    countAdjTriples_cons_cons_cons, countAdjTriples_pair, countAdjTriples_singleton,
    countAdjTriples_nil, false_and, ↓reduceIte, zero_add, add_zero]
private theorem partW_ge4_append {M B : List ℤ} (hM : ∀ x ∈ M, 4 ≤ x) :
    partW (M ++ B) = partW B := by
  induction M with | nil => rfl | cons m M' ih =>
    rw [List.cons_append, partW_cons_ge4 (hM m List.mem_cons_self),
      ih fun x hx ↦ hM x (List.mem_cons_of_mem m hx)]
private theorem partW_split {m₁ m₂ : ℤ} (hm₁ : 4 ≤ m₁) (hm₂ : 4 ≤ m₂) (A : List ℤ)
    {M B : List ℤ} (hM : ∀ x ∈ M, 4 ≤ x) :
    partW (A ++ (m₁ :: m₂ :: M) ++ B) = partW A + partW B := by
  have hT : partW (m₁ :: m₂ :: (M ++ B)) = partW B :=
    partW_ge4_append (List.forall_mem_cons.mpr ⟨hm₁, List.forall_mem_cons.mpr ⟨hm₂, hM⟩⟩)
  rw [List.append_assoc, List.cons_append, List.cons_append]; induction A with
  | nil => rw [List.nil_append, hT]; simp [partW]
  | cons x A' ih =>
    rcases A' with _ | ⟨y, _ | ⟨z, A''⟩⟩
    · rw [List.cons_append, List.nil_append, partW_cons3, hT]; congr 1; simp only [partW, stepW,
        List.count_cons, List.count_nil, beq_iff_eq, eq_false (by omega : m₁ ≠ 1),
        eq_false (by omega : m₁ ≠ 2), and_false, false_and, ↓reduceIte, countAdjPairs_singleton,
        countAdjTriples_singleton, add_zero, zero_add]
    · rw [List.cons_append, List.cons_append, List.nil_append, partW_cons3, partW_cons3, hT,
        ← add_assoc]; congr 1; simp only [partW, stepW, List.count_cons, List.count_nil,
        beq_iff_eq, eq_false (by omega : m₁ ≠ 1), eq_false (by omega : m₁ ≠ 2), and_false,
        false_and, ↓reduceIte, countAdjPairs_cons_cons, countAdjPairs_singleton,
        countAdjTriples_pair, Prod.mk_add_mk, Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
    · simp only [List.cons_append] at ih ⊢; rw [partW_cons3, ih, partW_cons3, add_assoc]
private theorem weights_gen4r1 {r : ℕ} {k : ℤ} {D L R : List ℤ} (hr : 2 ≤ r)
    (hD : D = gen4r1 r k L R) (hL : ∀ x ∈ L, 1 ≤ x) (hR : ∀ x ∈ R, 1 ≤ x) :
    (weight (sensorFinset D) 1, weight (sensorFinset D) 2, weight (sensorFinset D) 3) =
      partW (List.replicate (r - 1) 1 ++ L) + partW (R ++ List.replicate (r - 1) 1) := by
  have hpos := one_le_gen4r1 hr hD hL hR; set m₀ : ℤ := 2 * ↑r + 1
  have hrep : List.replicate r m₀ = m₀ :: m₀ :: List.replicate (r - 2) m₀ := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hr; simp [List.replicate_succ]
  set M' := List.replicate (r - 2) m₀ ++ List.replicate (2 * ↑r + k - 2).toNat (4 * (r : ℤ) + 1) ++
    List.replicate r (2 * (r : ℤ))
  have hM' : ∀ x ∈ M', 4 ≤ x := fun x hx ↦ by
    simp only [M', m₀, List.mem_append, List.mem_replicate] at hx
    rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
  have hsplit : gen4r1 r k L R = (List.replicate (r - 1) 1 ++ L) ++ (m₀ :: m₀ :: M') ++
      (R ++ List.replicate (r - 1) 1) := by simp [gen4r1, m₀, M', hrep, List.append_assoc]
  rw [weight_sensorFinset_one hpos, weight_sensorFinset_two hpos, weight_sensorFinset_three hpos]
  change partW D = _; rw [hD, hsplit]; exact partW_split (by omega) (by omega) _ hM'
private theorem counts_replicate_one (m : ℕ) : (List.replicate m (1 : ℤ)).count 1 = m ∧
    (List.replicate m (1 : ℤ)).count 2 = 0 ∧ (List.replicate m (1 : ℤ)).count 3 = 0 := by
  induction m with | zero => simp | succ m ih => simp [List.replicate_succ, ih]
private theorem partW_rep {r : ℕ} (hr : 3 ≤ r) :
    partW (List.replicate (r - 1) 1) = (r - 1, r - 2, r - 3) := by
  obtain ⟨hc1, hc2, hc3⟩ := counts_replicate_one (r - 1); simp only [partW, hc1, hc2, hc3,
    countAdjPairs_replicate, countAdjTriples_replicate, show ((1 : ℤ) = 2) = False by decide,
    and_self, and_false, false_and, ↓reduceIte, zero_add, Prod.mk.injEq]
  exact ⟨trivial, by omega, by omega⟩
private theorem partW_left {r : ℕ} (hr : 3 ≤ r) {L : List ℤ}
    (hL : (∃ x, L = [x] ∧ 3 ≤ x) ∨ (∃ x y, L = [x, y] ∧ 3 ≤ x ∧ 4 ≤ y)) :
    partW (List.replicate (r - 1) 1 ++ L) = (r - 1, r - 2, r - 3 + L.count 3) := by
  obtain ⟨hc1, hc2, hc3⟩ := counts_replicate_one (r - 1); simp only [partW, List.count_append, hc1,
    hc2, hc3, zero_add, countAdjPairs_replicate_append 1 1 1 (m := r - 1) (by omega) L,
    countAdjPairs_replicate_append 1 2 1 (m := r - 1) (by omega) L,
    countAdjPairs_replicate_append 2 1 1 (m := r - 1) (by omega) L,
    countAdjTriples_replicate_append 1 1 1 1 (m := r - 1) (by omega) L, Prod.mk.injEq]
  rcases hL with ⟨x, rfl, hx⟩ | ⟨x, y, rfl, hx, hy⟩ <;>
    simp only [List.count_cons, List.count_nil, beq_iff_eq, countAdjPairs_cons_cons,
      countAdjPairs_singleton, countAdjTriples_cons_cons_cons, countAdjTriples_pair,
      show ((1 : ℤ) = 2) = False by decide, and_self, and_false, false_and, ↓reduceIte] <;>
    exact ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩
private theorem weights_leftPair {r : ℕ} {k a b : ℤ} {D : List ℤ} (hr : 3 ≤ r) (ha : 3 ≤ a)
    (hb : 4 ≤ b) (hD : D = gen4r1 r k [a, b] [(r : ℤ) + 1]) :
    (weight (sensorFinset D) 1, weight (sensorFinset D) 2, weight (sensorFinset D) 3) =
      (2 * r - 2, 2 * r - 4, 2 * r - 6 + if a = 3 then 1 else 0) := by
  rw [weights_gen4r1 (by omega) hD
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> omega)
      (by simp only [List.mem_singleton]; omega), partW_left hr (Or.inr ⟨a, b, rfl, ha, hb⟩),
    List.singleton_append, partW_cons_ge4 (by omega), partW_rep hr]
  simp only [Prod.mk_add_mk, Prod.mk.injEq, List.count_cons, List.count_nil, beq_iff_eq]
  exact ⟨by omega, by omega, by split_ifs <;> omega⟩
/-- Weights `(2r - 2, 2r - 3, 2r - 5)` at lags `1, 2, 3` of `(4r+1)`-Type 1 (`5 ≤ r`, any `k`). -/
theorem weights_new4r1Type1 {r : ℕ} (hr : 5 ≤ r) (k : ℤ) : (weight
    (sensorFinset (new4r1Type1Spacings r k)) 1, weight (sensorFinset (new4r1Type1Spacings r k)) 2,
    weight (sensorFinset (new4r1Type1Spacings r k)) 3) = (2 * r - 2, 2 * r - 3, 2 * r - 5) := by
  have hrep : List.replicate (r - 1) (1 : ℤ) = 1 :: 1 :: List.replicate (r - 3) 1 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hr; simp [List.replicate_succ]
  rw [weights_gen4r1 (by omega) (type1_gen r k) (by simp only [List.mem_singleton]; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> omega),
    partW_left (by omega) (Or.inl ⟨_, rfl, by omega⟩)]
  change _ + partW (((r : ℤ) - 1) :: 2 :: List.replicate (r - 1) 1) = _
  rw [partW_cons_ge4 (by omega), hrep, partW_cons3, ← hrep, partW_rep (by omega)]; simp only [stepW,
    List.count_cons, List.count_nil, beq_iff_eq, ↓reduceIte, show ((2 : ℤ) = 1) = False by decide,
    show ((2 : ℤ) = 3) = False by decide, eq_false (by omega : 2 * (r : ℤ) + 1 ≠ 3), false_and,
    true_and, Prod.mk_add_mk, Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
/-- Weights `(2r - 2, 2r - 4, 2r - 6)` at lags `1, 2, 3` of `(4r+1)`-Type 2 (`5 ≤ r`, any `k`). -/
theorem weights_new4r1Type2 {r : ℕ} (hr : 5 ≤ r) (k : ℤ) : (weight
    (sensorFinset (new4r1Type2Spacings r k)) 1, weight (sensorFinset (new4r1Type2Spacings r k)) 2,
    weight (sensorFinset (new4r1Type2Spacings r k)) 3) = (2 * r - 2, 2 * r - 4, 2 * r - 6) := by
  rw [weights_leftPair (D := new4r1Type2Spacings r k) (k := k) (a := (r : ℤ) - 1)
    (b := (r : ℤ) + 2) (by omega) (by omega) (by omega) rfl]
  simp only [eq_false (by omega : (r : ℤ) - 1 ≠ 3), ↓reduceIte, add_zero]
/-- Weights `(2r - 2, 2r - 4, 2r - 6)` at lags `1, 2, 3` of `(4r+1)`-Type 3 (`4 ≤ r`, any `k`). -/
theorem weights_new4r1Type3 {r : ℕ} (hr : 4 ≤ r) (k : ℤ) : (weight
    (sensorFinset (new4r1Type3Spacings r k)) 1, weight (sensorFinset (new4r1Type3Spacings r k)) 2,
    weight (sensorFinset (new4r1Type3Spacings r k)) 3) = (2 * r - 2, 2 * r - 4, 2 * r - 6) := by
  rw [weights_leftPair (D := new4r1Type3Spacings r k) (k := k) (a := (r : ℤ))
    (b := (r : ℤ) + 1) (by omega) (by omega) (by omega) rfl]
  simp only [eq_false (by omega : (r : ℤ) ≠ 3), ↓reduceIte, add_zero]
/-- Weights `(2r - 2, 2r - 4, 2r - 5)` at lags `1, 2, 3` of `(4r+1)`-Type 4 (`3 ≤ r`, any `k`). -/
theorem weights_new4r1Type4 {r : ℕ} (hr : 3 ≤ r) (k : ℤ) : (weight
    (sensorFinset (new4r1Type4Spacings r k)) 1, weight (sensorFinset (new4r1Type4Spacings r k)) 2,
    weight (sensorFinset (new4r1Type4Spacings r k)) 3) = (2 * r - 2, 2 * r - 4, 2 * r - 5) := by
  rw [weights_leftPair (D := new4r1Type4Spacings r k) (k := k) (a := 3) (b := 2 * (r : ℤ) - 2)
    hr le_rfl (by omega) rfl]; simp only [↓reduceIte, Prod.mk.injEq, true_and]; omega
/-- Weights `(2r - 1, 2r - 4, 2r - 6)` at lags `1, 2, 3` of `(4r+1)`-Type 5 (`4 ≤ r`, any `k`). -/
theorem weights_new4r1Type5 {r : ℕ} (hr : 4 ≤ r) (k : ℤ) : (weight
    (sensorFinset (new4r1Type5Spacings r k)) 1, weight (sensorFinset (new4r1Type5Spacings r k)) 2,
    weight (sensorFinset (new4r1Type5Spacings r k)) 3) = (2 * r - 1, 2 * r - 4, 2 * r - 6) := by
  have hrep : List.replicate (r - 1) (1 : ℤ) = 1 :: List.replicate (r - 2) 1 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hr; simp [List.replicate_succ]
  rw [weights_gen4r1 (by omega) (type5_gen r k) (by simp only [List.mem_singleton]; omega)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> omega),
    partW_left (by omega) (Or.inl ⟨_, rfl, by omega⟩)]
  change _ + partW (1 :: (r : ℤ) :: List.replicate (r - 1) 1) = _
  rw [hrep, partW_cons3, ← hrep, partW_cons_ge4 (by omega), partW_rep (by omega)]; simp only [stepW,
    List.count_cons, List.count_nil, beq_iff_eq, ↓reduceIte, show ((1 : ℤ) = 2) = False by decide,
    show ((1 : ℤ) = 3) = False by decide, eq_false (by omega : (r : ℤ) ≠ 1),
    eq_false (by omega : (r : ℤ) ≠ 2), eq_false (by omega : 2 * (r : ℤ) + 1 ≠ 3), and_false,
    false_and, Prod.mk_add_mk, Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
private theorem map_weights_gen4r1 (r : ℕ) (k : ℤ) (w₁ w₂ w₃ : ℕ) {D L R : List ℤ}
    (hD : D = gen4r1 r k L R) (hr : 2 ≤ r := by omega) (hL : ∀ x ∈ L, 1 ≤ x := by simp)
    (hR : ∀ x ∈ R, 1 ≤ x := by simp)
    (heval : partW (List.replicate (r - 1) 1 ++ L) + partW (R ++ List.replicate (r - 1) 1) =
      (w₁, w₂, w₃) := by simp [partW, List.replicate_succ]) :
    List.map (weight (sensorFinset D)) [1, 2, 3] = [w₁, w₂, w₃] := by
  simpa only [List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq, and_true] using
    (weights_gen4r1 hr hD hL hR).trans heval
/-- Small-`r` boundary weights `[\omega(1), \omega(2), \omega(3)]` for `(4r+1)`-Types 1–3, 5. -/
theorem weights_new4r1_small (k : ℤ) :
    List.map (weight (sensorFinset (new4r1Type1Spacings 2 k))) [1, 2, 3] = [3, 1, 2] ∧
    List.map (weight (sensorFinset (new4r1Type1Spacings 3 k))) [1, 2, 3] = [4, 4, 1] ∧
    List.map (weight (sensorFinset (new4r1Type1Spacings 4 k))) [1, 2, 3] = [6, 5, 4] ∧
    List.map (weight (sensorFinset (new4r1Type2Spacings 2 k))) [1, 2, 3] = [3, 1, 1] ∧
    List.map (weight (sensorFinset (new4r1Type2Spacings 3 k))) [1, 2, 3] = [4, 3, 1] ∧
    List.map (weight (sensorFinset (new4r1Type2Spacings 4 k))) [1, 2, 3] = [6, 4, 3] ∧
    List.map (weight (sensorFinset (new4r1Type3Spacings 2 k))) [1, 2, 3] = [2, 1, 3] ∧
    List.map (weight (sensorFinset (new4r1Type3Spacings 3 k))) [1, 2, 3] = [4, 2, 1] ∧
    List.map (weight (sensorFinset (new4r1Type5Spacings 2 k))) [1, 2, 3] = [3, 1, 2] ∧
    List.map (weight (sensorFinset (new4r1Type5Spacings 3 k))) [1, 2, 3] = [5, 2, 1] :=
  ⟨map_weights_gen4r1 2 k 3 1 2 (type1_gen 2 k), map_weights_gen4r1 3 k 4 4 1 (type1_gen 3 k),
    map_weights_gen4r1 4 k 6 5 4 (type1_gen 4 k), map_weights_gen4r1 2 k 3 1 1 rfl,
    map_weights_gen4r1 3 k 4 3 1 rfl, map_weights_gen4r1 4 k 6 4 3 rfl,
    map_weights_gen4r1 2 k 2 1 3 rfl, map_weights_gen4r1 3 k 4 2 1 rfl,
    map_weights_gen4r1 2 k 3 1 2 (type5_gen 2 k), map_weights_gen4r1 3 k 5 2 1 (type5_gen 3 k)⟩
/-- Weight evaluations and inequalities at `r ∈ {3, 4, 5}, k = 0` for `(4r+1)`-Types 1–3, 5. -/
theorem counterexamples_weight_new4r1 :
    (weight (sensorFinset (new4r1Type1Spacings 3 0)) 2 = 4 ∧
      weight (sensorFinset (new4r1Type1Spacings 3 0)) 2 ≠ 2 * 3 - 4 ∧
      weight (sensorFinset (new4r1Type1Spacings 3 0)) 3 = 1 ∧
      weight (sensorFinset (new4r1Type1Spacings 3 0)) 3 ≠ 2 * 3 - 6) ∧
    (weight (sensorFinset (new4r1Type1Spacings 5 0)) 2 = 7 ∧
      weight (sensorFinset (new4r1Type1Spacings 5 0)) 2 ≠ 2 * 5 - 4 ∧
      weight (sensorFinset (new4r1Type1Spacings 5 0)) 3 = 5 ∧
      weight (sensorFinset (new4r1Type1Spacings 5 0)) 3 ≠ 2 * 5 - 6) ∧
    (weight (sensorFinset (new4r1Type2Spacings 3 0)) 2 = 3 ∧
      weight (sensorFinset (new4r1Type2Spacings 3 0)) 2 ≠ 2 * 3 - 4 ∧
      weight (sensorFinset (new4r1Type2Spacings 4 0)) 3 = 3 ∧
      weight (sensorFinset (new4r1Type2Spacings 4 0)) 3 ≠ 2 * 4 - 6) ∧
    (weight (sensorFinset (new4r1Type3Spacings 3 0)) 3 = 1 ∧
      weight (sensorFinset (new4r1Type3Spacings 3 0)) 3 ≠ 2 * 3 - 6) ∧
    (weight (sensorFinset (new4r1Type5Spacings 3 0)) 3 = 1 ∧
      weight (sensorFinset (new4r1Type5Spacings 3 0)) 3 ≠ 2 * 3 - 6) := by
  have hs := weights_new4r1_small 0; have h15 := weights_new4r1Type1 (le_refl 5) 0
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, Prod.mk.injEq] at hs h15; omega
end Papers.arxiv_2208_05263
