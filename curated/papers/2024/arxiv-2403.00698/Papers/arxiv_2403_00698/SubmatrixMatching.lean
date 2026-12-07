module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper, "Path
   Tracking using Echoes in an Unknown Environment: the Issue of Symmetries and How to Break
   Them", arXiv:2403.00698, https://arxiv.org/abs/2403.00698. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2403_00698.CayleyMenger
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Submatrix Matching Algorithm and Complexity

Formalization of Algorithm `aMatch`, Theorem `tMatch`, and Remark `rMatch` from Section 5 of
Mireille Boutin and Gregor Kemper, *Path Tracking using Echoes in an Unknown Environment: the
Issue of Symmetries and How to Break Them* (`arXiv:2403.00698`), under standard Lean axioms.

## Main Definitions and Results

* `IsMatchingSubmatrix` and `IsPrefixMatchingSubmatrix`: matching principal `r × r` submatrices
  with bordered rank `r - 1`, and the prefix-hereditary bordered-rank strengthening checked by
  Algorithm `aMatch` (`isPrefixMatchingSubmatrix_iff_of_sqDistMatrix` equates them for Euclidean
  squared-distance matrices).
* `matchSubmatricesRun`, `matchSubmatrices`, `isAdmissibleJ`, `matchComparisons`, `matchRankOps`:
  Steps (1)–(10) of Algorithm `aMatch` with state trace and comparison / rank-operation counts.
* `matchSubmatrices_sound`, `matchSubmatrices_isSome_iff`, `matchSubmatrices_correct_euclidean`:
  termination, soundness, prefix-hereditary completeness on symmetric matrices, and repaired
  Euclidean completeness.
* `nonEuclideanCounterexampleMatrix` and `tMatch_counterexample_non_euclidean`: symmetric `3 × 3`
  matrix `[[0, 0, 1], [0, 0, 2], [1, 2, 0]]` witnessing the non-Euclidean completeness erratum.
* `matchComparisons_le`, `matchRankOps_le`, `matchTrace_length_le`, `matchTotalOps_bigO`,
  `card_admissibleMatchPairs`, and `matchTotalOps_four_le_pow_five`: `O(m^r n + m^2 n^2)`
  complexity under distinct strictly upper-triangular entries of `B`, plus Remark `rMatch` at
  `r = 4` (`O((max m n)^5)` versus `m.choose 4 * n.descFactorial 4` naive candidate pairs).
-/

namespace Papers.arxiv_2403_00698

public section

/-! ### Specification Predicates -/

/-- Index maps `(idxI, idxJ)` witness a matching principal `r × r` submatrix of `A` and `B`
with full bordered rank `r - 1`. -/
def IsMatchingSubmatrix {m n r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (idxI : Fin r → Fin m) (idxJ : Fin r → Fin n) : Prop :=
  StrictMono idxI ∧ Function.Injective idxJ ∧
    A.submatrix idxI idxI = B.submatrix idxJ idxJ ∧
    borderedRank (A.submatrix idxI idxI) = r - 1

/-- Definitional unfolding of `IsMatchingSubmatrix`. -/
theorem IsMatchingSubmatrix_def {m n r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (idxI : Fin r → Fin m) (idxJ : Fin r → Fin n) :
    IsMatchingSubmatrix A B idxI idxJ = (StrictMono idxI ∧ Function.Injective idxJ ∧
      A.submatrix idxI idxI = B.submatrix idxJ idxJ ∧
      borderedRank (A.submatrix idxI idxI) = r - 1) := by rfl

@[simp, grind =]
theorem isMatchingSubmatrix_iff {m n r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (idxI : Fin r → Fin m) (idxJ : Fin r → Fin n) :
    IsMatchingSubmatrix A B idxI idxJ ↔ StrictMono idxI ∧ Function.Injective idxJ ∧
      A.submatrix idxI idxI = B.submatrix idxJ idxJ ∧
      borderedRank (A.submatrix idxI idxI) = r - 1 := by rw [IsMatchingSubmatrix_def]

/-- Strengthening of `IsMatchingSubmatrix` requiring every leading `k × k` principal submatrix
(`1 ≤ k ≤ r`) to have full bordered rank `k - 1`. -/
def IsPrefixMatchingSubmatrix {m n r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (idxI : Fin r → Fin m) (idxJ : Fin r → Fin n) : Prop :=
  IsMatchingSubmatrix A B idxI idxJ ∧
    ∀ (k : ℕ), 1 ≤ k → ∀ (hkr : k ≤ r),
      borderedRank (A.submatrix (fun ν : Fin k ↦ idxI ⟨ν.1, lt_of_lt_of_le ν.2 hkr⟩)
        (fun ν : Fin k ↦ idxI ⟨ν.1, lt_of_lt_of_le ν.2 hkr⟩)) = k - 1

/-- Definitional unfolding of `IsPrefixMatchingSubmatrix`. -/
theorem IsPrefixMatchingSubmatrix_def {m n r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (idxI : Fin r → Fin m) (idxJ : Fin r → Fin n) :
    IsPrefixMatchingSubmatrix A B idxI idxJ = (IsMatchingSubmatrix A B idxI idxJ ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ (hkr : k ≤ r),
        borderedRank (A.submatrix (fun ν : Fin k ↦ idxI ⟨ν.1, lt_of_lt_of_le ν.2 hkr⟩)
          (fun ν : Fin k ↦ idxI ⟨ν.1, lt_of_lt_of_le ν.2 hkr⟩)) = k - 1) := by rfl

@[simp, grind =]
theorem isPrefixMatchingSubmatrix_iff {m n r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (idxI : Fin r → Fin m) (idxJ : Fin r → Fin n) :
    IsPrefixMatchingSubmatrix A B idxI idxJ ↔ IsMatchingSubmatrix A B idxI idxJ ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ (hkr : k ≤ r),
        borderedRank (A.submatrix (fun ν : Fin k ↦ idxI ⟨ν.1, lt_of_lt_of_le ν.2 hkr⟩)
          (fun ν : Fin k ↦ idxI ⟨ν.1, lt_of_lt_of_le ν.2 hkr⟩)) = k - 1 := by
  rw [IsPrefixMatchingSubmatrix_def]

/-- For a Euclidean squared-distance matrix, full bordered rank is hereditary on every leading
principal submatrix, so `IsPrefixMatchingSubmatrix` coincides with `IsMatchingSubmatrix`. -/
theorem isPrefixMatchingSubmatrix_iff_of_sqDistMatrix {m n r : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : Fin m → V)
    (B : Matrix (Fin n) (Fin n) ℝ) (idxI : Fin r → Fin m) (idxJ : Fin r → Fin n) :
    IsPrefixMatchingSubmatrix (sqDistMatrix v) B idxI idxJ ↔
      IsMatchingSubmatrix (sqDistMatrix v) B idxI idxJ := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun k hk hkr ↦ ?_⟩⟩
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hv : borderedRank (sqDistMatrix (v ∘ idxI)) = r' := by
    simpa [sqDistMatrix_submatrix] using h.2.2.2
  rw [sqDistMatrix_submatrix]
  exact borderedRank_sqDistMatrix_comp_eq_of_injective hv fun a b hab ↦
    Fin.ext (by simpa using congrArg Fin.val hab)

/-! ### Lexicographic Ranking of Backtracking States -/

private def matchBase (m n : ℕ) : ℕ := max m (n + 1) + 2

private def lexRank (base : ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | 0, _ | _ + 1, [] => 0
  | r + 1, (i, j) :: rest => ((i + 1) * base + (j + 1)) * base ^ (2 * r) + lexRank base r rest

private lemma lexRank_nil (base r : ℕ) : lexRank base r [] = 0 := by cases r <;> rfl

private lemma lexRank_singleton (base t i j : ℕ) :
    lexRank base (t + 1) [(i, j)] = ((i + 1) * base + (j + 1)) * base ^ (2 * t) := by
  simp [lexRank, lexRank_nil]

private lemma lexRank_append (base : ℕ) :
    ∀ {r : ℕ} {p q : List (ℕ × ℕ)}, p.length ≤ r →
      lexRank base r (p ++ q) = lexRank base r p + lexRank base (r - p.length) q
  | r, [], q, _ => by simp [lexRank_nil]
  | 0, _ :: _, _, hp => by simp at hp
  | r + 1, (i, j) :: p', q, hp => by
    simp only [List.length_cons] at hp
    simp only [List.cons_append, lexRank, List.length_cons, Nat.succ_sub_succ_eq_sub]
    rw [lexRank_append base (by omega), add_assoc]

private lemma lexRank_lt_pow {base : ℕ} (hb : 1 ≤ base) :
    ∀ {r : ℕ} {st : List (ℕ × ℕ)},
      (∀ p ∈ st, p.1 + 1 < base ∧ p.2 + 1 < base) → lexRank base r st < base ^ (2 * r)
  | 0, _, _ => by simp [lexRank]
  | r + 1, [], _ => by simp only [lexRank]; exact pow_pos (by omega) _
  | r + 1, (i, j) :: rest, hbd => by
    have hij := hbd (i, j) List.mem_cons_self
    have hrest := lexRank_lt_pow hb (r := r) (fun p hp ↦ hbd p (List.mem_cons_of_mem _ hp))
    have h1 := Nat.mul_le_mul_right (base ^ (2 * r))
      (show (i + 1) * base + (j + 1) + 1 ≤ base * base by nlinarith)
    rw [← show base ^ (2 * (r + 1)) = (base * base) * base ^ (2 * r) by
      rw [show 2 * (r + 1) = 2 + 2 * r by omega, pow_add, sq]] at h1
    simp only [lexRank]; linarith

private lemma pow_dvd_lexRank (base : ℕ) :
    ∀ {r : ℕ} {st : List (ℕ × ℕ)}, st.length ≤ r →
      base ^ (2 * (r - st.length)) ∣ lexRank base r st
  | r, [], _ => by rw [lexRank_nil]; exact dvd_zero _
  | 0, _ :: _, h => by simp at h
  | r + 1, (i, j) :: rest, h => by
    simp only [List.length_cons] at h
    simp only [lexRank, List.length_cons, Nat.succ_sub_succ_eq_sub]
    exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow base (by omega)) _)
      (pow_dvd_lexRank base (by omega))

private lemma eq_of_mul_add_eq {b c₁ c₂ r₁ r₂ : ℕ} (h₁ : r₁ < b) (h₂ : r₂ < b)
    (heq : c₁ * b + r₁ = c₂ * b + r₂) : c₁ = c₂ ∧ r₁ = r₂ := by
  have hc : c₁ = c₂ := by
    by_contra h; rcases Nat.lt_or_gt_of_ne h with h | h <;> nlinarith
  exact ⟨hc, by subst hc; omega⟩

private lemma lexRank_inj {base : ℕ} (hb : 1 ≤ base) :
    ∀ {r : ℕ} {l₁ l₂ : List (ℕ × ℕ)}, l₁.length = l₂.length → l₁.length ≤ r →
      (∀ p ∈ l₁, p.1 + 1 < base ∧ p.2 + 1 < base) →
      (∀ p ∈ l₂, p.1 + 1 < base ∧ p.2 + 1 < base) →
      lexRank base r l₁ = lexRank base r l₂ → l₁ = l₂
  | _, [], [], _, _, _, _, _ => rfl
  | _, [], _ :: _, h, _, _, _, _ | _, _ :: _, [], h, _, _, _, _ => by simp at h
  | 0, _ :: _, _ :: _, _, h, _, _, _ => by simp at h
  | r + 1, (i₁, j₁) :: t₁, (i₂, j₂) :: t₂, hlen, hr, h₁, h₂, heq => by
    simp only [lexRank] at heq
    have ⟨hcoeff, hrem⟩ := eq_of_mul_add_eq
      (lexRank_lt_pow hb (r := r) fun p hp ↦ h₁ p (List.mem_cons_of_mem _ hp))
      (lexRank_lt_pow hb (r := r) fun p hp ↦ h₂ p (List.mem_cons_of_mem _ hp)) heq
    have ⟨hi, hj⟩ := eq_of_mul_add_eq
      (h₁ _ List.mem_cons_self).2 (h₂ _ List.mem_cons_self).2 hcoeff
    have ht := lexRank_inj hb (by simpa using hlen) (by simpa using hr)
      (fun p hp ↦ h₁ p (List.mem_cons_of_mem _ hp))
      (fun p hp ↦ h₂ p (List.mem_cons_of_mem _ hp)) hrem
    obtain rfl : i₁ = i₂ := by omega
    obtain rfl : j₁ = j₂ := by omega
    rw [ht]

private lemma mul_le_of_dvd_of_lt_add {d a b rem : ℕ} (ha : d ∣ a) (hb : d ∣ b)
    (hrem : rem < d) (hle : a ≤ b + rem) : a ≤ b := by
  rcases ha with ⟨q₁, rfl⟩; rcases hb with ⟨q₂, rfl⟩
  exact Nat.mul_le_mul_left d (by nlinarith)

private lemma lexRank_add_pow_le_of_ne {base r : ℕ} (hb : 1 ≤ base) {l₁ l₂ : List (ℕ × ℕ)}
    (hlen : l₁.length = l₂.length) (hr : l₁.length ≤ r)
    (h₁ : ∀ p ∈ l₁, p.1 + 1 < base ∧ p.2 + 1 < base)
    (h₂ : ∀ p ∈ l₂, p.1 + 1 < base ∧ p.2 + 1 < base)
    (hle : lexRank base r l₁ ≤ lexRank base r l₂) (hne : l₁ ≠ l₂) :
    lexRank base r l₁ + base ^ (2 * (r - l₁.length)) ≤ lexRank base r l₂ := by
  have hlt := lt_of_le_of_ne hle fun heq ↦ hne (lexRank_inj hb hlen hr h₁ h₂ heq)
  rcases pow_dvd_lexRank base hr with ⟨q₁, hq₁⟩
  rcases hlen ▸ pow_dvd_lexRank base (hlen ▸ hr) with ⟨q₂, hq₂⟩
  rw [hq₁, hq₂] at hlt ⊢; have := Nat.lt_of_mul_lt_mul_left hlt; nlinarith

private lemma lexRank_snoc_add_pow (base r i j : ℕ) (p : List (ℕ × ℕ)) (hp : p.length + 1 ≤ r) :
    lexRank base r (p ++ [(i, j)]) + base ^ (2 * (r - (p.length + 1))) =
      lexRank base r (p ++ [(i, j + 1)]) := by
  rw [lexRank_append base (by omega), lexRank_append base (by omega),
    show r - p.length = (r - (p.length + 1)) + 1 by omega, lexRank_singleton, lexRank_singleton]
  ring

private lemma lexRank_snoc_le_of_add_pow_le {base r a b : ℕ} (hb : 1 ≤ base)
    {p q : List (ℕ × ℕ)} (hp : p.length ≤ r) (ha : a + 1 < base) (hb' : b + 1 < base)
    (hgap : lexRank base r p + base ^ (2 * (r - p.length)) ≤ lexRank base r q) :
    lexRank base r (p ++ [(a, b)]) ≤ lexRank base r q := by
  rw [lexRank_append base hp]
  have hlt : lexRank base (r - p.length) [(a, b)] < base ^ (2 * (r - p.length)) :=
    lexRank_lt_pow hb fun x hx ↦ by rw [List.mem_singleton] at hx; subst hx; exact ⟨ha, hb'⟩
  omega

private lemma lexRank_le_take_of_le {base r : ℕ} (hb : 1 ≤ base) {st sol : List (ℕ × ℕ)}
    (hst : st.length ≤ r) (hsol_len : sol.length = r)
    (hsol_bd : ∀ p ∈ sol, p.1 + 1 < base ∧ p.2 + 1 < base)
    (hle : lexRank base r st ≤ lexRank base r sol) :
    lexRank base r st ≤ lexRank base r (sol.take st.length) := by
  have htake_len : (sol.take st.length).length = st.length := by simp [hsol_len, hst]
  rw [← List.take_append_drop st.length sol,
    lexRank_append base (by rw [htake_len]; exact hst), htake_len] at hle
  exact mul_le_of_dvd_of_lt_add (pow_dvd_lexRank base hst)
    (by simpa [htake_len] using
      pow_dvd_lexRank base (r := r) (st := sol.take st.length) (by omega))
    (lexRank_lt_pow hb fun p hp ↦ hsol_bd p (List.mem_of_mem_drop hp)) hle

/-! ### Algorithm `aMatch` State, Single Step, Loop, and Cost Accounting -/

/-- Step (3) index-admissibility check: `st` is nonempty and its last second coordinate `j_k`
satisfies `j_k < n` and differs from all earlier `j_1, ..., j_{k-1}`. -/
def isAdmissibleJ (n : ℕ) (st : List (ℕ × ℕ)) : Prop :=
  match st.getLast? with | none => False | some (_, j) => j < n ∧ ∀ p ∈ st.dropLast, p.2 ≠ j

/-- Definitional unfolding of `isAdmissibleJ`. -/
theorem isAdmissibleJ_def (n : ℕ) (st : List (ℕ × ℕ)) :
    isAdmissibleJ n st = match st.getLast? with
      | none => False
      | some (_, j) => j < n ∧ ∀ p ∈ st.dropLast, p.2 ≠ j := by rfl

instance instDecidableIsAdmissibleJ (n : ℕ) (st : List (ℕ × ℕ)) :
    Decidable (isAdmissibleJ n st) := by
  rw [isAdmissibleJ_def]; cases st.getLast? with
  | none => exact isFalse id
  | some p => exact inferInstanceAs (Decidable (p.2 < n ∧ ∀ q ∈ st.dropLast, q.2 ≠ p.2))

@[simp, grind =]
theorem isAdmissibleJ_nil (n : ℕ) : isAdmissibleJ n [] ↔ False := by rw [isAdmissibleJ_def]; rfl

@[simp, grind =]
theorem isAdmissibleJ_append_singleton (n : ℕ) (p : List (ℕ × ℕ)) (i j : ℕ) :
    isAdmissibleJ n (p ++ [(i, j)]) ↔ j < n ∧ ∀ q ∈ p, q.2 ≠ j := by
  simp [isAdmissibleJ_def, List.dropLast_append_of_ne_nil]

/-- Real-number entry comparisons performed in Step (3) across a visited state trace: each state
passing the integer check `isAdmissibleJ n st` performs `st.length` real comparisons. -/
def matchComparisons (n : ℕ) (trace : List (List (ℕ × ℕ))) : ℕ :=
  (trace.map fun st ↦ if isAdmissibleJ n st then st.length else 0).sum

/-- Definitional unfolding of `matchComparisons`. -/
theorem matchComparisons_def (n : ℕ) (trace : List (List (ℕ × ℕ))) :
    matchComparisons n trace =
      (trace.map fun st ↦ if isAdmissibleJ n st then st.length else 0).sum := by rfl

@[simp, grind =]
theorem matchComparisons_nil (n : ℕ) : matchComparisons n [] = 0 := by simp [matchComparisons_def]

@[simp, grind =]
theorem matchComparisons_cons (n : ℕ) (st : List (ℕ × ℕ)) (rest : List (List (ℕ × ℕ))) :
    matchComparisons n (st :: rest) =
      (if isAdmissibleJ n st then st.length else 0) + matchComparisons n rest := by
  simp [matchComparisons_def]

/-- Total bordered-rank operations (`k^3` per distinct queried `i`-tuple of length `k`) along a
run trace. -/
def matchRankOps (trace : List (List (ℕ × ℕ))) : ℕ :=
  ((trace.map (List.map Prod.fst)).dedup.map fun is ↦ is.length ^ 3).sum

/-- Definitional unfolding of `matchRankOps`. -/
theorem matchRankOps_def (trace : List (List (ℕ × ℕ))) :
    matchRankOps trace =
      ((trace.map (List.map Prod.fst)).dedup.map fun is ↦ is.length ^ 3).sum := by rfl

@[simp, grind =]
theorem matchRankOps_nil : matchRankOps [] = 0 := by simp [matchRankOps_def]

private def StateBounds (m n r : ℕ) (st : List (ℕ × ℕ)) : Prop :=
  1 ≤ st.length ∧ st.length ≤ r ∧
    (∀ (t : ℕ) (ht : t < st.length), (st[t]).1 ≤ m - r + t) ∧
    (∀ (t : ℕ) (ht : t < st.length), (st[t]).2 ≤ n) ∧
    (∀ (t : ℕ) (ht : t + 1 < st.length), (st[t]).2 < n) ∧
    (∀ (t₁ t₂ : ℕ) (h₁ : t₁ < t₂) (h₂ : t₂ < st.length),
      (st[t₁]'(by omega)).1 < (st[t₂]'(by omega)).1)

private lemma stateBounds_mem_lt_base {m n r : ℕ} (hm : r ≤ m) {st : List (ℕ × ℕ)}
    (hst : StateBounds m n r st) :
    ∀ p ∈ st, p.1 + 1 < matchBase m n ∧ p.2 + 1 < matchBase m n := by
  intro p hp; rcases List.mem_iff_getElem.mp hp with ⟨t, ht, rfl⟩
  have := hst.2.2.1 t ht; have := hst.2.2.2.1 t ht; have := hst.2.1; dsimp only [matchBase]; omega

private lemma stateBounds_i_lt_m {m n r : ℕ} (hm : r ≤ m) {st : List (ℕ × ℕ)}
    (hst : StateBounds m n r st) {t : ℕ} (ht : t < st.length) : (st[t]).1 < m := by
  have := hst.2.2.1 t ht; have := hst.2.1; omega

private lemma lexRank_lt_pow_of_stateBounds {m n r : ℕ} (hm : r ≤ m) {st : List (ℕ × ℕ)}
    (hst : StateBounds m n r st) : lexRank (matchBase m n) r st < matchBase m n ^ (2 * r) :=
  lexRank_lt_pow (by dsimp only [matchBase]; omega) (stateBounds_mem_lt_base hm hst)

private lemma dropLast_append_last {α : Type*} (l : List α) (h : 1 ≤ l.length) :
    l.dropLast ++ [l[l.length - 1]'(by omega)] = l := by
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [← List.getLast_eq_getElem hne]; exact List.dropLast_append_getLast hne

private lemma symm_apply {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (a b : Fin n) :
    M a b = M b a := by
  simpa [Matrix.transpose_apply] using congrArg (fun N : Matrix (Fin n) (Fin n) ℝ ↦ N b a) hM

private lemma stateBounds_prefix_snoc {m n r i j : ℕ} {st p : List (ℕ × ℕ)}
    (hst : StateBounds m n r st) (hp_r : p.length < r) (hp_le : p.length ≤ st.length)
    (hpre : ∀ (t : ℕ) (ht : t < p.length), p[t] = st[t]'(by omega))
    (hi : i ≤ m - r + p.length) (hj : j ≤ n)
    (hi_gt : (h0 : 0 < p.length) → (st[p.length - 1]'(by omega)).1 < i)
    (hj_last : (h0 : 0 < p.length) → (st[p.length - 1]'(by omega)).2 < n) :
    StateBounds m n r (p ++ [(i, j)]) := by
  refine ⟨by simp, by simp; omega, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t₁ t₂ hlt h₂ ↦ ?_⟩
  · rw [List.length_append, List.length_singleton] at ht; rw [List.getElem_append]
    split_ifs with hlt
    · rw [hpre t hlt]; exact hst.2.2.1 t (by omega)
    · obtain rfl : t = p.length := by omega
      simpa using hi
  · rw [List.length_append, List.length_singleton] at ht; rw [List.getElem_append]
    split_ifs with hlt
    · rw [hpre t hlt]; exact hst.2.2.2.1 t (by omega)
    · obtain rfl : t = p.length := by omega
      simpa using hj
  · rw [List.length_append, List.length_singleton] at ht
    rw [List.getElem_append_left (by omega), hpre t (by omega)]
    by_cases hlt : t + 1 < st.length
    · exact hst.2.2.2.2.1 t hlt
    · obtain rfl : t = p.length - 1 := by omega
      exact hj_last (by omega)
  · rw [List.length_append, List.length_singleton] at h₂
    rw [List.getElem_append_left (by omega), hpre t₁ (by omega), List.getElem_append]
    split_ifs with h2
    · rw [hpre t₂ h2]; exact hst.2.2.2.2.2 t₁ t₂ hlt (by omega)
    · obtain rfl : t₂ = p.length := by omega
      simp only [Nat.sub_self, List.getElem_cons_zero]
      by_cases h1 : t₁ = p.length - 1
      · subst h1; exact hi_gt (by omega)
      · exact lt_trans (hst.2.2.2.2.2 t₁ (p.length - 1) (by omega) (by omega)) (hi_gt (by omega))

private def step3Holds {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (st : List (ℕ × ℕ)) : Prop :=
  ∃ (hk1 : 1 ≤ st.length)
    (hi : ∀ ν : Fin st.length, (st[ν.1]).1 < m) (hj : ∀ ν : Fin st.length, (st[ν.1]).2 < n),
    (∀ (t : ℕ) (ht : t + 1 < st.length), (st[t]).2 ≠ (st[st.length - 1]).2) ∧
    (∀ ν : Fin st.length,
      A ⟨(st[st.length - 1]).1, hi ⟨st.length - 1, by omega⟩⟩ ⟨(st[ν.1]).1, hi ν⟩ =
      B ⟨(st[st.length - 1]).2, hj ⟨st.length - 1, by omega⟩⟩ ⟨(st[ν.1]).2, hj ν⟩) ∧
    borderedRank (A.submatrix (fun ν : Fin st.length ↦ ⟨(st[ν.1]).1, hi ν⟩)
      (fun ν : Fin st.length ↦ ⟨(st[ν.1]).1, hi ν⟩)) = st.length - 1

private inductive MatchStepResult (m n r : ℕ)
  | found (idxI : Fin r → Fin m) (idxJ : Fin r → Fin n)
  | next (st' : List (ℕ × ℕ))
  | fail

/-- One execution of Steps (3)–(7) of Algorithm `aMatch` on a bounded state `st`. -/
private noncomputable def matchStep {m n r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hm : r ≤ m)
    (st : List (ℕ × ℕ)) (hst : StateBounds m n r st) : MatchStepResult m n r :=
  let _ := Classical.propDecidable (step3Holds A B st)
  let k := st.length
  let i := (st[k - 1]'(by have := hst.1; omega)).1
  let j := (st[k - 1]'(by have := hst.1; omega)).2
  let p := st.dropLast
  if h3 : step3Holds A B st then
    if hkr : k = r then
      .found (fun ν ↦ ⟨(st[ν.1]'(by omega)).1, stateBounds_i_lt_m hm hst (by omega)⟩)
        (fun ν ↦ ⟨(st[ν.1]'(by omega)).2, by
          rcases h3 with ⟨_, _, hj, _⟩; exact hj ⟨ν.1, by omega⟩⟩)
    else .next (st ++ [(i + 1, 0)])
  else if j + 1 < n then .next (p ++ [(i, j + 1)])
  else if i + 1 < m - r + k then .next (p ++ [(i + 1, 0)])
  else if hk : 1 < k then
    let prev := p[k - 2]'(by simp [p, k]; omega)
    .next (p.dropLast ++ [(prev.1, prev.2 + 1)])
  else .fail

private lemma matchStep_stateBounds {m n r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hm : r ≤ m) (st : List (ℕ × ℕ))
    (hst : StateBounds m n r st) {st' : List (ℕ × ℕ)}
    (hstep : matchStep A B hm st hst = .next st') : StateBounds m n r st' := by
  have hk1 := hst.1; have hkr := hst.2.1; dsimp only [matchStep] at hstep
  have hdl : st.dropLast.length = st.length - 1 := List.length_dropLast
  have hdl2 : st.dropLast.dropLast.length = st.length - 2 := by simp [List.length_dropLast]; omega
  split_ifs at hstep with h3 hlen hj hi hk
  · injection hstep with hst'; subst hst'; rcases h3 with ⟨_, _, hj3, _⟩
    exact stateBounds_prefix_snoc hst (by omega) (le_refl _) (fun _ _ ↦ rfl)
      (by have := hst.2.2.1 (st.length - 1) (by omega); omega) (by omega)
      (fun _ ↦ by omega) (fun _ ↦ hj3 ⟨st.length - 1, by omega⟩)
  · injection hstep with hst'; subst hst'
    exact stateBounds_prefix_snoc hst (by omega) (by omega)
      (fun _ _ ↦ by rw [List.getElem_dropLast])
      (by rw [hdl]; exact hst.2.2.1 (st.length - 1) (by omega)) (by omega)
      (fun h0 ↦ hst.2.2.2.2.2 _ (st.length - 1) (by omega) (by omega))
      (fun h0 ↦ hst.2.2.2.2.1 _ (by omega))
  · injection hstep with hst'; subst hst'
    exact stateBounds_prefix_snoc hst (by omega) (by omega)
      (fun _ _ ↦ by rw [List.getElem_dropLast]) (by omega) (by omega)
      (fun h0 ↦ lt_trans (hst.2.2.2.2.2 _ (st.length - 1) (by omega) (by omega)) (by omega))
      (fun h0 ↦ hst.2.2.2.2.1 _ (by omega))
  · injection hstep with hst'; subst hst'
    exact stateBounds_prefix_snoc hst (by omega) (by omega)
      (fun _ _ ↦ by rw [List.getElem_dropLast, List.getElem_dropLast])
      (by rw [List.getElem_dropLast, hdl2]; exact hst.2.2.1 (st.length - 2) (by omega))
      (by rw [List.getElem_dropLast]; have := hst.2.2.2.2.1 (st.length - 2) (by omega); omega)
      (fun h0 ↦ by rw [List.getElem_dropLast]; exact hst.2.2.2.2.2 _ _ (by omega) (by omega))
      (fun h0 ↦ hst.2.2.2.2.1 _ (by omega))

private lemma matchStep_lexRank_lt {m n r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hm : r ≤ m) (st : List (ℕ × ℕ))
    (hst : StateBounds m n r st) {st' : List (ℕ × ℕ)}
    (hstep : matchStep A B hm st hst = .next st') :
    lexRank (matchBase m n) r st < lexRank (matchBase m n) r st' := by
  set b := matchBase m n; have hb : 1 ≤ b := by dsimp only [b, matchBase]; omega
  have hst_bd := stateBounds_mem_lt_base hm hst; have hk1 := hst.1; have hkr := hst.2.1
  have hdecomp : st = st.dropLast ++ [st[st.length - 1]'(by omega)] :=
    (dropLast_append_last st hk1).symm
  have hlp : st.dropLast.length = st.length - 1 := List.length_dropLast
  dsimp only [matchStep] at hstep
  split_ifs at hstep with h3 hlen hj hi hk
  · injection hstep with hst'; subst hst'; rw [lexRank_append b hkr]
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r - st.length ≠ 0)
    rw [ht, lexRank_singleton]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) (pow_pos (by omega) _))
  · injection hstep with hst'; subst hst'; conv_lhs => rw [hdecomp]
    rw [← lexRank_snoc_add_pow b r _ _ st.dropLast (by omega)]
    exact Nat.lt_add_of_pos_right (pow_pos (by omega) _)
  · injection hstep with hst'; subst hst'; conv_lhs => rw [hdecomp]
    rw [lexRank_append b (by omega), lexRank_append b (by omega),
      show r - st.dropLast.length = (r - st.length) + 1 by omega,
      lexRank_singleton, lexRank_singleton]
    have hjlt : st[st.length - 1].2 + 1 < b := by
      have := hst.2.2.2.1 (st.length - 1) (by omega); dsimp only [b, matchBase]; omega
    exact Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_right (by nlinarith) (pow_pos (by omega) _)) _
  · injection hstep with hst'; subst hst'
    have hlp' : st.dropLast.dropLast.length = st.length - 2 := by
      simp [List.length_dropLast]; omega
    have hp : st.dropLast = st.dropLast.dropLast ++ [st.dropLast[st.length - 2]'(by omega)] := by
      simpa [hlp, show st.length - 1 - 1 = st.length - 2 by omega] using
        (dropLast_append_last st.dropLast (by omega)).symm
    have h1 := lexRank_snoc_add_pow b r (st.dropLast[st.length - 2]'(by omega)).1
      (st.dropLast[st.length - 2]'(by omega)).2 st.dropLast.dropLast (by omega)
    rw [← hp, hlp', show st.length - 2 + 1 = st.length - 1 by omega] at h1
    conv_lhs => rw [hdecomp, lexRank_append b (by omega), hlp]
    rw [← h1]
    exact Nat.add_lt_add_left
      (lexRank_lt_pow hb fun q hq ↦ (List.mem_singleton.mp hq) ▸ hst_bd _ (List.getElem_mem _)) _

/-- Recursive backtracking loop implementing Steps (2)–(10) of Algorithm `aMatch`, returning both
the optional matching pair and the chronological trace of visited states. -/
private noncomputable def matchLoop {m n r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hm : r ≤ m) (st : List (ℕ × ℕ)) :
    Option ((Fin r → Fin m) × (Fin r → Fin n)) × List (List (ℕ × ℕ)) :=
  let _ := Classical.propDecidable (StateBounds m n r st)
  if hst : StateBounds m n r st then
    match _hstep : matchStep A B hm st hst with
    | .found idxI idxJ => (some (idxI, idxJ), [st])
    | .fail => (none, [st])
    | .next st' =>
      let res := matchLoop A B hm st'
      (res.1, st :: res.2)
  else (none, [])
termination_by matchBase m n ^ (2 * r) - lexRank (matchBase m n) r st
decreasing_by
  have hlt := matchStep_lexRank_lt A B hm st hst _hstep
  have hbd := lexRank_lt_pow_of_stateBounds hm (matchStep_stateBounds A B hm st hst _hstep)
  omega

/-- Execute Algorithm `aMatch` from its initial state `(k = 1, i_1 = 0, j_1 = 0)` and return
both the output and the full list of visited loop states. -/
noncomputable def matchSubmatricesRun {m n r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (_h1 : 1 ≤ r) (hm : r ≤ m) (_hn : r ≤ n) :
    Option ((Fin r → Fin m) × (Fin r → Fin n)) × List (List (ℕ × ℕ)) :=
  matchLoop A B hm [(0, 0)]

/-- Output of Algorithm `aMatch`: either a matching pair of index maps `(idxI, idxJ)` or `none`
(`FAIL`). -/
noncomputable def matchSubmatrices {m n r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (h1 : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n) :
    Option ((Fin r → Fin m) × (Fin r → Fin n)) :=
  (matchSubmatricesRun A B h1 hm hn).1

/-- Definitional unfolding of `matchSubmatrices`. -/
theorem matchSubmatrices_def {m n r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (h1 : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n) :
    matchSubmatrices A B h1 hm hn = (matchSubmatricesRun A B h1 hm hn).1 := by rfl

@[simp, grind =]
theorem matchSubmatrices_eq_fst {m n r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (h1 : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n) :
    (matchSubmatricesRun A B h1 hm hn).1 = matchSubmatrices A B h1 hm hn := by rfl

private lemma initial_stateBounds {m n r : ℕ} (h1 : 1 ≤ r) : StateBounds m n r [(0, 0)] :=
  ⟨by simp, by simp [h1], fun t ht ↦ by obtain rfl : t = 0 := (by simp at ht; omega); simp,
    fun t ht ↦ by obtain rfl : t = 0 := (by simp at ht; omega); simp,
    fun _ h ↦ by simp at h, fun _ _ _ h ↦ by simp at h; omega⟩

private lemma matchLoop_stateBounds {m n r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hm : r ≤ m) (st : List (ℕ × ℕ)) (hst : StateBounds m n r st) :
    ∀ s ∈ (matchLoop A B hm st).2, StateBounds m n r s := by
  rw [matchLoop]; simp only [hst, ↓reduceDIte]
  match hstep : matchStep A B hm st hst with
  | .found _ _ | .fail => intro s hs; exact (List.mem_singleton.mp hs) ▸ hst
  | .next st' => intro s hs; rcases List.mem_cons.mp hs with rfl | hs'
                 · exact hst
                 · exact matchLoop_stateBounds A B hm st'
                     (matchStep_stateBounds A B hm st hst hstep) s hs'
termination_by matchBase m n ^ (2 * r) - lexRank (matchBase m n) r st
decreasing_by
  have := matchStep_lexRank_lt A B hm st hst hstep
  have := lexRank_lt_pow_of_stateBounds hm (matchStep_stateBounds A B hm st hst hstep); omega

/-! ### Loop Invariants, Trace Distinctness, Soundness, and Exact Completeness -/

private lemma borderedRank_submatrix_finCongr {a b m : ℕ} (hab : a = b)
    (A : Matrix (Fin m) (Fin m) ℝ) (f : Fin a → Fin m) (g : Fin b → Fin m)
    (hfg : ∀ i : Fin a, f i = g ⟨i.1, hab ▸ i.2⟩) :
    borderedRank (A.submatrix f f) = borderedRank (A.submatrix g g) := by
  subst hab; congr 1; ext i j; simp [hfg]

private def ValidState {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (st : List (ℕ × ℕ)) : Prop :=
  ∃ _hst : StateBounds m n r st,
    (∀ (t₁ t₂ : ℕ) (h₁ : t₁ < t₂) (h₂ : t₂ + 1 < st.length),
      (st[t₁]'(by omega)).2 ≠ (st[t₂]'(by omega)).2) ∧
    (∀ (t₁ t₂ : ℕ) (h₁ : t₁ + 1 < st.length) (h₂ : t₂ + 1 < st.length)
      (hi₁ : (st[t₁]'(by omega)).1 < m) (hi₂ : (st[t₂]'(by omega)).1 < m)
      (hj₁ : (st[t₁]'(by omega)).2 < n) (hj₂ : (st[t₂]'(by omega)).2 < n),
      A ⟨(st[t₁]'(by omega)).1, hi₁⟩ ⟨(st[t₂]'(by omega)).1, hi₂⟩ =
      B ⟨(st[t₁]'(by omega)).2, hj₁⟩ ⟨(st[t₂]'(by omega)).2, hj₂⟩) ∧
    (∀ (l : ℕ), 1 ≤ l → ∀ (hlk : l < st.length)
      (hi : ∀ ν : Fin l, (st[ν.1]'(by omega)).1 < m),
      borderedRank (A.submatrix (fun ν : Fin l ↦ ⟨(st[ν.1]'(by omega)).1, hi ν⟩)
        (fun ν : Fin l ↦ ⟨(st[ν.1]'(by omega)).1, hi ν⟩)) = l - 1)

private lemma initial_validState {m n r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (h1 : 1 ≤ r) : ValidState A B r [(0, 0)] :=
  ⟨initial_stateBounds h1, fun _ _ _ h ↦ by simp at h,
    fun _ _ h ↦ by simp at h, fun _ _ h ↦ by simp at h; omega⟩

private lemma validState_of_prefix_eq {m n r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} {st st' : List (ℕ × ℕ)} (hv : ValidState A B r st)
    (hst' : StateBounds m n r st') (hlen : st'.length ≤ st.length)
    (hpre : ∀ (t : ℕ) (ht : t + 1 < st'.length), st'[t] = st[t]'(by omega)) :
    ValidState A B r st' := by
  rcases hv with ⟨_, hdist, hmatch, hrank⟩
  refine ⟨hst', fun t₁ t₂ h₁ h₂ ↦ by
      rw [hpre t₁ (by omega), hpre t₂ h₂]; exact hdist t₁ t₂ h₁ (by omega),
    fun t₁ t₂ h₁ h₂ hi₁ hi₂ hj₁ hj₂ ↦ by
      have e₁ := hpre t₁ h₁; have e₂ := hpre t₂ h₂
      simpa [e₁, e₂] using hmatch t₁ t₂ (by omega) (by omega)
        (e₁ ▸ hi₁) (e₂ ▸ hi₂) (e₁ ▸ hj₁) (e₂ ▸ hj₂),
    fun l hl hlk hi ↦ by
      rw [borderedRank_submatrix_finCongr rfl A _
        (fun ν ↦ ⟨(st[ν.1]'(by omega)).1, by simpa [hpre ν.1 (by omega)] using hi ν⟩)
        (fun ν ↦ Fin.ext (by simp [hpre ν.1 (by omega)]))]
      exact hrank l hl (by omega) _⟩

private lemma step3_valid_all {m n r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {st : List (ℕ × ℕ)}
    (hv : ValidState A B r st) (h3 : step3Holds A B st) :
    (∀ (t₁ t₂ : ℕ) (h₁ : t₁ < t₂) (h₂ : t₂ < st.length),
      (st[t₁]'(by omega)).2 ≠ (st[t₂]'(by omega)).2) ∧
    (∀ (t₁ t₂ : ℕ) (h₁ : t₁ < st.length) (h₂ : t₂ < st.length)
      (hi₁ : (st[t₁]).1 < m) (hi₂ : (st[t₂]).1 < m) (hj₁ : (st[t₁]).2 < n) (hj₂ : (st[t₂]).2 < n),
      A ⟨(st[t₁]).1, hi₁⟩ ⟨(st[t₂]).1, hi₂⟩ = B ⟨(st[t₁]).2, hj₁⟩ ⟨(st[t₂]).2, hj₂⟩) ∧
    (∀ (l : ℕ), 1 ≤ l → ∀ (hlk : l ≤ st.length) (hi : ∀ ν : Fin l, (st[ν.1]'(by omega)).1 < m),
      borderedRank (A.submatrix (fun ν : Fin l ↦ ⟨(st[ν.1]'(by omega)).1, hi ν⟩)
        (fun ν : Fin l ↦ ⟨(st[ν.1]'(by omega)).1, hi ν⟩)) = l - 1) := by
  rcases hv with ⟨_, hdist, hmatch, hrank⟩; rcases h3 with ⟨_, _, _, hneq3, heq3, hrank3⟩
  refine ⟨fun t₁ t₂ h₁ h₂ ↦ ?_, fun t₁ t₂ h₁ h₂ _ _ _ _ ↦ ?_, fun l hl hlk hi ↦ ?_⟩
  · by_cases ht : t₂ + 1 < st.length
    · exact hdist t₁ t₂ h₁ ht
    · obtain rfl : t₂ = st.length - 1 := by omega
      exact hneq3 t₁ (by omega)
  · by_cases ht1 : t₁ + 1 < st.length
    · by_cases ht2 : t₂ + 1 < st.length
      · exact hmatch t₁ t₂ ht1 ht2 _ _ _ _
      · obtain rfl : t₂ = st.length - 1 := by omega
        rw [symm_apply hA, symm_apply hB]; exact heq3 ⟨t₁, h₁⟩
    · obtain rfl : t₁ = st.length - 1 := by omega
      exact heq3 ⟨t₂, h₂⟩
  · by_cases hlt : l < st.length
    · exact hrank l hl hlt hi
    · obtain rfl : l = st.length := by omega
      simpa using hrank3

private lemma matchStep_validState {m n r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hm : r ≤ m) (hA : A.IsSymm) (hB : B.IsSymm)
    {st st' : List (ℕ × ℕ)} (hv : ValidState A B r st) (hst : StateBounds m n r st)
    (hstep : matchStep A B hm st hst = .next st') : ValidState A B r st' := by
  have hst' := matchStep_stateBounds A B hm st hst hstep
  have hk1 := hst.1; have hdl : st.dropLast.length = st.length - 1 := List.length_dropLast
  have hdl2 : st.dropLast.dropLast.length = st.length - 2 := by simp [List.length_dropLast]; omega
  dsimp only [matchStep] at hstep; split_ifs at hstep with h3 hlen hj hi hk
  · injection hstep with heq; subst heq; have ⟨hd, hm', hr'⟩ := step3_valid_all hA hB hv h3
    refine ⟨hst', fun t₁ t₂ h₁ h₂ ↦ ?_, fun t₁ t₂ h₁ h₂ _ _ _ _ ↦ ?_, fun l hl hlk hi ↦ ?_⟩
    · rw [List.length_append, List.length_singleton] at h₂
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      exact hd t₁ t₂ h₁ (by omega)
    · rw [List.length_append, List.length_singleton] at h₁ h₂
      simp only [List.getElem_append_left (by omega : t₁ < st.length),
        List.getElem_append_left (by omega : t₂ < st.length)]
      exact hm' t₁ t₂ (by omega) (by omega) _ _ _ _
    · rw [List.length_append, List.length_singleton] at hlk
      rw [borderedRank_submatrix_finCongr rfl A _
        (fun ν : Fin l ↦ ⟨(st[ν.1]'(by omega)).1, by
          simpa [List.getElem_append_left (by omega : ν.1 < st.length)] using hi ν⟩)
        (fun ν ↦ Fin.ext (by simp [List.getElem_append_left (by omega : ν.1 < st.length)]))]
      exact hr' l hl (by omega) _
  · injection hstep with heq; subst heq
    exact validState_of_prefix_eq hv hst' (by simp [hdl]; omega) fun t ht ↦ by
      rw [List.length_append, List.length_singleton, hdl] at ht
      rw [List.getElem_append_left (by omega), List.getElem_dropLast]
  · injection hstep with heq; subst heq
    exact validState_of_prefix_eq hv hst' (by simp [hdl]; omega) fun t ht ↦ by
      rw [List.length_append, List.length_singleton, hdl] at ht
      rw [List.getElem_append_left (by omega), List.getElem_dropLast]
  · injection hstep with heq; subst heq
    exact validState_of_prefix_eq hv hst' (by simp [hdl2]; omega) fun t ht ↦ by
      rw [List.length_append, List.length_singleton, hdl2] at ht
      rw [List.getElem_append_left (by omega), List.getElem_dropLast, List.getElem_dropLast]

private lemma matchStep_found_spec {m n r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hm : r ≤ m) (hA : A.IsSymm) (hB : B.IsSymm)
    {st : List (ℕ × ℕ)} (hv : ValidState A B r st) (hst : StateBounds m n r st)
    {idxI : Fin r → Fin m} {idxJ : Fin r → Fin n}
    (hstep : matchStep A B hm st hst = .found idxI idxJ) :
    IsPrefixMatchingSubmatrix A B idxI idxJ := by
  dsimp only [matchStep] at hstep; split_ifs at hstep with h3 hlen
  injection hstep with hI hJ; subst hI; subst hJ
  have := hst.1; have ⟨hd, hm', hr'⟩ := step3_valid_all hA hB hv h3
  refine ⟨⟨fun a b hab ↦ Fin.mk_lt_mk.mpr (hst.2.2.2.2.2 a.1 b.1 hab (by omega)), ?_,
    by ext a b; exact hm' a.1 b.1 (by omega) (by omega) _ _ _ _,
    hr' r (by omega) (by omega) _⟩, fun k hk hkr' ↦ hr' k hk (by omega) _⟩
  intro a b hab; by_contra hne
  have hv_eq : (st[a.1]'(by omega)).2 = (st[b.1]'(by omega)).2 := congrArg Fin.val hab
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hd a.1 b.1 hlt (by omega) hv_eq
  · exact hd b.1 a.1 hgt (by omega) hv_eq.symm

private lemma matchLoop_trace_props {m n r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hm : r ≤ m) (hA : A.IsSymm) (hB : B.IsSymm)
    (st : List (ℕ × ℕ)) (hv : ValidState A B r st) :
    (∀ idxI idxJ, (matchLoop A B hm st).1 = some (idxI, idxJ) →
      IsPrefixMatchingSubmatrix A B idxI idxJ) ∧
    (∀ s ∈ (matchLoop A B hm st).2,
      ValidState A B r s ∧ lexRank (matchBase m n) r st ≤ lexRank (matchBase m n) r s) ∧
    List.Pairwise (fun s₁ s₂ ↦
      lexRank (matchBase m n) r s₁ < lexRank (matchBase m n) r s₂) (matchLoop A B hm st).2 := by
  have hst : StateBounds m n r st := hv.1
  rw [matchLoop]; simp only [hst, ↓reduceDIte]
  match hstep : matchStep A B hm st hst with
  | .found idxI idxJ =>
    refine ⟨fun i' j' heq ↦ ?_, fun s hs ↦ ?_, List.pairwise_singleton _ _⟩
    · injection heq with hp; injection hp with h1 h2; subst h1; subst h2
      exact matchStep_found_spec hm hA hB hv hst hstep
    · rw [List.mem_singleton] at hs; subst hs; exact ⟨hv, le_refl _⟩
  | .fail =>
    refine ⟨(by intro _ _ h; cases h), fun s hs ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton] at hs; subst hs; exact ⟨hv, le_refl _⟩
  | .next st' =>
    have hlt := matchStep_lexRank_lt A B hm st hst hstep
    have ih := matchLoop_trace_props hm hA hB st' (matchStep_validState hm hA hB hv hst hstep)
    refine ⟨ih.1, fun s hs ↦ ?_,
      List.pairwise_cons.mpr ⟨fun s hs ↦ lt_of_lt_of_le hlt (ih.2.1 s hs).2, ih.2.2⟩⟩
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact ⟨hv, le_refl _⟩
    · exact ⟨(ih.2.1 s hs').1, le_of_lt (lt_of_lt_of_le hlt (ih.2.1 s hs').2)⟩
termination_by matchBase m n ^ (2 * r) - lexRank (matchBase m n) r st
decreasing_by
  have hbd := lexRank_lt_pow_of_stateBounds hm (matchStep_stateBounds A B hm st hst hstep)
  omega

/-- Every state visited during a run of Algorithm `aMatch` is unique (`Nodup`). -/
theorem matchSubmatricesRun_trace_nodup {m n r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (h1 : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n)
    (hA : A.IsSymm) (hB : B.IsSymm) : (matchSubmatricesRun A B h1 hm hn).2.Nodup :=
  (matchLoop_trace_props hm hA hB [(0, 0)] (initial_validState A B h1)).2.2.imp fun h ↦ by
    rintro rfl; exact lt_irrefl _ h

/-- Soundness of Algorithm `aMatch`: any returned index pair `(idxI, idxJ)` satisfies the full
prefix-hereditary matching specification `IsPrefixMatchingSubmatrix A B idxI idxJ`. -/
theorem matchSubmatrices_sound {m n r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (h1 : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n)
    (hA : A.IsSymm) (hB : B.IsSymm) {idxI : Fin r → Fin m} {idxJ : Fin r → Fin n}
    (h : matchSubmatrices A B h1 hm hn = some (idxI, idxJ)) :
    IsPrefixMatchingSubmatrix A B idxI idxJ :=
  (matchLoop_trace_props hm hA hB [(0, 0)] (initial_validState A B h1)).1 idxI idxJ h

private def solList {m n r : ℕ} (idxI : Fin r → Fin m) (idxJ : Fin r → Fin n) : List (ℕ × ℕ) :=
  List.ofFn fun ν : Fin r ↦ ((idxI ν : ℕ), (idxJ ν : ℕ))

private lemma solList_mem_lt_base {m n r : ℕ} (idxI : Fin r → Fin m) (idxJ : Fin r → Fin n) :
    ∀ p ∈ solList idxI idxJ, p.1 + 1 < matchBase m n ∧ p.2 + 1 < matchBase m n := by
  intro p hp; rcases List.mem_iff_getElem.mp hp with ⟨t, ht, rfl⟩
  simp only [solList, List.getElem_ofFn]
  have := (idxI ⟨t, by simpa [solList] using ht⟩).2
  have := (idxJ ⟨t, by simpa [solList] using ht⟩).2; dsimp only [matchBase]; omega

private lemma strictMono_fin_le_sub {m r : ℕ} {idxI : Fin r → Fin m} (hmono : StrictMono idxI)
    (ν : Fin r) : (idxI ν : ℕ) ≤ m - r + ν.1 := by
  have hstep : ∀ d : ℕ, (h : ν.1 + d < r) → (idxI ν : ℕ) + d ≤ (idxI ⟨ν.1 + d, h⟩ : ℕ) := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro h; have : (idxI ⟨ν.1 + d, by omega⟩ : ℕ) < (idxI ⟨ν.1 + (d + 1), h⟩ : ℕ) :=
        hmono (Fin.mk_lt_mk.mpr (by omega))
      have := ih (by omega); omega
  have := hstep (r - 1 - ν.1) (by omega); have := (idxI ⟨ν.1 + (r - 1 - ν.1), by omega⟩).2; omega

private lemma step3Holds_of_eq_take {m n r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} {idxI : Fin r → Fin m} {idxJ : Fin r → Fin n}
    (hspec : IsPrefixMatchingSubmatrix A B idxI idxJ) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    step3Holds A B ((solList idxI idxJ).take k) := by
  set st := (solList idxI idxJ).take k
  have hlen : st.length = k := by simp [st, solList, hkr]
  have hget : ∀ (t : ℕ) (ht : t < st.length),
      st[t] = ((idxI ⟨t, by omega⟩ : ℕ), (idxJ ⟨t, by omega⟩ : ℕ)) := fun t ht ↦ by
    simp [st, solList]
  have hi : ∀ ν : Fin st.length, (st[ν.1]).1 < m := fun ν ↦ by rw [hget ν.1 ν.2]; exact (idxI _).2
  have hj : ∀ ν : Fin st.length, (st[ν.1]).2 < n := fun ν ↦ by rw [hget ν.1 ν.2]; exact (idxJ _).2
  refine ⟨by omega, hi, hj, fun t ht hEq ↦ ?_, fun ν ↦ ?_, ?_⟩
  · rw [hget t (by omega), hget (st.length - 1) (by omega)] at hEq
    have := congrArg Fin.val (hspec.1.2.1 (Fin.ext hEq)); dsimp only at this; omega
  · have hEq := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦
      M ⟨st.length - 1, by omega⟩ ⟨ν.1, by omega⟩) hspec.1.2.2.1
    simp only [Matrix.submatrix_apply] at hEq
    convert hEq using 2 <;> exact Fin.ext (by dsimp only; rw [hget _ (by omega)])
  · rw [borderedRank_submatrix_finCongr hlen A _
      (fun ν : Fin k ↦ idxI ⟨ν.1, lt_of_lt_of_le ν.2 hkr⟩)
      (fun ν ↦ Fin.ext (by dsimp only; rw [hget ν.1 ν.2])), hspec.2 k hk1 hkr, hlen]

private lemma matchStep_lexRank_le_sol {m n r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hm : r ≤ m)
    {idxI : Fin r → Fin m} {idxJ : Fin r → Fin n}
    (hspec : IsPrefixMatchingSubmatrix A B idxI idxJ)
    {st : List (ℕ × ℕ)} (hst : StateBounds m n r st)
    (hle : lexRank (matchBase m n) r st ≤ lexRank (matchBase m n) r (solList idxI idxJ)) :
    matchStep A B hm st hst ≠ .fail ∧
      ∀ st', matchStep A B hm st hst = .next st' →
        lexRank (matchBase m n) r st' ≤ lexRank (matchBase m n) r (solList idxI idxJ) := by
  set base := matchBase m n; set sol := solList idxI idxJ
  have hk1 := hst.1; have hkr := hst.2.1; have hlast_lt : st.length - 1 < st.length := by omega
  have hb : 1 ≤ base := by dsimp only [base, matchBase]; omega
  have hsol_len : sol.length = r := by simp [sol, solList]
  have hsol_bd := solList_mem_lt_base idxI idxJ; have hst_bd := stateBounds_mem_lt_base hm hst
  have hle_take := lexRank_le_take_of_le hb hkr hsol_len hsol_bd hle
  have htake_len : (sol.take st.length).length = st.length := by simp [hsol_len, hkr]
  have htake_bd : ∀ q ∈ sol.take st.length, q.1 + 1 < base ∧ q.2 + 1 < base :=
    fun q hq ↦ hsol_bd q (List.mem_of_mem_take hq)
  have hdecomp : st = st.dropLast ++ [(st[st.length - 1].1, st[st.length - 1].2)] :=
    (dropLast_append_last st hk1).symm
  have hlp : st.dropLast.length = st.length - 1 := List.length_dropLast
  have hq_len : (sol.take (st.length - 1)).length = st.length - 1 := by simp [hsol_len]; omega
  have htake_decomp : sol.take st.length = sol.take (st.length - 1) ++
      [((idxI ⟨st.length - 1, by omega⟩ : ℕ), (idxJ ⟨st.length - 1, by omega⟩ : ℕ))] := by
    have hdl : (sol.take st.length).dropLast = sol.take (st.length - 1) := by
      rw [List.dropLast_eq_take, List.take_take, htake_len, Nat.min_eq_left (by omega)]
    rw [← dropLast_append_last (sol.take st.length) (by omega), hdl]
    congr 2; simp [sol, solList, Nat.min_eq_left hkr]
  have htake_le_sol : ∀ k ≤ r, lexRank base r (sol.take k) ≤ lexRank base r sol := fun k hk ↦ by
    conv_rhs => rw [← List.take_append_drop k sol, lexRank_append base (by simp [hsol_len, hk])]
    exact Nat.le_add_right _ _
  have hfail_add : ¬ step3Holds A B st →
      lexRank base r (st.dropLast ++ [(st[st.length - 1].1, st[st.length - 1].2 + 1)]) ≤
        lexRank base r (sol.take st.length) := fun hn3 ↦ by
    have h1 := lexRank_snoc_add_pow base r st[st.length - 1].1 st[st.length - 1].2 st.dropLast
      (by omega)
    rw [← hdecomp, hlp, Nat.sub_add_cancel hk1] at h1
    exact h1 ▸ lexRank_add_pow_le_of_ne hb htake_len.symm hkr hst_bd htake_bd hle_take
      fun heq ↦ hn3 (heq ▸ step3Holds_of_eq_take hspec hk1 hkr)
  have hpref_dich :
      ¬ step3Holds A B st →
      (st.dropLast = sol.take (st.length - 1) ∧
        (st[st.length - 1].1 + 1) * base + (st[st.length - 1].2 + 2) ≤
          ((idxI ⟨st.length - 1, by omega⟩ : ℕ) + 1) * base +
            ((idxJ ⟨st.length - 1, by omega⟩ : ℕ) + 1)) ∨
      lexRank base r st.dropLast + base ^ (2 * (r - (st.length - 1))) ≤
        lexRank base r (sol.take (st.length - 1)) := fun hn3 ↦ by
    have hle1 := hfail_add hn3
    rw [lexRank_append base (by omega), hlp, htake_decomp,
      lexRank_append base (by omega), hq_len] at hle1
    have hrem : lexRank base (r - (st.length - 1))
        [((idxI ⟨st.length - 1, by omega⟩ : ℕ), (idxJ ⟨st.length - 1, by omega⟩ : ℕ))] <
        base ^ (2 * (r - (st.length - 1))) :=
      lexRank_lt_pow hb fun q hq ↦ by
        rw [List.mem_singleton] at hq; subst hq
        have := (idxI ⟨st.length - 1, by omega⟩).2; have := (idxJ ⟨st.length - 1, by omega⟩).2
        dsimp only [base, matchBase]; omega
    by_cases hpq : st.dropLast = sol.take (st.length - 1)
    · left; refine ⟨hpq, ?_⟩
      rw [hpq, show r - (st.length - 1) = (r - st.length) + 1 by omega,
        lexRank_singleton, lexRank_singleton] at hle1
      exact Nat.le_of_mul_le_mul_right
        (show _ * base ^ (2 * (r - st.length)) ≤ _ * base ^ (2 * (r - st.length)) by linarith)
        (pow_pos (by omega) _)
    · right
      have hle_pq : lexRank base r st.dropLast ≤ lexRank base r (sol.take (st.length - 1)) :=
        mul_le_of_dvd_of_lt_add
          (by simpa [hlp] using pow_dvd_lexRank base (r := r) (st := st.dropLast) (by omega))
          (by simpa [hq_len] using
            pow_dvd_lexRank base (r := r) (st := sol.take (st.length - 1)) (by omega))
          hrem (by omega)
      simpa [hlp] using lexRank_add_pow_le_of_ne hb (hlp.trans hq_len.symm) (by omega)
        (fun q hq ↦ hst_bd q (List.dropLast_subset _ hq))
        (fun q hq ↦ hsol_bd q (List.mem_of_mem_take hq)) hle_pq hpq
  have hnot_eq_last :
      ¬ (st[st.length - 1].2 + 1 < n) → ¬ (st[st.length - 1].1 + 1 < m - r + st.length) →
      ¬ ((st[st.length - 1].1 + 1) * base + (st[st.length - 1].2 + 2) ≤
        ((idxI ⟨st.length - 1, by omega⟩ : ℕ) + 1) * base +
          ((idxJ ⟨st.length - 1, by omega⟩ : ℕ) + 1)) := fun hnj hni hcoeff ↦ by
    have := (idxJ ⟨st.length - 1, by omega⟩).2
    have := strictMono_fin_le_sub hspec.1.1 ⟨st.length - 1, by omega⟩; nlinarith
  dsimp only [matchStep]
  split_ifs with h3 hlen hj hi hk
  · exact ⟨by simp, fun _ h ↦ by cases h⟩
  · refine ⟨by simp, fun st' h ↦ ?_⟩; injection h with hst'; subst hst'
    by_cases heq : st = sol.take st.length
    · obtain ⟨hd, tl, hdrop⟩ := List.exists_cons_of_ne_nil
        (fun hnil : sol.drop st.length = [] ↦ by
          have := congrArg List.length hnil; simp [hsol_len] at this; omega)
      have hhd : hd = ((idxI ⟨st.length, by omega⟩ : ℕ), (idxJ ⟨st.length, by omega⟩ : ℕ)) := by
        have h0 : (sol.drop st.length)[0]'(by rw [hdrop]; simp) = hd := by simp [hdrop]
        rw [← h0, List.getElem_drop]; simp [sol, solList]
      have hlast_eq : st[st.length - 1].1 = (idxI ⟨st.length - 1, by omega⟩ : ℕ) := by
        have h0 := congrArg (fun l : List (ℕ × ℕ) ↦ l[st.length - 1]?) heq
        rw [List.getElem?_eq_getElem hlast_lt,
          List.getElem?_eq_getElem (by omega : st.length - 1 < (sol.take st.length).length)] at h0
        simp only [List.getElem_take, sol, solList, List.getElem_ofFn, Option.some.injEq] at h0
        exact congrArg Prod.fst h0
      have hi_lt : st[st.length - 1].1 + 1 ≤ hd.1 := by
        rw [hhd, hlast_eq]; exact hspec.1.1 (Fin.mk_lt_mk.mpr (by omega))
      rw [lexRank_append base hkr]
      conv_rhs =>
        rw [← List.take_append_drop st.length sol,
          lexRank_append base (by omega), htake_len, hdrop]
      rw [← heq]; refine Nat.add_le_add_left ?_ _
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r - st.length ≠ 0)
      rw [ht, lexRank_singleton]; simp only [lexRank]
      exact le_trans (Nat.mul_le_mul_right _ (by nlinarith)) (Nat.le_add_right _ _)
    · have hgap := lexRank_add_pow_le_of_ne hb htake_len.symm hkr hst_bd htake_bd hle_take heq
      have := hst.2.2.1 (st.length - 1) hlast_lt
      exact le_trans (lexRank_snoc_le_of_add_pow_le hb hkr
        (by dsimp only [base, matchBase]; omega) (by dsimp only [base, matchBase]; omega) hgap)
        (htake_le_sol st.length hkr)
  · refine ⟨by simp, fun st' h ↦ ?_⟩; injection h with hst'; subst hst'
    exact le_trans (hfail_add h3) (htake_le_sol st.length hkr)
  · refine ⟨by simp, fun st' h ↦ ?_⟩; injection h with hst'; subst hst'
    rcases hpref_dich h3 with ⟨hpq, hcoeff⟩ | hgap
    · have := (idxJ ⟨st.length - 1, by omega⟩).2
      have hi_le : st[st.length - 1].1 + 1 ≤ (idxI ⟨st.length - 1, by omega⟩ : ℕ) := by nlinarith
      refine le_trans ?_ (htake_le_sol st.length hkr)
      rw [lexRank_append base (by omega), hlp, htake_decomp,
        lexRank_append base (by omega), hpq, hq_len,
        show r - (st.length - 1) = (r - st.length) + 1 by omega,
        lexRank_singleton, lexRank_singleton]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by nlinarith)) _
    · exact le_trans (lexRank_snoc_le_of_add_pow_le hb (by omega)
        (by dsimp only [base, matchBase]; omega) (by dsimp only [base, matchBase]; omega)
        (by simpa [hlp] using hgap)) (htake_le_sol (st.length - 1) (by omega))
  · refine ⟨by simp, fun st' h ↦ ?_⟩; injection h with hst'; subst hst'
    rcases hpref_dich h3 with ⟨_, hcoeff⟩ | hgap
    · exact absurd hcoeff (hnot_eq_last hj hi)
    · have hlp' : st.dropLast.dropLast.length = st.length - 2 := by
        simp [List.length_dropLast]; omega
      have h1 := lexRank_snoc_add_pow base r (st.dropLast[st.length - 2]'(by omega)).1
        (st.dropLast[st.length - 2]'(by omega)).2 st.dropLast.dropLast (by omega)
      have hp_decomp : st.dropLast =
          st.dropLast.dropLast ++ [st.dropLast[st.length - 2]'(by omega)] := by
        simpa [hlp, show st.length - 1 - 1 = st.length - 2 by omega] using
          (dropLast_append_last st.dropLast (by omega)).symm
      rw [← hp_decomp, hlp', show st.length - 2 + 1 = st.length - 1 by omega] at h1
      exact le_trans (h1 ▸ hgap) (htake_le_sol (st.length - 1) (by omega))
  · exfalso; rcases hpref_dich h3 with ⟨_, hcoeff⟩ | hgap
    · exact hnot_eq_last hj hi hcoeff
    · have hst1 : st.length = 1 := by omega
      have hdl0 : st.dropLast = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hdl0, hst1] at hgap
      simp only [Nat.sub_self, List.take_zero, lexRank_nil, zero_add] at hgap
      exact absurd hgap (not_le.mpr (pow_pos (by omega) _))

private lemma matchLoop_isSome_of_le_sol {m n r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hm : r ≤ m) {idxI : Fin r → Fin m} {idxJ : Fin r → Fin n}
    (hspec : IsPrefixMatchingSubmatrix A B idxI idxJ) (st : List (ℕ × ℕ))
    (hst : StateBounds m n r st)
    (hle : lexRank (matchBase m n) r st ≤ lexRank (matchBase m n) r (solList idxI idxJ)) :
    (matchLoop A B hm st).1.isSome := by
  rw [matchLoop]; simp only [hst, ↓reduceDIte]
  have ⟨hne, hnext⟩ := matchStep_lexRank_le_sol hm hspec hst hle
  match hstep : matchStep A B hm st hst with
  | .found _ _ => simp
  | .fail => exact absurd hstep hne
  | .next st' =>
    exact matchLoop_isSome_of_le_sol hm hspec st'
      (matchStep_stateBounds A B hm st hst hstep) (hnext st' hstep)
termination_by matchBase m n ^ (2 * r) - lexRank (matchBase m n) r st
decreasing_by
  have := matchStep_lexRank_lt A B hm st hst hstep
  have := lexRank_lt_pow_of_stateBounds hm (matchStep_stateBounds A B hm st hst hstep); omega

/-- Exact completeness characterization of Algorithm `aMatch` on arbitrary symmetric matrices:
the algorithm succeeds if and only if there exists a prefix-hereditary matching submatrix. -/
theorem matchSubmatrices_isSome_iff {m n r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (h1 : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n)
    (hA : A.IsSymm) (hB : B.IsSymm) :
    (matchSubmatrices A B h1 hm hn).isSome ↔
      ∃ (idxI : Fin r → Fin m) (idxJ : Fin r → Fin n),
        IsPrefixMatchingSubmatrix A B idxI idxJ := by
  constructor
  · intro h; rcases Option.isSome_iff_exists.mp h with ⟨⟨idxI, idxJ⟩, heq⟩
    exact ⟨idxI, idxJ, matchSubmatrices_sound h1 hm hn hA hB heq⟩
  · rintro ⟨idxI, idxJ, hspec⟩; change (matchLoop A B hm [(0, 0)]).1.isSome
    refine matchLoop_isSome_of_le_sol hm hspec [(0, 0)] (initial_stateBounds h1) ?_
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hsol : solList idxI idxJ = ((idxI 0 : ℕ), (idxJ 0 : ℕ)) ::
        List.ofFn fun ν : Fin r' ↦ ((idxI ν.succ : ℕ), (idxJ ν.succ : ℕ)) := by
      simp [solList, List.ofFn_succ]
    rw [hsol, lexRank_singleton]; simp only [lexRank]
    exact le_trans (Nat.mul_le_mul_right _ (by nlinarith)) (Nat.le_add_right _ _)

/-- Repaired completeness and correctness of Algorithm `aMatch` for Euclidean squared-distance
matrices `A = sqDistMatrix v` (as invoked in Algorithm `aLocate`). -/
theorem matchSubmatrices_correct_euclidean {m n r : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : Fin m → V)
    {B : Matrix (Fin n) (Fin n) ℝ} (h1 : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n) (hB : B.IsSymm) :
    (∀ idxI idxJ, matchSubmatrices (sqDistMatrix v) B h1 hm hn = some (idxI, idxJ) →
      IsMatchingSubmatrix (sqDistMatrix v) B idxI idxJ) ∧
    ((matchSubmatrices (sqDistMatrix v) B h1 hm hn).isSome ↔
      ∃ (idxI : Fin r → Fin m) (idxJ : Fin r → Fin n),
        IsMatchingSubmatrix (sqDistMatrix v) B idxI idxJ) := by
  have hA := isSymm_sqDistMatrix v
  refine ⟨fun idxI idxJ h ↦ (matchSubmatrices_sound h1 hm hn hA hB h).1, ?_⟩
  rw [matchSubmatrices_isSome_iff h1 hm hn hA hB]
  simp only [isPrefixMatchingSubmatrix_iff_of_sqDistMatrix]

/-! ### Non-Euclidean Counterexample for Theorem `tMatch` -/

/-- The `3 × 3` symmetric matrix `[[0, 0, 1], [0, 0, 2], [1, 2, 0]]`, whose upper-triangular
entries are pairwise distinct and whose bordered rank is `2`, while its leading `2 × 2` principal
submatrix has bordered rank `0`. -/
def nonEuclideanCounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with | 0, 2 | 2, 0 => 1 | 1, 2 | 2, 1 => 2 | _, _ => 0

/-- Definitional unfolding of `nonEuclideanCounterexampleMatrix`. -/
theorem nonEuclideanCounterexampleMatrix_def :
    nonEuclideanCounterexampleMatrix = Matrix.of fun i j ↦
      match i.1, j.1 with | 0, 2 | 2, 0 => 1 | 1, 2 | 2, 1 => 2 | _, _ => 0 := by rfl

@[simp, grind =]
theorem nonEuclideanCounterexampleMatrix_apply (i j : Fin 3) :
    nonEuclideanCounterexampleMatrix i j =
      match i.1, j.1 with | 0, 2 | 2, 0 => 1 | 1, 2 | 2, 1 => 2 | _, _ => 0 := by
  simp [nonEuclideanCounterexampleMatrix_def]

/-- Counterexample showing that Algorithm `aMatch` returns `none` (`FAIL`) on a symmetric
non-Euclidean matrix with pairwise distinct strictly upper-triangular entries even when
`IsMatchingSubmatrix A A id id` holds. -/
theorem tMatch_counterexample_non_euclidean :
    let A := nonEuclideanCounterexampleMatrix
    A.IsSymm ∧
    (∀ p₁ q₁ p₂ q₂ : Fin 3, p₁ < q₁ → p₂ < q₂ → A p₁ q₁ = A p₂ q₂ → p₁ = p₂ ∧ q₁ = q₂) ∧
    IsMatchingSubmatrix A A id id ∧
    matchSubmatrices (r := 3) A A (by omega) (by omega) (by omega) = none := by
  intro A; have hsymm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  refine ⟨hsymm, fun p₁ q₁ p₂ q₂ h1 h2 heq ↦ by
      fin_cases p₁ <;> fin_cases q₁ <;> fin_cases p₂ <;> fin_cases q₂ <;> simp_all [A],
    ⟨strictMono_id, Function.injective_id, rfl, ?_⟩, ?_⟩
  · rw [Matrix.submatrix_id_id, borderedRank_eq_rank_diff]
    set D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ A i.succ j.succ - A i.succ 0 - A 0 j.succ + A 0 0
    have hdet : D.det = -1 := by rw [Matrix.det_fin_two]; simp [D, A]; norm_num
    simpa [Fintype.card_fin] using
      Matrix.rank_of_isUnit D ((Matrix.isUnit_iff_isUnit_det D).mpr (by rw [hdet]; norm_num))
  · rw [Option.eq_none_iff_forall_ne_some]; intro p hp
    rcases (matchSubmatrices_isSome_iff (r := 3) (by omega) (by omega) (by omega)
      hsymm hsymm).mp (by rw [hp]; rfl) with ⟨idxI, _, hpref⟩
    have hI_id : idxI = id := by
      ext i; have := hpref.1.1 (by decide : (0 : Fin 3) < 1)
      have := hpref.1.1 (by decide : (1 : Fin 3) < 2)
      have := (idxI 2).2; fin_cases i <;> simp <;> omega
    have hbr2 := hpref.2 2 (by omega) (by omega)
    have hsub0 : A.submatrix (fun ν : Fin 2 ↦ idxI ⟨ν.1, lt_of_lt_of_le ν.2 (by omega)⟩)
        (fun ν : Fin 2 ↦ idxI ⟨ν.1, lt_of_lt_of_le ν.2 (by omega)⟩) = 0 := by
      ext i j; rw [hI_id]; fin_cases i <;> fin_cases j <;> simp [A]
    rw [hsub0, borderedRank_eq_rank_diff] at hbr2; simp only [Matrix.zero_apply] at hbr2
    rw [show (Matrix.of fun (_ _ : Fin 1) ↦ (0 : ℝ) - 0 - 0 + 0) = 0 by ext; simp,
      Matrix.rank_zero] at hbr2; omega

/-! ### Complexity Analysis (Theorem `tMatch` and Remark `rMatch`) -/

private lemma card_orderEmbedding_fin (k m : ℕ) : Fintype.card (Fin k ↪o Fin m) = m.choose k := by
  let S := Finset.powersetCard k (Finset.univ : Finset (Fin m))
  rw [← (by rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] :
      Fintype.card S = m.choose k)]
  refine Fintype.card_congr
    ⟨fun f ↦ ⟨Finset.univ.image f, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]⟩⟩,
      fun s ↦ s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2,
      fun f ↦ (Finset.orderEmbOfFin_unique'
        (by rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin])
        (fun x ↦ Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)).symm,
      fun s ↦ by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem s.1 _ i, fun hx ↦
          (Set.ext_iff.mp (Finset.range_orderEmbOfFin s.1
            (Finset.mem_powersetCard.mp s.2).2) x).mpr hx⟩⟩

private lemma card_strictInc_lists_le_choose {k m : ℕ} (S : Finset (List ℕ))
    (hS : ∀ l ∈ S, l.length = k ∧ (∀ (t : ℕ) (ht : t < l.length), l[t] < m) ∧
      (∀ (t₁ t₂ : ℕ) (h₁ : t₁ < t₂) (h₂ : t₂ < l.length), l[t₁]'(by omega) < l[t₂]'(by omega))) :
    S.card ≤ m.choose k := by
  rw [← card_orderEmbedding_fin k m]
  let φ : S → (Fin k ↪o Fin m) := fun ⟨l, hl⟩ ↦ OrderEmbedding.ofStrictMono
    (fun ν : Fin k ↦ ⟨l[ν.1]'(by have := (hS l hl).1; omega), (hS l hl).2.1 ν.1 _⟩)
    (fun a b hab ↦ Fin.mk_lt_mk.mpr ((hS l hl).2.2 a.1 b.1 hab (by have := (hS l hl).1; omega)))
  simpa [Fintype.card_coe] using Fintype.card_le_of_injective φ fun ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ heq ↦ by
    apply Subtype.ext; dsimp only; have := (hS l₁ hl₁).1; have := (hS l₂ hl₂).1
    refine List.ext_getElem (by omega) fun t ht₁ _ ↦ ?_
    simpa [φ, OrderEmbedding.ofStrictMono] using
      congrArg (fun f : Fin k ↪o Fin m ↦ (f ⟨t, by omega⟩ : ℕ)) heq

private lemma choose_mul_le_pow {m k : ℕ} : m.choose k * k ≤ m ^ k :=
  (Nat.mul_comm (m.choose k) k ▸
    Nat.mul_le_mul_right (m.choose k) (Nat.self_le_factorial k)).trans
    ((Nat.descFactorial_eq_factorial_mul_choose m k).symm.le.trans (Nat.descFactorial_le_pow m k))

private lemma choose_le_pow {m k : ℕ} : m.choose k ≤ m ^ k := by
  rw [← Nat.one_mul (m.choose k)]; exact (Nat.mul_le_mul_right _ (Nat.factorial_pos k)).trans
    ((Nat.descFactorial_eq_factorial_mul_choose m k).symm.le.trans (Nat.descFactorial_le_pow m k))

private lemma pair_eq_or_swap_of_upperTriangular_distinct {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (hB_dist : ∀ p₁ q₁ p₂ q₂ : Fin n, p₁ < q₁ → p₂ < q₂ → B p₁ q₁ = B p₂ q₂ → p₁ = p₂ ∧ q₁ = q₂)
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) (heq : B a b = B c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
  · exact Or.inl (hB_dist a b c d h1 h2 heq)
  · rw [symm_apply hB c d] at heq; exact Or.inr (hB_dist a b d c h1 h2 heq)
  · rw [symm_apply hB a b] at heq; exact Or.inr (hB_dist b a c d h1 h2 heq).symm
  · rw [symm_apply hB a b, symm_apply hB c d] at heq
    exact Or.inl (hB_dist b a d c h1 h2 heq).symm

/-- Bounding the cubic bordered-rank operation count across all distinct queried `i`-tuples
(Theorem `tMatch`). -/
theorem matchRankOps_le {m n r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (h1 : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n) :
    matchRankOps (matchSubmatricesRun A B h1 hm hn).2 ≤ r ^ 4 * m ^ r := by
  have hst_mem := matchLoop_stateBounds A B hm [(0, 0)] (initial_stateBounds h1)
  let L := ((matchSubmatricesRun A B h1 hm hn).2.map (List.map Prod.fst)).dedup
  rw [matchRankOps_def]; change (L.map fun is ↦ is.length ^ 3).sum ≤ r ^ 4 * m ^ r
  rw [← List.sum_toFinset _ (List.nodup_dedup _),
    ← Finset.sum_fiberwise_of_maps_to (g := List.length) (t := Finset.Icc 1 r) (fun is his ↦ by
      rcases List.mem_map.mp (List.mem_dedup.mp (List.mem_toFinset.mp his)) with ⟨st, hst, rfl⟩
      exact Finset.mem_Icc.mpr ⟨by simpa using (hst_mem st hst).1,
        by simpa using (hst_mem st hst).2.1⟩)]
  refine (Finset.sum_le_sum (g := fun _ ↦ m ^ r * r ^ 3) fun k hk ↦ ?_).trans_eq
    (by simp [Finset.sum_const, Nat.card_Icc]; ring)
  have hkr := (Finset.mem_Icc.mp hk).2
  rw [Finset.sum_congr rfl (fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]),
    Finset.sum_const, smul_eq_mul]
  have hcard : (L.toFinset.filter (fun l ↦ l.length = k)).card ≤ m.choose k :=
    card_strictInc_lists_le_choose _ fun l hl ↦ by
      rcases Finset.mem_filter.mp hl with ⟨hlL, hlen⟩
      rcases List.mem_map.mp (List.mem_dedup.mp (List.mem_toFinset.mp hlL)) with ⟨st, hst, rfl⟩
      have hbd := hst_mem st hst
      exact ⟨hlen, fun t ht ↦ by simpa using stateBounds_i_lt_m hm hbd (by simpa using ht),
        fun t₁ t₂ hlt h₂ ↦ by simpa using hbd.2.2.2.2.2 t₁ t₂ hlt (by simpa using h₂)⟩
  exact Nat.mul_le_mul (hcard.trans (choose_le_pow.trans (Nat.pow_le_pow_right (by omega) hkr)))
    (Nat.pow_le_pow_left hkr 3)

private lemma getElem_map_eq_of_eq {α β : Type*} {f : α → β} {s₁ s₂ : List α}
    (heq : s₁.map f = s₂.map f) {t : ℕ} (h₁ : t < s₁.length) (h₂ : t < s₂.length) :
    f s₁[t] = f s₂[t] := by
  have := congrArg (fun l : List β ↦ l[t]?) heq
  simpa [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] using this

private lemma card_states_eq_fst_le {k : ℕ} (S : Finset (List (ℕ × ℕ))) (is : List ℕ)
    (P : Finset (List ℕ)) (J : List ℕ → Finset ℕ) (cP cJ : ℕ)
    (hk : 1 ≤ k) (hlen : ∀ st ∈ S, st.length = k) (hI : ∀ st ∈ S, st.map Prod.fst = is)
    (hpref : ∀ st ∈ S, st.dropLast.map Prod.snd ∈ P)
    (hlast : ∀ st (hst : st ∈ S),
      (st[k - 1]'(by have := hlen st hst; omega)).2 ∈ J (st.dropLast.map Prod.snd))
    (hP : P.card ≤ cP) (hJ : ∀ p ∈ P, (J p).card ≤ cJ) : S.card ≤ cP * cJ := by
  let U : Finset (List ℕ × ℕ) := P.biUnion fun p ↦ (J p).image fun j ↦ (p, j)
  have hU_card : U.card ≤ cP * cJ :=
    Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans <|
      (Finset.sum_le_sum hJ).trans (by simpa [Finset.sum_const] using Nat.mul_le_mul_right cJ hP)
  refine le_trans ?_ hU_card
  let φ : S → U := fun ⟨st, hst⟩ ↦
    ⟨(st.dropLast.map Prod.snd, (st[k - 1]'(by have := hlen st hst; omega)).2),
      Finset.mem_biUnion.mpr ⟨_, hpref st hst, Finset.mem_image.mpr ⟨_, hlast st hst, rfl⟩⟩⟩
  have hinj : Function.Injective φ := by
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ heq; apply Subtype.ext; dsimp only
    have h1 := hlen s₁ hs₁; have h2 := hlen s₂ hs₂
    have hIeq := (hI s₁ hs₁).trans (hI s₂ hs₂).symm
    have hPeq : s₁.dropLast.map Prod.snd = s₂.dropLast.map Prod.snd := congrArg (·.1.1) heq
    have hLeq : (s₁[k - 1]'(by omega)).2 = (s₂[k - 1]'(by omega)).2 := congrArg (·.1.2) heq
    refine List.ext_getElem (by omega) fun t ht₁ ht₂ ↦
      Prod.ext (getElem_map_eq_of_eq hIeq ht₁ ht₂) ?_
    by_cases htl : t < k - 1
    · have h := getElem_map_eq_of_eq hPeq
        (by simp [List.length_dropLast, h1]; omega) (by simp [List.length_dropLast, h2]; omega)
      rwa [List.getElem_dropLast, List.getElem_dropLast] at h
    · obtain rfl : t = k - 1 := by omega
      exact hLeq
  simpa [Fintype.card_coe] using Fintype.card_le_of_injective φ hinj

private lemma validState_prefix_nodup_lt {m n r k : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} {st : List (ℕ × ℕ)} (hv : ValidState A B r st)
    (hlen : st.length = k) :
    (st.dropLast.map Prod.snd).length = k - 1 ∧
      (st.dropLast.map Prod.snd).Nodup ∧ ∀ x ∈ st.dropLast.map Prod.snd, x < n := by
  refine ⟨by simp [List.length_dropLast, hlen], ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]; intro a b hab; by_contra hne
    simp only [List.getElem_map, List.getElem_dropLast] at hab
    have := by simpa [List.length_dropLast] using a.2
    have := by simpa [List.length_dropLast] using b.2
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hv.2.1 a.1 b.1 hlt (by omega) hab
    · exact hv.2.1 b.1 a.1 hgt (by omega) hab.symm
  · intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
    simp only [List.length_map, List.length_dropLast] at ht
    simpa [List.getElem_dropLast] using hv.1.2.2.2.2.1 t (by omega)

private lemma prefix_pair_eq_of_same_i {m n r k : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hm : r ≤ m) (hB : B.IsSymm)
    (hB_dist : ∀ p₁ q₁ p₂ q₂ : Fin n, p₁ < q₁ → p₂ < q₂ → B p₁ q₁ = B p₂ q₂ → p₁ = p₂ ∧ q₁ = q₂)
    {s₁ s₂ : List (ℕ × ℕ)} (hv₁ : ValidState A B r s₁) (hv₂ : ValidState A B r s₂)
    (h1 : s₁.length = k) (h2 : s₂.length = k) (hI : s₁.map Prod.fst = s₂.map Prod.fst)
    {t : ℕ} (ht0 : 0 < t) (ht : t + 1 < k) :
    ((s₁[0]'(by omega)).2 = (s₂[0]'(by omega)).2 ∧
        (s₁[t]'(by omega)).2 = (s₂[t]'(by omega)).2) ∨
      ((s₁[0]'(by omega)).2 = (s₂[t]'(by omega)).2 ∧
        (s₁[t]'(by omega)).2 = (s₂[0]'(by omega)).2) := by
  have hBeq : B ⟨(s₁[0]'(by omega)).2, hv₁.1.2.2.2.2.1 0 (by omega)⟩
        ⟨(s₁[t]'(by omega)).2, hv₁.1.2.2.2.2.1 t (by omega)⟩ =
      B ⟨(s₂[0]'(by omega)).2, hv₂.1.2.2.2.2.1 0 (by omega)⟩
        ⟨(s₂[t]'(by omega)).2, hv₂.1.2.2.2.2.1 t (by omega)⟩ := by
    rw [← hv₁.2.2.1 0 t (by omega) (by omega) (stateBounds_i_lt_m hm hv₁.1 (by omega))
        (stateBounds_i_lt_m hm hv₁.1 (by omega)) _ _,
      ← hv₂.2.2.1 0 t (by omega) (by omega) (stateBounds_i_lt_m hm hv₂.1 (by omega))
        (stateBounds_i_lt_m hm hv₂.1 (by omega)) _ _]
    congr 1 <;> exact Fin.ext (getElem_map_eq_of_eq hI (by omega) (by omega))
  rcases pair_eq_or_swap_of_upperTriangular_distinct hB hB_dist
      (fun h ↦ hv₁.2.1 0 t ht0 (by omega) (congrArg Fin.val h))
      (fun h ↦ hv₂.2.1 0 t ht0 (by omega) (congrArg Fin.val h)) hBeq
    with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨congrArg Fin.val ha, congrArg Fin.val hb⟩
  · exact Or.inr ⟨congrArg Fin.val ha, congrArg Fin.val hb⟩

private lemma card_by_prefix_bound {m n r k cP : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hm : r ≤ m) (hn : r ≤ n)
    (T : Finset (List (ℕ × ℕ)))
    (hT : ∀ st ∈ T, ValidState A B r st ∧ st.length = k) (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (hP_ex : ∀ is ∈ T.image (List.map Prod.fst),
      ∃ P : Finset (List ℕ), P.card ≤ cP ∧
        (∀ p ∈ P, p.length = k - 1 ∧ p.Nodup ∧ ∀ x ∈ p, x < n) ∧
        (∀ st ∈ T, st.map Prod.fst = is → st.dropLast.map Prod.snd ∈ P)) :
    (T.filter (isAdmissibleJ n)).card ≤ m.choose k * (cP * (n - k + 1)) ∧
      T.card ≤ m.choose k * (cP * (n + 1)) := by
  classical
  have hI_card : (T.image (List.map Prod.fst)).card ≤ m.choose k :=
    card_strictInc_lists_le_choose _ fun l hl ↦ by
      rcases Finset.mem_image.mp hl with ⟨st, hst, rfl⟩; have ⟨hv, hlen⟩ := hT st hst
      exact ⟨by simpa using hlen,
        fun t ht ↦ by simpa using stateBounds_i_lt_m hm hv.1 (by simpa using ht),
        fun t₁ t₂ hlt h₂ ↦ by simpa using hv.1.2.2.2.2.2 t₁ t₂ hlt (by simpa using h₂)⟩
  have hsplit : ∀ (Q : List (ℕ × ℕ) → Prop) [DecidablePred Q] (J : List ℕ → Finset ℕ) (cJ : ℕ),
      (∀ p, p.length = k - 1 → p.Nodup → (∀ x ∈ p, x < n) → (J p).card ≤ cJ) →
      (∀ st (hst : st ∈ T), Q st →
        (st[k - 1]'(by have := (hT st hst).2; omega)).2 ∈ J (st.dropLast.map Prod.snd)) →
      (T.filter Q).card ≤ m.choose k * (cP * cJ) := fun Q _ J cJ hJ hmem ↦ by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := List.map Prod.fst) (t := T.image (List.map Prod.fst))
      (fun st hst ↦ Finset.mem_image_of_mem _ (Finset.mem_filter.mp hst).1)]
    have heq : ∀ is ∈ T.image (List.map Prod.fst),
        ∑ _st ∈ (T.filter Q).filter (fun st ↦ st.map Prod.fst = is), 1 ≤ cP * cJ := by
      intro is his; rw [← Finset.card_eq_sum_ones]
      rcases hP_ex is his with ⟨P, hPc, hPprop, hPmem⟩
      exact card_states_eq_fst_le _ is P J cP cJ hk1
        (fun st hst ↦ (hT st (Finset.mem_filter.mp (Finset.mem_filter.mp hst).1).1).2)
        (fun st hst ↦ (Finset.mem_filter.mp hst).2)
        (fun st hst ↦ hPmem st (Finset.mem_filter.mp (Finset.mem_filter.mp hst).1).1
          (Finset.mem_filter.mp hst).2)
        (fun st hst ↦ hmem st (Finset.mem_filter.mp (Finset.mem_filter.mp hst).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hst).1).2)
        hPc (fun p hp ↦ have ⟨h1, h2, h3⟩ := hPprop p hp; hJ p h1 h2 h3)
    exact (Finset.sum_le_sum heq).trans
      (by simpa [Finset.sum_const] using Nat.mul_le_mul_right _ hI_card)
  refine ⟨hsplit (isAdmissibleJ n) (fun p ↦ Finset.range n \ p.toFinset) (n - k + 1)
    (fun p h1 h2 h3 ↦ by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (fun x hx ↦
        Finset.mem_range.mpr (h3 x (List.mem_toFinset.mp hx))), Finset.card_range,
        List.toFinset_card_of_nodup h2, h1]; omega)
    (fun st hst hadm ↦ by
      have hlen := (hT st hst).2
      have hlast : st.getLast? = some (st[k - 1]'(by omega)) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; simp [hlen]
      have h := (isAdmissibleJ_def n st ▸ hadm); simp only [hlast] at h
      rw [Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset, List.mem_map]
      exact ⟨h.1, fun ⟨q, hq, hqj⟩ ↦ h.2 q hq hqj⟩), ?_⟩
  simpa using hsplit (fun _ ↦ True) (fun _ ↦ Finset.range (n + 1)) (n + 1)
    (fun _ _ _ _ ↦ by simp) (fun st hst _ ↦ Finset.mem_range.mpr (by
      have ⟨hv, hlen⟩ := hT st hst; have := hv.1.2.2.2.1 (k - 1) (by omega); omega))

private lemma level_card_bounds {m n r k : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hm : r ≤ m) (hn : r ≤ n) (hB : B.IsSymm)
    (hB_dist : ∀ p₁ q₁ p₂ q₂ : Fin n, p₁ < q₁ → p₂ < q₂ → B p₁ q₁ = B p₂ q₂ → p₁ = p₂ ∧ q₁ = q₂)
    (T : Finset (List (ℕ × ℕ)))
    (hT : ∀ st ∈ T, ValidState A B r st ∧ st.length = k) (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    ((T.filter (isAdmissibleJ n)).card * k ≤ if k = 2 then m ^ 2 * n ^ 2 else m ^ r * n) ∧
    (T.card ≤ if k = 1 then 2 * (m ^ r * n) else if k = 2 then m ^ 2 * n ^ 2 else m ^ r * n) := by
  by_cases hk_1 : k = 1
  · subst hk_1
    have ⟨ha, ht⟩ := card_by_prefix_bound (cP := 1) hm hn T hT hk1 hkr fun _ _ ↦
      ⟨{[]}, by simp, fun p hp ↦ by rw [Finset.mem_singleton] at hp; subst hp; simp,
        fun st hst _ ↦ Finset.mem_singleton.mpr (List.eq_nil_of_length_eq_zero
          (by simp [List.length_dropLast, (hT st hst).2]))⟩
    have : m ≤ m ^ r := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ m) hkr
    simp only [Nat.choose_one_right, one_mul, OfNat.one_ne_ofNat, ↓reduceIte, mul_one] at ha ht ⊢
    exact ⟨by rw [show n - 1 + 1 = n by omega] at ha; nlinarith, by nlinarith⟩
  · by_cases hk_2 : k = 2
    · subst hk_2
      have ⟨ha, ht⟩ := card_by_prefix_bound (cP := n) hm hn T hT hk1 hkr fun _ _ ↦
        ⟨(Finset.range n).image fun a ↦ [a], Finset.card_image_le.trans (by simp),
          fun p hp ↦ by rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
                        exact ⟨rfl, by simp, fun x hx ↦
                          (List.mem_singleton.mp hx) ▸ Finset.mem_range.mp ha⟩,
          fun st hst _ ↦ by
            have ⟨hv, hlen⟩ := hT st hst
            have hdl : st.dropLast.map Prod.snd = [(st[0]'(by omega)).2] :=
              List.ext_getElem (by simp [List.length_dropLast, hlen]) fun t ht₁ _ ↦ by
                obtain rfl : t = 0 := by simp [List.length_dropLast, hlen] at ht₁; omega
                simp [List.getElem_dropLast]
            exact hdl ▸ Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr
              (hv.1.2.2.2.2.1 0 (by omega)), rfl⟩⟩
      have hm2 : m.choose 2 * 2 ≤ m ^ 2 := choose_mul_le_pow
      simp only [↓reduceIte, OfNat.ofNat_ne_one]
      have h1 := (Nat.mul_le_mul_right 2 ha).trans_eq
        (by ring : _ = (m.choose 2 * 2) * (n * (n - 2 + 1)))
      have h2 := ht.trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left n (by omega : n + 1 ≤ 2 * n)))
      exact ⟨(h1.trans (Nat.mul_le_mul hm2
          (Nat.mul_le_mul_left n (by omega : n - 2 + 1 ≤ n)))).trans_eq (by ring),
        (h2.trans_eq (by ring : _ = (m.choose 2 * 2) * n ^ 2)).trans (Nat.mul_le_mul_right _ hm2)⟩
    · by_cases hk_3 : k = 3
      · subst hk_3
        have ⟨ha, ht⟩ := card_by_prefix_bound (cP := 2) hm hn T hT hk1 hkr fun is his ↦ by
          rcases Finset.mem_image.mp his with ⟨st₀, hst₀, rfl⟩; have ⟨hv₀, hlen₀⟩ := hT st₀ hst₀
          let a := (st₀[0]'(by omega)).2; let b := (st₀[1]'(by omega)).2
          have := hv₀.1.2.2.2.2.1 0 (by omega); have := hv₀.1.2.2.2.2.1 1 (by omega)
          have hab_ne : a ≠ b := hv₀.2.1 0 1 (by omega) (by omega)
          refine ⟨{[a, b], [b, a]}, Finset.card_le_two, fun p hp ↦ ?_, fun st hst hI ↦ ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl <;> exact ⟨rfl, by simp [hab_ne, hab_ne.symm], fun x hx ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> omega⟩
          · have ⟨hv, hlen⟩ := hT st hst
            have hdl : st.dropLast.map Prod.snd = [(st[0]'(by omega)).2, (st[1]'(by omega)).2] :=
              List.ext_getElem (by simp [List.length_dropLast, hlen]) fun t ht₁ _ ↦ by
                have : t = 0 ∨ t = 1 := by simp [List.length_dropLast, hlen] at ht₁; omega
                rcases this with rfl | rfl <;> simp [List.getElem_dropLast]
            rw [hdl]; rcases prefix_pair_eq_of_same_i hm hB hB_dist hv hv₀ hlen hlen₀ hI (t := 1)
              (by omega) (by omega) with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, a, b]
        have hm3 : m.choose 3 * 6 ≤ m ^ r := by
          have h := (Nat.descFactorial_eq_factorial_mul_choose m 3).symm.le.trans
            (Nat.descFactorial_le_pow m 3); rw [mul_comm] at h
          exact (by simpa [Nat.factorial] using h : m.choose 3 * 6 ≤ m ^ 3).trans
            (Nat.pow_le_pow_right (by omega) hkr)
        simp only [show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
        have : n - 3 + 1 ≤ n := by omega
        exact ⟨by nlinarith, by nlinarith⟩
      · have : 4 ≤ k := by omega
        have ⟨ha, ht⟩ := card_by_prefix_bound (cP := 1) hm hn T hT hk1 hkr fun is his ↦ by
          rcases Finset.mem_image.mp his with ⟨st₀, hst₀, rfl⟩; have ⟨hv₀, hlen₀⟩ := hT st₀ hst₀
          refine ⟨{st₀.dropLast.map Prod.snd}, by simp,
            fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ validState_prefix_nodup_lt hv₀ hlen₀,
            fun st hst hI ↦ Finset.mem_singleton.mpr ?_⟩
          have ⟨hv, hlen⟩ := hT st hst
          have h0 : (st[0]'(by omega)).2 = (st₀[0]'(by omega)).2 := by
            rcases prefix_pair_eq_of_same_i hm hB hB_dist hv hv₀ hlen hlen₀ hI (t := 1)
              (by omega) (by omega) with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1
            · rcases prefix_pair_eq_of_same_i hm hB hB_dist hv hv₀ hlen hlen₀ hI (t := 2)
                (by omega) (by omega) with ⟨h2, _⟩ | ⟨h2, _⟩
              · exact h2
              · exact absurd (h1.symm.trans h2) (hv₀.2.1 1 2 (by omega) (by omega))
          refine List.ext_getElem (by simp [List.length_dropLast, hlen, hlen₀]) fun t ht₁ _ ↦ ?_
          simp only [List.length_map, List.length_dropLast, hlen] at ht₁
          simp only [List.getElem_map, List.getElem_dropLast]
          by_cases ht0 : t = 0
          · subst ht0; exact h0
          · rcases prefix_pair_eq_of_same_i hm hB hB_dist hv hv₀ hlen hlen₀ hI (t := t)
              (by omega) (by omega) with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2
            · exact absurd (h0.symm.trans h1) (hv₀.2.1 0 t (by omega) (by omega))
        have hmk : m.choose k * k ≤ m ^ r :=
          choose_mul_le_pow.trans (Nat.pow_le_pow_right (by omega) hkr)
        have : m.choose k * 2 ≤ m ^ r := (Nat.mul_le_mul_left _ (by omega : 2 ≤ k)).trans hmk
        simp only [hk_1, hk_2, ↓reduceIte, one_mul] at ha ht ⊢
        have : n - k + 1 ≤ n := by omega
        exact ⟨by nlinarith, by nlinarith⟩

private lemma trace_sum_fiberwise {m n r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (h1 : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n)
    (hA : A.IsSymm) (hB : B.IsSymm) (f : List (ℕ × ℕ) → ℕ) :
    ((matchSubmatricesRun A B h1 hm hn).2.map f).sum = ∑ k ∈ Finset.Icc 1 r,
      ∑ st ∈ (matchSubmatricesRun A B h1 hm hn).2.toFinset.filter (fun st ↦ st.length = k),
        f st := by
  have hvalid : ∀ st ∈ (matchSubmatricesRun A B h1 hm hn).2, ValidState A B r st := fun st hst ↦
    ((matchLoop_trace_props hm hA hB [(0, 0)] (initial_validState A B h1)).2.1 st hst).1
  rw [← List.sum_toFinset _ (matchSubmatricesRun_trace_nodup h1 hm hn hA hB),
    ← Finset.sum_fiberwise_of_maps_to (g := List.length) (t := Finset.Icc 1 r) (fun st hst ↦
      Finset.mem_Icc.mpr ⟨(hvalid st (List.mem_toFinset.mp hst)).1.1,
        (hvalid st (List.mem_toFinset.mp hst)).1.2.1⟩)]

/-- Explicit upper bound on the number of real-number comparisons performed by Algorithm `aMatch`
when `B` has pairwise distinct strictly upper-triangular entries (Theorem `tMatch`). -/
theorem matchComparisons_le {m n r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (h1 : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n)
    (hA : A.IsSymm) (hB : B.IsSymm)
    (hB_dist : ∀ p₁ q₁ p₂ q₂ : Fin n, p₁ < q₁ → p₂ < q₂ → B p₁ q₁ = B p₂ q₂ → p₁ = p₂ ∧ q₁ = q₂) :
    matchComparisons n (matchSubmatricesRun A B h1 hm hn).2 ≤ r * m ^ r * n + m ^ 2 * n ^ 2 := by
  have hvalid : ∀ st ∈ (matchSubmatricesRun A B h1 hm hn).2, ValidState A B r st := fun st hst ↦
    ((matchLoop_trace_props hm hA hB [(0, 0)] (initial_validState A B h1)).2.1 st hst).1
  rw [matchComparisons_def, trace_sum_fiberwise h1 hm hn hA hB]
  refine (Finset.sum_le_sum (g := fun k ↦ if k = 2 then m ^ 2 * n ^ 2 else m ^ r * n)
    fun k hk ↦ by
      rw [← Finset.sum_filter, Finset.sum_congr rfl (fun st hst ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp hst).1).2), Finset.sum_const, smul_eq_mul]
      exact (level_card_bounds hm hn hB hB_dist _
        (fun st hst ↦ ⟨hvalid st (List.mem_toFinset.mp (Finset.mem_filter.mp hst).1),
          (Finset.mem_filter.mp hst).2⟩) (Finset.mem_Icc.mp hk).1
        (Finset.mem_Icc.mp hk).2).1).trans ?_
  by_cases h2 : 2 ∈ Finset.Icc 1 r
  · rw [← Finset.add_sum_erase _ _ h2, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      Finset.sum_congr rfl (fun k hk ↦ ite_eq_right_iff.mpr
        fun heq ↦ absurd heq (Finset.ne_of_mem_erase hk)),
      Finset.sum_const, Finset.card_erase_of_mem h2, Nat.card_Icc, smul_eq_mul]
    have := Nat.mul_le_mul_right (m ^ r * n) (show r + 1 - 1 - 1 ≤ r by omega); linarith
  · rw [Finset.sum_congr rfl (fun k hk ↦ ite_eq_right_iff.mpr
        fun (heq : k = 2) ↦ absurd (heq ▸ hk) h2),
      Finset.sum_const, Nat.card_Icc, smul_eq_mul, show r + 1 - 1 = r by omega]; nlinarith

/-- Explicit upper bound on the total number of loop iterations (visited states) of Algorithm
`aMatch` when `B` has pairwise distinct strictly upper-triangular entries. -/
theorem matchTrace_length_le {m n r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (h1 : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n)
    (hA : A.IsSymm) (hB : B.IsSymm)
    (hB_dist : ∀ p₁ q₁ p₂ q₂ : Fin n, p₁ < q₁ → p₂ < q₂ → B p₁ q₁ = B p₂ q₂ → p₁ = p₂ ∧ q₁ = q₂) :
    (matchSubmatricesRun A B h1 hm hn).2.length ≤ (2 * r + 2) * (m ^ r * n + m ^ 2 * n ^ 2) := by
  have hvalid : ∀ st ∈ (matchSubmatricesRun A B h1 hm hn).2, ValidState A B r st := fun st hst ↦
    ((matchLoop_trace_props hm hA hB [(0, 0)] (initial_validState A B h1)).2.1 st hst).1
  rw [show (matchSubmatricesRun A B h1 hm hn).2.length =
      ((matchSubmatricesRun A B h1 hm hn).2.map fun _ ↦ 1).sum by simp,
    trace_sum_fiberwise h1 hm hn hA hB]
  refine (Finset.sum_le_sum (g := fun _ ↦ 2 * (m ^ r * n + m ^ 2 * n ^ 2)) fun k hk ↦ by
    rw [← Finset.card_eq_sum_ones]
    have hbd := (level_card_bounds hm hn hB hB_dist _
      (fun st hst ↦ ⟨hvalid st (List.mem_toFinset.mp (Finset.mem_filter.mp hst).1),
        (Finset.mem_filter.mp hst).2⟩) (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2).2
    split_ifs at hbd <;> omega).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, show r + 1 - 1 = r by omega, ← mul_assoc,
    mul_comm r 2]; exact Nat.mul_le_mul_right _ (by omega)

/-- Fixed-`r` asymptotic `O(m^r n + m^2 n^2)` operation bound for Algorithm `aMatch`
(Theorem `tMatch`). -/
theorem matchTotalOps_bigO (r : ℕ) :
    ∃ C : ℕ, ∀ {m n : ℕ} (h1 : 1 ≤ r) (hm : r ≤ m) (hn : r ≤ n)
      (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ), A.IsSymm → B.IsSymm →
      (∀ p₁ q₁ p₂ q₂ : Fin n, p₁ < q₁ → p₂ < q₂ → B p₁ q₁ = B p₂ q₂ → p₁ = p₂ ∧ q₁ = q₂) →
      matchComparisons n (matchSubmatricesRun A B h1 hm hn).2 +
        matchRankOps (matchSubmatricesRun A B h1 hm hn).2 ≤ C * (m ^ r * n + m ^ 2 * n ^ 2) := by
  refine ⟨r + r ^ 4 + 1, fun {m n} h1 hm hn A B hA hB hB_dist ↦ ?_⟩
  have := matchComparisons_le h1 hm hn hA hB hB_dist; have := matchRankOps_le A B h1 hm hn
  have : r ^ 4 * m ^ r ≤ r ^ 4 * (m ^ r * n) :=
    (show r ^ 4 * m ^ r = r ^ 4 * (m ^ r * 1) by ring) ▸
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have : (r + r ^ 4 + 1) * (m ^ r * n + m ^ 2 * n ^ 2) =
      (r * m ^ r * n + m ^ 2 * n ^ 2) + r ^ 4 * (m ^ r * n) +
        (m ^ r * n + (r + r ^ 4) * (m ^ 2 * n ^ 2)) := by ring
  omega

/-- Exact number of admissible candidate tuples (`i_1 < ... < i_r` and `j_1, ..., j_r` pairwise
distinct) considered by the naive brute-force search in Remark `rMatch`. -/
theorem card_admissibleMatchPairs (m n r : ℕ) :
    Nat.card { p : (Fin r → Fin m) × (Fin r → Fin n) //
      StrictMono p.1 ∧ Function.Injective p.2 } = m.choose r * n.descFactorial r := by
  let e : { p : (Fin r → Fin m) × (Fin r → Fin n) //
      StrictMono p.1 ∧ Function.Injective p.2 } ≃ (Fin r ↪o Fin m) × (Fin r ↪ Fin n) :=
    ⟨fun ⟨⟨f, g⟩, hf, hg⟩ ↦ (OrderEmbedding.ofStrictMono f hf, ⟨g, hg⟩),
      fun ⟨f, g⟩ ↦ ⟨(f, g), f.strictMono, g.injective⟩,
      fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod,
    card_orderEmbedding_fin, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- Remark `rMatch` specialization to `r = 4`: as a function of `l = max m n`, Algorithm `aMatch`
uses at most `261 * l ^ 5` real-number operations (`O(l^5)` versus `O(l^8)` brute force). -/
theorem matchTotalOps_four_le_pow_five {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n)
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hB_dist : ∀ p₁ q₁ p₂ q₂ : Fin n, p₁ < q₁ → p₂ < q₂ → B p₁ q₁ = B p₂ q₂ → p₁ = p₂ ∧ q₁ = q₂) :
    matchComparisons n (matchSubmatricesRun A B (by omega) hm hn).2 +
      matchRankOps (matchSubmatricesRun A B (by omega) hm hn).2 ≤ 261 * (max m n) ^ 5 := by
  set l := max m n; have hml : m ≤ l := le_max_left m n; have hnl : n ≤ l := le_max_right m n
  have hl1 : 1 ≤ l := by omega
  have := matchComparisons_le (r := 4) (by omega) hm hn hA hB hB_dist
  have := matchRankOps_le (r := 4) A B (by omega) hm hn
  have : m ^ 4 * n ≤ l ^ 5 := (Nat.mul_le_mul (Nat.pow_le_pow_left hml 4) hnl).trans_eq (by ring)
  have : m ^ 2 * n ^ 2 ≤ l ^ 5 :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left hml 2) (Nat.pow_le_pow_left hnl 2)).trans
      ((show l ^ 2 * l ^ 2 = l ^ 4 * 1 by ring) ▸ (Nat.mul_le_mul_left _ hl1).trans_eq (by ring))
  have : m ^ 4 ≤ l ^ 5 := (by simpa using Nat.pow_le_pow_left hml 4 : m ^ 4 ≤ l ^ 4 * 1).trans
    ((Nat.mul_le_mul_left _ hl1).trans_eq (by ring))
  nlinarith

end

end Papers.arxiv_2403_00698
