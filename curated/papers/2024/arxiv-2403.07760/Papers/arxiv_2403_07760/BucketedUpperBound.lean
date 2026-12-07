module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Simplified Tight Bounds
   for Monotone Minimal Perfect Hashing", arXiv:2403.07760, https://arxiv.org/abs/2403.07760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07760.BBPV
public import Papers.arxiv_2403_07760.LargeUniverse

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 (Part 3): Kosolobov's Bucketed $O(n \log\log\log(u/n))$ MMPHF and Tight Upper Bounds

This module formalizes Dmitry Kosolobov's bucketed MMPHF extension from Section 2
(`\label{sec:prelim}`, line 108) of *Simplified Tight Bounds for Monotone Minimal Perfect Hashing*
(`arXiv:2403.07760`), together with the unified deterministic and randomized tight upper bounds and
unconditional non-degenerate non-vacuity witnesses for the main theorems:

* `select1`, `unaryBlocks`, `concatSegments`: explicit unary bit-array `B[1..2n]` encoding bucket
  counts `10^{n_i}`, concatenated bucket BBPV payloads `P`, and navigation marker array `N` with
  `select1` queries (zero per-bucket pointers).
* `exists_kosolobov_bucketed_mmphf`: for every `2 ≤ n` and `2 * n ≤ u`, constructs a deterministic
  MMPHF using at most `140 * n * iterLog3 (u / n) + Nat.clog 2 (Nat.clog 2 u + 2)` bits by
  splitting `[0..u)` into `n` buckets of width `b = ⌈u/n⌉`, handling full buckets (`n_j = b`) via
  `x % b`, storing small buckets (`n_j ≤ T_b`) in one global static function, and applying
  `exists_bbpv_mmphf` on each large bucket (`T_b < n_j < b`).
* `deterministic_mmphf_upper_bound`, `deterministic_mmphf_upper_bound_sharp_regime`,
  `randomized_mmphf_upper_bound`: unified tight upper bounds matching
  `deterministic_mmphf_lower_bound` and `randomized_mmphf_lower_bound`.
* `deterministic_mmphf_nonvacuous`, `randomized_mmphf_nonvacuous`: unconditional non-degenerate
  joint-hypothesis witnesses showing the main lower-bound hypotheses are jointly satisfiable on
  intended-domain MMPHFs (`n ≥ 2`, `u ≥ (1 + ε) * n`).
-/

public section

namespace Papers.arxiv_2403_07760

/-! ### Unary Bit Arrays, `select1`, and Concatenated Variable-Length Segments -/

/-- Auxiliary `select1`: returns the 0-based position (offset by `pos`) of the `k`-th `true` bit
in `l` (0-indexed: `k = 0` finds the first `true`). -/
def select1Aux : ℕ → ℕ → List Bool → ℕ
  | _, pos, [] => pos
  | k, pos, true :: xs => if k = 0 then pos else select1Aux (k - 1) (pos + 1) xs
  | k, pos, false :: xs => select1Aux k (pos + 1) xs

/-- Position (0-indexed) of the `k`-th `true` bit in bitstring `B`. -/
def select1 (B : List Bool) (k : ℕ) : ℕ :=
  select1Aux k 0 B

/-- Unary bitstring `(1 0^{lens 0}) (1 0^{lens 1}) ... (1 0^{lens (m - 1)})`. -/
def unaryBlocks (m : ℕ) (lens : ℕ → ℕ) : List Bool :=
  (List.range m).flatMap fun j => true :: List.replicate (lens j) false

/-- Concatenation of variable-length bitstring segments `segs 0 ++ ... ++ segs (m - 1)`. -/
def concatSegments (m : ℕ) (segs : ℕ → List Bool) : List Bool :=
  (List.range m).flatMap segs

private lemma select1Aux_append (A B : List Bool) :
    ∀ k pos,
      select1Aux k pos (A ++ B) =
        if k < A.count true then select1Aux k pos A
        else select1Aux (k - A.count true) (pos + A.length) B := by
  induction A with
  | nil =>
    intro k pos
    simp
  | cons b xs ih =>
    intro k pos
    cases b with
    | false =>
      simp only [List.cons_append, select1Aux, List.count_cons, beq_iff_eq, Bool.false_eq_true,
        ↓reduceIte, add_zero, List.length_cons]
      rw [ih k (pos + 1)]
      rw [show pos + 1 + xs.length = pos + (xs.length + 1) by omega]
    | true =>
      simp only [List.cons_append, select1Aux, List.count_cons, beq_self_eq_true, ↓reduceIte,
        List.length_cons]
      by_cases hk0 : k = 0
      · subst hk0
        simp
      · simp only [hk0, ↓reduceIte]
        rw [ih (k - 1) (pos + 1)]
        have hiff : k - 1 < xs.count true ↔ k < xs.count true + 1 := by omega
        by_cases hlt : k - 1 < xs.count true
        · have hlt' : k < xs.count true + 1 := hiff.mp hlt
          simp [hlt, hlt']
        · have hlt' : ¬ k < xs.count true + 1 := fun h => hlt (hiff.mpr h)
          simp only [hlt, hlt', ↓reduceIte]
          congr 1 <;> omega

private lemma unaryBlocks_length (m : ℕ) (lens : ℕ → ℕ) :
    (unaryBlocks m lens).length = m + ∑ j ∈ Finset.range m, lens j := by
  induction m with
  | zero => simp [unaryBlocks]
  | succ k ih =>
    unfold unaryBlocks
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change (unaryBlocks k lens).length + (true :: List.replicate (lens k) false).length = _
    rw [ih, List.length_cons, List.length_replicate, Finset.sum_range_succ]
    omega

private lemma unaryBlocks_count_true (m : ℕ) (lens : ℕ → ℕ) :
    (unaryBlocks m lens).count true = m := by
  induction m with
  | zero => simp [unaryBlocks]
  | succ k ih =>
    unfold unaryBlocks
    rw [List.range_succ, List.flatMap_append, List.count_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change (unaryBlocks k lens).count true +
      (true :: List.replicate (lens k) false).count true = _
    rw [ih, List.count_cons_self, List.count_replicate]
    simp

private lemma select1_unaryBlocks_append (m : ℕ) (lens : ℕ → ℕ) (tail : List Bool) :
    ∀ j < m, select1 (unaryBlocks m lens ++ tail) j = j + ∑ i ∈ Finset.range j, lens i := by
  induction m generalizing tail with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    have hsplit : unaryBlocks (k + 1) lens ++ tail =
        unaryBlocks k lens ++ ((true :: List.replicate (lens k) false) ++ tail) := by
      unfold unaryBlocks
      rw [List.range_succ, List.flatMap_append, List.append_assoc]
      simp
    rw [hsplit]
    by_cases hjk : j < k
    · exact ih ((true :: List.replicate (lens k) false) ++ tail) j hjk
    · have hjeq : j = k := by omega
      subst j
      unfold select1
      rw [select1Aux_append, unaryBlocks_count_true, unaryBlocks_length]
      simp [select1Aux]

private lemma concatSegments_length (m : ℕ) (segs : ℕ → List Bool) :
    (concatSegments m segs).length = ∑ j ∈ Finset.range m, (segs j).length := by
  induction m with
  | zero => simp [concatSegments]
  | succ k ih =>
    unfold concatSegments
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change (concatSegments k segs).length + (segs k).length = _
    rw [ih, Finset.sum_range_succ]

private lemma concatSegments_getD (m : ℕ) (segs : ℕ → List Bool) (tail : List Bool) :
    ∀ j < m, ∀ r (hr : r < (segs j).length),
      (concatSegments m segs ++ tail).getD
        ((∑ i ∈ Finset.range j, (segs i).length) + r) false = (segs j)[r] := by
  induction m generalizing tail with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj r hr
    have hsplit : concatSegments (k + 1) segs ++ tail =
        concatSegments k segs ++ (segs k ++ tail) := by
      unfold concatSegments
      rw [List.range_succ, List.flatMap_append, List.append_assoc]
      simp
    rw [hsplit]
    by_cases hjk : j < k
    · exact ih (segs k ++ tail) j hjk r hr
    · have hjeq : j = k := by omega
      subst j
      have hlen : (concatSegments k segs).length = ∑ i ∈ Finset.range k, (segs i).length :=
        concatSegments_length k segs
      have hidx_lt : (concatSegments k segs).length + r <
          (concatSegments k segs ++ (segs k ++ tail)).length := by
        simp only [List.length_append]; omega
      rw [← hlen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some,
        List.getElem_append_right (Nat.le_add_right _ _)]
      have hsub : (concatSegments k segs).length + r - (concatSegments k segs).length = r :=
        Nat.add_sub_cancel_left _ _
      simp only [hsub, List.getElem_append_left hr]

/-! ### Monotone Bucket Slicing and `iterLog3` Doubling Lemma -/

/-- Any downward-closed subset `S ⊆ Fin n` consists precisely of all indices `< S.card`. -/
private lemma downward_closed_eq_filter_lt {n : ℕ} (S : Finset (Fin n))
    (hdown : ∀ a b : Fin n, a ≤ b → b ∈ S → a ∈ S) :
    S = Finset.univ.filter fun i : Fin n => i.val < S.card := by
  have hmem : ∀ i : Fin n, i ∈ S ↔ i.val < S.card := by
    intro i
    constructor
    · intro hi
      have hsub : Finset.univ.filter (fun j : Fin n => j.val ≤ i.val) ⊆ S := by
        intro j hj
        exact hdown j i (Finset.mem_filter.mp hj).2 hi
      have hcard_le := Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter (fun j : Fin n => j.val ≤ i.val)).card = i.val + 1 := by
        let e : Fin (i.val + 1) → Fin n := fun t => ⟨t.val, by omega⟩
        have hbij : (Finset.univ.filter (fun j : Fin n => j.val ≤ i.val)).card =
            (Finset.univ : Finset (Fin (i.val + 1))).card := by
          symm
          refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
          · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [e]; omega⟩
          · intro t₁ _ t₂ _ h; simpa [e, Fin.ext_iff] using h
          · intro j hj
            have hle := (Finset.mem_filter.mp hj).2
            exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simpa using hbij
      omega
    · intro hlt
      by_contra hnot
      have hsub : S ⊆ Finset.univ.filter (fun j : Fin n => j.val < i.val) := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        exact hnot (hdown i j (Nat.not_lt.mp hge) hj)
      have hcard_le := Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter (fun j : Fin n => j.val < i.val)).card = i.val := by
        let e : Fin i.val → Fin n := fun t => ⟨t.val, by omega⟩
        have hbij : (Finset.univ.filter (fun j : Fin n => j.val < i.val)).card =
            (Finset.univ : Finset (Fin i.val)).card := by
          symm
          refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
          · intro t _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [e]; exact t.isLt⟩
          · intro t₁ _ t₂ _ h; simpa [e, Fin.ext_iff] using h
          · intro j hj
            have hlt' := (Finset.mem_filter.mp hj).2
            exact ⟨⟨j.val, hlt'⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simpa using hbij
      omega
  ext i
  simp [hmem i]

/-- Every strictly increasing map `Fin b → Fin b` is the identity. -/
private lemma strictMono_fin_self_eq_id {b : ℕ} {f : Fin b → Fin b} (hf : StrictMono f) :
    ∀ i : Fin b, f i = i := by
  have hge : ∀ k (hk : k < b), k ≤ (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have hlt : (f ⟨m, by omega⟩).val < (f ⟨m + 1, hm⟩).val := hf (Fin.mk_lt_mk.mpr (by omega))
      omega
  have hle : ∀ d k (hk : k < b), k + d = b - 1 → (f ⟨k, hk⟩).val + d ≤ b - 1 := by
    intro d
    induction d with
    | zero =>
      intro k hk _
      have := (f ⟨k, hk⟩).isLt
      omega
    | succ m ih =>
      intro k hk hsum
      have hk1 : k + 1 < b := by omega
      have h1 := ih (k + 1) hk1 (by omega)
      have hlt : (f ⟨k, hk⟩).val < (f ⟨k + 1, hk1⟩).val := hf (Fin.mk_lt_mk.mpr (by omega))
      omega
  intro i
  apply Fin.ext
  have h1 := hge i.val i.isLt
  have h2 := hle (b - 1 - i.val) i.val i.isLt (by omega)
  simp only [Fin.eta] at h1 h2
  omega

/-- Doubling the argument of `iterLog3` at most doubles its value. -/
private lemma iterLog3_two_mul_le (z : ℝ) :
    iterLog3 (2 * z) ≤ 2 * iterLog3 z := by
  have hiter_ge1 : (1 : ℝ) ≤ iterLog3 z := one_le_iterLog3 z
  by_cases hz16 : 16 ≤ z
  · have h2z16 : (16 : ℝ) ≤ 2 * z := by linarith
    rw [iterLog3_of_ge_sixteen hz16] at hiter_ge1 ⊢
    rw [iterLog3_of_ge_sixteen h2z16]
    have hlog1_ge4 : (4 : ℝ) ≤ Real.logb 2 z := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hz16
      have h16 : Real.logb 2 (16 : ℝ) = 4 := by
        have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      linarith
    have hlog2_ge2 : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 z) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hlog1_ge4
      have h4 : Real.logb 2 (4 : ℝ) = 2 := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      linarith
    have hstep1 : Real.logb 2 (2 * z) ≤ 2 * Real.logb 2 z := by
      rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
      linarith
    have hstep2 : Real.logb 2 (Real.logb 2 (2 * z)) ≤ 2 * Real.logb 2 (Real.logb 2 z) := by
      have hpos : (0 : ℝ) < Real.logb 2 (2 * z) := by
        rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
        linarith
      calc
        Real.logb 2 (Real.logb 2 (2 * z))
            ≤ Real.logb 2 (2 * Real.logb 2 z) :=
              Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hstep1
        _ = 1 + Real.logb 2 (Real.logb 2 z) := by
              rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
        _ ≤ 2 * Real.logb 2 (Real.logb 2 z) := by linarith
    have hpos2 : (0 : ℝ) < Real.logb 2 (Real.logb 2 (2 * z)) := by
      have hle : Real.logb 2 z ≤ Real.logb 2 (2 * z) :=
        Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) (by linarith)
      have hle2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) hle
      linarith
    calc
      Real.logb 2 (Real.logb 2 (Real.logb 2 (2 * z)))
          ≤ Real.logb 2 (2 * Real.logb 2 (Real.logb 2 z)) :=
            Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos2 hstep2
      _ = 1 + Real.logb 2 (Real.logb 2 (Real.logb 2 z)) := by
            rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
      _ ≤ 2 * Real.logb 2 (Real.logb 2 (Real.logb 2 z)) := by linarith
  · have hle : 2 * z ≤ (2 : ℝ) ^ (16 : ℕ) := by norm_num; linarith
    have hval : iterLog3 ((2 : ℝ) ^ (16 : ℕ)) = 2 := by
      have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) := by norm_num
      rw [iterLog3_of_ge_sixteen h16, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      have h16p : ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h16p, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      have h4p : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4p, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      norm_num
    have hmon := iterLog3_mono hle
    linarith

/-! ### Kosolobov's Bucketed $O(n \log\log\log(u/n))$ Construction (Section 2, Line 108) -/

/-- **Kosolobov's Bucketed MMPHF Construction** (Section 2, line 108, unconditional under standard
Lean axioms): for every `2 ≤ n` and `2 * n ≤ u`, there exists a deterministic MMPHF on `[0..u)` of
size `n` using at most `140 * n * iterLog3 (u / n) + Nat.clog 2 (Nat.clog 2 u + 2)` bits, realized
by `n` buckets of width `b = ⌈u/n⌉`, unary count bit-array `B[1..2n]`, a global static function for
small buckets (`n_j ≤ T_b`), concatenated per-bucket BBPV encodings `P`, and marker bit-array `N`
with `select1` navigation. -/
theorem exists_kosolobov_bucketed_mmphf {u n : ℕ} (hn : 2 ≤ n) (h2n : 2 * n ≤ u) :
    ∃ S : ℕ,
      (S : ℝ) ≤ 140 * (n : ℝ) * iterLog3 ((u : ℝ) / (n : ℝ)) +
          (Nat.clog 2 (Nat.clog 2 u + 2) : ℝ) ∧
      Nonempty (DeterministicMMPHF u n S) := by
  classical
  let b : ℕ := (u + n - 1) / n
  have hb2 : 2 ≤ b := by
    dsimp only [b]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hnb_ge : u ≤ n * b := by
    dsimp only [b]
    have hdm := Nat.div_add_mod (u + n - 1) n
    have hml := Nat.mod_lt (u + n - 1) (by omega : 0 < n)
    omega
  have hb_le_two_ratio : (b : ℝ) ≤ 2 * ((u : ℝ) / (n : ℝ)) := by
    have hbn : b * n ≤ u + n - 1 := Nat.div_mul_le_self (u + n - 1) n
    have hbnR : (b : ℝ) * (n : ℝ) ≤ (u : ℝ) + (n : ℝ) := by
      have : b * n ≤ u + n := by omega
      exact_mod_cast this
    have h2nR : 2 * (n : ℝ) ≤ (u : ℝ) := by exact_mod_cast h2n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hgoal : (b : ℝ) * (n : ℝ) ≤ 2 * (u : ℝ) := by linarith
    calc
      (b : ℝ) = ((b : ℝ) * (n : ℝ)) / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
      _ ≤ (2 * (u : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hgoal (le_of_lt hn_pos)
      _ = 2 * ((u : ℝ) / (n : ℝ)) := by ring
  have hb_iter : iterLog3 (b : ℝ) ≤ 2 * iterLog3 ((u : ℝ) / (n : ℝ)) :=
    le_trans (iterLog3_mono hb_le_two_ratio) (iterLog3_two_mul_le _)
  let wb : ℕ := Nat.clog 2 b
  let tb : ℕ := Nat.clog 2 (wb + 2)
  let Tb : ℕ := tb + 2
  have hTb_pos : 0 < Tb := by omega
  -- Per-bucket BBPV MMPHF family indexed by large bucket size `m` (`Tb < m < b`).
  have hbbpv_ex : ∀ m : ℕ, Tb < m → m < b →
      ∃ S : ℕ, (S : ℝ) ≤ 28 * (m : ℝ) * iterLog3 (b : ℝ) ∧ Nonempty (DeterministicMMPHF b m S) := by
    intro m hm1 hm2
    obtain ⟨Sm, hSm, hMm⟩ := exists_bbpv_mmphf (by omega : 1 ≤ m) hm2
    refine ⟨Sm, ?_, hMm⟩
    have htb_le_m : (tb : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show tb ≤ m by omega)
    have hiter1 : (1 : ℝ) ≤ iterLog3 (b : ℝ) := one_le_iterLog3 (b : ℝ)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  let bbpvS (m : ℕ) : ℕ :=
    if h : Tb < m ∧ m < b then (hbbpv_ex m h.1 h.2).choose else 0
  let bbpvM (m : ℕ) (h : Tb < m ∧ m < b) : DeterministicMMPHF b m (bbpvS m) := by
    have hS : bbpvS m = (hbbpv_ex m h.1 h.2).choose := dite_eq_left h
    exact hS ▸ (hbbpv_ex m h.1 h.2).choose_spec.2.some
  have hbbpvS_le : ∀ m, (bbpvS m : ℝ) ≤ 28 * (m : ℝ) * iterLog3 (b : ℝ) := by
    intro m
    dsimp only [bbpvS]
    split_ifs with h
    · exact (hbbpv_ex m h.1 h.2).choose_spec.1
    · simp only [Nat.cast_zero]; have := one_le_iterLog3 (b : ℝ); positivity
  -- Bucket counts and prefix sums for `x : IncSeq u n`.
  let bCount (x : IncSeq u n) (j : ℕ) : ℕ :=
    (Finset.univ.filter fun i : Fin n => (x i).val / b = j).card
  let bStart (x : IncSeq u n) (j : ℕ) : ℕ :=
    ∑ t ∈ Finset.range j, bCount x t
  have hbCount_sum : ∀ x : IncSeq u n, ∑ j ∈ Finset.range n, bCount x j = n := by
    intro x
    have hbi : (Finset.range n).biUnion
        (fun j => Finset.univ.filter fun i : Fin n => (x i).val / b = j) = Finset.univ := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      refine ⟨(x i).val / b, ?_, rfl⟩
      have hlt : (x i).val < n * b := lt_of_lt_of_le (x i).isLt hnb_ge
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
    have hpw : Set.PairwiseDisjoint (Finset.range n : Set ℕ)
        (fun j => Finset.univ.filter fun i : Fin n => (x i).val / b = j) := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcard := Finset.card_biUnion hpw
    rw [hbi, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  have hbStart_card : ∀ (x : IncSeq u n) (j : ℕ),
      (Finset.univ.filter fun i : Fin n => (x i).val / b < j).card = bStart x j := by
    intro x j
    have hbi : (Finset.range j).biUnion
        (fun t => Finset.univ.filter fun i : Fin n => (x i).val / b = t) =
        Finset.univ.filter fun i : Fin n => (x i).val / b < j := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun ⟨t, ht, heq⟩ => heq ▸ ht, fun hlt => ⟨(x i).val / b, hlt, rfl⟩⟩
    have hpw : Set.PairwiseDisjoint (Finset.range j : Set ℕ)
        (fun t => Finset.univ.filter fun i : Fin n => (x i).val / b = t) := by
      intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← hbi, Finset.card_biUnion hpw]
  have hbStart_iff : ∀ (x : IncSeq u n) (j : ℕ) (i : Fin n),
      (x i).val / b < j ↔ i.val < bStart x j := by
    intro x j i
    let S := Finset.univ.filter fun r : Fin n => (x r).val / b < j
    have hdown : ∀ a c : Fin n, a ≤ c → c ∈ S → a ∈ S := fun a c hac hc => by
      have hxc : (x c).val / b < j := (Finset.mem_filter.mp hc).2
      have hxa : (x a).val ≤ (x c).val := Fin.le_def.mp (x.monotone hac)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (Nat.div_le_div_right hxa) hxc⟩
    have heq := downward_closed_eq_filter_lt S hdown
    have hcard : S.card = bStart x j := hbStart_card x j
    have hmem : i ∈ S ↔ i ∈ Finset.univ.filter (fun r : Fin n => r.val < S.card) := by rw [← heq]
    simpa only [S, hcard, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  have hb_slice : ∀ (x : IncSeq u n) (j : ℕ) (i : Fin n),
      (x i).val / b = j ↔ bStart x j ≤ i.val ∧ i.val < bStart x j + bCount x j := by
    intro x j i
    have hnext : bStart x (j + 1) = bStart x j + bCount x j := Finset.sum_range_succ _ j
    have h1 := hbStart_iff x j i
    have h2 := hbStart_iff x (j + 1) i
    rw [hnext] at h2
    omega
  have hbStart_add_le : ∀ (x : IncSeq u n) (j : ℕ), bStart x j + bCount x j ≤ n := by
    intro x j
    have hnext : bStart x (j + 1) = bStart x j + bCount x j := Finset.sum_range_succ _ j
    rw [← hnext, ← hbStart_card]
    calc
      (Finset.univ.filter fun i : Fin n => (x i).val / b < j + 1).card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  -- Shifted bucket sequence `bucketSeq x j : IncSeq b (bCount x j)`.
  let bucketSeq (x : IncSeq u n) (j : ℕ) : IncSeq b (bCount x j) :=
    OrderEmbedding.ofStrictMono
      (fun r : Fin (bCount x j) =>
        ⟨(x ⟨bStart x j + r.val, by have := hbStart_add_le x j; omega⟩).val % b,
          Nat.mod_lt _ (by omega)⟩)
      (fun r₁ r₂ hr => by
        have hlt_x : (x ⟨bStart x j + r₁.val, by have := hbStart_add_le x j; omega⟩).val <
            (x ⟨bStart x j + r₂.val, by have := hbStart_add_le x j; omega⟩).val :=
          Fin.lt_def.mp (x.strictMono (Fin.mk_lt_mk.mpr (by omega)))
        have hd1 : (x ⟨bStart x j + r₁.val, by have := hbStart_add_le x j; omega⟩).val / b = j :=
          (hb_slice x j _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
        have hd2 : (x ⟨bStart x j + r₂.val, by have := hbStart_add_le x j; omega⟩).val / b = j :=
          (hb_slice x j _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
        have hdm1 := Nat.div_add_mod
          (x ⟨bStart x j + r₁.val, by have := hbStart_add_le x j; omega⟩).val b
        have hdm2 := Nat.div_add_mod
          (x ⟨bStart x j + r₂.val, by have := hbStart_add_le x j; omega⟩).val b
        rw [hd1] at hdm1
        rw [hd2] at hdm2
        exact Fin.mk_lt_mk.mpr (by omega))
  have hbCount_le_b : ∀ (x : IncSeq u n) (j : ℕ), bCount x j ≤ b := by
    intro x j
    have hcard := Fintype.card_le_of_injective (bucketSeq x j) (bucketSeq x j).injective
    simpa using hcard
  -- Global static function `Fsmall` for local ranks of keys in small buckets (`bCount ≤ Tb`).
  let allKeys (x : IncSeq u n) : Finset (Fin u) := Finset.univ.image x
  have hallKeys_card : ∀ x : IncSeq u n, (allKeys x).card ≤ n := fun x => by
    rw [Finset.card_image_of_injective _ x.injective]; simp
  let smallVal (x : IncSeq u n) (a : Fin u) : Fin Tb :=
    if h : ∃ i : Fin n, x i = a then
      let i := h.choose
      ⟨(i.val - bStart x ((x i).val / b)) % Tb, Nat.mod_lt _ hTb_pos⟩
    else ⟨0, hTb_pos⟩
  obtain ⟨Fsmall, hFsmall⟩ := exists_staticFunction_family hTb_pos allKeys hallKeys_card smallVal
  let Nsmall := Tb ^ n * (Nat.clog 2 (Fintype.card (IncSeq u n) + 1) + 1)
  -- Fixed payload/marker buffer lengths `L_P`, `L_N`.
  let LP : ℕ := Nat.ceil (28 * (n : ℝ) * iterLog3 (b : ℝ))
  let LN : ℕ := n + LP
  -- Per-bucket BBPV segment for `x` at bucket `j`.
  let segOf (x : IncSeq u n) (j : ℕ) : List Bool :=
    if h : Tb < bCount x j ∧ bCount x j < b then
      (List.finRange (bbpvS (bCount x j))).map
        (((bbpvM (bCount x j) h).correct (bucketSeq x j)).choose)
    else []
  have hseg_len : ∀ (x : IncSeq u n) (j : ℕ),
      (segOf x j).length ≤ bbpvS (bCount x j) := by
    intro x j
    dsimp only [segOf]
    split_ifs <;> simp
  have hP_len_le : ∀ x : IncSeq u n, (concatSegments n (segOf x)).length ≤ LP := by
    intro x
    rw [concatSegments_length]
    suffices hR : ((∑ j ∈ Finset.range n, (segOf x j).length : ℕ) : ℝ) ≤
        28 * (n : ℝ) * iterLog3 (b : ℝ) by
      exact Nat.cast_le.mp (le_trans hR (Nat.le_ceil _))
    calc
      ((∑ j ∈ Finset.range n, (segOf x j).length : ℕ) : ℝ)
          = ∑ j ∈ Finset.range n, ((segOf x j).length : ℝ) := by push_cast; rfl
      _ ≤ ∑ j ∈ Finset.range n, (bbpvS (bCount x j) : ℝ) :=
          Finset.sum_le_sum fun j _ => Nat.cast_le.mpr (hseg_len x j)
      _ ≤ ∑ j ∈ Finset.range n, (28 * (bCount x j : ℝ) * iterLog3 (b : ℝ)) :=
          Finset.sum_le_sum fun j _ => hbbpvS_le (bCount x j)
      _ = 28 * ((∑ j ∈ Finset.range n, bCount x j : ℕ) : ℝ) * iterLog3 (b : ℝ) := by
          push_cast; rw [Finset.mul_sum, Finset.sum_mul]
      _ = 28 * (n : ℝ) * iterLog3 (b : ℝ) := by rw [hbCount_sum x]
  -- Fixed finite index type `I` holding `(B, P, N, smallIdx)`.
  let I := (Fin (2 * n) → Bool) × (Fin LP → Bool) × (Fin LN → Bool) × Fin Nsmall
  let decodeFn : I → Fin u → Fin n := fun ⟨B, P, N, ismall⟩ a =>
    let j := a.val / b
    let Blist := (List.finRange (2 * n)).map B
    let posJ := select1 Blist j
    let posNext := if j + 1 < n then select1 Blist (j + 1) else 2 * n
    let startJ := posJ - j
    let cntJ := posNext - posJ - 1
    let loc : ℕ :=
      if hfull : cntJ = b then
        a.val % b
      else if hsmall : cntJ ≤ Tb then
        (Fsmall ismall a).val
      else if hbig : Tb < cntJ ∧ cntJ < b then
        let Nlist := (List.finRange LN).map N
        let Plist := (List.finRange LP).map P
        let pStart := select1 Nlist j - j
        let segBits : Cslib.BitString (bbpvS cntJ) := fun r => Plist.getD (pStart + r.val) false
        ((bbpvM cntJ hbig).rank ⟨a.val % b, Nat.mod_lt _ (by omega)⟩ segBits).val
      else 0
    if hr : startJ + loc < n then ⟨startJ + loc, hr⟩ else ⟨0, by omega⟩
  -- Prove exact correctness for every `x : IncSeq u n`.
  have hgood : ∀ x : IncSeq u n, ∃ idx : I, Encodes (decodeFn idx) x := by
    intro x
    let Braw := unaryBlocks n (bCount x)
    have hBlen : Braw.length = 2 * n := by
      dsimp only [Braw]; rw [unaryBlocks_length, hbCount_sum]; omega
    let B : Fin (2 * n) → Bool := fun t => Braw.getD t.val false
    have hBlist : (List.finRange (2 * n)).map B = Braw := by
      refine List.ext_getElem (by simp [hBlen]) fun t ht1 ht2 => ?_
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, B]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2, Option.getD_some]
    let Praw := concatSegments n (segOf x)
    have hPlen : Praw.length ≤ LP := hP_len_le x
    let Ppad := Praw ++ List.replicate (LP - Praw.length) false
    have hPpad_len : Ppad.length = LP := by
      simp only [Ppad, List.length_append, List.length_replicate]; omega
    let P : Fin LP → Bool := fun t => Ppad.getD t.val false
    have hPlist : (List.finRange LP).map P = Ppad := by
      refine List.ext_getElem (by simp [hPpad_len]) fun t ht1 ht2 => ?_
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, P]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2, Option.getD_some]
    let Nraw := unaryBlocks n (fun j => (segOf x j).length)
    have hNlen : Nraw.length ≤ LN := by
      dsimp only [Nraw, LN]
      rw [unaryBlocks_length, ← concatSegments_length]
      have hP := hP_len_le x
      omega
    let Npad := Nraw ++ List.replicate (LN - Nraw.length) false
    have hNpad_len : Npad.length = LN := by
      simp only [Npad, List.length_append, List.length_replicate]; omega
    let N : Fin LN → Bool := fun t => Npad.getD t.val false
    have hNlist : (List.finRange LN).map N = Npad := by
      refine List.ext_getElem (by simp [hNpad_len]) fun t ht1 ht2 => ?_
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, N]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2, Option.getD_some]
    let ismall := (hFsmall x).choose
    have hismall := (hFsmall x).choose_spec
    refine ⟨(B, P, N, ismall), ?_⟩
    rw [encodes_iff]
    intro i
    dsimp only [decodeFn]
    let j := (x i).val / b
    have hj_lt : j < n := by
      have hlt : (x i).val < n * b := lt_of_lt_of_le (x i).isLt hnb_ge
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
    have hposJ : select1 ((List.finRange (2 * n)).map B) j = j + bStart x j := by
      rw [hBlist]
      simpa using select1_unaryBlocks_append n (bCount x) [] j hj_lt
    have hposNext : (if j + 1 < n then select1 ((List.finRange (2 * n)).map B) (j + 1)
        else 2 * n) = (j + 1) + bStart x j + bCount x j := by
      by_cases hjn : j + 1 < n
      · simp only [hjn, ↓reduceIte, hBlist]
        have h1 := select1_unaryBlocks_append n (bCount x) [] (j + 1) hjn
        simp only [List.append_nil] at h1
        rw [h1, Finset.sum_range_succ]
        dsimp only [bStart]
        omega
      · simp only [hjn, ↓reduceIte]
        have hj_last : j + 1 = n := by omega
        have hsum := hbCount_sum x
        rw [← hj_last, Finset.sum_range_succ] at hsum
        dsimp only [bStart]
        omega
    have hstart_eq : select1 ((List.finRange (2 * n)).map B) j - j = bStart x j := by
      rw [hposJ]; omega
    have hcnt_eq : (if j + 1 < n then select1 ((List.finRange (2 * n)).map B) (j + 1) else 2 * n) -
        select1 ((List.finRange (2 * n)).map B) j - 1 = bCount x j := by
      rw [hposNext, hposJ]; omega
    have hi_slice := (hb_slice x j i).mp rfl
    have hloc_eq :
        (if hfull : bCount x j = b then (x i).val % b
         else if hsmall : bCount x j ≤ Tb then (Fsmall ismall (x i)).val
         else if hbig : Tb < bCount x j ∧ bCount x j < b then
           let pStart := select1 ((List.finRange LN).map N) j - j
           let segBits : Cslib.BitString (bbpvS (bCount x j)) :=
             fun r => ((List.finRange LP).map P).getD (pStart + r.val) false
           ((bbpvM (bCount x j) hbig).rank ⟨(x i).val % b, Nat.mod_lt _ (by omega)⟩ segBits).val
         else 0) = i.val - bStart x j := by
      by_cases hfull : bCount x j = b
      · rw [dite_eq_left hfull]
        let f : Fin b → Fin b := fun r => bucketSeq x j ⟨r.val, by omega⟩
        have hf_mono : StrictMono f := fun r₁ r₂ hlt =>
          (bucketSeq x j).strictMono (Fin.mk_lt_mk.mpr hlt)
        have hfid := strictMono_fin_self_eq_id hf_mono ⟨i.val - bStart x j, by omega⟩
        have hval := congrArg Fin.val hfid
        change (x ⟨bStart x j + (i.val - bStart x j),
          by have := hbStart_add_le x j; omega⟩).val % b = i.val - bStart x j at hval
        have hfin : (⟨bStart x j + (i.val - bStart x j), by
            have := hbStart_add_le x j; omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
        rwa [hfin] at hval
      · rw [dite_eq_right hfull]
        by_cases hsmall : bCount x j ≤ Tb
        · rw [dite_eq_left hsmall]
          have hxi_mem : x i ∈ allKeys x := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          rw [hismall (x i) hxi_mem]
          have hex_i : ∃ r : Fin n, x r = x i := ⟨i, rfl⟩
          have hch_i : hex_i.choose = i := x.injective hex_i.choose_spec
          simp only [smallVal, hex_i, ↓reduceDIte, hch_i]
          change (i.val - bStart x j) % Tb = i.val - bStart x j
          exact Nat.mod_eq_of_lt (by omega)
        · rw [dite_eq_right hsmall]
          have hbig : Tb < bCount x j ∧ bCount x j < b :=
            ⟨by omega, lt_of_le_of_ne (hbCount_le_b x j) hfull⟩
          rw [dite_eq_left hbig]
          have hpStart : select1 ((List.finRange LN).map N) j - j =
              ∑ t ∈ Finset.range j, (segOf x t).length := by
            rw [hNlist]
            have h1 := select1_unaryBlocks_append n (fun t => (segOf x t).length)
              (List.replicate (LN - Nraw.length) false) j hj_lt
            rw [h1]; omega
          have hseg_eq : (fun r : Fin (bbpvS (bCount x j)) =>
              ((List.finRange LP).map P).getD
                ((select1 ((List.finRange LN).map N) j - j) + r.val) false) =
              ((bbpvM (bCount x j) hbig).correct (bucketSeq x j)).choose := by
            funext r
            rw [hpStart, hPlist]
            have hseg_def : segOf x j = (List.finRange (bbpvS (bCount x j))).map
                (((bbpvM (bCount x j) hbig).correct (bucketSeq x j)).choose) := dite_eq_left hbig
            have hr_lt : r.val < (segOf x j).length := by rw [hseg_def]; simp
            rw [concatSegments_getD n (segOf x) (List.replicate (LP - Praw.length) false)
              j hj_lt r.val hr_lt]
            simp only [hseg_def, List.getElem_map, List.getElem_finRange]
            congr 1
          dsimp only
          rw [hseg_eq]
          let idxLoc : Fin (bCount x j) := ⟨i.val - bStart x j, by omega⟩
          have hbx : bucketSeq x j idxLoc = ⟨(x i).val % b, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext
            change (x ⟨bStart x j + (i.val - bStart x j),
              by have := hbStart_add_le x j; omega⟩).val % b = (x i).val % b
            have hfin : (⟨bStart x j + (i.val - bStart x j), by
                have := hbStart_add_le x j; omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
            rw [hfin]
          rw [← hbx, ((bbpvM (bCount x j) hbig).correct (bucketSeq x j)).choose_spec idxLoc]
    let cntExpr : ℕ :=
      (if j + 1 < n then select1 ((List.finRange (2 * n)).map B) (j + 1) else 2 * n) -
        select1 ((List.finRange (2 * n)).map B) j - 1
    let locExpr : ℕ :=
      if hfull : cntExpr = b then (x i).val % b
      else if hsmall : cntExpr ≤ Tb then (Fsmall ismall (x i)).val
      else if hbig : Tb < cntExpr ∧ cntExpr < b then
        let pStart := select1 ((List.finRange LN).map N) j - j
        let segBits : Cslib.BitString (bbpvS cntExpr) :=
          fun r => ((List.finRange LP).map P).getD (pStart + r.val) false
        ((bbpvM cntExpr hbig).rank ⟨(x i).val % b, Nat.mod_lt _ (by omega)⟩ segBits).val
      else 0
    have hloc_val : locExpr = i.val - bStart x j := by
      have hfn : ∀ m, m = bCount x j →
          (if hfull : m = b then (x i).val % b
           else if hsmall : m ≤ Tb then (Fsmall ismall (x i)).val
           else if hbig : Tb < m ∧ m < b then
             let pStart := select1 ((List.finRange LN).map N) j - j
             let segBits : Cslib.BitString (bbpvS m) :=
               fun r => ((List.finRange LP).map P).getD (pStart + r.val) false
             ((bbpvM m hbig).rank ⟨(x i).val % b, Nat.mod_lt _ (by omega)⟩ segBits).val
           else 0) = i.val - bStart x j := by
        rintro _ rfl
        exact hloc_eq
      exact hfn cntExpr hcnt_eq
    have hsum_full : (select1 ((List.finRange (2 * n)).map B) j - j) + locExpr = i.val := by
      rw [hstart_eq, hloc_val]; omega
    change (if hr : (select1 ((List.finRange (2 * n)).map B) j - j) + locExpr < n then
        ⟨(select1 ((List.finRange (2 * n)).map B) j - j) + locExpr, hr⟩
      else ⟨0, by omega⟩) = i
    rw [dite_eq_left (by rw [hsum_full]; exact i.isLt)]
    exact Fin.ext hsum_full
  -- Package `I` via `DeterministicMMPHF.ofIndexedFamily` and bound `Nat.clog 2 (Fintype.card I)`.
  have hIne : Nonempty I := by
    obtain ⟨idx, _⟩ := hgood (canonicalIncSeq (by omega))
    exact ⟨idx⟩
  let M := DeterministicMMPHF.ofIndexedFamily decodeFn
    (Nat.le_pow_clog (by norm_num : 1 < 2) (Fintype.card I)) hgood
  refine ⟨Nat.clog 2 (Fintype.card I), ?_, ⟨M⟩⟩
  have hcard_I : Fintype.card I = 2 ^ (2 * n + LP + LN) * Nsmall := by
    simp only [I, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [pow_add, pow_add]
    ring
  have hI_pos : 0 < Fintype.card I := Fintype.card_pos
  have hclog_I : (Nat.clog 2 (Fintype.card I) : ℝ) ≤ Real.logb 2 (Fintype.card I : ℝ) + 1 :=
    nat_clog_le_logb_add_one hI_pos
  -- Bound `log₂ Nsmall`.
  have hlogX_le : Nat.clog 2 (Fintype.card (IncSeq u n) + 1) + 1 ≤
      2 ^ (n + Nat.clog 2 (Nat.clog 2 u + 2)) := by
    let wu := Nat.clog 2 u
    have hu_le_2wu : u ≤ 2 ^ wu := Nat.le_pow_clog (by norm_num) u
    have hcardX : Fintype.card (IncSeq u n) ≤ 2 ^ (n * wu) := by
      have hinj : Fintype.card (IncSeq u n) ≤ Fintype.card (Fin n → Fin u) :=
        Fintype.card_le_of_injective (fun x : IncSeq u n => (x : Fin n → Fin u))
          DFunLike.coe_injective
      simp only [Fintype.card_fun, Fintype.card_fin] at hinj
      calc
        Fintype.card (IncSeq u n) ≤ u ^ n := hinj
        _ ≤ (2 ^ wu) ^ n := Nat.pow_le_pow_left hu_le_2wu n
        _ = 2 ^ (n * wu) := by rw [← pow_mul, mul_comm]
    have hclogX : Nat.clog 2 (Fintype.card (IncSeq u n) + 1) ≤ n * wu + 1 := by
      refine (Nat.clog_le_iff_le_pow (by norm_num)).mpr ?_
      rw [pow_succ']
      have hpos : 1 ≤ 2 ^ (n * wu) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hwu2_le : wu + 2 ≤ 2 ^ Nat.clog 2 (wu + 2) := Nat.le_pow_clog (by norm_num) (wu + 2)
    have hn_le_2n : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
    have hnw : n * wu + 2 ≤ n * (wu + 2) := by
      have : n * (wu + 2) = n * wu + 2 * n := by ring
      omega
    calc
      Nat.clog 2 (Fintype.card (IncSeq u n) + 1) + 1 ≤ n * wu + 2 := by omega
      _ ≤ n * (wu + 2) := hnw
      _ ≤ 2 ^ n * 2 ^ Nat.clog 2 (wu + 2) := Nat.mul_le_mul hn_le_2n hwu2_le
      _ = 2 ^ (n + Nat.clog 2 (wu + 2)) := (pow_add 2 _ _).symm
  have hTb_log : Real.logb 2 (Tb : ℝ) ≤ 5 * iterLog3 (b : ℝ) := by
    have htb_pos : 1 ≤ tb := Nat.clog_pos (by norm_num) (by omega)
    have hTb_le : (Tb : ℝ) ≤ ((4 * tb : ℕ) : ℝ) := by
      exact_mod_cast (show Tb ≤ 4 * tb by dsimp only [Tb]; omega)
    exact le_trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) hTb_le)
      (logb_four_mul_clog_clog_le hb2)
  have hcard_le : Fintype.card I ≤
      Tb ^ n * 2 ^ (2 * n + LP + LN + n + Nat.clog 2 (Nat.clog 2 u + 2)) := by
    rw [hcard_I]
    calc
      2 ^ (2 * n + LP + LN) * Nsmall
          ≤ 2 ^ (2 * n + LP + LN) * (Tb ^ n * 2 ^ (n + Nat.clog 2 (Nat.clog 2 u + 2))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlogX_le)
      _ = Tb ^ n * (2 ^ (2 * n + LP + LN) * 2 ^ (n + Nat.clog 2 (Nat.clog 2 u + 2))) := by ring
      _ = Tb ^ n * 2 ^ (2 * n + LP + LN + n + Nat.clog 2 (Nat.clog 2 u + 2)) := by
            rw [← pow_add]; congr 2; omega
  have hlog_I : Real.logb 2 (Fintype.card I : ℝ) ≤
      (n : ℝ) * Real.logb 2 (Tb : ℝ) +
        (2 * (n : ℝ) + (LP : ℝ) + (LN : ℝ) + (n : ℝ) + (Nat.clog 2 (Nat.clog 2 u + 2) : ℝ)) := by
    have hcast : (Fintype.card I : ℝ) ≤
        ((Tb : ℝ) ^ n) * ((2 : ℝ) ^ (2 * n + LP + LN + n + Nat.clog 2 (Nat.clog 2 u + 2))) := by
      exact_mod_cast hcard_le
    calc
      Real.logb 2 (Fintype.card I : ℝ)
          ≤ Real.logb 2 (((Tb : ℝ) ^ n) *
              ((2 : ℝ) ^ (2 * n + LP + LN + n + Nat.clog 2 (Nat.clog 2 u + 2)))) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hcast
      _ = Real.logb 2 ((Tb : ℝ) ^ n) +
            Real.logb 2 ((2 : ℝ) ^ (2 * n + LP + LN + n + Nat.clog 2 (Nat.clog 2 u + 2))) :=
            Real.logb_mul (by positivity) (by positivity)
      _ = (n : ℝ) * Real.logb 2 (Tb : ℝ) +
            ((2 * n + LP + LN + n + Nat.clog 2 (Nat.clog 2 u + 2) : ℕ) : ℝ) := by
            rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ = (n : ℝ) * Real.logb 2 (Tb : ℝ) +
            (2 * (n : ℝ) + (LP : ℝ) + (LN : ℝ) + (n : ℝ) +
              (Nat.clog 2 (Nat.clog 2 u + 2) : ℝ)) := by
            push_cast; ring
  have hLP_le : (LP : ℝ) ≤ 28 * (n : ℝ) * iterLog3 (b : ℝ) + 1 := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 28 * (n : ℝ) * iterLog3 (b : ℝ) by
      have := one_le_iterLog3 (b : ℝ); positivity)
    linarith
  have hLN_le : (LN : ℝ) ≤ (n : ℝ) + 28 * (n : ℝ) * iterLog3 (b : ℝ) + 1 := by
    have : (LN : ℝ) = (n : ℝ) + (LP : ℝ) := by dsimp only [LN]; push_cast; ring
    linarith
  have hiter_b_ge1 : (1 : ℝ) ≤ iterLog3 (b : ℝ) := one_le_iterLog3 (b : ℝ)
  have hiter_un_ge1 : (1 : ℝ) ≤ iterLog3 ((u : ℝ) / (n : ℝ)) := one_le_iterLog3 _
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul_Tb : (n : ℝ) * Real.logb 2 (Tb : ℝ) ≤ (n : ℝ) * (5 * iterLog3 (b : ℝ)) :=
    mul_le_mul_of_nonneg_left hTb_log (Nat.cast_nonneg n)
  have hmul_iter : (n : ℝ) * iterLog3 (b : ℝ) ≤ 2 * (n : ℝ) * iterLog3 ((u : ℝ) / (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hb_iter (Nat.cast_nonneg n)
    linarith
  nlinarith

/-! ### Unified Deterministic & Randomized Tight Upper Bounds (Section 2) -/

/-- When `2 ^ (2 ^ (2 * n)) ≤ u` (`n ≥ 2`), `log₂ n ≤ iterLog3 (u / n)`. -/
private lemma logb_le_iterLog3_of_ge_tower {u n : ℕ} (hn : 2 ≤ n)
    (hu : 2 ^ (2 ^ (2 * n)) ≤ u) :
    Real.logb 2 (n : ℝ) ≤ iterLog3 ((u : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2n_ge : 2 ^ n + 2 ^ n ≤ 2 ^ (2 * n) := by
    have h1 : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add]; congr 1; omega
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hn_le : n ≤ 2 ^ (2 ^ n) := by
    have h1 : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
    exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) (le_of_lt Nat.lt_two_pow_self))
  have hdiv_ge : (2 : ℝ) ^ ((2 ^ n : ℕ) : ℝ) ≤ (u : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have hnat : 2 ^ (2 ^ n) * n ≤ u := by
      calc
        2 ^ (2 ^ n) * n ≤ 2 ^ (2 ^ n) * 2 ^ (2 ^ n) := Nat.mul_le_mul_left _ hn_le
        _ = 2 ^ (2 ^ n + 2 ^ n) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (2 ^ (2 * n)) := Nat.pow_le_pow_right (by norm_num) h2n_ge
        _ ≤ u := hu
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  have hdiv_ge16 : (16 : ℝ) ≤ (u : ℝ) / (n : ℝ) := by
    have h4 : (16 : ℝ) = (2 : ℝ) ^ ((4 : ℕ) : ℝ) := by norm_num
    have h2n4 : (4 : ℕ) ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have h16_le : (2 : ℝ) ^ ((4 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((2 ^ n : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast h2n4)
    linarith
  rw [iterLog3_of_ge_sixteen hdiv_ge16]
  have hlog1 : ((2 ^ n : ℕ) : ℝ) ≤ Real.logb 2 ((u : ℝ) / (n : ℝ)) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) _) hdiv_ge
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
  have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hlog2 : (n : ℝ) ≤ Real.logb 2 (Real.logb 2 ((u : ℝ) / (n : ℝ))) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h2n_pos hlog1
    have hpow : Real.logb 2 ((2 ^ n : ℕ) : ℝ) = (n : ℝ) := by
      push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rwa [hpow] at h1
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn_pos hlog2

/-- For `2 ≤ n`, `1 ≤ log₂ n`. -/
private lemma one_le_logb_two_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hn2R
  rwa [Real.logb_self_eq_one (by norm_num)] at h

/-- For `2 ≤ n`, `1 ≤ min (iterLog3 (u / n)) (log₂ n)`. -/
private lemma one_le_min_iterLog3_logb {u n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) ≤ min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) :=
  le_min (one_le_iterLog3 _) (one_le_logb_two_of_two_le hn)

/-- **Unified Deterministic MMPHF Upper Bound (Section 2)**: for all `2 ≤ n < u`, there exists a
deterministic MMPHF using at most
`140 * (n * min (iterLog3 (u / n)) (log₂ n) + clog₂ (clog₂ u + 2))` bits. The additive `loglog u`
term is unavoidable for deterministic MMPHFs when `u` is super-doubly-exponential (see
`deterministic_space_lower_bound_loglog_u`). -/
theorem deterministic_mmphf_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {u n : ℕ}, 2 ≤ n → n < u →
      ∃ S : ℕ,
        (S : ℝ) ≤ C * ((n : ℝ) * min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) +
            (Nat.clog 2 (Nat.clog 2 u + 2) : ℝ)) ∧
        Nonempty (DeterministicMMPHF u n S) := by
  refine ⟨140, by norm_num, ?_⟩
  intro u n hn hnu
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := one_le_logb_two_of_two_le hn
  have hmin_ge1 : (1 : ℝ) ≤ min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) :=
    one_le_min_iterLog3_logb hn
  by_cases hsmall : u < 2 * n
  · refine ⟨u, ?_, ⟨bitArrayMMPHF (u := u) (by omega)⟩⟩
    have hu_le : (u : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (le_of_lt hsmall)
    have hclog_nn : (0 : ℝ) ≤ (Nat.clog 2 (Nat.clog 2 u + 2) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · by_cases hbig : 2 ^ (2 ^ (2 * n)) ≤ u
    · obtain ⟨S, hS, hM⟩ := exists_deterministic_nlogn_mmphf (by omega) hnu
      refine ⟨S, ?_, hM⟩
      have hmin_eq : min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) =
          Real.logb 2 (n : ℝ) := min_eq_right (logb_le_iterLog3_of_ge_tower hn hbig)
      rw [hmin_eq]
      -- Bound `log₂ (n * log₂ u + 4) ≤ n + clog₂ (clog₂ u + 2)`.
      have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
      have hlog_u : Real.logb 2 (u : ℝ) ≤ (Nat.clog 2 u : ℝ) := by
        have hpow : (u : ℝ) ≤ ((2 ^ Nat.clog 2 u : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_pow_clog (by norm_num) u
        have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hu_pos hpow
        push_cast at h1
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
      have harg_le : (n : ℝ) * Real.logb 2 (u : ℝ) + 4 ≤
          (2 : ℝ) ^ (n + Nat.clog 2 (Nat.clog 2 u + 2)) := by
        have hn_le : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
        have hw_le : Nat.clog 2 u + 2 ≤ 2 ^ Nat.clog 2 (Nat.clog 2 u + 2) :=
          Nat.le_pow_clog (by norm_num) _
        have hmul : (n : ℝ) * ((Nat.clog 2 u + 2 : ℕ) : ℝ) ≤
            (2 : ℝ) ^ (n + Nat.clog 2 (Nat.clog 2 u + 2)) := by
          have hnat : n * (Nat.clog 2 u + 2) ≤ 2 ^ (n + Nat.clog 2 (Nat.clog 2 u + 2)) := by
            rw [pow_add]; exact Nat.mul_le_mul hn_le hw_le
          exact_mod_cast hnat
        have h1 : (n : ℝ) * Real.logb 2 (u : ℝ) + 4 ≤ (n : ℝ) * ((Nat.clog 2 u + 2 : ℕ) : ℝ) := by
          push_cast; nlinarith
        exact le_trans h1 hmul
      have harg_pos : (0 : ℝ) < (n : ℝ) * Real.logb 2 (u : ℝ) + 4 := by
        have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 1 ≤ u by omega)
        have hlu : 0 ≤ Real.logb 2 (u : ℝ) := Real.logb_nonneg (by norm_num) hu1
        positivity
      have hlog_arg : Real.logb 2 ((n : ℝ) * Real.logb 2 (u : ℝ) + 4) ≤
          (n : ℝ) + (Nat.clog 2 (Nat.clog 2 u + 2) : ℝ) := by
        have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) harg_pos harg_le
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
        push_cast at h1; exact h1
      nlinarith
    · -- Intermediate regime `2 * n ≤ u < 2 ^ (2 ^ (2 * n))`.
      by_cases hcmp : iterLog3 ((u : ℝ) / (n : ℝ)) ≤ Real.logb 2 (n : ℝ)
      · obtain ⟨S, hS, hM⟩ := exists_kosolobov_bucketed_mmphf (u := u) hn (by omega)
        refine ⟨S, ?_, hM⟩
        rw [min_eq_left hcmp]
        have hclog_nn : (0 : ℝ) ≤ (Nat.clog 2 (Nat.clog 2 u + 2) : ℝ) := Nat.cast_nonneg _
        linarith
      · push Not at hcmp
        obtain ⟨S, hS, hM⟩ := exists_deterministic_nlogn_mmphf (by omega) hnu
        refine ⟨S, ?_, hM⟩
        rw [min_eq_right (le_of_lt hcmp)]
        have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
        have hlog_u : Real.logb 2 (u : ℝ) ≤ (Nat.clog 2 u : ℝ) := by
          have hpow : (u : ℝ) ≤ ((2 ^ Nat.clog 2 u : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_pow_clog (by norm_num) u
          have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hu_pos hpow
          push_cast at h1
          rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
        have harg_le : (n : ℝ) * Real.logb 2 (u : ℝ) + 4 ≤
            (2 : ℝ) ^ (n + Nat.clog 2 (Nat.clog 2 u + 2)) := by
          have hn_le : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
          have hw_le : Nat.clog 2 u + 2 ≤ 2 ^ Nat.clog 2 (Nat.clog 2 u + 2) :=
            Nat.le_pow_clog (by norm_num) _
          have hnat : n * (Nat.clog 2 u + 2) ≤ 2 ^ (n + Nat.clog 2 (Nat.clog 2 u + 2)) := by
            rw [pow_add]; exact Nat.mul_le_mul hn_le hw_le
          have hmul : (n : ℝ) * ((Nat.clog 2 u + 2 : ℕ) : ℝ) ≤
              (2 : ℝ) ^ (n + Nat.clog 2 (Nat.clog 2 u + 2)) := by exact_mod_cast hnat
          have h1 : (n : ℝ) * Real.logb 2 (u : ℝ) + 4 ≤ (n : ℝ) * ((Nat.clog 2 u + 2 : ℕ) : ℝ) := by
            push_cast; nlinarith
          exact le_trans h1 hmul
        have harg_pos : (0 : ℝ) < (n : ℝ) * Real.logb 2 (u : ℝ) + 4 := by
          have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 1 ≤ u by omega)
          have hlu : 0 ≤ Real.logb 2 (u : ℝ) := Real.logb_nonneg (by norm_num) hu1
          positivity
        have hlog_arg : Real.logb 2 ((n : ℝ) * Real.logb 2 (u : ℝ) + 4) ≤
            (n : ℝ) + (Nat.clog 2 (Nat.clog 2 u + 2) : ℝ) := by
          have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) harg_pos harg_le
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
          push_cast at h1; exact h1
        nlinarith

/-- **Deterministic MMPHF Upper Bound without Additive `loglog u` Term** (sharp deterministic
regime `u ≤ 2 ^ (2 ^ (n * Nat.clog 2 n))`): for all `2 ≤ n < u ≤ 2 ^ (2 ^ (n * Nat.clog 2 n))`,
there exists a deterministic MMPHF using `O(n * min (iterLog3 (u / n)) (log₂ n))` bits. -/
theorem deterministic_mmphf_upper_bound_sharp_regime :
    ∃ C : ℝ, 0 < C ∧ ∀ {u n : ℕ}, 2 ≤ n → n < u → u ≤ 2 ^ (2 ^ (n * Nat.clog 2 n)) →
      ∃ S : ℕ,
        (S : ℝ) ≤ C * (n : ℝ) * min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) ∧
        Nonempty (DeterministicMMPHF u n S) := by
  obtain ⟨C₀, hC₀_pos, hDet⟩ := deterministic_mmphf_upper_bound
  refine ⟨5 * C₀, by positivity, ?_⟩
  intro u n hn hnu hu_ub
  obtain ⟨S, hS, hM⟩ := hDet hn hnu
  refine ⟨S, ?_, hM⟩
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := one_le_logb_two_of_two_le hn
  have hmin_ge1 : (1 : ℝ) ≤ min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) :=
    one_le_min_iterLog3_logb hn
  have hclog_le : (Nat.clog 2 (Nat.clog 2 u + 2) : ℝ) ≤
      4 * (n : ℝ) * min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) := by
    by_cases hbig : 2 ^ (2 ^ (2 * n)) ≤ u
    · rw [min_eq_right (logb_le_iterLog3_of_ge_tower hn hbig)]
      have hwu : Nat.clog 2 u ≤ 2 ^ (n * Nat.clog 2 n) :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr hu_ub
      have hwu2 : Nat.clog 2 u + 2 ≤ 2 ^ (n * Nat.clog 2 n + 1) := by
        rw [pow_succ']
        have hpos : 2 ≤ 2 ^ (n * Nat.clog 2 n) := by
          have h1 : 1 ≤ n * Nat.clog 2 n := by
            have := Nat.clog_pos (by norm_num : 1 < 2) (by omega : 1 < n)
            nlinarith
          calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n * Nat.clog 2 n) := Nat.pow_le_pow_right (by norm_num) h1
        omega
      have hc : Nat.clog 2 (Nat.clog 2 u + 2) ≤ n * Nat.clog 2 n + 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr hwu2
      have hcn : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 :=
        nat_clog_le_logb_add_one (by omega)
      have hcR : (Nat.clog 2 (Nat.clog 2 u + 2) : ℝ) ≤ (n : ℝ) * (Nat.clog 2 n : ℝ) + 1 := by
        exact_mod_cast hc
      nlinarith
    · push Not at hbig
      have hwu : Nat.clog 2 u ≤ 2 ^ (2 * n) :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr (le_of_lt hbig)
      have hwu2 : Nat.clog 2 u + 2 ≤ 2 ^ (2 * n + 1) := by
        rw [pow_succ']
        have hpos : 2 ≤ 2 ^ (2 * n) := by
          calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hc : Nat.clog 2 (Nat.clog 2 u + 2) ≤ 2 * n + 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr hwu2
      have hcR : (Nat.clog 2 (Nat.clog 2 u + 2) : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast hc
      nlinarith
  nlinarith

/-- Wrap any deterministic `S`-bit MMPHF as a trivial randomized MMPHF on `Unit` with worst-case
expected space at most `S`. -/
private noncomputable def deterministicToRandomized {u n S : ℕ} (M : DeterministicMMPHF u n S) :
    RandomizedMMPHF u n Unit where
  encode := fun _ x => (List.finRange S).map (M.correct x).choose
  rank := fun _ a bs => M.rank a (fun i => bs.getD i.val false)
  correct := fun _ x i => by
    have hfun : (fun r : Fin S => ((List.finRange S).map (M.correct x).choose).getD r.val false) =
        (M.correct x).choose := by
      funext r
      have hlen : r.val < ((List.finRange S).map (M.correct x).choose).length := by simp
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
      simp
    rw [hfun]
    exact (M.correct x).choose_spec i

private lemma maxExpectedSpace_deterministicToRandomized {u n S : ℕ}
    (M : DeterministicMMPHF u n S) :
    maxExpectedSpace (deterministicToRandomized M) (PMF.pure ()) ≤ ENNReal.ofReal (S : ℝ) := by
  rw [maxExpectedSpace_le_iff]
  intro x
  rw [tsum_fintype]
  simp [deterministicToRandomized, PMF.pure_apply]

/-- **Unified Randomized MMPHF Upper Bound (Section 2, ALL `2 ≤ n < u`, zero upper bound on `u`)**:
there exists `C > 0` such that for EVERY `2 ≤ n < u`, there exists a randomized MMPHF achieving
worst-case expected space at most `C * n * min (iterLog3 (u / n)) (log₂ n)` bits. -/
theorem randomized_mmphf_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {u n : ℕ}, 2 ≤ n → n < u →
      ∃ (R : Type) (_ : Fintype R) (μ : PMF R) (M : RandomizedMMPHF u n R),
        maxExpectedSpace M μ ≤
          ENNReal.ofReal (C * (n : ℝ) *
            min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ))) := by
  obtain ⟨Cdet, hCdet_pos, hDet⟩ := deterministic_mmphf_upper_bound_sharp_regime
  refine ⟨max Cdet 18, lt_of_lt_of_le hCdet_pos (le_max_left _ _), ?_⟩
  intro u n hn hnu
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := one_le_logb_two_of_two_le hn
  have hmin_ge1 : (1 : ℝ) ≤ min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) :=
    one_le_min_iterLog3_logb hn
  by_cases hn4 : n < 4
  · obtain ⟨R, hFin, μ, M, hSpace⟩ := exists_randomized_nlogn_mmphf (by omega) hnu
    refine ⟨R, hFin, μ, M, le_trans hSpace (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [max_eq_right hlogn_ge1]
    have hlogn_le2 : Real.logb 2 (n : ℝ) ≤ 2 := by
      have hn4R : (n : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by
        have : n ≤ 4 := by omega
        have hcast : (n : ℝ) ≤ 4 := by exact_mod_cast this
        linarith
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hn4R
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    have hC18 : (18 : ℝ) ≤ max Cdet 18 := le_max_right _ _
    have hprod : 18 * (n : ℝ) ≤
        max Cdet 18 * (n : ℝ) * min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) := by
      have h1 : 18 * (n : ℝ) ≤ max Cdet 18 * (n : ℝ) := by nlinarith
      have h2 : max Cdet 18 * (n : ℝ) ≤
          max Cdet 18 * (n : ℝ) * min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) := by
        nlinarith
      exact le_trans h1 h2
    nlinarith
  · by_cases hbig : 2 ^ (2 ^ (2 * n)) ≤ u
    · obtain ⟨R, hFin, μ, M, hSpace⟩ := exists_randomized_nlogn_mmphf (by omega) hnu
      refine ⟨R, hFin, μ, M, le_trans hSpace (ENNReal.ofReal_le_ofReal ?_)⟩
      rw [min_eq_right (logb_le_iterLog3_of_ge_tower hn hbig), max_eq_right hlogn_ge1]
      have hC18 : (18 : ℝ) ≤ max Cdet 18 := le_max_right _ _
      have hprod : 18 * ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤
          max Cdet 18 * (n : ℝ) * Real.logb 2 (n : ℝ) := by
        have hnl_nn : (0 : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by positivity
        nlinarith
      nlinarith
    · push Not at hbig
      have hclog2 : 2 ≤ Nat.clog 2 n := by
        have := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr (show 2 ^ 1 < n by omega)
        omega
      have hu_ub : u ≤ 2 ^ (2 ^ (n * Nat.clog 2 n)) := by
        have hexp : 2 * n ≤ n * Nat.clog 2 n := by nlinarith
        exact le_trans (le_of_lt hbig)
          (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hexp))
      obtain ⟨S, hS, ⟨M⟩⟩ := hDet hn hnu hu_ub
      refine ⟨Unit, inferInstance, PMF.pure (), deterministicToRandomized M,
        le_trans (maxExpectedSpace_deterministicToRandomized M) (ENNReal.ofReal_le_ofReal ?_)⟩
      have hCdet_le : Cdet ≤ max Cdet 18 := le_max_left _ _
      have hprod_nn :
          (0 : ℝ) ≤ (n : ℝ) * min (iterLog3 ((u : ℝ) / (n : ℝ))) (Real.logb 2 (n : ℝ)) := by
        positivity
      nlinarith

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- **Non-vacuity witness for `deterministic_mmphf_lower_bound`**: for every `ε > 0` and every
threshold `N₀`, there exist non-degenerate `u, n, S` (`max N₀ 2 ≤ n`, `n < u`,
`(1 + ε) * n ≤ u`, `2 ≤ S`) and a concrete `DeterministicMMPHF u n S` simultaneously satisfying
all hypotheses of `deterministic_mmphf_lower_bound`. -/
theorem deterministic_mmphf_nonvacuous {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ (u n S : ℕ) (_ : DeterministicMMPHF u n S),
      max N₀ 2 ≤ n ∧ n < u ∧ (1 + ε) * (n : ℝ) ≤ (u : ℝ) ∧ 2 ≤ S := by
  let n := max N₀ 2
  let u := Nat.ceil ((1 + ε) * (n : ℝ)) + 2
  have hn2 : 2 ≤ n := le_max_right _ _
  have hu_ge : (1 + ε) * (n : ℝ) ≤ (u : ℝ) := by
    have h1 := Nat.le_ceil ((1 + ε) * (n : ℝ))
    have h2 : (Nat.ceil ((1 + ε) * (n : ℝ)) : ℝ) ≤ (u : ℝ) := by
      exact_mod_cast (show Nat.ceil ((1 + ε) * (n : ℝ)) ≤ u by dsimp only [u]; omega)
    exact le_trans h1 h2
  have hnu : n < u := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlt : (n : ℝ) < (u : ℝ) := by nlinarith
    exact_mod_cast hlt
  exact ⟨u, n, u, bitArrayMMPHF (u := u) (by omega), le_rfl, hnu, hu_ge, by dsimp only [u]; omega⟩

/-- **Non-vacuity witness for `randomized_mmphf_lower_bound`**: for every `ε > 0` and every
threshold `N₀`, there exist non-degenerate `u, n` (`max N₀ 2 ≤ n`, `n < u`, `(1 + ε) * n ≤ u`),
a finite tape `R`, a distribution `μ : PMF R`, a concrete `RandomizedMMPHF u n R`, and `d ≥ 0`
simultaneously satisfying all hypotheses of `randomized_mmphf_lower_bound`. -/
theorem randomized_mmphf_nonvacuous {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ (u n : ℕ) (R : Type) (_ : Fintype R) (μ : PMF R) (M : RandomizedMMPHF u n R) (d : ℝ),
      max N₀ 2 ≤ n ∧ n < u ∧ (1 + ε) * (n : ℝ) ≤ (u : ℝ) ∧ 0 ≤ d ∧
      maxExpectedSpace M μ ≤ ENNReal.ofReal d := by
  obtain ⟨u, n, S, M, hn, hnu, hu, _⟩ := deterministic_mmphf_nonvacuous hε N₀
  exact ⟨u, n, Unit, inferInstance, PMF.pure (), deterministicToRandomized M, (S : ℝ),
    hn, hnu, hu, Nat.cast_nonneg S, maxExpectedSpace_deterministicToRandomized M⟩

end Papers.arxiv_2403_07760
