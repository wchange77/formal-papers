module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Logan Kenwright, Partha Roop, Sobhan
   Chatterjee, Nathan Allen, "Synchronous Observers Revisited for Runtime Verification of Lustre
   Using STL", arXiv:2608.12693, https://arxiv.org/abs/2608.12693. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12693.Semantics

/-!
# The `until_leaf` Primitive and Lemma 1 (Leaf Correctness)

This module formalizes the Lustre `until_leaf` primitive of Kenwright, Roop, Chatterjee, and Allen
(`arXiv:2608.12693`, Section 4.2, Listing 1 `lst:until-leaf`, and Lemma 1 `lem:leaf-correct`):

- **Lustre stream primitives**: denotational `lustreFby` (`e₁ -> e₂`) and `lustrePre` (`pre(e)`).
- **Literal Listing 1 (`untilLeafLiteral`, `main.tex:579–590`)**: exact recurrence invariants,
  mutual exclusion, exact positive/negative domain theorems (`lo ≥ 1`, `psi = const true`, and
  at/after horizon `hi ≤ n`), plus explicit counterexample witnesses for the two boundary
  discrepancies in Listing 1:
  1. `untilLeafLiteral_counterexample_lo_zero` / `untilLeafLiteral_counterexample_always_zero`:
     `found = false -> (pre(found) or (in_win and phi and alive))` forces `found(0) = false`,
     ignoring tick-0 witnesses whenever `lo_c = 0`.
  2. `untilLeafLiteral_counterexample_early_lag`: using `pre(psi)` inside `alive` and
     `rn = not found and (not alive or n >= hi_c)` delays early termination by 1 tick when `psi`
     fails at tick `k < hi_c` (already observed in prose at `main.tex:412–413`).
- **Sharp repair (`untilLeaf`) and Mealy-machine realization (`untilLeafMealy`)**: parenthesizing
  `found = (false -> pre(found)) or (in_win and phi and alive)` and checking current-tick
  `alive_now = alive and (not in_active or psi)` in `rn`, proving **Lemma 1 (`lem:leaf-correct`)**
  for all `0 ≤ t ≤ t + a ≤ t + b` and every tick `n : ℕ`.
-/

public section

namespace Papers.arxiv_2608_12693

universe u

open Cslib
open Cslib.Logic

/-! ### Lustre Stream Primitives -/

/-- Denotational semantics of the Lustre followed-by operator `x -> y`: returns `x 0` at tick `0`
and `y (n + 1)` at tick `n + 1` (Section 2.2, lines 249–251). -/
def lustreFby {α : Type u} (x y : ℕ → α) : ℕ → α
  | 0 => x 0
  | n + 1 => y (n + 1)

/-- Denotational semantics of the Lustre `pre(x)` delay operator (guarded by `->` at tick `0`). -/
def lustrePre {α : Type u} (init : α) (x : ℕ → α) : ℕ → α
  | 0 => init
  | n + 1 => x n

@[simp] theorem lustreFby_zero {α : Type u} (x y : ℕ → α) : lustreFby x y 0 = x 0 := by rfl

@[simp] theorem lustreFby_succ {α : Type u} (x y : ℕ → α) (n : ℕ) :
    lustreFby x y (n + 1) = y (n + 1) := by rfl

@[simp] theorem lustrePre_succ {α : Type u} (init : α) (x : ℕ → α) (n : ℕ) :
    lustrePre init x (n + 1) = x n := by rfl

/-! ### Listing 1 (`lst:until-leaf`): Literal Recurrence, Domain Theorems, and Counterexamples -/

/-- The `alive` stream of Listing 1 (`main.tex:586`):
`alive = true -> (pre(alive) and (not pre(in_active) or pre(psi)))`. -/
def untilLeafAlive (psi : ℕ → Bool) (iStart : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => untilLeafAlive psi iStart n && (!decide (iStart ≤ n) || psi n)

/-- Exact invariant for `untilLeafAlive` (`main.tex:1008–1012`): `alive` holds at tick `n` iff
`psi` held on every tick `j ∈ [iStart, n)`. -/
theorem untilLeafAlive_eq_true_iff (psi : ℕ → Bool) (iStart n : ℕ) :
    untilLeafAlive psi iStart n = true ↔ ∀ j, iStart ≤ j → j < n → psi j = true := by
  induction n with
  | zero =>
    simp [untilLeafAlive]
  | succ k ih =>
    simp only [untilLeafAlive, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, ih]
    constructor
    · rintro ⟨hprev, hcur⟩ j hge hlt
      by_cases hjk : j < k
      · exact hprev j hge hjk
      · have heq : j = k := by omega
        subst heq
        rcases hcur with hnot | hpsi
        · exact absurd hge hnot
        · exact hpsi
    · intro hall
      refine ⟨fun j hge hlt ↦ hall j hge (Nat.lt_succ_of_lt hlt), ?_⟩
      by_cases hk : iStart ≤ k
      · exact Or.inr (hall k hk (Nat.lt_succ_self k))
      · exact Or.inl hk

/-- The literal `found` stream of Listing 1 (`main.tex:587`):
`found = false -> (pre(found) or (in_win and phi and alive))`. -/
def untilLeafFoundLiteral (phi psi : ℕ → Bool) (lo hi iStart : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 =>
      untilLeafFoundLiteral phi psi lo hi iStart n ||
        (decide (lo ≤ n + 1) && decide (n + 1 ≤ hi) && phi (n + 1) &&
          untilLeafAlive psi iStart (n + 1))

/-- Exact invariant for literal Listing 1's `found`: it detects witnesses at ticks `m ≥ 1`
(omitting `m = 0` when `lo = 0`). -/
theorem untilLeafFoundLiteral_eq_true_iff (phi psi : ℕ → Bool) (lo hi iStart n : ℕ) :
    untilLeafFoundLiteral phi psi lo hi iStart n = true ↔
      ∃ m, 1 ≤ m ∧ m ≤ n ∧ lo ≤ m ∧ m ≤ hi ∧ phi m = true ∧
        ∀ j, iStart ≤ j → j < m → psi j = true := by
  induction n with
  | zero =>
    simp only [untilLeafFoundLiteral, Bool.false_eq_true, false_iff, not_exists]
    intro m hm
    omega
  | succ k ih =>
    simp only [untilLeafFoundLiteral, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      ih, untilLeafAlive_eq_true_iff]
    constructor
    · rintro (⟨m, h1, hle, hlo, hhi, hφ, hψ⟩ | ⟨⟨⟨hlo, hhi⟩, hφ⟩, hψ⟩)
      · exact ⟨m, h1, Nat.le_succ_of_le hle, hlo, hhi, hφ, hψ⟩
      · exact ⟨k + 1, by omega, le_rfl, hlo, hhi, hφ, hψ⟩
    · rintro ⟨m, h1, hle, hlo, hhi, hφ, hψ⟩
      by_cases hm : m ≤ k
      · exact Or.inl ⟨m, h1, hm, hlo, hhi, hφ, hψ⟩
      · have heq : m = k + 1 := by omega
        subst heq
        exact Or.inr ⟨⟨⟨hlo, hhi⟩, hφ⟩, hψ⟩

/-- Literal Listing 1 (`lst:until-leaf`, `main.tex:579–590`) verdict pair `(rp, rn)` at tick `n`. -/
def untilLeafLiteral (phi psi : ℕ → Bool) (lo hi iStart n : ℕ) : VerdictPair :=
  let found := untilLeafFoundLiteral phi psi lo hi iStart n
  let alive := untilLeafAlive psi iStart n
  ⟨found, !found && (!alive || decide (hi ≤ n))⟩

/-- Literal Listing 1 satisfies the Kleene mutual-exclusion invariant at every tick. -/
theorem untilLeafLiteral_valid (phi psi : ℕ → Bool) (lo hi iStart n : ℕ) :
    (untilLeafLiteral phi psi lo hi iStart n).Valid := by
  rw [VerdictPair.valid_iff]
  unfold untilLeafLiteral
  cases untilLeafFoundLiteral phi psi lo hi iStart n <;> simp

/-- **Formalization Note Counterexample 1 (`main.tex:587`)**: when `lo = 0, hi = 0, iStart = 0`
and both `phi` and `psi` are identically `true`, literal Listing 1 emits `def_false` (`(false,
true)`) at every tick `n`, whereas Definition 8 (`def:explicit-semantics`) gives `def_true`
(`(true, false)`). -/
theorem untilLeafLiteral_counterexample_lo_zero (n : ℕ) :
    let s : ωSequence (Bool → Bool) := ⟨fun _ _ ↦ true⟩
    untilLeafLiteral (fun k ↦ s k true) (fun k ↦ s k false) 0 0 0 n = VerdictPair.defFalse ∧
      explicitPair s 0 n (.bUntil 0 0 (.atom false) (.atom true)) = VerdictPair.defTrue := by
  refine ⟨?_, ?_⟩
  · have hfound : untilLeafFoundLiteral (fun _ ↦ true) (fun _ ↦ true) 0 0 0 n = false := by
      cases h : untilLeafFoundLiteral (fun _ ↦ true) (fun _ ↦ true) 0 0 0 n
      · rfl
      · obtain ⟨m, h1, _, _, hhi, _, _⟩ := (untilLeafFoundLiteral_eq_true_iff _ _ _ _ _ _).mp h
        omega
    ext
    · simpa [untilLeafLiteral] using hfound
    · simp [untilLeafLiteral, hfound]
  · ext
    · rw [VerdictPair.pos_defTrue, explicitPair_bUntil, untilPair_pos, untilPos_eq_true_iff]
      exact ⟨0, le_rfl, le_rfl, by simp [atomEnv_of_le], fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    · have hv := explicitPair_valid (⟨fun _ _ ↦ true⟩ : ωSequence (Bool → Bool)) 0 n
        (.bUntil 0 0 (.atom false) (.atom true))
      have hpos : (explicitPair (⟨fun _ _ ↦ true⟩ : ωSequence (Bool → Bool)) 0 n
          (.bUntil 0 0 (.atom false) (.atom true))).pos = true := by
        rw [explicitPair_bUntil, untilPair_pos, untilPos_eq_true_iff]
        exact ⟨0, le_rfl, le_rfl, by simp [atomEnv_of_le], fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
      rw [VerdictPair.valid_iff, hpos] at hv
      simpa using hv

/-- **Formalization Note Counterexample 1b (`main.tex:282, 587, 606–608`)**: for `□_{[0,5]} p`
on a trace where `p(0) = false` and `p(k) = true` for `k ≥ 1`, literal Listing 1 with negated
input and swapped outputs emits `def_true` at tick `5`, whereas Definition 8 (`explicitPair`)
gives `def_false`. -/
theorem untilLeafLiteral_counterexample_always_zero :
    let s : ωSequence (Unit → Bool) := ⟨fun k _ ↦ decide (k ≠ 0)⟩
    (untilLeafLiteral (fun k ↦ !(s k ())) (fun _ ↦ true) 0 5 0 5).kNot = VerdictPair.defTrue ∧
      explicitPair s 0 5 (.always 0 5 (.atom ())) = VerdictPair.defFalse := by
  refine ⟨?_, ?_⟩
  · have hfound : untilLeafFoundLiteral (fun k ↦ !decide (k ≠ 0)) (fun _ ↦ true) 0 5 0 5 =
        false := by
      cases h : untilLeafFoundLiteral (fun k ↦ !decide (k ≠ 0)) (fun _ ↦ true) 0 5 0 5
      · rfl
      · obtain ⟨m, h1, _, _, _, hφ, _⟩ := (untilLeafFoundLiteral_eq_true_iff _ _ _ _ _ _).mp h
        have hm : m ≠ 0 := by omega
        simp [hm] at hφ
    ext
    · rw [VerdictPair.pos_kNot, VerdictPair.pos_defTrue]
      unfold untilLeafLiteral
      change (!untilLeafFoundLiteral (fun k ↦ !decide (k ≠ 0)) (fun _ ↦ true) 0 5 0 5 &&
        (!untilLeafAlive (fun _ ↦ true) 0 5 || decide (5 ≤ 5))) = true
      rw [hfound]
      rfl
    · simpa [untilLeafLiteral] using hfound
  · ext
    · have hneg : (explicitPair (⟨fun k _ ↦ decide (k ≠ 0)⟩ : ωSequence (Unit → Bool)) 0 5
          (.always 0 5 (.atom ()))).neg = true := by
        rw [explicitPair_eq_explicitPairEnv, explicitPairEnv_always_neg_iff]
        exact ⟨0, le_rfl, by omega, by simp [atomEnv_of_le]⟩
      have hv := explicitPair_valid (⟨fun k _ ↦ decide (k ≠ 0)⟩ : ωSequence (Unit → Bool)) 0 5
        (.always 0 5 (.atom ()))
      rw [VerdictPair.valid_iff, hneg] at hv
      simpa using hv
    · rw [VerdictPair.neg_defFalse, explicitPair_eq_explicitPairEnv,
        explicitPairEnv_always_neg_iff]
      exact ⟨0, le_rfl, by omega, by simp [atomEnv_of_le]⟩

/-- **Formalization Note Counterexample 2 (`main.tex:412–413, 586, 589`)**: on the Fig. 1(b)
parameters `lo = 2, hi = 4, iStart = 0` with `phi = const false` and `psi(k) = (k < 2)`, at
tick `n = 2` Definition 8 (`eq:until-neg`) is already `def_false`, whereas literal Listing 1
still reports `unknown` (`rn = false`) and lags by 1 tick until `n = 3`. -/
theorem untilLeafLiteral_counterexample_early_lag :
    let s : ωSequence (Bool → Bool) := ⟨fun k p ↦ if p then false else decide (k < 2)⟩
    (untilLeafLiteral (fun k ↦ s k true) (fun k ↦ s k false) 2 4 0 2).neg = false ∧
      (untilLeafLiteral (fun k ↦ s k true) (fun k ↦ s k false) 2 4 0 3).neg = true ∧
      (explicitPair s 0 2 (.bUntil 2 4 (.atom false) (.atom true))).neg = true := by
  refine ⟨?_, ?_, ?_⟩
  · have halive : untilLeafAlive (fun k ↦ decide (k < 2)) 0 2 = true := by
      rw [untilLeafAlive_eq_true_iff]
      intro j _ hj
      simp [hj]
    simp [untilLeafLiteral, halive]
  · have hfound : untilLeafFoundLiteral (fun _ ↦ false) (fun k ↦ decide (k < 2)) 2 4 0 3 =
        false := by
      cases h : untilLeafFoundLiteral (fun _ ↦ false) (fun k ↦ decide (k < 2)) 2 4 0 3
      · rfl
      · obtain ⟨_, _, _, _, _, hφ, _⟩ := (untilLeafFoundLiteral_eq_true_iff _ _ _ _ _ _).mp h
        exact absurd hφ (by decide)
    have halive : untilLeafAlive (fun k ↦ decide (k < 2)) 0 3 = false := by
      cases h : untilLeafAlive (fun k ↦ decide (k < 2)) 0 3
      · rfl
      · have h2 := (untilLeafAlive_eq_true_iff _ _ _).mp h 2 (Nat.zero_le 2) (by omega)
        exact absurd h2 (by decide)
    simp [untilLeafLiteral, hfound, halive]
  · rw [explicitPair_bUntil, untilPair_neg, untilNeg_eq_true_iff]
    left
    refine ⟨2, by omega, by simp [atomEnv_of_le], fun i hlo hhi ↦ ?_⟩
    have hi : i = 2 := by omega
    subst hi
    simp [atomEnv_of_le]

/-- Exact positive verdict agreement of literal Listing 1 whenever `1 ≤ t + a` and `a ≤ b`. -/
theorem untilLeafLiteral_pos_eq_of_pos (phi psi : ℕ → Bool) (t a b n : ℕ)
    (hpos : 1 ≤ t + a) :
    (untilLeafLiteral phi psi (t + a) (t + b) t n).pos =
      untilPos (fun k ↦ if k ≤ n then psi k else false)
        (fun k ↦ if k ≤ n then phi k else false) a b t := by
  rw [Bool.eq_iff_iff]
  unfold untilLeafLiteral
  dsimp only
  rw [untilLeafFoundLiteral_eq_true_iff, untilPos_eq_true_iff]
  constructor
  · rintro ⟨m, _, hmn, hlo, hhi, hφ, hψ⟩
    refine ⟨m - t, by omega, by omega, ?_, fun j hj ↦ ?_⟩
    · have hsub : t + (m - t) = m := by omega
      rw [hsub]
      simp [hmn, hφ]
    · have hlt : t + j < m := by omega
      have hle : t + j ≤ n := by omega
      simp [hle, hψ (t + j) (by omega) hlt]
  · rintro ⟨i, ha, hb, hφ, hψ⟩
    have hle : t + i ≤ n := by
      by_contra hgt
      simp [hgt] at hφ
    have hφ' : phi (t + i) = true := by simpa [hle] using hφ
    refine ⟨t + i, by omega, hle, by omega, by omega, hφ', fun j hge hlt ↦ ?_⟩
    have hj := hψ (j - t) (by omega)
    have hsub : t + (j - t) = j := by omega
    rw [hsub] at hj
    have hjle : j ≤ n := by omega
    simpa [hjle] using hj

/-- Exact negative soundness of literal Listing 1 at every tick whenever `1 ≤ t + a`. -/
theorem untilLeafLiteral_neg_sound (phi psi : ℕ → Bool) (t a b n : ℕ)
    (hpos : 1 ≤ t + a)
    (hrn : (untilLeafLiteral phi psi (t + a) (t + b) t n).neg = true) :
    untilNeg (fun k ↦ if k ≤ n then !psi k else false)
      (fun k ↦ if k ≤ n then !phi k else false) a b t = true := by
  unfold untilLeafLiteral at hrn
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hrn
  obtain ⟨hnotf, hreason⟩ := hrn
  have hno_wit : ∀ m, m ≤ n → t + a ≤ m → m ≤ t + b →
      (∀ j, t ≤ j → j < m → psi j = true) → phi m = false := by
    intro m hmn hlo hhi hψ
    cases hφ : phi m
    · rfl
    · have hf : untilLeafFoundLiteral phi psi (t + a) (t + b) t n = true :=
        (untilLeafFoundLiteral_eq_true_iff _ _ _ _ _ _).mpr
          ⟨m, by omega, hmn, hlo, hhi, hφ, hψ⟩
      rw [hnotf] at hf
      exact absurd hf (by decide)
  rw [untilNeg_eq_true_iff_kleeneDual]
  intro i ha hb
  rcases hreason with hnotalive | hge
  · have hex : ∃ j, t ≤ j ∧ j < n ∧ psi j = false := by
      by_contra hall
      push Not at hall
      have hal : untilLeafAlive psi t n = true := by
        rw [untilLeafAlive_eq_true_iff]
        intro j hge' hlt'
        cases hψj : psi j
        · exact absurd hψj (hall j hge' hlt')
        · rfl
      rw [hnotalive] at hal
      exact absurd hal (by decide)
    classical
    let j₀ := Nat.find hex
    have hj₀ : t ≤ j₀ ∧ j₀ < n ∧ psi j₀ = false := Nat.find_spec hex
    by_cases hij : t + i ≤ j₀
    · left
      have hle : t + i ≤ n := by omega
      have hψprev : ∀ j, t ≤ j → j < t + i → psi j = true := by
        intro j hge' hlt'
        have hmin := Nat.find_min hex (show j < j₀ by omega)
        push Not at hmin
        cases hψj : psi j
        · exact absurd hψj (hmin hge' (by omega))
        · rfl
      simp [hle, hno_wit (t + i) hle (by omega) (by omega) hψprev]
    · right
      refine ⟨j₀ - t, by omega, ?_⟩
      have hsub : t + (j₀ - t) = j₀ := by omega
      rw [hsub]
      simp [show j₀ ≤ n by omega, hj₀.2.2]
  · by_cases hψall : ∀ j, t ≤ j → j < t + i → psi j = true
    · left
      have hle : t + i ≤ n := by omega
      simp [hle, hno_wit (t + i) hle (by omega) (by omega) hψall]
    · right
      push Not at hψall
      obtain ⟨j, hge', hlt', hne⟩ := hψall
      refine ⟨j - t, by omega, ?_⟩
      have hsub : t + (j - t) = j := by omega
      rw [hsub]
      have hjle : j ≤ n := by omega
      cases hψj : psi j
      · simp [hjle]
      · exact absurd hψj hne

/-- Literal Listing 1 detects every early-termination or window-expiry falsification with at most
a 1-tick lag whenever `a ≤ b`. -/
theorem untilLeafLiteral_neg_at_most_one_tick_lag (phi psi : ℕ → Bool) (t a b n : ℕ)
    (hab : a ≤ b)
    (hneg : untilNeg (fun k ↦ if k ≤ n then !psi k else false)
      (fun k ↦ if k ≤ n then !phi k else false) a b t = true) :
    (untilLeafLiteral phi psi (t + a) (t + b) t (n + 1)).neg = true := by
  have hnotf : untilLeafFoundLiteral phi psi (t + a) (t + b) t (n + 1) = false := by
    cases hf : untilLeafFoundLiteral phi psi (t + a) (t + b) t (n + 1)
    · rfl
    · obtain ⟨m, _, _, hlo, hhi, hφm, hψm⟩ := (untilLeafFoundLiteral_eq_true_iff _ _ _ _ _ _).mp hf
      have hdual := (untilNeg_eq_true_iff_kleeneDual _ _ _ _ _).mp hneg (m - t)
        (by omega) (by omega)
      have hsub : t + (m - t) = m := by omega
      rw [hsub] at hdual
      rcases hdual with hφn | ⟨j, hjlt, hψn⟩
      · by_cases hle : m ≤ n
        · simp [hle, hφm] at hφn
        · simp [hle] at hφn
      · by_cases hle : t + j ≤ n
        · have hψt := hψm (t + j) (by omega) (by omega)
          simp [hle, hψt] at hψn
        · simp [hle] at hψn
  unfold untilLeafLiteral
  simp only [hnotf, Bool.not_false, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  rw [untilNeg_eq_true_iff] at hneg
  rcases hneg with ⟨k, hk, hψk, _⟩ | hall
  · left
    by_cases hle : t + k ≤ n
    · simp only [hle, ↓reduceIte] at hψk
      cases hal : untilLeafAlive psi t (n + 1)
      · rfl
      · have htrue := (untilLeafAlive_eq_true_iff _ _ _).mp hal (t + k) (by omega) (by omega)
        simp [htrue] at hψk
    · simp [hle] at hψk
  · right
    have hb := hall b hab le_rfl
    by_cases hle : t + b ≤ n
    · omega
    · simp [hle] at hb

/-- On every `□`/`◇` leaf (`psi = const true`) with `1 ≤ t + a` and `a ≤ b` (covering all
non-zero-lower-bound case studies in Table 1), literal Listing 1 agrees with Definition 8 at
every tick `n`. -/
theorem untilLeafLiteral_eq_explicit_of_pos_psi_true (phi : ℕ → Bool) (t a b n : ℕ)
    (hpos : 1 ≤ t + a) (hab : a ≤ b) :
    untilLeafLiteral phi (fun _ ↦ true) (t + a) (t + b) t n =
      untilPair (fun _ ↦ VerdictPair.defTrue)
        (fun k ↦ if k ≤ n then VerdictPair.ofBool (phi k) else VerdictPair.unknown) a b t := by
  ext
  · rw [untilLeafLiteral_pos_eq_of_pos phi (fun _ ↦ true) t a b n hpos, untilPair_pos]
    rw [Bool.eq_iff_iff, untilPos_eq_true_iff, untilPos_eq_true_iff]
    constructor
    · rintro ⟨i, ha, hb, hφ, _⟩
      refine ⟨i, ha, hb, ?_, fun _ _ ↦ VerdictPair.pos_defTrue⟩
      by_cases hle : t + i ≤ n
      · simp only [hle, ↓reduceIte] at hφ
        simp [hle, hφ]
      · simp [hle] at hφ
    · rintro ⟨i, ha, hb, hφ, _⟩
      by_cases hle : t + i ≤ n
      · simp only [hle, ↓reduceIte, VerdictPair.pos_ofBool] at hφ
        exact ⟨i, ha, hb, by simp [hle, hφ], fun j hj ↦ by simp [show t + j ≤ n by omega]⟩
      · simp [hle] at hφ
  · rw [Bool.eq_iff_iff]
    constructor
    · intro hrn
      have hs := untilLeafLiteral_neg_sound phi (fun _ ↦ true) t a b n hpos hrn
      rw [untilPair_neg, untilNeg_eq_true_iff_kleeneDual]
      rw [untilNeg_eq_true_iff_kleeneDual] at hs
      intro i ha hb
      rcases hs i ha hb with hφ | ⟨j, _, hψ⟩
      · left
        by_cases hle : t + i ≤ n
        · simp only [hle, ↓reduceIte] at hφ
          simp [hle, hφ]
        · simp [hle] at hφ
      · by_cases hle : t + j ≤ n <;> simp [hle] at hψ
    · intro hneg
      rw [untilPair_neg, untilNeg_eq_true_iff_kleeneDual] at hneg
      have hb : t + b ≤ n := by
        rcases hneg b hab le_rfl with hφ | ⟨_, _, hψ⟩
        · by_cases hle : t + b ≤ n
          · exact hle
          · simp [hle] at hφ
        · simp at hψ
      have hnotf : untilLeafFoundLiteral phi (fun _ ↦ true) (t + a) (t + b) t n = false := by
        cases hf : untilLeafFoundLiteral phi (fun _ ↦ true) (t + a) (t + b) t n
        · rfl
        · obtain ⟨m, _, _, hlo, hhi, hφm, _⟩ :=
            (untilLeafFoundLiteral_eq_true_iff _ _ _ _ _ _).mp hf
          rcases hneg (m - t) (by omega) (by omega) with hφn | ⟨_, _, hψn⟩
          · have hsub : t + (m - t) = m := by omega
            rw [hsub] at hφn
            by_cases hle : m ≤ n
            · simp [hle, hφm] at hφn
            · simp [hle] at hφn
          · simp at hψn
      simp [untilLeafLiteral, hnotf, hb]

/-! ### Sharp Repair of `until_leaf`, Mealy Machine Realization, and Lemma 1 -/

/-- Repaired `found` stream: `(false -> pre(found)) or (in_win and phi and alive)`, evaluating
`in_win and phi and alive` at tick `0` as well so `lo = 0` is handled faithfully. -/
def untilLeafFound (phi psi : ℕ → Bool) (lo hi iStart : ℕ) : ℕ → Bool
  | 0 => decide (lo ≤ 0) && decide (0 ≤ hi) && phi 0
  | n + 1 =>
      untilLeafFound phi psi lo hi iStart n ||
        (decide (lo ≤ n + 1) && decide (n + 1 ≤ hi) && phi (n + 1) &&
          untilLeafAlive psi iStart (n + 1))

/-- Exact invariant for the repaired `found` stream at every tick `n` (including `lo = 0`). -/
theorem untilLeafFound_eq_true_iff (phi psi : ℕ → Bool) (lo hi iStart n : ℕ) :
    untilLeafFound phi psi lo hi iStart n = true ↔
      ∃ m ≤ n, lo ≤ m ∧ m ≤ hi ∧ phi m = true ∧
        ∀ j, iStart ≤ j → j < m → psi j = true := by
  induction n with
  | zero =>
    simp only [untilLeafFound, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hφ⟩
      exact ⟨0, le_rfl, hlo, hhi, hφ, fun j _ hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    · rintro ⟨m, hm0, hlo, hhi, hφ, _⟩
      have heq : m = 0 := Nat.eq_zero_of_le_zero hm0
      subst heq
      exact ⟨⟨hlo, hhi⟩, hφ⟩
  | succ k ih =>
    simp only [untilLeafFound, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih,
      untilLeafAlive_eq_true_iff]
    constructor
    · rintro (⟨m, hle, hlo, hhi, hφ, hψ⟩ | ⟨⟨⟨hlo, hhi⟩, hφ⟩, hψ⟩)
      · exact ⟨m, Nat.le_succ_of_le hle, hlo, hhi, hφ, hψ⟩
      · exact ⟨k + 1, le_rfl, hlo, hhi, hφ, hψ⟩
    · rintro ⟨m, hle, hlo, hhi, hφ, hψ⟩
      by_cases hm : m ≤ k
      · exact Or.inl ⟨m, hm, hlo, hhi, hφ, hψ⟩
      · have heq : m = k + 1 := by omega
        subst heq
        exact Or.inr ⟨⟨⟨hlo, hhi⟩, hφ⟩, hψ⟩

/-- Current-tick precondition liveness `alive_now(n) = alive(n) ∧ (¬(iStart ≤ n) ∨ psi(n))`,
eliminating the 1-tick lag on early termination. -/
def untilLeafAliveNow (psi : ℕ → Bool) (iStart n : ℕ) : Bool :=
  untilLeafAlive psi iStart n && (!decide (iStart ≤ n) || psi n)

theorem untilLeafAliveNow_eq_true_iff (psi : ℕ → Bool) (iStart n : ℕ) :
    untilLeafAliveNow psi iStart n = true ↔ ∀ j, iStart ≤ j → j ≤ n → psi j = true := by
  have h : untilLeafAliveNow psi iStart n = untilLeafAlive psi iStart (n + 1) := rfl
  rw [h, untilLeafAlive_eq_true_iff]
  constructor
  · intro hall j hge hle
    exact hall j hge (Nat.lt_succ_of_le hle)
  · intro hall j hge hlt
    exact hall j hge (Nat.le_of_lt_succ hlt)

/-- Repaired `until_leaf` primitive outputting `(rp, rn)` at tick `n`. -/
def untilLeaf (phi psi : ℕ → Bool) (lo hi iStart n : ℕ) : VerdictPair :=
  let found := untilLeafFound phi psi lo hi iStart n
  let aliveNow := untilLeafAliveNow psi iStart n
  ⟨found, !found && (!aliveNow || decide (hi ≤ n))⟩

theorem untilLeaf_pos (phi psi : ℕ → Bool) (lo hi iStart n : ℕ) :
    (untilLeaf phi psi lo hi iStart n).pos = untilLeafFound phi psi lo hi iStart n := by rfl

theorem untilLeaf_neg (phi psi : ℕ → Bool) (lo hi iStart n : ℕ) :
    (untilLeaf phi psi lo hi iStart n).neg =
      (!untilLeafFound phi psi lo hi iStart n &&
        (!untilLeafAliveNow psi iStart n || decide (hi ≤ n))) := by rfl

/-- Internal register state of the `until_leaf` synchronous observer Mealy machine
(tick counter `n`, Boolean register `alive`, Boolean latch `found`). -/
@[ext] structure UntilLeafState where
  /-- Current tick counter `n`. -/
  tick : ℕ
  /-- Whether `psi` has held on every active tick strictly before `tick`. -/
  alive : Bool
  /-- Whether a valid witness for `phi` has been observed strictly before `tick`. -/
  found : Bool
  deriving DecidableEq, Repr

/-- Realization of `untilLeaf` as a deterministic synchronous observer `MealyMachine`
(Definitions 4–5 & Listing 1). -/
def untilLeafMealy (lo hi iStart : ℕ) : MealyMachine UntilLeafState (Bool × Bool) VerdictPair where
  init := ⟨0, true, false⟩
  step q inp :=
    let inWin := decide (lo ≤ q.tick) && decide (q.tick ≤ hi)
    let inActive := decide (iStart ≤ q.tick)
    let found' := q.found || (inWin && inp.1 && q.alive)
    let alive' := q.alive && (!inActive || inp.2)
    let rn := !found' && (!alive' || decide (hi ≤ q.tick))
    (⟨q.tick + 1, alive', found'⟩, ⟨found', rn⟩)

/-- State invariant connecting `untilLeafMealy` to the denotational stream equations. -/
theorem untilLeafMealy_stateAt_eq (lo hi iStart : ℕ) (s : ωSequence (Bool × Bool)) (n : ℕ) :
    (untilLeafMealy lo hi iStart).stateAt s n =
      ⟨n, untilLeafAlive (fun k ↦ (s k).2) iStart n,
        match n with
        | 0 => false
        | k + 1 => untilLeafFound (fun m ↦ (s m).1) (fun m ↦ (s m).2) lo hi iStart k⟩ := by
  induction n with
  | zero =>
    rw [MealyMachine.stateAt_zero]
    rfl
  | succ k ih =>
    rw [MealyMachine.stateAt_succ, ih]
    cases k with
    | zero =>
      simp [untilLeafMealy, untilLeafAlive, untilLeafFound]
    | succ m =>
      simp [untilLeafMealy, untilLeafAlive, untilLeafFound]

/-- The Mealy machine `untilLeafMealy` computes `untilLeaf` identically at every tick `n`. -/
theorem untilLeafMealy_outputAt_eq (lo hi iStart : ℕ) (s : ωSequence (Bool × Bool)) (n : ℕ) :
    (untilLeafMealy lo hi iStart).outputAt s n =
      untilLeaf (fun k ↦ (s k).1) (fun k ↦ (s k).2) lo hi iStart n := by
  rw [MealyMachine.outputAt_eq, untilLeafMealy_stateAt_eq]
  cases n with
  | zero =>
    simp [untilLeafMealy, untilLeaf, untilLeafFound, untilLeafAliveNow, untilLeafAlive]
  | succ m =>
    simp [untilLeafMealy, untilLeaf, untilLeafFound, untilLeafAliveNow]

/-- Mutual exclusion (Property 1) holds unconditionally for `untilLeaf` at every tick. -/
theorem untilLeaf_valid (phi psi : ℕ → Bool) (lo hi iStart n : ℕ) :
    (untilLeaf phi psi lo hi iStart n).Valid := by
  rw [VerdictPair.valid_iff]
  unfold untilLeaf
  cases untilLeafFound phi psi lo hi iStart n <;> simp

/-- **Lemma 1 (`lem:leaf-correct`, obligation (i))**: for every window `[t + a, t + b]` with
`a ≤ b`, any Boolean predicate streams `phi` and `psi`, and every observation tick `n : ℕ`,
`untilLeaf` satisfies the three-valued trichotomy and equals the explicit enumerated verdict pair
of Definition 8 (`def:explicit-semantics`). -/
theorem untilLeaf_correct (phi psi : ℕ → Bool) (t a b n : ℕ) (hab : a ≤ b) :
    untilLeaf phi psi (t + a) (t + b) t n =
      untilPair
        (fun k ↦ if k ≤ n then VerdictPair.ofBool (psi k) else VerdictPair.unknown)
        (fun k ↦ if k ≤ n then VerdictPair.ofBool (phi k) else VerdictPair.unknown) a b t := by
  ext
  · rw [Bool.eq_iff_iff, untilPair_pos, untilPos_eq_true_iff]
    unfold untilLeaf
    dsimp only
    rw [untilLeafFound_eq_true_iff]
    constructor
    · rintro ⟨m, hmn, hlo, hhi, hφ, hψ⟩
      refine ⟨m - t, by omega, by omega, ?_, fun j hj ↦ ?_⟩
      · have hsub : t + (m - t) = m := by omega
        rw [hsub]
        simp [hmn, hφ]
      · have hlt : t + j < m := by omega
        have hle : t + j ≤ n := by omega
        simp [hle, hψ (t + j) (by omega) hlt]
    · rintro ⟨i, ha, hb, hφ, hψ⟩
      have hle : t + i ≤ n := by
        by_contra hgt
        simp [hgt] at hφ
      have hφ' : phi (t + i) = true := by simpa [hle] using hφ
      refine ⟨t + i, hle, by omega, by omega, hφ', fun j hge hlt ↦ ?_⟩
      have hj := hψ (j - t) (by omega)
      have hsub : t + (j - t) = j := by omega
      rw [hsub] at hj
      have hjle : j ≤ n := by omega
      simpa [hjle] using hj
  · rw [Bool.eq_iff_iff, untilPair_neg, untilNeg_eq_true_iff_kleeneDual]
    unfold untilLeaf
    dsimp only
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hnotf, hreason⟩ i ha hb
      have hno_wit : ∀ m ≤ n, t + a ≤ m → m ≤ t + b →
          (∀ j, t ≤ j → j < m → psi j = true) → phi m = false := by
        intro m hmn hlo hhi hψ
        cases hφ : phi m
        · rfl
        · have hf : untilLeafFound phi psi (t + a) (t + b) t n = true :=
            (untilLeafFound_eq_true_iff _ _ _ _ _ _).mpr ⟨m, hmn, hlo, hhi, hφ, hψ⟩
          rw [hnotf] at hf
          exact absurd hf (by decide)
      rcases hreason with hnotalive | hge
      · have hex : ∃ j, t ≤ j ∧ j ≤ n ∧ psi j = false := by
          by_contra hall
          push Not at hall
          have hal : untilLeafAliveNow psi t n = true := by
            rw [untilLeafAliveNow_eq_true_iff]
            intro j hge' hle'
            cases hψj : psi j
            · exact absurd hψj (hall j hge' hle')
            · rfl
          rw [hnotalive] at hal
          exact absurd hal (by decide)
        classical
        let j₀ := Nat.find hex
        have hj₀ : t ≤ j₀ ∧ j₀ ≤ n ∧ psi j₀ = false := Nat.find_spec hex
        by_cases hij : t + i ≤ j₀
        · left
          have hle : t + i ≤ n := by omega
          have hψprev : ∀ j, t ≤ j → j < t + i → psi j = true := by
            intro j hge' hlt'
            have hmin := Nat.find_min hex (show j < j₀ by omega)
            push Not at hmin
            cases hψj : psi j
            · exact absurd hψj (hmin hge' (by omega))
            · rfl
          simp [hle, hno_wit (t + i) hle (by omega) (by omega) hψprev]
        · right
          refine ⟨j₀ - t, by omega, ?_⟩
          have hsub : t + (j₀ - t) = j₀ := by omega
          rw [hsub]
          simp [hj₀.2.1, hj₀.2.2]
      · by_cases hψall : ∀ j, t ≤ j → j < t + i → psi j = true
        · left
          have hle : t + i ≤ n := by omega
          simp [hle, hno_wit (t + i) hle (by omega) (by omega) hψall]
        · right
          push Not at hψall
          obtain ⟨j, hge', hlt', hne⟩ := hψall
          refine ⟨j - t, by omega, ?_⟩
          have hsub : t + (j - t) = j := by omega
          rw [hsub]
          have hjle : j ≤ n := by omega
          cases hψj : psi j
          · simp [hjle]
          · exact absurd hψj hne
    · intro hdual
      have hnotf : untilLeafFound phi psi (t + a) (t + b) t n = false := by
        cases hf : untilLeafFound phi psi (t + a) (t + b) t n
        · rfl
        · obtain ⟨m, _, hlo, hhi, hφm, hψm⟩ := (untilLeafFound_eq_true_iff _ _ _ _ _ _).mp hf
          rcases hdual (m - t) (by omega) (by omega) with hφn | ⟨j, hjlt, hψn⟩
          · have hsub : t + (m - t) = m := by omega
            rw [hsub] at hφn
            by_cases hle : m ≤ n
            · simp [hle, hφm] at hφn
            · simp [hle] at hφn
          · by_cases hle : t + j ≤ n
            · have hψt := hψm (t + j) (by omega) (by omega)
              simp [hle, hψt] at hψn
            · simp [hle] at hψn
      refine ⟨hnotf, ?_⟩
      by_cases hge : t + b ≤ n
      · exact Or.inr hge
      · left
        rcases hdual b hab le_rfl with hφb | ⟨j, hjlt, hψj⟩
        · simp [hge] at hφb
        · by_cases hle : t + j ≤ n
          · simp only [hle, ↓reduceIte, VerdictPair.neg_ofBool] at hψj
            cases hal : untilLeafAliveNow psi t n
            · rfl
            · have htrue := (untilLeafAliveNow_eq_true_iff _ _ _).mp hal (t + j) (by omega) hle
              simp [htrue] at hψj
          · simp [hle] at hψj

/-- **Lemma 1 (`lem:leaf-correct`, atomic `bUntil` form)**: `untilLeaf` realizes the explicit
three-valued semantics of `p₁ U_{[a,b]} p₂` at every tick `n`. -/
theorem untilLeaf_correct_bUntil_atom {Atom : Type u} (s : ωSequence (Atom → Bool))
    (p₁ p₂ : Atom) (t a b n : ℕ) (hab : a ≤ b) :
    untilLeaf (fun k ↦ s k p₂) (fun k ↦ s k p₁) (t + a) (t + b) t n =
      explicitPair s t n (.bUntil a b (.atom p₁) (.atom p₂)) := by
  rw [untilLeaf_correct _ _ t a b n hab, explicitPair_bUntil]
  congr 1 <;> (funext k; by_cases hk : k ≤ n)
  · simp [hk]
  · simp [atomEnv_of_gt s p₁ (Nat.lt_of_not_ge hk), hk]
  · simp [hk]
  · simp [atomEnv_of_gt s p₂ (Nat.lt_of_not_ge hk), hk]

/-- **Lemma 1 (`lem:leaf-correct`, atomic `eventually` form)**: setting `psi = true` realizes
`◇_{[a,b]} p` at every tick `n` (Section 4.2, lines 605–607). -/
theorem untilLeaf_correct_eventually_atom {Atom : Type u} (s : ωSequence (Atom → Bool))
    (p : Atom) (t a b n : ℕ) (hab : a ≤ b) :
    untilLeaf (fun k ↦ s k p) (fun _ ↦ true) (t + a) (t + b) t n =
      explicitPair s t n (.eventually a b (.atom p)) := by
  rw [untilLeaf_correct _ _ t a b n hab, explicitPair_eventually]
  ext
  · rw [Bool.eq_iff_iff, untilPair_pos, untilPair_pos, untilPos_eq_true_iff, untilPos_eq_true_iff]
    constructor
    · rintro ⟨i, ha, hb, hφ, _⟩
      refine ⟨i, ha, hb, ?_, fun _ _ ↦ VerdictPair.pos_defTrue⟩
      by_cases hle : t + i ≤ n
      · simp only [hle, ↓reduceIte, VerdictPair.pos_ofBool] at hφ
        simp [atomEnv_of_le s p hle, hφ]
      · simp [hle] at hφ
    · rintro ⟨i, ha, hb, hφ, _⟩
      by_cases hle : t + i ≤ n
      · simp only [explicitPair_atom, atomEnv_of_le s p hle, VerdictPair.pos_ofBool] at hφ
        exact ⟨i, ha, hb, by simp [hle, hφ], fun j hj ↦ by simp [show t + j ≤ n by omega]⟩
      · have hgt : n < t + i := Nat.lt_of_not_ge hle
        simp [atomEnv_of_gt s p hgt] at hφ
  · rw [Bool.eq_iff_iff, untilPair_neg, untilPair_neg, untilNeg_eq_true_iff_kleeneDual,
      untilNeg_eq_true_iff_kleeneDual]
    constructor
    · intro hall i ha hb
      rcases hall i ha hb with hφ | ⟨j, _, hψ⟩
      · left
        by_cases hle : t + i ≤ n
        · simp only [hle, ↓reduceIte, VerdictPair.neg_ofBool] at hφ
          simp [atomEnv_of_le s p hle, hφ]
        · simp [hle] at hφ
      · by_cases hle : t + j ≤ n <;> simp [hle] at hψ
    · intro hall i ha hb
      rcases hall i ha hb with hφ | ⟨_, _, hψ⟩
      · left
        by_cases hle : t + i ≤ n
        · simp only [explicitPair_atom, atomEnv_of_le s p hle, VerdictPair.neg_ofBool] at hφ
          simp [hle, hφ]
        · have hgt : n < t + i := Nat.lt_of_not_ge hle
          simp [atomEnv_of_gt s p hgt] at hφ
      · simp at hψ

/-- **Lemma 1 (`lem:leaf-correct`, atomic `always` form)**: feeding `¬p` as `phi`, `true` as `psi`,
and swapping `(rp, rn)` realizes `□_{[a,b]} p` at every tick `n` (Section 4.2, lines 606–608). -/
theorem untilLeaf_correct_always_atom {Atom : Type u} (s : ωSequence (Atom → Bool))
    (p : Atom) (t a b n : ℕ) (hab : a ≤ b) :
    (untilLeaf (fun k ↦ !(s k p)) (fun _ ↦ true) (t + a) (t + b) t n).kNot =
      explicitPair s t n (.always a b (.atom p)) := by
  let sNeg : ωSequence (Atom → Bool) := ⟨fun k q ↦ !(s k q)⟩
  have hev := untilLeaf_correct_eventually_atom sNeg p t a b n hab
  rw [show (fun k ↦ !(s k p)) = (fun k ↦ sNeg k p) from rfl, hev, explicitPair_eventually,
    explicitPair_always]
  congr 2
  funext k
  by_cases hk : k ≤ n
  · simp [atomEnv_of_le _ p hk, sNeg]
  · have hgt : n < k := Nat.lt_of_not_ge hk
    simp [atomEnv_of_gt _ p hgt]

/-- **Lemma 1 (`lem:leaf-correct`, `top` eventually form)** for constant `⊤` postconditions. -/
theorem untilLeaf_correct_eventually_top {Atom : Type u} (s : ωSequence (Atom → Bool))
    (t a b n : ℕ) (hab : a ≤ b) (ht : t + a ≤ n) :
    untilLeaf (fun _ ↦ true) (fun _ ↦ true) (t + a) (t + b) t n =
      explicitPair s t n (.eventually a b .top) := by
  rw [untilLeaf_correct _ _ t a b n hab, explicitPair_eventually]
  have htop : (fun k ↦ explicitPair s k n .top) = (fun _ ↦ VerdictPair.defTrue) := by
    funext k
    exact explicitPair_top s k n
  rw [htop]
  ext
  · rw [Bool.eq_iff_iff, untilPair_pos, untilPair_pos, untilPos_eq_true_iff, untilPos_eq_true_iff]
    constructor
    · intro _
      exact ⟨a, le_rfl, hab, VerdictPair.pos_defTrue, fun _ _ ↦ VerdictPair.pos_defTrue⟩
    · intro _
      exact ⟨a, le_rfl, hab, by simp [ht], fun j hj ↦ by simp [show t + j ≤ n by omega]⟩
  · have hv₁ : (untilPair
        (fun k ↦ if k ≤ n then VerdictPair.ofBool true else VerdictPair.unknown)
        (fun k ↦ if k ≤ n then VerdictPair.ofBool true else VerdictPair.unknown) a b t).Valid :=
      untilPair_valid (fun k ↦ by split_ifs <;> simp) (fun k ↦ by split_ifs <;> simp) a b t
    have hv₂ : (untilPair (fun _ ↦ VerdictPair.defTrue)
        (fun _ ↦ VerdictPair.defTrue) a b t).Valid :=
      untilPair_valid (fun _ ↦ VerdictPair.valid_defTrue) (fun _ ↦ VerdictPair.valid_defTrue) a b t
    have hp₁ : (untilPair
        (fun k ↦ if k ≤ n then VerdictPair.ofBool true else VerdictPair.unknown)
        (fun k ↦ if k ≤ n then VerdictPair.ofBool true else VerdictPair.unknown) a b t).pos =
        true := by
      rw [untilPair_pos, untilPos_eq_true_iff]
      exact ⟨a, le_rfl, hab, by simp [ht], fun j hj ↦ by simp [show t + j ≤ n by omega]⟩
    have hp₂ : (untilPair (fun _ ↦ VerdictPair.defTrue)
        (fun _ ↦ VerdictPair.defTrue) a b t).pos = true := by
      rw [untilPair_pos, untilPos_eq_true_iff]
      exact ⟨a, le_rfl, hab, VerdictPair.pos_defTrue, fun _ _ ↦ VerdictPair.pos_defTrue⟩
    rw [VerdictPair.valid_iff, hp₁] at hv₁
    rw [VerdictPair.valid_iff, hp₂] at hv₂
    simp only [Bool.true_and] at hv₁ hv₂
    rw [hv₁, hv₂]

/-- Leaf monotonicity (Lemma 2 base case): `untilLeaf` is monotone in tick `n` under `InfoLE`. -/
theorem untilLeaf_mono (phi psi : ℕ → Bool) (t a b : ℕ) (hab : a ≤ b)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    Kleene.Value.InfoLE (untilLeaf phi psi (t + a) (t + b) t n₁).toKleene
      (untilLeaf phi psi (t + a) (t + b) t n₂).toKleene := by
  rw [untilLeaf_correct phi psi t a b n₁ hab, untilLeaf_correct phi psi t a b n₂ hab]
  refine untilPair_mono_infoLE
    (fun k ↦ by split_ifs <;> simp) (fun k ↦ by split_ifs <;> simp)
    (fun k ↦ by split_ifs <;> simp) (fun k ↦ by split_ifs <;> simp)
    (fun k ↦ ?_) (fun k ↦ ?_) a b t
  · by_cases hk : k ≤ n₁
    · simp [hk, le_trans hk hn, Kleene.Value.InfoLE.refl]
    · simp [hk]
  · by_cases hk : k ≤ n₁
    · simp [hk, le_trans hk hn, Kleene.Value.InfoLE.refl]
    · simp [hk]

/-- Leaf horizon convergence (Lemma 2 base case): once `t + b ≤ n`, `untilLeaf` is definitive
(`≠ .unknown`) and constant for all subsequent ticks. -/
theorem untilLeaf_ne_unknown_of_hi_le (phi psi : ℕ → Bool) (lo hi iStart n : ℕ)
    (h : hi ≤ n) :
    (untilLeaf phi psi lo hi iStart n).toKleene ≠ .unknown := by
  rw [ne_eq, VerdictPair.toKleene_eq_unknown_iff (untilLeaf_valid phi psi lo hi iStart n)]
  unfold untilLeaf
  simp [h]

end Papers.arxiv_2608_12693
