module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Lecroq, "Optimal-Hash Exact String
   Matching Algorithms", arXiv:2303.05799, https://arxiv.org/abs/2303.05799. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KMP.Search
public import Mathlib.Order.Fin.Basic
public import Papers.arxiv_2303_05799.Defs
public import Papers.arxiv_2303_05799.OptimalQ

/-!
# HASH-`q` Search, Perfect Hashing, Candidate Check Reduction, and OHASH1–OHASH3

This module formalizes the HASH-`q` searching algorithm, perfect hashing for `q = 1, 2` (and
general base-`σ` encoding), the candidate check reduction theorem, and the six algorithms
`HASH3`, `HASH5`, `HASH8`, `OHASH1`, `OHASH2`, and `OHASH3` from Sections 2 and 3.1 of
Thierry Lecroq, *Optimal-Hash Exact String Matching Algorithms* (`arXiv:2303.05799`,
`main.tex:125-164`, `main.tex:178-192`).

## Main definitions

- `Papers.arxiv_2303_05799.hashSearch`: executable HASH-`q` search backed by `buildShiftTable`
  and `postMatchShift` with full-window verification.
- `Papers.arxiv_2303_05799.perfectHash1`, `perfectHash2`, `perfectHashBase`: explicit injective
  perfect hash functions over `Fin σ` of table sizes `σ`, `σ * σ`, and `σ ^ q` (plus byte-alphabet
  specializations `bytePerfectHash1` of size `256` and `bytePerfectHash2` of size `65536`).
- `Papers.arxiv_2303_05799.perfectHashSearch`: executable perfect-hash search verifying only the
  length-`(m - q)` prefix `y[s .. s + m - q - 1] = x[0 .. m - q - 1]` when `shift[h(u)] = 0`.
- `Papers.arxiv_2303_05799.hash3`, `hash5`, `hash8`: fixed-`q` HASH family algorithms.
- `Papers.arxiv_2303_05799.ohash1`, `ohash2`, `ohash3`: optimal-hash algorithms dispatching by
  `findOptimalQ`.

## Main results

- `Papers.arxiv_2303_05799.mem_hashSearch_iff`, `hashSearch_eq_kmpMatches`: soundness,
  completeness, strict ascending order, and exact equality with `KMP.kmpMatches` for `q ≤ x.size`.
- `Papers.arxiv_2303_05799.perfectHash1_injOn`, `perfectHash2_injOn`, `perfectHashBase_injOn`:
  injectivity of the explicit perfect hashes on `q`-grams.
- `Papers.arxiv_2303_05799.isMatchAt_iff_prefix_eq_of_shiftValue_eq_zero`: the perfect-hashing
  candidate check reduction (`main.tex:160-164`), saving `q` character comparisons per candidate.
- `Papers.arxiv_2303_05799.mem_perfectHashSearch_iff`, `perfectHashSearch_eq_kmpMatches`:
  exactness of prefix-only candidate verification under injective `q`-gram hashing.
- `Papers.arxiv_2303_05799.mem_ohash1_iff`, `mem_ohash2_iff`, `mem_ohash3_iff` (and
  `ohash1_eq_kmpMatches`, `ohash2_eq_kmpMatches`, `ohash3_eq_kmpMatches`): totality and exactness
  of `OHASH1`, `OHASH2`, and `OHASH3` for **every** nonempty pattern `x` (`0 < x.size`), resolving
  the fixed-`q` minimum-length limitation of `HASH3`/`HASH5`/`HASH8` (`main.tex:106-114`).
-/

public section

namespace Papers.arxiv_2303_05799

open Cslib.Algorithms.Lean.KMP

universe u

/-! ## Strict-order equality helper -/

/-- Two strictly increasing lists of natural numbers with the same elements are identical. -/
private theorem eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ n, n ∈ l₁ ↔ n ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have := (hmem b).mpr (List.mem_cons_self ..)
      simp at this
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have := (hmem a).mp (List.mem_cons_self ..)
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
        have hb : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha with rfl | habs
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hbas
          · rfl
          · have h1 := h₂.1 a habs
            have h2 := h₁.1 b hbas
            omega
      subst hab
      congr 1
      apply ih h₁.2 h₂.2
      intro n
      have hne_as : a ∉ as := fun ha => Nat.lt_irrefl a (h₁.1 a ha)
      have hne_bs : a ∉ bs := fun ha => Nat.lt_irrefl a (h₂.1 a ha)
      constructor
      · intro hn
        have hneq : n ≠ a := fun heq => hne_as (heq ▸ hn)
        exact (List.mem_cons.mp ((hmem n).mp (List.mem_cons_of_mem a hn))).resolve_left hneq
      · intro hn
        have hneq : n ≠ a := fun heq => hne_bs (heq ▸ hn)
        exact (List.mem_cons.mp ((hmem n).mpr (List.mem_cons_of_mem a hn))).resolve_left hneq

/-! ## General HASH-`q` search algorithm -/

/-- Core scanning loop for HASH-`q` exact string matching (`main.tex:136-141`), advancing from
window start `s` using the precomputed shift table `tbl` and positive post-match shift `sh`. -/
private def hashSearchLoop {α : Type u} [DecidableEq α] {S : ℕ}
    (x : Array α) (q : ℕ) (h : List α → Fin S) (tbl : Array ℕ)
    (htbl : tbl.size = S) (sh : ℕ) (hsh : 0 < sh)
    (y : Array α) (s : ℕ) : List ℕ :=
  if hs : s + x.size ≤ y.size then
    if hd : tbl[(h (qGram y (s + (x.size - q)) q)).val]'(by
        rw [htbl]; exact (h (qGram y (s + (x.size - q)) q)).isLt) = 0 then
      if y.extract s (s + x.size) = x then
        s :: hashSearchLoop x q h tbl htbl sh hsh y (s + sh)
      else
        hashSearchLoop x q h tbl htbl sh hsh y (s + sh)
    else
      hashSearchLoop x q h tbl htbl sh hsh y
        (s + tbl[(h (qGram y (s + (x.size - q)) q)).val]'(by
          rw [htbl]; exact (h (qGram y (s + (x.size - q)) q)).isLt))
  else
    []
termination_by y.size + 1 - s
decreasing_by
  · omega
  · omega
  · have hpos : 0 < tbl[(h (qGram y (s + (x.size - q)) q)).val]'(by
        rw [htbl]; exact (h (qGram y (s + (x.size - q)) q)).isLt) :=
      Nat.pos_of_ne_zero hd
    omega

private theorem hashSearchLoop_spec {α : Type u} [DecidableEq α] {S : ℕ}
    {x y : Array α} {q : ℕ} (hq : q ≤ x.size) (h : List α → Fin S)
    (tbl : Array ℕ) (htbl : tbl.size = S)
    (htbl_eq : ∀ c : Fin S, tbl[c.val]'(htbl ▸ c.isLt) = shiftValue x q h c)
    (sh : ℕ) (hsh : 0 < sh) (hsh_eq : sh = postMatchShift x q h) (s : ℕ) :
    (∀ s', s' ∈ hashSearchLoop x q h tbl htbl sh hsh y s ↔ s ≤ s' ∧ IsMatchAt x y s') ∧
      (hashSearchLoop x q h tbl htbl sh hsh y s).Pairwise (· < ·) := by
  unfold hashSearchLoop
  by_cases hs : s + x.size ≤ y.size
  · simp only [hs, ↓reduceDIte]
    have hc_lt : (h (qGram y (s + (x.size - q)) q)).val < tbl.size := by
      rw [htbl]; exact (h (qGram y (s + (x.size - q)) q)).isLt
    by_cases hd : tbl[(h (qGram y (s + (x.size - q)) q)).val]'hc_lt = 0
    · simp only [hd, ↓reduceDIte]
      have ih := hashSearchLoop_spec (y := y) hq h tbl htbl htbl_eq sh hsh hsh_eq (s + sh)
      have hzero : shiftValue x q h (h (qGram y (s + (x.size - q)) q)) = 0 := by
        rw [← htbl_eq]; exact hd
      by_cases hmatch : y.extract s (s + x.size) = x
      · simp only [hmatch, ↓reduceIte]
        constructor
        · intro s'
          rw [List.mem_cons, ih.1]
          constructor
          · rintro (rfl | ⟨hle, hm⟩)
            · exact ⟨le_refl _, hs, hmatch⟩
            · exact ⟨by omega, hm⟩
          · rintro ⟨hle, hm⟩
            rcases Nat.eq_or_lt_of_le hle with rfl | hlt
            · exact Or.inl rfl
            · right
              refine ⟨?_, hm⟩
              by_contra hlt'
              push Not at hlt'
              exact postMatchShift_safe hq h hzero hlt (hsh_eq ▸ hlt') hm
        · rw [List.pairwise_cons]
          refine ⟨fun s' hs' => ?_, ih.2⟩
          have hle := ((ih.1 s').mp hs').1
          omega
      · simp only [hmatch, ↓reduceIte]
        refine ⟨fun s' => ?_, ih.2⟩
        rw [ih.1]
        constructor
        · rintro ⟨hle, hm⟩
          exact ⟨by omega, hm⟩
        · rintro ⟨hle, hm⟩
          rcases Nat.eq_or_lt_of_le hle with rfl | hlt
          · exact absurd hm.2 hmatch
          · refine ⟨?_, hm⟩
            by_contra hlt'
            push Not at hlt'
            exact postMatchShift_safe hq h hzero hlt (hsh_eq ▸ hlt') hm
    · simp only [hd, ↓reduceDIte]
      have hd_pos : 0 < tbl[(h (qGram y (s + (x.size - q)) q)).val]'hc_lt :=
        Nat.pos_of_ne_zero hd
      have ih := hashSearchLoop_spec (y := y) hq h tbl htbl htbl_eq sh hsh hsh_eq
        (s + tbl[(h (qGram y (s + (x.size - q)) q)).val]'hc_lt)
      have hd_eq : tbl[(h (qGram y (s + (x.size - q)) q)).val]'hc_lt =
          shiftValue x q h (h (qGram y (s + (x.size - q)) q)) :=
        htbl_eq (h (qGram y (s + (x.size - q)) q))
      refine ⟨fun s' => ?_, ih.2⟩
      rw [ih.1]
      constructor
      · rintro ⟨hle, hm⟩
        exact ⟨by omega, hm⟩
      · rintro ⟨hle, hm⟩
        refine ⟨?_, hm⟩
        by_contra hlt'
        push Not at hlt'
        exact shiftValue_safe hq h hle (hd_eq ▸ hlt') hm
  · simp only [hs, ↓reduceDIte]
    refine ⟨fun s' => ?_, List.Pairwise.nil⟩
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hle hm
    have := hm.1
    omega
termination_by y.size + 1 - s
decreasing_by
  · omega
  · omega

/-- Executable HASH-`q` exact string matching algorithm (`main.tex:125-141`): precomputes the
array-backed shift table `buildShiftTable x q h` and post-match shift `postMatchShift x q h`,
then scans `y` from left to right returning all match start positions in ascending order. -/
def hashSearch {α : Type u} [DecidableEq α] {S : ℕ}
    (x : Array α) (q : ℕ) (h : List α → Fin S) (y : Array α) : List ℕ :=
  hashSearchLoop x q h (buildShiftTable x q h) (size_buildShiftTable x q h)
    (postMatchShift x q h) (postMatchShift_pos x q h) y 0

/-- **Soundness and completeness of `hashSearch`**: for any `q ≤ x.size`, `hashSearch x q h y`
contains `s` iff `x` occurs in `y` at position `s`. -/
theorem mem_hashSearch_iff {α : Type u} [DecidableEq α] {S : ℕ}
    {x y : Array α} {q : ℕ} (hq : q ≤ x.size) (h : List α → Fin S) (s : ℕ) :
    s ∈ hashSearch x q h y ↔ IsMatchAt x y s := by
  have hspec := hashSearchLoop_spec (y := y) hq h (buildShiftTable x q h)
    (size_buildShiftTable x q h) (getElem_buildShiftTable x q h)
    (postMatchShift x q h) (postMatchShift_pos x q h) rfl 0
  simpa only [hashSearch, Nat.zero_le, true_and] using hspec.1 s

/-- `hashSearch` returns match positions in strictly increasing order. -/
theorem pairwise_lt_hashSearch {α : Type u} [DecidableEq α] {S : ℕ}
    {x y : Array α} {q : ℕ} (hq : q ≤ x.size) (h : List α → Fin S) :
    (hashSearch x q h y).Pairwise (· < ·) :=
  (hashSearchLoop_spec (y := y) hq h (buildShiftTable x q h)
    (size_buildShiftTable x q h) (getElem_buildShiftTable x q h)
    (postMatchShift x q h) (postMatchShift_pos x q h) rfl 0).2

/-- `hashSearch` returns duplicate-free match positions. -/
theorem nodup_hashSearch {α : Type u} [DecidableEq α] {S : ℕ}
    {x y : Array α} {q : ℕ} (hq : q ≤ x.size) (h : List α → Fin S) :
    (hashSearch x q h y).Nodup :=
  (pairwise_lt_hashSearch hq h).imp Nat.ne_of_lt

/-- `hashSearch` computes the exact same match list as `Cslib.Algorithms.Lean.KMP.kmpMatches`. -/
theorem hashSearch_eq_kmpMatches {α : Type u} [DecidableEq α] {S : ℕ}
    {x y : Array α} {q : ℕ} (hq : q ≤ x.size) (h : List α → Fin S) :
    hashSearch x q h y = kmpMatches x y :=
  eq_of_pairwise_lt_of_mem_iff (pairwise_lt_hashSearch hq h) (pairwise_lt_kmpMatches x y)
    fun s => (mem_hashSearch_iff hq h s).trans (mem_kmpMatches_iff x y s).symm

/-! ## Perfect hashing (`q = 1, 2`, general base-`σ`, and byte alphabet) -/

/-- Explicit perfect hash for `1`-grams over `Fin σ` (table size `σ`; `256` for byte alphabet,
`main.tex:151-152`). -/
def perfectHash1 {σ : ℕ} (hσ : 0 < σ) : List (Fin σ) → Fin σ
  | a :: _ => a
  | [] => ⟨0, hσ⟩

@[simp] theorem perfectHash1_cons {σ : ℕ} (hσ : 0 < σ) (a : Fin σ) (u : List (Fin σ)) :
    perfectHash1 hσ (a :: u) = a := by
  rfl

/-- Explicit perfect hash for `2`-grams over `Fin σ` (table size `σ * σ`; `65536` for byte
alphabet, `main.tex:152-153`). -/
def perfectHash2 {σ : ℕ} (hσ : 0 < σ) : List (Fin σ) → Fin (σ * σ)
  | a :: b :: _ =>
    ⟨a.val * σ + b.val, by
      have ha : a.val + 1 ≤ σ := a.isLt
      have hb : b.val < σ := b.isLt
      calc
        a.val * σ + b.val < a.val * σ + σ := Nat.add_lt_add_left hb _
        _ = (a.val + 1) * σ := by rw [Nat.succ_mul]
        _ ≤ σ * σ := Nat.mul_le_mul_right σ ha⟩
  | _ => ⟨0, Nat.mul_pos hσ hσ⟩

/-- General base-`σ` perfect hash for `q`-grams over `Fin σ` (table size `σ ^ q`, explaining why
direct perfect-hash tables grow exponentially for `q ≥ 3`, `main.tex:155-158`). -/
def perfectHashBase {σ : ℕ} (hσ : 0 < σ) : (q : ℕ) → List (Fin σ) → Fin (σ ^ q)
  | 0, _ => ⟨0, by simp⟩
  | q + 1, a :: u =>
    let rest := perfectHashBase hσ q u
    ⟨a.val * σ ^ q + rest.val, by
      have ha : a.val + 1 ≤ σ := a.isLt
      have hr : rest.val < σ ^ q := rest.isLt
      calc
        a.val * σ ^ q + rest.val < a.val * σ ^ q + σ ^ q := Nat.add_lt_add_left hr _
        _ = (a.val + 1) * σ ^ q := by rw [Nat.succ_mul]
        _ ≤ σ * σ ^ q := Nat.mul_le_mul_right (σ ^ q) ha
        _ = σ ^ (q + 1) := by rw [Nat.pow_succ, Nat.mul_comm]⟩
  | q + 1, [] => ⟨0, Nat.pow_pos hσ⟩

/-- `perfectHash1` is injective on `1`-grams. -/
theorem perfectHash1_injOn {σ : ℕ} (hσ : 0 < σ) :
    Set.InjOn (perfectHash1 hσ) {u : List (Fin σ) | u.length = 1} := by
  intro u hu v hv heq
  rcases u with _ | ⟨a, _ | _⟩ <;> simp at hu
  rcases v with _ | ⟨b, _ | _⟩ <;> simp at hv
  simp only [perfectHash1] at heq
  rw [heq]

/-- `perfectHash2` is injective on `2`-grams. -/
theorem perfectHash2_injOn {σ : ℕ} (hσ : 0 < σ) :
    Set.InjOn (perfectHash2 hσ) {u : List (Fin σ) | u.length = 2} := by
  intro u hu v hv heq
  rcases u with _ | ⟨a₁, _ | ⟨a₂, _ | _⟩⟩ <;> simp at hu
  rcases v with _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩ <;> simp at hv
  simp only [perfectHash2, Fin.mk.injEq] at heq
  have ha2 : a₂.val < σ := a₂.isLt
  have hb2 : b₂.val < σ := b₂.isLt
  have h1 : a₁.val = b₁.val := by
    have hdiv := congrArg (· / σ) heq
    rw [Nat.mul_comm a₁.val σ, Nat.mul_comm b₁.val σ,
      Nat.mul_add_div hσ, Nat.mul_add_div hσ,
      Nat.div_eq_of_lt ha2, Nat.div_eq_of_lt hb2, Nat.add_zero, Nat.add_zero] at hdiv
    exact hdiv
  have h2 : a₂.val = b₂.val := by
    have hmod := congrArg (· % σ) heq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at hmod
    exact hmod
  rw [Fin.ext h1, Fin.ext h2]

/-- `perfectHashBase` is injective on `q`-grams for every `q`. -/
theorem perfectHashBase_injOn {σ : ℕ} (hσ : 0 < σ) (q : ℕ) :
    Set.InjOn (perfectHashBase hσ q) {u : List (Fin σ) | u.length = q} := by
  induction q with
  | zero =>
    intro u hu v hv _
    exact (List.eq_nil_of_length_eq_zero hu).trans (List.eq_nil_of_length_eq_zero hv).symm
  | succ q ih =>
    intro u hu v hv heq
    rcases u with _ | ⟨a, u'⟩
    · simp at hu
    rcases v with _ | ⟨b, v'⟩
    · simp at hv
    have hu' : u'.length = q := by simpa using hu
    have hv' : v'.length = q := by simpa using hv
    simp only [perfectHashBase, Fin.mk.injEq] at heq
    have hpow : 0 < σ ^ q := Nat.pow_pos hσ
    have hru : (perfectHashBase hσ q u').val < σ ^ q := (perfectHashBase hσ q u').isLt
    have hrv : (perfectHashBase hσ q v').val < σ ^ q := (perfectHashBase hσ q v').isLt
    have hab : a.val = b.val := by
      have hdiv := congrArg (· / σ ^ q) heq
      rw [Nat.mul_comm a.val (σ ^ q), Nat.mul_comm b.val (σ ^ q),
        Nat.mul_add_div hpow, Nat.mul_add_div hpow,
        Nat.div_eq_of_lt hru, Nat.div_eq_of_lt hrv, Nat.add_zero, Nat.add_zero] at hdiv
      exact hdiv
    have hrem : (perfectHashBase hσ q u').val = (perfectHashBase hσ q v').val := by
      have hmod := congrArg (· % σ ^ q) heq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hru, Nat.mod_eq_of_lt hrv] at hmod
      exact hmod
    rw [Fin.ext hab, ih hu' hv' (Fin.ext hrem)]

/-- Concrete byte-alphabet perfect hash for `q = 1` with table size `256` (`main.tex:151-152`). -/
def bytePerfectHash1 : List UInt8 → Fin 256
  | a :: _ => a.toFin
  | [] => ⟨0, by omega⟩

/-- Concrete byte-alphabet perfect hash for `q = 2` with table size `65536` (`main.tex:152-153`). -/
def bytePerfectHash2 : List UInt8 → Fin 65536
  | a :: b :: _ => perfectHash2 (σ := 256) (by omega) [a.toFin, b.toFin]
  | _ => ⟨0, by omega⟩

/-- `bytePerfectHash1` is injective on `1`-grams of bytes. -/
theorem bytePerfectHash1_injOn :
    Set.InjOn bytePerfectHash1 {u : List UInt8 | u.length = 1} := by
  intro u hu v hv heq
  rcases u with _ | ⟨a, _ | _⟩ <;> simp at hu
  rcases v with _ | ⟨b, _ | _⟩ <;> simp at hv
  simp only [bytePerfectHash1] at heq
  exact congrArg (fun x => [x]) (UInt8.toFin_inj.mp heq)

/-- `bytePerfectHash2` is injective on `2`-grams of bytes. -/
theorem bytePerfectHash2_injOn :
    Set.InjOn bytePerfectHash2 {u : List UInt8 | u.length = 2} := by
  intro u hu v hv heq
  rcases u with _ | ⟨a₁, _ | ⟨a₂, _ | _⟩⟩ <;> simp at hu
  rcases v with _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩ <;> simp at hv
  simp only [bytePerfectHash2] at heq
  have hfin := perfectHash2_injOn (σ := 256) (by omega)
    (show ([a₁.toFin, a₂.toFin] : List (Fin 256)).length = 2 by rfl)
    (show ([b₁.toFin, b₂.toFin] : List (Fin 256)).length = 2 by rfl) heq
  simp only [List.cons.injEq, and_true] at hfin
  rw [UInt8.toFin_inj.mp hfin.1, UInt8.toFin_inj.mp hfin.2]

/-! ## Candidate check reduction and `perfectHashSearch` (`main.tex:160-164`) -/

/-- Under injective (perfect) `q`-gram hashing, `shiftValue x q h (h (qGram y j q)) = 0` certifies
exact equality of the `q`-gram `y[j .. j + q - 1]` with the pattern suffix `x[m - q .. m - 1]`
(`main.tex:160-162`). -/
theorem qGram_eq_of_shiftValue_eq_zero_of_injOn {α : Type u} {β : Type*} [DecidableEq β]
    {x y : Array α} {q j : ℕ} {h : List α → β}
    (hq : q ≤ x.size) (hj : j + q ≤ y.size)
    (hinj : Set.InjOn h {u : List α | u.length = q})
    (hzero : shiftValue x q h (h (qGram y j q)) = 0) :
    qGram y j q = qGram x (x.size - q) q := by
  have heq : h (qGram y j q) = h (qGram x (x.size - q) q) :=
    (shiftValue_eq_zero_iff hq h _).mp hzero
  exact hinj (length_qGram hj) (length_qGram (by omega)) heq

/-- **Perfect-hashing candidate check reduction theorem** (`main.tex:160-164`): when `h` is
injective on `q`-grams and `shift[h(y[j .. j + q - 1])] = 0` (with `m - q ≤ j` and `j + q ≤ n`),
checking the full pattern occurrence `y[j + q - m .. j + q - 1] = x` is equivalent to checking
only the `(m - q)`-character prefix `y[j + q - m .. j - 1] = x[0 .. m - q - 1]`. -/
theorem isMatchAt_iff_prefix_eq_of_shiftValue_eq_zero {α : Type u} {β : Type*} [DecidableEq β]
    {x y : Array α} {q j : ℕ} {h : List α → β}
    (hq : q ≤ x.size) (hj_lo : x.size - q ≤ j) (hj_hi : j + q ≤ y.size)
    (hinj : Set.InjOn h {u : List α | u.length = q})
    (hzero : shiftValue x q h (h (qGram y j q)) = 0) :
    IsMatchAt x y (j + q - x.size) ↔
      y.extract (j + q - x.size) j = x.extract 0 (x.size - q) := by
  have hs_add : j + q - x.size + (x.size - q) = j := by omega
  have hbound : j + q - x.size + x.size ≤ y.size := by omega
  rw [isMatchAt_iff_prefix_and_suffix_qGram hq hbound, hs_add]
  have hsuf := qGram_eq_of_shiftValue_eq_zero_of_injOn hq hj_hi hinj hzero
  simp only [hsuf, and_true]

/-- Prefix-only candidate verification loop for perfect hashing (`main.tex:160-164`): when
`shift[h(u)] = 0`, verifies only the `(m - q)`-character prefix `y.extract s (s + (m - q))` against
`x.extract 0 (m - q)`, avoiding `q` character comparisons per candidate window. -/
private def perfectHashSearchLoop {α : Type u} [DecidableEq α] {S : ℕ}
    (x : Array α) (q : ℕ) (h : List α → Fin S) (tbl : Array ℕ)
    (htbl : tbl.size = S) (sh : ℕ) (hsh : 0 < sh)
    (xPrefix : Array α) (y : Array α) (s : ℕ) : List ℕ :=
  if hs : s + x.size ≤ y.size then
    if hd : tbl[(h (qGram y (s + (x.size - q)) q)).val]'(by
        rw [htbl]; exact (h (qGram y (s + (x.size - q)) q)).isLt) = 0 then
      if y.extract s (s + (x.size - q)) = xPrefix then
        s :: perfectHashSearchLoop x q h tbl htbl sh hsh xPrefix y (s + sh)
      else
        perfectHashSearchLoop x q h tbl htbl sh hsh xPrefix y (s + sh)
    else
      perfectHashSearchLoop x q h tbl htbl sh hsh xPrefix y
        (s + tbl[(h (qGram y (s + (x.size - q)) q)).val]'(by
          rw [htbl]; exact (h (qGram y (s + (x.size - q)) q)).isLt))
  else
    []
termination_by y.size + 1 - s
decreasing_by
  · omega
  · omega
  · have hpos : 0 < tbl[(h (qGram y (s + (x.size - q)) q)).val]'(by
        rw [htbl]; exact (h (qGram y (s + (x.size - q)) q)).isLt) :=
      Nat.pos_of_ne_zero hd
    omega

private theorem perfectHashSearchLoop_eq_hashSearchLoop {α : Type u} [DecidableEq α] {S : ℕ}
    {x y : Array α} {q : ℕ} (hq : q ≤ x.size) (h : List α → Fin S)
    (hinj : Set.InjOn h {u : List α | u.length = q})
    (tbl : Array ℕ) (htbl : tbl.size = S)
    (htbl_eq : ∀ c : Fin S, tbl[c.val]'(htbl ▸ c.isLt) = shiftValue x q h c)
    (sh : ℕ) (hsh : 0 < sh) (s : ℕ) :
    perfectHashSearchLoop x q h tbl htbl sh hsh (x.extract 0 (x.size - q)) y s =
      hashSearchLoop x q h tbl htbl sh hsh y s := by
  unfold perfectHashSearchLoop hashSearchLoop
  by_cases hs : s + x.size ≤ y.size
  · simp only [hs, ↓reduceDIte]
    have hc_lt : (h (qGram y (s + (x.size - q)) q)).val < tbl.size := by
      rw [htbl]; exact (h (qGram y (s + (x.size - q)) q)).isLt
    by_cases hd : tbl[(h (qGram y (s + (x.size - q)) q)).val]'hc_lt = 0
    · simp only [hd, ↓reduceDIte]
      have ih := perfectHashSearchLoop_eq_hashSearchLoop (y := y) hq h hinj tbl htbl htbl_eq
        sh hsh (s + sh)
      have hzero : shiftValue x q h (h (qGram y (s + (x.size - q)) q)) = 0 := by
        rw [← htbl_eq]; exact hd
      have hred := isMatchAt_iff_prefix_eq_of_shiftValue_eq_zero (j := s + (x.size - q))
        hq (by omega) (by omega) hinj hzero
      have hs_eq : s + (x.size - q) + q - x.size = s := by omega
      rw [hs_eq] at hred
      have hiff : y.extract s (s + (x.size - q)) = x.extract 0 (x.size - q) ↔
          y.extract s (s + x.size) = x := by
        rw [← hred]
        exact ⟨fun hm => hm.2, fun heq => ⟨hs, heq⟩⟩
      rw [ih]
      by_cases hp : y.extract s (s + (x.size - q)) = x.extract 0 (x.size - q)
      · simp only [hp, hiff.mp hp, ↓reduceIte]
      · have hnp : ¬ y.extract s (s + x.size) = x := fun h' => hp (hiff.mpr h')
        simp only [hp, hnp, ↓reduceIte]
    · simp only [hd, ↓reduceDIte]
      have hpos : 0 < tbl[(h (qGram y (s + (x.size - q)) q)).val]'hc_lt :=
        Nat.pos_of_ne_zero hd
      exact perfectHashSearchLoop_eq_hashSearchLoop (y := y) hq h hinj tbl htbl htbl_eq
        sh hsh (s + tbl[(h (qGram y (s + (x.size - q)) q)).val]'hc_lt)
  · simp only [hs, ↓reduceDIte]
termination_by y.size + 1 - s
decreasing_by
  · omega
  · omega

/-- Executable perfect-hash string matching algorithm (`main.tex:151-164`): uses the reduced
`(m - q)`-character prefix check whenever `shift[h(u)] = 0`. -/
def perfectHashSearch {α : Type u} [DecidableEq α] {S : ℕ}
    (x : Array α) (q : ℕ) (h : List α → Fin S) (y : Array α) : List ℕ :=
  perfectHashSearchLoop x q h (buildShiftTable x q h) (size_buildShiftTable x q h)
    (postMatchShift x q h) (postMatchShift_pos x q h) (x.extract 0 (x.size - q)) y 0

/-- Under injective `q`-gram hashing, `perfectHashSearch` produces the exact same output list as
`hashSearch` while performing only `(m - q)`-character prefix verifications. -/
theorem perfectHashSearch_eq_hashSearch {α : Type u} [DecidableEq α] {S : ℕ}
    {x y : Array α} {q : ℕ} (hq : q ≤ x.size) (h : List α → Fin S)
    (hinj : Set.InjOn h {u : List α | u.length = q}) :
    perfectHashSearch x q h y = hashSearch x q h y :=
  perfectHashSearchLoop_eq_hashSearchLoop hq h hinj (buildShiftTable x q h)
    (size_buildShiftTable x q h) (getElem_buildShiftTable x q h)
    (postMatchShift x q h) (postMatchShift_pos x q h) 0

/-- Soundness and completeness of `perfectHashSearch`. -/
theorem mem_perfectHashSearch_iff {α : Type u} [DecidableEq α] {S : ℕ}
    {x y : Array α} {q : ℕ} (hq : q ≤ x.size) (h : List α → Fin S)
    (hinj : Set.InjOn h {u : List α | u.length = q}) (s : ℕ) :
    s ∈ perfectHashSearch x q h y ↔ IsMatchAt x y s := by
  rw [perfectHashSearch_eq_hashSearch hq h hinj, mem_hashSearch_iff hq h s]

/-- `perfectHashSearch` agrees identically with `KMP.kmpMatches`. -/
theorem perfectHashSearch_eq_kmpMatches {α : Type u} [DecidableEq α] {S : ℕ}
    {x y : Array α} {q : ℕ} (hq : q ≤ x.size) (h : List α → Fin S)
    (hinj : Set.InjOn h {u : List α | u.length = q}) :
    perfectHashSearch x q h y = kmpMatches x y := by
  rw [perfectHashSearch_eq_hashSearch hq h hinj, hashSearch_eq_kmpMatches hq h]

/-- Each candidate verification in `perfectHashSearch` inspects an array slice of length
`x.size - q`, strictly `q` fewer character comparisons than the full-pattern slice of length
`x.size` checked by non-perfect `hashSearch` (`main.tex:112-114`, `main.tex:160-164`). -/
theorem perfectHash_candidate_slice_size {α : Type u} (x : Array α) {q : ℕ}
    (hq0 : 0 < q) (hq : q ≤ x.size) :
    (x.extract 0 (x.size - q)).size = x.size - q ∧
      (x.extract 0 (x.size - q)).size + q = x.size ∧
      (x.extract 0 (x.size - q)).size < x.size := by
  have hsz : (x.extract 0 (x.size - q)).size = x.size - q := by
    simp only [Array.size_extract]
    omega
  omega

/-! ## The six algorithms: `HASH3`, `HASH5`, `HASH8`, `OHASH1`, `OHASH2`, `OHASH3` -/

/-- `HASH3` (`main.tex:181`): fixed `q = 3` HASH-family exact string matching (valid for
`3 ≤ x.size`). -/
def hash3 {α : Type u} [DecidableEq α] {S : ℕ}
    (x : Array α) (h3 : List α → Fin S) (y : Array α) : List ℕ :=
  hashSearch x 3 h3 y

/-- `HASH5` (`main.tex:183`): fixed `q = 5` HASH-family exact string matching (valid for
`5 ≤ x.size`). -/
def hash5 {α : Type u} [DecidableEq α] {S : ℕ}
    (x : Array α) (h5 : List α → Fin S) (y : Array α) : List ℕ :=
  hashSearch x 5 h5 y

/-- `HASH8` (`main.tex:185`): fixed `q = 8` HASH-family exact string matching (valid for
`8 ≤ x.size`). -/
def hash8 {α : Type u} [DecidableEq α] {S : ℕ}
    (x : Array α) (h8 : List α → Fin S) (y : Array α) : List ℕ :=
  hashSearch x 8 h8 y

theorem mem_hash3_iff {α : Type u} [DecidableEq α] {S : ℕ}
    {x y : Array α} (hx : 3 ≤ x.size) (h3 : List α → Fin S) (s : ℕ) :
    s ∈ hash3 x h3 y ↔ IsMatchAt x y s :=
  mem_hashSearch_iff hx h3 s

theorem mem_hash5_iff {α : Type u} [DecidableEq α] {S : ℕ}
    {x y : Array α} (hx : 5 ≤ x.size) (h5 : List α → Fin S) (s : ℕ) :
    s ∈ hash5 x h5 y ↔ IsMatchAt x y s :=
  mem_hashSearch_iff hx h5 s

theorem mem_hash8_iff {α : Type u} [DecidableEq α] {S : ℕ}
    {x y : Array α} (hx : 8 ≤ x.size) (h8 : List α → Fin S) (s : ℕ) :
    s ∈ hash8 x h8 y ↔ IsMatchAt x y s :=
  mem_hashSearch_iff hx h8 s

/-- Unified `ℕ`-valued hash family for `OHASH1`: uses `perfectHash1` at `q = 1` and the supplied
collision-permitting family `hColl q` at `q ≥ 2` (`main.tex:187`). -/
def ohash1HashVal {σ : ℕ} (hσ : 0 < σ) {S : ℕ → ℕ}
    (hColl : (q : ℕ) → List (Fin σ) → Fin (S q)) (q : ℕ) (u : List (Fin σ)) : ℕ :=
  if q = 1 then (perfectHash1 hσ u).val else (hColl q u).val

/-- Unified `ℕ`-valued hash family for `OHASH2` and `OHASH3`: uses `perfectHash1` at `q = 1`,
`perfectHash2` at `q = 2`, and `hColl q` at `q ≥ 3` (`main.tex:189-191`). -/
def ohash2HashVal {σ : ℕ} (hσ : 0 < σ) {S : ℕ → ℕ}
    (hColl : (q : ℕ) → List (Fin σ) → Fin (S q)) (q : ℕ) (u : List (Fin σ)) : ℕ :=
  if q = 1 then (perfectHash1 hσ u).val
  else if q = 2 then (perfectHash2 hσ u).val
  else (hColl q u).val

/-- `OHASH1` (`main.tex:187`): computes `q* = findOptimalQ x (ohash1HashVal hσ hColl)`, then
dispatches to perfect hashing (`q = 1`, table size `σ`), collision-permitting optimal-`q`
hashing (`2 ≤ q* ≤ 10`), or `HASH8` (`q* > 10`). -/
def ohash1 {σ : ℕ} (hσ : 0 < σ) {S : ℕ → ℕ}
    (x : Array (Fin σ)) (hColl : (q : ℕ) → List (Fin σ) → Fin (S q))
    (y : Array (Fin σ)) : List ℕ :=
  let q := findOptimalQ x.toList (ohash1HashVal hσ hColl)
  if q = 1 then
    perfectHashSearch x 1 (perfectHash1 hσ) y
  else if q ≤ 10 then
    hashSearch x q (hColl q) y
  else
    hash8 x (hColl 8) y

/-- `OHASH2` (`main.tex:189`): computes `q* = findOptimalQ x (ohash2HashVal hσ hColl)`, then
dispatches to perfect hashing (`q = 1` of size `σ` or `q = 2` of size `σ * σ`),
collision-permitting optimal-`q` hashing (`3 ≤ q* ≤ 10`), or `HASH8` (`q* > 10`). -/
def ohash2 {σ : ℕ} (hσ : 0 < σ) {S : ℕ → ℕ}
    (x : Array (Fin σ)) (hColl : (q : ℕ) → List (Fin σ) → Fin (S q))
    (y : Array (Fin σ)) : List ℕ :=
  let q := findOptimalQ x.toList (ohash2HashVal hσ hColl)
  if q = 1 then
    perfectHashSearch x 1 (perfectHash1 hσ) y
  else if q = 2 then
    perfectHashSearch x 2 (perfectHash2 hσ) y
  else if q ≤ 10 then
    hashSearch x q (hColl q) y
  else
    hash8 x (hColl 8) y

/-- `OHASH3` (`main.tex:191`): computes `q* = findOptimalQ x (ohash2HashVal hσ hColl)`, then
dispatches to perfect hashing (`q = 1` or `q = 2`), `HASH3` (`3 ≤ q* ≤ 10`), or `HASH8`
(`q* > 10`). -/
def ohash3 {σ : ℕ} (hσ : 0 < σ) {S : ℕ → ℕ}
    (x : Array (Fin σ)) (hColl : (q : ℕ) → List (Fin σ) → Fin (S q))
    (y : Array (Fin σ)) : List ℕ :=
  let q := findOptimalQ x.toList (ohash2HashVal hσ hColl)
  if q = 1 then
    perfectHashSearch x 1 (perfectHash1 hσ) y
  else if q = 2 then
    perfectHashSearch x 2 (perfectHash2 hσ) y
  else if q ≤ 10 then
    hash3 x (hColl 3) y
  else
    hash8 x (hColl 8) y

/-- **Exactness and arbitrary-length totality of `OHASH1`** (`main.tex:111-114`, `main.tex:187`):
for **every** nonempty pattern `x` of any length `m ≥ 1`, `ohash1` equals `KMP.kmpMatches`. -/
theorem ohash1_eq_kmpMatches {σ : ℕ} (hσ : 0 < σ) {S : ℕ → ℕ}
    {x y : Array (Fin σ)} (hx : 0 < x.size)
    (hColl : (q : ℕ) → List (Fin σ) → Fin (S q)) :
    ohash1 hσ x hColl y = kmpMatches x y := by
  have hx' : 0 < x.toList.length := by simpa only [Array.length_toList] using hx
  have hle : findOptimalQ x.toList (ohash1HashVal hσ hColl) ≤ x.size := by
    simpa only [Array.length_toList] using findOptimalQ_le_length hx' (ohash1HashVal hσ hColl)
  unfold ohash1
  dsimp only
  split_ifs with h1 h10
  · exact perfectHashSearch_eq_kmpMatches hx (perfectHash1 hσ) (perfectHash1_injOn hσ)
  · exact hashSearch_eq_kmpMatches hle (hColl _)
  · exact hashSearch_eq_kmpMatches (by omega) (hColl 8)

/-- **Exactness and arbitrary-length totality of `OHASH2`** (`main.tex:111-114`, `main.tex:189`):
for **every** nonempty pattern `x` of any length `m ≥ 1`, `ohash2` equals `KMP.kmpMatches`. -/
theorem ohash2_eq_kmpMatches {σ : ℕ} (hσ : 0 < σ) {S : ℕ → ℕ}
    {x y : Array (Fin σ)} (hx : 0 < x.size)
    (hColl : (q : ℕ) → List (Fin σ) → Fin (S q)) :
    ohash2 hσ x hColl y = kmpMatches x y := by
  have hx' : 0 < x.toList.length := by simpa only [Array.length_toList] using hx
  have hle : findOptimalQ x.toList (ohash2HashVal hσ hColl) ≤ x.size := by
    simpa only [Array.length_toList] using findOptimalQ_le_length hx' (ohash2HashVal hσ hColl)
  unfold ohash2
  dsimp only
  split_ifs with h1 h2 h10
  · exact perfectHashSearch_eq_kmpMatches hx (perfectHash1 hσ) (perfectHash1_injOn hσ)
  · exact perfectHashSearch_eq_kmpMatches (by omega) (perfectHash2 hσ) (perfectHash2_injOn hσ)
  · exact hashSearch_eq_kmpMatches hle (hColl _)
  · exact hashSearch_eq_kmpMatches (by omega) (hColl 8)

/-- **Exactness and arbitrary-length totality of `OHASH3`** (`main.tex:111-114`, `main.tex:191`):
for **every** nonempty pattern `x` of any length `m ≥ 1`, `ohash3` equals `KMP.kmpMatches`. -/
theorem ohash3_eq_kmpMatches {σ : ℕ} (hσ : 0 < σ) {S : ℕ → ℕ}
    {x y : Array (Fin σ)} (hx : 0 < x.size)
    (hColl : (q : ℕ) → List (Fin σ) → Fin (S q)) :
    ohash3 hσ x hColl y = kmpMatches x y := by
  have hx' : 0 < x.toList.length := by simpa only [Array.length_toList] using hx
  have hpos : 0 < findOptimalQ x.toList (ohash2HashVal hσ hColl) :=
    findOptimalQ_pos hx' (ohash2HashVal hσ hColl)
  have hle : findOptimalQ x.toList (ohash2HashVal hσ hColl) ≤ x.size := by
    simpa only [Array.length_toList] using findOptimalQ_le_length hx' (ohash2HashVal hσ hColl)
  unfold ohash3
  dsimp only
  split_ifs with h1 h2 h10
  · exact perfectHashSearch_eq_kmpMatches hx (perfectHash1 hσ) (perfectHash1_injOn hσ)
  · exact perfectHashSearch_eq_kmpMatches (by omega) (perfectHash2 hσ) (perfectHash2_injOn hσ)
  · exact hashSearch_eq_kmpMatches (by omega) (hColl 3)
  · exact hashSearch_eq_kmpMatches (by omega) (hColl 8)

/-- Soundness and completeness of `OHASH1` for every nonempty pattern `x`. -/
theorem mem_ohash1_iff {σ : ℕ} (hσ : 0 < σ) {S : ℕ → ℕ}
    {x y : Array (Fin σ)} (hx : 0 < x.size)
    (hColl : (q : ℕ) → List (Fin σ) → Fin (S q)) (s : ℕ) :
    s ∈ ohash1 hσ x hColl y ↔ IsMatchAt x y s := by
  rw [ohash1_eq_kmpMatches hσ hx hColl, mem_kmpMatches_iff]

/-- Soundness and completeness of `OHASH2` for every nonempty pattern `x`. -/
theorem mem_ohash2_iff {σ : ℕ} (hσ : 0 < σ) {S : ℕ → ℕ}
    {x y : Array (Fin σ)} (hx : 0 < x.size)
    (hColl : (q : ℕ) → List (Fin σ) → Fin (S q)) (s : ℕ) :
    s ∈ ohash2 hσ x hColl y ↔ IsMatchAt x y s := by
  rw [ohash2_eq_kmpMatches hσ hx hColl, mem_kmpMatches_iff]

/-- Soundness and completeness of `OHASH3` for every nonempty pattern `x`. -/
theorem mem_ohash3_iff {σ : ℕ} (hσ : 0 < σ) {S : ℕ → ℕ}
    {x y : Array (Fin σ)} (hx : 0 < x.size)
    (hColl : (q : ℕ) → List (Fin σ) → Fin (S q)) (s : ℕ) :
    s ∈ ohash3 hσ x hColl y ↔ IsMatchAt x y s := by
  rw [ohash3_eq_kmpMatches hσ hx hColl, mem_kmpMatches_iff]

/-- `OHASH1` selects `q* = 1` (perfect hashing with table size `σ`) iff all characters of `x` are
distinct (`maxLcp x.toList = 0`). -/
theorem ohash1_optimalQ_eq_one_iff {σ : ℕ} (hσ : 0 < σ) {S : ℕ → ℕ}
    {x : Array (Fin σ)} (hx : 0 < x.size)
    (hColl : (q : ℕ) → List (Fin σ) → Fin (S q)) :
    findOptimalQ x.toList (ohash1HashVal hσ hColl) = 1 ↔ maxLcp x.toList = 0 := by
  have hx' : 0 < x.toList.length := by simpa only [Array.length_toList] using hx
  constructor
  · intro h1
    have hlb := (findOptimalQ_spec hx' (ohash1HashVal hσ hColl)).1.1
    rw [h1, qLowerBound_eq] at hlb
    omega
  · intro h0
    have hlb : qLowerBound x.toList = 1 := by rw [qLowerBound_eq]; omega
    have hinj : Set.InjOn (ohash1HashVal hσ hColl (qLowerBound x.toList))
        {u : List (Fin σ) | u.length = qLowerBound x.toList} := by
      rw [hlb]
      intro u hu v hv heq
      simp only [ohash1HashVal, ↓reduceIte] at heq
      exact perfectHash1_injOn hσ hu hv (Fin.ext heq)
    rw [findOptimalQ_eq_qLowerBound_of_injOn hx' (ohash1HashVal hσ hColl) hinj, hlb]

/-- `OHASH2` and `OHASH3` select `q* = 1` iff `maxLcp x.toList = 0`. -/
theorem ohash2_optimalQ_eq_one_iff {σ : ℕ} (hσ : 0 < σ) {S : ℕ → ℕ}
    {x : Array (Fin σ)} (hx : 0 < x.size)
    (hColl : (q : ℕ) → List (Fin σ) → Fin (S q)) :
    findOptimalQ x.toList (ohash2HashVal hσ hColl) = 1 ↔ maxLcp x.toList = 0 := by
  have hx' : 0 < x.toList.length := by simpa only [Array.length_toList] using hx
  constructor
  · intro h1
    have hlb := (findOptimalQ_spec hx' (ohash2HashVal hσ hColl)).1.1
    rw [h1, qLowerBound_eq] at hlb
    omega
  · intro h0
    have hlb : qLowerBound x.toList = 1 := by rw [qLowerBound_eq]; omega
    have hinj : Set.InjOn (ohash2HashVal hσ hColl (qLowerBound x.toList))
        {u : List (Fin σ) | u.length = qLowerBound x.toList} := by
      rw [hlb]
      intro u hu v hv heq
      simp only [ohash2HashVal, ↓reduceIte] at heq
      exact perfectHash1_injOn hσ hu hv (Fin.ext heq)
    rw [findOptimalQ_eq_qLowerBound_of_injOn hx' (ohash2HashVal hσ hColl) hinj, hlb]

/-- `OHASH2` and `OHASH3` select `q* = 2` (perfect hashing with table size `σ * σ`) iff
`maxLcp x.toList = 1` (there is a repeated character, but all `2`-grams are distinct). -/
theorem ohash2_optimalQ_eq_two_iff {σ : ℕ} (hσ : 0 < σ) {S : ℕ → ℕ}
    {x : Array (Fin σ)} (hx : 0 < x.size)
    (hColl : (q : ℕ) → List (Fin σ) → Fin (S q)) :
    findOptimalQ x.toList (ohash2HashVal hσ hColl) = 2 ↔ maxLcp x.toList = 1 := by
  have hx' : 0 < x.toList.length := by simpa only [Array.length_toList] using hx
  constructor
  · intro h2
    have hlb := (findOptimalQ_spec hx' (ohash2HashVal hσ hColl)).1.1
    have hne0 : maxLcp x.toList ≠ 0 := by
      intro h0
      have h1 := (ohash2_optimalQ_eq_one_iff hσ hx hColl).mpr h0
      omega
    rw [h2, qLowerBound_eq] at hlb
    omega
  · intro h1
    have hlb : qLowerBound x.toList = 2 := by rw [qLowerBound_eq]; omega
    have hinj : Set.InjOn (ohash2HashVal hσ hColl (qLowerBound x.toList))
        {u : List (Fin σ) | u.length = qLowerBound x.toList} := by
      rw [hlb]
      intro u hu v hv heq
      simp only [ohash2HashVal, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at heq
      exact perfectHash2_injOn hσ hu hv (Fin.ext heq)
    rw [findOptimalQ_eq_qLowerBound_of_injOn hx' (ohash2HashVal hσ hColl) hinj, hlb]

end Papers.arxiv_2303_05799
