module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_09072.FinAutomata

import Papers.arxiv_1910_09072.BuchiMuller

/-!
# Computable Preimage NBA and Bounded Model Checking (Corollary 1)

This module constructs a completely computable `preimageNBA (T : FinNBT a b) (B : FinNBA b) :
FinNBA a` recognizing the exact relational preimage `relPreimage T.rel B.lang` without invoking
Safra determinization or classical choice. By iterating `preimageNBA` along `relPow T.rel j` and
intersecting with `Init`, we obtain an executable decision procedure for bounded regular model
checking (**Corollary 1**, `main.tex:986-988`).

## Main definitions
- `Papers.arxiv_1910_09072.relPreimage`: relational preimage `{ w | ∃ w' ∈ L, (w, w') ∈ R }`.
- `Papers.arxiv_1910_09072.WordSum`, `wordSumNil`, `wordSumChar`, `wordSumComp`: transition-matrix
  summaries recording reachability and accepting-state visits along finite segments of `B`.
- `Papers.arxiv_1910_09072.preimageNBA`, `preimageNBAIter`: computable preimage and `k`-step
  iterated preimage NBAs.
- `Papers.arxiv_1910_09072.BoundedUnsafeNBA`, `BoundedUnsafeDMA`: bounded regular model checking
  unsafety predicates (`∃ j ≤ k, (relImage (relPow T.rel j) Init.lang ∩ Bad.lang).Nonempty`).
- `Papers.arxiv_1910_09072.boundedUnsafeNBABool`, `boundedUnsafeDMABool`: executable Boolean
  decision procedures for bounded regular model checking.

## Main results
- `Papers.arxiv_1910_09072.preimageNBA_lang`: `(preimageNBA T B).lang = relPreimage T.rel B.lang`.
- `Papers.arxiv_1910_09072.preimageNBAIter_lang`:
  `(preimageNBAIter T B k).lang = relPreimage (relPow T.rel k) B.lang`.
- `Papers.arxiv_1910_09072.boundedUnsafeNBABool_iff`, `decidableBoundedUnsafeNBA`,
  `decidableBoundedUnsafeDMA`: **Corollary 1** (`main.tex:986-988`) — bounded model checking with
  regular relations is decidable.
-/

namespace Papers.arxiv_1910_09072

open Cslib Filter

public section

/-- Relational preimage of an ω-language `L` under an ω-string relation `R`. -/
@[expose] def relPreimage {A B : Type*} (R : Set (ωSequence A × ωSequence B))
    (L : Set (ωSequence B)) : Set (ωSequence A) :=
  { w | ∃ w' ∈ L, (w, w') ∈ R }

theorem relPreimage_relId {A : Type*} (L : Set (ωSequence A)) :
    relPreimage (relId A) L = L := by
  ext w; simp [relPreimage]

theorem relPreimage_relComp {A B C : Type*}
    (R₂ : Set (ωSequence B × ωSequence C)) (R₁ : Set (ωSequence A × ωSequence B))
    (L : Set (ωSequence C)) :
    relPreimage (relComp R₂ R₁) L = relPreimage R₁ (relPreimage R₂ L) := by
  ext w
  simp only [relPreimage, Set.mem_ofPred_eq, mem_relComp]
  constructor
  · rintro ⟨w'', hw'', w', h1, h2⟩; exact ⟨w', ⟨w'', hw'', h2⟩, h1⟩
  · rintro ⟨w', ⟨w'', hw'', h2⟩, h1⟩; exact ⟨w'', hw'', w', h1, h2⟩

theorem relPow_succ_left {A : Type*} (R : Set (ωSequence A × ωSequence A)) :
    ∀ k, relPow R (k + 1) = relComp (relPow R k) R := by
  intro k
  induction k with
  | zero =>
    ext ⟨x, y⟩
    simp [relPow_succ, relPow_zero, mem_relComp]
  | succ k ih =>
    ext ⟨x, z⟩
    change (x, z) ∈ relComp R (relPow R (k + 1)) ↔ (x, z) ∈ relComp (relComp R (relPow R k)) R
    rw [ih]
    simp only [mem_relComp]
    constructor
    · rintro ⟨y, ⟨u, h1, h2⟩, h3⟩; exact ⟨u, h1, y, h2, h3⟩
    · rintro ⟨u, h1, y, h2, h3⟩; exact ⟨y, ⟨u, h1, h2⟩, h3⟩

theorem exists_mem_relImage_and_iff {A B : Type*}
    (R : Set (ωSequence A × ωSequence B)) (L₁ : Set (ωSequence A)) (L₂ : Set (ωSequence B)) :
    (∃ w' ∈ relImage R L₁, w' ∈ L₂) ↔ (L₁ ∩ relPreimage R L₂).Nonempty := by
  constructor
  · rintro ⟨w', ⟨w, hw, hR⟩, hw'⟩; exact ⟨w, hw, w', hw', hR⟩
  · rintro ⟨w, hw, w', hw', hR⟩; exact ⟨w', ⟨w, hw, hR⟩, hw'⟩

/-! ### Computable Finite Equivalences -/

/-- Computable equivalence between `Fin n → Fin k` and `Fin (k ^ n)`. -/
@[expose] def finFunFinEquiv (k : ℕ) : ∀ n : ℕ, (Fin n → Fin k) ≃ Fin (k ^ n)
  | 0 =>
      { toFun := fun _ => ⟨0, by simp⟩
        invFun := fun _ i => Fin.elim0 i
        left_inv := fun f => funext fun i => Fin.elim0 i
        right_inv := fun j => Fin.ext (by
          have := j.isLt; simp only [Nat.pow_zero] at this; change 0 = j.val; omega) }
  | n + 1 =>
      let split : (Fin (n + 1) → Fin k) ≃ (Fin k × (Fin n → Fin k)) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p i => Fin.cases p.1 p.2 i
          left_inv := fun f => funext fun i => Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨a, g⟩ => Prod.ext rfl (funext fun _ => rfl) }
      let prodEq : (Fin k × (Fin n → Fin k)) ≃ Fin (k * k ^ n) :=
        ((Equiv.refl (Fin k)).prodCongr (finFunFinEquiv k n)).trans finProdFinEquiv
      let castEq : Fin (k * k ^ n) ≃ Fin (k ^ (n + 1)) :=
        finCongr (by rw [Nat.pow_succ, Nat.mul_comm])
      split.trans (prodEq.trans castEq)

/-- Computable equivalence between `Fin n → Bool` and `Fin (2 ^ n)`. -/
@[expose] def finFunBoolEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Equiv.arrowCongr (Equiv.refl (Fin n)) boolEquivFin2).trans (finFunFinEquiv 2 n)

/-- Computable equivalence between `Fin r → Fin r → Bool` and `Fin (2 ^ (r * r))`. -/
@[expose] def finMatBoolEquiv (r : ℕ) : (Fin r → Fin r → Bool) ≃ Fin (2 ^ (r * r)) :=
  (Equiv.curry (Fin r) (Fin r) Bool).symm.trans
    ((Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)).trans (finFunBoolEquiv (r * r)))

/-- Computable equivalence for `Fin s ⊕ (Fin m × Fin s × (Fin s → Bool))`, giving a computable
`FinDMA → FinNBA` conversion. -/
@[expose] def finDMAToNBAStateEquiv (s m : ℕ) :
    (Fin s ⊕ (Fin m × Fin s × (Fin s → Bool))) ≃ Fin (s + m * s * 2 ^ s) :=
  let rightEq : (Fin m × Fin s × (Fin s → Bool)) ≃ Fin (m * s * 2 ^ s) :=
    (Equiv.prodAssoc _ _ _).symm.trans
      ((finProdFinEquiv.prodCongr (finFunBoolEquiv s)).trans finProdFinEquiv)
  ((Equiv.refl (Fin s)).sumCongr rightEq).trans finSumFinEquiv

/-- Computable conversion of a `FinDMA` into an equivalent `FinNBA`. -/
@[expose] def FinDMA.toFinNBAComp {a : ℕ} (M : FinDMA a) : FinNBA a :=
  let s := M.numStates
  let m := M.accSets.length
  let inAcc (i : Fin m) (q : Fin s) : Bool := decide (q ∈ M.accSets[i])
  let fullSeen (i : Fin m) (seen : Fin s → Bool) : Bool :=
    (List.finRange s).all fun r => !inAcc i r || seen r
  FinNBA.ofEquiv (finDMAToNBAStateEquiv s m)
    (fun st => match st with | Sum.inl q => decide (q = M.init) | Sum.inr _ => false)
    (fun st c st' =>
      match st, st' with
      | Sum.inl q, Sum.inl q' => decide (q' = M.trans q c)
      | Sum.inl q, Sum.inr (i, q', seen') =>
          decide (q' = M.trans q c) && inAcc i q' && (List.finRange s).all fun r => !seen' r
      | Sum.inr (i, q, seen), Sum.inr (i', q', seen') =>
          decide (i' = i) && decide (q' = M.trans q c) && inAcc i q' &&
            (List.finRange s).all (fun r =>
              seen' r ==
                if fullSeen i seen then decide (r = q') else seen r || decide (r = q'))
      | Sum.inr _, Sum.inl _ => false)
    (fun st => match st with | Sum.inl _ => false | Sum.inr (i, _, seen) => fullSeen i seen)

theorem FinDMA.toFinNBAComp_lang {a : ℕ} (M : FinDMA a) :
    M.toFinNBAComp.lang = M.lang := by
  classical
  rw [← M.toFinNBA_lang]
  ext w
  change M.toFinNBAComp.Accepts w ↔ M.toFinNBA.Accepts w
  unfold FinDMA.toFinNBAComp
  rw [FinNBA.accepts_ofEquiv, FinDMA.toFinNBA_accepts_iff]
  dsimp only
  refine exists_congr fun ρ => and_congr ?_ (and_congr (forall_congr' fun k => ?_) ?_)
  · cases ρ 0 <;> simp
  · cases ρ k with
    | inl q =>
      cases ρ (k + 1) with
      | inl q' => simp
      | inr t' =>
        rcases t' with ⟨i, q', seen'⟩
        simp [Bool.and_eq_true, funext_iff]
    | inr t =>
      rcases t with ⟨i, q, seen⟩
      cases ρ (k + 1) with
      | inl _ => simp
      | inr t' =>
        rcases t' with ⟨i', q', seen'⟩
        dsimp only
        split_ifs <;> simp [Bool.and_eq_true, funext_iff]
  · refine Filter.frequently_congr (Filter.Eventually.of_forall fun k => ?_)
    cases ρ k <;> simp

/-! ### Transition-Matrix Summaries for `FinNBA` -/

/-- Exact Büchi transition summary of a finite word in a `FinNBA` with `r` states:
`(reach, accReach)` where `reach p q` holds iff there is a finite run from `p` to `q`, and
`accReach p q` holds iff there is a finite run from `p` to `q` visiting an accepting state at some
non-final position `i : Fin v.length` (hence forcing `0 < v.length`). -/
abbrev WordSum (r : ℕ) : Type :=
  (Fin r → Fin r → Bool) × (Fin r → Fin r → Bool)

/-- Computable equivalence encoding `WordSum r` into `Fin (2 ^ (r * r) * 2 ^ (r * r))`. -/
@[expose] def wordSumEquiv (r : ℕ) : WordSum r ≃ Fin (2 ^ (r * r) * 2 ^ (r * r)) :=
  ((finMatBoolEquiv r).prodCongr (finMatBoolEquiv r)).trans finProdFinEquiv

/-- Summary of the empty word `[]`. -/
@[expose] def wordSumNil (r : ℕ) : WordSum r :=
  (fun p q => decide (p = q), fun _ _ => false)

/-- Summary of a single-letter word `[c]`. -/
@[expose] def wordSumChar {b : ℕ} (B : FinNBA b) (c : Fin b) : WordSum B.numStates :=
  (fun p q => B.trans p c q, fun p q => B.accept p && B.trans p c q)

/-- Sequential composition of two transition summaries (corresponding to word concatenation). -/
@[expose] def wordSumComp {r : ℕ} (s₁ s₂ : WordSum r) : WordSum r :=
  (fun p q => (List.finRange r).any fun m => s₁.1 p m && s₂.1 m q,
   fun p q => (List.finRange r).any fun m =>
     (s₁.2 p m && s₂.1 m q) || (s₁.1 p m && s₂.2 m q))

/-- Summary of a concrete finite word `v : List (Fin b)`. -/
@[expose] def wordSumOfList {b : ℕ} (B : FinNBA b) : List (Fin b) → WordSum B.numStates
  | [] => wordSumNil B.numStates
  | c :: rest => wordSumComp (wordSumChar B c) (wordSumOfList B rest)

/-- Evaluate an SST right-hand side `w : List (Fin x ⊕ Fin b)` under a table of variable
summaries `tbl : Fin x → WordSum B.numStates`. -/
@[expose] def evalWordSum {x b : ℕ} (B : FinNBA b)
    (tbl : Fin x → WordSum B.numStates) : List (Fin x ⊕ Fin b) → WordSum B.numStates
  | [] => wordSumNil B.numStates
  | Sum.inl v :: rest => wordSumComp (tbl v) (evalWordSum B tbl rest)
  | Sum.inr c :: rest => wordSumComp (wordSumChar B c) (evalWordSum B tbl rest)

/-- Existence of a finite run of `B` on word `v` from `p` to `q`. -/
private def HasFinRun {b : ℕ} (B : FinNBA b) (v : List (Fin b))
    (p q : Fin B.numStates) : Prop :=
  ∃ ρ : Fin (v.length + 1) → Fin B.numStates,
    ρ 0 = p ∧ ρ (Fin.last v.length) = q ∧
    ∀ i : Fin v.length, B.trans (ρ i.castSucc) v[i] (ρ i.succ) = true

/-- Existence of a finite run of `B` on word `v` from `p` to `q` that visits an accepting state at
some position `i : Fin v.length` (strictly before the end, so `0 < v.length`). -/
private def HasAccFinRun {b : ℕ} (B : FinNBA b) (v : List (Fin b))
    (p q : Fin B.numStates) : Prop :=
  ∃ ρ : Fin (v.length + 1) → Fin B.numStates,
    ρ 0 = p ∧ ρ (Fin.last v.length) = q ∧
    (∀ i : Fin v.length, B.trans (ρ i.castSucc) v[i] (ρ i.succ) = true) ∧
    ∃ i : Fin v.length, B.accept (ρ i.castSucc) = true

private theorem hasFinRun_nil {b : ℕ} (B : FinNBA b) (p q : Fin B.numStates) :
    HasFinRun B [] p q ↔ p = q := by
  constructor
  · rintro ⟨ρ, h0, hlast, _⟩; exact h0.symm.trans hlast
  · rintro rfl; exact ⟨fun _ => p, rfl, rfl, fun i => Fin.elim0 i⟩

private theorem hasAccFinRun_nil {b : ℕ} (B : FinNBA b) (p q : Fin B.numStates) :
    ¬ HasAccFinRun B [] p q := by
  rintro ⟨_, _, _, _, i, _⟩; exact Fin.elim0 i

private theorem hasFinRun_cons {b : ℕ} (B : FinNBA b) (c : Fin b) (rest : List (Fin b))
    (p q : Fin B.numStates) :
    HasFinRun B (c :: rest) p q ↔
      ∃ m, B.trans p c m = true ∧ HasFinRun B rest m q := by
  constructor
  · rintro ⟨ρ, h0, hlast, hstep⟩
    refine ⟨ρ ⟨1, by simp⟩, ?_, fun i => ρ i.succ, rfl, ?_, fun i => ?_⟩
    · have h0s := hstep ⟨0, by simp⟩
      have ha : ρ (⟨0, by simp⟩ : Fin (c :: rest).length).castSucc = p := h0
      rw [ha] at h0s; exact h0s
    · exact hlast
    · exact hstep ⟨i.val + 1, by simp⟩
  · rintro ⟨m, htr, ρ, h0, hlast, hstep⟩
    let ρ' : Fin ((c :: rest).length + 1) → Fin B.numStates := fun i =>
      if h : i.val = 0 then p else ρ ⟨i.val - 1, by have := i.isLt; simp at this; omega⟩
    refine ⟨ρ', rfl, ?_, fun i => ?_⟩
    · simp only [ρ', Fin.val_last, List.length_cons, Nat.succ_ne_zero, ↓reduceDIte]
      have hcast : (⟨rest.length + 1 - 1, by omega⟩ : Fin (rest.length + 1)) =
          Fin.last rest.length := Fin.ext (by simp)
      rw [hcast]; exact hlast
    · rcases i with ⟨v, hv⟩
      cases v with
      | zero =>
        have ha : ρ' (⟨0, hv⟩ : Fin (c :: rest).length).castSucc = p := rfl
        have hb : ρ' (⟨0, hv⟩ : Fin (c :: rest).length).succ = m := by
          change (if h : 1 = 0 then p else ρ ⟨0, _⟩) = m; exact h0
        rw [ha, hb]; exact htr
      | succ j =>
        have hj : j < rest.length := by simp at hv; omega
        have ha : ρ' (⟨j + 1, hv⟩ : Fin (c :: rest).length).castSucc = ρ ⟨j, by omega⟩ := by
          simp [ρ']
        have hb : ρ' (⟨j + 1, hv⟩ : Fin (c :: rest).length).succ = ρ ⟨j + 1, by omega⟩ := by
          simp [ρ']
        rw [ha, hb]; exact hstep ⟨j, hj⟩

private theorem hasAccFinRun_cons {b : ℕ} (B : FinNBA b) (c : Fin b) (rest : List (Fin b))
    (p q : Fin B.numStates) :
    HasAccFinRun B (c :: rest) p q ↔
      ∃ m, (B.accept p = true ∧ B.trans p c m = true ∧ HasFinRun B rest m q) ∨
        (B.trans p c m = true ∧ HasAccFinRun B rest m q) := by
  constructor
  · rintro ⟨ρ, h0, hlast, hstep, ⟨v, hv⟩, hacc⟩
    have htr0 : B.trans p c (ρ ⟨1, by simp⟩) = true := by
      have h0s := hstep ⟨0, by simp⟩
      have ha : ρ (⟨0, by simp⟩ : Fin (c :: rest).length).castSucc = p := h0
      rw [ha] at h0s; exact h0s
    cases v with
    | zero =>
      have hp : B.accept p = true := by
        have ha : ρ (⟨0, hv⟩ : Fin (c :: rest).length).castSucc = p := h0
        rwa [ha] at hacc
      exact ⟨ρ ⟨1, by simp⟩, Or.inl ⟨hp, htr0, fun i => ρ i.succ, rfl, hlast,
        fun i => hstep ⟨i.val + 1, by simp⟩⟩⟩
    | succ j =>
      have hj : j < rest.length := by simp at hv; omega
      refine ⟨ρ ⟨1, by simp⟩, Or.inr ⟨htr0, fun i => ρ i.succ, rfl, hlast,
        fun i => hstep ⟨i.val + 1, by simp⟩, ⟨j, hj⟩, ?_⟩⟩
      exact hacc
  · rintro ⟨m, ⟨hp, htr, ρ, h0, hlast, hstep⟩ | ⟨htr, ρ, h0, hlast, hstep, i₀, hi₀⟩⟩
    · let ρ' : Fin ((c :: rest).length + 1) → Fin B.numStates := fun i =>
        if h : i.val = 0 then p else ρ ⟨i.val - 1, by have := i.isLt; simp at this; omega⟩
      refine ⟨ρ', rfl, ?_, fun i => ?_, ⟨0, by simp⟩, hp⟩
      · simp only [ρ', Fin.val_last, List.length_cons, Nat.succ_ne_zero, ↓reduceDIte]
        have hcast : (⟨rest.length + 1 - 1, by omega⟩ : Fin (rest.length + 1)) =
            Fin.last rest.length := Fin.ext (by simp)
        rw [hcast]; exact hlast
      · rcases i with ⟨v, hv⟩
        cases v with
        | zero =>
          have ha : ρ' (⟨0, hv⟩ : Fin (c :: rest).length).castSucc = p := rfl
          have hb : ρ' (⟨0, hv⟩ : Fin (c :: rest).length).succ = m := by
            change (if h : 1 = 0 then p else ρ ⟨0, _⟩) = m; exact h0
          rw [ha, hb]; exact htr
        | succ j =>
          have hj : j < rest.length := by simp at hv; omega
          have ha : ρ' (⟨j + 1, hv⟩ : Fin (c :: rest).length).castSucc = ρ ⟨j, by omega⟩ := by
            simp [ρ']
          have hb : ρ' (⟨j + 1, hv⟩ : Fin (c :: rest).length).succ = ρ ⟨j + 1, by omega⟩ := by
            simp [ρ']
          rw [ha, hb]; exact hstep ⟨j, hj⟩
    · let ρ' : Fin ((c :: rest).length + 1) → Fin B.numStates := fun i =>
        if h : i.val = 0 then p else ρ ⟨i.val - 1, by have := i.isLt; simp at this; omega⟩
      refine ⟨ρ', rfl, ?_, fun i => ?_, ⟨i₀.val + 1, by simp⟩, ?_⟩
      · simp only [ρ', Fin.val_last, List.length_cons, Nat.succ_ne_zero, ↓reduceDIte]
        have hcast : (⟨rest.length + 1 - 1, by omega⟩ : Fin (rest.length + 1)) =
            Fin.last rest.length := Fin.ext (by simp)
        rw [hcast]; exact hlast
      · rcases i with ⟨v, hv⟩
        cases v with
        | zero =>
          have ha : ρ' (⟨0, hv⟩ : Fin (c :: rest).length).castSucc = p := rfl
          have hb : ρ' (⟨0, hv⟩ : Fin (c :: rest).length).succ = m := by
            change (if h : 1 = 0 then p else ρ ⟨0, _⟩) = m; exact h0
          rw [ha, hb]; exact htr
        | succ j =>
          have hj : j < rest.length := by simp at hv; omega
          have ha : ρ' (⟨j + 1, hv⟩ : Fin (c :: rest).length).castSucc = ρ ⟨j, by omega⟩ := by
            simp [ρ']
          have hb : ρ' (⟨j + 1, hv⟩ : Fin (c :: rest).length).succ = ρ ⟨j + 1, by omega⟩ := by
            simp [ρ']
          rw [ha, hb]; exact hstep ⟨j, hj⟩
      · simp only [ρ', Fin.val_castSucc, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        exact hi₀

private theorem wordSumOfList_spec {b : ℕ} (B : FinNBA b) (v : List (Fin b)) :
    (∀ p q, (wordSumOfList B v).1 p q = true ↔ HasFinRun B v p q) ∧
    (∀ p q, (wordSumOfList B v).2 p q = true ↔ HasAccFinRun B v p q) := by
  induction v with
  | nil =>
    refine ⟨fun p q => ?_, fun p q => ?_⟩
    · simp [wordSumOfList, wordSumNil, hasFinRun_nil]
    · simp [wordSumOfList, wordSumNil, hasAccFinRun_nil]
  | cons c rest ih =>
    refine ⟨fun p q => ?_, fun p q => ?_⟩
    · simp only [wordSumOfList, wordSumComp, wordSumChar, List.any_eq_true, List.mem_finRange,
        true_and, Bool.and_eq_true, ih.1]
      exact (hasFinRun_cons B c rest p q).symm
    · simp only [wordSumOfList, wordSumComp, wordSumChar, List.any_eq_true, List.mem_finRange,
        true_and, Bool.or_eq_true, Bool.and_eq_true, ih.1, ih.2]
      rw [hasAccFinRun_cons]
      constructor
      · rintro ⟨m, ⟨⟨ha, ht⟩, hr⟩ | ⟨ht, har⟩⟩
        · exact ⟨m, Or.inl ⟨ha, ht, hr⟩⟩
        · exact ⟨m, Or.inr ⟨ht, har⟩⟩
      · rintro ⟨m, ⟨ha, ht, hr⟩ | ⟨ht, har⟩⟩
        · exact ⟨m, Or.inl ⟨⟨ha, ht⟩, hr⟩⟩
        · exact ⟨m, Or.inr ⟨ht, har⟩⟩

private theorem wordSumComp_nil_left {r : ℕ} (s : WordSum r) :
    wordSumComp (wordSumNil r) s = s := by
  ext p q <;> (apply Bool.eq_iff_iff.mpr; simp [wordSumComp, wordSumNil])

private theorem wordSumComp_assoc {r : ℕ} (s₁ s₂ s₃ : WordSum r) :
    wordSumComp (wordSumComp s₁ s₂) s₃ = wordSumComp s₁ (wordSumComp s₂ s₃) := by
  ext p q
  · apply Bool.eq_iff_iff.mpr
    simp only [wordSumComp, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
    constructor
    · rintro ⟨m₂, ⟨m₁, h1, h2⟩, h3⟩; exact ⟨m₁, h1, m₂, h2, h3⟩
    · rintro ⟨m₁, h1, m₂, h2, h3⟩; exact ⟨m₂, ⟨m₁, h1, h2⟩, h3⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [wordSumComp, List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true,
      Bool.and_eq_true]
    constructor
    · rintro ⟨m₂, ⟨⟨m₁, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩, h3⟩ | ⟨⟨m₁, h1, h2⟩, h3⟩⟩
      · exact ⟨m₁, Or.inl ⟨h1, m₂, h2, h3⟩⟩
      · exact ⟨m₁, Or.inr ⟨h1, m₂, Or.inl ⟨h2, h3⟩⟩⟩
      · exact ⟨m₁, Or.inr ⟨h1, m₂, Or.inr ⟨h2, h3⟩⟩⟩
    · rintro ⟨m₁, ⟨h1, m₂, h2, h3⟩ | ⟨h1, m₂, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩⟩
      · exact ⟨m₂, Or.inl ⟨⟨m₁, Or.inl ⟨h1, h2⟩⟩, h3⟩⟩
      · exact ⟨m₂, Or.inl ⟨⟨m₁, Or.inr ⟨h1, h2⟩⟩, h3⟩⟩
      · exact ⟨m₂, Or.inr ⟨⟨m₁, h1, h2⟩, h3⟩⟩

private theorem wordSumOfList_append {b : ℕ} (B : FinNBA b) (v₁ v₂ : List (Fin b)) :
    wordSumOfList B (v₁ ++ v₂) = wordSumComp (wordSumOfList B v₁) (wordSumOfList B v₂) := by
  induction v₁ with
  | nil => simp [wordSumOfList, wordSumComp_nil_left]
  | cons c rest ih => simp [wordSumOfList, ih, wordSumComp_assoc]

private theorem evalWordSum_eq_wordSumOfList {x b : ℕ} (B : FinNBA b)
    (α : Valuation (Fin x) (Fin b)) (w : List (Fin x ⊕ Fin b)) :
    evalWordSum B (fun v => wordSumOfList B (α v)) w = wordSumOfList B (α.evalWord w) := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | inl v =>
      simp only [evalWordSum, Valuation.evalWord_cons_inl, wordSumOfList_append, ih]
    | inr c =>
      simp only [evalWordSum, Valuation.evalWord_cons_inr, wordSumOfList, ih]

/-! ### Computable Preimage NBA Construction -/

/-- State type of `preimageNBA T B`: `(st, qB, tbl, ph)` tracking the state of `T`, the current
state of `B` on `T.outVar`, the transition summary of every variable of `T`, and a 3-phase Büchi
synchronization flag. -/
abbrev PreimageState (s r x : ℕ) : Type :=
  Fin s × Fin r × (Fin x → WordSum r) × Fin 3

/-- Computable equivalence encoding `PreimageState s r x` into a single `Fin`. -/
@[expose] def preimageStateEquiv (s r x : ℕ) :
    PreimageState s r x ≃ Fin (s * r * (2 ^ (r * r) * 2 ^ (r * r)) ^ x * 3) :=
  let tblEq : (Fin x → WordSum r) ≃ Fin ((2 ^ (r * r) * 2 ^ (r * r)) ^ x) :=
    (Equiv.arrowCongr (Equiv.refl (Fin x)) (wordSumEquiv r)).trans
      (finFunFinEquiv (2 ^ (r * r) * 2 ^ (r * r)) x)
  let e1 : (Fin s × Fin r) ≃ Fin (s * r) := finProdFinEquiv
  let e2 : ((Fin s × Fin r) × (Fin x → WordSum r)) ≃
      Fin (s * r * (2 ^ (r * r) * 2 ^ (r * r)) ^ x) :=
    (e1.prodCongr tblEq).trans finProdFinEquiv
  let reassoc : PreimageState s r x ≃ (((Fin s × Fin r) × (Fin x → WordSum r)) × Fin 3) :=
    { toFun := fun ⟨a, b, c, d⟩ => (((a, b), c), d)
      invFun := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => (a, b, c, d)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl }
  reassoc.trans ((e2.prodCongr (Equiv.refl (Fin 3))).trans finProdFinEquiv)

/-- Boolean equality test on `WordSum r`. -/
@[expose] def wordSumEq {r : ℕ} (s₁ s₂ : WordSum r) : Bool :=
  (List.finRange r).all (fun p => (List.finRange r).all fun q => s₁.1 p q == s₂.1 p q) &&
  (List.finRange r).all (fun p => (List.finRange r).all fun q => s₁.2 p q == s₂.2 p q)

private theorem wordSumEq_eq_true_iff {r : ℕ} (s₁ s₂ : WordSum r) :
    wordSumEq s₁ s₂ = true ↔ s₁ = s₂ := by
  simp only [wordSumEq, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq]
  constructor
  · intro ⟨h1, h2⟩; exact Prod.ext (funext fun p => funext fun q => h1 p q)
      (funext fun p => funext fun q => h2 p q)
  · rintro rfl; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Computable preimage NBA recognizing `relPreimage T.rel B.lang`. -/
@[expose] def preimageNBA {a b : ℕ} (T : FinNBT a b) (B : FinNBA b) : FinNBA a :=
  FinNBA.ofEquiv (preimageStateEquiv T.numStates B.numStates T.numVars)
    (fun st =>
      decide (st.1 ∈ T.init) && B.init st.2.1 &&
      (List.finRange T.numVars).all (fun y => wordSumEq (st.2.2.1 y) (wordSumNil B.numStates)) &&
      decide (st.2.2.2.val = 0))
    (fun st c st' =>
      T.trans.any fun tr =>
        decide (tr.1 = st.1) && decide (tr.2.1 = c) && decide (tr.2.2.2 = st'.1) &&
        let u := tr.2.2.1
        let tbl := st.2.2.1
        let sTail := evalWordSum B tbl (u T.outVar).tail
        (List.finRange T.numVars).all
          (fun y => wordSumEq (st'.2.2.1 y) (evalWordSum B tbl (u y))) &&
        sTail.1 st.2.1 st'.2.1 &&
        decide (st'.2.2.2.val =
          if st.2.2.2.val = 1 then
            (if sTail.2 st.2.1 st'.2.1 then 2 else 1)
          else
            (if st.1 ∈ T.accept then 1 else 0)))
    (fun st => decide (st.2.2.2.val = 2))

/-- `preimageNBA T B` recognizes the exact preimage `relPreimage T.rel B.lang`. -/
theorem preimageNBA_lang {a b : ℕ} (T : FinNBT a b) (B : FinNBA b) :
    (preimageNBA T B).lang = relPreimage T.rel B.lang := by
  classical
  ext w
  change (preimageNBA T B).Accepts w ↔ ∃ w' ∈ B.lang, (w, w') ∈ T.toOmegaNBT.rel
  rw [preimageNBA, FinNBA.accepts_ofEquiv]
  constructor
  · -- Soundness
    rintro ⟨ρ, h0, htr, hacc⟩
    have h0' : (ρ 0).1 ∈ T.init ∧ B.init (ρ 0).2.1 = true ∧
        (∀ y, (ρ 0).2.2.1 y = wordSumNil B.numStates) ∧ (ρ 0).2.2.2.val = 0 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
        true_implies, wordSumEq_eq_true_iff] at h0
      exact ⟨h0.1.1.1, h0.1.1.2, h0.1.2, h0.2⟩
    have hstep_ex : ∀ k, ∃ u, ((ρ k).1, w k, u, (ρ (k + 1)).1) ∈ T.trans ∧
        (∀ y, (ρ (k + 1)).2.2.1 y = evalWordSum B (ρ k).2.2.1 (u y)) ∧
        (evalWordSum B (ρ k).2.2.1 (u T.outVar).tail).1 (ρ k).2.1 (ρ (k + 1)).2.1 = true ∧
        (ρ (k + 1)).2.2.2.val =
          if (ρ k).2.2.2.val = 1 then
            (if (evalWordSum B (ρ k).2.2.1 (u T.outVar).tail).2 (ρ k).2.1 (ρ (k + 1)).2.1
             then 2 else 1)
          else (if (ρ k).1 ∈ T.accept then 1 else 0) := by
      intro k
      have hk := htr k
      dsimp only at hk
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_finRange, true_implies, wordSumEq_eq_true_iff] at hk
      rcases hk with ⟨⟨s, c, u, s'⟩, hmem, ⟨⟨⟨hs, hc⟩, hs'⟩, ⟨htbl, hs1⟩, hph⟩⟩
      subst hs hc hs'
      exact ⟨u, hmem, htbl, hs1, hph⟩
    choose us hus_tr hus_tbl hus_s1 hus_ph using hstep_ex
    let ss : ωSequence (Fin T.numStates) := ρ.map Prod.fst
    let usW : ωSequence (VarUpdate (Fin T.numVars) (Fin b)) := ⟨us⟩
    have hrun : T.toOmegaNBT.Run w ss usW := ⟨h0'.1, fun k => hus_tr k⟩
    have htbl_eq : ∀ k y, (ρ k).2.2.1 y = wordSumOfList B (runVal usW k y) := by
      intro k
      induction k with
      | zero => intro y; exact h0'.2.2.1 y
      | succ k ih =>
        intro y
        rw [hus_tbl k y, runVal_succ, Valuation.apply_var]
        have hfun : (ρ k).2.2.1 = fun v => wordSumOfList B (runVal usW k v) := funext ih
        rw [hfun]
        exact evalWordSum_eq_wordSumOfList B (runVal usW k) (us k y)
    let chunk (k : ℕ) : List (Fin b) := (runVal usW k).evalWord (us k T.outVar).tail
    have hrunVal_succ_out : ∀ k,
        runVal usW (k + 1) T.outVar = runVal usW k T.outVar ++ chunk k := by
      intro k
      obtain ⟨rest, hrest⟩ := T.appendOnly _ (hus_tr k)
      change us k T.outVar = Sum.inl T.outVar :: rest at hrest
      simp [runVal_succ, Valuation.apply_var, hrest, chunk, usW]
    have hsTail_eq : ∀ k,
        evalWordSum B (ρ k).2.2.1 (us k T.outVar).tail = wordSumOfList B (chunk k) := by
      intro k
      have hfun : (ρ k).2.2.1 = fun v => wordSumOfList B (runVal usW k v) := funext (htbl_eq k)
      rw [hfun]
      exact evalWordSum_eq_wordSumOfList B (runVal usW k) (us k T.outVar).tail
    -- Choose finite B-runs on each chunk: accepting whenever `sTail.2` holds!
    have hseg_ex : ∀ k, ∃ seg : Fin ((chunk k).length + 1) → Fin B.numStates,
        seg 0 = (ρ k).2.1 ∧ seg (Fin.last (chunk k).length) = (ρ (k + 1)).2.1 ∧
        (∀ i : Fin (chunk k).length, B.trans (seg i.castSucc) (chunk k)[i] (seg i.succ) = true) ∧
        ((ρ (k + 1)).2.2.2.val = 2 →
          ∃ i : Fin (chunk k).length, B.accept (seg i.castSucc) = true) := by
      intro k
      by_cases h2 : (ρ (k + 1)).2.2.2.val = 2
      · have hs2 : (wordSumOfList B (chunk k)).2 (ρ k).2.1 (ρ (k + 1)).2.1 = true := by
          have hp := hus_ph k
          rw [hsTail_eq k] at hp
          by_cases h1 : (ρ k).2.2.2.val = 1
          · simp only [h1, ↓reduceIte] at hp
            by_cases hacc2 : (wordSumOfList B (chunk k)).2 (ρ k).2.1 (ρ (k + 1)).2.1 = true
            · exact hacc2
            · have hacc2_f : (wordSumOfList B (chunk k)).2 (ρ k).2.1 (ρ (k + 1)).2.1 = false :=
                Bool.eq_false_iff.mpr hacc2
              simp only [hacc2_f, Bool.false_eq_true, ↓reduceIte] at hp; omega
          · simp only [h1, ↓reduceIte] at hp; split_ifs at hp <;> omega
        obtain ⟨seg, hseg0, hseglast, hsegtr, hsegacc⟩ :=
          (wordSumOfList_spec B (chunk k)).2 _ _ |>.mp hs2
        exact ⟨seg, hseg0, hseglast, hsegtr, fun _ => hsegacc⟩
      · have hs1 : (wordSumOfList B (chunk k)).1 (ρ k).2.1 (ρ (k + 1)).2.1 = true := by
          have := hus_s1 k; rwa [hsTail_eq k] at this
        obtain ⟨seg, hseg0, hseglast, hsegtr⟩ :=
          (wordSumOfList_spec B (chunk k)).1 _ _ |>.mp hs1
        exact ⟨seg, hseg0, hseglast, hsegtr, fun hc => absurd hc h2⟩
    choose seg hseg0 hseglast hsegtr hsegacc using hseg_ex
    -- Output length grows strictly whenever `(ρ (k + 1)).2.2.2.val = 2`.
    have hgrew : ∀ k, (ρ (k + 1)).2.2.2.val = 2 →
        (runVal usW k T.outVar).length < (runVal usW (k + 1) T.outVar).length := by
      intro k h2
      obtain ⟨i, _⟩ := hsegacc k h2
      rw [hrunVal_succ_out k, List.length_append]
      have := i.isLt; omega
    have hunb : ∀ M, ∃ n, M ≤ (runVal usW n T.outVar).length := by
      intro M
      induction M with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ M ih =>
        obtain ⟨n, hn⟩ := ih
        rw [Filter.frequently_atTop] at hacc
        obtain ⟨m, hm, hm2⟩ := hacc (n + 1)
        simp only [decide_eq_true_eq] at hm2
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have hmono : (runVal usW n T.outVar).length ≤ (runVal usW k T.outVar).length := by
          have hnk : n ≤ k := by omega
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnk
          rw [hd]; clear hnk hd
          induction d with
          | zero => exact le_rfl
          | succ d ihd =>
            exact le_trans ihd (T.toOmegaNBT.outputSeq_prefix_succ hrun (n + d)).length_le
        have hlt := hgrew k hm2
        exact ⟨k + 1, by omega⟩
    obtain ⟨w', hconv⟩ :=
      exists_convergesTo_of_prefix_unbounded
        (fun n => T.toOmegaNBT.outputSeq_prefix_succ hrun n) hunb
    -- Infinitely many visits to `T.accept`.
    have haccT : ∃ᶠ k in atTop, ss k ∈ T.toOmegaNBT.accept := by
      rw [Filter.frequently_atTop] at hacc ⊢
      intro N
      obtain ⟨k₁, hk₁, hk₁2⟩ := hacc N
      obtain ⟨k₂, hk₂, hk₂2⟩ := hacc (k₁ + 2)
      simp only [decide_eq_true_eq] at hk₁2 hk₂2
      have hnot1 : (ρ k₁).2.2.2.val ≠ 1 := by omega
      have hstep1 := hus_ph k₁
      simp only [hnot1, ↓reduceIte] at hstep1
      by_cases h1a : (ρ k₁).1 ∈ T.accept
      · exact ⟨k₁, hk₁, h1a⟩
      · have hp0 : (ρ (k₁ + 1)).2.2.2.val = 0 := by simpa [h1a] using hstep1
        have hfind : ∀ d, (ρ (k₁ + 1 + d)).2.2.2.val ≠ 0 →
            ∃ m, k₁ + 1 ≤ m ∧ m < k₁ + 1 + d ∧ (ρ m).1 ∈ T.accept := by
          intro d
          induction d with
          | zero => intro h; rw [Nat.add_zero] at h; exact absurd hp0 h
          | succ d ih =>
            intro hne
            by_cases hd0 : (ρ (k₁ + 1 + d)).2.2.2.val = 0
            · have hst := hus_ph (k₁ + 1 + d)
              have hne1 : (ρ (k₁ + 1 + d)).2.2.2.val ≠ 1 := by omega
              simp only [hne1, ↓reduceIte] at hst
              have hadd : k₁ + 1 + (d + 1) = k₁ + 1 + d + 1 := by omega
              rw [hadd, hst] at hne
              by_cases ha : (ρ (k₁ + 1 + d)).1 ∈ T.accept
              · exact ⟨k₁ + 1 + d, by omega, by omega, ha⟩
              · simp [ha] at hne
            · obtain ⟨m, h1, h2, hm⟩ := ih hd0
              exact ⟨m, h1, by omega, hm⟩
        obtain ⟨m, hm1, _, hma⟩ := hfind (k₂ - (k₁ + 1)) (by
          have : k₁ + 1 + (k₂ - (k₁ + 1)) = k₂ := by omega
          rw [this, hk₂2]; omega)
        exact ⟨m, by omega, hma⟩
    obtain ⟨sacc, hsacc, hsacc_inf⟩ := ωSequence.frequently_in_finite_type.mp haccT
    -- Stitch the finite `B`-runs `seg k` along offsets `off k` into an accepting `B`-run.
    let off (k : ℕ) : ℕ := (runVal usW k T.outVar).length
    have hoff0 : off 0 = 0 := rfl
    have hoff_succ : ∀ k, off (k + 1) = off k + (chunk k).length := fun k => by
      simp [off, hrunVal_succ_out k]
    have hoff_mono : ∀ k₁ k₂, k₁ ≤ k₂ → off k₁ ≤ off k₂ := by
      intro k₁ k₂ hle
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        have hadd : k₁ + (d + 1) = k₁ + d + 1 := by omega
        rw [hadd]; have := hoff_succ (k₁ + d); omega
    have hchunk_at : ∀ k (i : Fin (chunk k).length), (chunk k)[i] = w' (off k + i.val) := by
      intro k i
      have hp := hconv.1 (k + 1)
      change runVal usW (k + 1) T.outVar = w'.take (off (k + 1)) at hp
      have hlen : off k + i.val < (runVal usW (k + 1) T.outVar).length := by
        have := hoff_succ k; have := i.isLt; change off k + i.val < off (k + 1); omega
      have hget1 :
          (runVal usW (k + 1) T.outVar)[off k + i.val]'hlen = w' (off k + i.val) := by
        have hlt2 : off k + i.val < (w'.take (off (k + 1))).length := by
          have := hoff_succ k; have := i.isLt; simp; omega
        have := congrArg (fun l => l[off k + i.val]?) hp
        simp only [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hlt2,
          Option.some.injEq] at this
        simpa using this
      have hlen' : off k + i.val < (runVal usW k T.outVar ++ chunk k).length := by
        rw [← hrunVal_succ_out k]; exact hlen
      have hget2 : (runVal usW k T.outVar ++ chunk k)[off k + i.val]'hlen' = (chunk k)[i] := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      have heq_l : (runVal usW (k + 1) T.outVar)[off k + i.val]'hlen =
          (runVal usW k T.outVar ++ chunk k)[off k + i.val]'hlen' := by
        simp [hrunVal_succ_out k]
      rw [← hget2, ← heq_l, hget1]
    have hfind_k : ∀ p : ℕ, ∃ k, off k ≤ p ∧ p < off (k + 1) := by
      intro p
      have hex : ∃ k, p < off (k + 1) := by
        obtain ⟨n, hn⟩ := hunb (p + 1)
        exact ⟨n, by have := hoff_succ n; change p < off (n + 1); change p + 1 ≤ off n at hn; omega⟩
      let k := Nat.find hex
      refine ⟨k, ?_, Nat.find_spec hex⟩
      cases hk : k with
      | zero => simp [hoff0]
      | succ k' =>
        have hmin := Nat.find_min hex (by omega : k' < k)
        omega
    let kOf (p : ℕ) : ℕ := Classical.choose (hfind_k p)
    have hkOf_b (p : ℕ) : off (kOf p) ≤ p ∧ p < off (kOf p + 1) := Classical.choose_spec (hfind_k p)
    have hkOf_eq : ∀ k p, off k ≤ p → p < off (k + 1) → kOf p = k := by
      intro k p h1 h2
      obtain ⟨ha, hb⟩ := hkOf_b p
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hoff_mono (kOf p + 1) k (by omega); omega
      · have := hoff_mono (k + 1) (kOf p) (by omega); omega
    have hrho_const : ∀ k₁ k₂, k₁ ≤ k₂ → off k₁ = off k₂ → (ρ k₁).2.1 = (ρ k₂).2.1 := by
      intro k₁ k₂ hle heq
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => rfl
      | succ d ih =>
        have hadd : k₁ + (d + 1) = k₁ + d + 1 := by omega
        have hm1 := hoff_mono k₁ (k₁ + d) (by omega)
        have hm2 := hoff_mono (k₁ + d) (k₁ + (d + 1)) (by omega)
        rw [hadd] at heq hm2 ⊢
        have hlen0 : (chunk (k₁ + d)).length = 0 := by
          have := hoff_succ (k₁ + d); omega
        have hstep_eq : (ρ (k₁ + d)).2.1 = (ρ (k₁ + d + 1)).2.1 := by
          have ha := hseg0 (k₁ + d)
          have hb := hseglast (k₁ + d)
          have h0last : (0 : Fin ((chunk (k₁ + d)).length + 1)) = Fin.last _ := Fin.ext hlen0.symm
          rw [← ha, ← hb, h0last]
        exact (ih (by omega)).trans hstep_eq
    let ρB : ωSequence (Fin B.numStates) := ⟨fun p =>
      seg (kOf p) ⟨p - off (kOf p), by have := (hkOf_b p).2; have := hoff_succ (kOf p); omega⟩⟩
    have hρB_at : ∀ k (i : Fin (chunk k).length), ρB (off k + i.val) = seg k i.castSucc := by
      intro k i
      have hk : kOf (off k + i.val) = k :=
        hkOf_eq k _ (by omega) (by have := hoff_succ k; have := i.isLt; omega)
      change seg (kOf (off k + i.val)) ⟨off k + i.val - off (kOf (off k + i.val)), _⟩ = _
      have heq_f : ∀ k' (hk' : k' = k)
          (hp : off k + i.val - off k' < (chunk k').length + 1),
          seg k' ⟨off k + i.val - off k', hp⟩ = seg k i.castSucc := by
        intro k' hk' hp
        subst k'
        exact congrArg (seg k) (Fin.ext (by change off k + i.val - off k = i.val; omega))
      exact heq_f (kOf (off k + i.val)) hk _
    have hρB_start : ∀ p, p = off (kOf p) → ρB p = (ρ (kOf p)).2.1 := by
      intro p hp
      change seg (kOf p) ⟨p - off (kOf p), _⟩ = _
      have h0' : (⟨p - off (kOf p), by have := (hkOf_b p).2; have := hoff_succ (kOf p); omega⟩ :
          Fin ((chunk (kOf p)).length + 1)) = 0 :=
        Fin.ext (by change p - off (kOf p) = 0; omega)
      rw [h0', hseg0]
    refine ⟨w', ⟨ρB, ⟨?_, fun p => ?_⟩, ?_⟩, ss, usW, ⟨hrun, ⟨sacc, hsacc_inf, hsacc⟩⟩, hconv⟩
    · have h0_eq : off 0 = off (kOf 0) := by have := (hkOf_b 0).1; omega
      have hp0 : 0 = off (kOf 0) := by omega
      rw [hρB_start 0 hp0, ← hrho_const 0 (kOf 0) (Nat.zero_le _) h0_eq]
      exact h0'.2.1
    · let k := kOf p
      obtain ⟨h1, h2⟩ := hkOf_b p
      change off k ≤ p at h1
      change p < off (k + 1) at h2
      have hlen := hoff_succ k
      let i : Fin (chunk k).length := ⟨p - off k, by omega⟩
      have hadd : off k + i.val = p := by simp [i]; omega
      have hst := hsegtr k i
      rw [hchunk_at k i, hadd] at hst
      have hp_eq : ρB p = seg k i.castSucc := by rw [← hadd]; exact hρB_at k i
      by_cases hlt : p + 1 < off (k + 1)
      · have hk1 : kOf (p + 1) = k := hkOf_eq k (p + 1) (by omega) hlt
        have hp1_eq : ρB (p + 1) = seg k i.succ := by
          change seg (kOf (p + 1)) ⟨p + 1 - off (kOf (p + 1)), _⟩ = _
          have heq_f : ∀ k' (hk' : k' = k)
              (hp : p + 1 - off k' < (chunk k').length + 1),
              seg k' ⟨p + 1 - off k', hp⟩ = seg k i.succ := by
            intro k' hk' hp
            subst k'
            exact congrArg (seg k) (Fin.ext (by simp [i]; omega))
          exact heq_f (kOf (p + 1)) hk1 _
        rw [hp_eq, hp1_eq]; exact hst
      · have heq1 : p + 1 = off (k + 1) := by omega
        have hk1_ge : k + 1 ≤ kOf (p + 1) := by
          by_contra hlt'
          have := hoff_mono (kOf (p + 1) + 1) (k + 1) (by omega)
          have := (hkOf_b (p + 1)).2
          omega
        have hoff_eq : off (k + 1) = off (kOf (p + 1)) := by
          have := hoff_mono (k + 1) (kOf (p + 1)) hk1_ge
          have := (hkOf_b (p + 1)).1
          omega
        have hp1_eq : ρB (p + 1) = seg k i.succ := by
          rw [hρB_start (p + 1) (heq1.trans hoff_eq),
            ← hrho_const (k + 1) (kOf (p + 1)) hk1_ge hoff_eq, ← hseglast k]
          exact congrArg (seg k) (Fin.ext (by
            change (chunk k).length = p - off k + 1; omega))
        rw [hp_eq, hp1_eq]; exact hst
    · rw [Filter.frequently_atTop] at hacc ⊢
      intro N
      obtain ⟨n, hn⟩ := hunb N
      obtain ⟨m, hm, hm2⟩ := hacc (n + 1)
      simp only [decide_eq_true_eq] at hm2
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      obtain ⟨i, hi_acc⟩ := hsegacc k hm2
      refine ⟨off k + i.val, ?_, ?_⟩
      · have := hoff_mono n k (by omega)
        change N ≤ off n at hn; omega
      · rw [hρB_at k i]; exact hi_acc
  · -- Completeness
    rintro ⟨w', ⟨ρB, ⟨hB0, hBtr⟩, hBacc⟩, ss, us, ⟨hrun, ⟨sacc, hsacc_inf, hsacc⟩⟩, hconv⟩
    let off (k : ℕ) : ℕ := (runVal us k T.outVar).length
    let chunk (k : ℕ) : List (Fin b) := (runVal us k).evalWord (us k T.outVar).tail
    have hrunVal_succ_out : ∀ k,
        runVal us (k + 1) T.outVar = runVal us k T.outVar ++ chunk k := by
      intro k
      obtain ⟨rest, hrest⟩ := T.appendOnly _ (hrun.step k)
      change us k T.outVar = Sum.inl T.outVar :: rest at hrest
      simp [runVal_succ, Valuation.apply_var, hrest, chunk]
    have hoff0 : off 0 = 0 := rfl
    have hoff_succ : ∀ k, off (k + 1) = off k + (chunk k).length := fun k => by
      simp [off, hrunVal_succ_out k]
    have hchunk_at : ∀ k (i : Fin (chunk k).length), (chunk k)[i] = w' (off k + i.val) := by
      intro k i
      have hp := hconv.1 (k + 1)
      change runVal us (k + 1) T.outVar = w'.take (off (k + 1)) at hp
      have hlen : off k + i.val < (runVal us (k + 1) T.outVar).length := by
        have := hoff_succ k; have := i.isLt; change off k + i.val < off (k + 1); omega
      have hget1 : (runVal us (k + 1) T.outVar)[off k + i.val]'hlen = w' (off k + i.val) := by
        have hlt2 : off k + i.val < (w'.take (off (k + 1))).length := by
          have := hoff_succ k; have := i.isLt; simp; omega
        have := congrArg (fun l => l[off k + i.val]?) hp
        simp only [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hlt2,
          Option.some.injEq] at this
        simpa using this
      have hlen' : off k + i.val < (runVal us k T.outVar ++ chunk k).length := by
        rw [← hrunVal_succ_out k]; exact hlen
      have hget2 : (runVal us k T.outVar ++ chunk k)[off k + i.val]'hlen' = (chunk k)[i] := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      have heq_l : (runVal us (k + 1) T.outVar)[off k + i.val]'hlen =
          (runVal us k T.outVar ++ chunk k)[off k + i.val]'hlen' := by
        simp [hrunVal_succ_out k]
      rw [← hget2, ← heq_l, hget1]
    let tbl (k : ℕ) (y : Fin T.numVars) : WordSum B.numStates :=
      wordSumOfList B (runVal us k y)
    let qB (k : ℕ) : Fin B.numStates := ρB (off k)
    have hs1 : ∀ k, (evalWordSum B (tbl k) (us k T.outVar).tail).1 (qB k) (qB (k + 1)) = true := by
      intro k
      rw [evalWordSum_eq_wordSumOfList B (runVal us k) (us k T.outVar).tail]
      rw [(wordSumOfList_spec B (chunk k)).1]
      refine ⟨fun i => ρB (off k + i.val), by simp [qB], by simp [qB, hoff_succ k], fun i => ?_⟩
      rw [hchunk_at k i]
      have hadd : off k + (i.val + 1) = off k + i.val + 1 := by omega
      simpa [hadd] using hBtr (off k + i.val)
    have hs2_freq : ∃ᶠ k in atTop,
        (evalWordSum B (tbl k) (us k T.outVar).tail).2 (qB k) (qB (k + 1)) = true := by
      rw [Filter.frequently_atTop] at hBacc ⊢
      intro N
      obtain ⟨p, hp, hpacc⟩ := hBacc (off N)
      have hex : ∃ k, p < off (k + 1) := by
        obtain ⟨n, hn⟩ := hconv.2 (p + 1)
        exact ⟨n, by have := hoff_succ n; change p < off (n + 1); change p + 1 ≤ off n at hn; omega⟩
      let k := Nat.find hex
      have hk_lt : p < off (k + 1) := Nat.find_spec hex
      have hk_le : off k ≤ p := by
        cases hk : k with
        | zero => simp [hoff0]
        | succ k' =>
          have hmin := Nat.find_min hex (by omega : k' < k)
          omega
      have hk_ge : N ≤ k := by
        by_contra hlt
        have hmono : ∀ a b, a ≤ b → off a ≤ off b := by
          intro a b hab
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          clear hab
          induction d with
          | zero => exact le_rfl
          | succ d ih =>
            have hadd : a + (d + 1) = a + d + 1 := by omega
            rw [hadd]; have := hoff_succ (a + d); omega
        have := hmono (k + 1) N (by omega); omega
      refine ⟨k, hk_ge, ?_⟩
      rw [evalWordSum_eq_wordSumOfList B (runVal us k) (us k T.outVar).tail]
      rw [(wordSumOfList_spec B (chunk k)).2]
      refine ⟨fun i => ρB (off k + i.val), by simp [qB], by simp [qB, hoff_succ k], fun i => ?_,
        ⟨p - off k, by have := hoff_succ k; omega⟩, ?_⟩
      · rw [hchunk_at k i]
        have hadd : off k + (i.val + 1) = off k + i.val + 1 := by omega
        simpa [hadd] using hBtr (off k + i.val)
      · have hadd : off k + (p - off k) = p := by omega
        simpa [hadd] using hpacc
    let phStep (k : ℕ) (p : Fin 3) : Fin 3 :=
      if p.val = 1 then
        if (evalWordSum B (tbl k) (us k T.outVar).tail).2 (qB k) (qB (k + 1)) then
          ⟨2, by omega⟩
        else ⟨1, by omega⟩
      else if ss k ∈ T.accept then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let ph : ℕ → Fin 3 := Nat.rec (motive := fun _ => Fin 3) ⟨0, by omega⟩ phStep
    let ρ : ωSequence (PreimageState T.numStates B.numStates T.numVars) :=
      ⟨fun k => (ss k, qB k, tbl k, ph k)⟩
    refine ⟨ρ, ?_, fun k => ?_, ?_⟩
    · simp only [ρ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
        true_implies, wordSumEq_eq_true_iff]
      exact ⟨⟨⟨hrun.start, by change B.init (ρB (off 0)) = true; rw [hoff0]; exact hB0⟩,
        fun _ => rfl⟩, rfl⟩
    · dsimp only
      simp only [ρ, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_finRange, true_implies, wordSumEq_eq_true_iff]
      refine ⟨(ss k, w k, us k, ss (k + 1)), hrun.step k, ⟨⟨⟨rfl, rfl⟩, rfl⟩,
        ⟨fun y => ?_, hs1 k⟩, ?_⟩⟩
      · change wordSumOfList B (runVal us (k + 1) y) = evalWordSum B (tbl k) (us k y)
        rw [runVal_succ, Valuation.apply_var]
        exact (evalWordSum_eq_wordSumOfList B (runVal us k) (us k y)).symm
      · change (phStep k (ph k)).val =
          if (ph k).val = 1 then
            (if (evalWordSum B (tbl k) (us k T.outVar).tail).2 (qB k) (qB (k + 1)) = true
             then 2 else 1)
          else (if ss k ∈ T.accept then 1 else 0)
        dsimp only [phStep]
        split_ifs <;> rfl
    · rw [Filter.frequently_atTop] at hs2_freq ⊢
      intro N
      have hreach1 : ∀ M, ∃ m ≥ M, (ph m).val = 1 ∨ (ph m).val = 2 := by
        intro M
        by_cases hM : (ph M).val = 1 ∨ (ph M).val = 2
        · exact ⟨M, le_rfl, hM⟩
        · obtain ⟨k, hk, hks⟩ := exists_ge_of_mem_infOcc hsacc_inf M
          by_cases hk12 : (ph k).val = 1 ∨ (ph k).val = 2
          · exact ⟨k, hk, hk12⟩
          · refine ⟨k + 1, by omega, Or.inl ?_⟩
            have hne1 : (ph k).val ≠ 1 := fun h => hk12 (Or.inl h)
            have ha : ss k ∈ T.accept := hks ▸ hsacc
            change (phStep k (ph k)).val = 1
            simp [phStep, hne1, ha]
      obtain ⟨m, hmN, hm12⟩ := hreach1 N
      rcases hm12 with hm1 | hm2
      · obtain ⟨k, hkm, hk2⟩ := hs2_freq m
        have hex : ∃ d, (evalWordSum B (tbl (m + d)) (us (m + d) T.outVar).tail).2
            (qB (m + d)) (qB (m + d + 1)) = true :=
          ⟨k - m, by
            have hadd : m + (k - m) = k := by omega
            rw [hadd]; exact hk2⟩
        let d₀ := Nat.find hex
        have hd₀ : (evalWordSum B (tbl (m + d₀)) (us (m + d₀) T.outVar).tail).2
            (qB (m + d₀)) (qB (m + d₀ + 1)) = true := Nat.find_spec hex
        have hstay1 : ∀ j ≤ d₀, (ph (m + j)).val = 1 := by
          intro j
          induction j with
          | zero => intro _; simpa using hm1
          | succ j ih =>
            intro hle
            have hnot : (evalWordSum B (tbl (m + j)) (us (m + j) T.outVar).tail).2
                (qB (m + j)) (qB (m + j + 1)) = false :=
              Bool.eq_false_iff.mpr (Nat.find_min hex (by omega : j < d₀))
            have hprev := ih (by omega)
            have hadd : m + (j + 1) = m + j + 1 := by omega
            rw [hadd]
            change (phStep (m + j) (ph (m + j))).val = 1
            simp [phStep, hprev, hnot]
        refine ⟨m + d₀ + 1, by omega, ?_⟩
        change decide ((phStep (m + d₀) (ph (m + d₀))).val = 2) = true
        simp [phStep, hstay1 d₀ le_rfl, hd₀]
      · exact ⟨m, hmN, by simp [ρ, hm2]⟩

/-- `k`-step iterated computable preimage NBA. -/
@[expose] def preimageNBAIter {a : ℕ} (T : FinNBT a a) (B : FinNBA a) : ℕ → FinNBA a
  | 0 => B
  | k + 1 => preimageNBA T (preimageNBAIter T B k)

theorem preimageNBAIter_lang {a : ℕ} (T : FinNBT a a) (B : FinNBA a) :
    ∀ k, (preimageNBAIter T B k).lang = relPreimage (relPow T.rel k) B.lang := by
  intro k
  induction k with
  | zero => simp [preimageNBAIter, relPow_zero, relPreimage_relId]
  | succ k ih =>
    rw [preimageNBAIter, preimageNBA_lang, ih, relPow_succ_left, relPreimage_relComp]

/-! ### Corollary 1: Decidability of Bounded Model Checking with Regular Relations -/

/-- Bounded regular model checking unsafety predicate for concrete NBAs `Init, Bad` and ω-NBT `T`:
some bad ω-word is reachable from `Init` within `k` applications of `T`. -/
@[expose] def BoundedUnsafeNBA {a : ℕ} (Init Bad : FinNBA a) (T : FinNBT a a) (k : ℕ) : Prop :=
  ∃ j ≤ k, ∃ w' ∈ relImage (relPow T.rel j) Init.lang, w' ∈ Bad.lang

/-- Bounded regular model checking unsafety predicate for concrete DMAs `Init, Bad` and
ω-NBT `T`. -/
@[expose] def BoundedUnsafeDMA {a : ℕ} (Init Bad : FinDMA a) (T : FinNBT a a) (k : ℕ) : Prop :=
  ∃ j ≤ k, ∃ w' ∈ relImage (relPow T.rel j) Init.lang, w' ∈ Bad.lang

/-- Executable Boolean decision procedure for bounded regular model checking on `FinNBA`s. -/
@[expose] def boundedUnsafeNBABool {a : ℕ} (Init Bad : FinNBA a) (T : FinNBT a a) (k : ℕ) : Bool :=
  (List.range (k + 1)).any fun j => !(Init.inter (preimageNBAIter T Bad j)).isEmptyBool

/-- Executable Boolean decision procedure for bounded regular model checking on `FinDMA`s. -/
@[expose] def boundedUnsafeDMABool {a : ℕ} (Init Bad : FinDMA a) (T : FinNBT a a) (k : ℕ) : Bool :=
  boundedUnsafeNBABool Init.toFinNBAComp Bad.toFinNBAComp T k

/-- Exact correctness of `boundedUnsafeNBABool`. -/
theorem boundedUnsafeNBABool_iff {a : ℕ} (Init Bad : FinNBA a) (T : FinNBT a a) (k : ℕ) :
    boundedUnsafeNBABool Init Bad T k = true ↔ BoundedUnsafeNBA Init Bad T k := by
  simp only [boundedUnsafeNBABool, BoundedUnsafeNBA, List.any_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, FinNBA.isEmptyBool_iff, FinNBA.inter_lang,
    preimageNBAIter_lang, ← Set.nonempty_iff_ne_empty, ← exists_mem_relImage_and_iff]
  constructor
  · rintro ⟨j, hj, hne⟩; exact ⟨j, by omega, hne⟩
  · rintro ⟨j, hj, hne⟩; exact ⟨j, by omega, hne⟩

/-- Exact correctness of `boundedUnsafeDMABool`. -/
theorem boundedUnsafeDMABool_iff {a : ℕ} (Init Bad : FinDMA a) (T : FinNBT a a) (k : ℕ) :
    boundedUnsafeDMABool Init Bad T k = true ↔ BoundedUnsafeDMA Init Bad T k := by
  rw [boundedUnsafeDMABool, boundedUnsafeNBABool_iff]
  simp only [BoundedUnsafeNBA, BoundedUnsafeDMA, FinDMA.toFinNBAComp_lang]

/-- **Corollary 1 (`main.tex:986-988`)**: Bounded model checking with regular relations is
decidable (computable `Decidable` instance for `FinNBA` initial/bad sets). -/
instance decidableBoundedUnsafeNBA {a : ℕ} (Init Bad : FinNBA a) (T : FinNBT a a) (k : ℕ) :
    Decidable (BoundedUnsafeNBA Init Bad T k) :=
  decidable_of_iff (boundedUnsafeNBABool Init Bad T k = true)
    (boundedUnsafeNBABool_iff Init Bad T k)

/-- **Corollary 1 (`main.tex:986-988`)**: Bounded model checking with regular relations is
decidable (computable `Decidable` instance for `FinDMA` initial/bad sets). -/
instance decidableBoundedUnsafeDMA {a : ℕ} (Init Bad : FinDMA a) (T : FinNBT a a) (k : ℕ) :
    Decidable (BoundedUnsafeDMA Init Bad T k) :=
  decidable_of_iff (boundedUnsafeDMABool Init Bad T k = true)
    (boundedUnsafeDMABool_iff Init Bad T k)

/-- Single-step `k`-bounded safety (`∀ w' ∈ relImage (relPow T.rel k) Init.lang, w' ∉ Bad.lang`)
is decidable. -/
instance decidableStepSafeNBA {a : ℕ} (Init Bad : FinNBA a) (T : FinNBT a a) (k : ℕ) :
    Decidable (∀ w' ∈ relImage (relPow T.rel k) Init.lang, w' ∉ Bad.lang) :=
  decidable_of_iff ((Init.inter (preimageNBAIter T Bad k)).isEmptyBool = true) (by
    rw [FinNBA.isEmptyBool_iff, FinNBA.inter_lang, preimageNBAIter_lang,
      ← Set.not_nonempty_iff_eq_empty, ← exists_mem_relImage_and_iff]
    push Not; rfl)

end

end Papers.arxiv_1910_09072
