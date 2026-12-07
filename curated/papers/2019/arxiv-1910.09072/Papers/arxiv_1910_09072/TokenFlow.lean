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

public import Papers.arxiv_1910_09072.Defs

/-!
# MSO Combinators and Token-Level Data Flow for Copyless Variable Updates

This module provides reusable MSO formula combinators (`exSetN`, `leFormula`, `finPredFormula`)
and the token-level operational semantics (`evalTokens`, `Flows`, `TokenAtSlot`, `TokenLt`) for
copyless, append-only streaming string transducer variable updates.

## Main definitions

* `exSetN`, `leFormula`, `finPredFormula`: basic MSO combinators over ω-strings.
* `evalTokens`: token-level evaluation of an update ω-sequence, tagging every literal character by
  `(var, rhsSlot, timestamp)`.
* `Flows`, `TokenAtSlot`, `TokenLt`: data-flow reachability and merge-order relations on tokens.

## Main results

* `evalTokens_map_label` and `evalTokens_nodup_disjoint`: token evaluation preserves `runVal` and
  maintains pairwise disjointness under copyless updates.
* `mem_evalTokens_iff_flows`: a token belongs to variable `z` at step `n + 1` iff its creating
  variable flows to `z` by step `n`.
* `appearsBefore_evalTokens_iff`: list order of tokens in `evalTokens` coincides with `TokenLt`.
-/

public section

open Filter Set Cslib

namespace Papers.arxiv_1910_09072

universe u

/-! ### Helper MSO Combinators -/

section MSOHelpers

/-- Wrap `n` existential second-order quantifiers around a formula. -/
def exSetN {A : Type u} :
    ∀ (n : ℕ) {m k : ℕ}, OmegaMSOFormula A m (k + n) → OmegaMSOFormula A m k
  | 0, _, _, φ => φ
  | n + 1, _, _, φ =>
      exSetN n (.exSet (φ.reindex id (Fin.cast (by omega))))

theorem realize_exSetN {A : Type u} (w : ωSequence A) :
    ∀ (n : ℕ) {m k : ℕ} (φ : OmegaMSOFormula A m (k + n))
      (v : Fin m → ℕ) (V : Fin k → Set ℕ),
      (exSetN n φ).Realize w v V ↔
        ∃ W : Fin n → Set ℕ, φ.Realize w v (Fin.append V W)
  | 0, _, _, φ, v, V => by
    simp only [exSetN]
    have happ : ∀ W : Fin 0 → Set ℕ, Fin.append V W = V := by
      intro W
      funext i
      have hi : i = Fin.castAdd 0 i := Fin.ext rfl
      conv_lhs => rw [hi]
      exact Fin.append_left V W i
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      rwa [happ]
    · rintro ⟨W, h⟩
      rwa [happ] at h
  | n + 1, m, k, φ, v, V => by
    simp only [exSetN, realize_exSetN, OmegaMSOFormula.realize_exSet,
      OmegaMSOFormula.realize_reindex]
    constructor
    · rintro ⟨W, S, h⟩
      refine ⟨Fin.snoc W S, ?_⟩
      have hfn : Fin.snoc (Fin.append V W) S ∘
          Fin.cast (by omega : k + (n + 1) = (k + n) + 1) =
          Fin.append V (Fin.snoc W S) := by
        ext i
        refine Fin.addCases ?_ ?_ i
        · intro a
          simp only [Function.comp_apply, Fin.append_left]
          have hc : Fin.cast (by omega : k + (n + 1) = (k + n) + 1) (Fin.castAdd (n + 1) a) =
              (Fin.castAdd n a).castSucc := by ext; simp
          rw [hc, Fin.snoc_castSucc, Fin.append_left]
        · intro b
          refine Fin.lastCases ?_ ?_ b
          · simp only [Function.comp_apply, Fin.append_right, Fin.snoc_last]
            have hc : Fin.cast (by omega : k + (n + 1) = (k + n) + 1)
                (Fin.natAdd k (Fin.last n)) = Fin.last (k + n) := by ext; simp
            rw [hc, Fin.snoc_last]
          · intro b'
            simp only [Function.comp_apply, Fin.append_right, Fin.snoc_castSucc]
            have hc : Fin.cast (by omega : k + (n + 1) = (k + n) + 1)
                (Fin.natAdd k b'.castSucc) = (Fin.natAdd k b').castSucc := by ext; simp
            rw [hc, Fin.snoc_castSucc, Fin.append_right]
      rwa [hfn] at h
    · rintro ⟨W', h⟩
      refine ⟨fun i => W' i.castSucc, W' (Fin.last n), ?_⟩
      have hfn : Fin.snoc (Fin.append V (fun i => W' i.castSucc)) (W' (Fin.last n)) ∘
          Fin.cast (by omega : k + (n + 1) = (k + n) + 1) = Fin.append V W' := by
        ext i
        refine Fin.addCases ?_ ?_ i
        · intro a
          simp only [Function.comp_apply, Fin.append_left]
          have hc : Fin.cast (by omega : k + (n + 1) = (k + n) + 1) (Fin.castAdd (n + 1) a) =
              (Fin.castAdd n a).castSucc := by ext; simp
          rw [hc, Fin.snoc_castSucc, Fin.append_left]
        · intro b
          refine Fin.lastCases ?_ ?_ b
          · simp only [Function.comp_apply, Fin.append_right]
            have hc : Fin.cast (by omega : k + (n + 1) = (k + n) + 1)
                (Fin.natAdd k (Fin.last n)) = Fin.last (k + n) := by ext; simp
            rw [hc, Fin.snoc_last]
          · intro b'
            simp only [Function.comp_apply, Fin.append_right]
            have hc : Fin.cast (by omega : k + (n + 1) = (k + n) + 1)
                (Fin.natAdd k b'.castSucc) = (Fin.natAdd k b').castSucc := by ext; simp
            rw [hc, Fin.snoc_castSucc, Fin.append_right]
      rw [hfn]
      exact h

/-- MSO formula expressing `v x ≤ v y`. -/
def leFormula {A : Type u} {m k : ℕ} (x y : Fin m) : OmegaMSOFormula A m k :=
  OmegaMSOFormula.not (.lt y x)

@[simp]
theorem realize_leFormula {A : Type u} {m k : ℕ} {w : ωSequence A}
    {v : Fin m → ℕ} {V : Fin k → Set ℕ} (x y : Fin m) :
    (leFormula x y : OmegaMSOFormula A m k).Realize w v V ↔ v x ≤ v y := by
  simp [leFormula]

/-- MSO formula expressing that the letter at `v x` satisfies a decidable predicate `P`. -/
noncomputable def finPredFormula {A : Type u} [Fintype A] {m k : ℕ}
    (P : A → Prop) [DecidablePred P] (x : Fin m) : OmegaMSOFormula A m k :=
  .disjList ((Finset.univ : Finset A).toList.filterMap fun a =>
    if P a then some (.letter a x) else none)

theorem realize_finPredFormula {A : Type u} [Fintype A] {m k : ℕ}
    (P : A → Prop) [DecidablePred P] (x : Fin m) (w : ωSequence A)
    (v : Fin m → ℕ) (V : Fin k → Set ℕ) :
    (finPredFormula P x : OmegaMSOFormula A m k).Realize w v V ↔ P (w (v x)) := by
  simp only [finPredFormula, OmegaMSOFormula.realize_disjList, List.mem_filterMap,
    Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨a, ha⟩, hreal⟩
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ha
    rcases ha with ⟨hPa, rfl⟩
    rw [OmegaMSOFormula.realize_letter] at hreal
    rwa [hreal]
  · intro hP
    exact ⟨.letter (w (v x)) x, ⟨w (v x), by simp [hP]⟩, rfl⟩

end MSOHelpers

/-! ### Token-Level Evaluation of Copyless Append-Only Updates -/

section TokenFlow

variable {X B U : Type u}

/-- Maximum right-hand side length + 1 across a finite update alphabet `U` and variable set `X`. -/
def maxRhsBound [Fintype X] [Fintype U] (val : U → VarUpdate X B) : ℕ :=
  1 + ((Finset.univ : Finset (U × X)).sup fun p => (val p.1 p.2).length)

theorem length_lt_maxRhsBound [Fintype X] [Fintype U]
    (val : U → VarUpdate X B) (u : U) (x : X) :
    (val u x).length < maxRhsBound val := by
  have hle : (val u x).length ≤
      (Finset.univ : Finset (U × X)).sup fun p => (val p.1 p.2).length :=
    Finset.le_sup (f := fun p : U × X => (val p.1 p.2).length) (Finset.mem_univ (u, x))
  simp only [maxRhsBound]; omega

private def indexedEntries {α : Type*} {M : ℕ} (l : List α) (hl : l.length < M) :
    List (Fin M × α) :=
  (List.finRange l.length).map fun i => (⟨i.val, lt_trans i.isLt hl⟩, l[i])

private theorem mem_indexedEntries_iff {α : Type*} {M : ℕ} (l : List α) (hl : l.length < M)
    (i : Fin M) (a : α) :
    (i, a) ∈ indexedEntries l hl ↔ ∃ h : i.val < l.length, l[i.val] = a := by
  simp only [indexedEntries, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq, Fin.ext_iff]
  constructor
  · rintro ⟨j, hji, rfl⟩
    refine ⟨hji ▸ j.isLt, ?_⟩
    simp [← hji]
  · rintro ⟨hi, hget⟩
    exact ⟨⟨i.val, hi⟩, rfl, hget⟩

/-- Token-level evaluation of an update sequence `us : ωSequence U`. Each token `(y, i, t)` marks
the literal character `(val (us t) y)[i] = Sum.inr b` created at step `t`. -/
def evalTokens [Fintype X] [Fintype U] (val : U → VarUpdate X B) (us : ωSequence U) :
    ℕ → X → List (X × Fin (maxRhsBound val) × ℕ)
  | 0, _ => []
  | t + 1, y =>
      (indexedEntries (val (us t) y) (length_lt_maxRhsBound val (us t) y)).flatMap fun p =>
        match p.2 with
        | Sum.inl x => evalTokens val us t x
        | Sum.inr _ => [(y, p.1, t)]

@[simp]
theorem evalTokens_zero [Fintype X] [Fintype U] (val : U → VarUpdate X B)
    (us : ωSequence U) (y : X) :
    evalTokens val us 0 y = [] := by
  rfl

/-- Extract the literal character created at copy `(y, i)` and time `t`. -/
def tokenLabel [Fintype X] [Fintype U] (val : U → VarUpdate X B) (us : ωSequence U)
    (y : X) (i : Fin (maxRhsBound val)) (t : ℕ) : Option B :=
  if h : i.val < (val (us t) y).length then
    match (val (us t) y)[i.val] with
    | Sum.inl _ => none
    | Sum.inr b => some b
  else none

theorem tokenLabel_eq_some_iff [Fintype X] [Fintype U] (val : U → VarUpdate X B)
    (us : ωSequence U) (y : X) (i : Fin (maxRhsBound val)) (t : ℕ) (b : B) :
    tokenLabel val us y i t = some b ↔
      ∃ h : i.val < (val (us t) y).length, (val (us t) y)[i.val] = Sum.inr b := by
  unfold tokenLabel
  by_cases hi : i.val < (val (us t) y).length
  · simp only [hi, ↓reduceDIte]
    cases hget : (val (us t) y)[i.val]'hi with
    | inl x => simp [hget]
    | inr b' => simp [hget, eq_comm]
  · simp [hi]

theorem evalTokens_spec [Fintype X] [Fintype U] (val : U → VarUpdate X B)
    (us : ωSequence U) :
    ∀ (t : ℕ) (y : X) (p : X × Fin (maxRhsBound val) × ℕ),
      p ∈ evalTokens val us t y →
        p.2.2 < t ∧ ∃ b : B, tokenLabel val us p.1 p.2.1 p.2.2 = some b
  | 0, _, _, hp => by simp [evalTokens] at hp
  | t + 1, y, p, hp => by
    simp only [evalTokens, List.mem_flatMap] at hp
    rcases hp with ⟨⟨i, sym⟩, hmem, hsub⟩
    obtain ⟨hi, hget⟩ := (mem_indexedEntries_iff _ _ i sym).mp hmem
    cases sym with
    | inl x =>
      obtain ⟨hlt, b, hb⟩ := evalTokens_spec val us t x p hsub
      exact ⟨by omega, b, hb⟩
    | inr b =>
      simp only [List.mem_singleton] at hsub
      subst hsub
      exact ⟨by dsimp only; omega, b, (tokenLabel_eq_some_iff val us y i t b).mpr ⟨hi, hget⟩⟩

theorem evalTokens_map_label [Fintype X] [Fintype U] (val : U → VarUpdate X B)
    (us : ωSequence U) :
    ∀ (t : ℕ) (y : X),
      (evalTokens val us t y).filterMap (fun p => tokenLabel val us p.1 p.2.1 p.2.2) =
        runVal (us.map val) t y
  | 0, _ => rfl
  | t + 1, y => by
    rw [evalTokens, runVal_succ, Valuation.apply]
    change ((indexedEntries (val (us t) y) _).flatMap _).filterMap _ =
      (runVal (us.map val) t).evalWord (val (us t) y)
    have haux : ∀ (l : List (X ⊕ B)) (hl : l.length < maxRhsBound val)
        (hagree : ∀ (i : Fin (maxRhsBound val)) (b : B),
          (i, Sum.inr b) ∈ indexedEntries l hl → tokenLabel val us y i t = some b),
        ((indexedEntries l hl).flatMap fun p =>
            match p.2 with
            | Sum.inl x => evalTokens val us t x
            | Sum.inr _ => [(y, p.1, t)]).filterMap
            (fun p => tokenLabel val us p.1 p.2.1 p.2.2) =
          (runVal (us.map val) t).evalWord l := by
      intro l hl hagree
      have hlen : ∀ (k : ℕ) (hk : k ≤ l.length),
          (((List.finRange l.length).take k).flatMap fun i =>
            match l[i] with
            | Sum.inl x => evalTokens val us t x
            | Sum.inr _ => [(y, ⟨i.val, lt_trans i.isLt hl⟩, t)]).filterMap
            (fun p => tokenLabel val us p.1 p.2.1 p.2.2) =
          (runVal (us.map val) t).evalWord (l.take k) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have hklt : k < l.length := by omega
          rw [List.take_succ_eq_append_getElem (by simpa using hklt),
            List.take_succ_eq_append_getElem hklt, List.flatMap_append, List.filterMap_append,
            Valuation.evalWord_append, ih (by omega)]
          congr 1
          simp only [List.getElem_finRange, List.flatMap_singleton, Fin.getElem_fin, Fin.val_cast]
          cases hsym : l[k] with
          | inl x =>
            simp only [Valuation.evalWord_cons_inl, Valuation.evalWord_nil, List.append_nil]
            exact evalTokens_map_label val us t x
          | inr b =>
            have hmem : (⟨k, lt_trans hklt hl⟩, Sum.inr b) ∈ indexedEntries l hl :=
              (mem_indexedEntries_iff l hl _ _).mpr ⟨hklt, hsym⟩
            simp [Valuation.evalWord_cons_inr, Valuation.evalWord_nil, hagree _ _ hmem]
      have hfull := hlen l.length le_rfl
      simp only [List.take_length,
        List.take_of_length_le (by simp : (List.finRange l.length).length ≤ l.length)] at hfull
      simpa [indexedEntries, List.flatMap_map] using hfull
    exact haux (val (us t) y) (length_lt_maxRhsBound val (us t) y) fun i b hmem => by
      obtain ⟨hi, hget⟩ := (mem_indexedEntries_iff _ _ i (Sum.inr b)).mp hmem
      exact (tokenLabel_eq_some_iff val us y i t b).mpr ⟨hi, hget⟩

theorem evalTokens_length_eq [Fintype X] [Fintype U] (val : U → VarUpdate X B)
    (us : ωSequence U) (t : ℕ) (y : X) :
    (evalTokens val us t y).length = (runVal (us.map val) t y).length := by
  rw [← evalTokens_map_label val us t y]
  have hsome : ∀ p ∈ evalTokens val us t y,
      (tokenLabel val us p.1 p.2.1 p.2.2).isSome := by
    intro p hp
    obtain ⟨_, b, hb⟩ := evalTokens_spec val us t y p hp
    simp [hb]
  generalize evalTokens val us t y = l at hsome ⊢
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have ha := hsome a (List.mem_cons_self ..)
    rcases Option.isSome_iff_exists.mp ha with ⟨b, hb⟩
    simp [hb, ih (fun p hp => hsome p (List.mem_cons_of_mem _ hp))]

private theorem filterMap_getElem_of_isSome {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (_ : ∀ p ∈ l, (f p).isSome) {r : List β} (_ : l.filterMap f = r)
      (j : ℕ) (hj : j < l.length) (hj' : j < r.length),
      f (l[j]'hj) = some (r[j]'hj')
  | [], _, _, _, _, hj, _ => by simp at hj
  | a :: rest, hsome, r, hr, j, hj, hj' => by
    subst hr
    have ha := hsome a (List.mem_cons_self ..)
    rcases Option.isSome_iff_exists.mp ha with ⟨b, hb⟩
    cases j with
    | zero => simp [hb]
    | succ k =>
      simp only [List.filterMap_cons, hb, List.getElem_cons_succ]
      exact filterMap_getElem_of_isSome f rest
        (fun p hp => hsome p (List.mem_cons_of_mem _ hp)) rfl k (by simp at hj; omega)
        (by simp [hb] at hj'; omega)

theorem evalTokens_getElem_label [Fintype X] [Fintype U] (val : U → VarUpdate X B)
    (us : ωSequence U) (t : ℕ) (y : X) (j : ℕ) (hj : j < (evalTokens val us t y).length) :
    tokenLabel val us ((evalTokens val us t y)[j]'hj).1 ((evalTokens val us t y)[j]'hj).2.1
        ((evalTokens val us t y)[j]'hj).2.2 =
      some ((runVal (us.map val) t y)[j]'(by rwa [← evalTokens_length_eq])) := by
  have hsome : ∀ p ∈ evalTokens val us t y,
      (tokenLabel val us p.1 p.2.1 p.2.2).isSome := by
    intro p hp
    obtain ⟨_, b, hb⟩ := evalTokens_spec val us t y p hp
    simp [hb]
  exact filterMap_getElem_of_isSome (fun p => tokenLabel val us p.1 p.2.1 p.2.2)
    (evalTokens val us t y) hsome (evalTokens_map_label val us t y) j hj
    (by rwa [← evalTokens_length_eq])

theorem evalTokens_nodup_disjoint [Fintype X] [Fintype U] (val : U → VarUpdate X B)
    (hcop : ∀ u : U, (val u).IsCopyless) (us : ωSequence U) :
    ∀ t : ℕ, (∀ y : X, (evalTokens val us t y).Nodup) ∧
      (∀ y₁ y₂ : X, y₁ ≠ y₂ → List.Disjoint (evalTokens val us t y₁) (evalTokens val us t y₂))
  | 0 => ⟨fun _ => List.nodup_nil, fun _ _ _ _ h => by simp [evalTokens] at h⟩
  | t + 1 => by
    obtain ⟨ih_nodup, ih_disj⟩ := evalTokens_nodup_disjoint val hcop us t
    let piece : X → Fin (maxRhsBound val) × (X ⊕ B) → List (X × Fin (maxRhsBound val) × ℕ) :=
      fun y p => match p.2 with | Sum.inl x => evalTokens val us t x | Sum.inr _ => [(y, p.1, t)]
    have hpiece_nodup : ∀ y p, (piece y p).Nodup := by
      intro y ⟨i, sym⟩; cases sym with
      | inl x => exact ih_nodup x
      | inr b => exact List.nodup_singleton _
    have hpiece_disj : ∀ (y₁ y₂ : X) (i₁ : Fin (val (us t) y₁).length)
        (i₂ : Fin (val (us t) y₂).length), (y₁ ≠ y₂ ∨ i₁.val ≠ i₂.val) →
        List.Disjoint
          (piece y₁ (⟨i₁.val, lt_trans i₁.isLt (length_lt_maxRhsBound val (us t) y₁)⟩,
            (val (us t) y₁)[i₁]))
          (piece y₂ (⟨i₂.val, lt_trans i₂.isLt (length_lt_maxRhsBound val (us t) y₂)⟩,
            (val (us t) y₂)[i₂])) := by
      intro y₁ y₂ i₁ i₂ hne q hq₁ hq₂
      cases h1 : (val (us t) y₁)[i₁] with
      | inl x₁ =>
        simp only [piece, h1] at hq₁
        cases h2 : (val (us t) y₂)[i₂] with
        | inl x₂ =>
          simp only [piece, h2] at hq₂
          by_cases hx : x₁ = x₂
          · subst hx
            obtain ⟨hy, hi⟩ := hcop (us t) y₁ y₂ i₁ i₂ x₁ h1 h2
            rcases hne with hne | hne
            · exact hne hy
            · exact hne hi
          · exact ih_disj x₁ x₂ hx hq₁ hq₂
        | inr _ =>
          simp only [piece, h2, List.mem_singleton] at hq₂
          have hlt := (evalTokens_spec val us t x₁ q hq₁).1
          rw [hq₂] at hlt; dsimp only at hlt; omega
      | inr _ =>
        simp only [piece, h1, List.mem_singleton] at hq₁
        cases h2 : (val (us t) y₂)[i₂] with
        | inl x₂ =>
          simp only [piece, h2] at hq₂
          have hlt := (evalTokens_spec val us t x₂ q hq₂).1
          rw [hq₁] at hlt; dsimp only at hlt; omega
        | inr _ =>
          simp only [piece, h2, List.mem_singleton] at hq₂
          have heq := hq₁.symm.trans hq₂
          rcases hne with hne | hne
          · exact hne (congrArg Prod.fst heq)
          · exact hne (congrArg (fun r => r.2.1.val) heq)
    constructor
    · intro y
      have heq : evalTokens val us (t + 1) y =
          (List.finRange (val (us t) y).length).flatMap fun i =>
            piece y (⟨i.val, lt_trans i.isLt (length_lt_maxRhsBound val (us t) y)⟩,
              (val (us t) y)[i]) := by
        simp [evalTokens, indexedEntries, List.flatMap_map, piece]
      rw [heq, List.nodup_flatMap]
      refine ⟨fun i _ => hpiece_nodup y _, ?_⟩
      refine (List.nodup_finRange _).pairwise_of_forall_ne fun i₁ _ i₂ _ hne => ?_
      exact hpiece_disj y y i₁ i₂ (Or.inr fun h => hne (Fin.ext h))
    · intro y₁ y₂ hy q hq₁ hq₂
      simp only [evalTokens, List.mem_flatMap] at hq₁ hq₂
      rcases hq₁ with ⟨⟨i₁, s₁⟩, hm₁, hs₁⟩
      rcases hq₂ with ⟨⟨i₂, s₂⟩, hm₂, hs₂⟩
      obtain ⟨hi₁, hg₁⟩ := (mem_indexedEntries_iff _ _ i₁ s₁).mp hm₁
      obtain ⟨hi₂, hg₂⟩ := (mem_indexedEntries_iff _ _ i₂ s₂).mp hm₂
      have h1' : q ∈ piece y₁
          (⟨i₁.val, lt_trans hi₁ (length_lt_maxRhsBound val (us t) y₁)⟩,
            (val (us t) y₁)[(⟨i₁.val, hi₁⟩ : Fin _)]) := by
        simpa [piece, hg₁] using hs₁
      have h2' : q ∈ piece y₂
          (⟨i₂.val, lt_trans hi₂ (length_lt_maxRhsBound val (us t) y₂)⟩,
            (val (us t) y₂)[(⟨i₂.val, hi₂⟩ : Fin _)]) := by
        simpa [piece, hg₂] using hs₂
      exact hpiece_disj y₁ y₂ ⟨i₁.val, hi₁⟩ ⟨i₂.val, hi₂⟩ (Or.inl hy) h1' h2'

theorem evalTokens_prefix_succ [Fintype X] [Fintype U] (val : U → VarUpdate X B)
    (f : X) (happ : ∀ u : U, (val u).IsAppendOnly f) (us : ωSequence U) (t : ℕ) :
    evalTokens val us t f <+: evalTokens val us (t + 1) f := by
  rcases happ (us t) with ⟨w, hw⟩
  have hlen : 0 < (val (us t) f).length := by simp [hw]
  have hhead : (val (us t) f)[0]'hlen = Sum.inl f := by simp [hw]
  have hfr : List.finRange (val (us t) f).length =
      ⟨0, hlen⟩ :: ((List.finRange w.length).map fun j => ⟨j.val + 1, by simp [hw, j.isLt]⟩) := by
    apply List.ext_getElem (by simp [hw])
    intro k hk _
    cases k with
    | zero => simp
    | succ k => simp
  have heq : evalTokens val us (t + 1) f =
      evalTokens val us t f ++
      ((List.finRange w.length).flatMap fun j =>
        let i : Fin (val (us t) f).length := ⟨j.val + 1, by simp [hw, j.isLt]⟩
        match (val (us t) f)[i] with
        | Sum.inl x => evalTokens val us t x
        | Sum.inr _ =>
            [(f, ⟨i.val, lt_trans i.isLt (length_lt_maxRhsBound val (us t) f)⟩, t)]) := by
    simp only [evalTokens, indexedEntries, List.flatMap_map]
    rw [hfr, List.flatMap_cons]
    simp [hhead, List.flatMap_map]
  rw [heq]
  exact List.prefix_append _ _

theorem evalTokens_prefix_le [Fintype X] [Fintype U] (val : U → VarUpdate X B)
    (f : X) (happ : ∀ u : U, (val u).IsAppendOnly f) (us : ωSequence U)
    {a b : ℕ} (hab : a ≤ b) :
    evalTokens val us a f <+: evalTokens val us b f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => exact List.prefix_rfl
  | succ d ih => exact ih.trans (evalTokens_prefix_succ val f happ us (a + d))

/-- Semantic data-flow relation: variable `x` after step `t₁` flows into variable `y` after step
`t₂`. -/
@[expose] def Flows (val : U → VarUpdate X B) (us : ωSequence U)
    (t₁ : ℕ) (x : X) (t₂ : ℕ) (y : X) : Prop :=
  t₁ ≤ t₂ ∧ ∃ path : ℕ → X, path t₁ = x ∧ path t₂ = y ∧
    ∀ r, t₁ ≤ r → r < t₂ → Sum.inl (path r) ∈ val (us (r + 1)) (path (r + 1))

theorem flows_refl (val : U → VarUpdate X B) (us : ωSequence U) (t : ℕ) (x : X) :
    Flows val us t x t x :=
  ⟨le_rfl, fun _ => x, rfl, rfl, fun _ h1 h2 => by omega⟩

theorem flows_step (val : U → VarUpdate X B) (us : ωSequence U)
    {t₁ t₂ : ℕ} {x y z : X} (hf : Flows val us t₁ x t₂ y)
    (hmem : Sum.inl y ∈ val (us (t₂ + 1)) z) :
    Flows val us t₁ x (t₂ + 1) z := by
  classical
  rcases hf with ⟨hle, path, h1, h2, htr⟩
  refine ⟨by omega, fun r => if r ≤ t₂ then path r else z, ?_, ?_, ?_⟩
  · simp [hle, h1]
  · simp
  · intro r hr1 hr2
    by_cases hrt : r < t₂
    · simp only [show r ≤ t₂ by omega, show r + 1 ≤ t₂ by omega, ↓reduceIte]
      exact htr r hr1 hrt
    · have hreq : r = t₂ := by omega
      subst hreq
      simp only [le_refl, ↓reduceIte, show ¬ r + 1 ≤ r by omega, h2]
      exact hmem

theorem flows_unique (val : U → VarUpdate X B)
    (hcop : ∀ u : U, (val u).IsCopyless) (us : ωSequence U)
    {t₁ t₂ : ℕ} {x y₁ y₂ : X}
    (h1 : Flows val us t₁ x t₂ y₁) (h2 : Flows val us t₁ x t₂ y₂) :
    y₁ = y₂ := by
  rcases h1 with ⟨hle, p1, ha1, hb1, ht1⟩
  rcases h2 with ⟨_, p2, ha2, hb2, ht2⟩
  have hpath : ∀ d, t₁ + d ≤ t₂ → p1 (t₁ + d) = p2 (t₁ + d) := by
    intro d hd
    induction d with
    | zero => simpa using ha1.trans ha2.symm
    | succ d ih =>
      have heq := ih (by omega)
      have hm1 := ht1 (t₁ + d) (by omega) (by omega)
      have hm2 := ht2 (t₁ + d) (by omega) (by omega)
      rw [heq] at hm1
      obtain ⟨i₁, hi₁, hg₁⟩ := List.getElem_of_mem hm1
      obtain ⟨i₂, hi₂, hg₂⟩ := List.getElem_of_mem hm2
      exact (hcop (us (t₁ + d + 1)) _ _ ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ _ hg₁ hg₂).1
  have := hpath (t₂ - t₁) (by omega)
  rwa [show t₁ + (t₂ - t₁) = t₂ by omega, hb1, hb2] at this

theorem flows_split (val : U → VarUpdate X B) (us : ωSequence U)
    {t₁ t₂ t₃ : ℕ} {x z : X} (hf : Flows val us t₁ x t₃ z) (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) :
    ∃ y : X, Flows val us t₁ x t₂ y ∧ Flows val us t₂ y t₃ z := by
  rcases hf with ⟨_, path, h1, h2, htr⟩
  exact ⟨path t₂, ⟨h12, path, h1, rfl, fun r hr1 hr2 => htr r hr1 (by omega)⟩,
    ⟨h23, path, rfl, h2, fun r hr1 hr2 => htr r (by omega) hr2⟩⟩

theorem mem_evalTokens_iff_flows [Fintype X] [Fintype U] (val : U → VarUpdate X B)
    (us : ωSequence U) :
    ∀ (n : ℕ) (z : X) (y : X) (i : Fin (maxRhsBound val)) (t : ℕ),
      (y, i, t) ∈ evalTokens val us (n + 1) z ↔
        (∃ b, tokenLabel val us y i t = some b) ∧ Flows val us t y n z
  | 0, z, y, i, t => by
    simp only [evalTokens, List.mem_flatMap]
    constructor
    · rintro ⟨⟨j, sym⟩, hmem, hsub⟩
      obtain ⟨hj, hget⟩ := (mem_indexedEntries_iff _ _ j sym).mp hmem
      cases sym with
      | inl _ => simp at hsub
      | inr b =>
        simp only [List.mem_singleton, Prod.mk.injEq] at hsub
        rcases hsub with ⟨rfl, rfl, rfl⟩
        exact ⟨⟨b, (tokenLabel_eq_some_iff val us y i 0 b).mpr ⟨hj, hget⟩⟩,
          flows_refl val us 0 y⟩
    · rintro ⟨⟨b, hb⟩, hle, path, h1, h2, _⟩
      have ht0 : t = 0 := by omega
      subst ht0
      have hyz : y = z := h1.symm.trans h2
      subst hyz
      obtain ⟨hi, hget⟩ := (tokenLabel_eq_some_iff val us y i 0 b).mp hb
      exact ⟨(i, Sum.inr b), (mem_indexedEntries_iff _ _ i _).mpr ⟨hi, hget⟩, by simp⟩
  | n + 1, z, y, i, t => by
    simp only [evalTokens, List.mem_flatMap]
    constructor
    · rintro ⟨⟨j, sym⟩, hmem, hsub⟩
      obtain ⟨hj, hget⟩ := (mem_indexedEntries_iff _ _ j sym).mp hmem
      cases sym with
      | inl x =>
        obtain ⟨hlab, hf⟩ := (mem_evalTokens_iff_flows val us n x y i t).mp hsub
        exact ⟨hlab, flows_step val us hf (hget ▸ List.getElem_mem hj)⟩
      | inr b =>
        simp only [List.mem_singleton, Prod.mk.injEq] at hsub
        rcases hsub with ⟨rfl, rfl, rfl⟩
        exact ⟨⟨b, (tokenLabel_eq_some_iff val us y i (n + 1) b).mpr ⟨hj, hget⟩⟩,
          flows_refl val us (n + 1) y⟩
    · rintro ⟨⟨b, hb⟩, hle, path, h1, h2, htr⟩
      by_cases hteq : t = n + 1
      · subst hteq
        have hyz : y = z := h1.symm.trans h2
        subst hyz
        obtain ⟨hi, hget⟩ := (tokenLabel_eq_some_iff val us y i (n + 1) b).mp hb
        exact ⟨(i, Sum.inr b), (mem_indexedEntries_iff _ _ i _).mpr ⟨hi, hget⟩, by simp⟩
      · have hlt : t ≤ n := by omega
        have hstep := htr n hlt (by omega)
        rw [h2] at hstep
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hstep
        refine ⟨(⟨k, lt_trans hk (length_lt_maxRhsBound val (us (n + 1)) z)⟩, Sum.inl (path n)),
          (mem_indexedEntries_iff _ _ _ _).mpr ⟨hk, hget⟩, ?_⟩
        exact (mem_evalTokens_iff_flows val us n (path n) y i t).mpr
          ⟨⟨b, hb⟩, hlt, path, h1, rfl, fun r hr1 hr2 => htr r hr1 (by omega)⟩

/-- Token `p` enters slot `k` of `val (us r) w` at step `r`. -/
@[expose] def TokenAtSlot [Fintype X] [Fintype U] (val : U → VarUpdate X B) (us : ωSequence U)
    (p : X × Fin (maxRhsBound val) × ℕ) (r : ℕ) (w : X) (k : ℕ) : Prop :=
  ∃ h : k < (val (us r) w).length,
    match (val (us r) w)[k] with
    | Sum.inl x => 0 < r ∧ Flows val us p.2.2 p.1 (r - 1) x
    | Sum.inr _ => p.2.2 = r ∧ p.1 = w ∧ p.2.1.val = k

theorem tokenAtSlot_flows [Fintype X] [Fintype U] (val : U → VarUpdate X B)
    (us : ωSequence U) {p : X × Fin (maxRhsBound val) × ℕ} {r : ℕ} {w : X} {k : ℕ}
    (hs : TokenAtSlot val us p r w k) :
    Flows val us p.2.2 p.1 r w := by
  rcases hs with ⟨hk, hmatch⟩
  cases hget : (val (us r) w)[k]'hk with
  | inl x =>
    simp only [hget] at hmatch
    have hstep := flows_step val us hmatch.2 (by
      rw [show r - 1 + 1 = r by omega]
      exact hget ▸ List.getElem_mem hk)
    rwa [show r - 1 + 1 = r by omega] at hstep
  | inr _ =>
    simp only [hget] at hmatch
    rcases hmatch with ⟨ht, hw, _⟩
    rw [ht, hw]
    exact flows_refl val us r w

/-- Strict order on tokens defined via first merge step `r` and slot order `k₁ < k₂`. -/
@[expose] def TokenLt [Fintype X] [Fintype U] (val : U → VarUpdate X B) (us : ωSequence U)
    (p₁ p₂ : X × Fin (maxRhsBound val) × ℕ) : Prop :=
  ∃ r w k₁ k₂, k₁ < k₂ ∧ TokenAtSlot val us p₁ r w k₁ ∧ TokenAtSlot val us p₂ r w k₂

private theorem tokenAtSlot_not_same_prev [Fintype X] [Fintype U] (val : U → VarUpdate X B)
    (hcop : ∀ u : U, (val u).IsCopyless) (us : ωSequence U)
    {p₁ p₂ : X × Fin (maxRhsBound val) × ℕ} {r r' : ℕ} {w w' : X} {k₁ k₂ : ℕ}
    (h1 : TokenAtSlot val us p₁ r w k₁) (h2 : TokenAtSlot val us p₂ r w k₂) (hne : k₁ ≠ k₂)
    (hf1' : Flows val us p₁.2.2 p₁.1 r' w') (hf2' : Flows val us p₂.2.2 p₂.1 r' w') :
    r ≤ r' := by
  by_contra hlt
  have hlt' : r' < r := by omega
  rcases h1 with ⟨hk₁, hm₁⟩
  rcases h2 with ⟨hk₂, hm₂⟩
  cases hg₁ : (val (us r) w)[k₁]'hk₁ with
  | inr _ =>
    simp only [hg₁] at hm₁
    have := hf1'.1; omega
  | inl x₁ =>
    simp only [hg₁] at hm₁
    cases hg₂ : (val (us r) w)[k₂]'hk₂ with
    | inr _ =>
      simp only [hg₂] at hm₂
      have := hf2'.1; omega
    | inl x₂ =>
      simp only [hg₂] at hm₂
      obtain ⟨y₁, hy₁a, hy₁b⟩ := flows_split val us hm₁.2 hf1'.1 (by omega : r' ≤ r - 1)
      obtain ⟨y₂, hy₂a, hy₂b⟩ := flows_split val us hm₂.2 hf2'.1 (by omega : r' ≤ r - 1)
      have hw1 : y₁ = w' := flows_unique val hcop us hy₁a hf1'
      have hw2 : y₂ = w' := flows_unique val hcop us hy₂a hf2'
      subst hw1; subst hw2
      have hx : x₁ = x₂ := flows_unique val hcop us hy₁b hy₂b
      subst hx
      exact hne (hcop (us r) w w ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ x₁ hg₁ hg₂).2

private theorem tokenAtSlot_unique [Fintype X] [Fintype U] (val : U → VarUpdate X B)
    (hcop : ∀ u : U, (val u).IsCopyless) (us : ωSequence U)
    {p : X × Fin (maxRhsBound val) × ℕ} {r : ℕ} {w : X} {k₁ k₂ : ℕ}
    (h1 : TokenAtSlot val us p r w k₁) (h2 : TokenAtSlot val us p r w k₂) :
    k₁ = k₂ := by
  rcases h1 with ⟨hk₁, hm₁⟩
  rcases h2 with ⟨hk₂, hm₂⟩
  cases hg₁ : (val (us r) w)[k₁]'hk₁ with
  | inl x₁ =>
    simp only [hg₁] at hm₁
    cases hg₂ : (val (us r) w)[k₂]'hk₂ with
    | inl x₂ =>
      simp only [hg₂] at hm₂
      have hx : x₁ = x₂ := flows_unique val hcop us hm₁.2 hm₂.2
      subst hx
      exact (hcop (us r) w w ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ x₁ hg₁ hg₂).2
    | inr _ =>
      simp only [hg₂] at hm₂
      have := hm₁.2.1; omega
  | inr _ =>
    simp only [hg₁] at hm₁
    cases hg₂ : (val (us r) w)[k₂]'hk₂ with
    | inl x₂ =>
      simp only [hg₂] at hm₂
      have := hm₂.2.1; omega
    | inr _ =>
      simp only [hg₂] at hm₂
      exact hm₁.2.2.symm.trans hm₂.2.2

theorem tokenLt_asymm [Fintype X] [Fintype U] (val : U → VarUpdate X B)
    (hcop : ∀ u : U, (val u).IsCopyless) (us : ωSequence U)
    {p₁ p₂ : X × Fin (maxRhsBound val) × ℕ} :
    TokenLt val us p₁ p₂ → ¬ TokenLt val us p₂ p₁ := by
  rintro ⟨r, w, k₁, k₂, hlt, hs1, hs2⟩ ⟨r', w', j₂, j₁, hlt', ht2, ht1⟩
  have hle1 : r ≤ r' := tokenAtSlot_not_same_prev val hcop us hs1 hs2 (by omega)
    (tokenAtSlot_flows val us ht1) (tokenAtSlot_flows val us ht2)
  have hle2 : r' ≤ r := tokenAtSlot_not_same_prev val hcop us ht2 ht1 (by omega)
    (tokenAtSlot_flows val us hs2) (tokenAtSlot_flows val us hs1)
  have hr : r = r' := by omega
  subst hr
  have hw : w = w' := flows_unique val hcop us (tokenAtSlot_flows val us hs1)
    (tokenAtSlot_flows val us ht1)
  subst hw
  have hk1 : k₁ = j₁ := tokenAtSlot_unique val hcop us hs1 ht1
  have hk2 : k₂ = j₂ := tokenAtSlot_unique val hcop us hs2 ht2
  omega

/-- Relative list order: `p₁` occurs strictly before `p₂` in list `l`. -/
@[expose] def AppearsBefore {α : Type*} (l : List α) (p₁ p₂ : α) : Prop :=
  ∃ (a b : ℕ) (ha : a < l.length) (hb : b < l.length), a < b ∧ l[a] = p₁ ∧ l[b] = p₂

private theorem appearsBefore_flatMap_iff {α β : Type*} (f : α → List β) (l : List α)
    (hdisj : l.Pairwise fun x y => List.Disjoint (f x) (f y))
    (p₁ p₂ : β) :
    AppearsBefore (l.flatMap f) p₁ p₂ ↔
      (∃ (i : ℕ) (hi : i < l.length), AppearsBefore (f l[i]) p₁ p₂) ∨
      (∃ (i₁ i₂ : ℕ) (h₁ : i₁ < l.length) (h₂ : i₂ < l.length),
        i₁ < i₂ ∧ p₁ ∈ f l[i₁] ∧ p₂ ∈ f l[i₂]) := by
  induction l with
  | nil =>
    constructor
    · rintro ⟨a, _, ha, _, _, _, _⟩; simp at ha
    · rintro (⟨i, hi, _⟩ | ⟨i₁, _, h₁, _, _, _, _⟩)
      · simp at hi
      · simp at h₁
  | cons a rest ih =>
    rw [List.pairwise_cons] at hdisj
    simp only [List.flatMap_cons]
    constructor
    · rintro ⟨x, y, hx, hy, hxy, hgx, hgy⟩
      simp only [List.length_append] at hx hy
      by_cases hx1 : x < (f a).length
      · by_cases hy1 : y < (f a).length
        · left
          refine ⟨0, by simp, x, y, hx1, hy1, hxy, ?_, ?_⟩
          · simpa [List.getElem_append_left hx1] using hgx
          · simpa [List.getElem_append_left hy1] using hgy
        · right
          have hy' : y - (f a).length < (rest.flatMap f).length := by omega
          have hp₂ : p₂ ∈ rest.flatMap f := by
            rw [← hgy, List.getElem_append_right (Nat.not_lt.mp hy1)]
            exact List.getElem_mem hy'
          rw [List.mem_flatMap] at hp₂
          rcases hp₂ with ⟨b, hb, hp₂b⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
          have hp₁ : p₁ ∈ f a := by
            rw [← hgx, List.getElem_append_left hx1]; exact List.getElem_mem hx1
          exact ⟨0, j + 1, by simp, by simp [hj], by omega, hp₁, hp₂b⟩
      · have hy1 : ¬ y < (f a).length := by omega
        have hx' : x - (f a).length < (rest.flatMap f).length := by omega
        have hy' : y - (f a).length < (rest.flatMap f).length := by omega
        have hab : AppearsBefore (rest.flatMap f) p₁ p₂ :=
          ⟨x - (f a).length, y - (f a).length, hx', hy', by omega,
            by simpa [List.getElem_append_right (Nat.not_lt.mp hx1)] using hgx,
            by simpa [List.getElem_append_right (Nat.not_lt.mp hy1)] using hgy⟩
        rcases (ih hdisj.2).mp hab with ⟨i, hi, hbefore⟩ | ⟨i₁, i₂, h₁, h₂, hlt, hm₁, hm₂⟩
        · exact Or.inl ⟨i + 1, by simp [hi], hbefore⟩
        · exact Or.inr ⟨i₁ + 1, i₂ + 1, by simp [h₁], by simp [h₂], by omega, hm₁, hm₂⟩
    · rintro (⟨i, hi, hbefore⟩ | ⟨i₁, i₂, h₁, h₂, hlt, hm₁, hm₂⟩)
      · cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hbefore
          rcases hbefore with ⟨x, y, hx, hy, hxy, hgx, hgy⟩
          exact ⟨x, y, by simp only [List.length_append]; omega,
            by simp only [List.length_append]; omega, hxy,
            by simpa [List.getElem_append_left hx] using hgx,
            by simpa [List.getElem_append_left hy] using hgy⟩
        | succ k =>
          have hk : k < rest.length := by simp at hi; omega
          simp only [List.getElem_cons_succ] at hbefore
          obtain ⟨x, y, hx, hy, hxy, hgx, hgy⟩ := (ih hdisj.2).mpr (Or.inl ⟨k, hk, hbefore⟩)
          exact ⟨(f a).length + x, (f a).length + y,
            by simp only [List.length_append]; omega,
            by simp only [List.length_append]; omega, by omega,
            by simpa [List.getElem_append_right (by omega : (f a).length ≤ (f a).length + x)]
              using hgx,
            by simpa [List.getElem_append_right (by omega : (f a).length ≤ (f a).length + y)]
              using hgy⟩
      · cases i₁ with
        | zero =>
          cases i₂ with
          | zero => omega
          | succ k₂ =>
            have hk₂ : k₂ < rest.length := by simp at h₂; omega
            simp only [List.getElem_cons_zero] at hm₁
            simp only [List.getElem_cons_succ] at hm₂
            obtain ⟨x, hx, hgx⟩ := List.getElem_of_mem hm₁
            have hp₂ : p₂ ∈ rest.flatMap f :=
              List.mem_flatMap.mpr ⟨rest[k₂], List.getElem_mem hk₂, hm₂⟩
            obtain ⟨y, hy, hgy⟩ := List.getElem_of_mem hp₂
            exact ⟨x, (f a).length + y,
              by simp only [List.length_append]; omega,
              by simp only [List.length_append]; omega, by omega,
              by simpa [List.getElem_append_left hx] using hgx,
              by simpa [List.getElem_append_right (by omega : (f a).length ≤ (f a).length + y)]
                using hgy⟩
        | succ k₁ =>
          cases i₂ with
          | zero => omega
          | succ k₂ =>
            have hk₁ : k₁ < rest.length := by simp at h₁; omega
            have hk₂ : k₂ < rest.length := by simp at h₂; omega
            simp only [List.getElem_cons_succ] at hm₁ hm₂
            obtain ⟨x, y, hx, hy, hxy, hgx, hgy⟩ :=
              (ih hdisj.2).mpr (Or.inr ⟨k₁, k₂, hk₁, hk₂, by omega, hm₁, hm₂⟩)
            exact ⟨(f a).length + x, (f a).length + y,
              by simp only [List.length_append]; omega,
              by simp only [List.length_append]; omega, by omega,
              by simpa [List.getElem_append_right (by omega : (f a).length ≤ (f a).length + x)]
                using hgx,
              by simpa [List.getElem_append_right (by omega : (f a).length ≤ (f a).length + y)]
                using hgy⟩

private theorem appearsBefore_imp_tokenLt [Fintype X] [Fintype U] (val : U → VarUpdate X B)
    (hcop : ∀ u : U, (val u).IsCopyless) (us : ωSequence U) :
    ∀ (n : ℕ) (z : X) (p₁ p₂ : X × Fin (maxRhsBound val) × ℕ),
      AppearsBefore (evalTokens val us (n + 1) z) p₁ p₂ → TokenLt val us p₁ p₂
  | n, z, p₁, p₂, hab => by
    let piece : Fin (val (us n) z).length → List (X × Fin (maxRhsBound val) × ℕ) :=
      fun j => match (val (us n) z)[j.val]'j.isLt with
        | Sum.inl x => evalTokens val us n x
        | Sum.inr _ => [(z, ⟨j.val, lt_trans j.isLt (length_lt_maxRhsBound val (us n) z)⟩, n)]
    have heval : evalTokens val us (n + 1) z =
        (List.finRange (val (us n) z).length).flatMap piece := by
      simp [evalTokens, indexedEntries, List.flatMap_map, piece]
    have hdisj_piece : (List.finRange (val (us n) z).length).Pairwise
        fun i₁ i₂ => List.Disjoint (piece i₁) (piece i₂) := by
      refine (List.nodup_finRange _).pairwise_of_forall_ne fun i₁ _ i₂ _ hne q hq₁ hq₂ => ?_
      cases h1 : (val (us n) z)[i₁.val]'i₁.isLt with
      | inl x₁ =>
        simp only [piece, h1] at hq₁
        cases h2 : (val (us n) z)[i₂.val]'i₂.isLt with
        | inl x₂ =>
          simp only [piece, h2] at hq₂
          by_cases hx : x₁ = x₂
          · subst hx; exact hne (Fin.ext (hcop (us n) z z i₁ i₂ x₁ h1 h2).2)
          · exact (evalTokens_nodup_disjoint val hcop us n).2 x₁ x₂ hx hq₁ hq₂
        | inr _ =>
          simp only [piece, h2, List.mem_singleton] at hq₂
          have hlt := (evalTokens_spec val us n x₁ q hq₁).1
          rw [hq₂] at hlt; dsimp only at hlt; omega
      | inr _ =>
        simp only [piece, h1, List.mem_singleton] at hq₁
        cases h2 : (val (us n) z)[i₂.val]'i₂.isLt with
        | inl x₂ =>
          simp only [piece, h2] at hq₂
          have hlt := (evalTokens_spec val us n x₂ q hq₂).1
          rw [hq₁] at hlt; dsimp only at hlt; omega
        | inr _ =>
          simp only [piece, h2, List.mem_singleton] at hq₂
          exact hne (Fin.ext (congrArg (fun r => r.2.1.val) (hq₁.symm.trans hq₂)))
    rw [heval, appearsBefore_flatMap_iff piece _ hdisj_piece] at hab
    rcases hab with ⟨j, hj, hbefore⟩ | ⟨j₁, j₂, hj₁, hj₂, hlt, hm₁, hm₂⟩
    · have hj' : j < (val (us n) z).length := by simpa using hj
      simp only [List.getElem_finRange, piece, Fin.val_cast] at hbefore
      cases hsym : (val (us n) z)[j]'hj' with
      | inr _ =>
        simp only [hsym] at hbefore
        rcases hbefore with ⟨a, b', ha, hb', hab, _, _⟩
        simp at ha hb'; omega
      | inl x =>
        simp only [hsym] at hbefore
        cases n with
        | zero =>
          rcases hbefore with ⟨a, _, ha, _, _, _, _⟩; simp at ha
        | succ m =>
          exact appearsBefore_imp_tokenLt val hcop us m x p₁ p₂ hbefore
    · have hj₁' : j₁ < (val (us n) z).length := by simpa using hj₁
      have hj₂' : j₂ < (val (us n) z).length := by simpa using hj₂
      simp only [List.getElem_finRange] at hm₁ hm₂
      have hslot : ∀ (j : ℕ) (hj : j < (val (us n) z).length)
          (p : X × Fin (maxRhsBound val) × ℕ),
          p ∈ piece ⟨j, hj⟩ → TokenAtSlot val us p n z j := by
        intro j hj p hp
        refine ⟨hj, ?_⟩
        cases hsym : (val (us n) z)[j]'hj with
        | inl x =>
          simp only [piece, hsym] at hp
          cases n with
          | zero => simp [evalTokens] at hp
          | succ m =>
            exact ⟨by omega, ((mem_evalTokens_iff_flows val us m x p.1 p.2.1 p.2.2).mp hp).2⟩
        | inr _ =>
          simp only [piece, hsym, List.mem_singleton] at hp
          rw [hp]; exact ⟨rfl, rfl, rfl⟩
      exact ⟨n, z, j₁, j₂, hlt, hslot j₁ hj₁' p₁ hm₁, hslot j₂ hj₂' p₂ hm₂⟩

theorem appearsBefore_evalTokens_iff [Fintype X] [Fintype U] (val : U → VarUpdate X B)
    (hcop : ∀ u : U, (val u).IsCopyless) (us : ωSequence U)
    (n : ℕ) (z : X) {p₁ p₂ : X × Fin (maxRhsBound val) × ℕ}
    (hp₁ : p₁ ∈ evalTokens val us (n + 1) z) (hp₂ : p₂ ∈ evalTokens val us (n + 1) z) :
    AppearsBefore (evalTokens val us (n + 1) z) p₁ p₂ ↔ TokenLt val us p₁ p₂ := by
  constructor
  · exact appearsBefore_imp_tokenLt val hcop us n z p₁ p₂
  · intro htok
    obtain ⟨a, ha, hga⟩ := List.getElem_of_mem hp₁
    obtain ⟨b, hb, hgb⟩ := List.getElem_of_mem hp₂
    by_cases hlt : a < b
    · exact ⟨a, b, ha, hb, hlt, hga, hgb⟩
    · by_cases heq : a = b
      · subst heq
        have hp : p₁ = p₂ := hga.symm.trans hgb
        subst hp
        exact absurd htok (tokenLt_asymm val hcop us htok)
      · have hrev : AppearsBefore (evalTokens val us (n + 1) z) p₂ p₁ :=
          ⟨b, a, hb, ha, by omega, hgb, hga⟩
        exact absurd (appearsBefore_imp_tokenLt val hcop us n z p₂ p₁ hrev)
          (tokenLt_asymm val hcop us htok)

end TokenFlow

end Papers.arxiv_1910_09072
