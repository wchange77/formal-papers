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

import Mathlib.Algebra.BigOperators.Fin
import Papers.arxiv_1910_09072.BuchiMuller

/-!
# Linear-Size Single-Token Domain NBA for Concrete ω-NBTs

This module constructs `domainNBA T : FinNBA a` for any concrete copyless append-only ω-NBT
`T : FinNBT a b`. Using single-token tracking on `Fin T.numStates × Option (Fin T.numVars) × Fin 3`
(`3 · |S| · (|X| + 1)` states — linear rather than exponential in `|X|`), `domainNBA T` recognizes
the exact domain `relDom T.rel`. This keeps the PSPACE type-checking proof (`Theorem 2`) strictly
within polynomial space.

## Main definitions
- `Papers.arxiv_1910_09072.domainNBA`: `3 · |S| · (|X| + 1)`-state NBA for `relDom T.rel`.

## Main results
- `Papers.arxiv_1910_09072.domainNBA_lang`: `(domainNBA T).lang = relDom T.rel`.
-/

namespace Papers.arxiv_1910_09072

open Cslib Filter

public section

/-- Number of states of `domainNBA T`: `3 * |S| * (|X| + 1)`. -/
@[expose] def domainNumStates {a b : ℕ} (T : FinNBT a b) : ℕ :=
  T.numStates * (T.numVars + 1) * 3

/-- Explicit arithmetic equivalence encoding `(st, tok, ph) : Fin s × Option (Fin x) × Fin 3` into
`Fin (s * (x + 1) * 3)`. -/
@[expose] def domainStateEquiv (s x : ℕ) :
    (Fin s × Option (Fin x) × Fin 3) ≃ Fin (s * (x + 1) * 3) :=
  let optEquiv : Option (Fin x) ≃ Fin (x + 1) :=
    { toFun := fun o => match o with
        | none => ⟨0, Nat.succ_pos _⟩
        | some v => ⟨v.val + 1, by omega⟩
      invFun := fun k => if h : k.val = 0 then none else some ⟨k.val - 1, by omega⟩
      left_inv := fun o => by cases o <;> simp
      right_inv := fun k => by
        cases hk : k.val with
        | zero => exact Fin.ext (by simp [hk])
        | succ m => exact Fin.ext (by simp [hk]) }
  (Equiv.prodAssoc _ _ _).symm.trans
    (((Equiv.refl (Fin s)).prodCongr optEquiv |>.trans finProdFinEquiv).prodCongr
      (Equiv.refl (Fin 3)) |>.trans finProdFinEquiv)

/-- Single-token tracking step predicate for `domainNBA T`. -/
@[expose] def domainStepPred {a b : ℕ} (T : FinNBT a b)
    (st : Fin T.numStates) (tok : Option (Fin T.numVars)) (ph : Fin 3)
    (c : Fin a) (st' : Fin T.numStates) (tok' : Option (Fin T.numVars)) (ph' : Fin 3) : Bool :=
  T.trans.any fun tr =>
    decide (tr.1 = st) && decide (tr.2.1 = c) && decide (tr.2.2.2 = st') &&
    let u := tr.2.2.1
    let tail := (u T.outVar).tail
    if ph.val = 1 then
      match tok with
      | none =>
          (tail.any fun sym => sym.isRight) && decide (tok' = none) && decide (ph'.val = 2) ||
          (List.finRange T.numVars).any (fun y =>
            decide (y ≠ T.outVar) && (u y).any (fun sym => sym.isRight) &&
            decide (tok' = some y) && decide (ph'.val = 1)) ||
          (decide (tok' = none) && decide (ph'.val = 1))
      | some v =>
          (tail.any fun sym => decide (sym = Sum.inl v)) &&
            decide (tok' = none) && decide (ph'.val = 2) ||
          (List.finRange T.numVars).any (fun y =>
            decide (y ≠ T.outVar) && (u y).any (fun sym => decide (sym = Sum.inl v)) &&
            decide (tok' = some y) && decide (ph'.val = 1))
    else
      decide (tok = none) && decide (tok' = none) &&
        decide (ph'.val = if st ∈ T.accept then 1 else 0)

/-- Linear-size (`3 · |S| · (|X| + 1)`) single-token tracking NBA recognizing `relDom T.rel`. -/
@[expose] def domainNBA {a b : ℕ} (T : FinNBT a b) : FinNBA a :=
  FinNBA.ofEquiv (domainStateEquiv T.numStates T.numVars)
    (fun s => decide (s.1 ∈ T.init) && decide (s.2.1 = none) && decide (s.2.2.val = 0))
    (fun s c s' => domainStepPred T s.1 s.2.1 s.2.2 c s'.1 s'.2.1 s'.2.2)
    (fun s => decide (s.2.2.val = 2))

theorem domainNumStates_eq {a b : ℕ} (T : FinNBT a b) :
    domainNumStates T = T.numStates * (T.numVars + 1) * 3 := rfl

theorem domainStateEquiv_symm_vals {s x : ℕ} (q : Fin (s * (x + 1) * 3)) :
    let d := (domainStateEquiv s x).symm q
    d.1.val = (q.val / 3) / (x + 1) ∧
    (match d.2.1 with | none => 0 | some v => v.val + 1) = (q.val / 3) % (x + 1) ∧
    d.2.2.val = q.val % 3 := by
  simp only [domainStateEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.symm_symm,
    Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.prodAssoc_apply,
    finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, Prod.map_apply]
  refine ⟨trivial, ?_, trivial⟩
  change (match (if h : (q.val / 3) % (x + 1) = 0 then none
    else some ⟨(q.val / 3) % (x + 1) - 1, _⟩ : Option (Fin x)) with
    | none => 0 | some v => v.val + 1) = (q.val / 3) % (x + 1)
  split_ifs with h
  · simp [h]
  · simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]

theorem domainNBA_init {a b : ℕ} (T : FinNBT a b) (q : Fin (domainNumStates T)) :
    let d := (domainStateEquiv T.numStates T.numVars).symm q
    (domainNBA T).init q =
      (decide (d.1 ∈ T.init) && decide (d.2.1 = none) && decide (d.2.2.val = 0)) := rfl

theorem domainNBA_accept {a b : ℕ} (T : FinNBT a b) (q : Fin (domainNumStates T)) :
    let d := (domainStateEquiv T.numStates T.numVars).symm q
    (domainNBA T).accept q = decide (d.2.2.val = 2) := rfl

theorem domainNBA_trans {a b : ℕ} (T : FinNBT a b)
    (q : Fin (domainNumStates T)) (c : Fin a) (q' : Fin (domainNumStates T)) :
    let d := (domainStateEquiv T.numStates T.numVars).symm q
    let d' := (domainStateEquiv T.numStates T.numVars).symm q'
    (domainNBA T).trans q c q' =
      (T.trans.any fun tr =>
        decide (tr.1 = d.1) && decide (tr.2.1 = c) && decide (tr.2.2.2 = d'.1) &&
        let u := tr.2.2.1
        let tail := (u T.outVar).tail
        if d.2.2.val = 1 then
          match d.2.1 with
          | none =>
              (tail.any fun sym => sym.isRight) && decide (d'.2.1 = none) &&
                decide (d'.2.2.val = 2) ||
              (List.finRange T.numVars).any (fun y =>
                decide (y ≠ T.outVar) && (u y).any (fun sym => sym.isRight) &&
                decide (d'.2.1 = some y) && decide (d'.2.2.val = 1)) ||
              (decide (d'.2.1 = none) && decide (d'.2.2.val = 1))
          | some v =>
              (tail.any fun sym => decide (sym = Sum.inl v)) &&
                decide (d'.2.1 = none) && decide (d'.2.2.val = 2) ||
              (List.finRange T.numVars).any (fun y =>
                decide (y ≠ T.outVar) && (u y).any (fun sym => decide (sym = Sum.inl v)) &&
                decide (d'.2.1 = some y) && decide (d'.2.2.val = 1))
        else
          decide (d.2.1 = none) && decide (d'.2.1 = none) &&
            decide (d'.2.2.val = if d.1 ∈ T.accept then 1 else 0)) := rfl

private theorem evalWord_length_pos_of_mem_inr.{u} {X B : Type u} (α : Valuation X B)
    (w : List (X ⊕ B)) {b : B} (hb : Sum.inr b ∈ w) :
    0 < (α.evalWord w).length := by
  induction w with
  | nil => cases hb
  | cons s rest ih =>
    simp only [List.mem_cons] at hb
    cases s with
    | inl x =>
      rcases hb with h | h
      · cases h
      · simp only [Valuation.evalWord_cons_inl, List.length_append]
        have := ih h; omega
    | inr b' => simp

private theorem evalWord_length_ge_of_mem_inl.{u} {X B : Type u} (α : Valuation X B)
    (w : List (X ⊕ B)) {v : X} (hv : Sum.inl v ∈ w) :
    (α v).length ≤ (α.evalWord w).length := by
  induction w with
  | nil => cases hv
  | cons s rest ih =>
    simp only [List.mem_cons] at hv
    cases s with
    | inl x =>
      simp only [Valuation.evalWord_cons_inl, List.length_append]
      rcases hv with h | h
      · cases h; omega
      · have := ih h; omega
    | inr b' =>
      rcases hv with h | h
      · cases h
      · simp only [Valuation.evalWord_cons_inr, List.length_cons]
        have := ih h; omega

private def wordSum {X B : Type*} (f : X → ℕ) (lit : ℕ) : List (X ⊕ B) → ℕ
  | [] => 0
  | Sum.inl v :: rest => f v + wordSum f lit rest
  | Sum.inr _ :: rest => lit + wordSum f lit rest

private theorem wordSum_evalWord.{u} {X B : Type u} (α : Valuation X B) (w : List (X ⊕ B)) :
    (α.evalWord w).length = wordSum (fun v => (α v).length) 1 w := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | inl x => simp [Valuation.evalWord_cons_inl, wordSum, ih]
    | inr b => simp [Valuation.evalWord_cons_inr, wordSum, ih]; omega

private theorem wordSum_add {X B : Type*} (f g : X → ℕ) (l₁ l₂ : ℕ) (w : List (X ⊕ B)) :
    wordSum (fun v => f v + g v) (l₁ + l₂) w = wordSum f l₁ w + wordSum g l₂ w := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | inl x => simp only [wordSum, ih]; omega
    | inr b => simp only [wordSum, ih]; omega

private theorem wordSum_pos_iff {X B : Type*} (f : X → ℕ) (w : List (X ⊕ B)) :
    0 < wordSum f 1 w ↔ (∃ b, Sum.inr b ∈ w) ∨ (∃ v, Sum.inl v ∈ w ∧ 0 < f v) := by
  induction w with
  | nil => simp [wordSum]
  | cons s rest ih =>
    cases s with
    | inl x =>
      simp only [wordSum, Nat.add_pos_iff_pos_or_pos, ih, List.mem_cons, Sum.inl.injEq]
      constructor
      · rintro (h | ⟨b, hb⟩ | ⟨v, hv, hfv⟩)
        · exact Or.inr ⟨x, Or.inl rfl, h⟩
        · exact Or.inl ⟨b, Or.inr hb⟩
        · exact Or.inr ⟨v, Or.inr hv, hfv⟩
      · rintro (⟨b, hb | hb⟩ | ⟨v, rfl | hv, hfv⟩)
        · cases hb
        · exact Or.inr (Or.inl ⟨b, hb⟩)
        · exact Or.inl hfv
        · exact Or.inr (Or.inr ⟨v, hv, hfv⟩)
    | inr b =>
      simp only [wordSum, List.mem_cons]
      exact ⟨fun _ => Or.inl ⟨b, Or.inl rfl⟩, fun _ => by omega⟩

private theorem sum_wordSum_copyless {x b : ℕ} {u : VarUpdate (Fin x) (Fin b)}
    (hc : u.IsCopyless) (f : Fin x → ℕ) :
    (∑ y : Fin x, wordSum f 0 (u y)) ≤ ∑ v : Fin x, f v := by
  classical
  have hws : ∀ (l : List (Fin x ⊕ Fin b)),
      wordSum f 0 l =
        ∑ i : Fin l.length, match l[i] with | Sum.inl v => f v | Sum.inr _ => 0 := by
    intro l
    induction l with
    | nil => simp [wordSum]
    | cons s rest ih =>
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      cases s with
      | inl v => simpa [wordSum] using congrArg (f v + ·) ih
      | inr c => simpa [wordSum] using ih
  simp_rw [hws]
  let S := (Finset.univ : Finset (Σ y : Fin x, Fin (u y).length)).filter fun p =>
    (u p.1)[p.2].isLeft
  have hrewrite : (∑ y : Fin x, ∑ i : Fin (u y).length,
      match (u y)[i] with | Sum.inl v => f v | Sum.inr _ => 0) =
      ∑ p ∈ S, match (u p.1)[p.2] with | Sum.inl v => f v | Sum.inr _ => 0 := by
    have hsig := Finset.sum_sigma' (Finset.univ : Finset (Fin x))
      (fun y => (Finset.univ : Finset (Fin (u y).length)))
      (fun y i => match (u y)[i] with | Sum.inl v => f v | Sum.inr _ => 0)
    rw [hsig]
    have huniv : Finset.univ.sigma (fun y : Fin x => (Finset.univ : Finset (Fin (u y).length))) =
        Finset.univ := by ext p; simp
    rw [huniv]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    cases h : (u p.1)[p.2] with
    | inl v => simp [h] at hp
    | inr c => rfl
  rw [hrewrite]
  let g : (Σ y : Fin x, Fin (u y).length) → Fin x := fun p =>
    match (u p.1)[p.2] with | Sum.inl v => v | Sum.inr _ => p.1
  have hginj : Set.InjOn g S := by
    intro p₁ hp₁ p₂ hp₂ hgeq
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    cases h1 : (u p₁.1)[p₁.2] with
    | inr _ => simp [h1] at hp₁
    | inl v₁ =>
      cases h2 : (u p₂.1)[p₂.2] with
      | inr _ => simp [h2] at hp₂
      | inl v₂ =>
        have hv : v₁ = v₂ := by
          dsimp only [g] at hgeq
          rw [h1, h2] at hgeq
          exact hgeq
        subst hv
        obtain ⟨hy, hi⟩ := hc p₁.1 p₂.1 p₁.2 p₂.2 v₁ h1 h2
        rcases p₁ with ⟨y₁, i₁⟩; rcases p₂ with ⟨y₂, i₂⟩
        dsimp at hy hi; subst hy
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hi))
  have hval : ∀ p ∈ S,
      (match (u p.1)[p.2] with | Sum.inl v => f v | Sum.inr _ => 0) = f (g p) := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    cases h : (u p.1)[p.2] with
    | inl v => dsimp only [g]; rw [h]
    | inr _ => simp [h] at hp
  rw [Finset.sum_congr rfl hval, ← Finset.sum_image hginj]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- `domainNBA T` recognizes the exact domain `relDom T.rel` of `T`. -/
theorem domainNBA_lang {a b : ℕ} (T : FinNBT a b) :
    (domainNBA T).lang = relDom T.rel := by
  classical
  ext w
  change (domainNBA T).Accepts w ↔ ∃ w', (w, w') ∈ T.toOmegaNBT.rel
  rw [domainNBA, FinNBA.accepts_ofEquiv]
  constructor
  · rintro ⟨ρ, h0, htr, hacc⟩
    have h0' : (ρ 0).1 ∈ T.init ∧ (ρ 0).2.1 = none ∧ (ρ 0).2.2.val = 0 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h0; exact ⟨h0.1.1, h0.1.2, h0.2⟩
    have hstep_ex : ∀ k, ∃ u, ((ρ k).1, w k, u, (ρ (k + 1)).1) ∈ T.trans ∧
        let tail := (u T.outVar).tail
        if (ρ k).2.2.val = 1 then
          match (ρ k).2.1 with
          | none =>
              ((∃ b', Sum.inr b' ∈ tail) ∧ (ρ (k + 1)).2.1 = none ∧ (ρ (k + 1)).2.2.val = 2) ∨
              (∃ y : Fin T.numVars, y ≠ T.outVar ∧ (∃ b', Sum.inr b' ∈ u y) ∧
                (ρ (k + 1)).2.1 = some y ∧ (ρ (k + 1)).2.2.val = 1) ∨
              ((ρ (k + 1)).2.1 = none ∧ (ρ (k + 1)).2.2.val = 1)
          | some v =>
              (Sum.inl v ∈ tail ∧ (ρ (k + 1)).2.1 = none ∧ (ρ (k + 1)).2.2.val = 2) ∨
              (∃ y : Fin T.numVars, y ≠ T.outVar ∧ Sum.inl v ∈ u y ∧
                (ρ (k + 1)).2.1 = some y ∧ (ρ (k + 1)).2.2.val = 1)
        else
          (ρ k).2.1 = none ∧ (ρ (k + 1)).2.1 = none ∧
            (ρ (k + 1)).2.2.val = if (ρ k).1 ∈ T.accept then 1 else 0 := by
      intro k
      have hk := htr k
      simp only [domainStepPred, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
      rcases hk with ⟨⟨s, c, u, s'⟩, hmem, ⟨⟨⟨hs, hc⟩, hs'⟩, hcond⟩⟩
      subst hs hc hs'
      refine ⟨u, hmem, ?_⟩
      by_cases hph : (ρ k).2.2.val = 1
      · simp only [hph, ↓reduceIte] at hcond ⊢
        cases htok : (ρ k).2.1 with
        | none =>
          rw [htok] at hcond
          simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_finRange,
            true_and, decide_eq_true_eq] at hcond
          rcases hcond with
            (⟨⟨⟨sym, hsym, hR⟩, ht'⟩, hp'⟩ |
              ⟨y, ⟨⟨⟨hne, ⟨sym, hsym, hR⟩⟩, ht'⟩, hp'⟩⟩) |
            ⟨ht', hp'⟩
          · cases sym with
            | inl _ => simp at hR
            | inr b' => exact Or.inl ⟨⟨b', hsym⟩, ht', hp'⟩
          · cases sym with
            | inl _ => simp at hR
            | inr b' => exact Or.inr (Or.inl ⟨y, hne, ⟨b', hsym⟩, ht', hp'⟩)
          · exact Or.inr (Or.inr ⟨ht', hp'⟩)
        | some v =>
          rw [htok] at hcond
          simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_finRange,
            true_and, decide_eq_true_eq] at hcond
          rcases hcond with
            ⟨⟨⟨sym, hsym, heq⟩, ht'⟩, hp'⟩ |
            ⟨y, ⟨⟨⟨hne, ⟨sym, hsym, heq⟩⟩, ht'⟩, hp'⟩⟩
          · subst heq; exact Or.inl ⟨hsym, ht', hp'⟩
          · subst heq; exact Or.inr ⟨y, hne, hsym, ht', hp'⟩
      · simp only [hph, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcond ⊢
        exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
    choose us hus_tr hus_cond using hstep_ex
    let ss : ωSequence (Fin T.numStates) := ρ.map Prod.fst
    let usW : ωSequence (VarUpdate (Fin T.numVars) (Fin b)) := ⟨us⟩
    have hrun : T.toOmegaNBT.Run w ss usW := ⟨h0'.1, fun k => hus_tr k⟩
    have htok_pos : ∀ k v, (ρ k).2.1 = some v → 0 < (runVal usW k v).length := by
      intro k
      induction k with
      | zero => intro v hv; rw [h0'.2.1] at hv; cases hv
      | succ k ih =>
        intro v hv
        have hc := hus_cond k
        by_cases hph : (ρ k).2.2.val = 1
        · simp only [hph, ↓reduceIte] at hc
          cases htok : (ρ k).2.1 with
          | none =>
            rw [htok] at hc
            rcases hc with ⟨_, ht', _⟩ | ⟨y, _, ⟨b', hb'⟩, ht', _⟩ | ⟨ht', _⟩
            · rw [ht'] at hv; cases hv
            · have hy : y = v := Option.some.inj (ht'.symm.trans hv)
              subst hy
              exact evalWord_length_pos_of_mem_inr (runVal usW k) (us k y) hb'
            · rw [ht'] at hv; cases hv
          | some v₀ =>
            rw [htok] at hc
            rcases hc with ⟨_, ht', _⟩ | ⟨y, _, hmem, ht', _⟩
            · rw [ht'] at hv; cases hv
            · have hy : y = v := Option.some.inj (ht'.symm.trans hv)
              subst hy
              have hpos0 := ih v₀ htok
              have hle := evalWord_length_ge_of_mem_inl (runVal usW k) (us k y) hmem
              change (runVal usW k v₀).length ≤ (runVal usW (k + 1) y).length at hle
              omega
        · simp only [hph, ↓reduceIte] at hc
          rw [hc.2.1] at hv; cases hv
    have hgrew_of_ph2 : ∀ k, (ρ (k + 1)).2.2.val = 2 →
        (runVal usW k T.outVar).length < (runVal usW (k + 1) T.outVar).length := by
      intro k hp2
      have hc := hus_cond k
      have happ := T.appendOnly _ (hus_tr k)
      rcases happ with ⟨rest, hrest⟩
      change us k T.outVar = Sum.inl T.outVar :: rest at hrest
      have htail : (us k T.outVar).tail = rest := by simp [hrest]
      have hlen_eq : (runVal usW (k + 1) T.outVar).length =
          (runVal usW k T.outVar).length + ((runVal usW k).evalWord rest).length := by
        simp [runVal_succ, Valuation.apply_var, hrest, usW]
      by_cases hph : (ρ k).2.2.val = 1
      · simp only [hph, ↓reduceIte] at hc
        cases htok : (ρ k).2.1 with
        | none =>
          rw [htok] at hc
          rcases hc with ⟨⟨b', hb'⟩, _, _⟩ | ⟨_, _, _, _, hp'⟩ | ⟨_, hp'⟩
          · rw [htail] at hb'
            have := evalWord_length_pos_of_mem_inr (runVal usW k) rest hb'; omega
          · omega
          · omega
        | some v₀ =>
          rw [htok] at hc
          rcases hc with ⟨hmem, _, _⟩ | ⟨_, _, _, _, hp'⟩
          · rw [htail] at hmem
            have h1 := htok_pos k v₀ htok
            have h2 := evalWord_length_ge_of_mem_inl (runVal usW k) rest hmem; omega
          · omega
      · simp only [hph, ↓reduceIte] at hc
        exfalso; have := hc.2.2; split_ifs at this <;> omega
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
          rw [hd]
          clear hnk hd
          induction d with
          | zero => exact le_rfl
          | succ d ihd =>
            exact le_trans ihd (T.toOmegaNBT.outputSeq_prefix_succ hrun (n + d)).length_le
        have hlt := hgrew_of_ph2 k hm2
        exact ⟨k + 1, by omega⟩
    obtain ⟨w', hconv⟩ :=
      exists_convergesTo_of_prefix_unbounded
        (fun n => T.toOmegaNBT.outputSeq_prefix_succ hrun n) hunb
    have haccT : ∃ᶠ k in atTop, ss k ∈ T.toOmegaNBT.accept := by
      rw [Filter.frequently_atTop] at hacc ⊢
      intro N
      obtain ⟨k₁, hk₁, hk₁2⟩ := hacc N
      obtain ⟨k₂, hk₂, hk₂2⟩ := hacc (k₁ + 2)
      simp only [decide_eq_true_eq] at hk₁2 hk₂2
      have hnot1 : (ρ k₁).2.2.val ≠ 1 := by omega
      have hstep1 := hus_cond k₁
      simp only [hnot1, ↓reduceIte] at hstep1
      by_cases h1a : (ρ k₁).1 ∈ T.accept
      · exact ⟨k₁, hk₁, h1a⟩
      · have hp0 : (ρ (k₁ + 1)).2.2.val = 0 := by simpa [h1a] using hstep1.2.2
        have hfind : ∀ d, (ρ (k₁ + 1 + d)).2.2.val ≠ 0 →
            ∃ m, k₁ + 1 ≤ m ∧ m < k₁ + 1 + d ∧ (ρ m).1 ∈ T.accept := by
          intro d
          induction d with
          | zero => intro h; rw [Nat.add_zero] at h; exact absurd hp0 h
          | succ d ih =>
            intro hne
            by_cases hd0 : (ρ (k₁ + 1 + d)).2.2.val = 0
            · have hst := hus_cond (k₁ + 1 + d)
              have hne1 : (ρ (k₁ + 1 + d)).2.2.val ≠ 1 := by omega
              simp only [hne1, ↓reduceIte] at hst
              have hadd : k₁ + 1 + (d + 1) = k₁ + 1 + d + 1 := by omega
              rw [hadd, hst.2.2] at hne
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
    exact ⟨w', ss, usW, ⟨hrun, ⟨sacc, hsacc_inf, hsacc⟩⟩, hconv⟩
  · rintro ⟨w', ss, us, ⟨hrun, ⟨sacc, hsacc_inf, hsacc⟩⟩, hconv⟩
    have hex_trace : ∀ n₀ : ℕ, ∃ (m : ℕ) (tr : ℕ → Option (Fin T.numVars)),
        n₀ ≤ m ∧ tr n₀ = none ∧
        (∀ k, n₀ ≤ k → k < m →
          domainStepPred T (ss k) (tr k) ⟨1, by omega⟩ (w k)
            (ss (k + 1)) (tr (k + 1)) ⟨1, by omega⟩ = true) ∧
        domainStepPred T (ss m) (tr m) ⟨1, by omega⟩ (w m)
          (ss (m + 1)) none ⟨2, by omega⟩ = true := by
      intro n₀
      let oldLen : ℕ → Fin T.numVars → ℕ :=
        Nat.rec (motive := fun _ => Fin T.numVars → ℕ) (fun v => (runVal us n₀ v).length)
          (fun j f y => wordSum f 0 (us (n₀ + j) y))
      let newLen : ℕ → Fin T.numVars → ℕ :=
        Nat.rec (motive := fun _ => Fin T.numVars → ℕ) (fun _ => 0)
          (fun j f y => wordSum f 1 (us (n₀ + j) y))
      have hdecomp : ∀ d v, (runVal us (n₀ + d) v).length = oldLen d v + newLen d v := by
        intro d
        induction d with
        | zero => intro v; simp [oldLen, newLen]
        | succ d ih =>
          intro v
          have hadd : n₀ + (d + 1) = n₀ + d + 1 := by omega
          rw [hadd, runVal_succ, Valuation.apply_var, wordSum_evalWord]
          have hfun : (fun x => (runVal us (n₀ + d) x).length) =
              (fun x => oldLen d x + newLen d x) := funext ih
          rw [hfun, show (1 : ℕ) = 0 + 1 from rfl, wordSum_add]
      have hold_le : ∀ d, (∑ v : Fin T.numVars, oldLen d v) ≤
          ∑ v : Fin T.numVars, (runVal us n₀ v).length := by
        intro d
        induction d with
        | zero => exact le_rfl
        | succ d ih =>
          exact le_trans
            (sum_wordSum_copyless (T.copyless _ (hrun.step (n₀ + d))) (oldLen d)) ih
      let L₀ := ∑ v : Fin T.numVars, (runVal us n₀ v).length
      obtain ⟨M, hM⟩ := hconv.2 (L₀ + 1)
      change L₀ + 1 ≤ (runVal us M T.outVar).length at hM
      have hM_ge : n₀ ≤ M := by
        by_contra hlt
        have hle : (runVal us M T.outVar).length ≤ (runVal us n₀ T.outVar).length := by
          have hMn : M ≤ n₀ := by omega
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hMn
          rw [hd]
          clear hMn hd
          induction d with
          | zero => exact le_rfl
          | succ d ihd =>
            exact le_trans ihd (T.toOmegaNBT.outputSeq_prefix_succ hrun (M + d)).length_le
        have hle2 : (runVal us n₀ T.outVar).length ≤ L₀ :=
          Finset.single_le_sum (f := fun v => (runVal us n₀ v).length)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ T.outVar)
        omega
      have hnew_pos : ∃ d, 0 < newLen d T.outVar := by
        refine ⟨M - n₀, ?_⟩
        have hsub : n₀ + (M - n₀) = M := by omega
        have hd := hdecomp (M - n₀) T.outVar
        rw [hsub] at hd
        have ho : oldLen (M - n₀) T.outVar ≤ L₀ :=
          le_trans
            (Finset.single_le_sum (f := oldLen (M - n₀))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ T.outVar))
            (hold_le (M - n₀))
        omega
      let d₁ := Nat.find hnew_pos
      have hd₁_pos : 0 < newLen d₁ T.outVar := Nat.find_spec hnew_pos
      have hd₁_ne0 : d₁ ≠ 0 := by intro h0; rw [h0] at hd₁_pos; simp [newLen] at hd₁_pos
      obtain ⟨d, hd_eq⟩ := Nat.exists_eq_succ_of_ne_zero hd₁_ne0
      have hd_zero : newLen d T.outVar = 0 := by
        have := Nat.find_min hnew_pos (by omega : d < d₁); omega
      have hback : ∀ (k : ℕ), k ≤ d → ∀ (v : Fin T.numVars), 0 < newLen k v →
          ∃ tr : ℕ → Option (Fin T.numVars),
            tr 0 = none ∧ tr k = some v ∧
            (∀ j < k, domainStepPred T (ss (n₀ + j)) (tr j) ⟨1, by omega⟩ (w (n₀ + j))
              (ss (n₀ + j + 1)) (tr (j + 1)) ⟨1, by omega⟩ = true) := by
        intro k
        induction k with
        | zero => intro _ v hv; simp [newLen] at hv
        | succ k ih =>
          intro hk v hv
          have hv_ne : v ≠ T.outVar := by
            intro heq; subst heq
            have h0 := Nat.find_min hnew_pos (by omega : k + 1 < d₁); omega
          have hv' : 0 < wordSum (newLen k) 1 (us (n₀ + k) v) := hv
          rw [wordSum_pos_iff] at hv'
          rcases hv' with ⟨b', hb'⟩ | ⟨v₀, hv₀_mem, hv₀_pos⟩
          · refine ⟨fun j => if j ≤ k then none else some v, by simp, by simp, fun j hj => ?_⟩
            by_cases hjk : j < k
            · have hj1 : j ≤ k := by omega
              have hj2 : j + 1 ≤ k := by omega
              simp only [hj1, hj2, ↓reduceIte, domainStepPred, List.any_eq_true, Bool.and_eq_true,
                decide_eq_true_eq, Bool.or_eq_true]
              exact ⟨(ss (n₀ + j), w (n₀ + j), us (n₀ + j), ss (n₀ + j + 1)),
                hrun.step (n₀ + j), ⟨⟨⟨rfl, rfl⟩, rfl⟩, Or.inr ⟨trivial, trivial⟩⟩⟩
            · have hjeq : j = k := by omega
              subst j
              simp only [le_rfl, Nat.not_succ_le_self, ↓reduceIte, domainStepPred,
                List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
                List.mem_finRange, true_and]
              exact ⟨(ss (n₀ + k), w (n₀ + k), us (n₀ + k), ss (n₀ + k + 1)),
                hrun.step (n₀ + k), ⟨⟨⟨rfl, rfl⟩, rfl⟩,
                  Or.inl (Or.inr ⟨v, ⟨⟨hv_ne, ⟨Sum.inr b', hb', rfl⟩⟩, rfl⟩, trivial⟩)⟩⟩
          · obtain ⟨tr₀, htr0_0, htr0_k, htr0_step⟩ := ih (by omega) v₀ hv₀_pos
            refine ⟨fun j => if j ≤ k then tr₀ j else some v, by simpa using htr0_0, by simp,
              fun j hj => ?_⟩
            by_cases hjk : j < k
            · have hj1 : j ≤ k := by omega
              have hj2 : j + 1 ≤ k := by omega
              simpa [hj1, hj2] using htr0_step j hjk
            · have hjeq : j = k := by omega
              subst j
              simp only [le_rfl, Nat.not_succ_le_self, ↓reduceIte, htr0_k, domainStepPred,
                List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
                List.mem_finRange, true_and]
              exact ⟨(ss (n₀ + k), w (n₀ + k), us (n₀ + k), ss (n₀ + k + 1)),
                hrun.step (n₀ + k), ⟨⟨⟨rfl, rfl⟩, rfl⟩,
                  Or.inr ⟨v, ⟨⟨hv_ne, ⟨Sum.inl v₀, hv₀_mem, rfl⟩⟩, rfl⟩, trivial⟩⟩⟩
      have happ := T.appendOnly _ (hrun.step (n₀ + d))
      rcases happ with ⟨rest, hrest⟩
      change us (n₀ + d) T.outVar = Sum.inl T.outVar :: rest at hrest
      have htail : (us (n₀ + d) T.outVar).tail = rest := by simp [hrest]
      have hpos_d1 : 0 < wordSum (newLen d) 1 (us (n₀ + d) T.outVar) := by
        change 0 < newLen d.succ T.outVar
        rw [← hd_eq]; exact hd₁_pos
      rw [hrest, wordSum, hd_zero, Nat.zero_add, wordSum_pos_iff] at hpos_d1
      rcases hpos_d1 with ⟨b', hb'⟩ | ⟨v₀, hv₀_mem, hv₀_pos⟩
      · refine ⟨n₀ + d, fun _ => none, by omega, rfl, fun k hk1 hk2 => ?_, ?_⟩
        · simp only [domainStepPred, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
            decide_eq_true_eq, Bool.or_eq_true]
          exact ⟨(ss k, w k, us k, ss (k + 1)), hrun.step k,
            ⟨⟨⟨rfl, rfl⟩, rfl⟩, Or.inr ⟨trivial, trivial⟩⟩⟩
        · simp only [domainStepPred, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
            decide_eq_true_eq, Bool.or_eq_true]
          exact ⟨(ss (n₀ + d), w (n₀ + d), us (n₀ + d), ss (n₀ + d + 1)), hrun.step (n₀ + d),
            ⟨⟨⟨rfl, rfl⟩, rfl⟩,
              Or.inl (Or.inl ⟨⟨⟨Sum.inr b', htail.symm ▸ hb', rfl⟩, trivial⟩, trivial⟩)⟩⟩
      · obtain ⟨tr₀, htr0_0, htr0_d, htr0_step⟩ := hback d le_rfl v₀ hv₀_pos
        refine ⟨n₀ + d, fun k => tr₀ (k - n₀), by omega, by simpa using htr0_0,
          fun k hk1 hk2 => ?_, ?_⟩
        · dsimp only
          have hsub1 : n₀ + (k - n₀) = k := by omega
          have hsub2 : k + 1 - n₀ = (k - n₀) + 1 := by omega
          have hst := htr0_step (k - n₀) (by omega)
          rw [hsub1] at hst
          rw [hsub2]
          exact hst
        · dsimp only
          have hsub : n₀ + d - n₀ = d := by omega
          rw [hsub, htr0_d]
          simp only [domainStepPred, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
            decide_eq_true_eq, Bool.or_eq_true]
          exact ⟨(ss (n₀ + d), w (n₀ + d), us (n₀ + d), ss (n₀ + d + 1)), hrun.step (n₀ + d),
            ⟨⟨⟨rfl, rfl⟩, rfl⟩,
              Or.inl ⟨⟨⟨Sum.inl v₀, htail.symm ▸ hv₀_mem, rfl⟩, trivial⟩, trivial⟩⟩⟩
    have hcycle : ∀ n : ℕ, ∃ (b m : ℕ) (tr : ℕ → Option (Fin T.numVars)),
        n ≤ b ∧ ss b ∈ T.accept ∧ (∀ k, n ≤ k → k < b → ss k ∉ T.accept) ∧
        b + 1 ≤ m ∧ tr (b + 1) = none ∧
        (∀ k, b + 1 ≤ k → k < m →
          domainStepPred T (ss k) (tr k) ⟨1, by omega⟩ (w k)
            (ss (k + 1)) (tr (k + 1)) ⟨1, by omega⟩ = true) ∧
        domainStepPred T (ss m) (tr m) ⟨1, by omega⟩ (w m)
          (ss (m + 1)) none ⟨2, by omega⟩ = true := by
      intro n
      have hex_acc : ∃ d, ss (n + d) ∈ T.accept := by
        obtain ⟨k, hk, hks⟩ := exists_ge_of_mem_infOcc hsacc_inf n
        exact ⟨k - n, by
          have : n + (k - n) = k := by omega
          rw [this, hks]; exact hsacc⟩
      let db := Nat.find hex_acc
      let b := n + db
      have hb_acc : ss b ∈ T.accept := Nat.find_spec hex_acc
      have hb_first : ∀ k, n ≤ k → k < b → ss k ∉ T.accept := fun k h1 h2 => by
        have hlt : k - n < db := by omega
        have heq : n + (k - n) = k := by omega
        rw [← heq]; exact Nat.find_min hex_acc hlt
      obtain ⟨m, tr, hm_ge, htr0, htr_step, htr_end⟩ := hex_trace (b + 1)
      exact ⟨b, m, tr, by omega, hb_acc, hb_first, hm_ge, htr0, htr_step, htr_end⟩
    let cycB (n : ℕ) : ℕ := Classical.choose (hcycle n)
    let cycM (n : ℕ) : ℕ := Classical.choose (Classical.choose_spec (hcycle n))
    let cycTr (n : ℕ) : ℕ → Option (Fin T.numVars) :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hcycle n)))
    have hcyc_spec (n : ℕ) :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcycle n)))
    let start : ℕ → ℕ := Nat.rec 0 (fun _ n => cycM n + 1)
    have hstart_lt : ∀ r, start r < start (r + 1) := fun r => by
      have h1 : start r ≤ cycB (start r) := (hcyc_spec (start r)).1
      have h4 : cycB (start r) + 1 ≤ cycM (start r) := (hcyc_spec (start r)).2.2.2.1
      change start r < cycM (start r) + 1
      omega
    have hstart_ge : ∀ r, r ≤ start r := by
      intro r
      induction r with
      | zero => exact le_rfl
      | succ r ih => have := hstart_lt r; omega
    have hcyc_idx : ∀ k : ℕ, ∃ r, start r ≤ k ∧ k < start (r + 1) := by
      intro k
      have hex : ∃ r, k < start (r + 1) := ⟨k, by have := hstart_ge (k + 1); omega⟩
      let r := Nat.find hex
      refine ⟨r, ?_, Nat.find_spec hex⟩
      cases hr : r with
      | zero => simp [start]
      | succ r' =>
        have hnot := Nat.find_min hex (by omega : r' < r)
        omega
    let idxOf (k : ℕ) : ℕ := Classical.choose (hcyc_idx k)
    have hidx_bounds (k : ℕ) : start (idxOf k) ≤ k ∧ k < start (idxOf k + 1) :=
      Classical.choose_spec (hcyc_idx k)
    have hstart_mono : ∀ r₁ r₂, r₁ ≤ r₂ → start r₁ ≤ start r₂ := by
      intro r₁ r₂ hle
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => exact le_rfl
      | succ d ih => exact le_trans ih (le_of_lt (hstart_lt (r₁ + d)))
    have hidx_eq : ∀ r k, start r ≤ k → k < start (r + 1) → idxOf k = r := by
      intro r k h1 h2
      obtain ⟨ha, hb⟩ := hidx_bounds k
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hstart_mono (idxOf k + 1) r (by omega); omega
      · have := hstart_mono (r + 1) (idxOf k) (by omega); omega
    let tokAt (k : ℕ) : Option (Fin T.numVars) :=
      if Nat.ble k (cycB (start (idxOf k))) then none else cycTr (start (idxOf k)) k
    let phAt (k : ℕ) : Fin 3 :=
      if k == start (idxOf k) then (if idxOf k == 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩)
      else if Nat.ble k (cycB (start (idxOf k))) then ⟨0, by omega⟩
      else ⟨1, by omega⟩
    let ρ : ωSequence (Fin T.numStates × Option (Fin T.numVars) × Fin 3) :=
      ⟨fun k => (ss k, tokAt k, phAt k)⟩
    refine ⟨ρ, ?_, fun k => ?_, ?_⟩
    · have hi0 : idxOf 0 = 0 :=
        hidx_eq 0 0 le_rfl (by have := hstart_lt 0; simp only [start] at this ⊢; omega)
      have hb0 : Nat.ble 0 (cycB 0) = true := Nat.ble_eq.mpr (Nat.zero_le _)
      change decide (ss 0 ∈ T.init) && decide (tokAt 0 = none) && decide ((phAt 0).val = 0) = true
      have htok0 : tokAt 0 = none := by
        dsimp only [tokAt]; rw [hi0]; change (if Nat.ble 0 (cycB 0) = true then _ else _) = _
        rw [hb0]; rfl
      have hph0 : phAt 0 = ⟨0, by omega⟩ := by
        dsimp only [phAt]; rw [hi0]; rfl
      rw [htok0, hph0]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hrun.start, trivial⟩, trivial⟩
    · let r := idxOf k
      obtain ⟨hk1, hk2⟩ := hidx_bounds k
      change start r ≤ k at hk1
      change k < start (r + 1) at hk2
      have hs := hcyc_spec (start r)
      have hb_ge : start r ≤ cycB (start r) := hs.1
      have hb_acc : ss (cycB (start r)) ∈ T.accept := hs.2.1
      have hb_first : ∀ j, start r ≤ j → j < cycB (start r) → ss j ∉ T.accept := hs.2.2.1
      have hm_ge : cycB (start r) + 1 ≤ cycM (start r) := hs.2.2.2.1
      have htr0 : cycTr (start r) (cycB (start r) + 1) = none := hs.2.2.2.2.1
      have htr_step : ∀ j, cycB (start r) + 1 ≤ j → j < cycM (start r) →
          domainStepPred T (ss j) (cycTr (start r) j) ⟨1, by omega⟩ (w j)
            (ss (j + 1)) (cycTr (start r) (j + 1)) ⟨1, by omega⟩ = true := hs.2.2.2.2.2.1
      have htr_end : domainStepPred T (ss (cycM (start r))) (cycTr (start r) (cycM (start r)))
          ⟨1, by omega⟩ (w (cycM (start r))) (ss (cycM (start r) + 1)) none ⟨2, by omega⟩ = true :=
        hs.2.2.2.2.2.2
      have hnext_s : start (r + 1) = cycM (start r) + 1 := rfl
      have hidx_k : idxOf k = r := rfl
      change domainStepPred T (ss k) (tokAt k) (phAt k) (w k)
        (ss (k + 1)) (tokAt (k + 1)) (phAt (k + 1)) = true
      by_cases hltB : k < cycB (start r)
      · have hi1 : idxOf (k + 1) = r := hidx_eq r (k + 1) (by omega) (by omega)
        have hnot_acc : ss k ∉ T.accept := hb_first k hk1 hltB
        have hble_k : Nat.ble k (cycB (start r)) = true := Nat.ble_eq.mpr (le_of_lt hltB)
        have hble_k1 : Nat.ble (k + 1) (cycB (start r)) = true := Nat.ble_eq.mpr (by omega)
        have htok_k : tokAt k = none := by dsimp only [tokAt]; rw [hidx_k, hble_k]; rfl
        have htok_k1 : tokAt (k + 1) = none := by dsimp only [tokAt]; rw [hi1, hble_k1]; rfl
        have hph_k_ne1 : (phAt k).val ≠ 1 := by
          dsimp only [phAt]; rw [hidx_k, hble_k]
          cases (k == start r) <;> cases (r == 0) <;> simp
        have hph_k1 : (phAt (k + 1)).val = 0 := by
          have hne_s : (k + 1 == start r) = false := beq_false_of_ne (by omega)
          dsimp only [phAt]; rw [hi1, hne_s, hble_k1]; rfl
        simp only [htok_k, htok_k1, domainStepPred, hph_k_ne1, ↓reduceIte, hph_k1, hnot_acc,
          List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨(ss k, w k, us k, ss (k + 1)), hrun.step k,
          ⟨⟨⟨rfl, rfl⟩, rfl⟩, ⟨trivial, trivial⟩, trivial⟩⟩
      · by_cases heqB : k = cycB (start r)
        · have hi1 : idxOf (k + 1) = r := hidx_eq r (k + 1) (by omega) (by omega)
          have hble_k : Nat.ble k (cycB (start r)) = true := Nat.ble_eq.mpr (le_of_eq heqB)
          have hble_k1 : Nat.ble (k + 1) (cycB (start r)) = false :=
            Bool.eq_false_iff.mpr (by rw [ne_eq, Nat.ble_eq]; omega)
          have htok_k : tokAt k = none := by dsimp only [tokAt]; rw [hidx_k, hble_k]; rfl
          have htok_k1 : tokAt (k + 1) = none := by
            dsimp only [tokAt]; rw [hi1, hble_k1]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [heqB]; exact htr0
          have hph_k_ne1 : (phAt k).val ≠ 1 := by
            dsimp only [phAt]; rw [hidx_k, hble_k]
            cases (k == start r) <;> cases (r == 0) <;> simp
          have hph_k1 : (phAt (k + 1)).val = 1 := by
            have hne_s : (k + 1 == start r) = false := beq_false_of_ne (by omega)
            dsimp only [phAt]; rw [hi1, hne_s, hble_k1]; rfl
          simp only [htok_k, htok_k1, domainStepPred, hph_k_ne1, ↓reduceIte, hph_k1,
            heqB ▸ hb_acc, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨(ss k, w k, us k, ss (k + 1)), hrun.step k,
          ⟨⟨⟨rfl, rfl⟩, rfl⟩, ⟨trivial, trivial⟩, trivial⟩⟩
        · by_cases hltM : k < cycM (start r)
          · have hi1 : idxOf (k + 1) = r := hidx_eq r (k + 1) (by omega) (by omega)
            have hble_k : Nat.ble k (cycB (start r)) = false :=
              Bool.eq_false_iff.mpr (by rw [ne_eq, Nat.ble_eq]; omega)
            have hble_k1 : Nat.ble (k + 1) (cycB (start r)) = false :=
              Bool.eq_false_iff.mpr (by rw [ne_eq, Nat.ble_eq]; omega)
            have hne1 : (k == start r) = false := beq_false_of_ne (by omega)
            have hne2 : (k + 1 == start r) = false := beq_false_of_ne (by omega)
            have htok_k : tokAt k = cycTr (start r) k := by
              dsimp only [tokAt]; rw [hidx_k, hble_k]; rfl
            have htok_k1 : tokAt (k + 1) = cycTr (start r) (k + 1) := by
              dsimp only [tokAt]; rw [hi1, hble_k1]; rfl
            have hph_k : phAt k = ⟨1, by omega⟩ := by
              dsimp only [phAt]; rw [hidx_k, hne1, hble_k]; rfl
            have hph_k1 : phAt (k + 1) = ⟨1, by omega⟩ := by
              dsimp only [phAt]; rw [hi1, hne2, hble_k1]; rfl
            rw [htok_k, htok_k1, hph_k, hph_k1]
            exact htr_step k (by omega) hltM
          · have heqM : k = cycM (start r) := by omega
            have hi1 : idxOf (k + 1) = r + 1 :=
              hidx_eq (r + 1) (k + 1) (by omega) (by have := hstart_lt (r + 1); omega)
            have hble_k : Nat.ble k (cycB (start r)) = false :=
              Bool.eq_false_iff.mpr (by rw [ne_eq, Nat.ble_eq]; omega)
            have hne1 : (k == start r) = false := beq_false_of_ne (by omega)
            have htok_k : tokAt k = cycTr (start r) (cycM (start r)) := by
              dsimp only [tokAt]; rw [hidx_k, hble_k]; simp [heqM]
            have htok_k1 : tokAt (k + 1) = none := by
              have hle_b1 : Nat.ble (start (r + 1)) (cycB (start (r + 1))) = true :=
                Nat.ble_eq.mpr (hcyc_spec (start (r + 1))).1
              have hk1_eq : k + 1 = start (r + 1) := by omega
              dsimp only [tokAt]; rw [hi1, hk1_eq, hle_b1]; rfl
            have hph_k : phAt k = ⟨1, by omega⟩ := by
              dsimp only [phAt]; rw [hidx_k, hne1, hble_k]; rfl
            have hph_k1 : phAt (k + 1) = ⟨2, by omega⟩ := by
              have hk1_eq : k + 1 = start (r + 1) := by omega
              have hne0 : (r + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero r)
              dsimp only [phAt]; rw [hi1, hk1_eq, beq_self_eq_true, hne0]; rfl
            rw [htok_k, htok_k1, hph_k, hph_k1, heqM]
            exact htr_end
    · rw [Filter.frequently_atTop]
      intro N
      refine ⟨start (N + 1), by have := hstart_ge (N + 1); omega, ?_⟩
      have hi : idxOf (start (N + 1)) = N + 1 :=
        hidx_eq (N + 1) (start (N + 1)) le_rfl (hstart_lt (N + 1))
      have hne0 : (N + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero N)
      have hph : phAt (start (N + 1)) = ⟨2, by omega⟩ := by
        dsimp only [phAt]; rw [hi, beq_self_eq_true, hne0]; rfl
      change decide ((phAt (start (N + 1))).val = 2) = true
      rw [hph]; rfl

end

end Papers.arxiv_1910_09072
