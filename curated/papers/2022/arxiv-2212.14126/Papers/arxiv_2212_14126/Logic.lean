module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Fasse, Bart Jacobs, "Modular
   termination verification with a higher-order concurrent separation logic (Intermediate
   report)", arXiv:2212.14126, https://arxiv.org/abs/2212.14126. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2212_14126.ResourceAlgebra

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Lattice

/-!
# Step-Indexed Higher-Order Concurrent Separation Logic (`IProp`)

This module constructs a foundational, step-indexed, impredicative higher-order concurrent
separation logic over `HeapLangRes`, supporting:
- step-indexed invariant worlds `World k` and impredicative invariants `knowInv i P`;
- standard BI connectives (`iTrue`, `iFalse`, `iPure`, `iAnd`, `iOr`, `iImpl`, `iForall`,
  `iExists`, `iSep`, `iWand`, `iPersistently`, `iLater`, `iOwn`, `bigSepL`);
- Löb induction (`loeb`) and the step-indexed later commuting laws `later_sep_equiv`
  (`LaterSep`) and `later_exists_equiv` (`LaterExists`) from Figure 18 of `arXiv:2212.14126`;
- world satisfaction `WorldSat` and mask-indexed fancy updates `fupd E₁ E₂ P` (`|={E₁, E₂}=> P`),
  with full framing (`fupd_frame`, `fupd_mask_frame`), invariant allocation (`inv_alloc`),
  invariant opening/closing (`inv_open`), timeless later elimination (`later_timeless_fupd`),
  resource updates (`fupd_own_update`), and fresh ghost-name allocation (`fupd_alloc_inProg`,
  `fupd_alloc_offer`).
-/

public section

namespace Papers.arxiv_2212_14126

/-! ### Finite-domain invariant worlds `WorldMap`, `InvPred`, and `World` -/

/-- Finite-domain map from invariant identifiers to stored predicates. -/
@[ext]
public structure WorldMap (V : Type) where
  /-- Partial lookup of an invariant predicate by ID. -/
  lookup : InvId → Option V
  /-- Only finitely many invariant IDs are allocated. -/
  finite_dom : Set.Finite {i : InvId | (lookup i).isSome}

namespace WorldMap

/-- The empty world map. -/
public def empty {V : Type} : WorldMap V where
  lookup _ := none
  finite_dom := by simp

@[simp] public theorem lookup_empty {V : Type} (i : InvId) :
    (empty : WorldMap V).lookup i = none := by rfl

/-- Insert a new invariant `(i ↦ v)` into a world map. -/
public def insert {V : Type} (i : InvId) (v : V) (w : WorldMap V) : WorldMap V where
  lookup k := if k = i then some v else w.lookup k
  finite_dom := by
    refine (w.finite_dom.union (Set.finite_singleton i)).subset ?_
    intro k hk
    simp only [Set.mem_ofPred_eq] at hk
    by_cases hki : k = i
    · exact Or.inr hki
    · simp only [hki, ↓reduceIte] at hk
      exact Or.inl hk

@[simp] public theorem lookup_insert_self {V : Type} (i : InvId) (v : V) (w : WorldMap V) :
    (w.insert i v).lookup i = some v := by
  simp [insert]

@[simp] public theorem lookup_insert_ne {V : Type} {i k : InvId} (hne : k ≠ i)
    (v : V) (w : WorldMap V) : (w.insert i v).lookup k = w.lookup k := by
  simp [insert, hne]

/-- Functorial map over the stored predicates of a world map. -/
public def map {V₁ V₂ : Type} (f : V₁ → V₂) (w : WorldMap V₁) : WorldMap V₂ where
  lookup i := (w.lookup i).map f
  finite_dom := by
    refine w.finite_dom.subset ?_
    intro i hi
    simp only [Set.mem_ofPred_eq, Option.isSome_map] at hi ⊢
    exact hi

@[simp] public theorem lookup_map {V₁ V₂ : Type} (f : V₁ → V₂) (w : WorldMap V₁) (i : InvId) :
    (w.map f).lookup i = (w.lookup i).map f := by rfl

public theorem map_id {V : Type} (w : WorldMap V) : w.map id = w := by
  apply WorldMap.ext; funext i; simp

public theorem map_comp {V₁ V₂ V₃ : Type} (g : V₂ → V₃) (f : V₁ → V₂) (w : WorldMap V₁) :
    (w.map f).map g = w.map (g ∘ f) := by
  apply WorldMap.ext; funext i; simp [Option.map_map]

/-- Monotone world extension: every invariant allocated in `w₁` stays identically allocated
in `w₂`. -/
public def Extends {V : Type} (w₁ w₂ : WorldMap V) : Prop :=
  ∀ (i : InvId) (v : V), w₁.lookup i = some v → w₂.lookup i = some v

public theorem Extends.refl {V : Type} (w : WorldMap V) : Extends w w :=
  fun _ _ h => h

public theorem Extends.trans {V : Type} {w₁ w₂ w₃ : WorldMap V}
    (h₁ : Extends w₁ w₂) (h₂ : Extends w₂ w₃) : Extends w₁ w₃ :=
  fun i v h => h₂ i v (h₁ i v h)

public theorem Extends.map {V₁ V₂ : Type} (f : V₁ → V₂) {w₁ w₂ : WorldMap V₁}
    (h : Extends w₁ w₂) : Extends (w₁.map f) (w₂.map f) := by
  intro i v hv
  simp only [lookup_map, Option.map_eq_some_iff] at hv ⊢
  rcases hv with ⟨a, ha, rfl⟩
  exact ⟨a, h i a ha, rfl⟩

public theorem Extends.insert_of_none {V : Type} {w : WorldMap V} {i : InvId}
    (hnone : w.lookup i = none) (v : V) : Extends w (w.insert i v) := by
  intro k u hk
  by_cases hki : k = i
  · subst hki; rw [hnone] at hk; cases hk
  · rw [lookup_insert_ne hki]; exact hk

/-- Finite set of allocated invariant identifiers in `w`. -/
public noncomputable def dom {V : Type} (w : WorldMap V) : Finset InvId :=
  w.finite_dom.toFinset

public theorem mem_dom_iff {V : Type} (w : WorldMap V) (i : InvId) :
    i ∈ w.dom ↔ (w.lookup i).isSome := by
  simp [dom]

public theorem dom_empty {V : Type} : (empty : WorldMap V).dom = ∅ := by
  ext i; simp [mem_dom_iff]

public theorem dom_insert {V : Type} (w : WorldMap V) (i : InvId) (v : V) :
    (w.insert i v).dom = Insert.insert i w.dom := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [mem_dom_iff]
  · simp [mem_dom_iff, hki]

public theorem dom_map {V₁ V₂ : Type} (f : V₁ → V₂) (w : WorldMap V₁) :
    (w.map f).dom = w.dom := by
  ext i; simp [mem_dom_iff]

/-- Any infinite namespace `N` contains a fresh invariant ID outside both `w.dom` and a finite
set `O` of currently open invariants. -/
public theorem exists_fresh_in_avoid {V : Type} (w : WorldMap V) (O : Finset InvId)
    {N : Mask} (hinf : N.Infinite) :
    ∃ i ∈ N, w.lookup i = none ∧ i ∉ O := by
  have hfin : (({k : InvId | (w.lookup k).isSome} : Set InvId) ∪ (O : Set InvId)).Finite :=
    w.finite_dom.union O.finite_toSet
  obtain ⟨i, hiN, hinot⟩ := (hinf.sdiff hfin).nonempty
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, not_or] at hinot
  refine ⟨i, hiN, ?_, hinot.2⟩
  cases h : w.lookup i with
  | none => rfl
  | some _ => exfalso; exact hinot.1 (by simp [h])

end WorldMap

/-- Step-indexed invariant predicates truncated to step indices `< k`.
- At `k = 0`, no strictly smaller step indices exist (`PUnit`).
- At `k + 1`, pairs a `k`-truncated predicate with a world-monotone level-`k` predicate. -/
@[expose] public def InvPred : ℕ → Type
  | 0 => PUnit
  | k + 1 =>
      InvPred k ×
      { f : WorldMap (InvPred k) → HeapLangRes → Prop //
        ∀ {w w' : WorldMap (InvPred k)} {r : HeapLangRes},
          WorldMap.Extends w w' → f w r → f w' r }

/-- Step-`k` invariant world: a finite map of invariant IDs to `InvPred k`. -/
public abbrev World (k : ℕ) : Type := WorldMap (InvPred k)

namespace InvPred

/-- Project a level-`(k + 1)` invariant predicate down to level `k`. -/
@[expose] public def stepDown {k : ℕ} (p : InvPred (k + 1)) : InvPred k := p.1

/-- Evaluate a level-`(k + 1)` invariant predicate at step index `k`. -/
@[expose] public def eval {k : ℕ} (p : InvPred (k + 1)) (w : World k) (r : HeapLangRes) : Prop :=
  p.2.1 w r

/-- World monotonicity of `InvPred.eval`. -/
public theorem eval_mono {k : ℕ} (p : InvPred (k + 1)) {w w' : World k} {r : HeapLangRes}
    (hw : WorldMap.Extends w w') (h : p.eval w r) : p.eval w' r :=
  p.2.2 hw h

/-- Restrict an `InvPred k` down to any smaller step index `j ≤ k`. -/
public def restrict : ∀ {j k : ℕ}, j ≤ k → InvPred k → InvPred j
  | j, 0, hjk, p => by
    have hj : j = 0 := Nat.le_zero.mp hjk
    exact hj ▸ p
  | j, k + 1, hjk, p =>
    if h : j = k + 1 then h ▸ p
    else restrict (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hjk h)) p.1

public theorem restrict_refl (k : ℕ) (p : InvPred k) : restrict (le_refl k) p = p := by
  cases k with
  | zero => rfl
  | succ k => simp [restrict]

public theorem restrict_succ (k : ℕ) (p : InvPred (k + 1)) :
    restrict (Nat.le_succ k) p = p.stepDown := by
  simp [restrict, restrict_refl, stepDown]

public theorem restrict_trans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (p : InvPred k) :
    restrict hij (restrict hjk p) = restrict (hij.trans hjk) p := by
  induction k generalizing i j with
  | zero =>
    have hj : j = 0 := Nat.le_zero.mp hjk
    have hi : i = 0 := Nat.le_zero.mp (hij.trans hjk)
    subst hi hj
    rfl
  | succ k ih =>
    by_cases hjk_eq : j = k + 1
    · subst hjk_eq
      rw [restrict_refl]
    · have hjk' : j ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hjk hjk_eq)
      have hik_ne : i ≠ k + 1 := by omega
      simp only [restrict, hjk_eq, hik_ne, ↓reduceDIte]
      exact ih hij hjk' p.1

end InvPred

namespace World

/-- Step a world down from `k + 1` to `k`. -/
public def stepDown {k : ℕ} (w : World (k + 1)) : World k :=
  w.map InvPred.stepDown

/-- Restrict a world from step index `k` to `j ≤ k`. -/
public def restrict {j k : ℕ} (hjk : j ≤ k) (w : World k) : World j :=
  w.map (InvPred.restrict hjk)

public theorem restrict_refl (k : ℕ) (w : World k) : restrict (le_refl k) w = w := by
  apply WorldMap.ext; funext i
  simp only [restrict, WorldMap.lookup_map]
  cases w.lookup i with
  | none => rfl
  | some p => simp [InvPred.restrict_refl]

public theorem restrict_succ (k : ℕ) (w : World (k + 1)) :
    restrict (Nat.le_succ k) w = w.stepDown := by
  apply WorldMap.ext; funext i
  simp only [restrict, stepDown, WorldMap.lookup_map]
  cases w.lookup i with
  | none => rfl
  | some p => simp [InvPred.restrict_succ]

public theorem restrict_trans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (w : World k) :
    restrict hij (restrict hjk w) = restrict (hij.trans hjk) w := by
  apply WorldMap.ext; funext id
  simp only [restrict, WorldMap.lookup_map, Option.map_map]
  cases w.lookup id with
  | none => rfl
  | some p => simp [Function.comp, InvPred.restrict_trans]

public theorem extends_restrict {j k : ℕ} (hjk : j ≤ k) {w₁ w₂ : World k}
    (h : WorldMap.Extends w₁ w₂) : WorldMap.Extends (restrict hjk w₁) (restrict hjk w₂) :=
  WorldMap.Extends.map _ h

public theorem extends_stepDown {k : ℕ} {w₁ w₂ : World (k + 1)}
    (h : WorldMap.Extends w₁ w₂) : WorldMap.Extends w₁.stepDown w₂.stepDown :=
  WorldMap.Extends.map _ h

end World

/-! ### Step-indexed impredicative propositions `IProp` -/

/-- Step-indexed impredicative separation-logic proposition over `HeapLangRes` and `World k`. -/
@[ext]
public structure IProp where
  /-- Semantic truth at step index `k`, invariant world `w : World k`, and resource `r`. -/
  holds : ∀ (k : ℕ), World k → HeapLangRes → Prop
  /-- Downward closure in the step index `k`. -/
  mono_step : ∀ {j k : ℕ} {w : World k} {r : HeapLangRes} (hjk : j ≤ k),
    holds k w r → holds j (World.restrict hjk w) r
  /-- Upward closure under world extension (allocating new invariants). -/
  mono_world : ∀ {k : ℕ} {w w' : World k} {r : HeapLangRes},
    WorldMap.Extends w w' → holds k w r → holds k w' r
  /-- Upward closure under valid resource framing. -/
  mono_res : ∀ {k : ℕ} {w : World k} {r r' : HeapLangRes},
    ResourceAlgebra.valid (ResourceAlgebra.op r r') →
    holds k w r → holds k w (ResourceAlgebra.op r r')

namespace IProp

/-- Truncate an `IProp` to a level-`k` `InvPred k` for storage inside `World k`. -/
public def trunc (P : IProp) : ∀ k : ℕ, InvPred k
  | 0 => PUnit.unit
  | k + 1 => (P.trunc k, ⟨fun w r => P.holds k w r, fun hw hp => P.mono_world hw hp⟩)

public theorem trunc_stepDown (P : IProp) (k : ℕ) :
    (P.trunc (k + 1)).stepDown = P.trunc k := by rfl

public theorem trunc_eval (P : IProp) (k : ℕ) (w : World k) (r : HeapLangRes) :
    (P.trunc (k + 1)).eval w r ↔ P.holds k w r := by rfl

public theorem trunc_restrict (P : IProp) {j k : ℕ} (hjk : j ≤ k) :
    InvPred.restrict hjk (P.trunc k) = P.trunc j := by
  induction k generalizing j with
  | zero =>
    have hj : j = 0 := Nat.le_zero.mp hjk
    subst hj; rfl
  | succ k ih =>
    by_cases h : j = k + 1
    · subst h; exact InvPred.restrict_refl (k + 1) (P.trunc (k + 1))
    · simp only [InvPred.restrict, h, ↓reduceDIte]
      exact ih (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hjk h))

/-- Convenience monotonicity combining `mono_step` and `mono_world`. -/
public theorem mono {P : IProp} {j k : ℕ} (hjk : j ≤ k) {w : World k} {w' : World j}
    {r : HeapLangRes} (hw : WorldMap.Extends (World.restrict hjk w) w')
    (hp : P.holds k w r) : P.holds j w' r :=
  P.mono_world hw (P.mono_step hjk hp)

end IProp

/-! ### Entailment, equivalence, and core BI connectives -/

/-- Semantic entailment `P ⊢ Q` (evaluated on all step indices, worlds, and valid resources). -/
public def Entails (P Q : IProp) : Prop :=
  ∀ (k : ℕ) (w : World k) (r : HeapLangRes),
    ResourceAlgebra.valid r → P.holds k w r → Q.holds k w r

/-- Semantic equivalence `P ⊣⊢ Q`. -/
public def IPropEquiv (P Q : IProp) : Prop :=
  Entails P Q ∧ Entails Q P

/-- True proposition `True`. -/
public def iTrue : IProp where
  holds _ _ _ := True
  mono_step _ _ := trivial
  mono_world _ _ := trivial
  mono_res _ _ := trivial

/-- False proposition `False`. -/
public def iFalse : IProp where
  holds _ _ _ := False
  mono_step _ h := h
  mono_world _ h := h
  mono_res _ h := h

/-- Pure meta-level proposition `⌜φ⌝`. -/
public def iPure (φ : Prop) : IProp where
  holds _ _ _ := φ
  mono_step _ h := h
  mono_world _ h := h
  mono_res _ h := h

/-- Conjunction `P ∧ Q`. -/
public def iAnd (P Q : IProp) : IProp where
  holds k w r := P.holds k w r ∧ Q.holds k w r
  mono_step hjk h := ⟨P.mono_step hjk h.1, Q.mono_step hjk h.2⟩
  mono_world hw h := ⟨P.mono_world hw h.1, Q.mono_world hw h.2⟩
  mono_res hv h := ⟨P.mono_res hv h.1, Q.mono_res hv h.2⟩

/-- Disjunction `P ∨ Q`. -/
public def iOr (P Q : IProp) : IProp where
  holds k w r := P.holds k w r ∨ Q.holds k w r
  mono_step hjk h := h.imp (P.mono_step hjk) (Q.mono_step hjk)
  mono_world hw h := h.imp (P.mono_world hw) (Q.mono_world hw)
  mono_res hv h := h.imp (P.mono_res hv) (Q.mono_res hv)

/-- Intuitionistic implication `P → Q`. -/
public def iImpl (P Q : IProp) : IProp where
  holds k w r :=
    ∀ (j : ℕ) (hjk : j ≤ k) (w' : World j) (r' : HeapLangRes),
      WorldMap.Extends (World.restrict hjk w) w' →
      ResourceAlgebra.valid (ResourceAlgebra.op r r') →
      P.holds j w' (ResourceAlgebra.op r r') →
      Q.holds j w' (ResourceAlgebra.op r r')
  mono_step hjk h i hij w' r' hw' hv hp :=
    h i (hij.trans hjk) w' r' (World.restrict_trans hij hjk _ ▸ hw') hv hp
  mono_world hw h j hjk w' r' hw' hv hp :=
    h j hjk w' r' ((World.extends_restrict hjk hw).trans hw') hv hp
  mono_res _ h j hjk w' r'' hw' hv hp := by
    rw [ResourceAlgebra.op_assoc] at hv hp ⊢
    exact h j hjk w' (ResourceAlgebra.op _ r'') hw' hv hp

/-- Universal quantification `∀ x, Φ x`. -/
public def iForall {α : Sort*} (Φ : α → IProp) : IProp where
  holds k w r := ∀ x, (Φ x).holds k w r
  mono_step hjk h x := (Φ x).mono_step hjk (h x)
  mono_world hw h x := (Φ x).mono_world hw (h x)
  mono_res hv h x := (Φ x).mono_res hv (h x)

/-- Existential quantification `∃ x, Φ x`. -/
public def iExists {α : Sort*} (Φ : α → IProp) : IProp where
  holds k w r := ∃ x, (Φ x).holds k w r
  mono_step hjk := fun ⟨x, hx⟩ => ⟨x, (Φ x).mono_step hjk hx⟩
  mono_world hw := fun ⟨x, hx⟩ => ⟨x, (Φ x).mono_world hw hx⟩
  mono_res hv := fun ⟨x, hx⟩ => ⟨x, (Φ x).mono_res hv hx⟩

/-- Separating conjunction `P ∗ Q`. -/
public def iSep (P Q : IProp) : IProp where
  holds k w r :=
    ∃ r₁ r₂ : HeapLangRes, r = ResourceAlgebra.op r₁ r₂ ∧ P.holds k w r₁ ∧ Q.holds k w r₂
  mono_step hjk := fun ⟨r₁, r₂, hr, h₁, h₂⟩ =>
    ⟨r₁, r₂, hr, P.mono_step hjk h₁, Q.mono_step hjk h₂⟩
  mono_world hw := fun ⟨r₁, r₂, hr, h₁, h₂⟩ =>
    ⟨r₁, r₂, hr, P.mono_world hw h₁, Q.mono_world hw h₂⟩
  mono_res hv := fun ⟨r₁, r₂, hr, h₁, h₂⟩ => by
    subst hr
    rw [ResourceAlgebra.op_assoc] at hv ⊢
    exact ⟨r₁, ResourceAlgebra.op r₂ _, rfl, h₁,
      Q.mono_res (ResourceAlgebra.valid_op_right hv) h₂⟩

/-- Separating implication (magic wand) `P -∗ Q`. -/
public def iWand (P Q : IProp) : IProp where
  holds k w r :=
    ∀ (j : ℕ) (hjk : j ≤ k) (w' : World j) (r' : HeapLangRes),
      WorldMap.Extends (World.restrict hjk w) w' →
      ResourceAlgebra.valid (ResourceAlgebra.op r r') →
      P.holds j w' r' →
      Q.holds j w' (ResourceAlgebra.op r r')
  mono_step hjk h i hij w' r' hw' hv hp :=
    h i (hij.trans hjk) w' r' (World.restrict_trans hij hjk _ ▸ hw') hv hp
  mono_world hw h j hjk w' r' hw' hv hp :=
    h j hjk w' r' ((World.extends_restrict hjk hw).trans hw') hv hp
  mono_res {k w r r_add} _ h j hjk w' r'' hw' hv hp := by
    rw [ResourceAlgebra.op_assoc] at hv ⊢
    have hv' : ResourceAlgebra.valid (ResourceAlgebra.op r (ResourceAlgebra.op r'' r_add)) := by
      rw [ResourceAlgebra.op_comm r'' r_add]; exact hv
    have hp' : P.holds j w' (ResourceAlgebra.op r'' r_add) :=
      P.mono_res (ResourceAlgebra.valid_op_right hv') hp
    have hq := h j hjk w' (ResourceAlgebra.op r'' r_add) hw' hv' hp'
    rwa [ResourceAlgebra.op_comm r'' r_add] at hq

/-- Persistence modality `□ P`. -/
public def iPersistently (P : IProp) : IProp where
  holds k w _ := P.holds k w ResourceAlgebra.unit
  mono_step hjk h := P.mono_step hjk h
  mono_world hw h := P.mono_world hw h
  mono_res _ h := h

/-- Later modality `▷ P`. -/
public def iLater (P : IProp) : IProp where
  holds
    | 0, _, _ => True
    | k + 1, w, r => P.holds k w.stepDown r
  mono_step {j k w r} hjk h := by
    cases k with
    | zero =>
      have hj : j = 0 := Nat.le_zero.mp hjk
      subst hj; trivial
    | succ k =>
      cases j with
      | zero => trivial
      | succ j =>
        have hj' : j ≤ k := Nat.le_of_succ_le_succ hjk
        have hstep : (World.restrict hjk w).stepDown = World.restrict hj' w.stepDown := by
          rw [← World.restrict_succ, ← World.restrict_succ,
            World.restrict_trans, World.restrict_trans]
        change P.holds j (World.restrict hjk w).stepDown r
        rw [hstep]
        exact P.mono_step hj' h
  mono_world {k w w' r} hw h := by
    cases k with
    | zero => trivial
    | succ k => exact P.mono_world (World.extends_stepDown hw) h
  mono_res {k w r r'} hv h := by
    cases k with
    | zero => trivial
    | succ k => exact P.mono_res hv h

/-- Except-0 modality `◇ P` (vacuously true at step index `0`, equal to `P` at `k + 1`). -/
public def iExcept0 (P : IProp) : IProp where
  holds
    | 0, _, _ => True
    | k + 1, w, r => P.holds (k + 1) w r
  mono_step {j k w r} hjk h := by
    cases k with
    | zero =>
      have hj : j = 0 := Nat.le_zero.mp hjk
      subst hj; trivial
    | succ k =>
      cases j with
      | zero => trivial
      | succ j => exact P.mono_step hjk h
  mono_world {k w w' r} hw h := by
    cases k with
    | zero => trivial
    | succ k => exact P.mono_world hw h
  mono_res {k w r r'} hv h := by
    cases k with
    | zero => trivial
    | succ k => exact P.mono_res hv h

/-- Ghost resource ownership `own r₀`. -/
public def iOwn (r₀ : HeapLangRes) : IProp where
  holds _ _ r := ResourceAlgebra.Included r₀ r
  mono_step _ h := h
  mono_world _ h := h
  mono_res _ h := by
    rcases ResourceAlgebra.included_iff.mp h with ⟨c, hc⟩
    exact ResourceAlgebra.included_iff.mpr ⟨ResourceAlgebra.op c _,
      by rw [hc, ResourceAlgebra.op_assoc]⟩

/-- Impredicative invariant assertion `knowInv i P` (persistent). -/
public def knowInv (i : InvId) (P : IProp) : IProp where
  holds k w _ := w.lookup i = some (P.trunc k)
  mono_step hjk h := by
    simp only [World.restrict, WorldMap.lookup_map, h, Option.map_some, P.trunc_restrict hjk]
  mono_world hw h := hw i (P.trunc _) h
  mono_res _ h := h

/-- Iterated separating conjunction `[∗ list] x ∈ l, Φ x`. -/
public def bigSepL {α : Type*} (Φ : α → IProp) : List α → IProp
  | [] => iTrue
  | x :: xs => iSep (Φ x) (bigSepL Φ xs)

/-- Validity of a proposition (`⊢ P`, i.e., `Entails iTrue P`). -/
public abbrev ValidIProp (P : IProp) : Prop := Entails iTrue P

/-! ### Specialized HeapLang^< ownership assertions (Sections 3.1 & 4) -/

/-- Heap points-to assertion `l ↦ v`. -/
public noncomputable abbrev pointsTo (l : Loc) (v : Val) : IProp :=
  iOwn (HeapLangRes.ofHeap (Auth.fragElem (HeapFrag.singleton l v)))

/-- Authoritative heap assertion `●_heap h` (held by `stateInterp`). -/
public noncomputable abbrev ownHeapAuth (h : Heap) : IProp :=
  iOwn (HeapLangRes.ofHeap (Auth.full (.ok h)))

/-- Authoritative call-permissions assertion `●_CP M` (held by `stateInterp`, Section 3.1). -/
public noncomputable abbrev ownCPAuth (M : Multiset CP) : IProp :=
  iOwn (HeapLangRes.ofCP (Auth.full M))

/-- Call-permissions fragment assertion `◯ M` (Section 3.1). -/
public noncomputable abbrev ownCPFrag (M : Multiset CP) : IProp :=
  iOwn (HeapLangRes.ofCP (Auth.fragElem M))

/-- Authoritative `in_progress` multiset at ghost name `γ` (`ownGhost γ (● M)`, Figure 15). -/
public noncomputable abbrev ownInProgAuth (γ : GName) (M : Multiset Val) : IProp :=
  iOwn (HeapLangRes.ofInProg γ (Auth.full M))

/-- Fragment of `in_progress` multiset at ghost name `γ` (`ownGhost γ (◯ M)`, Figure 15). -/
public noncomputable abbrev ownInProgFrag (γ : GName) (M : Multiset Val) : IProp :=
  iOwn (HeapLangRes.ofInProg γ (Auth.fragElem M))

/-- Pending offer one-shot token at ghost name `γ`. -/
public noncomputable abbrev ownOfferPending (γ : GName) : IProp :=
  iOwn (HeapLangRes.ofOffer γ .pending)

/-- Decided (persistent) offer one-shot token at ghost name `γ`. -/
public noncomputable abbrev ownOfferShot (γ : GName) (b : Bool) : IProp :=
  iOwn (HeapLangRes.ofOffer γ (.shot b))

/-! ### BI deduction rules, Löb induction, and Figure 18 later commuting rules -/

public theorem entails_refl (P : IProp) : Entails P P := fun _ _ _ _ h => h

public theorem entails_trans {P Q R : IProp} (h₁ : Entails P Q) (h₂ : Entails Q R) :
    Entails P R := fun k w r hv hp => h₂ k w r hv (h₁ k w r hv hp)

public theorem true_intro (P : IProp) : Entails P iTrue := fun _ _ _ _ _ => trivial

public theorem false_elim (P : IProp) : Entails iFalse P := fun _ _ _ _ h => False.elim h

public theorem pure_intro {P : IProp} {φ : Prop} (h : φ) : Entails P (iPure φ) :=
  fun _ _ _ _ _ => h

public theorem pure_elim {φ : Prop} {P Q : IProp} (h : φ → Entails P Q) :
    Entails (iSep (iPure φ) P) Q := by
  intro k w r hv ⟨r₁, r₂, hr, hφ, hp⟩
  subst hr
  exact h hφ k w (ResourceAlgebra.op r₁ r₂) hv
    (P.mono_res (ResourceAlgebra.op_comm r₁ r₂ ▸ hv) hp |> fun h' =>
      ResourceAlgebra.op_comm r₂ r₁ ▸ h')

public theorem pure_elim' {φ : Prop} {Q : IProp} (h : φ → ValidIProp Q) :
    Entails (iPure φ) Q := fun k w r hv hφ => h hφ k w r hv trivial

public theorem sep_comm_entails (P Q : IProp) : Entails (iSep P Q) (iSep Q P) := by
  intro k w r _ ⟨r₁, r₂, hr, h₁, h₂⟩
  exact ⟨r₂, r₁, hr.trans (ResourceAlgebra.op_comm r₁ r₂), h₂, h₁⟩

public theorem sep_assoc_left (P Q R : IProp) :
    Entails (iSep (iSep P Q) R) (iSep P (iSep Q R)) := by
  intro k w r _ ⟨r₁₂, r₃, hr, ⟨r₁, r₂, hr₁₂, h₁, h₂⟩, h₃⟩
  exact ⟨r₁, ResourceAlgebra.op r₂ r₃, by rw [hr, hr₁₂, ResourceAlgebra.op_assoc],
    h₁, ⟨r₂, r₃, rfl, h₂, h₃⟩⟩

public theorem sep_assoc_right (P Q R : IProp) :
    Entails (iSep P (iSep Q R)) (iSep (iSep P Q) R) := by
  intro k w r _ ⟨r₁, r₂₃, hr, h₁, ⟨r₂, r₃, hr₂₃, h₂, h₃⟩⟩
  exact ⟨ResourceAlgebra.op r₁ r₂, r₃, by rw [hr, hr₂₃, ResourceAlgebra.op_assoc],
    ⟨r₁, r₂, rfl, h₁, h₂⟩, h₃⟩

public theorem sep_true_right_elim (P : IProp) : Entails (iSep P iTrue) P := by
  intro k w r hv ⟨r₁, r₂, hr, h₁, _⟩
  subst hr
  exact P.mono_res hv h₁

public theorem sep_true_right_intro (P : IProp) : Entails P (iSep P iTrue) := by
  intro k w r _ hp
  exact ⟨r, ResourceAlgebra.unit, (ResourceAlgebra.op_unit r).symm, hp, trivial⟩

public theorem sep_true_left_elim (P : IProp) : Entails (iSep iTrue P) P :=
  entails_trans (sep_comm_entails iTrue P) (sep_true_right_elim P)

public theorem sep_true_left_intro (P : IProp) : Entails P (iSep iTrue P) :=
  entails_trans (sep_true_right_intro P) (sep_comm_entails P iTrue)

public theorem sep_mono {P₁ P₂ Q₁ Q₂ : IProp} (hP : Entails P₁ P₂) (hQ : Entails Q₁ Q₂) :
    Entails (iSep P₁ Q₁) (iSep P₂ Q₂) := by
  intro k w r hv ⟨r₁, r₂, hr, h₁, h₂⟩
  subst hr
  exact ⟨r₁, r₂, rfl, hP k w r₁ (ResourceAlgebra.valid_op_left r₁ r₂ hv) h₁,
    hQ k w r₂ (ResourceAlgebra.valid_op_right hv) h₂⟩

public theorem wand_intro {R P Q : IProp} (h : Entails (iSep R P) Q) :
    Entails R (iWand P Q) := by
  intro k w r _ hr j hjk w' r' hw' hv hp
  exact h j w' (ResourceAlgebra.op r r') hv ⟨r, r', rfl, R.mono hjk hw' hr, hp⟩

public theorem wand_elim {R P Q : IProp} (h : Entails R (iWand P Q)) :
    Entails (iSep R P) Q := by
  intro k w r hv ⟨r₁, r₂, hr, h₁, h₂⟩
  subst hr
  have hw := h k w r₁ (ResourceAlgebra.valid_op_left r₁ r₂ hv) h₁
  have hrefl : WorldMap.Extends (World.restrict (le_refl k) w) w := by
    rw [World.restrict_refl]; exact WorldMap.Extends.refl w
  exact hw k (le_refl k) w r₂ hrefl hv h₂

public theorem wand_elim_l (P Q : IProp) : Entails (iSep (iWand P Q) P) Q :=
  wand_elim (entails_refl (iWand P Q))

public theorem wand_elim_r (P Q : IProp) : Entails (iSep P (iWand P Q)) Q :=
  entails_trans (sep_comm_entails P (iWand P Q)) (wand_elim_l P Q)

public theorem wand_mono {P₁ P₂ Q₁ Q₂ : IProp} (hP : Entails P₂ P₁) (hQ : Entails Q₁ Q₂) :
    Entails (iWand P₁ Q₁) (iWand P₂ Q₂) := by
  refine wand_intro ?_
  refine entails_trans (sep_mono (entails_refl _) hP) ?_
  exact entails_trans (wand_elim_l P₁ Q₁) hQ

public theorem and_intro {R P Q : IProp} (h₁ : Entails R P) (h₂ : Entails R Q) :
    Entails R (iAnd P Q) := fun k w r hv hr => ⟨h₁ k w r hv hr, h₂ k w r hv hr⟩

public theorem and_elim_left (P Q : IProp) : Entails (iAnd P Q) P := fun _ _ _ _ h => h.1

public theorem and_elim_right (P Q : IProp) : Entails (iAnd P Q) Q := fun _ _ _ _ h => h.2

public theorem or_intro_left (P Q : IProp) : Entails P (iOr P Q) := fun _ _ _ _ h => Or.inl h

public theorem or_intro_right (P Q : IProp) : Entails Q (iOr P Q) := fun _ _ _ _ h => Or.inr h

public theorem or_elim {P Q R : IProp} (h₁ : Entails P R) (h₂ : Entails Q R) :
    Entails (iOr P Q) R := fun k w r hv h => h.elim (h₁ k w r hv) (h₂ k w r hv)

public theorem exists_intro {α : Sort*} (Φ : α → IProp) (x : α) :
    Entails (Φ x) (iExists Φ) := fun _ _ _ _ h => ⟨x, h⟩

public theorem exists_elim {α : Sort*} {Φ : α → IProp} {Q : IProp}
    (h : ∀ x, Entails (Φ x) Q) : Entails (iExists Φ) Q :=
  fun k w r hv ⟨x, hx⟩ => h x k w r hv hx

public theorem sep_exists_left {α : Sort*} (Φ : α → IProp) (Q : IProp) :
    Entails (iSep (iExists Φ) Q) (iExists fun x => iSep (Φ x) Q) := by
  intro k w r _ ⟨r₁, r₂, hr, ⟨x, hx⟩, hq⟩
  exact ⟨x, r₁, r₂, hr, hx, hq⟩

public theorem sep_exists_right {α : Sort*} (P : IProp) (Φ : α → IProp) :
    Entails (iSep P (iExists Φ)) (iExists fun x => iSep P (Φ x)) := by
  intro k w r _ ⟨r₁, r₂, hr, hp, ⟨x, hx⟩⟩
  exact ⟨x, r₁, r₂, hr, hp, hx⟩

public theorem forall_intro {α : Sort*} {P : IProp} {Φ : α → IProp}
    (h : ∀ x, Entails P (Φ x)) : Entails P (iForall Φ) :=
  fun k w r hv hp x => h x k w r hv hp

public theorem forall_elim {α : Sort*} (Φ : α → IProp) (x : α) :
    Entails (iForall Φ) (Φ x) := fun _ _ _ _ h => h x

local instance instStdAssocHeapLangRes :
    Std.Associative (ResourceAlgebra.op : HeapLangRes → HeapLangRes → HeapLangRes) where
  assoc := ResourceAlgebra.op_assoc

local instance instStdCommHeapLangRes :
    Std.Commutative (ResourceAlgebra.op : HeapLangRes → HeapLangRes → HeapLangRes) where
  comm := ResourceAlgebra.op_comm

/-- Combining and splitting `iOwn`. -/
public theorem own_op_equiv (r₁ r₂ : HeapLangRes) :
    IPropEquiv (iOwn (ResourceAlgebra.op r₁ r₂)) (iSep (iOwn r₁) (iOwn r₂)) := by
  constructor
  · intro k w r _ h
    rcases ResourceAlgebra.included_iff.mp h with ⟨c, hc⟩
    exact ⟨r₁, ResourceAlgebra.op r₂ c, by rw [hc, ResourceAlgebra.op_assoc],
      ResourceAlgebra.included_refl r₁, ResourceAlgebra.included_iff.mpr ⟨c, rfl⟩⟩
  · intro k w r _ ⟨a, b, hr, h₁, h₂⟩
    rcases ResourceAlgebra.included_iff.mp h₁ with ⟨c₁, ha⟩
    rcases ResourceAlgebra.included_iff.mp h₂ with ⟨c₂, hb⟩
    refine ResourceAlgebra.included_iff.mpr ⟨ResourceAlgebra.op c₁ c₂, ?_⟩
    rw [hr, ha, hb]; ac_rfl

/-- Ownership implies resource validity. -/
public theorem own_valid (r₀ : HeapLangRes) :
    Entails (iOwn r₀) (iPure (ResourceAlgebra.valid r₀)) := by
  intro _ _ _ hv h
  rcases ResourceAlgebra.included_iff.mp h with ⟨c, hc⟩
  exact ResourceAlgebra.valid_op_left r₀ c (hc ▸ hv)

/-- Unit ownership holds unconditionally. -/
public theorem own_unit_intro : ValidIProp (iOwn ResourceAlgebra.unit) :=
  fun _ _ r _ _ => ResourceAlgebra.included_iff.mpr ⟨r, (ResourceAlgebra.unit_op r).symm⟩

/-- Splitting and combining call-permission fragments:
`◯ (M₁ + M₂) ⊣⊢ ◯ M₁ ∗ ◯ M₂` (Section 3.1, line 636). -/
public theorem ownCPFrag_add (M₁ M₂ : Multiset CP) :
    IPropEquiv (ownCPFrag (M₁ + M₂)) (iSep (ownCPFrag M₁) (ownCPFrag M₂)) := by
  unfold ownCPFrag
  have heq : HeapLangRes.ofCP (Auth.fragElem (M₁ + M₂)) =
      ResourceAlgebra.op (HeapLangRes.ofCP (Auth.fragElem M₁))
        (HeapLangRes.ofCP (Auth.fragElem M₂)) := by
    rw [← HeapLangRes.ofCP_op, ← Auth.fragElem_op]
    rfl
  rw [heq]
  exact own_op_equiv _ _

/-- Validity of `● M ∗ ◯ N` implies `N ≤ M` for call permissions. -/
public theorem ownCP_auth_frag_valid (M N : Multiset CP) :
    Entails (iSep (ownCPAuth M) (ownCPFrag N)) (iPure (N ≤ M)) := by
  refine entails_trans (own_op_equiv _ _).2 ?_
  refine entails_trans (own_valid _) ?_
  intro _ _ _ _ hv
  have hcp := hv.2.1
  change ResourceAlgebra.valid (ResourceAlgebra.op (Auth.full M) (Auth.fragElem N)) at hcp
  exact (Auth.valid_multiset_full_frag M N).mp hcp

/-- Validity of `● in_progress ∗ ◯ N` implies `N ≤ in_progress`. -/
public theorem ownInProg_auth_frag_valid (γ : GName) (M N : Multiset Val) :
    Entails (iSep (ownInProgAuth γ M) (ownInProgFrag γ N)) (iPure (N ≤ M)) := by
  refine entails_trans (own_op_equiv _ _).2 ?_
  refine entails_trans (own_valid _) ?_
  intro _ _ _ _ hv
  have hg := hv.2.2.1 γ
  change ResourceAlgebra.valid
    (ResourceAlgebra.op ((GhostMap.singleton γ (Auth.full M)).lookup γ)
      ((GhostMap.singleton γ (Auth.fragElem N)).lookup γ)) at hg
  rw [GhostMap.lookup_singleton_self, GhostMap.lookup_singleton_self] at hg
  exact (Auth.valid_multiset_full_frag M N).mp hg

/-- Validity of `●_heap h ∗ l ↦ v` implies `h.lookup l = some v`. -/
public theorem ownHeap_pointsTo_valid (h : Heap) (l : Loc) (v : Val) :
    Entails (iSep (ownHeapAuth h) (pointsTo l v)) (iPure (h.lookup l = some v)) := by
  refine entails_trans (own_op_equiv _ _).2 ?_
  refine entails_trans (own_valid _) ?_
  intro _ _ _ _ hv
  exact HeapFrag.lookup_of_auth_valid hv.1

/-- Persistence duplication and elimination. -/
public theorem persistently_dup (P : IProp) :
    Entails (iPersistently P) (iSep (iPersistently P) (iPersistently P)) :=
  fun _ _ r _ h => ⟨ResourceAlgebra.unit, r, (ResourceAlgebra.unit_op r).symm, h, h⟩

public theorem persistently_elim (P : IProp) : Entails (iPersistently P) P := by
  intro k w r hv h
  have h' : ResourceAlgebra.valid (ResourceAlgebra.op ResourceAlgebra.unit r) := by
    rwa [ResourceAlgebra.unit_op]
  simpa [ResourceAlgebra.unit_op] using P.mono_res h' h

/-- Invariants are persistent and duplicable. -/
public theorem knowInv_persistent (i : InvId) (P : IProp) :
    Entails (knowInv i P) (iPersistently (knowInv i P)) := fun _ _ _ _ h => h

public theorem knowInv_dup (i : InvId) (P : IProp) :
    Entails (knowInv i P) (iSep (knowInv i P) (knowInv i P)) :=
  entails_trans (knowInv_persistent i P)
    (entails_trans (persistently_dup _) (sep_mono (persistently_elim _) (persistently_elim _)))

/-- Decided offer tokens are duplicable (`shot b • shot b = shot b`). -/
public theorem ownOfferShot_dup (γ : GName) (b : Bool) :
    Entails (ownOfferShot γ b) (iSep (ownOfferShot γ b) (ownOfferShot γ b)) := by
  unfold ownOfferShot
  have heq : HeapLangRes.ofOffer γ (.shot b) =
      ResourceAlgebra.op (HeapLangRes.ofOffer γ (.shot b)) (HeapLangRes.ofOffer γ (.shot b)) := by
    rw [← HeapLangRes.ofOffer_op, OneShot.op_shot_self]
  conv_lhs => rw [heq]
  exact (own_op_equiv _ _).1

/-- Two decided offer tokens at the same ghost name `γ` must agree. -/
public theorem ownOfferShot_agree (γ : GName) (b₁ b₂ : Bool) :
    Entails (iSep (ownOfferShot γ b₁) (ownOfferShot γ b₂)) (iPure (b₁ = b₂)) := by
  refine entails_trans (own_op_equiv _ _).2 ?_
  refine entails_trans (own_valid _) ?_
  intro _ _ _ _ hv
  have hg := hv.2.2.2.1 γ
  change ResourceAlgebra.valid
    (ResourceAlgebra.op ((GhostMap.singleton γ (OneShot.shot b₁)).lookup γ)
      ((GhostMap.singleton γ (OneShot.shot b₂)).lookup γ)) at hg
  rw [GhostMap.lookup_singleton_self, GhostMap.lookup_singleton_self] at hg
  exact OneShot.shot_agree hg

/-- Later introduction and monotonicity. -/
public theorem later_intro (P : IProp) : Entails P (iLater P) := by
  intro k w r _ hp
  cases k with
  | zero => trivial
  | succ k =>
    change P.holds k w.stepDown r
    rw [← World.restrict_succ k w]
    exact P.mono_step (Nat.le_succ k) hp

public theorem later_mono {P Q : IProp} (h : Entails P Q) : Entails (iLater P) (iLater Q) := by
  intro k w r hv hp
  cases k with
  | zero => trivial
  | succ k => exact h k w.stepDown r hv hp

/-- Standard Iris Löb induction rule: if `P` is provable from `▷ P` under a persistent context
`□ R`, then `□ R ⊢ P` (used for recursive function verification in Section 4). -/
public theorem loeb_persistent {R P : IProp}
    (h : Entails (iSep (iPersistently R) (iLater P)) P) :
    Entails (iPersistently R) P := by
  intro k
  induction k with
  | zero =>
    intro w r hv hr
    exact h 0 w r hv ⟨r, ResourceAlgebra.unit, (ResourceAlgebra.op_unit r).symm, hr, trivial⟩
  | succ k ih =>
    intro w r hv hr
    have hr' : R.holds k w.stepDown ResourceAlgebra.unit := by
      rw [← World.restrict_succ k w]
      exact R.mono_step (Nat.le_succ k) hr
    have hprev : P.holds k w.stepDown ResourceAlgebra.unit :=
      ih w.stepDown ResourceAlgebra.unit ResourceAlgebra.valid_unit hr'
    exact h (k + 1) w r hv
      ⟨r, ResourceAlgebra.unit, (ResourceAlgebra.op_unit r).symm, hr, hprev⟩

/-- Löb induction in boxed-wand form: `□ (▷ P -∗ P) ⊢ P`. -/
public theorem loeb (P : IProp) : Entails (iPersistently (iWand (iLater P) P)) P :=
  loeb_persistent
    (entails_trans (sep_mono (persistently_elim _) (entails_refl _)) (wand_elim_l _ _))

/-- Parameterized Löb induction for recursive functions: if `▷ P ⊢ P`, then `⊢ P`. -/
public theorem loeb_valid {P : IProp} (h : Entails (iLater P) P) : ValidIProp P := by
  have htr : Entails iTrue (iPersistently iTrue) := fun _ _ _ _ _ => trivial
  exact entails_trans htr (loeb_persistent (entails_trans (sep_true_left_elim (iLater P)) h))

/-- Figure 18 (`LaterSep`): `▷ (P ∗ Q) ⊣⊢ ▷ P ∗ ▷ Q` holds in our step-indexed model. -/
public theorem later_sep_equiv (P Q : IProp) :
    IPropEquiv (iLater (iSep P Q)) (iSep (iLater P) (iLater Q)) := by
  constructor
  · intro k w r _ h
    cases k with
    | zero => exact ⟨r, ResourceAlgebra.unit, (ResourceAlgebra.op_unit r).symm, trivial, trivial⟩
    | succ k =>
      rcases h with ⟨r₁, r₂, hr, h₁, h₂⟩
      exact ⟨r₁, r₂, hr, h₁, h₂⟩
  · intro k w r _ ⟨r₁, r₂, hr, h₁, h₂⟩
    cases k with
    | zero => trivial
    | succ k => exact ⟨r₁, r₂, hr, h₁, h₂⟩

/-- Figure 18 (`LaterExists`): for any inhabited type `α`, `▷ (∃ x : α, Φ x) ⊣⊢ ∃ x : α, ▷ (Φ x)`
holds in our step-indexed model. -/
public theorem later_exists_equiv {α : Sort*} [Inhabited α] (Φ : α → IProp) :
    IPropEquiv (iLater (iExists Φ)) (iExists fun x => iLater (Φ x)) := by
  constructor
  · intro k w r _ h
    cases k with
    | zero => exact ⟨default, trivial⟩
    | succ k =>
      rcases h with ⟨x, hx⟩
      exact ⟨x, hx⟩
  · intro k w r _ ⟨x, hx⟩
    cases k with
    | zero => trivial
    | succ k => exact ⟨x, hx⟩

/-! ### World satisfaction `WorldSat` and Fancy Updates `|={E₁, E₂}=> P` -/

/-- Step-down monotonicity invariant for `InvPred k`: evaluation is preserved under `stepDown`. -/
public def InvPred.StepMono : ∀ {k : ℕ}, InvPred k → Prop
  | 0, _ => True
  | 1, _ => True
  | _ + 2, p =>
      InvPred.StepMono p.1 ∧
      ∀ (w : World (_ + 1)) (r : HeapLangRes), p.eval w r → p.stepDown.eval w.stepDown r

/-- Every truncated `IProp` satisfies `InvPred.StepMono`. -/
public theorem IProp.trunc_stepMono (P : IProp) : ∀ k : ℕ, (P.trunc k).StepMono
  | 0 => trivial
  | 1 => trivial
  | k + 2 => ⟨P.trunc_stepMono (k + 1), fun w r h => by
      have h' := P.mono_step (Nat.le_succ k) h
      rwa [World.restrict_succ] at h'⟩

/-- World satisfaction at step index `k + 1`: tracks the finite set `O : Finset InvId` of
currently open invariants (via `● O` in `openInvs` and `ok O` in `mask`) together with a
resource partition `f` satisfying every allocated closed invariant `i ∈ w.dom \ O` at step `k`. -/
public def WorldSat (k : ℕ) (w : World (k + 1)) (r : HeapLangRes) : Prop :=
  ∃ (O : Finset InvId) (f : InvId → HeapLangRes),
    r = ResourceAlgebra.op
          (ResourceAlgebra.op (HeapLangRes.ofMask (.ok (O : Set InvId)))
            (HeapLangRes.ofOpenInvs (Auth.full (O.val))))
          (ResourceAlgebra.finsetOp (w.dom.filter (· ∉ O)) f) ∧
    (∀ i p, w.lookup i = some p → p.StepMono) ∧
    ∀ i ∈ w.dom.filter (· ∉ O), ∀ p, w.lookup i = some p → p.eval w.stepDown (f i)

/-- The initial empty world satisfies `WorldSat` with resource `●_openInvs 0` (at any `k`). -/
public theorem worldSat_empty (k : ℕ) :
    WorldSat k (WorldMap.empty : World (k + 1))
      (HeapLangRes.ofOpenInvs (Auth.full (0 : Multiset InvId))) := by
  refine ⟨∅, fun _ => ResourceAlgebra.unit, ?_, ?_, ?_⟩
  · simp only [Finset.coe_empty, Finset.empty_val, WorldMap.dom_empty, Finset.filter_empty,
      ResourceAlgebra.finsetOp_empty, ResourceAlgebra.op_unit]
    have hmask : HeapLangRes.ofMask (.ok (∅ : Set InvId)) = ResourceAlgebra.unit := rfl
    rw [hmask, ResourceAlgebra.unit_op]
  · intro i p hp; simp at hp
  · intro i hi; simp [WorldMap.dom_empty] at hi

/-- Step-down preservation of `WorldSat` (used in `wp_adequacy` across each program step). -/
public theorem WorldSat.stepDown {k : ℕ} {w : World (k + 2)} {r : HeapLangRes}
    (h : WorldSat (k + 1) w r) : WorldSat k w.stepDown r := by
  rcases h with ⟨O, f, hr, hmono, hsat⟩
  refine ⟨O, f, ?_, ?_, ?_⟩
  · simpa [World.stepDown, WorldMap.dom_map] using hr
  · intro i p hp
    simp only [World.stepDown, WorldMap.lookup_map, Option.map_eq_some_iff] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact (hmono i q hq).1
  · intro i hi p hp
    simp only [World.stepDown, WorldMap.lookup_map, Option.map_eq_some_iff] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hi' : i ∈ w.dom.filter (· ∉ O) := by
      simpa [World.stepDown, WorldMap.dom_map] using hi
    exact (hmono i q hq).2 w.stepDown (f i) (hsat i hi' q hq)

/-- Mask-indexed fancy update modality `|={E₁, E₂}=> P` (`fupd E₁ E₂ P`), matching Iris's
world-satisfaction semantics with `ownE` (`MaskRA`) and `ownD` (`openInvs`). -/
public def fupd (E₁ E₂ : Mask) (P : IProp) : IProp where
  holds k w r :=
    ∀ (j : ℕ) (hjk : j + 1 ≤ k) (w' : World (j + 1)) (r_f r_w : HeapLangRes),
      WorldMap.Extends (World.restrict hjk w) w' →
      WorldSat j w' r_w →
      ResourceAlgebra.valid
        (ResourceAlgebra.op (ResourceAlgebra.op r (HeapLangRes.ofMask (.ok E₁)))
          (ResourceAlgebra.op r_f r_w)) →
      ∃ (w'' : World (j + 1)) (r' r_w' : HeapLangRes),
        WorldMap.Extends w' w'' ∧
        WorldSat j w'' r_w' ∧
        ResourceAlgebra.valid
          (ResourceAlgebra.op (ResourceAlgebra.op r' (HeapLangRes.ofMask (.ok E₂)))
            (ResourceAlgebra.op r_f r_w')) ∧
        P.holds (j + 1) w'' r'
  mono_step hjk h i hi w' r_f r_w hw' hws hv :=
    h i (hi.trans hjk) w' r_f r_w (World.restrict_trans hi hjk _ ▸ hw') hws hv
  mono_world hw h j hjk w' r_f r_w hw' hws hv :=
    h j hjk w' r_f r_w ((World.extends_restrict hjk hw).trans hw') hws hv
  mono_res {k w r r_add} _ h j hjk w' r_f r_w hw' hws hv := by
    have heq : ResourceAlgebra.op (ResourceAlgebra.op (ResourceAlgebra.op r r_add)
        (HeapLangRes.ofMask (.ok E₁))) (ResourceAlgebra.op r_f r_w) =
      ResourceAlgebra.op (ResourceAlgebra.op r (HeapLangRes.ofMask (.ok E₁)))
        (ResourceAlgebra.op (ResourceAlgebra.op r_add r_f) r_w) := by ac_rfl
    obtain ⟨w'', r', r_w', hwe, hws', hv'', hp⟩ :=
      h j hjk w' (ResourceAlgebra.op r_add r_f) r_w hw' hws (heq ▸ hv)
    have heq' : ResourceAlgebra.op (ResourceAlgebra.op (ResourceAlgebra.op r' r_add)
        (HeapLangRes.ofMask (.ok E₂))) (ResourceAlgebra.op r_f r_w') =
      ResourceAlgebra.op (ResourceAlgebra.op r' (HeapLangRes.ofMask (.ok E₂)))
        (ResourceAlgebra.op (ResourceAlgebra.op r_add r_f) r_w') := by ac_rfl
    have hv2 : ResourceAlgebra.valid (ResourceAlgebra.op r' r_add) :=
      ResourceAlgebra.valid_op_left _ _
        (ResourceAlgebra.valid_op_left _ _ (heq'.symm ▸ hv''))
    exact ⟨w'', ResourceAlgebra.op r' r_add, r_w', hwe, hws', heq'.symm ▸ hv'',
      P.mono_res hv2 hp⟩

/-- Introducing a fancy update without changing masks. -/
public theorem fupd_intro (E : Mask) (P : IProp) : Entails P (fupd E E P) := by
  intro k w r _ hp j hjk w' r_f r_w hw' hws hv
  exact ⟨w', r, r_w, WorldMap.Extends.refl w', hws, hv, P.mono hjk hw' hp⟩

/-- Monadic bind / transitivity of fancy updates. -/
public theorem fupd_trans (E₁ E₂ E₃ : Mask) (P : IProp) :
    Entails (fupd E₁ E₂ (fupd E₂ E₃ P)) (fupd E₁ E₃ P) := by
  intro k w r _ h j hjk w' r_f r_w hw' hws hv
  obtain ⟨w₁, r₁, r_w1, hw₁, hws₁, hv₁, h₂⟩ := h j hjk w' r_f r_w hw' hws hv
  have hrefl : WorldMap.Extends (World.restrict (le_refl (j + 1)) w₁) w₁ := by
    rw [World.restrict_refl]; exact WorldMap.Extends.refl w₁
  obtain ⟨w₂, r₂, r_w2, hw₂, hws₂, hv₂, hp⟩ := h₂ j (le_refl _) w₁ r_f r_w1 hrefl hws₁ hv₁
  exact ⟨w₂, r₂, r_w2, hw₁.trans hw₂, hws₂, hv₂, hp⟩

/-- Monotonicity of fancy updates. -/
public theorem fupd_mono (E₁ E₂ : Mask) {P Q : IProp} (h : Entails P Q) :
    Entails (fupd E₁ E₂ P) (fupd E₁ E₂ Q) := by
  intro k w r _ hf j hjk w' r_f r_w hw' hws hv
  obtain ⟨w'', r', r_w', hwe, hws', hv', hp⟩ := hf j hjk w' r_f r_w hw' hws hv
  have hvr' : ResourceAlgebra.valid r' :=
    ResourceAlgebra.valid_op_left _ _ (ResourceAlgebra.valid_op_left _ _ hv')
  exact ⟨w'', r', r_w', hwe, hws', hv', h (j + 1) w'' r' hvr' hp⟩

/-- Framing a proposition across a fancy update. -/
public theorem fupd_frame_r (E₁ E₂ : Mask) (P Q : IProp) :
    Entails (iSep (fupd E₁ E₂ P) Q) (fupd E₁ E₂ (iSep P Q)) := by
  intro k w r _ ⟨r₁, r₂, hr, hf, hq⟩ j hjk w' r_f r_w hw' hws hv
  subst hr
  have heq : ResourceAlgebra.op (ResourceAlgebra.op (ResourceAlgebra.op r₁ r₂)
      (HeapLangRes.ofMask (.ok E₁))) (ResourceAlgebra.op r_f r_w) =
    ResourceAlgebra.op (ResourceAlgebra.op r₁ (HeapLangRes.ofMask (.ok E₁)))
      (ResourceAlgebra.op (ResourceAlgebra.op r₂ r_f) r_w) := by ac_rfl
  obtain ⟨w'', r₁', r_w', hwe, hws', hv', hp⟩ :=
    hf j hjk w' (ResourceAlgebra.op r₂ r_f) r_w hw' hws (heq ▸ hv)
  have heq' : ResourceAlgebra.op (ResourceAlgebra.op (ResourceAlgebra.op r₁' r₂)
      (HeapLangRes.ofMask (.ok E₂))) (ResourceAlgebra.op r_f r_w') =
    ResourceAlgebra.op (ResourceAlgebra.op r₁' (HeapLangRes.ofMask (.ok E₂)))
      (ResourceAlgebra.op (ResourceAlgebra.op r₂ r_f) r_w') := by ac_rfl
  exact ⟨w'', ResourceAlgebra.op r₁' r₂, r_w', hwe, hws', heq'.symm ▸ hv',
    ⟨r₁', r₂, rfl, hp, Q.mono hjk (hw'.trans hwe) hq⟩⟩

/-- Framing a proposition on the left across a fancy update. -/
public theorem fupd_frame_l (E₁ E₂ : Mask) (P Q : IProp) :
    Entails (iSep P (fupd E₁ E₂ Q)) (fupd E₁ E₂ (iSep P Q)) :=
  entails_trans (sep_comm_entails _ _)
    (entails_trans (fupd_frame_r E₁ E₂ Q P) (fupd_mono E₁ E₂ (sep_comm_entails Q P)))

/-- Mask-frame rule: a fancy update from `E₁` to `E₂` lifts to `E₁ ∪ E_f` to `E₂ ∪ E_f` for any
disjoint frame mask `E_f`. -/
public theorem fupd_mask_frame {E₁ E₂ Ef : Mask} (hd₁ : Disjoint E₁ Ef) (hd₂ : Disjoint E₂ Ef)
    (P : IProp) : Entails (fupd E₁ E₂ P) (fupd (E₁ ∪ Ef) (E₂ ∪ Ef) P) := by
  intro k w r _ hf j hjk w' r_f r_w hw' hws hv
  have hm₁ : HeapLangRes.ofMask (.ok (E₁ ∪ Ef)) =
      ResourceAlgebra.op (HeapLangRes.ofMask (.ok E₁)) (HeapLangRes.ofMask (.ok Ef)) := by
    rw [← HeapLangRes.ofMask_op, MaskRA.op_disjoint hd₁]
  have hm₂ : HeapLangRes.ofMask (.ok (E₂ ∪ Ef)) =
      ResourceAlgebra.op (HeapLangRes.ofMask (.ok E₂)) (HeapLangRes.ofMask (.ok Ef)) := by
    rw [← HeapLangRes.ofMask_op, MaskRA.op_disjoint hd₂]
  have hv' : ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op r (HeapLangRes.ofMask (.ok E₁)))
        (ResourceAlgebra.op (ResourceAlgebra.op (HeapLangRes.ofMask (.ok Ef)) r_f) r_w)) := by
    rw [hm₁] at hv
    convert hv using 1; ac_rfl
  obtain ⟨w'', r', r_w', hwe, hws', hv'', hp⟩ :=
    hf j hjk w' (ResourceAlgebra.op (HeapLangRes.ofMask (.ok Ef)) r_f) r_w hw' hws hv'
  refine ⟨w'', r', r_w', hwe, hws', ?_, hp⟩
  rw [hm₂]
  convert hv'' using 1; ac_rfl

/-- Mask subset rule: if `E₁ ⊆ E₂`, then `|={E₁, E₁}=> P ⊢ |={E₂, E₂}=> P`. -/
public theorem fupd_mask_mono {E₁ E₂ : Mask} (hsub : E₁ ⊆ E₂) (P : IProp) :
    Entails (fupd E₁ E₁ P) (fupd E₂ E₂ P) := by
  have hd : Disjoint E₁ (E₂ \ E₁) := disjoint_sdiff_self_right
  have hu : E₁ ∪ (E₂ \ E₁) = E₂ := Set.union_sdiff_cancel hsub
  simpa [hu] using fupd_mask_frame hd hd P

/-- Mask shrinking/restoring helper: `E₂ ⊆ E₁ → ⊢ |={E₁, E₂}=> |={E₂, E₁}=> True`. -/
public theorem fupd_mask_subseteq {E₁ E₂ : Mask} (hsub : E₂ ⊆ E₁) :
    ValidIProp (fupd E₁ E₂ (fupd E₂ E₁ iTrue)) := by
  have hd : Disjoint E₂ (E₁ \ E₂) := disjoint_sdiff_self_right
  have hu : E₂ ∪ (E₁ \ E₂) = E₁ := Set.union_sdiff_cancel hsub
  intro k w r _ _ j hjk w' r_f r_w hw' hws hv
  have hm : HeapLangRes.ofMask (.ok E₁) =
      ResourceAlgebra.op (HeapLangRes.ofMask (.ok E₂)) (HeapLangRes.ofMask (.ok (E₁ \ E₂))) := by
    rw [← HeapLangRes.ofMask_op, MaskRA.op_disjoint hd, hu]
  rw [hm] at hv
  have hv1 : ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op (HeapLangRes.ofMask (.ok (E₁ \ E₂)))
        (HeapLangRes.ofMask (.ok E₂))) (ResourceAlgebra.op r_f r_w)) := by
    have hstep := ResourceAlgebra.valid_op_right
      (a := r) (b := ResourceAlgebra.op (ResourceAlgebra.op (HeapLangRes.ofMask (.ok E₂))
        (HeapLangRes.ofMask (.ok (E₁ \ E₂)))) (ResourceAlgebra.op r_f r_w))
      (by rwa [← ResourceAlgebra.op_assoc])
    rwa [ResourceAlgebra.op_comm (HeapLangRes.ofMask (.ok (E₁ \ E₂)))]
  refine ⟨w', HeapLangRes.ofMask (.ok (E₁ \ E₂)), r_w, WorldMap.Extends.refl w', hws, hv1, ?_⟩
  intro j₂ hj₂ w₂ r_f2 r_w2 hw₂ hws₂ hv₂
  refine ⟨w₂, ResourceAlgebra.unit, r_w2, WorldMap.Extends.refl w₂, hws₂, ?_, trivial⟩
  rw [ResourceAlgebra.unit_op, hm, ResourceAlgebra.op_comm (HeapLangRes.ofMask (.ok E₂))]
  exact hv₂

/-- Fancy updates absorb `◇` (`iExcept0`). -/
public theorem fupd_except0 (E₁ E₂ : Mask) (P : IProp) :
    Entails (iExcept0 (fupd E₁ E₂ P)) (fupd E₁ E₂ P) := by
  intro k w r _ h j hjk w' r_f r_w hw' hws hv
  cases k with
  | zero => omega
  | succ k => exact h j hjk w' r_f r_w hw' hws hv

/-- Timelessness predicate: a proposition whose truth is preserved when stepping up `k → k + 1`. -/
public def IsTimeless (P : IProp) : Prop :=
  ∀ (k : ℕ) (w : World (k + 1)) (r : HeapLangRes), P.holds k w.stepDown r → P.holds (k + 1) w r

public theorem isTimeless_iTrue : IsTimeless iTrue := fun _ _ _ _ => trivial
public theorem isTimeless_iFalse : IsTimeless iFalse := fun _ _ _ h => h
public theorem isTimeless_iPure (φ : Prop) : IsTimeless (iPure φ) := fun _ _ _ h => h
public theorem isTimeless_iOwn (r₀ : HeapLangRes) : IsTimeless (iOwn r₀) := fun _ _ _ h => h
public theorem isTimeless_pointsTo (l : Loc) (v : Val) : IsTimeless (pointsTo l v) :=
  isTimeless_iOwn _
public theorem isTimeless_ownCPFrag (M : Multiset CP) : IsTimeless (ownCPFrag M) :=
  isTimeless_iOwn _
public theorem isTimeless_ownInProgAuth (γ : GName) (M : Multiset Val) :
    IsTimeless (ownInProgAuth γ M) := isTimeless_iOwn _
public theorem isTimeless_ownInProgFrag (γ : GName) (M : Multiset Val) :
    IsTimeless (ownInProgFrag γ M) := isTimeless_iOwn _
public theorem isTimeless_iSep {P Q : IProp} (hP : IsTimeless P) (hQ : IsTimeless Q) :
    IsTimeless (iSep P Q) :=
  fun k w _ ⟨r₁, r₂, hr, h₁, h₂⟩ => ⟨r₁, r₂, hr, hP k w r₁ h₁, hQ k w r₂ h₂⟩
public theorem isTimeless_iExists {α : Sort*} {Φ : α → IProp} (h : ∀ x, IsTimeless (Φ x)) :
    IsTimeless (iExists Φ) := fun k w r ⟨x, hx⟩ => ⟨x, h x k w r hx⟩
public theorem isTimeless_iAnd {P Q : IProp} (hP : IsTimeless P) (hQ : IsTimeless Q) :
    IsTimeless (iAnd P Q) := fun k w r ⟨h₁, h₂⟩ => ⟨hP k w r h₁, hQ k w r h₂⟩

/-- Timeless propositions can strip `▷` inside a fancy update (`▷ P ⊢ |={E, E}=> P`). -/
public theorem later_timeless_fupd {P : IProp} (hT : IsTimeless P) (E : Mask) :
    Entails (iLater P) (fupd E E P) := by
  intro k w r _ h j hjk w' r_f r_w hw' hws hv
  have hlat : (iLater P).holds (j + 1) w' r := (iLater P).mono hjk hw' h
  exact ⟨w', r, r_w, WorldMap.Extends.refl w', hws, hv, hT j w' r hlat⟩

/-- Frame-preserving ghost resource update inside a fancy update. -/
public theorem fupd_own_update (E : Mask) {r₁ r₂ : HeapLangRes}
    (hupd : ResourceAlgebra.FrameUpdate r₁ r₂) :
    Entails (iOwn r₁) (fupd E E (iOwn r₂)) := by
  intro k w r _ h j _ w' r_f r_w _ hws hv
  rcases ResourceAlgebra.included_iff.mp h with ⟨c, hc⟩
  subst hc
  have hv' : ResourceAlgebra.valid
      (ResourceAlgebra.op r₁ (ResourceAlgebra.op c
        (ResourceAlgebra.op (HeapLangRes.ofMask (.ok E)) (ResourceAlgebra.op r_f r_w)))) := by
    convert hv using 1; ac_rfl
  have hv2 := hupd.apply _ hv'
  have hv3 : ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op (ResourceAlgebra.op r₂ c)
        (HeapLangRes.ofMask (.ok E))) (ResourceAlgebra.op r_f r_w)) := by
    convert hv2 using 1; ac_rfl
  exact ⟨w', ResourceAlgebra.op r₂ c, r_w, WorldMap.Extends.refl w', hws, hv3,
    ResourceAlgebra.included_iff.mpr ⟨c, rfl⟩⟩

/-- Dynamic allocation of a fresh `in_progress` authoritative multiset inside `fupd`. -/
public theorem fupd_alloc_inProg (E : Mask) (M : Multiset Val) :
    ValidIProp (fupd E E (iExists fun γ => ownInProgAuth γ M)) := by
  intro k w r _ _ j _ w' r_f r_w _ hws hv
  have hv_tail : ResourceAlgebra.valid
      (ResourceAlgebra.op (HeapLangRes.ofMask (.ok E)) (ResourceAlgebra.op r_f r_w)) :=
    ResourceAlgebra.valid_op_right (a := r) (by rwa [← ResourceAlgebra.op_assoc])
  obtain ⟨γ, hγ⟩ := HeapLangRes.exists_fresh_inProg _ M hv_tail
  rw [← ResourceAlgebra.op_assoc] at hγ
  exact ⟨w', HeapLangRes.ofInProg γ (Auth.full M), r_w, WorldMap.Extends.refl w', hws, hγ,
    ⟨γ, ResourceAlgebra.included_refl _⟩⟩

/-- Dynamic allocation of a fresh pending offer token inside `fupd`. -/
public theorem fupd_alloc_offer (E : Mask) :
    ValidIProp (fupd E E (iExists fun γ => ownOfferPending γ)) := by
  intro k w r _ _ j _ w' r_f r_w _ hws hv
  have hv_tail : ResourceAlgebra.valid
      (ResourceAlgebra.op (HeapLangRes.ofMask (.ok E)) (ResourceAlgebra.op r_f r_w)) :=
    ResourceAlgebra.valid_op_right (a := r) (by rwa [← ResourceAlgebra.op_assoc])
  obtain ⟨γ, hγ⟩ := HeapLangRes.exists_fresh_offer _ hv_tail
  rw [← ResourceAlgebra.op_assoc] at hγ
  exact ⟨w', HeapLangRes.ofOffer γ .pending, r_w, WorldMap.Extends.refl w', hws, hγ,
    ⟨γ, ResourceAlgebra.included_refl _⟩⟩

/-! ### Invariant allocation (`inv_alloc`) and opening/closing (`inv_open`) -/

/-- Allocate a new impredicative invariant `knowInv i P` inside an infinite namespace `N`,
consuming `▷ P`. Works at any mask `E`. -/
public theorem inv_alloc {N : Mask} (hinf : N.Infinite) (E : Mask) (P : IProp) :
    Entails (iLater P) (fupd E E (iExists fun i => iSep (iPure (i ∈ N)) (knowInv i P))) := by
  intro k w r _ hlat j hjk w' r_f r_w hw' hws hv
  classical
  rcases hws with ⟨O, f, hrw, hmono, hsat⟩
  obtain ⟨i, hiN, hnone, hinotO⟩ := w'.exists_fresh_in_avoid O hinf
  let w'' : World (j + 1) := w'.insert i (P.trunc (j + 1))
  have hwe : WorldMap.Extends w' w'' := WorldMap.Extends.insert_of_none hnone _
  have hlat' : (iLater P).holds (j + 1) w' r := (iLater P).mono hjk hw' hlat
  have hp_eval : (P.trunc (j + 1)).eval w''.stepDown r :=
    P.mono_world (World.extends_stepDown hwe) hlat'
  let f' : InvId → HeapLangRes := Function.update f i r
  have hdom_filt : w''.dom.filter (· ∉ O) = insert i (w'.dom.filter (· ∉ O)) := by
    ext x
    simp only [w'', Finset.mem_filter, Finset.mem_insert, WorldMap.dom_insert]
    by_cases hxi : x = i
    · subst hxi; simp [hinotO]
    · simp [hxi]
  have hi_not_in : i ∉ w'.dom.filter (· ∉ O) := by
    simp [WorldMap.mem_dom_iff, hnone]
  have hfold : ResourceAlgebra.finsetOp (w''.dom.filter (· ∉ O)) f' =
      ResourceAlgebra.op r (ResourceAlgebra.finsetOp (w'.dom.filter (· ∉ O)) f) := by
    rw [hdom_filt, ResourceAlgebra.finsetOp_insert hi_not_in]
    have hfi : f' i = r := by simp [f']
    rw [hfi]
    congr 1
    refine ResourceAlgebra.finsetOp_congr (fun x hx => ?_)
    have hne : x ≠ i := fun heq => hi_not_in (heq ▸ hx)
    simp [f', hne]
  let r_w' : HeapLangRes :=
    ResourceAlgebra.op
      (ResourceAlgebra.op (HeapLangRes.ofMask (.ok (O : Set InvId)))
        (HeapLangRes.ofOpenInvs (Auth.full O.val)))
      (ResourceAlgebra.finsetOp (w''.dom.filter (· ∉ O)) f')
  have hrw'_eq : r_w' = ResourceAlgebra.op r r_w := by
    simp only [r_w', hfold, hrw]
    rw [← ResourceAlgebra.op_assoc,
      ResourceAlgebra.op_comm (ResourceAlgebra.op (HeapLangRes.ofMask _) _) r,
      ResourceAlgebra.op_assoc]
  have hws' : WorldSat j w'' r_w' := by
    refine ⟨O, f', rfl, fun x p hp => ?_, fun x hx p hp => ?_⟩
    · by_cases hxi : x = i
      · subst hxi
        have hp' : p = P.trunc (j + 1) := by
          simp only [w'', WorldMap.lookup_insert_self, Option.some.injEq] at hp; exact hp.symm
        exact hp' ▸ P.trunc_stepMono (j + 1)
      · exact hmono x p (by simpa [w'', WorldMap.lookup_insert_ne hxi] using hp)
    · by_cases hxi : x = i
      · subst hxi
        have hp' : p = P.trunc (j + 1) := by
          simp only [w'', WorldMap.lookup_insert_self, Option.some.injEq] at hp
          exact hp.symm
        subst hp'
        simpa [f'] using hp_eval
      · have hp' : w'.lookup x = some p := by
          simpa [w'', WorldMap.lookup_insert_ne hxi] using hp
        have hx' : x ∈ w'.dom.filter (· ∉ O) := by
          rw [hdom_filt, Finset.mem_insert] at hx
          exact hx.resolve_left hxi
        simpa [f', hxi] using p.eval_mono (World.extends_stepDown hwe) (hsat x hx' p hp')
  have hv' : ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op ResourceAlgebra.unit (HeapLangRes.ofMask (.ok E)))
        (ResourceAlgebra.op r_f r_w')) := by
    rw [ResourceAlgebra.unit_op, hrw'_eq]
    convert hv using 1; ac_rfl
  refine ⟨w'', ResourceAlgebra.unit, r_w', hwe, hws', hv', ?_⟩
  refine ⟨i, ResourceAlgebra.unit, ResourceAlgebra.unit, (ResourceAlgebra.unit_op _).symm,
    hiN, ?_⟩
  simp [knowInv, w'']

/-- Open an invariant `knowInv i P` (when `i ∈ E`), obtaining `▷ P` and a closing view-shift
`▷ P -∗ |={E \ {i}, E}=> True`. -/
public theorem inv_open {i : InvId} {E : Mask} (hiE : i ∈ E) (P : IProp) :
    Entails (knowInv i P)
      (fupd E (E \ {i}) (iSep (iLater P) (iWand (iLater P) (fupd (E \ {i}) E iTrue)))) := by
  intro k w r _ hinv j hjk w' r_f r_w hw' hws hv
  classical
  have hwi : w'.lookup i = some (P.trunc (j + 1)) := (knowInv i P).mono hjk hw' hinv
  rcases hws with ⟨O, f, hrw, hmono, hsat⟩
  -- Deduce `i ∉ O` from disjointness of `ok E` and `ok O` in `hv`.
  have hinotO : i ∉ O := by
    have hv_masks : ResourceAlgebra.valid
        (ResourceAlgebra.op (HeapLangRes.ofMask (.ok E))
          (HeapLangRes.ofMask (.ok (O : Set InvId)))) := by
      rw [hrw] at hv
      exact ResourceAlgebra.valid_op_left _
        (ResourceAlgebra.op r (ResourceAlgebra.op r_f
          (ResourceAlgebra.op (HeapLangRes.ofOpenInvs (Auth.full O.val))
            (ResourceAlgebra.finsetOp (w'.dom.filter (· ∉ O)) f))))
        (by convert hv using 1; ac_rfl)
    intro hiO
    exact Set.disjoint_left.mp
      ((MaskRA.valid_op_iff E (O : Set InvId)).mp hv_masks.2.2.2.2.1) hiE hiO
  let O' : Finset InvId := insert i O
  have hdom_split : w'.dom.filter (· ∉ O) = insert i (w'.dom.filter (· ∉ O')) := by
    ext x
    simp only [O', Finset.mem_filter, Finset.mem_insert, not_or]
    by_cases hxi : x = i
    · subst hxi; simp [WorldMap.mem_dom_iff, hwi, hinotO]
    · simp [hxi]
  have hi_not_in' : i ∉ w'.dom.filter (· ∉ O') := by simp [O']
  have hfold : ResourceAlgebra.finsetOp (w'.dom.filter (· ∉ O)) f =
      ResourceAlgebra.op (f i) (ResourceAlgebra.finsetOp (w'.dom.filter (· ∉ O')) f) := by
    rw [hdom_split, ResourceAlgebra.finsetOp_insert hi_not_in']
  have hfi_sat : (iLater P).holds (j + 1) w' (f i) :=
    hsat i (by rw [hdom_split]; exact Finset.mem_insert_self i _) (P.trunc (j + 1)) hwi
  let r_w' : HeapLangRes :=
    ResourceAlgebra.op
      (ResourceAlgebra.op (HeapLangRes.ofMask (.ok (O' : Set InvId)))
        (HeapLangRes.ofOpenInvs (Auth.full O'.val)))
      (ResourceAlgebra.finsetOp (w'.dom.filter (· ∉ O')) f)
  have hws' : WorldSat j w' r_w' := by
    refine ⟨O', f, rfl, hmono, fun x hx p hp => ?_⟩
    exact hsat x (by rw [hdom_split]; exact Finset.mem_insert_of_mem hx) p hp
  -- Transfer `ok {i}` from `E` to `O`, and update `● O ⇝ ● (O + {i}) • ◯ {i}`.
  have hmask_E : HeapLangRes.ofMask (.ok E) =
      ResourceAlgebra.op (HeapLangRes.ofMask (.ok (E \ {i}))) (HeapLangRes.ofMask (.ok {i})) := by
    rw [← HeapLangRes.ofMask_op, ← MaskRA.split_mem hiE]
  have hmask_O' : HeapLangRes.ofMask (.ok (O' : Set InvId)) =
      ResourceAlgebra.op (HeapLangRes.ofMask (.ok (O : Set InvId)))
        (HeapLangRes.ofMask (.ok {i})) := by
    have hd : Disjoint (O : Set InvId) {i} := Set.disjoint_singleton_right.mpr hinotO
    rw [← HeapLangRes.ofMask_op, MaskRA.op_disjoint hd]
    congr 2
    ext x
    simp [O']
  have hO'_val : O'.val = O.val + ({i} : Multiset InvId) := by
    rw [Finset.insert_val_of_notMem hinotO, add_comm, Multiset.singleton_add]
  have hopen_upd : ResourceAlgebra.FrameUpdate
      (HeapLangRes.ofOpenInvs (Auth.full O.val))
      (ResourceAlgebra.op (HeapLangRes.ofOpenInvs (Auth.full O'.val))
        (HeapLangRes.ofOpenInvs (Auth.fragElem ({i} : Multiset InvId)))) := by
    rw [hO'_val, ← HeapLangRes.ofOpenInvs_op]
    refine HeapLangRes.frameUpdate_ofOpenInvs ?_
    have hbase := Auth.multiset_update_add O.val 0 ({i} : Multiset InvId)
    have hL : ResourceAlgebra.op (Auth.full O.val) (Auth.fragElem (0 : Multiset InvId)) =
        Auth.full O.val := ResourceAlgebra.op_unit _
    simpa [hL] using hbase
  let r_close : HeapLangRes := HeapLangRes.ofOpenInvs (Auth.fragElem ({i} : Multiset InvId))
  have hv' : ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op (ResourceAlgebra.op (f i) r_close)
        (HeapLangRes.ofMask (.ok (E \ {i})))) (ResourceAlgebra.op r_f r_w')) := by
    -- Drop `r` via `valid_op_right`, then apply `hopen_upd` after commuting terms.
    have hv_no_r : ResourceAlgebra.valid
        (ResourceAlgebra.op (HeapLangRes.ofMask (.ok E)) (ResourceAlgebra.op r_f r_w)) :=
      ResourceAlgebra.valid_op_right (a := r) (by rwa [← ResourceAlgebra.op_assoc])
    rw [hmask_E, hrw, hfold] at hv_no_r
    let rest := ResourceAlgebra.op (f i)
      (ResourceAlgebra.op (HeapLangRes.ofMask (.ok (E \ {i})))
        (ResourceAlgebra.op r_f
          (ResourceAlgebra.op (HeapLangRes.ofMask (.ok (O' : Set InvId)))
            (ResourceAlgebra.finsetOp (w'.dom.filter (· ∉ O')) f))))
    have hupd := hopen_upd.apply rest (by
      convert hv_no_r using 1; simp only [rest, hmask_O']; ac_rfl)
    convert hupd using 1; simp only [rest, r_w', r_close]; ac_rfl
  refine ⟨w', ResourceAlgebra.op (f i) r_close, r_w', WorldMap.Extends.refl w', hws', hv',
    ⟨f i, r_close, rfl, hfi_sat, ?_⟩⟩
  -- Closing wand: given `r_p` satisfying `▷ P`, restore invariant `i` and return `ok {i}` to `E`.
  intro j₂ hj₂ w₂ r_p hw₂ _ hlat_p j₃ hj₃ w₃ r_f3 r_w3 hw₃ hws₃ hv₃
  rcases hws₃ with ⟨O₃, f₃, hrw₃, hmono₃, hsat₃⟩
  have hw₃i : w₃.lookup i = some (P.trunc (j₃ + 1)) := by
    have h2 : (World.restrict hj₂ w').lookup i = some (P.trunc j₂) := by
      simp [World.restrict, hwi, P.trunc_restrict hj₂]
    have h3 : w₂.lookup i = some (P.trunc j₂) := hw₂ i _ h2
    have h4 : (World.restrict hj₃ w₂).lookup i = some (P.trunc (j₃ + 1)) := by
      simp [World.restrict, h3, P.trunc_restrict hj₃]
    exact hw₃ i _ h4
  -- From `r_close = ◯ {i}` and `● O₃.val` in `hv₃`, deduce `i ∈ O₃`.
  have hiO₃ : i ∈ O₃ := by
    have hv_open : ResourceAlgebra.valid
        (ResourceAlgebra.op (HeapLangRes.ofOpenInvs (Auth.full O₃.val)) r_close) := by
      rw [hrw₃] at hv₃
      exact ResourceAlgebra.valid_op_left _
        (ResourceAlgebra.op r_p (ResourceAlgebra.op (HeapLangRes.ofMask (.ok (E \ {i})))
          (ResourceAlgebra.op r_f3 (ResourceAlgebra.op (HeapLangRes.ofMask (.ok (O₃ : Set InvId)))
            (ResourceAlgebra.finsetOp (w₃.dom.filter (· ∉ O₃)) f₃)))))
        (by convert hv₃ using 1; ac_rfl)
    exact Finset.mem_def.mpr
      (Multiset.singleton_le.mp ((Auth.valid_multiset_full_frag O₃.val {i}).mp hv_open.2.2.2.2.2))
  let O₃' : Finset InvId := O₃.erase i
  have hO₃_val : O₃'.val = O₃.val - ({i} : Multiset InvId) := by
    rw [Finset.erase_val, Multiset.sub_singleton]
  have hclose_upd : ResourceAlgebra.FrameUpdate
      (ResourceAlgebra.op (HeapLangRes.ofOpenInvs (Auth.full O₃.val)) r_close)
      (HeapLangRes.ofOpenInvs (Auth.full O₃'.val)) := by
    rw [hO₃_val]
    have hbase := Auth.multiset_update_sub (M := O₃.val) (N := {i}) (K := {i}) (le_refl _)
    have hR : ResourceAlgebra.op (Auth.full (O₃.val - {i}))
        (Auth.fragElem (({i} : Multiset InvId) - {i})) = Auth.full (O₃.val - {i}) := by
      have h0 : ({i} : Multiset InvId) - {i} = 0 := by simp
      rw [h0]
      exact ResourceAlgebra.op_unit _
    rw [hR] at hbase
    simpa [r_close, ← HeapLangRes.ofOpenInvs_op] using HeapLangRes.frameUpdate_ofOpenInvs hbase
  have hmask_O₃ : HeapLangRes.ofMask (.ok (O₃ : Set InvId)) =
      ResourceAlgebra.op (HeapLangRes.ofMask (.ok (O₃' : Set InvId)))
        (HeapLangRes.ofMask (.ok {i})) := by
    have hd : Disjoint (O₃' : Set InvId) {i} := Set.disjoint_singleton_right.mpr (by simp [O₃'])
    rw [← HeapLangRes.ofMask_op, MaskRA.op_disjoint hd]
    congr 2
    ext x
    by_cases hxi : x = i
    · subst hxi; simp [O₃', hiO₃]
    · simp [O₃', hxi]
  let f₃' : InvId → HeapLangRes := Function.update f₃ i r_p
  have hdom_close : w₃.dom.filter (· ∉ O₃') = insert i (w₃.dom.filter (· ∉ O₃)) := by
    ext x
    simp only [O₃', Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]
    by_cases hxi : x = i
    · subst hxi; simp [WorldMap.mem_dom_iff, hw₃i]
    · simp [hxi]
  have hi_not_in3 : i ∉ w₃.dom.filter (· ∉ O₃) := by simp [hiO₃]
  have hfold3 : ResourceAlgebra.finsetOp (w₃.dom.filter (· ∉ O₃')) f₃' =
      ResourceAlgebra.op r_p (ResourceAlgebra.finsetOp (w₃.dom.filter (· ∉ O₃)) f₃) := by
    rw [hdom_close, ResourceAlgebra.finsetOp_insert hi_not_in3]
    have hfi : f₃' i = r_p := by simp [f₃']
    rw [hfi]
    congr 1
    refine ResourceAlgebra.finsetOp_congr (fun x hx => ?_)
    have hne : x ≠ i := fun heq => hi_not_in3 (heq ▸ hx)
    simp [f₃', hne]
  let r_w3' : HeapLangRes :=
    ResourceAlgebra.op
      (ResourceAlgebra.op (HeapLangRes.ofMask (.ok (O₃' : Set InvId)))
        (HeapLangRes.ofOpenInvs (Auth.full O₃'.val)))
      (ResourceAlgebra.finsetOp (w₃.dom.filter (· ∉ O₃')) f₃')
  have hws₃' : WorldSat j₃ w₃ r_w3' := by
    refine ⟨O₃', f₃', rfl, hmono₃, fun x hx p hp => ?_⟩
    by_cases hxi : x = i
    · subst hxi
      have hp' : p = P.trunc (j₃ + 1) := by
        rw [hw₃i] at hp; exact (Option.some.inj hp).symm
      subst hp'
      have hlat3 : (iLater P).holds (j₃ + 1) w₃ r_p := (iLater P).mono hj₃ hw₃ hlat_p
      have hf3i : f₃' x = r_p := by simp [f₃']
      rw [hf3i, IProp.trunc_eval]
      exact hlat3
    · have hx' : x ∈ w₃.dom.filter (· ∉ O₃) := by
        rw [hdom_close, Finset.mem_insert] at hx
        exact hx.resolve_left hxi
      simpa [f₃', hxi] using hsat₃ x hx' p hp
  have hv₃' : ResourceAlgebra.valid
      (ResourceAlgebra.op (ResourceAlgebra.op ResourceAlgebra.unit (HeapLangRes.ofMask (.ok E)))
        (ResourceAlgebra.op r_f3 r_w3')) := by
    rw [hrw₃, hmask_O₃] at hv₃
    let frame := ResourceAlgebra.op r_p
      (ResourceAlgebra.op (HeapLangRes.ofMask (.ok (E \ {i})))
        (ResourceAlgebra.op (HeapLangRes.ofMask (.ok {i}))
          (ResourceAlgebra.op r_f3
            (ResourceAlgebra.op (HeapLangRes.ofMask (.ok (O₃' : Set InvId)))
              (ResourceAlgebra.finsetOp (w₃.dom.filter (· ∉ O₃)) f₃)))))
    have hupd := hclose_upd.apply frame (by convert hv₃ using 1; simp only [frame]; ac_rfl)
    convert hupd using 1
    rw [ResourceAlgebra.unit_op, hmask_E]
    simp only [frame, r_w3', hfold3]
    ac_rfl
  exact ⟨w₃, ResourceAlgebra.unit, r_w3', WorldMap.Extends.refl w₃, hws₃', hv₃', trivial⟩

/-! ### Semantic evaluation lemmas for downstream WP and adequacy modules -/

public theorem IPropEquiv.intro {P Q : IProp} (h₁ : Entails P Q) (h₂ : Entails Q P) :
    IPropEquiv P Q := ⟨h₁, h₂⟩

public theorem IPropEquiv.mp {P Q : IProp} (h : IPropEquiv P Q) : Entails P Q := h.1

public theorem IPropEquiv.mpr {P Q : IProp} (h : IPropEquiv P Q) : Entails Q P := h.2

public theorem Entails.apply {P Q : IProp} (h : Entails P Q) {k : ℕ} {w : World k}
    {r : HeapLangRes} (hv : ResourceAlgebra.valid r) (hp : P.holds k w r) : Q.holds k w r :=
  h k w r hv hp

public theorem ValidIProp.apply {P : IProp} (h : ValidIProp P) {k : ℕ} {w : World k}
    {r : HeapLangRes} (hv : ResourceAlgebra.valid r) : P.holds k w r :=
  h k w r hv trivial

public theorem pure_extract {P Q : IProp} {φ : Prop} (hφ : Entails P (iPure φ))
    (h : φ → Entails P Q) : Entails P Q :=
  fun k w r hv hp => h (hφ k w r hv hp) k w r hv hp

public theorem bigSepL_nil {α : Type*} (Φ : α → IProp) : bigSepL Φ [] = iTrue := by rfl

public theorem bigSepL_cons {α : Type*} (Φ : α → IProp) (x : α) (xs : List α) :
    bigSepL Φ (x :: xs) = iSep (Φ x) (bigSepL Φ xs) := by rfl

public theorem iTrue_holds_iff {k : ℕ} {w : World k} {r : HeapLangRes} :
    iTrue.holds k w r ↔ True := by rfl

public theorem iPure_holds_iff {φ : Prop} {k : ℕ} {w : World k} {r : HeapLangRes} :
    (iPure φ).holds k w r ↔ φ := by rfl

public theorem iSep_holds_iff {P Q : IProp} {k : ℕ} {w : World k} {r : HeapLangRes} :
    (iSep P Q).holds k w r ↔
      ∃ r₁ r₂, r = ResourceAlgebra.op r₁ r₂ ∧ P.holds k w r₁ ∧ Q.holds k w r₂ := by rfl

public theorem iForall_holds_iff {α : Sort*} {Φ : α → IProp} {k : ℕ} {w : World k}
    {r : HeapLangRes} : (iForall Φ).holds k w r ↔ ∀ x, (Φ x).holds k w r := by rfl

public theorem iWand_holds_iff {P Q : IProp} {k : ℕ} {w : World k} {r : HeapLangRes} :
    (iWand P Q).holds k w r ↔
      ∀ (j : ℕ) (hjk : j ≤ k) (w' : World j) (r' : HeapLangRes),
        WorldMap.Extends (World.restrict hjk w) w' →
        ResourceAlgebra.valid (ResourceAlgebra.op r r') →
        P.holds j w' r' → Q.holds j w' (ResourceAlgebra.op r r') := by rfl

public theorem iLater_holds_zero {P : IProp} {w : World 0} {r : HeapLangRes} :
    (iLater P).holds 0 w r ↔ True := by rfl

public theorem iLater_holds_succ {P : IProp} {k : ℕ} {w : World (k + 1)} {r : HeapLangRes} :
    (iLater P).holds (k + 1) w r ↔ P.holds k w.stepDown r := by rfl

public theorem iOwn_holds_iff {r₀ : HeapLangRes} {k : ℕ} {w : World k} {r : HeapLangRes} :
    (iOwn r₀).holds k w r ↔ ResourceAlgebra.Included r₀ r := by rfl

public theorem fupd_holds_iff {E₁ E₂ : Mask} {P : IProp} {k : ℕ} {w : World k} {r : HeapLangRes} :
    (fupd E₁ E₂ P).holds k w r ↔
      ∀ (j : ℕ) (hjk : j + 1 ≤ k) (w' : World (j + 1)) (r_f r_w : HeapLangRes),
        WorldMap.Extends (World.restrict hjk w) w' → WorldSat j w' r_w →
        ResourceAlgebra.valid
          (ResourceAlgebra.op (ResourceAlgebra.op r (HeapLangRes.ofMask (.ok E₁)))
            (ResourceAlgebra.op r_f r_w)) →
        ∃ (w'' : World (j + 1)) (r' r_w' : HeapLangRes),
          WorldMap.Extends w' w'' ∧ WorldSat j w'' r_w' ∧
          ResourceAlgebra.valid
            (ResourceAlgebra.op (ResourceAlgebra.op r' (HeapLangRes.ofMask (.ok E₂)))
              (ResourceAlgebra.op r_f r_w')) ∧
          P.holds (j + 1) w'' r' := by rfl

end Papers.arxiv_2212_14126
