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

public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Replicate
public import Papers.arxiv_2212_14126.Syntax

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice

/-!
# Resource Algebras for HeapLang^<

This module constructs the discrete unital resource algebras (PCMs) used in the HeapLang^<
program logic (Section 3.1 and Section 4 of `arXiv:2212.14126`):
- `ResourceAlgebra` (unital PCM with validity, inclusion, and frame-preserving updates);
- the multiset union resource algebra on `Multiset α` (Section 3.1);
- the authoritative resource algebra `Auth A` with authoritative elements `● a`, fragments `◯ b`,
  fragment splitting, and local frame-preserving updates including call-permission burning;
- the authoritative finite-domain heap RA `Auth HeapFrag`;
- the one-shot agreement RA `OneShot α` for helping-mailbox offers;
- finite-support ghost-name maps `GhostMap A` supporting fresh ghost allocation;
- the composite resource algebra `HeapLangRes`.
-/

public section

namespace Papers.arxiv_2212_14126

universe u

/-! ### Core Resource Algebra class and finite-set folding -/

/-- A discrete unital resource algebra (unital partial commutative monoid). -/
public class ResourceAlgebra (A : Type u) where
  /-- Resource composition `a • b`. -/
  op : A → A → A
  /-- Unit (empty) resource `ε`. -/
  unit : A
  /-- Resource validity predicate. -/
  valid : A → Prop
  /-- Composition is commutative. -/
  op_comm : ∀ a b : A, op a b = op b a
  /-- Composition is associative. -/
  op_assoc : ∀ a b c : A, op (op a b) c = op a (op b c)
  /-- Left unit law. -/
  unit_op : ∀ a : A, op unit a = a
  /-- The unit element is valid. -/
  valid_unit : valid unit
  /-- Validity is downward-closed under composition. -/
  valid_op_left : ∀ a b : A, valid (op a b) → valid a

namespace ResourceAlgebra

variable {A : Type u} [ResourceAlgebra A]

/-- Right unit law. -/
public theorem op_unit (a : A) : op a unit = a := by
  rw [op_comm, unit_op]

/-- Right validity projection. -/
public theorem valid_op_right {a b : A} (h : valid (op a b)) : valid b :=
  valid_op_left b a (op_comm a b ▸ h)

/-- Resource inclusion `a ≼ b` (`∃ c, b = a • c`). -/
public def Included (a b : A) : Prop :=
  ∃ c : A, b = op a c

/-- Characterization of `Included`. -/
public theorem included_iff {a b : A} : Included a b ↔ ∃ c : A, b = op a c := by rfl

/-- Inclusion is reflexive. -/
public theorem included_refl (a : A) : Included a a :=
  ⟨unit, (op_unit a).symm⟩

/-- Inclusion is transitive. -/
public theorem included_trans {a b c : A} (h₁ : Included a b) (h₂ : Included b c) :
    Included a c := by
  rcases h₁ with ⟨d₁, rfl⟩
  rcases h₂ with ⟨d₂, rfl⟩
  exact ⟨op d₁ d₂, op_assoc a d₁ d₂⟩

/-- Frame-preserving update `a ⇝ b`: for every frame `c`, `valid (a • c) → valid (b • c)`. -/
public def FrameUpdate (a b : A) : Prop :=
  ∀ c : A, valid (op a c) → valid (op b c)

/-- Apply a frame-preserving update to a specific frame `c`. -/
public theorem FrameUpdate.apply {a b : A} (h : FrameUpdate a b) (c : A)
    (hc : valid (op a c)) : valid (op b c) := h c hc

/-- Frame-preserving updates are reflexive. -/
public theorem frameUpdate_refl (a : A) : FrameUpdate a a :=
  fun _ h => h

/-- Frame-preserving updates are transitive. -/
public theorem frameUpdate_trans {a b c : A} (h₁ : FrameUpdate a b) (h₂ : FrameUpdate b c) :
    FrameUpdate a c :=
  fun d hd => h₂ d (h₁ d hd)

/-- Frame-preserving updates are closed under framing on the right. -/
public theorem frameUpdate_op_right {a b : A} (h : FrameUpdate a b) (f : A) :
    FrameUpdate (op a f) (op b f) := by
  intro c hc
  rw [op_assoc] at hc ⊢
  exact h (op f c) hc

/-- Fold resource composition over a finite index set `s`. -/
public def finsetOp {ι : Type*} (s : Finset ι) (f : ι → A) : A :=
  @Finset.fold ι A op ⟨op_comm⟩ ⟨op_assoc⟩ unit f s

/-- Folding over the empty `Finset` yields `unit`. -/
public theorem finsetOp_empty {ι : Type*} (f : ι → A) :
    finsetOp (∅ : Finset ι) f = unit := by
  simp [finsetOp]

/-- Folding over `insert i s` peels off `f i` when `i ∉ s`. -/
public theorem finsetOp_insert {ι : Type*} [DecidableEq ι] {i : ι} {s : Finset ι}
    (hi : i ∉ s) (f : ι → A) :
    finsetOp (insert i s) f = op (f i) (finsetOp s f) := by
  classical
  simp [finsetOp, Finset.fold_insert hi]

/-- Folding is extensional on `s`. -/
public theorem finsetOp_congr {ι : Type*} {s : Finset ι} {f g : ι → A}
    (h : ∀ i ∈ s, f i = g i) : finsetOp s f = finsetOp s g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finsetOp_empty]
  | @insert a s ha ih =>
    rw [finsetOp_insert ha, finsetOp_insert ha, h a (Finset.mem_insert_self a s),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

end ResourceAlgebra

/-! ### Multiset union Resource Algebra (Section 3.1) -/

/-- Multiset union resource algebra on `Multiset α` with `+` (disjoint union) as operation and
`0` as unit (Section 3.1). -/
public instance instResourceAlgebraMultiset (α : Type u) :
    ResourceAlgebra (Multiset α) where
  op := (· + ·)
  unit := 0
  valid _ := True
  op_comm := Multiset.add_comm
  op_assoc := Multiset.add_assoc
  unit_op := Multiset.zero_add
  valid_unit := trivial
  valid_op_left _ _ _ := trivial

/-- Inclusion in the multiset union RA coincides with multiset inclusion `≤` (Section 3.1). -/
public theorem multiset_included_iff_le {α : Type u} (m₁ m₂ : Multiset α) :
    ResourceAlgebra.Included m₁ m₂ ↔ m₁ ≤ m₂ := by
  classical
  constructor
  · rintro ⟨c, rfl⟩
    exact Multiset.le_add_right m₁ c
  · intro h
    exact ⟨m₂ - m₁, (add_tsub_cancel_of_le h).symm⟩

/-! ### Authoritative Resource Algebra `Auth A` (Section 3.1) -/

/-- Exclusive optional slot for the authoritative part of `Auth A`. -/
public inductive ExclOpt (A : Type u) where
  /-- No authoritative element. -/
  | none
  /-- Exclusive authoritative element `● a`. -/
  | some (a : A)
  /-- Invalid combination of two authoritative elements. -/
  | invalid

/-- Composition on `ExclOpt A`. -/
@[expose] public def ExclOpt.op {A : Type u} : ExclOpt A → ExclOpt A → ExclOpt A
  | .none, y => y
  | x, .none => x
  | _, _ => .invalid

/-- The authoritative resource algebra `Auth A` over a unital RA `A` (Section 3.1). -/
@[ext]
public structure Auth (A : Type u) where
  /-- Authoritative part (`none`, `some a`, or `invalid`). -/
  excl : ExclOpt A
  /-- Fragment part (`◯ b`). -/
  frag : A

namespace Auth

variable {A : Type u} [ResourceAlgebra A]

/-- Authoritative element `● a`. -/
@[expose] public def full (a : A) : Auth A := ⟨.some a, ResourceAlgebra.unit⟩

/-- Fragment element `◯ b`. -/
@[expose] public def fragElem (b : A) : Auth A := ⟨.none, b⟩

/-- Validity in `Auth A`: fragments must be valid; when combined with `● a`, `a` must be valid
and include the fragment. -/
@[expose] public def Valid (x : Auth A) : Prop :=
  match x.excl with
  | .none => ResourceAlgebra.valid x.frag
  | .some a => ResourceAlgebra.valid a ∧ ResourceAlgebra.Included x.frag a
  | .invalid => False

/-- Composition in `Auth A`. -/
@[expose] public def op (x y : Auth A) : Auth A :=
  ⟨x.excl.op y.excl, ResourceAlgebra.op x.frag y.frag⟩

/-- Unit element of `Auth A`. -/
@[expose] public def unit : Auth A := ⟨.none, ResourceAlgebra.unit⟩

public instance instResourceAlgebraAuth : ResourceAlgebra (Auth A) where
  op := Auth.op
  unit := Auth.unit
  valid := Auth.Valid
  op_comm x y := by
    rcases x with ⟨xe, xf⟩
    rcases y with ⟨ye, yf⟩
    apply Auth.ext
    · cases xe <;> cases ye <;> rfl
    · exact ResourceAlgebra.op_comm xf yf
  op_assoc x y z := by
    rcases x with ⟨xe, xf⟩
    rcases y with ⟨ye, yf⟩
    rcases z with ⟨ze, zf⟩
    apply Auth.ext
    · cases xe <;> cases ye <;> cases ze <;> rfl
    · exact ResourceAlgebra.op_assoc xf yf zf
  unit_op x := by
    rcases x with ⟨xe, xf⟩
    apply Auth.ext
    · cases xe <;> rfl
    · exact ResourceAlgebra.unit_op xf
  valid_unit := ResourceAlgebra.valid_unit
  valid_op_left x y h := by
    rcases x with ⟨xe, xf⟩
    rcases y with ⟨ye, yf⟩
    cases xe <;> cases ye <;> simp only [Auth.Valid, Auth.op, ExclOpt.op] at h ⊢
    · exact ResourceAlgebra.valid_op_left xf yf h
    · rcases h with ⟨ha, c, hc⟩
      have hv : ResourceAlgebra.valid (ResourceAlgebra.op (ResourceAlgebra.op xf yf) c) :=
        hc ▸ ha
      exact ResourceAlgebra.valid_op_left xf yf (ResourceAlgebra.valid_op_left _ c hv)
    · rcases h with ⟨ha, c, hc⟩
      exact ⟨ha, ResourceAlgebra.op yf c, by rw [← ResourceAlgebra.op_assoc]; exact hc⟩

/-- Splitting and combining fragments: `◯ (b₁ • b₂) = ◯ b₁ • ◯ b₂` (Section 3.1). -/
public theorem fragElem_op (b₁ b₂ : A) :
    fragElem (ResourceAlgebra.op b₁ b₂) = ResourceAlgebra.op (fragElem b₁) (fragElem b₂) := by
  rfl

/-- Validity of `● a • ◯ b` iff `a` is valid and `b ≼ a`. -/
public theorem valid_full_frag (a b : A) :
    ResourceAlgebra.valid (ResourceAlgebra.op (full a) (fragElem b)) ↔
      ResourceAlgebra.valid a ∧ ResourceAlgebra.Included b a := by
  change Auth.Valid (Auth.op (full a) (fragElem b)) ↔ _
  simp [Auth.Valid, Auth.op, full, fragElem, ExclOpt.op, ResourceAlgebra.unit_op]

/-- Validity of `● M • ◯ N` in `Auth (Multiset α)` iff `N ≤ M`. -/
public theorem valid_multiset_full_frag {α : Type u} (M N : Multiset α) :
    ResourceAlgebra.valid (ResourceAlgebra.op (full M) (fragElem N)) ↔ N ≤ M := by
  rw [valid_full_frag, multiset_included_iff_le]
  exact ⟨And.right, fun h => ⟨trivial, h⟩⟩

/-- Local frame-preserving update rule for `Auth A`: any local update `(a, b) ⇝_L (a', b')`
lifts to a frame-preserving update `● a • ◯ b ⇝ ● a' • ◯ b'`. -/
public theorem frameUpdate_local {a b a' b' : A}
    (hloc : ∀ c : A, ResourceAlgebra.valid a → a = ResourceAlgebra.op b c →
      ResourceAlgebra.valid a' ∧ a' = ResourceAlgebra.op b' c) :
    ResourceAlgebra.FrameUpdate
      (ResourceAlgebra.op (full a) (fragElem b))
      (ResourceAlgebra.op (full a') (fragElem b')) := by
  intro ⟨ze, zf⟩ hz
  cases ze with
  | none =>
    change Auth.Valid (Auth.op (Auth.op (full a') (fragElem b')) ⟨.none, zf⟩)
    change Auth.Valid (Auth.op (Auth.op (full a) (fragElem b)) ⟨.none, zf⟩) at hz
    simp only [Auth.Valid, Auth.op, full, fragElem, ExclOpt.op, ResourceAlgebra.unit_op] at hz ⊢
    rcases hz with ⟨ha, d, hd⟩
    rw [ResourceAlgebra.op_assoc] at hd
    obtain ⟨ha', hd'⟩ := hloc (ResourceAlgebra.op zf d) ha hd
    exact ⟨ha', d, by rw [ResourceAlgebra.op_assoc]; exact hd'⟩
  | some _ =>
    change Auth.Valid (Auth.op (Auth.op (full a) (fragElem b)) ⟨.some _, zf⟩) at hz
    simp [Auth.Valid, Auth.op, full, fragElem, ExclOpt.op] at hz
  | invalid =>
    change Auth.Valid (Auth.op (Auth.op (full a) (fragElem b)) ⟨.invalid, zf⟩) at hz
    simp [Auth.Valid, Auth.op, full, fragElem, ExclOpt.op] at hz

/-- Inserting elements `K` into an authoritative multiset and fragment. -/
public theorem multiset_update_add {α : Type u} (M N K : Multiset α) :
    ResourceAlgebra.FrameUpdate
      (ResourceAlgebra.op (full M) (fragElem N))
      (ResourceAlgebra.op (full (M + K)) (fragElem (N + K))) := by
  refine frameUpdate_local (fun c _ hM => ⟨trivial, ?_⟩)
  change M + K = (N + K) + c
  change M = N + c at hM
  rw [hM, add_right_comm]

/-- Removing elements `K ≤ N` from an authoritative multiset and fragment. -/
public theorem multiset_update_sub {α : Type u} [DecidableEq α] {M N K : Multiset α}
    (hKN : K ≤ N) :
    ResourceAlgebra.FrameUpdate
      (ResourceAlgebra.op (full M) (fragElem N))
      (ResourceAlgebra.op (full (M - K)) (fragElem (N - K))) := by
  refine frameUpdate_local (fun c _ hM => ⟨trivial, ?_⟩)
  change M - K = (N - K) + c
  change M = N + c at hM
  rw [hM, add_comm N c, add_tsub_assoc_of_le hKN, add_comm]

/-- Burning one call permission `cp` into `n` copies of `cp'` in `Auth (Multiset CP)`. -/
public theorem multiset_update_burn (M : Multiset CP) (cp cp' : CP) (n : ℕ) :
    ResourceAlgebra.FrameUpdate
      (ResourceAlgebra.op (full M) (fragElem ({cp} : Multiset CP)))
      (ResourceAlgebra.op (full (M.erase cp + Multiset.replicate n cp'))
        (fragElem (Multiset.replicate n cp'))) := by
  refine frameUpdate_local (fun c _ hM => ⟨trivial, ?_⟩)
  change M.erase cp + Multiset.replicate n cp' = Multiset.replicate n cp' + c
  change M = {cp} + c at hM
  have herase : M.erase cp = c := by
    rw [hM, Multiset.singleton_add, Multiset.erase_cons_head]
  rw [herase, add_comm]

end Auth

/-! ### Authoritative Heap Resource Algebra `Auth HeapFrag` -/

/-- Partial heap fragment with disjoint-domain composition. -/
public inductive HeapFrag where
  /-- Valid finite-domain heap fragment. -/
  | ok (h : Heap)
  /-- Invalid overlapping heap fragment. -/
  | invalid

namespace HeapFrag

/-- Disjointness of two heaps' allocated domains. -/
public def Disjoint (h₁ h₂ : Heap) : Prop :=
  ∀ l : Loc, (h₁.lookup l).isSome → (h₂.lookup l).isSome → False

/-- Union of two heaps (left-biased; symmetric when disjoint). -/
public def union (h₁ h₂ : Heap) : Heap where
  lookup l := match h₁.lookup l with
    | some v => some v
    | none => h₂.lookup l
  finite_dom := by
    refine (h₁.finite_dom.union h₂.finite_dom).subset ?_
    intro l hl
    simp only [Set.mem_ofPred_eq] at hl
    cases h1 : h₁.lookup l with
    | some v => exact Or.inl (by simp [h1])
    | none =>
      rw [h1] at hl
      exact Or.inr hl

/-- Disjoint union of heaps is commutative. -/
public theorem union_comm {h₁ h₂ : Heap} (hd : Disjoint h₁ h₂) :
    union h₁ h₂ = union h₂ h₁ := by
  apply Heap.ext
  funext l
  simp only [union]
  cases h1 : h₁.lookup l <;> cases h2 : h₂.lookup l
  · rfl
  · rfl
  · rfl
  · exfalso; exact hd l (by simp [h1]) (by simp [h2])

/-- Singleton heap fragment `[l ↦ v]`. -/
@[expose] public def singleton (l : Loc) (v : Val) : HeapFrag :=
  .ok (Heap.empty.insert l v)

/-- Contiguous block heap fragment `[l .. l + n) ↦ v`. -/
@[expose] public def rangeFrag (l : Loc) (n : ℕ) (v : Val) : HeapFrag :=
  .ok (Heap.empty.insertRange l n v)

/-- Composition of heap fragments: disjoint union when disjoint, else `invalid`. -/
@[expose] public noncomputable def op : HeapFrag → HeapFrag → HeapFrag
  | .ok h₁, .ok h₂ => by
      classical
      exact if Disjoint h₁ h₂ then .ok (union h₁ h₂) else .invalid
  | _, _ => .invalid

public noncomputable instance instResourceAlgebraHeapFrag :
    ResourceAlgebra HeapFrag where
  op := HeapFrag.op
  unit := .ok Heap.empty
  valid
    | .ok _ => True
    | .invalid => False
  op_comm a b := by
    classical
    cases a with
    | invalid => cases b <;> rfl
    | ok h₁ =>
      cases b with
      | invalid => rfl
      | ok h₂ =>
        simp only [HeapFrag.op]
        have hsymm : Disjoint h₁ h₂ ↔ Disjoint h₂ h₁ :=
          ⟨fun h l h2 h1 => h l h1 h2, fun h l h1 h2 => h l h2 h1⟩
        by_cases hd : Disjoint h₁ h₂
        · simp [hd, hsymm.mp hd, union_comm hd]
        · simp [hd, show ¬ Disjoint h₂ h₁ from fun h => hd (hsymm.mpr h)]
  op_assoc a b c := by
    classical
    cases a with
    | invalid => rfl
    | ok h₁ =>
      cases b with
      | invalid => cases c <;> rfl
      | ok h₂ =>
        cases c with
        | invalid =>
          simp only [HeapFrag.op]
          split_ifs <;> rfl
        | ok h₃ =>
          simp only [HeapFrag.op]
          by_cases h12 : Disjoint h₁ h₂
          · by_cases h23 : Disjoint h₂ h₃
            · by_cases h13 : Disjoint h₁ h₃
              · have hdL : Disjoint (union h₁ h₂) h₃ := by
                  intro l h12l h3l
                  simp only [union] at h12l
                  cases hl1 : h₁.lookup l with
                  | some _ => exact h13 l (by simp [hl1]) h3l
                  | none => rw [hl1] at h12l; exact h23 l h12l h3l
                have hdR : Disjoint h₁ (union h₂ h₃) := by
                  intro l h1l h23l
                  simp only [union] at h23l
                  cases hl2 : h₂.lookup l with
                  | some _ => exact h12 l h1l (by simp [hl2])
                  | none => rw [hl2] at h23l; exact h13 l h1l h23l
                simp only [h12, h23, hdL, hdR, ↓reduceIte, HeapFrag.ok.injEq]
                apply Heap.ext
                funext l
                simp only [union]
                cases h₁.lookup l <;> cases h₂.lookup l <;> rfl
              · have hndL : ¬ Disjoint (union h₁ h₂) h₃ := by
                  intro h; apply h13; intro l h1l h3l
                  apply h l _ h3l
                  simp only [union]
                  cases hl1 : h₁.lookup l with
                  | some _ => rfl
                  | none => simp [hl1] at h1l
                have hndR : ¬ Disjoint h₁ (union h₂ h₃) := by
                  intro h; apply h13; intro l h1l h3l
                  apply h l h1l
                  simp only [union]
                  cases hl2 : h₂.lookup l with
                  | some _ => rfl
                  | none => exact h3l
                simp [h12, h23, hndL, hndR]
            · have hndL : ¬ Disjoint (union h₁ h₂) h₃ := by
                intro h; apply h23; intro l h2l h3l
                apply h l _ h3l
                simp only [union]
                cases hl1 : h₁.lookup l with
                | some _ => rfl
                | none => exact h2l
              simp [h12, h23, hndL]
          · by_cases h23 : Disjoint h₂ h₃
            · have hndR : ¬ Disjoint h₁ (union h₂ h₃) := by
                intro h; apply h12; intro l h1l h2l
                apply h l h1l
                simp only [union]
                cases hl2 : h₂.lookup l with
                | some _ => rfl
                | none => simp [hl2] at h2l
              simp [h12, h23, hndR]
            · simp [h12, h23]
  unit_op a := by
    classical
    cases a with
    | invalid => rfl
    | ok h =>
      have hd : Disjoint Heap.empty h := fun l h1 _ => by simp [Heap.lookup_empty] at h1
      simp only [HeapFrag.op, hd, ↓reduceIte, HeapFrag.ok.injEq]
      apply Heap.ext
      funext l
      simp [union, Heap.lookup_empty]
  valid_unit := trivial
  valid_op_left a b h := by
    cases a with
    | ok _ => trivial
    | invalid => exact h

/-- Validity of `● h • (l ↦ v)` implies `h.lookup l = some v`. -/
public theorem lookup_of_auth_valid {h : Heap} {l : Loc} {v : Val}
    (hv : ResourceAlgebra.valid (ResourceAlgebra.op (Auth.full (.ok h))
      (Auth.fragElem (singleton l v)))) :
    h.lookup l = some v := by
  classical
  rw [Auth.valid_full_frag] at hv
  rcases hv.2 with ⟨c, hc⟩
  cases c with
  | invalid => simp [ResourceAlgebra.op, HeapFrag.op, singleton] at hc
  | ok h₂ =>
    simp only [ResourceAlgebra.op, HeapFrag.op, singleton] at hc
    split_ifs at hc with hd
    have heq := HeapFrag.ok.inj hc
    have hlook := congrArg (fun x : Heap => x.lookup l) heq
    simpa [union, Heap.lookup_insert_self] using hlook

/-- Shared helper factoring local frame-preserving updates on authoritative `HeapFrag` states. -/
private theorem auth_frameUpdate_of_ok {h h' f f' : Heap}
    (hstep : ∀ h₂ : Heap, Disjoint f h₂ → h = union f h₂ →
      Disjoint f' h₂ ∧ h' = union f' h₂) :
    ResourceAlgebra.FrameUpdate
      (ResourceAlgebra.op (Auth.full (HeapFrag.ok h)) (Auth.fragElem (HeapFrag.ok f)))
      (ResourceAlgebra.op (Auth.full (HeapFrag.ok h')) (Auth.fragElem (HeapFrag.ok f'))) := by
  classical
  refine Auth.frameUpdate_local (fun c _ hc => ?_)
  cases c with
  | invalid => simp [ResourceAlgebra.op, HeapFrag.op] at hc
  | ok h₂ =>
    simp only [ResourceAlgebra.op, HeapFrag.op] at hc ⊢
    split_ifs at hc with hd
    obtain ⟨hd', heq'⟩ := hstep h₂ hd (HeapFrag.ok.inj hc)
    exact ⟨trivial, by simp [hd', heq']⟩

/-- Heap store local update: `● h • (l ↦ v) ⇝ ● (h.insert l w) • (l ↦ w)`. -/
public theorem auth_update_store (h : Heap) (l : Loc) (v w : Val) :
    ResourceAlgebra.FrameUpdate
      (ResourceAlgebra.op (Auth.full (.ok h)) (Auth.fragElem (singleton l v)))
      (ResourceAlgebra.op (Auth.full (.ok (h.insert l w))) (Auth.fragElem (singleton l w))) := by
  refine auth_frameUpdate_of_ok (fun h₂ hd heq => ?_)
  have hd' : Disjoint (Heap.empty.insert l w) h₂ := by
    intro k hk1 hk2
    by_cases hkl : k = l
    · subst hkl
      exact hd k (by simp) hk2
    · simp [Heap.lookup_insert_ne hkl] at hk1
  refine ⟨hd', ?_⟩
  apply Heap.ext
  funext k
  by_cases hkl : k = l
  · subst hkl
    simp [union, Heap.lookup_insert_self]
  · have hk := congrArg (fun x : Heap => x.lookup k) heq
    simp only [union, Heap.lookup_insert_ne hkl, Heap.lookup_empty] at hk ⊢
    exact hk

/-- Heap free local update: `● h • (l ↦ v) ⇝ ● (h.erase l) • ε`. -/
public theorem auth_update_free (h : Heap) (l : Loc) (v : Val) :
    ResourceAlgebra.FrameUpdate
      (ResourceAlgebra.op (Auth.full (.ok h)) (Auth.fragElem (singleton l v)))
      (ResourceAlgebra.op (Auth.full (.ok (h.erase l))) (Auth.fragElem (.ok Heap.empty))) := by
  refine auth_frameUpdate_of_ok (fun h₂ hd heq => ?_)
  have hd' : Disjoint Heap.empty h₂ := fun k hk _ => by simp at hk
  refine ⟨hd', ?_⟩
  apply Heap.ext
  funext k
  by_cases hkl : k = l
  · subst hkl
    have hnone : h₂.lookup k = none := by
      by_contra hne
      exact hd k (by simp) (Option.isSome_iff_ne_none.mpr hne)
    simp [union, Heap.lookup_erase_self, Heap.lookup_empty, hnone]
  · have hk := congrArg (fun x : Heap => x.lookup k) heq
    simp only [union, Heap.lookup_erase_ne hkl, Heap.lookup_insert_ne hkl,
      Heap.lookup_empty] at hk ⊢
    exact hk

/-- Heap single-cell allocation local update: if `h.lookup l = none`, then
`● h ⇝ ● (h.insert l v) • (l ↦ v)`. -/
public theorem auth_update_alloc_one (h : Heap) (l : Loc) (v : Val)
    (hfresh : h.lookup l = none) :
    ResourceAlgebra.FrameUpdate
      (ResourceAlgebra.op (Auth.full (.ok h)) (Auth.fragElem (.ok Heap.empty)))
      (ResourceAlgebra.op (Auth.full (.ok (h.insert l v))) (Auth.fragElem (singleton l v))) := by
  refine auth_frameUpdate_of_ok (fun h₂ _ heq => ?_)
  have hh2 : h = h₂ := by
    apply Heap.ext
    funext k
    have hk := congrArg (fun x : Heap => x.lookup k) heq
    simpa [union, Heap.lookup_empty] using hk
  subst hh2
  have hd' : Disjoint (Heap.empty.insert l v) h := by
    intro k hk1 hk2
    by_cases hkl : k = l
    · subst hkl; simp [hfresh] at hk2
    · simp [Heap.lookup_insert_ne hkl] at hk1
  refine ⟨hd', ?_⟩
  apply Heap.ext
  funext k
  by_cases hkl : k = l
  · subst hkl; simp [union, Heap.lookup_insert_self]
  · simp [union, Heap.lookup_insert_ne hkl, Heap.lookup_empty]

/-- Heap range allocation local update. -/
public theorem auth_update_alloc_range (h : Heap) (l : Loc) (n : ℕ) (v : Val)
    (hfresh : ∀ i : ℤ, 0 ≤ i → i < n → h.lookup (l + i) = none) :
    ResourceAlgebra.FrameUpdate
      (ResourceAlgebra.op (Auth.full (.ok h)) (Auth.fragElem (.ok Heap.empty)))
      (ResourceAlgebra.op (Auth.full (.ok (h.insertRange l n v)))
        (Auth.fragElem (rangeFrag l n v))) := by
  refine auth_frameUpdate_of_ok (fun h₂ _ heq => ?_)
  have hh2 : h = h₂ := by
    apply Heap.ext
    funext k
    have hk := congrArg (fun x : Heap => x.lookup k) heq
    simpa [union, Heap.lookup_empty] using hk
  subst hh2
  have hd' : Disjoint (Heap.empty.insertRange l n v) h := by
    intro k hk1 hk2
    by_cases hmem : l ≤ k ∧ k < l + n
    · have hkfresh : h.lookup k = none := by
        let l' : ℤ := l
        let k' : ℤ := k
        have h1 : l' ≤ k' := hmem.1
        have h2 : k' < l' + (n : ℤ) := hmem.2
        have := hfresh (k' - l') (by omega) (by omega)
        have hadd : l' + (k' - l') = k' := by omega
        rwa [hadd] at this
      simp [hkfresh] at hk2
    · simp [Heap.lookup_insertRange_of_not_mem hmem] at hk1
  refine ⟨hd', ?_⟩
  apply Heap.ext
  funext k
  by_cases hmem : l ≤ k ∧ k < l + n
  · simp [union, Heap.lookup_insertRange_of_mem hmem.1 hmem.2]
  · simp [union, Heap.lookup_insertRange_of_not_mem hmem, Heap.lookup_empty]

/-- `insertRange l 1 v h` agrees with `insert l v h`. -/
public theorem insertRange_one_eq_insert (h : Heap) (l : Loc) (v : Val) :
    h.insertRange l 1 v = h.insert l v := by
  apply Heap.ext
  funext k
  by_cases hkl : k = l
  · subst hkl
    have hlo : k ≤ k := le_refl k
    have hhi : k < k + (1 : ℕ) := Int.lt_add_one_iff.mpr (le_refl k)
    rw [Heap.lookup_insertRange_of_mem hlo hhi, Heap.lookup_insert_self]
  · have hnot : ¬ (l ≤ k ∧ k < l + (1 : ℕ)) := by
      intro ⟨h1, h2⟩
      exact hkl (le_antisymm (Int.lt_add_one_iff.mp h2) h1)
    rw [Heap.lookup_insertRange_of_not_mem hnot, Heap.lookup_insert_ne hkl]

/-- Disjoint singleton heap fragments must refer to distinct locations. -/
public theorem disjoint_singleton_ne {l₁ l₂ : Loc} {v₁ v₂ : Val}
    (h : ResourceAlgebra.valid (ResourceAlgebra.op (singleton l₁ v₁) (singleton l₂ v₂))) :
    l₁ ≠ l₂ := by
  intro heq; subst heq
  change ResourceAlgebra.valid (HeapFrag.op (singleton l₁ v₁) (singleton l₁ v₂)) at h
  simp only [HeapFrag.op, singleton] at h
  split_ifs at h with hd
  · exact hd l₁ (by simp) (by simp)
  · exact h

end HeapFrag

/-! ### One-Shot Agreement Resource Algebra `OneShot α` -/

/-- One-shot transition RA: starts in exclusive `pending`, transitions irreversibly to
duplicable agreement `shot a`. Used for the helping mailbox offer protocol in Section 4. -/
public inductive OneShot (α : Type u) where
  /-- Empty (unit) token. -/
  | unit
  /-- Exclusive pending token. -/
  | pending
  /-- Persistent decided value `a`. -/
  | shot (a : α)
  /-- Invalid combination. -/
  | invalid

namespace OneShot

/-- Composition on `OneShot α`. -/
@[expose] public noncomputable def op {α : Type u} : OneShot α → OneShot α → OneShot α
  | .unit, y => y
  | x, .unit => x
  | .shot a, .shot b => by classical exact if a = b then .shot a else .invalid
  | _, _ => .invalid

public noncomputable instance instResourceAlgebraOneShot (α : Type u) :
    ResourceAlgebra (OneShot α) where
  op := OneShot.op
  unit := .unit
  valid
    | .invalid => False
    | _ => True
  op_comm x y := by
    classical
    cases x <;> cases y <;> simp only [OneShot.op]
    rename_i a b
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  op_assoc x y z := by
    classical
    cases x <;> cases y <;> cases z <;> simp only [OneShot.op]
    all_goals split_ifs <;> simp_all
  unit_op x := by cases x <;> rfl
  valid_unit := trivial
  valid_op_left x y h := by
    cases x with
    | invalid => cases y <;> exact h
    | _ => trivial

/-- Irreversible transition `pending ⇝ shot a`. -/
public theorem update_pending_to_shot {α : Type u} (a : α) :
    ResourceAlgebra.FrameUpdate (OneShot.pending : OneShot α) (.shot a) := by
  intro c hc
  cases c with
  | unit => trivial
  | pending | shot _ | invalid => exact False.elim hc

/-- Two agreeing shots combine idempotently: `shot a • shot a = shot a`. -/
public theorem op_shot_self {α : Type u} (a : α) :
    ResourceAlgebra.op (OneShot.shot a) (.shot a) = .shot a := by
  classical
  change OneShot.op (.shot a) (.shot a) = .shot a
  simp [OneShot.op]

/-- Validity of `shot a • shot b` forces `a = b`. -/
public theorem shot_agree {α : Type u} {a b : α}
    (h : ResourceAlgebra.valid (ResourceAlgebra.op (OneShot.shot a) (.shot b))) : a = b := by
  classical
  change (match OneShot.op (.shot a) (.shot b) with | .invalid => False | _ => True) at h
  simp only [OneShot.op] at h
  split_ifs at h with heq
  · exact heq
  · exact False.elim h

end OneShot

/-! ### Finite-support Ghost Map Resource Algebra `GhostMap A` -/

/-- Ghost resource name (`γ ∈ ℕ`). -/
public abbrev GName : Type := ℕ

/-- Finite-support map from ghost names `γ : GName` to elements of a resource algebra `A`. -/
@[ext]
public structure GhostMap (A : Type u) [ResourceAlgebra A] where
  /-- Resource owned at ghost name `γ`. -/
  lookup : GName → A
  /-- Only finitely many ghost names carry non-unit resources. -/
  finite_supp : Set.Finite {γ : GName | lookup γ ≠ ResourceAlgebra.unit}

namespace GhostMap

variable {A : Type u} [ResourceAlgebra A]

/-- Empty ghost map. -/
@[expose] public def empty : GhostMap A where
  lookup _ := ResourceAlgebra.unit
  finite_supp := by simp

/-- Singleton ghost map owning `a` at name `γ`. -/
@[expose] public def singleton (γ : GName) (a : A) : GhostMap A where
  lookup k := if k = γ then a else ResourceAlgebra.unit
  finite_supp := by
    refine (Set.finite_singleton γ).subset ?_
    intro k hk
    simp only [Set.mem_ofPred_eq] at hk
    by_contra hne
    have hneq : k ≠ γ := hne
    simp [hneq] at hk

/-- Looking up the owning key in a singleton ghost map returns its resource. -/
public theorem lookup_singleton_self (γ : GName) (a : A) : (singleton γ a).lookup γ = a := by
  simp [singleton]

/-- Pointwise composition of ghost maps. -/
@[expose] public def op (m₁ m₂ : GhostMap A) : GhostMap A where
  lookup k := ResourceAlgebra.op (m₁.lookup k) (m₂.lookup k)
  finite_supp := by
    refine (m₁.finite_supp.union m₂.finite_supp).subset ?_
    intro k hk
    simp only [Set.mem_ofPred_eq] at hk
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    rw [hnot.1, hnot.2, ResourceAlgebra.unit_op] at hk
    exact hk rfl

public instance instResourceAlgebraGhostMap : ResourceAlgebra (GhostMap A) where
  op := GhostMap.op
  unit := GhostMap.empty
  valid m := ∀ k, ResourceAlgebra.valid (m.lookup k)
  op_comm m₁ m₂ := by ext k; exact ResourceAlgebra.op_comm _ _
  op_assoc m₁ m₂ m₃ := by ext k; exact ResourceAlgebra.op_assoc _ _ _
  unit_op m := by ext k; exact ResourceAlgebra.unit_op _
  valid_unit _ := ResourceAlgebra.valid_unit
  valid_op_left m₁ m₂ h k := ResourceAlgebra.valid_op_left (m₁.lookup k) (m₂.lookup k) (h k)

/-- Combining two singletons at the same ghost name `γ`. -/
public theorem singleton_op (γ : GName) (a b : A) :
    ResourceAlgebra.op (singleton γ a) (singleton γ b) =
      singleton γ (ResourceAlgebra.op a b) := by
  ext k
  change ResourceAlgebra.op ((singleton γ a).lookup k) ((singleton γ b).lookup k) = _
  by_cases hk : k = γ
  · simp [singleton, hk]
  · simp [singleton, hk, ResourceAlgebra.unit_op]

/-- Lifting validity from a ghost map to a specific ghost name `γ`. -/
public theorem valid_at {m : GhostMap A} (h : ResourceAlgebra.valid m) (γ : GName) :
    ResourceAlgebra.valid (m.lookup γ) := h γ

/-- Lifting a frame-preserving update in `A` to a singleton ghost map at name `γ`. -/
public theorem frameUpdate_singleton (γ : GName) {a b : A}
    (h : ResourceAlgebra.FrameUpdate a b) :
    ResourceAlgebra.FrameUpdate (singleton γ a) (singleton γ b) := by
  intro m hm k
  have hk := hm k
  change ResourceAlgebra.valid (ResourceAlgebra.op ((singleton γ a).lookup k) (m.lookup k)) at hk
  change ResourceAlgebra.valid (ResourceAlgebra.op ((singleton γ b).lookup k) (m.lookup k))
  by_cases hkg : k = γ
  · subst hkg
    simp only [singleton, ↓reduceIte] at hk ⊢
    exact h (m.lookup k) hk
  · simpa [singleton, hkg] using hk

/-- Dynamic ghost-name allocation: given any valid finite-support ghost map `m` and valid `a`,
there exists a fresh name `γ` such that `singleton γ a • m` is valid. -/
public theorem exists_fresh_alloc (m : GhostMap A) {a : A}
    (hm : ResourceAlgebra.valid m) (ha : ResourceAlgebra.valid a) :
    ∃ γ : GName, ResourceAlgebra.valid (ResourceAlgebra.op (singleton γ a) m) := by
  classical
  let s : Finset GName := m.finite_supp.toFinset
  let γ : GName := if hs : s.Nonempty then s.max' hs + 1 else 0
  have hnotmem : γ ∉ s := by
    by_cases hs : s.Nonempty
    · simp only [γ, hs, ↓reduceDIte]
      intro hmem
      have hle : s.max' hs + 1 ≤ s.max' hs := Finset.le_max' s _ hmem
      dsimp only [GName] at hle
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      simp [γ, hs]
  have hunit : m.lookup γ = ResourceAlgebra.unit := by
    by_contra hne
    exact hnotmem (m.finite_supp.mem_toFinset.mpr hne)
  refine ⟨γ, fun k => ?_⟩
  change ResourceAlgebra.valid (ResourceAlgebra.op ((singleton γ a).lookup k) (m.lookup k))
  by_cases hk : k = γ
  · subst hk
    simp only [singleton, ↓reduceIte, hunit, ResourceAlgebra.op_unit]
    exact ha
  · simp only [singleton, hk, ↓reduceIte, ResourceAlgebra.unit_op]
    exact hm k

end GhostMap

/-! ### Disjoint-Mask Resource Algebra `MaskRA` -/

/-- Invariant identifier (`i ∈ ℕ`). -/
public abbrev InvId : Type := ℕ

/-- Invariant mask (`E ⊆ ℕ`), representing a set of enabled invariants (Section 4, Figure 14). -/
public abbrev Mask : Type := Set InvId

/-- Disjoint-union resource algebra over invariant masks (`ownE`), supporting mask splitting
and framing in fancy updates. -/
public inductive MaskRA where
  /-- Valid mask `E`. -/
  | ok (E : Mask)
  /-- Invalid overlapping mask combination. -/
  | invalid

namespace MaskRA

/-- Disjoint-union composition on `MaskRA`. -/
@[expose] public noncomputable def op : MaskRA → MaskRA → MaskRA
  | .ok E₁, .ok E₂ => by
      classical
      exact if Disjoint E₁ E₂ then .ok (E₁ ∪ E₂) else .invalid
  | _, _ => .invalid

public noncomputable instance instResourceAlgebraMaskRA : ResourceAlgebra MaskRA where
  op := MaskRA.op
  unit := .ok ∅
  valid
    | .ok _ => True
    | .invalid => False
  op_comm x y := by
    classical
    cases x with
    | invalid => cases y <;> rfl
    | ok E₁ =>
      cases y with
      | invalid => rfl
      | ok E₂ =>
        simp only [MaskRA.op]
        by_cases h : Disjoint E₁ E₂
        · simp [h, h.symm, Set.union_comm]
        · have h' : ¬ Disjoint E₂ E₁ := fun hd => h hd.symm
          simp [h, h']
  op_assoc x y z := by
    classical
    cases x with
    | invalid => rfl
    | ok E₁ =>
      cases y with
      | invalid => cases z <;> rfl
      | ok E₂ =>
        cases z with
        | invalid =>
          simp only [MaskRA.op]
          split_ifs <;> rfl
        | ok E₃ =>
          simp only [MaskRA.op]
          by_cases h12 : Disjoint E₁ E₂
          · by_cases h23 : Disjoint E₂ E₃
            · by_cases h13 : Disjoint E₁ E₃
              · have hdL : Disjoint (E₁ ∪ E₂) E₃ := Disjoint.union_left h13 h23
                have hdR : Disjoint E₁ (E₂ ∪ E₃) := Disjoint.union_right h12 h13
                simp [h12, h23, hdL, hdR, Set.union_assoc]
              · have hndL : ¬ Disjoint (E₁ ∪ E₂) E₃ :=
                  fun h => h13 (h.mono_left Set.subset_union_left)
                have hndR : ¬ Disjoint E₁ (E₂ ∪ E₃) :=
                  fun h => h13 (h.mono_right Set.subset_union_right)
                simp [h12, h23, hndL, hndR]
            · have hndL : ¬ Disjoint (E₁ ∪ E₂) E₃ :=
                fun h => h23 (h.mono_left Set.subset_union_right)
              simp [h12, h23, hndL]
          · by_cases h23 : Disjoint E₂ E₃
            · have hndR : ¬ Disjoint E₁ (E₂ ∪ E₃) :=
                fun h => h12 (h.mono_right Set.subset_union_left)
              simp [h12, h23, hndR]
            · simp [h12, h23]
  unit_op x := by
    classical
    cases x with
    | invalid => rfl
    | ok E => simp [MaskRA.op]
  valid_unit := trivial
  valid_op_left x y h := by
    cases x with
    | ok _ => trivial
    | invalid => exact h

/-- Composing two disjoint masks yields their union. -/
public theorem op_disjoint {E₁ E₂ : Mask} (h : Disjoint E₁ E₂) :
    ResourceAlgebra.op (MaskRA.ok E₁) (.ok E₂) = .ok (E₁ ∪ E₂) := by
  classical
  change MaskRA.op (.ok E₁) (.ok E₂) = .ok (E₁ ∪ E₂)
  simp [MaskRA.op, h]

/-- `ok E₁ • ok E₂` is valid iff `E₁` and `E₂` are disjoint. -/
public theorem valid_op_iff (E₁ E₂ : Mask) :
    ResourceAlgebra.valid (ResourceAlgebra.op (MaskRA.ok E₁) (.ok E₂)) ↔ Disjoint E₁ E₂ := by
  classical
  change (match MaskRA.op (.ok E₁) (.ok E₂) with | .ok _ => True | .invalid => False) ↔ _
  simp only [MaskRA.op]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => trivial⟩
  · exact ⟨False.elim, fun hd => absurd hd h⟩

/-- Splitting an element `i ∈ E` out of `MaskRA.ok E`. -/
public theorem split_mem {i : InvId} {E : Mask} (hi : i ∈ E) :
    MaskRA.ok E = ResourceAlgebra.op (MaskRA.ok (E \ {i})) (.ok {i}) := by
  have hd : Disjoint (E \ {i}) {i} := Set.disjoint_singleton_right.mpr (by simp)
  rw [op_disjoint hd]
  congr 1
  ext x
  by_cases hx : x = i
  · subst hx; simp [hi]
  · simp [hx]

end MaskRA

/-! ### Composite Resource Algebra `HeapLangRes` -/

/-- Composite ghost resource algebra for HeapLang^< and the concurrent stack case study:
1. `heap`: authoritative finite-domain heap (`Auth HeapFrag`);
2. `callPerms`: singleton authoritative multiset of call permissions (`Auth (Multiset CP)`);
3. `inProg`: per-stack authoritative `in_progress` multisets (`GhostMap (Auth (Multiset Val))`);
4. `offers`: per-offer one-shot state tokens (`GhostMap (OneShot Bool)`);
5. `mask`: enabled/open invariant mask tokens (`MaskRA`);
6. `openInvs`: authoritative multiset of currently open invariant IDs (`Auth (Multiset InvId)`). -/
@[ext]
public structure HeapLangRes where
  /-- Authoritative heap ghost state. -/
  heap : Auth HeapFrag
  /-- Singleton authoritative multiset of call permissions (Section 3.1). -/
  callPerms : Auth (Multiset CP)
  /-- Per-stack `in_progress` authoritative multisets (Section 4, Figure 15). -/
  inProg : GhostMap (Auth (Multiset Val))
  /-- Per-offer one-shot tokens for the helping mailbox (Section 4). -/
  offers : GhostMap (OneShot Bool)
  /-- Enabled invariant mask tokens (`ownE`). -/
  mask : MaskRA
  /-- Authoritative open-invariant tracking (`ownD`). -/
  openInvs : Auth (Multiset InvId)

namespace HeapLangRes

public noncomputable instance instResourceAlgebraHeapLangRes :
    ResourceAlgebra HeapLangRes where
  op r₁ r₂ :=
    ⟨ResourceAlgebra.op r₁.heap r₂.heap,
     ResourceAlgebra.op r₁.callPerms r₂.callPerms,
     ResourceAlgebra.op r₁.inProg r₂.inProg,
     ResourceAlgebra.op r₁.offers r₂.offers,
     ResourceAlgebra.op r₁.mask r₂.mask,
     ResourceAlgebra.op r₁.openInvs r₂.openInvs⟩
  unit :=
    ⟨ResourceAlgebra.unit, ResourceAlgebra.unit, ResourceAlgebra.unit,
     ResourceAlgebra.unit, ResourceAlgebra.unit, ResourceAlgebra.unit⟩
  valid r :=
    ResourceAlgebra.valid r.heap ∧
    ResourceAlgebra.valid r.callPerms ∧
    ResourceAlgebra.valid r.inProg ∧
    ResourceAlgebra.valid r.offers ∧
    ResourceAlgebra.valid r.mask ∧
    ResourceAlgebra.valid r.openInvs
  op_comm r₁ r₂ := by
    apply HeapLangRes.ext <;> exact ResourceAlgebra.op_comm _ _
  op_assoc r₁ r₂ r₃ := by
    apply HeapLangRes.ext <;> exact ResourceAlgebra.op_assoc _ _ _
  unit_op r := by
    apply HeapLangRes.ext <;> exact ResourceAlgebra.unit_op _
  valid_unit :=
    ⟨ResourceAlgebra.valid_unit, ResourceAlgebra.valid_unit, ResourceAlgebra.valid_unit,
     ResourceAlgebra.valid_unit, ResourceAlgebra.valid_unit, ResourceAlgebra.valid_unit⟩
  valid_op_left r₁ r₂ h :=
    ⟨ResourceAlgebra.valid_op_left _ _ h.1,
     ResourceAlgebra.valid_op_left _ _ h.2.1,
     ResourceAlgebra.valid_op_left _ _ h.2.2.1,
     ResourceAlgebra.valid_op_left _ _ h.2.2.2.1,
     ResourceAlgebra.valid_op_left _ _ h.2.2.2.2.1,
     ResourceAlgebra.valid_op_left _ _ h.2.2.2.2.2⟩

/-- Embed an authoritative-heap resource into `HeapLangRes`. -/
@[expose] public noncomputable def ofHeap (x : Auth HeapFrag) : HeapLangRes :=
  ⟨x, ResourceAlgebra.unit, ResourceAlgebra.unit, ResourceAlgebra.unit,
   ResourceAlgebra.unit, ResourceAlgebra.unit⟩

/-- Embed a call-permissions resource into `HeapLangRes`. -/
@[expose] public noncomputable def ofCP (x : Auth (Multiset CP)) : HeapLangRes :=
  ⟨ResourceAlgebra.unit, x, ResourceAlgebra.unit, ResourceAlgebra.unit,
   ResourceAlgebra.unit, ResourceAlgebra.unit⟩

/-- Embed an `in_progress` multiset resource at ghost name `γ`. -/
@[expose] public noncomputable def ofInProg (γ : GName) (x : Auth (Multiset Val)) : HeapLangRes :=
  ⟨ResourceAlgebra.unit, ResourceAlgebra.unit, GhostMap.singleton γ x, ResourceAlgebra.unit,
   ResourceAlgebra.unit, ResourceAlgebra.unit⟩

/-- Embed a mailbox offer one-shot token at ghost name `γ`. -/
@[expose] public noncomputable def ofOffer (γ : GName) (x : OneShot Bool) : HeapLangRes :=
  ⟨ResourceAlgebra.unit, ResourceAlgebra.unit, ResourceAlgebra.unit, GhostMap.singleton γ x,
   ResourceAlgebra.unit, ResourceAlgebra.unit⟩

/-- Embed a mask token into `HeapLangRes`. -/
@[expose] public noncomputable def ofMask (x : MaskRA) : HeapLangRes :=
  ⟨ResourceAlgebra.unit, ResourceAlgebra.unit, ResourceAlgebra.unit, ResourceAlgebra.unit,
   x, ResourceAlgebra.unit⟩

/-- Embed an open-invariant tracking resource into `HeapLangRes`. -/
@[expose] public noncomputable def ofOpenInvs (x : Auth (Multiset InvId)) : HeapLangRes :=
  ⟨ResourceAlgebra.unit, ResourceAlgebra.unit, ResourceAlgebra.unit, ResourceAlgebra.unit,
   ResourceAlgebra.unit, x⟩

/-- `ofHeap` is a resource homomorphism. -/
public theorem ofHeap_op (x y : Auth HeapFrag) :
    ofHeap (ResourceAlgebra.op x y) = ResourceAlgebra.op (ofHeap x) (ofHeap y) := by
  apply HeapLangRes.ext
  · rfl
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm

/-- `ofCP` is a resource homomorphism. -/
public theorem ofCP_op (x y : Auth (Multiset CP)) :
    ofCP (ResourceAlgebra.op x y) = ResourceAlgebra.op (ofCP x) (ofCP y) := by
  apply HeapLangRes.ext
  · exact (ResourceAlgebra.unit_op _).symm
  · rfl
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm

/-- `ofInProg γ` is a resource homomorphism. -/
public theorem ofInProg_op (γ : GName) (x y : Auth (Multiset Val)) :
    ofInProg γ (ResourceAlgebra.op x y) = ResourceAlgebra.op (ofInProg γ x) (ofInProg γ y) := by
  apply HeapLangRes.ext
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (GhostMap.singleton_op γ x y).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm

/-- `ofOffer γ` is a resource homomorphism. -/
public theorem ofOffer_op (γ : GName) (x y : OneShot Bool) :
    ofOffer γ (ResourceAlgebra.op x y) = ResourceAlgebra.op (ofOffer γ x) (ofOffer γ y) := by
  apply HeapLangRes.ext
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (GhostMap.singleton_op γ x y).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm

/-- `ofMask` is a resource homomorphism. -/
public theorem ofMask_op (x y : MaskRA) :
    ofMask (ResourceAlgebra.op x y) = ResourceAlgebra.op (ofMask x) (ofMask y) := by
  apply HeapLangRes.ext
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · rfl
  · exact (ResourceAlgebra.unit_op _).symm

/-- `ofOpenInvs` is a resource homomorphism. -/
public theorem ofOpenInvs_op (x y : Auth (Multiset InvId)) :
    ofOpenInvs (ResourceAlgebra.op x y) = ResourceAlgebra.op (ofOpenInvs x) (ofOpenInvs y) := by
  apply HeapLangRes.ext
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · exact (ResourceAlgebra.unit_op _).symm
  · rfl

/-- Lift a heap frame-preserving update to `HeapLangRes`. -/
public theorem frameUpdate_ofHeap {x y : Auth HeapFrag} (h : ResourceAlgebra.FrameUpdate x y) :
    ResourceAlgebra.FrameUpdate (ofHeap x) (ofHeap y) := by
  intro r hr
  exact ⟨h r.heap hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩

/-- Lift a call-permissions frame-preserving update to `HeapLangRes`. -/
public theorem frameUpdate_ofCP {x y : Auth (Multiset CP)}
    (h : ResourceAlgebra.FrameUpdate x y) :
    ResourceAlgebra.FrameUpdate (ofCP x) (ofCP y) := by
  intro r hr
  exact ⟨hr.1, h r.callPerms hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩

/-- Lift an `in_progress` frame-preserving update to `HeapLangRes`. -/
public theorem frameUpdate_ofInProg (γ : GName) {x y : Auth (Multiset Val)}
    (h : ResourceAlgebra.FrameUpdate x y) :
    ResourceAlgebra.FrameUpdate (ofInProg γ x) (ofInProg γ y) := by
  intro r hr
  exact ⟨hr.1, hr.2.1, GhostMap.frameUpdate_singleton γ h r.inProg hr.2.2.1,
    hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩

/-- Lift an offer one-shot frame-preserving update to `HeapLangRes`. -/
public theorem frameUpdate_ofOffer (γ : GName) {x y : OneShot Bool}
    (h : ResourceAlgebra.FrameUpdate x y) :
    ResourceAlgebra.FrameUpdate (ofOffer γ x) (ofOffer γ y) := by
  intro r hr
  exact ⟨hr.1, hr.2.1, hr.2.2.1, GhostMap.frameUpdate_singleton γ h r.offers hr.2.2.2.1,
    hr.2.2.2.2.1, hr.2.2.2.2.2⟩

/-- Lift an open-invariant tracking frame-preserving update to `HeapLangRes`. -/
public theorem frameUpdate_ofOpenInvs {x y : Auth (Multiset InvId)}
    (h : ResourceAlgebra.FrameUpdate x y) :
    ResourceAlgebra.FrameUpdate (ofOpenInvs x) (ofOpenInvs y) := by
  intro r hr
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, h r.openInvs hr.2.2.2.2.2⟩

/-- Allocate a fresh `in_progress` authoritative multiset `● M`. -/
public theorem exists_fresh_inProg (r : HeapLangRes) (M : Multiset Val)
    (hr : ResourceAlgebra.valid r) :
    ∃ γ : GName, ResourceAlgebra.valid (ResourceAlgebra.op (ofInProg γ (Auth.full M)) r) := by
  have ha : ResourceAlgebra.valid (Auth.full M) :=
    ⟨trivial, ⟨M, (ResourceAlgebra.unit_op M).symm⟩⟩
  obtain ⟨γ, hγ⟩ := GhostMap.exists_fresh_alloc r.inProg hr.2.2.1 ha
  refine ⟨γ, ?_, ?_, hγ, ?_, ?_, ?_⟩
  · change ResourceAlgebra.valid (ResourceAlgebra.op ResourceAlgebra.unit r.heap)
    rw [ResourceAlgebra.unit_op]; exact hr.1
  · change ResourceAlgebra.valid (ResourceAlgebra.op ResourceAlgebra.unit r.callPerms)
    rw [ResourceAlgebra.unit_op]; exact hr.2.1
  · change ResourceAlgebra.valid (ResourceAlgebra.op ResourceAlgebra.unit r.offers)
    rw [ResourceAlgebra.unit_op]; exact hr.2.2.2.1
  · change ResourceAlgebra.valid (ResourceAlgebra.op ResourceAlgebra.unit r.mask)
    rw [ResourceAlgebra.unit_op]; exact hr.2.2.2.2.1
  · change ResourceAlgebra.valid (ResourceAlgebra.op ResourceAlgebra.unit r.openInvs)
    rw [ResourceAlgebra.unit_op]; exact hr.2.2.2.2.2

/-- Allocate a fresh pending offer token at a new ghost name `γ`. -/
public theorem exists_fresh_offer (r : HeapLangRes) (hr : ResourceAlgebra.valid r) :
    ∃ γ : GName, ResourceAlgebra.valid (ResourceAlgebra.op (ofOffer γ .pending) r) := by
  have ha : ResourceAlgebra.valid (OneShot.pending : OneShot Bool) := trivial
  obtain ⟨γ, hγ⟩ := GhostMap.exists_fresh_alloc r.offers hr.2.2.2.1 ha
  refine ⟨γ, ?_, ?_, ?_, hγ, ?_, ?_⟩
  · change ResourceAlgebra.valid (ResourceAlgebra.op ResourceAlgebra.unit r.heap)
    rw [ResourceAlgebra.unit_op]; exact hr.1
  · change ResourceAlgebra.valid (ResourceAlgebra.op ResourceAlgebra.unit r.callPerms)
    rw [ResourceAlgebra.unit_op]; exact hr.2.1
  · change ResourceAlgebra.valid (ResourceAlgebra.op ResourceAlgebra.unit r.inProg)
    rw [ResourceAlgebra.unit_op]; exact hr.2.2.1
  · change ResourceAlgebra.valid (ResourceAlgebra.op ResourceAlgebra.unit r.mask)
    rw [ResourceAlgebra.unit_op]; exact hr.2.2.2.2.1
  · change ResourceAlgebra.valid (ResourceAlgebra.op ResourceAlgebra.unit r.openInvs)
    rw [ResourceAlgebra.unit_op]; exact hr.2.2.2.2.2

end HeapLangRes

end Papers.arxiv_2212_14126
