module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucius Gregory Meredith, Michael Stay,
   "Name-free combinators for concurrency", arXiv:1703.07054v2, https://arxiv.org/abs/1703.07054v2.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1703_07054.BarbedBisimulation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.AddSub

/-!
# The Asynchronous $\pi$-Calculus

This module formalizes Appendix Sections 4.3–4.5 of L. G. Meredith and M. Stay, *Name-free
combinators for concurrency* (`arXiv:1703.07054v2`, `main.tex:911-986`): the asynchronous
$\pi$-calculus parameterized over channel names, structural congruence (Definition 10: abelian
monoid laws, $\alpha$-renaming, all four scope laws, recursion law, and name-equivalence law),
operational semantics (`COMM`, `PAR`, `NEW`, `EQUIV`), observation relation (Definition 5), and
$\mathcal{N}$-barbed bisimulation (Definition 6).

## Main definitions

- `PiProc`: universe-polymorphic syntax of asynchronous $\pi$-calculus processes
  (`main.tex:926-929`).
- `PiProc.mapNames`: functorial renaming along a map on channel names.
- `piFreeNames`, `piAllNames`, `piBoundNames`: free, occurring, and bound names.
- `piSubst`: capture-avoiding substitution `P{v/y}`.
- `PiStructCong`: structural congruence $\equiv$ on `PiProc Name` (Definition 10,
  `main.tex:943-968`).
- `PiRed`: single-step operational semantics (`main.tex:970-980`).
- `PiBarb`, `piBarbedSystem`, `piWeakBarbedBisim`: observation relation (Definition 5) and
  $\mathcal{N}$-barbed bisimilarity (Definition 6, `main.tex:737-775`).

## Main results

- `not_piRed_zero`, `not_piBarb_zero`: `0` has no reductions and no barbs even under full
  `PiStructCong` (including all four scope laws and recursion).
- `piStructCong_visibleAtoms`: full `PiStructCong` preserves `piVisibleAtoms` on `rep`-free
  processes.
- `piRed_of_no_none`: exact one-step reduction classification for `rep`-free processes with no
  bound-channel atoms.
-/

public section

namespace Papers.arxiv_1703_07054

universe u v

/-- Syntax of the asynchronous $\pi$-calculus parameterized over a name type `Name`
(`main.tex:926-929`). -/
inductive PiProc (Name : Type u) : Type u where
  /-- Inert process `0`. -/
  | zero : PiProc Name
  /-- Input comprehension `for(y ← x) P`, binding `y` in `P`. -/
  | input (y x : Name) (P : PiProc Name) : PiProc Name
  /-- Asynchronous output `x!(y)`. -/
  | output (x y : Name) : PiProc Name
  /-- Fresh-name restriction `(new x) P`. -/
  | new (x : Name) (P : PiProc Name) : PiProc Name
  /-- Parallel composition `P | Q`. -/
  | par (P Q : PiProc Name) : PiProc Name
  /-- Replication `*P`. -/
  | rep (P : PiProc Name) : PiProc Name
  deriving DecidableEq

/-- Functorial action on channel names of a $\pi$-calculus process. -/
def PiProc.mapNames {α : Type u} {β : Type v} (f : α → β) : PiProc α → PiProc β
  | .zero => .zero
  | .input y x P => .input (f y) (f x) (P.mapNames f)
  | .output x y => .output (f x) (f y)
  | .new x P => .new (f x) (P.mapNames f)
  | .par P Q => .par (P.mapNames f) (Q.mapNames f)
  | .rep P => .rep (P.mapNames f)

/-- `mapNames` on `0`. -/
@[simp] theorem PiProc.mapNames_zero {α : Type u} {β : Type v} (f : α → β) :
    (PiProc.zero : PiProc α).mapNames f = .zero := by rfl
/-- `mapNames` on `for(y ← x) P`. -/
@[simp] theorem PiProc.mapNames_input {α : Type u} {β : Type v} (f : α → β)
    (y x : α) (P : PiProc α) :
    (PiProc.input y x P).mapNames f = .input (f y) (f x) (P.mapNames f) := by rfl
/-- `mapNames` on `x!(y)`. -/
@[simp] theorem PiProc.mapNames_output {α : Type u} {β : Type v} (f : α → β) (x y : α) :
    (PiProc.output x y).mapNames f = .output (f x) (f y) := by rfl
/-- `mapNames` on `(new x) P`. -/
@[simp] theorem PiProc.mapNames_new {α : Type u} {β : Type v} (f : α → β) (x : α) (P : PiProc α) :
    (PiProc.new x P).mapNames f = .new (f x) (P.mapNames f) := by rfl
/-- `mapNames` on `P | Q`. -/
@[simp] theorem PiProc.mapNames_par {α : Type u} {β : Type v} (f : α → β) (P Q : PiProc α) :
    (PiProc.par P Q).mapNames f = .par (P.mapNames f) (Q.mapNames f) := by rfl
/-- `mapNames` on `*P`. -/
@[simp] theorem PiProc.mapNames_rep {α : Type u} {β : Type v} (f : α → β) (P : PiProc α) :
    (PiProc.rep P).mapNames f = .rep (P.mapNames f) := by rfl

section Generic

variable {Name : Type u}

/-- Structural size of a $\pi$-calculus process (preserved by name renaming). -/
def piProcSize : PiProc Name → ℕ
  | .zero => 1
  | .input _ _ P => piProcSize P + 1
  | .output _ _ => 1
  | .new _ P => piProcSize P + 1
  | .par P Q => piProcSize P + piProcSize Q + 1
  | .rep P => piProcSize P + 1

/-- `piProcSize` of `0`. -/
@[simp] theorem piProcSize_zero : piProcSize (.zero : PiProc Name) = 1 := by rfl
/-- `piProcSize` of `for(y ← x) P`. -/
@[simp] theorem piProcSize_input (y x : Name) (P : PiProc Name) :
    piProcSize (.input y x P) = piProcSize P + 1 := by rfl
/-- `piProcSize` of `x!(y)`. -/
@[simp] theorem piProcSize_output (x y : Name) : piProcSize (.output x y) = 1 := by rfl
/-- `piProcSize` of `(new x) P`. -/
@[simp] theorem piProcSize_new (x : Name) (P : PiProc Name) :
    piProcSize (.new x P) = piProcSize P + 1 := by rfl
/-- `piProcSize` of `P | Q`. -/
@[simp] theorem piProcSize_par (P Q : PiProc Name) :
    piProcSize (.par P Q) = piProcSize P + piProcSize Q + 1 := by rfl
/-- `piProcSize` of `*P`. -/
@[simp] theorem piProcSize_rep (P : PiProc Name) :
    piProcSize (.rep P) = piProcSize P + 1 := by rfl

/-- Whether a $\pi$-calculus process contains a `*P` constructor. -/
def piHasRep : PiProc Name → Bool
  | .zero => false
  | .input _ _ P => piHasRep P
  | .output _ _ => false
  | .new _ P => piHasRep P
  | .par P Q => piHasRep P || piHasRep Q
  | .rep _ => true

/-- Whether a $\pi$-calculus process has any unguarded `input`, `output`, or `rep` constructor
(false on `0` and `(new x) 0`, invariant under all structural congruence laws). -/
def piHasTopAtom : PiProc Name → Bool
  | .zero => false
  | .input _ _ _ => true
  | .output _ _ => true
  | .new _ P => piHasTopAtom P
  | .par P Q => piHasTopAtom P || piHasTopAtom Q
  | .rep _ => true

/-- `piHasTopAtom` of `0` is `false`. -/
@[simp] theorem piHasTopAtom_zero : piHasTopAtom (.zero : PiProc Name) = false := by rfl
/-- `piHasTopAtom` of `for(y ← x) P` is `true`. -/
@[simp] theorem piHasTopAtom_input (y x : Name) (P : PiProc Name) :
    piHasTopAtom (.input y x P) = true := by rfl
/-- `piHasTopAtom` of `x!(y)` is `true`. -/
@[simp] theorem piHasTopAtom_output (x y : Name) : piHasTopAtom (.output x y) = true := by rfl
/-- `piHasTopAtom` of `(new x) P`. -/
@[simp] theorem piHasTopAtom_new (x : Name) (P : PiProc Name) :
    piHasTopAtom (.new x P) = piHasTopAtom P := by rfl
/-- `piHasTopAtom` of `P | Q`. -/
@[simp] theorem piHasTopAtom_par (P Q : PiProc Name) :
    piHasTopAtom (.par P Q) = (piHasTopAtom P || piHasTopAtom Q) := by rfl
/-- `piHasTopAtom` of `*P` is `true`. -/
@[simp] theorem piHasTopAtom_rep (P : PiProc Name) : piHasTopAtom (.rep P) = true := by rfl

/-- `piHasRep` of `0` is `false`. -/
@[simp] theorem piHasRep_zero : piHasRep (.zero : PiProc Name) = false := by rfl
/-- `piHasRep` of `x!(y)` is `false`. -/
@[simp] theorem piHasRep_output (x y : Name) : piHasRep (.output x y) = false := by rfl
/-- `piHasRep` of `for(y ← x) P`. -/
@[simp] theorem piHasRep_input (y x : Name) (P : PiProc Name) :
    piHasRep (.input y x P) = piHasRep P := by rfl
/-- `piHasRep` of `(new x) P`. -/
@[simp] theorem piHasRep_new (x : Name) (P : PiProc Name) :
    piHasRep (.new x P) = piHasRep P := by rfl
/-- `piHasRep` of `P | Q`. -/
@[simp] theorem piHasRep_par (P Q : PiProc Name) :
    piHasRep (.par P Q) = (piHasRep P || piHasRep Q) := by rfl
/-- `piHasRep` of `*P` is `true`. -/
@[simp] theorem piHasRep_rep (P : PiProc Name) : piHasRep (.rep P) = true := by rfl

end Generic

section Names

variable {Name : Type u} [DecidableEq Name]

/-- Free names `FN(P)` of a $\pi$-calculus process. -/
def piFreeNames : PiProc Name → Finset Name
  | .zero => ∅
  | .input y x P => insert x ((piFreeNames P).erase y)
  | .output x y => {x, y}
  | .new x P => (piFreeNames P).erase x
  | .par P Q => piFreeNames P ∪ piFreeNames Q
  | .rep P => piFreeNames P

/-- Free names of `0`. -/
@[simp] theorem piFreeNames_zero : piFreeNames (.zero : PiProc Name) = ∅ := by rfl
/-- Free names of `for(y ← x) P`. -/
@[simp] theorem piFreeNames_input (y x : Name) (P : PiProc Name) :
    piFreeNames (.input y x P) = insert x ((piFreeNames P).erase y) := by rfl
/-- Free names of `x!(y)`. -/
@[simp] theorem piFreeNames_output (x y : Name) : piFreeNames (.output x y) = {x, y} := by rfl
/-- Free names of `(new x) P`. -/
@[simp] theorem piFreeNames_new (x : Name) (P : PiProc Name) :
    piFreeNames (.new x P) = (piFreeNames P).erase x := by rfl
/-- Free names of `P | Q`. -/
@[simp] theorem piFreeNames_par (P Q : PiProc Name) :
    piFreeNames (.par P Q) = piFreeNames P ∪ piFreeNames Q := by rfl
/-- Free names of `*P`. -/
@[simp] theorem piFreeNames_rep (P : PiProc Name) :
    piFreeNames (.rep P) = piFreeNames P := by rfl

/-- All names (free or bound) occurring in a $\pi$-calculus process. -/
def piAllNames : PiProc Name → Finset Name
  | .zero => ∅
  | .input y x P => insert y (insert x (piAllNames P))
  | .output x y => {x, y}
  | .new x P => insert x (piAllNames P)
  | .par P Q => piAllNames P ∪ piAllNames Q
  | .rep P => piAllNames P

/-- `piAllNames` of `0`. -/
@[simp] theorem piAllNames_zero : piAllNames (.zero : PiProc Name) = ∅ := by rfl
/-- `piAllNames` of `for(y ← x) P`. -/
@[simp] theorem piAllNames_input (y x : Name) (P : PiProc Name) :
    piAllNames (.input y x P) = insert y (insert x (piAllNames P)) := by rfl
/-- `piAllNames` of `x!(y)`. -/
@[simp] theorem piAllNames_output (x y : Name) : piAllNames (.output x y) = {x, y} := by rfl
/-- `piAllNames` of `(new x) P`. -/
@[simp] theorem piAllNames_new (x : Name) (P : PiProc Name) :
    piAllNames (.new x P) = insert x (piAllNames P) := by rfl
/-- `piAllNames` of `P | Q`. -/
@[simp] theorem piAllNames_par (P Q : PiProc Name) :
    piAllNames (.par P Q) = piAllNames P ∪ piAllNames Q := by rfl
/-- `piAllNames` of `*P`. -/
@[simp] theorem piAllNames_rep (P : PiProc Name) :
    piAllNames (.rep P) = piAllNames P := by rfl

/-- Bound names `BN(P)` of a $\pi$-calculus process. -/
def piBoundNames (P : PiProc Name) : Finset Name :=
  piAllNames P \ piFreeNames P

/-- Every free name of `P` belongs to `piAllNames P`. -/
theorem piFreeNames_subset_allNames (P : PiProc Name) : piFreeNames P ⊆ piAllNames P := by
  induction P with
  | zero => exact Finset.Subset.refl _
  | input y x P ih =>
    intro a ha
    simp only [piFreeNames, Finset.mem_insert, Finset.mem_erase] at ha
    simp only [piAllNames, Finset.mem_insert]
    rcases ha with rfl | ⟨_, haP⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (ih haP))
  | output _ _ => exact Finset.Subset.refl _
  | new x P ih =>
    intro a ha
    simp only [piFreeNames, Finset.mem_erase] at ha
    simp only [piAllNames, Finset.mem_insert]
    exact Or.inr (ih ha.2)
  | par _ _ ih₁ ih₂ => exact Finset.union_subset_union ih₁ ih₂
  | rep _ ih => exact ih

/-- Replace free occurrences of `y` by `z` in a $\pi$-calculus process (capture-avoiding when
`z ∉ piAllNames P`). -/
def piReplaceFree (z y : Name) : PiProc Name → PiProc Name
  | .zero => .zero
  | .input w x P =>
    let x' := if x = y then z else x
    if w = y then .input w x' P else .input w x' (piReplaceFree z y P)
  | .output x v => .output (if x = y then z else x) (if v = y then z else v)
  | .new w P => if w = y then .new w P else .new w (piReplaceFree z y P)
  | .par P Q => .par (piReplaceFree z y P) (piReplaceFree z y Q)
  | .rep P => .rep (piReplaceFree z y P)

/-- `piReplaceFree` on `0`. -/
@[simp] theorem piReplaceFree_zero (z y : Name) :
    piReplaceFree z y (.zero : PiProc Name) = .zero := by rfl
/-- `piReplaceFree` on `x!(v)`. -/
@[simp] theorem piReplaceFree_output (z y x v : Name) :
    piReplaceFree z y (.output x v) =
      .output (if x = y then z else x) (if v = y then z else v) := by rfl
/-- `piReplaceFree` on `P | Q`. -/
@[simp] theorem piReplaceFree_par (z y : Name) (P Q : PiProc Name) :
    piReplaceFree z y (.par P Q) = .par (piReplaceFree z y P) (piReplaceFree z y Q) := by rfl
/-- `piReplaceFree` on `*P`. -/
@[simp] theorem piReplaceFree_rep (z y : Name) (P : PiProc Name) :
    piReplaceFree z y (.rep P) = .rep (piReplaceFree z y P) := by rfl
/-- `piReplaceFree` on `(new w) P`. -/
theorem piReplaceFree_new (z y w : Name) (P : PiProc Name) :
    piReplaceFree z y (.new w P) =
      if w = y then .new w P else .new w (piReplaceFree z y P) := by rfl
/-- `piReplaceFree` on `for(w ← x) P`. -/
theorem piReplaceFree_input (z y w x : Name) (P : PiProc Name) :
    piReplaceFree z y (.input w x P) =
      let x' := if x = y then z else x
      if w = y then .input w x' P else .input w x' (piReplaceFree z y P) := by rfl

/-- `piReplaceFree` preserves `piProcSize`. -/
theorem piProcSize_replaceFree (z y : Name) (P : PiProc Name) :
    piProcSize (piReplaceFree z y P) = piProcSize P := by
  induction P with
  | zero => rfl
  | input w x P ih =>
    simp only [piReplaceFree]
    split_ifs <;> simp [piProcSize, ih]
  | output _ _ => rfl
  | new w P ih =>
    simp only [piReplaceFree]
    split_ifs <;> simp [piProcSize, ih]
  | par _ _ ih₁ ih₂ => simp [piReplaceFree, piProcSize, ih₁, ih₂]
  | rep _ ih => simp [piReplaceFree, piProcSize, ih]

/-- `piReplaceFree` preserves `piHasRep`. -/
theorem piHasRep_replaceFree (z y : Name) (P : PiProc Name) :
    piHasRep (piReplaceFree z y P) = piHasRep P := by
  induction P with
  | zero => rfl
  | input w x P ih => simp only [piReplaceFree]; split_ifs <;> simp [ih]
  | output _ _ => rfl
  | new w P ih => simp only [piReplaceFree]; split_ifs <;> simp [ih]
  | par _ _ ih₁ ih₂ => simp [piReplaceFree, ih₁, ih₂]
  | rep _ _ => rfl

/-- `piReplaceFree` preserves `piHasTopAtom`. -/
theorem piHasTopAtom_replaceFree (z y : Name) (P : PiProc Name) :
    piHasTopAtom (piReplaceFree z y P) = piHasTopAtom P := by
  induction P with
  | zero => rfl
  | input w x P _ => simp only [piReplaceFree]; split_ifs <;> rfl
  | output _ _ => rfl
  | new w P ih => simp only [piReplaceFree]; split_ifs <;> simp [piHasTopAtom, ih]
  | par _ _ ih₁ ih₂ => simp [piReplaceFree, piHasTopAtom, ih₁, ih₂]
  | rep _ _ => rfl

/-- Fresh-name renaming `piReplaceFree z y P` maps `(FN P).erase y` to `(FN P').erase z`. -/
theorem piFreeNames_replaceFree_fresh {z y : Name} {P : PiProc Name} (hz : z ∉ piAllNames P) :
    (piFreeNames (piReplaceFree z y P)).erase z = (piFreeNames P).erase y := by
  induction P with
  | zero => simp [piReplaceFree]
  | output x u =>
    simp only [piAllNames, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    simp only [piReplaceFree, piFreeNames]
    ext a
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    have hxz : x ≠ z := Ne.symm hz.1
    have huz : u ≠ z := Ne.symm hz.2
    by_cases hxy : x = y <;> by_cases huy : u = y
    · subst hxy; subst huy; simp
    · subst hxy; simp only [↓reduceIte]; grind
    · subst huy; simp only [↓reduceIte]; grind
    · simp only [hxy, huy, ↓reduceIte]; grind
  | par P Q ihP ihQ =>
    simp only [piAllNames, Finset.mem_union, not_or] at hz
    simp [piReplaceFree, Finset.erase_union_distrib, ihP hz.1, ihQ hz.2]
  | rep _ ih => exact ih hz
  | new w P ih =>
    simp only [piAllNames, Finset.mem_insert, not_or] at hz
    simp only [piReplaceFree]
    by_cases hwy : w = y
    · subst hwy
      simp only [↓reduceIte, piFreeNames]
      have hzP : z ∉ piFreeNames P := fun h ↦ hz.2 (piFreeNames_subset_allNames P h)
      ext a
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨_, haw, haP⟩; exact ⟨haw, haw, haP⟩
      · rintro ⟨haw, _, haP⟩; exact ⟨fun h ↦ hzP (h ▸ haP), haw, haP⟩
    · simp only [hwy, ↓reduceIte, piFreeNames]
      have hsub := ih hz.2
      ext a
      have := Finset.ext_iff.mp hsub a
      simp only [Finset.mem_erase] at this ⊢
      tauto
  | input w x P ih =>
    simp only [piAllNames, Finset.mem_insert, not_or] at hz
    simp only [piReplaceFree]
    have hxz : x ≠ z := Ne.symm hz.2.1
    by_cases hwy : w = y
    · subst hwy
      simp only [↓reduceIte, piFreeNames]
      have hzP : z ∉ piFreeNames P := fun h ↦ hz.2.2 (piFreeNames_subset_allNames P h)
      ext a
      simp only [Finset.mem_erase, Finset.mem_insert]
      by_cases hxw : x = w
      · subst hxw; simp only [↓reduceIte]
        constructor
        · rintro ⟨haz, rfl | ⟨haw, haP⟩⟩
          · exact (haz rfl).elim
          · exact ⟨haw, Or.inr ⟨haw, haP⟩⟩
        · rintro ⟨haw, rfl | ⟨_, haP⟩⟩
          · exact (haw rfl).elim
          · exact ⟨fun h ↦ hzP (h ▸ haP), Or.inr ⟨haw, haP⟩⟩
      · simp only [hxw, ↓reduceIte]
        constructor
        · rintro ⟨haz, rfl | ⟨haw, haP⟩⟩
          · exact ⟨hxw, Or.inl rfl⟩
          · exact ⟨haw, Or.inr ⟨haw, haP⟩⟩
        · rintro ⟨haw, rfl | ⟨_, haP⟩⟩
          · exact ⟨hxz, Or.inl rfl⟩
          · exact ⟨fun h ↦ hzP (h ▸ haP), Or.inr ⟨haw, haP⟩⟩
    · simp only [hwy, ↓reduceIte, piFreeNames]
      have hsub := ih hz.2.2
      ext a
      have ha := Finset.ext_iff.mp hsub a
      simp only [Finset.mem_erase, Finset.mem_insert] at ha ⊢
      by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte]; grind
      · simp only [hxy, ↓reduceIte]; grind

/-- Replacing a name `y ∉ FN(P)` leaves `P` unchanged. -/
theorem piReplaceFree_of_not_mem_freeNames (z y : Name) {P : PiProc Name}
    (hy : y ∉ piFreeNames P) : piReplaceFree z y P = P := by
  induction P with
  | zero => rfl
  | output u v =>
    simp only [piFreeNames_output, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    simp [piReplaceFree, Ne.symm hy.1, Ne.symm hy.2]
  | par R₁ R₂ ih₁ ih₂ =>
    simp only [piFreeNames_par, Finset.mem_union, not_or] at hy
    simp [piReplaceFree, ih₁ hy.1, ih₂ hy.2]
  | rep _ ihR => simp [piReplaceFree, ihR hy]
  | new u R₁ ihR =>
    simp only [piFreeNames_new, Finset.mem_erase, not_and] at hy
    by_cases huy : u = y
    · simp [piReplaceFree, huy]
    · simp [piReplaceFree, huy, ihR (hy (Ne.symm huy))]
  | input u v R₁ ihR =>
    simp only [piFreeNames_input, Finset.mem_insert, Finset.mem_erase, not_or] at hy
    by_cases huy : u = y
    · simp [piReplaceFree, Ne.symm hy.1, huy]
    · simp [piReplaceFree, Ne.symm hy.1, huy, ihR (fun h ↦ hy.2 ⟨Ne.symm huy, h⟩)]

/-- If `y ∈ FN(R)` and `z ∉ piAllNames R`, then `z ∈ FN(piReplaceFree z y R)`. -/
theorem piMem_freeNames_replaceFree {z y : Name} {R : PiProc Name}
    (hy : y ∈ piFreeNames R) (hz : z ∉ piAllNames R) :
    z ∈ piFreeNames (piReplaceFree z y R) := by
  induction R with
  | zero => simp at hy
  | output u v =>
    simp only [piFreeNames_output, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [piReplaceFree]
  | par R₁ R₂ ih₁ ih₂ =>
    simp only [piFreeNames_par, Finset.mem_union] at hy
    simp only [piAllNames, Finset.mem_union, not_or] at hz
    rcases hy with h₁ | h₂
    · simp [piReplaceFree, ih₁ h₁ hz.1]
    · simp [piReplaceFree, ih₂ h₂ hz.2]
  | rep _ ihR => exact ihR hy hz
  | new u R₁ ihR =>
    simp only [piFreeNames_new, Finset.mem_erase] at hy
    simp only [piAllNames, Finset.mem_insert, not_or] at hz
    simp [piReplaceFree, Ne.symm hy.1, hz.1, ihR hy.2 hz.2]
  | input u v R₁ ihR =>
    simp only [piFreeNames_input, Finset.mem_insert, Finset.mem_erase] at hy
    simp only [piAllNames, Finset.mem_insert, not_or] at hz
    rcases hy with rfl | ⟨hyu, hR⟩
    · by_cases huy : u = y <;> simp [piReplaceFree, huy]
    · simp [piReplaceFree, Ne.symm hyu, hz.1, ihR hR hz.2.2]

private theorem piFreeNames_replaceFree_subset (z y : Name) (P : PiProc Name) :
    piFreeNames (piReplaceFree z y P) ⊆ insert z ((piFreeNames P).erase y) := by
  induction P with
  | zero => simp [piReplaceFree]
  | output u v =>
    intro a ha
    simp only [piReplaceFree, piFreeNames_output, Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [piFreeNames_output, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    rcases ha with rfl | rfl
    · by_cases huy : u = y <;> simp [huy]
    · by_cases hvy : v = y <;> simp [hvy]
  | par P₁ P₂ ih₁ ih₂ =>
    intro a ha
    simp only [piReplaceFree, piFreeNames_par, Finset.mem_union] at ha
    rcases ha with h₁ | h₂
    · have := ih₁ h₁
      simp only [Finset.mem_insert, Finset.mem_erase] at this ⊢
      rcases this with rfl | ⟨hay, ha₁⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hay, Finset.mem_union_left _ ha₁⟩
    · have := ih₂ h₂
      simp only [Finset.mem_insert, Finset.mem_erase] at this ⊢
      rcases this with rfl | ⟨hay, ha₂⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hay, Finset.mem_union_right _ ha₂⟩
  | rep _ ih => exact ih
  | new u P₁ ih =>
    intro a ha
    simp only [piReplaceFree] at ha
    by_cases huy : u = y
    · subst huy
      simp only [↓reduceIte, piFreeNames_new, Finset.mem_erase] at ha
      simp only [piFreeNames_new, Finset.mem_insert, Finset.mem_erase]
      exact Or.inr ⟨ha.1, ha.1, ha.2⟩
    · simp only [huy, ↓reduceIte, piFreeNames_new, Finset.mem_erase] at ha
      simp only [piFreeNames_new, Finset.mem_insert, Finset.mem_erase]
      have := ih ha.2
      simp only [Finset.mem_insert, Finset.mem_erase] at this
      rcases this with rfl | ⟨hay, ha₁⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hay, ha.1, ha₁⟩
  | input u v P₁ ih =>
    intro a ha
    simp only [piReplaceFree] at ha
    by_cases huy : u = y
    · subst huy
      simp only [↓reduceIte, piFreeNames_input, Finset.mem_insert, Finset.mem_erase] at ha
      simp only [piFreeNames_input, Finset.mem_insert, Finset.mem_erase]
      rcases ha with rfl | ⟨hau, ha₁⟩
      · by_cases hvu : v = u <;> simp [hvu]
      · exact Or.inr ⟨hau, Or.inr ⟨hau, ha₁⟩⟩
    · simp only [huy, ↓reduceIte, piFreeNames_input, Finset.mem_insert, Finset.mem_erase] at ha
      simp only [piFreeNames_input, Finset.mem_insert, Finset.mem_erase]
      rcases ha with rfl | ⟨hau, ha₁⟩
      · by_cases hvy : v = y <;> simp [hvy]
      · have := ih ha₁
        simp only [Finset.mem_insert, Finset.mem_erase] at this
        rcases this with rfl | ⟨hay, ha'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hay, Or.inr ⟨hau, ha'⟩⟩

/-- Capture-avoiding substitution `P{v/y}` parameterized by a fresh-name generator `fresh`. -/
def piSubst (fresh : Finset Name → Name) (v y : Name) : PiProc Name → PiProc Name
  | .zero => .zero
  | .output x u => .output (if x = y then v else x) (if u = y then v else u)
  | .par P Q => .par (piSubst fresh v y P) (piSubst fresh v y Q)
  | .rep P => .rep (piSubst fresh v y P)
  | .input w x P =>
    let x' := if x = y then v else x
    if w = y ∨ y ∉ piFreeNames P then .input w x' P
    else if w = v then
      let w' := fresh (piAllNames P ∪ {v, y, w})
      .input w' x' (piSubst fresh v y (piReplaceFree w' w P))
    else
      .input w x' (piSubst fresh v y P)
  | .new w P =>
    if w = y ∨ y ∉ piFreeNames P then .new w P
    else if w = v then
      let w' := fresh (piAllNames P ∪ {v, y, w})
      .new w' (piSubst fresh v y (piReplaceFree w' w P))
    else
      .new w (piSubst fresh v y P)
termination_by P => piProcSize P
decreasing_by
  · simp [piProcSize]; omega
  · simp [piProcSize]; omega
  · simp [piProcSize]
  · simp [piProcSize, piProcSize_replaceFree]
  · simp [piProcSize]
  · simp [piProcSize, piProcSize_replaceFree]
  · simp [piProcSize]

/-- `piSubst` on `0`. -/
@[simp] theorem piSubst_zero (fresh : Finset Name → Name) (v y : Name) :
    piSubst fresh v y .zero = .zero := by simp [piSubst]

/-- `piSubst` on `x!(u)`. -/
@[simp] theorem piSubst_output (fresh : Finset Name → Name) (v y x u : Name) :
    piSubst fresh v y (.output x u) =
      .output (if x = y then v else x) (if u = y then v else u) := by
  simp [piSubst]

/-- `piSubst` on `P | Q`. -/
@[simp] theorem piSubst_par (fresh : Finset Name → Name) (v y : Name) (P Q : PiProc Name) :
    piSubst fresh v y (.par P Q) = .par (piSubst fresh v y P) (piSubst fresh v y Q) := by
  simp [piSubst]

/-- `piSubst` on `*P`. -/
@[simp] theorem piSubst_rep (fresh : Finset Name → Name) (v y : Name) (P : PiProc Name) :
    piSubst fresh v y (.rep P) = .rep (piSubst fresh v y P) := by
  rw [piSubst]

/-- `piSubst` on `for(w ← x) P`. -/
theorem piSubst_input (fresh : Finset Name → Name) (v y w x : Name) (P : PiProc Name) :
    piSubst fresh v y (.input w x P) =
      let x' := if x = y then v else x
      if w = y ∨ y ∉ piFreeNames P then .input w x' P
      else if w = v then
        let w' := fresh (piAllNames P ∪ {v, y, w})
        .input w' x' (piSubst fresh v y (piReplaceFree w' w P))
      else
        .input w x' (piSubst fresh v y P) := by
  rw [piSubst]

/-- `piSubst` on `(new w) P`. -/
theorem piSubst_new (fresh : Finset Name → Name) (v y w : Name) (P : PiProc Name) :
    piSubst fresh v y (.new w P) =
      if w = y ∨ y ∉ piFreeNames P then .new w P
      else if w = v then
        let w' := fresh (piAllNames P ∪ {v, y, w})
        .new w' (piSubst fresh v y (piReplaceFree w' w P))
      else
        .new w (piSubst fresh v y P) := by
  rw [piSubst]

/-- `piSubst` preserves `piHasRep`. -/
theorem piHasRep_subst (fresh : Finset Name → Name) (v y : Name) (P : PiProc Name) :
    piHasRep (piSubst fresh v y P) = piHasRep P := by
  induction hsz : piProcSize P using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    cases P with
    | zero => simp
    | output _ _ => simp
    | par P₁ P₂ =>
      simp only [piProcSize] at hsz
      simp [piSubst_par, ih _ (by omega) P₁ rfl, ih _ (by omega) P₂ rfl]
    | rep P₁ => rw [piSubst]; rfl
    | input w x P₁ =>
      simp only [piProcSize] at hsz
      rw [piSubst]
      by_cases h1 : w = y ∨ y ∉ piFreeNames P₁
      · simp only [h1, ↓reduceIte]; rfl
      · by_cases h2 : w = v
        · simp only [h1, ↓reduceIte]
          simp only [h2, ↓reduceIte, piHasRep_input]
          rw [ih _ (by rw [piProcSize_replaceFree]; omega) _ rfl, piHasRep_replaceFree]
        · simp only [h1, ↓reduceIte]
          simp only [h2, ↓reduceIte, piHasRep_input]
          exact ih _ (by omega) P₁ rfl
    | new w P₁ =>
      simp only [piProcSize] at hsz
      rw [piSubst]
      split_ifs
      · rfl
      · simp only [piHasRep_new]
        rw [ih _ (by rw [piProcSize_replaceFree]; omega) _ rfl, piHasRep_replaceFree]
      · simp only [piHasRep_new]
        exact ih _ (by omega) P₁ rfl

/-- `piSubst` preserves `piHasTopAtom`. -/
theorem piHasTopAtom_subst (fresh : Finset Name → Name) (v y : Name) (P : PiProc Name) :
    piHasTopAtom (piSubst fresh v y P) = piHasTopAtom P := by
  induction hsz : piProcSize P using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    cases P with
    | zero => simp [piHasTopAtom]
    | output _ _ => simp [piHasTopAtom]
    | par P₁ P₂ =>
      simp only [piProcSize] at hsz
      simp [piSubst_par, piHasTopAtom, ih _ (by omega) P₁ rfl, ih _ (by omega) P₂ rfl]
    | rep P₁ => rw [piSubst]; rfl
    | input w x P₁ => rw [piSubst]; split_ifs <;> rfl
    | new w P₁ =>
      simp only [piProcSize] at hsz
      rw [piSubst]
      split_ifs
      · rfl
      · simp only [piHasTopAtom]
        rw [ih _ (by rw [piProcSize_replaceFree]; omega) _ rfl, piHasTopAtom_replaceFree]
      · simp only [piHasTopAtom]
        exact ih _ (by omega) P₁ rfl

/-- Substituting for a name `y ∉ FN(P)` leaves `P` unchanged. -/
theorem piSubst_of_not_mem_freeNames (fresh : Finset Name → Name) (v y : Name)
    {P : PiProc Name} (hy : y ∉ piFreeNames P) : piSubst fresh v y P = P := by
  induction P with
  | zero => simp
  | output x u =>
    simp only [piFreeNames_output, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    simp [Ne.symm hy.1, Ne.symm hy.2]
  | par _ _ ih₁ ih₂ =>
    simp only [piFreeNames_par, Finset.mem_union, not_or] at hy
    simp [ih₁ hy.1, ih₂ hy.2]
  | rep P₁ ih =>
    simp only [piFreeNames_rep] at hy
    rw [piSubst, ih hy]
  | input w x P₁ _ =>
    simp only [piFreeNames_input, Finset.mem_insert, Finset.mem_erase, not_or] at hy
    have hxy : x ≠ y := Ne.symm hy.1
    have hbody : w = y ∨ y ∉ piFreeNames P₁ := by
      by_cases hwy : w = y
      · exact Or.inl hwy
      · exact Or.inr fun hP ↦ hy.2 ⟨Ne.symm hwy, hP⟩
    rw [piSubst]; simp [hxy, hbody]
  | new w P₁ _ =>
    simp only [piFreeNames_new, Finset.mem_erase, not_and] at hy
    have hbody : w = y ∨ y ∉ piFreeNames P₁ := by
      by_cases hwy : w = y
      · exact Or.inl hwy
      · exact Or.inr fun hP ↦ hy (Ne.symm hwy) hP
    rw [piSubst]; simp [hbody]

/-- Free names of `piSubst fresh v y P` are contained in `insert v ((FN P).erase y)`. -/
theorem piFreeNames_subst_subset (fresh : Finset Name → Name) (v y : Name) (P : PiProc Name) :
    piFreeNames (piSubst fresh v y P) ⊆ insert v ((piFreeNames P).erase y) := by
  induction hsz : piProcSize P using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    cases P with
    | zero => simp
    | output x u =>
      intro a ha
      simp only [piSubst_output, piFreeNames_output, Finset.mem_insert, Finset.mem_singleton] at ha
      simp only [piFreeNames_output, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      rcases ha with rfl | rfl
      · by_cases hxy : x = y <;> simp [hxy]
      · by_cases huy : u = y <;> simp [huy]
    | par P₁ P₂ =>
      simp only [piProcSize] at hsz
      intro a ha
      simp only [piSubst_par, piFreeNames_par, Finset.mem_union] at ha
      rcases ha with h₁ | h₂
      · have := ih _ (by omega) P₁ rfl h₁
        simp only [Finset.mem_insert, Finset.mem_erase] at this ⊢
        rcases this with rfl | ⟨hay, ha₁⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hay, Finset.mem_union_left _ ha₁⟩
      · have := ih _ (by omega) P₂ rfl h₂
        simp only [Finset.mem_insert, Finset.mem_erase] at this ⊢
        rcases this with rfl | ⟨hay, ha₂⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hay, Finset.mem_union_right _ ha₂⟩
    | rep P₁ =>
      simp only [piProcSize] at hsz
      rw [piSubst]
      exact ih _ (by omega) P₁ rfl
    | new w P₁ =>
      simp only [piProcSize] at hsz
      intro a ha
      rw [piSubst] at ha
      by_cases h1 : w = y ∨ y ∉ piFreeNames P₁
      · simp only [h1, ↓reduceIte, piFreeNames_new, Finset.mem_erase] at ha
        simp only [piFreeNames_new, Finset.mem_insert, Finset.mem_erase]
        rcases h1 with rfl | hyP
        · exact Or.inr ⟨ha.1, ha.1, ha.2⟩
        · exact Or.inr ⟨fun h ↦ hyP (h ▸ ha.2), ha.1, ha.2⟩
      · by_cases h2 : w = v
        · simp only [h1, ↓reduceIte] at ha
          simp only [h2, ↓reduceIte, piFreeNames_new, Finset.mem_erase] at ha
          simp only [piFreeNames_new, Finset.mem_insert, Finset.mem_erase]
          have hsub := ih _ (by rw [piProcSize_replaceFree]; omega) _ rfl ha.2
          simp only [Finset.mem_insert, Finset.mem_erase] at hsub
          rcases hsub with rfl | ⟨hay, hrep⟩
          · exact Or.inl rfl
          · have hrep' := piFreeNames_replaceFree_subset _ v P₁ hrep
            simp only [Finset.mem_insert, Finset.mem_erase] at hrep'
            rcases hrep' with haw' | ⟨haw, haP⟩
            · exact (ha.1 haw').elim
            · exact Or.inr ⟨hay, h2 ▸ haw, haP⟩
        · simp only [h1, ↓reduceIte] at ha
          simp only [h2, ↓reduceIte, piFreeNames_new, Finset.mem_erase] at ha
          simp only [piFreeNames_new, Finset.mem_insert, Finset.mem_erase]
          have hsub := ih _ (by omega) P₁ rfl ha.2
          simp only [Finset.mem_insert, Finset.mem_erase] at hsub
          rcases hsub with rfl | ⟨hay, haP⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hay, ha.1, haP⟩
    | input w x P₁ =>
      simp only [piProcSize] at hsz
      intro a ha
      rw [piSubst] at ha
      by_cases h1 : w = y ∨ y ∉ piFreeNames P₁
      · simp only [h1, ↓reduceIte, piFreeNames_input, Finset.mem_insert, Finset.mem_erase] at ha
        simp only [piFreeNames_input, Finset.mem_insert, Finset.mem_erase]
        rcases ha with rfl | ⟨haw, haP⟩
        · by_cases hxy : x = y <;> simp [hxy]
        · rcases h1 with rfl | hyP
          · exact Or.inr ⟨haw, Or.inr ⟨haw, haP⟩⟩
          · exact Or.inr ⟨fun h ↦ hyP (h ▸ haP), Or.inr ⟨haw, haP⟩⟩
      · by_cases h2 : w = v
        · simp only [h1, ↓reduceIte] at ha
          simp only [h2, ↓reduceIte, piFreeNames_input, Finset.mem_insert, Finset.mem_erase] at ha
          simp only [piFreeNames_input, Finset.mem_insert, Finset.mem_erase]
          rcases ha with rfl | ⟨haw', haS⟩
          · by_cases hxy : x = y <;> simp [hxy]
          · have hsub := ih _ (by rw [piProcSize_replaceFree]; omega) _ rfl haS
            simp only [Finset.mem_insert, Finset.mem_erase] at hsub
            rcases hsub with rfl | ⟨hay, hrep⟩
            · exact Or.inl rfl
            · have hrep' := piFreeNames_replaceFree_subset _ v P₁ hrep
              simp only [Finset.mem_insert, Finset.mem_erase] at hrep'
              rcases hrep' with hEq | ⟨haw, haP⟩
              · exact (haw' hEq).elim
              · exact Or.inr ⟨hay, Or.inr ⟨h2 ▸ haw, haP⟩⟩
        · simp only [h1, ↓reduceIte] at ha
          simp only [h2, ↓reduceIte, piFreeNames_input, Finset.mem_insert, Finset.mem_erase] at ha
          simp only [piFreeNames_input, Finset.mem_insert, Finset.mem_erase]
          rcases ha with rfl | ⟨haw, haS⟩
          · by_cases hxy : x = y <;> simp [hxy]
          · have hsub := ih _ (by omega) P₁ rfl haS
            simp only [Finset.mem_insert, Finset.mem_erase] at hsub
            rcases hsub with rfl | ⟨hay, haP⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hay, Or.inr ⟨haw, haP⟩⟩

/-- Structural congruence $\equiv$ on `PiProc Name` (with equality on `Name`) (Definition 10,
`main.tex:943-968`): least congruence closed under $\alpha$-renaming, abelian monoid laws for
`|` with `0`, all four scope laws, and the recursion law `*P ≡ P | *P`. -/
inductive PiStructCong : PiProc Name → PiProc Name → Prop where
  | refl (P : PiProc Name) : PiStructCong P P
  | symm {P Q : PiProc Name} : PiStructCong P Q → PiStructCong Q P
  | trans {P Q R : PiProc Name} : PiStructCong P Q → PiStructCong Q R → PiStructCong P R
  | par_comm (P Q : PiProc Name) : PiStructCong (.par P Q) (.par Q P)
  | par_assoc (P Q R : PiProc Name) : PiStructCong (.par (.par P Q) R) (.par P (.par Q R))
  | par_zero (P : PiProc Name) : PiStructCong (.par P .zero) P
  | scope_zero (x : Name) : PiStructCong (.new x .zero) .zero
  | scope_idem (x : Name) (P : PiProc Name) : PiStructCong (.new x (.new x P)) (.new x P)
  | scope_swap (x y : Name) (P : PiProc Name) :
      PiStructCong (.new x (.new y P)) (.new y (.new x P))
  | scope_extr {x : Name} {P Q : PiProc Name} (hx : x ∉ piFreeNames P) :
      PiStructCong (.par P (.new x Q)) (.new x (.par P Q))
  | rep_unfold (P : PiProc Name) : PiStructCong (.rep P) (.par P (.rep P))
  | alpha_input {y z x : Name} {P : PiProc Name} (hz : z ∉ piAllNames P) :
      PiStructCong (.input y x P) (.input z x (piReplaceFree z y P))
  | alpha_new {y z : Name} {P : PiProc Name} (hz : z ∉ piAllNames P) :
      PiStructCong (.new y P) (.new z (piReplaceFree z y P))
  | par_congr {P P' Q Q' : PiProc Name} :
      PiStructCong P P' → PiStructCong Q Q' → PiStructCong (.par P Q) (.par P' Q')
  | input_congr {y x : Name} {P P' : PiProc Name} :
      PiStructCong P P' → PiStructCong (.input y x P) (.input y x P')
  | new_congr {x : Name} {P P' : PiProc Name} :
      PiStructCong P P' → PiStructCong (.new x P) (.new x P')
  | rep_congr {P P' : PiProc Name} :
      PiStructCong P P' → PiStructCong (.rep P) (.rep P')

/-- Left identity `0 | P ≡ P` for $\pi$-calculus structural congruence. -/
theorem PiStructCong.zero_par (P : PiProc Name) : PiStructCong (.par .zero P) P :=
  .trans (.par_comm .zero P) (.par_zero P)

/-- Single-step operational semantics of the asynchronous $\pi$-calculus (`main.tex:970-980`). -/
inductive PiRed (fresh : Finset Name → Name) : PiProc Name → PiProc Name → Prop where
  /-- Communication rule `COMM`: `for(y ← x) P | x!(v) → P{v/y}`. -/
  | comm (y x v : Name) (P : PiProc Name) :
      PiRed fresh (.par (.input y x P) (.output x v)) (piSubst fresh v y P)
  /-- Parallel context rule `PAR`: `P → P' ⊢ P | Q → P' | Q`. -/
  | par {P P' Q : PiProc Name} : PiRed fresh P P' → PiRed fresh (.par P Q) (.par P' Q)
  /-- Restriction context rule `NEW`: `P → P' ⊢ (new x) P → (new x) P'`. -/
  | new {x : Name} {P P' : PiProc Name} :
      PiRed fresh P P' → PiRed fresh (.new x P) (.new x P')
  /-- Structural congruence rule `EQUIV`: `P ≡ P' ∧ P' → Q' ∧ Q' ≡ Q ⊢ P → Q`. -/
  | equiv {P P' Q' Q : PiProc Name} :
      PiStructCong P P' → PiRed fresh P' Q' → PiStructCong Q' Q → PiRed fresh P Q

/-- Observation relation `P ↓_N x` on the asynchronous $\pi$-calculus (Definition 5,
`main.tex:737-750`). -/
inductive PiBarb (N : Set Name) : PiProc Name → Name → Prop where
  | out {x v : Name} : x ∈ N → PiBarb N (.output x v) x
  | parL {P Q : PiProc Name} {x : Name} : PiBarb N P x → PiBarb N (.par P Q) x
  | parR {P Q : PiProc Name} {x : Name} : PiBarb N Q x → PiBarb N (.par P Q) x
  | new {a x : Name} {P : PiProc Name} : PiBarb N P x → x ≠ a → PiBarb N (.new a P) x
  | equiv {P Q : PiProc Name} {x : Name} : PiStructCong P Q → PiBarb N Q x → PiBarb N P x

/-- Barbed reduction system for the asynchronous $\pi$-calculus. -/
def piBarbedSystem (fresh : Finset Name → Name) : BarbedSystem (PiProc Name) Name where
  redSet := {p | PiRed fresh p.1 p.2}
  barbSet := {t | PiBarb t.1 t.2.1 t.2.2}

/-- Reduction relation of `piBarbedSystem`. -/
@[simp] theorem piBarbedSystem_red (fresh : Finset Name → Name) (P Q : PiProc Name) :
    (piBarbedSystem fresh).red P Q ↔ PiRed fresh P Q := by rfl

/-- Observation relation of `piBarbedSystem`. -/
@[simp] theorem piBarbedSystem_barb (fresh : Finset Name → Name) (N : Set Name)
    (P : PiProc Name) (x : Name) :
    (piBarbedSystem fresh).barb N P x ↔ PiBarb N P x := by rfl

/-- `N`-barbed bisimilarity on the asynchronous $\pi$-calculus (Definition 6,
`main.tex:765-775`). -/
def piWeakBarbedBisim (fresh : Finset Name → Name) (N : Set Name)
    (P Q : PiProc Name) : Prop :=
  (piBarbedSystem fresh).BarbedBisimilar N P Q

/-- Characterization of `piWeakBarbedBisim`. -/
theorem piWeakBarbedBisim_iff {fresh : Finset Name → Name} {N : Set Name} {P Q : PiProc Name} :
    piWeakBarbedBisim fresh N P Q ↔ (piBarbedSystem fresh).BarbedBisimilar N P Q := by rfl

/-- Structurally congruent $\pi$-calculus processes are `N`-barbed bisimilar. -/
theorem piWeakBarbedBisim_of_structCong (fresh : Finset Name → Name) (N : Set Name)
    {P Q : PiProc Name} (h : PiStructCong P Q) : piWeakBarbedBisim fresh N P Q :=
  (piBarbedSystem fresh).barbedBisimilar_of_equiv
    PiStructCong.refl
    (fun _ _ h ↦ h.symm)
    (fun _ _ _ hPQ hstep ↦ .equiv hPQ.symm hstep (.refl _))
    (fun _ _ _ hPQ hbarb ↦ .equiv hPQ.symm hbarb)
    h

/-- Full `PiStructCong` preserves `piFreeNames`. -/
theorem piStructCong_freeNames {P Q : PiProc Name} (h : PiStructCong P Q) :
    piFreeNames P = piFreeNames Q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | par_comm _ _ => exact Finset.union_comm _ _
  | par_assoc _ _ _ => exact Finset.union_assoc _ _ _
  | par_zero _ => exact Finset.union_empty _
  | scope_zero _ => simp
  | scope_idem _ _ => simp
  | scope_swap x y P =>
    ext a; simp only [piFreeNames_new, Finset.mem_erase]; tauto
  | @scope_extr x P Q hx =>
    ext a; simp only [piFreeNames_par, piFreeNames_new, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (haP | ⟨hax, haQ⟩)
      · exact ⟨fun h ↦ hx (h ▸ haP), Or.inl haP⟩
      · exact ⟨hax, Or.inr haQ⟩
    · rintro ⟨hax, haP | haQ⟩
      · exact Or.inl haP
      · exact Or.inr ⟨hax, haQ⟩
  | rep_unfold _ => simp
  | alpha_input hz => simp only [piFreeNames_input, piFreeNames_replaceFree_fresh hz]
  | alpha_new hz => simp only [piFreeNames_new, piFreeNames_replaceFree_fresh hz]
  | par_congr _ _ ih₁ ih₂ => simp only [piFreeNames_par, ih₁, ih₂]
  | input_congr _ ih => simp only [piFreeNames_input, ih]
  | new_congr _ ih => simp only [piFreeNames_new, ih]
  | rep_congr _ ih => exact ih

/-- Full `PiStructCong` preserves `piHasRep`. -/
theorem piStructCong_hasRep {P Q : PiProc Name} (h : PiStructCong P Q) :
    piHasRep P = piHasRep Q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | par_comm _ _ => simp [Bool.or_comm]
  | par_assoc _ _ _ => simp [Bool.or_assoc]
  | par_zero _ => simp
  | scope_zero _ => rfl
  | scope_idem _ _ => rfl
  | scope_swap _ _ _ => rfl
  | scope_extr _ => rfl
  | rep_unfold _ => simp
  | alpha_input _ => simp [piHasRep_replaceFree]
  | alpha_new _ => simp [piHasRep_replaceFree]
  | par_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | input_congr _ ih => simp [ih]
  | new_congr _ ih => simp [ih]
  | rep_congr _ _ => rfl

/-- Full `PiStructCong` preserves `piHasTopAtom`. -/
theorem piStructCong_hasTopAtom {P Q : PiProc Name} (h : PiStructCong P Q) :
    piHasTopAtom P = piHasTopAtom Q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | par_comm _ _ => simp [piHasTopAtom, Bool.or_comm]
  | par_assoc _ _ _ => simp [piHasTopAtom, Bool.or_assoc]
  | par_zero _ => simp [piHasTopAtom]
  | scope_zero _ => rfl
  | scope_idem _ _ => rfl
  | scope_swap _ _ _ => rfl
  | scope_extr _ => rfl
  | rep_unfold _ => simp [piHasTopAtom]
  | alpha_input _ => rfl
  | alpha_new _ => simp [piHasTopAtom, piHasTopAtom_replaceFree]
  | par_congr _ _ ih₁ ih₂ => simp [piHasTopAtom, ih₁, ih₂]
  | input_congr _ _ => rfl
  | new_congr _ ih => simp [piHasTopAtom, ih]
  | rep_congr _ _ => rfl

/-- `0` cannot reduce in the $\pi$-calculus. -/
theorem not_piRed_zero {fresh : Finset Name → Name} (Q : PiProc Name) :
    ¬ PiRed fresh .zero Q := by
  intro h
  have htop : ∀ {A B}, PiRed fresh A B → piHasTopAtom A = true := by
    intro A B hred
    induction hred with
    | comm _ _ _ _ => rfl
    | par _ ih => simp [piHasTopAtom, ih]
    | new _ ih => simp [piHasTopAtom, ih]
    | equiv h₁ _ _ ih => rw [piStructCong_hasTopAtom h₁, ih]
  have := htop h
  cases this

/-- `0` has no barbs in the $\pi$-calculus. -/
theorem not_piBarb_zero (N : Set Name) (x : Name) : ¬ PiBarb N .zero x := by
  intro h
  have htop : ∀ {A y}, PiBarb N A y → piHasTopAtom A = true := by
    intro A y hb
    induction hb with
    | out _ => rfl
    | parL _ ih => simp [piHasTopAtom, ih]
    | parR _ ih => simp [piHasTopAtom, ih]
    | new _ _ ih => simp [piHasTopAtom, ih]
    | equiv hcong _ ih => rw [piStructCong_hasTopAtom hcong, ih]
  have := htop h
  cases this

/-- No $\pi$-calculus process has an `∅`-barb. -/
theorem not_piBarb_empty (P : PiProc Name) (x : Name) : ¬ PiBarb ∅ P x := by
  intro h
  induction h with
  | out hx => exact Set.notMem_empty _ hx
  | parL _ ih => exact ih
  | parR _ ih => exact ih
  | new _ _ ih => exact ih
  | equiv _ _ ih => exact ih

/-! ### Visible-atom invariant for `rep`-free $\pi$-calculus processes -/

/-- Setoid of `PiProc Name` modulo `PiStructCong`. -/
def piStructCongSetoid : Setoid (PiProc Name) where
  r := PiStructCong
  iseqv := ⟨PiStructCong.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

end Names

/-- `PiProc Name` quotiented by `PiStructCong`. -/
abbrev PiProcQ (Name : Type u) [DecidableEq Name] : Type u :=
  Quotient (piStructCongSetoid (Name := Name))

/-- Visible top-level atoms of a `rep`-free $\pi$-process. -/
inductive PiAtomQ (Name : Type u) [DecidableEq Name] : Type u where
  | out (x v : Name) : PiAtomQ Name
  | inp (x : Name) (orig : PiProcQ Name) : PiAtomQ Name

section VisibleAtoms

variable {Name : Type u} [DecidableEq Name]

/-- Quotient projection for `PiProc Name`. -/
def toPiProcQ (P : PiProc Name) : PiProcQ Name :=
  Quotient.mk piStructCongSetoid P

/-- Structural congruence yields equality in `PiProcQ`. -/
theorem toPiProcQ_eq {P Q : PiProc Name} (h : PiStructCong P Q) :
    toPiProcQ P = toPiProcQ Q :=
  Quotient.sound (s := piStructCongSetoid) h

/-- Equality in `PiProcQ` implies `PiStructCong`. -/
theorem toPiProcQ_exact {P Q : PiProc Name} (h : toPiProcQ P = toPiProcQ Q) :
    PiStructCong P Q :=
  Quotient.exact (s := piStructCongSetoid) h

/-- Multiset of visible top-level atoms of a `rep`-free $\pi$-process relative to a set `B` of
enclosing `new`-bound names: atoms whose free names are disjoint from `B` appear as `some a`,
while atoms mentioning a bound name in `B` are masked as `none`. -/
def piVisibleAtoms (B : Finset Name) : PiProc Name → Multiset (Option (PiAtomQ Name))
  | .zero => 0
  | .output x v => if x ∈ B ∨ v ∈ B then {none} else {some (.out x v)}
  | .input y x P =>
    if Disjoint (piFreeNames (.input y x P)) B then
      {some (.inp x (toPiProcQ (.input y x P)))}
    else
      {none}
  | .new x P => piVisibleAtoms (insert x B) P
  | .par P Q => piVisibleAtoms B P + piVisibleAtoms B Q
  | .rep _ => 0

/-- `piVisibleAtoms` of `0`. -/
@[simp] theorem piVisibleAtoms_zero (B : Finset Name) :
    piVisibleAtoms B (.zero : PiProc Name) = 0 := by rfl

/-- `piVisibleAtoms` of `P | Q`. -/
@[simp] theorem piVisibleAtoms_par (B : Finset Name) (P Q : PiProc Name) :
    piVisibleAtoms B (.par P Q) = piVisibleAtoms B P + piVisibleAtoms B Q := by rfl

/-- `piVisibleAtoms` of `(new x) P`. -/
@[simp] theorem piVisibleAtoms_new (B : Finset Name) (x : Name) (P : PiProc Name) :
    piVisibleAtoms B (.new x P) = piVisibleAtoms (insert x B) P := by rfl

/-- `piVisibleAtoms` of `x!(v)`. -/
theorem piVisibleAtoms_output (B : Finset Name) (x v : Name) :
    piVisibleAtoms B (.output x v) = if x ∈ B ∨ v ∈ B then {none} else {some (.out x v)} := by
  rfl

/-- `piVisibleAtoms` of `for(y ← x) P`. -/
theorem piVisibleAtoms_input (B : Finset Name) (y x : Name) (P : PiProc Name) :
    piVisibleAtoms B (.input y x P) =
      if Disjoint (piFreeNames (.input y x P)) B then
        {some (.inp x (toPiProcQ (.input y x P)))}
      else
        {none} := by rfl

/-- `piVisibleAtoms` of `*P`. -/
@[simp] theorem piVisibleAtoms_rep (B : Finset Name) (P : PiProc Name) :
    piVisibleAtoms B (.rep P) = 0 := by rfl

/-- Inserting a name `x ∉ FN(P)` into `B` does not change `piVisibleAtoms B P`. -/
theorem piVisibleAtoms_insert_of_not_mem {B : Finset Name} {x : Name}
    {P : PiProc Name} (hx : x ∉ piFreeNames P) :
    piVisibleAtoms (insert x B) P = piVisibleAtoms B P := by
  induction P generalizing B with
  | zero => rfl
  | output a b =>
    simp only [piFreeNames_output, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp only [piVisibleAtoms, Finset.mem_insert]
    have hax : a ≠ x := Ne.symm hx.1
    have hbx : b ≠ x := Ne.symm hx.2
    simp [hax, hbx]
  | input y a P _ =>
    simp only [piVisibleAtoms]
    have hdisj : Disjoint (piFreeNames (.input y a P)) (insert x B) ↔
        Disjoint (piFreeNames (.input y a P)) B := by
      rw [Finset.disjoint_insert_right]
      exact and_iff_right hx
    simp only [hdisj]
  | new w P ih =>
    simp only [piFreeNames_new, Finset.mem_erase, not_and] at hx
    by_cases hxw : x = w
    · subst hxw
      simp only [piVisibleAtoms_new]
      congr 1; ext a; simp [Finset.mem_insert]
    · have hxP : x ∉ piFreeNames P := hx hxw
      simp only [piVisibleAtoms_new]
      have hswap : insert w (insert x B) = insert x (insert w B) := Finset.insert_comm w x B
      rw [hswap]
      exact ih hxP
  | par P Q ihP ihQ =>
    simp only [piFreeNames_par, Finset.mem_union, not_or] at hx
    simp only [piVisibleAtoms_par, ihP hx.1, ihQ hx.2]
  | rep _ => rfl

private theorem piVisibleAtoms_replaceFree_bound {B : Finset Name} {y z : Name}
    {P : PiProc Name} (hz : z ∉ piAllNames P) (hzB : z ∉ B) :
    piVisibleAtoms (insert z B) (piReplaceFree z y P) = piVisibleAtoms (insert y B) P := by
  induction P generalizing B with
  | zero => rfl
  | output a b =>
    simp only [piAllNames, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    simp only [piReplaceFree, piVisibleAtoms, Finset.mem_insert]
    have haz : a ≠ z := Ne.symm hz.1
    have hbz : b ≠ z := Ne.symm hz.2
    by_cases hay : a = y <;> by_cases hby : b = y <;> simp_all
  | input w a P _ =>
    simp only [piAllNames, Finset.mem_insert, not_or] at hz
    simp only [piVisibleAtoms]
    have hfn := piFreeNames_replaceFree_fresh (z := z) (y := y) (P := .input w a P)
      (by simp [piAllNames, hz.1, hz.2.1, hz.2.2])
    have hdisj : Disjoint (piFreeNames (piReplaceFree z y (.input w a P))) (insert z B) ↔
        Disjoint (piFreeNames (.input w a P)) (insert y B) := by
      rw [Finset.disjoint_insert_right, Finset.disjoint_insert_right]
      constructor
      · rintro ⟨hznot, hB⟩
        have hy_not : y ∉ piFreeNames (.input w a P) := by
          intro hyin
          exact hznot (piMem_freeNames_replaceFree hyin
            (by simp [piAllNames, hz.1, hz.2.1, hz.2.2]))
        refine ⟨hy_not, ?_⟩
        rw [Finset.disjoint_left] at hB ⊢
        intro u hu
        have hu_er : u ∈ (piFreeNames (.input w a P)).erase y :=
          Finset.mem_erase.2 ⟨fun h ↦ hy_not (h ▸ hu), hu⟩
        rw [← hfn] at hu_er
        exact hB (Finset.mem_erase.1 hu_er).2
      · rintro ⟨hynot, hB⟩
        have hrep_eq : piReplaceFree z y (.input w a P) = .input w a P :=
          piReplaceFree_of_not_mem_freeNames z y hynot
        rw [hrep_eq]
        refine ⟨fun hz' ↦ ?_, hB⟩
        have hall := piFreeNames_subset_allNames (.input w a P) hz'
        simp [piAllNames, hz.1, hz.2.1, hz.2.2] at hall
    by_cases h1 : Disjoint (piFreeNames (piReplaceFree z y (.input w a P))) (insert z B)
    · have h2 : Disjoint (piFreeNames (.input w a P)) (insert y B) := hdisj.1 h1
      have hynot : y ∉ piFreeNames (.input w a P) := (Finset.disjoint_insert_right.1 h2).1
      have hrep_eq := piReplaceFree_of_not_mem_freeNames z y hynot
      rw [hrep_eq] at h1 ⊢
      simp only [piVisibleAtoms, h1, h2, ↓reduceIte]
    · have h2 : ¬ Disjoint (piFreeNames (.input w a P)) (insert y B) :=
        fun h ↦ h1 (hdisj.2 h)
      simp only [h2, ↓reduceIte]
      by_cases hwy : w = y
      · have hrep' : piReplaceFree z y (.input w a P) =
            .input w (if a = y then z else a) P := by simp [piReplaceFree, hwy]
        rw [hrep'] at h1 ⊢
        simp only [piVisibleAtoms, h1, ↓reduceIte]
      · have hrep' : piReplaceFree z y (.input w a P) =
            .input w (if a = y then z else a) (piReplaceFree z y P) := by simp [piReplaceFree, hwy]
        rw [hrep'] at h1 ⊢
        simp only [piVisibleAtoms, h1, ↓reduceIte]
  | par P Q ihP ihQ =>
    simp only [piAllNames, Finset.mem_union, not_or] at hz
    simp only [piReplaceFree, piVisibleAtoms_par, ihP hz.1 hzB, ihQ hz.2 hzB]
  | rep _ => rfl
  | new w P ih =>
    simp only [piAllNames, Finset.mem_insert, not_or] at hz
    simp only [piReplaceFree]
    by_cases hwy : w = y
    · subst hwy
      simp only [↓reduceIte, piVisibleAtoms_new]
      have hzP : z ∉ piFreeNames P := fun h ↦ hz.2 (piFreeNames_subset_allNames P h)
      rw [Finset.insert_comm w z B, piVisibleAtoms_insert_of_not_mem hzP]
      congr 1; ext a; simp [Finset.mem_insert]
    · simp only [hwy, ↓reduceIte, piVisibleAtoms_new]
      have hzw : z ∉ insert w B := by simp [hz.1, hzB]
      rw [Finset.insert_comm w z B, Finset.insert_comm w y B]
      exact ih hz.2 hzw

/-- Fresh-name renaming of a `new`-bound variable preserves `piVisibleAtoms` for every `B`. -/
theorem piVisibleAtoms_replaceFree_bound_any {B : Finset Name} {y z : Name}
    {R : PiProc Name} (hz : z ∉ piAllNames R) :
    piVisibleAtoms (insert z B) (piReplaceFree z y R) = piVisibleAtoms (insert y B) R := by
  by_cases hzB : z ∉ B
  · exact piVisibleAtoms_replaceFree_bound hz hzB
  · push Not at hzB
    let B' := B.erase z
    have hzB' : z ∉ B' := Finset.notMem_erase z B
    have h1 : insert z B' = insert z B := by
      ext a; simp [B', Finset.mem_insert]
    rw [← h1, piVisibleAtoms_replaceFree_bound hz hzB']
    have hzR : z ∉ piFreeNames R := fun h ↦ hz (piFreeNames_subset_allNames R h)
    have h3 : insert y B = insert z (insert y B') := by
      ext a; simp only [B', Finset.mem_insert, Finset.mem_erase]
      by_cases haz : a = z
      · subst haz; simp [hzB]
      · tauto
    rw [h3, piVisibleAtoms_insert_of_not_mem hzR]

private theorem piVisibleAtoms_eq_empty_of_disjoint {B : Finset Name} {P : PiProc Name}
    (hd : Disjoint (piFreeNames P) B) : piVisibleAtoms B P = piVisibleAtoms ∅ P := by
  induction B using Finset.induction_on with
  | empty => rfl
  | @insert a S ha ih =>
    have haP : a ∉ piFreeNames P := (Finset.disjoint_insert_right.1 hd).1
    have hSP : Disjoint (piFreeNames P) S := (Finset.disjoint_insert_right.1 hd).2
    rw [piVisibleAtoms_insert_of_not_mem haP, ih hSP]

/-- Full `PiStructCong` preserves `piVisibleAtoms B` on `rep`-free processes for every `B`. -/
theorem piStructCong_visibleAtoms {P Q : PiProc Name} (h : PiStructCong P Q)
    (hrep : piHasRep P = false) :
    ∀ B : Finset Name, piVisibleAtoms B P = piVisibleAtoms B Q := by
  induction h with
  | refl _ => intro _; rfl
  | symm h' ih => intro B; exact (ih (by rwa [piStructCong_hasRep h']) B).symm
  | trans h₁ _ ih₁ ih₂ =>
    intro B; exact (ih₁ hrep B).trans (ih₂ (by rwa [← piStructCong_hasRep h₁]) B)
  | par_comm A B' => intro B; exact add_comm (piVisibleAtoms B A) (piVisibleAtoms B B')
  | par_assoc A B' C =>
    intro B; exact add_assoc (piVisibleAtoms B A) (piVisibleAtoms B B') (piVisibleAtoms B C)
  | par_zero A => intro B; exact add_zero (piVisibleAtoms B A)
  | scope_zero _ => intro _; rfl
  | scope_idem x A =>
    intro B; simp only [piVisibleAtoms_new, Finset.insert_idem]
  | scope_swap x y A =>
    intro B; simp only [piVisibleAtoms_new, Finset.insert_comm x y B]
  | @scope_extr x A C hx =>
    intro B
    simp only [piVisibleAtoms_par, piVisibleAtoms_new, piVisibleAtoms_insert_of_not_mem hx]
  | rep_unfold _ => simp at hrep
  | alpha_input hz =>
    intro B
    simp only [piVisibleAtoms, piFreeNames_input, piFreeNames_replaceFree_fresh hz,
      toPiProcQ_eq (.alpha_input hz)]
  | alpha_new hz =>
    intro B
    simp only [piVisibleAtoms_new]
    exact (piVisibleAtoms_replaceFree_bound_any hz).symm
  | par_congr _ _ ih₁ ih₂ =>
    intro B
    simp only [piHasRep_par, Bool.or_eq_false_iff] at hrep
    simp only [piVisibleAtoms_par, ih₁ hrep.1 B, ih₂ hrep.2 B]
  | input_congr hP _ =>
    intro B
    simp only [piVisibleAtoms, piFreeNames_input, piStructCong_freeNames hP,
      toPiProcQ_eq (.input_congr hP)]
  | new_congr _ ih =>
    intro B
    simp only [piHasRep_new] at hrep
    simp only [piVisibleAtoms_new, ih hrep (insert _ B)]
  | rep_congr _ _ => simp at hrep

/-- Every `rep`-free process with `none ∉ piVisibleAtoms B P` is structurally congruent to a
process whose free names are disjoint from `B` and whose visible atoms under `∅` equal
`piVisibleAtoms B P`. -/
theorem piStructCong_strip_new_of_no_none {B : Finset Name} {P : PiProc Name}
    (hrep : piHasRep P = false) (hno : none ∉ piVisibleAtoms B P) :
    ∃ S : PiProc Name,
      PiStructCong P S ∧ piHasRep S = false ∧ Disjoint (piFreeNames S) B ∧
      piVisibleAtoms ∅ S = piVisibleAtoms B P := by
  induction P generalizing B with
  | zero => exact ⟨.zero, .refl _, rfl, Finset.disjoint_empty_left _, rfl⟩
  | output x v =>
    simp only [piVisibleAtoms] at hno ⊢
    by_cases h : x ∈ B ∨ v ∈ B
    · simp only [h, ↓reduceIte] at hno; simp at hno
    · simp only [h, ↓reduceIte]
      refine ⟨.output x v, .refl _, rfl, ?_, by simp [piVisibleAtoms]⟩
      rw [Finset.disjoint_left]
      intro a ha
      simp only [piFreeNames_output, Finset.mem_insert, Finset.mem_singleton] at ha
      push Not at h
      rcases ha with rfl | rfl <;> [exact h.1; exact h.2]
  | input y x P _ =>
    simp only [piVisibleAtoms] at hno ⊢
    by_cases h : Disjoint (piFreeNames (.input y x P)) B
    · simp only [h, ↓reduceIte]
      exact ⟨.input y x P, .refl _, hrep, h, by simp [piVisibleAtoms]⟩
    · simp only [h, ↓reduceIte] at hno; simp at hno
  | par P Q ihP ihQ =>
    simp only [piHasRep_par, Bool.or_eq_false_iff] at hrep
    simp only [piVisibleAtoms_par, Multiset.mem_add, not_or] at hno
    rcases ihP hrep.1 hno.1 with ⟨S₁, hc₁, hr₁, hd₁, hv₁⟩
    rcases ihQ hrep.2 hno.2 with ⟨S₂, hc₂, hr₂, hd₂, hv₂⟩
    refine ⟨.par S₁ S₂, .par_congr hc₁ hc₂, by simp [hr₁, hr₂],
      by simp [hd₁, hd₂], by simp [hv₁, hv₂]⟩
  | new x P ih =>
    simp only [piHasRep_new] at hrep
    simp only [piVisibleAtoms_new] at hno ⊢
    rcases ih hrep hno with ⟨S, hc, hr, hd, hv⟩
    have hxS : x ∉ piFreeNames S := (Finset.disjoint_insert_right.1 hd).1
    have hdB : Disjoint (piFreeNames S) B := (Finset.disjoint_insert_right.1 hd).2
    have hstrip : PiStructCong (.new x S) S := by
      refine .trans (.new_congr (.symm (.par_zero S))) ?_
      refine .trans (.symm (.scope_extr hxS)) ?_
      refine .trans (.par_congr (.refl S) (.scope_zero x)) ?_
      exact .par_zero S
    exact ⟨S, .trans (.new_congr hc) hstrip, hr, hdB, hv⟩
  | rep _ => simp at hrep

/-- If `some (.out x v) ∈ piVisibleAtoms B P`, then `x, v ∉ B` and `x, v ∈ FN(P)`. -/
theorem piNotMem_of_mem_visibleAtoms_out {B : Finset Name} {x v : Name}
    {P : PiProc Name} (h : some (PiAtomQ.out x v) ∈ piVisibleAtoms B P) :
    x ∉ B ∧ v ∉ B ∧ x ∈ piFreeNames P ∧ v ∈ piFreeNames P := by
  induction P generalizing B with
  | zero => simp at h
  | output u w =>
    simp only [piVisibleAtoms] at h
    split_ifs at h with hB
    · simp at h
    · rw [Multiset.mem_singleton] at h
      injection h with h'; injection h' with hxu hvw
      subst hxu; subst hvw
      push Not at hB
      exact ⟨hB.1, hB.2, by simp, by simp⟩
  | input _ _ _ _ =>
    simp only [piVisibleAtoms] at h
    split_ifs at h <;> (rw [Multiset.mem_singleton] at h; cases h)
  | par P₁ P₂ ih₁ ih₂ =>
    simp only [piVisibleAtoms_par, Multiset.mem_add] at h
    rcases h with h₁ | h₂
    · rcases ih₁ h₁ with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, Finset.mem_union_left _ h3, Finset.mem_union_left _ h4⟩
    · rcases ih₂ h₂ with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, Finset.mem_union_right _ h3, Finset.mem_union_right _ h4⟩
  | new a P ih =>
    simp only [piVisibleAtoms_new] at h
    rcases ih h with ⟨hx, hv, hxf, hvf⟩
    simp only [Finset.mem_insert, not_or] at hx hv
    exact ⟨hx.2, hv.2, Finset.mem_erase.2 ⟨hx.1, hxf⟩, Finset.mem_erase.2 ⟨hv.1, hvf⟩⟩
  | rep _ => simp [piVisibleAtoms] at h

/-- Characterization of barbs on `rep`-free processes with no bound-channel atoms (`none ∉`). -/
theorem piBarb_iff_visibleAtoms {N : Set Name} {P : PiProc Name} {x : Name}
    (hrep : piHasRep P = false) (hno : none ∉ piVisibleAtoms ∅ P) :
    PiBarb N P x ↔ (∃ v, some (PiAtomQ.out x v) ∈ piVisibleAtoms ∅ P) ∧ x ∈ N := by
  constructor
  · intro h
    have hgen : ∀ {A : PiProc Name} {y : Name} {B : Finset Name}, PiBarb N A y →
        piHasRep A = false → none ∉ piVisibleAtoms B A → y ∉ B →
        (∃ v, some (PiAtomQ.out y v) ∈ piVisibleAtoms B A) ∧ y ∈ N := by
      intro A y B hA
      induction hA generalizing B with
      | @out y v hy =>
        intro _ hnoA hyB
        simp only [piVisibleAtoms] at hnoA ⊢
        by_cases h : y ∈ B ∨ v ∈ B
        · simp only [h, ↓reduceIte] at hnoA; simp at hnoA
        · simp only [h, ↓reduceIte]; exact ⟨⟨v, Multiset.mem_singleton_self _⟩, hy⟩
      | parL _ ih =>
        intro hrepA hnoA hyB
        simp only [piHasRep_par, Bool.or_eq_false_iff] at hrepA
        simp only [piVisibleAtoms_par, Multiset.mem_add, not_or] at hnoA
        rcases ih hrepA.1 hnoA.1 hyB with ⟨⟨v, hv⟩, hy⟩
        exact ⟨⟨v, by simp [hv]⟩, hy⟩
      | parR _ ih =>
        intro hrepA hnoA hyB
        simp only [piHasRep_par, Bool.or_eq_false_iff] at hrepA
        simp only [piVisibleAtoms_par, Multiset.mem_add, not_or] at hnoA
        rcases ih hrepA.2 hnoA.2 hyB with ⟨⟨v, hv⟩, hy⟩
        exact ⟨⟨v, by simp [hv]⟩, hy⟩
      | new _ hya ih =>
        intro hrepA hnoA hyB
        simp only [piHasRep_new] at hrepA
        simp only [piVisibleAtoms_new] at hnoA ⊢
        exact ih hrepA hnoA (by simp [hya, hyB])
      | @equiv P' Q' y hcong _ ih =>
        intro hrepA hnoA hyB
        have hrepQ : piHasRep Q' = false := by rwa [← piStructCong_hasRep hcong]
        rw [piStructCong_visibleAtoms hcong hrepA B] at hnoA ⊢
        exact ih hrepQ hnoA hyB
    exact hgen h hrep hno (Finset.notMem_empty x)
  · rintro ⟨⟨v, hv⟩, hxN⟩
    have hmem : ∀ {A : PiProc Name} {B : Finset Name},
        some (PiAtomQ.out x v) ∈ piVisibleAtoms B A → PiBarb N A x := by
      intro A B
      induction A generalizing B with
      | zero => intro h; simp at h
      | output a b =>
        intro h
        simp only [piVisibleAtoms] at h
        split_ifs at h with hB
        · simp at h
        · rw [Multiset.mem_singleton] at h
          injection h with h'
          injection h' with hxa _
          subst hxa
          exact .out hxN
      | input y a A _ =>
        intro h
        simp only [piVisibleAtoms] at h
        split_ifs at h <;> (rw [Multiset.mem_singleton] at h; cases h)
      | par A₁ A₂ ih₁ ih₂ =>
        intro h
        simp only [piVisibleAtoms_par, Multiset.mem_add] at h
        rcases h with h₁ | h₂
        · exact .parL (ih₁ h₁)
        · exact .parR (ih₂ h₂)
      | new a A ih =>
        intro h
        simp only [piVisibleAtoms_new] at h
        have hxB := (piNotMem_of_mem_visibleAtoms_out h).1
        have hxa : x ≠ a := fun hEq ↦ hxB (hEq ▸ Finset.mem_insert_self a B)
        exact .new (ih h) hxa
      | rep _ => intro h; simp [piVisibleAtoms] at h
    exact hmem hv

/-- Exact one-step reduction classification for `rep`-free processes with no bound-channel atoms:
every `PiRed fresh P Q` comes from a single `COMM` between a visible input and a visible output,
leaving the remaining visible atoms intact. -/
theorem piRed_of_no_none {fresh : Finset Name → Name} {B : Finset Name} {P Q : PiProc Name}
    (hrep : piHasRep P = false) (hno : none ∉ piVisibleAtoms B P) (hred : PiRed fresh P Q) :
    ∃ (y x v : Name) (body rest : PiProc Name),
      piHasRep body = false ∧ piHasRep rest = false ∧
      Disjoint (piFreeNames (.input y x body)) B ∧ x ∉ B ∧ v ∉ B ∧
      none ∉ piVisibleAtoms B rest ∧
      piVisibleAtoms B P =
        {some (.inp x (toPiProcQ (.input y x body))), some (.out x v)} + piVisibleAtoms B rest ∧
      PiStructCong Q (.par (piSubst fresh v y body) rest) := by
  induction hred generalizing B with
  | comm y x v body =>
    simp only [piHasRep_par, piHasRep_input, piHasRep_output, Bool.or_false] at hrep
    simp only [piVisibleAtoms_par, Multiset.mem_add, not_or] at hno
    have hdisj : Disjoint (piFreeNames (.input y x body)) B := by
      by_contra h
      have h1 : piVisibleAtoms B (.input y x body) = {none} := by
        simp only [piVisibleAtoms, h, ↓reduceIte]
      exact hno.1 (h1 ▸ Multiset.mem_singleton_self _)
    have hxv : ¬ (x ∈ B ∨ v ∈ B) := by
      intro h
      have h2 : piVisibleAtoms B (.output x v) = {none} := by
        simp only [piVisibleAtoms, h, ↓reduceIte]
      exact hno.2 (h2 ▸ Multiset.mem_singleton_self _)
    have h1 : piVisibleAtoms B (.input y x body) =
        {some (.inp x (toPiProcQ (.input y x body)))} := by
      simp only [piVisibleAtoms, hdisj, ↓reduceIte]
    have h2 : piVisibleAtoms B (.output x v) = {some (.out x v)} := by
      simp only [piVisibleAtoms, hxv, ↓reduceIte]
    push Not at hxv
    refine ⟨y, x, v, body, .zero, hrep, rfl, hdisj, hxv.1, hxv.2, by simp, ?_, .symm (.par_zero _)⟩
    simp [h1, h2]
  | @par P₁ P₁' P₂ _ ih =>
    simp only [piHasRep_par, Bool.or_eq_false_iff] at hrep
    simp only [piVisibleAtoms_par, Multiset.mem_add, not_or] at hno
    rcases ih hrep.1 hno.1 with ⟨y, x, v, body, rest, hrB, hrR, hdI, hxB, hvB, hnoR, hflat, hcong⟩
    refine ⟨y, x, v, body, .par rest P₂, hrB, by simp [hrR, hrep.2], hdI, hxB, hvB,
      by simp [hnoR, hno.2], ?_, ?_⟩
    · simp [hflat]
    · exact .trans (.par_congr hcong (.refl P₂)) (.par_assoc _ _ _)
  | @new a P₁ P₁' _ ih =>
    simp only [piHasRep_new] at hrep
    simp only [piVisibleAtoms_new] at hno ⊢
    rcases ih hrep hno with ⟨y, x, v, body, rest, hrB, hrR, hdI, hxB, hvB, hnoR, hflat, hcong⟩
    have haI : a ∉ piFreeNames (.input y x body) := (Finset.disjoint_insert_right.1 hdI).1
    have hdI' : Disjoint (piFreeNames (.input y x body)) B := (Finset.disjoint_insert_right.1 hdI).2
    simp only [Finset.mem_insert, not_or] at hxB hvB
    rcases piStructCong_strip_new_of_no_none hrR hnoR with ⟨S, hrestS, hrS, hdS, hvS⟩
    have haS : a ∉ piFreeNames S := (Finset.disjoint_insert_right.1 hdS).1
    have hdSB : Disjoint (piFreeNames S) B := (Finset.disjoint_insert_right.1 hdS).2
    have hvSB : piVisibleAtoms B S = piVisibleAtoms (insert a B) rest := by
      rw [piVisibleAtoms_eq_empty_of_disjoint hdSB, hvS]
    have haSubst : a ∉ piFreeNames (piSubst fresh v y body) := by
      intro hmem
      have hsub := piFreeNames_subst_subset fresh v y body hmem
      simp only [Finset.mem_insert, Finset.mem_erase] at hsub
      rcases hsub with hav | ⟨hay, hab⟩
      · exact hvB.1 hav.symm
      · exact haI (by simp [hay, hab])
    have haPar : a ∉ piFreeNames (.par (piSubst fresh v y body) S) := by
      simp [haSubst, haS]
    have hstrip : PiStructCong (.new a (.par (piSubst fresh v y body) S))
        (.par (piSubst fresh v y body) S) := by
      refine .trans (.new_congr (.symm (.par_zero _))) ?_
      refine .trans (.symm (.scope_extr haPar)) ?_
      refine .trans (.par_congr (.refl _) (.scope_zero a)) ?_
      exact .par_zero _
    refine ⟨y, x, v, body, S, hrB, hrS, hdI', hxB.2, hvB.2, by rw [hvSB]; exact hnoR, ?_, ?_⟩
    · rw [hflat, hvSB]
    · exact .trans (.new_congr (.trans hcong (.par_congr (.refl _) hrestS))) hstrip
  | @equiv P₁ P₁' Q₁' Q₁ h₁ _ h₂ ih =>
    have hrep' : piHasRep P₁' = false := by rwa [← piStructCong_hasRep h₁]
    have hno' := hno
    rw [piStructCong_visibleAtoms h₁ hrep B] at hno'
    rcases ih hrep' hno' with ⟨y, x, v, body, rest, hrB, hrR, hdI, hxB, hvB, hnoR, hflat, hcong⟩
    refine ⟨y, x, v, body, rest, hrB, hrR, hdI, hxB, hvB, hnoR, ?_, .trans (.symm h₂) hcong⟩
    rw [piStructCong_visibleAtoms h₁ hrep B, hflat]

end VisibleAtoms

end Papers.arxiv_1703_07054
