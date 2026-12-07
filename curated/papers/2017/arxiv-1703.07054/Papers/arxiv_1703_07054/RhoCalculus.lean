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
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.AddSub

/-!
# The Reflective Higher-Order ($\rho$) Calculus

This module formalizes Appendix Sections 4.1–4.2 of L. G. Meredith and M. Stay, *Name-free
combinators for concurrency* (`arXiv:1703.07054v2`, `main.tex:840-909`): the $\rho$-calculus
syntax, free and bound names, structural congruence $\equiv$, name equivalence $\equiv_N$ (with
quote-drop $@(*x) \equiv_N x$ and congruence under quotation), operational semantics (`COMM`,
`PAR`, `EQUIV`), observation relation, and $\mathcal{N}$-barbed bisimulation.

## Main definitions

- `RhoProc`, `RhoName`: mutually recursive $\rho$-calculus processes and quoted names
  (`main.tex:854-859`).
- `rhoFreeNames`, `rhoAllNames`, `rhoBoundNames`: free, occurring, and bound names
  (Definition 7, `main.tex:861-880`).
- `rhoFreshName`: computable fresh name outside any finite set of names.
- `rhoSubst`: capture-avoiding semantic substitution $P\{@Q/y\}$ (`main.tex:903-904`).
- `RhoStructCong`: structural congruence $\equiv$ (Definition 8, `main.tex:882-888`).
- `RhoNameEq`: name equivalence $\equiv_N$ (Definition 9, `main.tex:890-898`).
- `RhoRed`: single-step reduction (`main.tex:900-909`).
- `RhoBarb`, `rhoBarbedSystem`, `rhoWeakBarbedBisim`: observation relation and
  $\mathcal{N}$-barbed bisimilarity (`main.tex:737-775`).
- `rhoNameOfNat`: countably infinite family of concrete $\rho$-names separated by `rhoCanonSig`.

## Main results

- `rhoStructCong_freeNames`: structural congruence preserves free names.
- `rhoNameEq_canonSig`: name equivalence preserves the canonical top-level atom signature,
  yielding `rhoNameOfNat_not_nameEq` (pairwise non-equivalence of `rhoNameOfNat i`).
- `rhoRed_flatQ`: quotient-multiset inversion characterizing every single-step $\rho$-reduction.
-/

public section

namespace Papers.arxiv_1703_07054

mutual
/-- Processes of the $\rho$-calculus (`main.tex:854-859`). -/
inductive RhoProc : Type where
  /-- Inert process `0`. -/
  | zero : RhoProc
  /-- Input comprehension `for(y ← x) P`, binding `y` in `P`. -/
  | input (y x : RhoName) (P : RhoProc) : RhoProc
  /-- Output `x!(Q)` sending process `Q` on channel `x`. -/
  | output (x : RhoName) (Q : RhoProc) : RhoProc
  /-- Dereference / drop `*x`. -/
  | deref (x : RhoName) : RhoProc
  /-- Parallel composition `P | Q`. -/
  | par (P Q : RhoProc) : RhoProc
  deriving DecidableEq

/-- Names `@P` of the $\rho$-calculus (`main.tex:858`). -/
inductive RhoName : Type where
  /-- Quoted process `@P`. -/
  | quote (P : RhoProc) : RhoName
  deriving DecidableEq
end

/-- Extract the underlying process `P` from a quoted name `@P`. -/
def RhoName.unquote : RhoName → RhoProc
  | .quote P => P

/-- Unquoting `@P` gives `P`. -/
@[simp]
theorem RhoName.unquote_quote (P : RhoProc) : (RhoName.quote P).unquote = P := by
  rfl

/-- Quoting `x.unquote` recovers `x`. -/
@[simp]
theorem RhoName.quote_unquote (x : RhoName) : RhoName.quote x.unquote = x := by
  cases x; rfl

/-! ### Free names, depth, and fresh-name generation (`main.tex:861-880`) -/

/-- Free names `FN(P)` of a $\rho$-calculus process (Definition 7, `main.tex:861-875`). -/
def rhoFreeNames : RhoProc → Finset RhoName
  | .zero => ∅
  | .input y x P => insert x ((rhoFreeNames P).erase y)
  | .output x Q => insert x (rhoFreeNames Q)
  | .deref x => {x}
  | .par P Q => rhoFreeNames P ∪ rhoFreeNames Q

/-- Free names of `0`. -/
@[simp] theorem rhoFreeNames_zero : rhoFreeNames .zero = ∅ := by rfl
/-- Free names of `for(y ← x) P`. -/
@[simp] theorem rhoFreeNames_input (y x : RhoName) (P : RhoProc) :
    rhoFreeNames (.input y x P) = insert x ((rhoFreeNames P).erase y) := by rfl
/-- Free names of `x!(Q)`. -/
@[simp] theorem rhoFreeNames_output (x : RhoName) (Q : RhoProc) :
    rhoFreeNames (.output x Q) = insert x (rhoFreeNames Q) := by rfl
/-- Free names of `*x`. -/
@[simp] theorem rhoFreeNames_deref (x : RhoName) : rhoFreeNames (.deref x) = {x} := by rfl
/-- Free names of `P | Q`. -/
@[simp] theorem rhoFreeNames_par (P Q : RhoProc) :
    rhoFreeNames (.par P Q) = rhoFreeNames P ∪ rhoFreeNames Q := by rfl

/-- All names occurring (free or bound, at top process level) in a $\rho$-calculus process
(`main.tex:877-879`). -/
def rhoAllNames : RhoProc → Finset RhoName
  | .zero => ∅
  | .input y x P => insert y (insert x (rhoAllNames P))
  | .output x Q => insert x (rhoAllNames Q)
  | .deref x => {x}
  | .par P Q => rhoAllNames P ∪ rhoAllNames Q

/-- Bound names `BN(P)` of a $\rho$-calculus process (Definition 7, `main.tex:877-879`). -/
def rhoBoundNames (P : RhoProc) : Finset RhoName :=
  rhoAllNames P \ rhoFreeNames P

/-- Every free name of `P` belongs to `rhoAllNames P`. -/
theorem rhoFreeNames_subset_allNames : ∀ P : RhoProc, rhoFreeNames P ⊆ rhoAllNames P
  | .zero => Finset.Subset.refl _
  | .input y x P => by
    intro a ha
    simp only [rhoFreeNames, Finset.mem_insert, Finset.mem_erase] at ha
    simp only [rhoAllNames, Finset.mem_insert]
    rcases ha with rfl | ⟨_, haP⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (rhoFreeNames_subset_allNames P haP))
  | .output x Q => by
    intro a ha
    simp only [rhoFreeNames, Finset.mem_insert] at ha
    simp only [rhoAllNames, Finset.mem_insert]
    rcases ha with rfl | haQ
    · exact Or.inl rfl
    · exact Or.inr (rhoFreeNames_subset_allNames Q haQ)
  | .deref x => Finset.Subset.refl _
  | .par P Q => Finset.union_subset_union
      (rhoFreeNames_subset_allNames P) (rhoFreeNames_subset_allNames Q)

/-- Shallow process constructor size (not descending into quotes; preserved by name renaming). -/
def rhoProcSize : RhoProc → ℕ
  | .zero => 1
  | .input _ _ P => rhoProcSize P + 1
  | .output _ Q => rhoProcSize Q + 1
  | .deref _ => 1
  | .par P Q => rhoProcSize P + rhoProcSize Q + 1

mutual
/-- Structural quoting depth of a $\rho$-calculus process. -/
def rhoProcDepth : RhoProc → ℕ
  | .zero => 0
  | .input y x P => max (rhoNameDepth y) (max (rhoNameDepth x) (rhoProcDepth P))
  | .output x Q => max (rhoNameDepth x) (rhoProcDepth Q)
  | .deref x => rhoNameDepth x
  | .par P Q => max (rhoProcDepth P) (rhoProcDepth Q)

/-- Structural quoting depth of a $\rho$-calculus name (`depth(@P) = depth(P) + 1`). -/
def rhoNameDepth : RhoName → ℕ
  | .quote P => rhoProcDepth P + 1
end

/-- Quoting depth of `@P`. -/
@[simp]
theorem rhoNameDepth_quote (P : RhoProc) : rhoNameDepth (.quote P) = rhoProcDepth P + 1 := by
  rfl

/-- Quoting depth of `0`. -/
@[simp]
theorem rhoProcDepth_zero : rhoProcDepth .zero = 0 := by
  rfl

/-- Quoting depth of `x!(Q)`. -/
@[simp]
theorem rhoProcDepth_output (x : RhoName) (Q : RhoProc) :
    rhoProcDepth (.output x Q) = max (rhoNameDepth x) (rhoProcDepth Q) := by
  rfl

/-- Quoting depth of `for(y ← x) P`. -/
@[simp]
theorem rhoProcDepth_input (y x : RhoName) (P : RhoProc) :
    rhoProcDepth (.input y x P) =
      max (rhoNameDepth y) (max (rhoNameDepth x) (rhoProcDepth P)) := by
  rfl

/-- Quoting depth of `*x`. -/
@[simp]
theorem rhoProcDepth_deref (x : RhoName) : rhoProcDepth (.deref x) = rhoNameDepth x := by
  rfl

/-- Quoting depth of `P | Q`. -/
@[simp]
theorem rhoProcDepth_par (P Q : RhoProc) :
    rhoProcDepth (.par P Q) = max (rhoProcDepth P) (rhoProcDepth Q) := by
  rfl

/-- Construct a $\rho$-name of exact quoting depth `k + 1`. -/
def rhoNameOfDepth : ℕ → RhoName
  | 0 => .quote .zero
  | k + 1 => .quote (.output (rhoNameOfDepth k) .zero)

/-- `rhoNameOfDepth k` has quoting depth `k + 1`. -/
theorem rhoNameDepth_ofDepth (k : ℕ) : rhoNameDepth (rhoNameOfDepth k) = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [rhoNameOfDepth, ih]

/-- Computable fresh name guaranteed to lie outside a finite set `s : Finset RhoName`. -/
def rhoFreshName (s : Finset RhoName) : RhoName :=
  rhoNameOfDepth (s.sup rhoNameDepth)

/-- `rhoFreshName s` never belongs to `s`. -/
theorem rhoFreshName_not_mem (s : Finset RhoName) : rhoFreshName s ∉ s := by
  intro hmem
  have hle : rhoNameDepth (rhoFreshName s) ≤ s.sup rhoNameDepth :=
    Finset.le_sup (f := rhoNameDepth) hmem
  have heq : rhoNameDepth (rhoFreshName s) = s.sup rhoNameDepth + 1 :=
    rhoNameDepth_ofDepth (s.sup rhoNameDepth)
  omega

/-! ### Renaming and capture-avoiding semantic substitution (`main.tex:903-904`) -/

/-- Replace free occurrences of name `y` by name `z` in a $\rho$-process (capture-avoiding when
`z ∉ rhoAllNames P`). -/
def rhoReplaceFree (z y : RhoName) : RhoProc → RhoProc
  | .zero => .zero
  | .input w x P =>
    let x' := if x = y then z else x
    if w = y then .input w x' P else .input w x' (rhoReplaceFree z y P)
  | .output x Q => .output (if x = y then z else x) (rhoReplaceFree z y Q)
  | .deref x => .deref (if x = y then z else x)
  | .par P Q => .par (rhoReplaceFree z y P) (rhoReplaceFree z y Q)

/-- `rhoReplaceFree` preserves `rhoProcSize`. -/
theorem rhoProcSize_replaceFree (z y : RhoName) :
    ∀ P : RhoProc, rhoProcSize (rhoReplaceFree z y P) = rhoProcSize P
  | .zero => rfl
  | .input w x P => by
    simp only [rhoReplaceFree]
    split_ifs <;> simp [rhoProcSize, rhoProcSize_replaceFree z y P]
  | .output x Q => by simp [rhoReplaceFree, rhoProcSize, rhoProcSize_replaceFree z y Q]
  | .deref x => rfl
  | .par P Q => by
    simp [rhoReplaceFree, rhoProcSize, rhoProcSize_replaceFree z y P, rhoProcSize_replaceFree z y Q]

/-- Renaming a fresh `z ∉ rhoAllNames P` for `y` turns `rhoFreeNames P` into `(FN P).erase y` plus
`z` (if `y ∈ FN P`). -/
theorem rhoFreeNames_replaceFree_fresh {z y : RhoName} :
    ∀ {P : RhoProc}, z ∉ rhoAllNames P →
      (rhoFreeNames (rhoReplaceFree z y P)).erase z = (rhoFreeNames P).erase y
  | .zero, _ => by simp [rhoReplaceFree]
  | .deref x, hz => by
    simp only [rhoAllNames, Finset.mem_singleton] at hz
    simp only [rhoReplaceFree, rhoFreeNames]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hxz : z ≠ x := hz
      have hyx : y ≠ x := Ne.symm hxy
      simp [hxy, Finset.erase_eq_of_notMem, hxz, hyx]
  | .output x Q, hz => by
    simp only [rhoAllNames, Finset.mem_insert, not_or] at hz
    have ih := rhoFreeNames_replaceFree_fresh (z := z) (y := y) hz.2
    simp only [rhoReplaceFree, rhoFreeNames]
    ext a
    simp only [Finset.mem_erase, Finset.mem_insert]
    have ha_ih : (a ≠ z ∧ a ∈ rhoFreeNames (rhoReplaceFree z y Q)) ↔
        (a ≠ y ∧ a ∈ rhoFreeNames Q) := by
      have := Finset.ext_iff.mp ih a
      simpa [Finset.mem_erase] using this
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      constructor
      · rintro ⟨haz, h | hQ⟩
        · exact (haz h).elim
        · exact ⟨(ha_ih.1 ⟨haz, hQ⟩).1, Or.inr (ha_ih.1 ⟨haz, hQ⟩).2⟩
      · rintro ⟨hay, h | hQ⟩
        · exact (hay h).elim
        · exact ⟨(ha_ih.2 ⟨hay, hQ⟩).1, Or.inr (ha_ih.2 ⟨hay, hQ⟩).2⟩
    · have hxz : x ≠ z := fun h ↦ hz.1 h.symm
      simp only [hxy, ↓reduceIte]
      constructor
      · rintro ⟨haz, rfl | hQ⟩
        · exact ⟨hxy, Or.inl rfl⟩
        · exact ⟨(ha_ih.1 ⟨haz, hQ⟩).1, Or.inr (ha_ih.1 ⟨haz, hQ⟩).2⟩
      · rintro ⟨hay, rfl | hQ⟩
        · exact ⟨hxz, Or.inl rfl⟩
        · exact ⟨(ha_ih.2 ⟨hay, hQ⟩).1, Or.inr (ha_ih.2 ⟨hay, hQ⟩).2⟩
  | .par P Q, hz => by
    simp only [rhoAllNames, Finset.mem_union, not_or] at hz
    simp only [rhoReplaceFree, rhoFreeNames, Finset.erase_union_distrib,
      rhoFreeNames_replaceFree_fresh hz.1, rhoFreeNames_replaceFree_fresh hz.2]
  | .input w x P, hz => by
    simp only [rhoAllNames, Finset.mem_insert, not_or] at hz
    simp only [rhoReplaceFree]
    by_cases hwy : w = y
    · subst hwy
      simp only [↓reduceIte, rhoFreeNames]
      have hzP : z ∉ rhoFreeNames P := fun h ↦ hz.2.2 (rhoFreeNames_subset_allNames P h)
      ext a
      simp only [Finset.mem_erase, Finset.mem_insert]
      by_cases hxw : x = w
      · subst hxw
        simp only [↓reduceIte]
        constructor
        · rintro ⟨haz, rfl | ⟨haw, haP⟩⟩
          · exact (haz rfl).elim
          · exact ⟨haw, Or.inr ⟨haw, haP⟩⟩
        · rintro ⟨haw, rfl | ⟨_, haP⟩⟩
          · exact (haw rfl).elim
          · exact ⟨fun h ↦ hzP (h ▸ haP), Or.inr ⟨haw, haP⟩⟩
      · have hxz : x ≠ z := fun h ↦ hz.2.1 h.symm
        simp only [hxw, ↓reduceIte]
        constructor
        · rintro ⟨haz, rfl | ⟨haw, haP⟩⟩
          · exact ⟨hxw, Or.inl rfl⟩
          · exact ⟨haw, Or.inr ⟨haw, haP⟩⟩
        · rintro ⟨haw, rfl | ⟨_, haP⟩⟩
          · exact ⟨hxz, Or.inl rfl⟩
          · exact ⟨fun h ↦ hzP (h ▸ haP), Or.inr ⟨haw, haP⟩⟩
    · simp only [hwy, ↓reduceIte, rhoFreeNames]
      have ih := rhoFreeNames_replaceFree_fresh (z := z) (y := y) hz.2.2
      ext a
      simp only [Finset.mem_erase, Finset.mem_insert]
      have ha_ih : (a ≠ z ∧ a ∈ rhoFreeNames (rhoReplaceFree z y P)) ↔
          (a ≠ y ∧ a ∈ rhoFreeNames P) := by
        have := Finset.ext_iff.mp ih a
        simpa [Finset.mem_erase] using this
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        constructor
        · rintro ⟨haz, rfl | ⟨haw, haP⟩⟩
          · exact (haz rfl).elim
          · exact ⟨(ha_ih.1 ⟨haz, haP⟩).1, Or.inr ⟨haw, (ha_ih.1 ⟨haz, haP⟩).2⟩⟩
        · rintro ⟨hay, rfl | ⟨haw, haP⟩⟩
          · exact (hay rfl).elim
          · exact ⟨(ha_ih.2 ⟨hay, haP⟩).1, Or.inr ⟨haw, (ha_ih.2 ⟨hay, haP⟩).2⟩⟩
      · have hxz : x ≠ z := fun h ↦ hz.2.1 h.symm
        simp only [hxy, ↓reduceIte]
        constructor
        · rintro ⟨haz, rfl | ⟨haw, haP⟩⟩
          · exact ⟨hxy, Or.inl rfl⟩
          · exact ⟨(ha_ih.1 ⟨haz, haP⟩).1, Or.inr ⟨haw, (ha_ih.1 ⟨haz, haP⟩).2⟩⟩
        · rintro ⟨hay, rfl | ⟨haw, haP⟩⟩
          · exact ⟨hxz, Or.inl rfl⟩
          · exact ⟨(ha_ih.2 ⟨hay, haP⟩).1, Or.inr ⟨haw, (ha_ih.2 ⟨hay, haP⟩).2⟩⟩

/-- Capture-avoiding semantic substitution `P{@Q/y}` (`main.tex:903-904`): replaces free `*y` with
`Q` and free channel occurrences of `y` with `@Q`, renaming binders away from `FN(Q) ∪ {@Q}` when
needed. -/
def rhoSubst (Q : RhoProc) (y : RhoName) : RhoProc → RhoProc
  | .zero => .zero
  | .deref x => if x = y then Q else .deref x
  | .output x R => .output (if x = y then .quote Q else x) (rhoSubst Q y R)
  | .par P₁ P₂ => .par (rhoSubst Q y P₁) (rhoSubst Q y P₂)
  | .input z x R =>
    let x' := if x = y then .quote Q else x
    if z = y ∨ y ∉ rhoFreeNames R then .input z x' R
    else if z ∈ rhoFreeNames Q ∨ z = .quote Q then
      let z' := rhoFreshName (rhoAllNames R ∪ rhoFreeNames Q ∪ {y, z, .quote Q})
      .input z' x' (rhoSubst Q y (rhoReplaceFree z' z R))
    else
      .input z x' (rhoSubst Q y R)
termination_by P => rhoProcSize P
decreasing_by
  · simp [rhoProcSize]
  · simp [rhoProcSize]; omega
  · simp [rhoProcSize]; omega
  · simp [rhoProcSize, rhoProcSize_replaceFree]
  · simp [rhoProcSize]

/-- `rhoSubst` on `0`. -/
@[simp] theorem rhoSubst_zero (Q : RhoProc) (y : RhoName) : rhoSubst Q y .zero = .zero := by
  simp [rhoSubst]

/-- `rhoSubst` on `*x`. -/
@[simp] theorem rhoSubst_deref (Q : RhoProc) (y x : RhoName) :
    rhoSubst Q y (.deref x) = if x = y then Q else .deref x := by
  simp [rhoSubst]

/-- `rhoSubst` on `x!(R)`. -/
@[simp] theorem rhoSubst_output (Q : RhoProc) (y x : RhoName) (R : RhoProc) :
    rhoSubst Q y (.output x R) = .output (if x = y then .quote Q else x) (rhoSubst Q y R) := by
  simp [rhoSubst]

/-- `rhoSubst` on `P₁ | P₂`. -/
@[simp] theorem rhoSubst_par (Q : RhoProc) (y : RhoName) (P₁ P₂ : RhoProc) :
    rhoSubst Q y (.par P₁ P₂) = .par (rhoSubst Q y P₁) (rhoSubst Q y P₂) := by
  simp [rhoSubst]

/-- Substituting for a name `y ∉ FN(P)` leaves `P` unchanged. -/
theorem rhoSubst_of_not_mem_freeNames (Q : RhoProc) (y : RhoName) :
    ∀ {P : RhoProc}, y ∉ rhoFreeNames P → rhoSubst Q y P = P
  | .zero, _ => rhoSubst_zero Q y
  | .deref x, hy => by
    simp only [rhoFreeNames_deref, Finset.mem_singleton] at hy
    simp [rhoSubst_deref, Ne.symm hy]
  | .output x R, hy => by
    simp only [rhoFreeNames_output, Finset.mem_insert, not_or] at hy
    simp [rhoSubst_output, Ne.symm hy.1, rhoSubst_of_not_mem_freeNames Q y hy.2]
  | .par P₁ P₂, hy => by
    simp only [rhoFreeNames_par, Finset.mem_union, not_or] at hy
    rw [rhoSubst_par, rhoSubst_of_not_mem_freeNames Q y hy.1,
      rhoSubst_of_not_mem_freeNames Q y hy.2]
  | .input z x R, hy => by
    simp only [rhoFreeNames_input, Finset.mem_insert, Finset.mem_erase, not_or] at hy
    have hxy : x ≠ y := Ne.symm hy.1
    have hbody : z = y ∨ y ∉ rhoFreeNames R := by
      by_cases hzy : z = y
      · exact Or.inl hzy
      · exact Or.inr fun hR ↦ hy.2 ⟨Ne.symm hzy, hR⟩
    rw [rhoSubst]
    simp [hxy, hbody]

/-! ### Structural congruence $\equiv$ and name equivalence $\equiv_N$ (`main.tex:882-898`) -/

/-- Structural congruence $\equiv$ on $\rho$-calculus processes (Definition 8, `main.tex:882-888`):
the least congruence containing $\alpha$-equivalence and the commutative monoid laws for `|` with
`0`. -/
inductive RhoStructCong : RhoProc → RhoProc → Prop where
  | refl (P : RhoProc) : RhoStructCong P P
  | symm {P Q : RhoProc} : RhoStructCong P Q → RhoStructCong Q P
  | trans {P Q R : RhoProc} : RhoStructCong P Q → RhoStructCong Q R → RhoStructCong P R
  | par_comm (P Q : RhoProc) : RhoStructCong (.par P Q) (.par Q P)
  | par_assoc (P Q R : RhoProc) : RhoStructCong (.par (.par P Q) R) (.par P (.par Q R))
  | par_zero (P : RhoProc) : RhoStructCong (.par P .zero) P
  | par_congr {P P' Q Q' : RhoProc} :
      RhoStructCong P P' → RhoStructCong Q Q' → RhoStructCong (.par P Q) (.par P' Q')
  | input_congr {y x : RhoName} {P P' : RhoProc} :
      RhoStructCong P P' → RhoStructCong (.input y x P) (.input y x P')
  | output_congr {x : RhoName} {Q Q' : RhoProc} :
      RhoStructCong Q Q' → RhoStructCong (.output x Q) (.output x Q')
  | alpha {y z x : RhoName} {P : RhoProc} (hz : z ∉ rhoAllNames P) :
      RhoStructCong (.input y x P) (.input z x (rhoReplaceFree z y P))

/-- Left identity `0 | P ≡ P` for $\rho$-calculus structural congruence. -/
theorem RhoStructCong.zero_par (P : RhoProc) : RhoStructCong (.par .zero P) P :=
  .trans (.par_comm .zero P) (.par_zero P)

/-- Name equivalence $\equiv_N$ on $\rho$-calculus names (Definition 9, `main.tex:890-898`): least
equivalence satisfying quote-drop `@(*x) ≡_N x` and congruence under quotation
`P ≡ Q → @P ≡_N @Q`. -/
inductive RhoNameEq : RhoName → RhoName → Prop where
  | refl (x : RhoName) : RhoNameEq x x
  | symm {x y : RhoName} : RhoNameEq x y → RhoNameEq y x
  | trans {x y z : RhoName} : RhoNameEq x y → RhoNameEq y z → RhoNameEq x z
  | quote_drop (x : RhoName) : RhoNameEq (.quote (.deref x)) x
  | quote_congr {P Q : RhoProc} : RhoStructCong P Q → RhoNameEq (.quote P) (.quote Q)

/-- Structural congruence preserves free names in the $\rho$-calculus. -/
theorem rhoStructCong_freeNames {P Q : RhoProc} (h : RhoStructCong P Q) :
    rhoFreeNames P = rhoFreeNames Q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | par_comm _ _ => exact Finset.union_comm _ _
  | par_assoc _ _ _ => exact Finset.union_assoc _ _ _
  | par_zero _ => exact Finset.union_empty _
  | par_congr _ _ ih₁ ih₂ => simp only [rhoFreeNames_par, ih₁, ih₂]
  | input_congr _ ih => simp only [rhoFreeNames_input, ih]
  | output_congr _ ih => simp only [rhoFreeNames_output, ih]
  | alpha hz =>
    simp only [rhoFreeNames_input, rhoFreeNames_replaceFree_fresh hz]

/-! ### Canonical signature invariant and separated name family -/

/-- Top-level counts `(outputs, inputs, derefs)` of a $\rho$-calculus process. -/
def rhoTopAtoms : RhoProc → ℕ × ℕ × ℕ
  | .zero => (0, 0, 0)
  | .output _ _ => (1, 0, 0)
  | .input _ _ _ => (0, 1, 0)
  | .deref _ => (0, 0, 1)
  | .par P Q =>
    let a := rhoTopAtoms P
    let b := rhoTopAtoms Q
    (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Extract the unique top-level dereference name if `P` flattens (dropping `0`s) to a single
`*x`. -/
def rhoUniqueDeref : RhoProc → Option RhoName
  | .deref x => some x
  | .par P Q =>
    if rhoTopAtoms P = (0, 0, 0) then rhoUniqueDeref Q
    else if rhoTopAtoms Q = (0, 0, 0) then rhoUniqueDeref P
    else none
  | _ => none

private theorem rhoTopAtoms_par_eq_zero (A B : RhoProc) :
    rhoTopAtoms (.par A B) = (0, 0, 0) ↔
      rhoTopAtoms A = (0, 0, 0) ∧ rhoTopAtoms B = (0, 0, 0) := by
  simp only [rhoTopAtoms]
  rcases rhoTopAtoms A with ⟨a1, a2, a3⟩
  rcases rhoTopAtoms B with ⟨b1, b2, b3⟩
  simp only [Prod.mk.injEq]
  omega

private theorem rhoUniqueDeref_eq_none_of_topAtoms_zero :
    ∀ {R : RhoProc}, rhoTopAtoms R = (0, 0, 0) → rhoUniqueDeref R = none
  | .zero, _ => rfl
  | .input _ _ _, _ => rfl
  | .output _ _, _ => rfl
  | .deref _, h => by cases h
  | .par R₁ R₂, h => by
    have ⟨h1, h2⟩ := (rhoTopAtoms_par_eq_zero R₁ R₂).1 h
    simp [rhoUniqueDeref, h1, rhoUniqueDeref_eq_none_of_topAtoms_zero h2]

private theorem sizeOf_lt_of_rhoUniqueDeref_eq_some :
    ∀ {P : RhoProc} {x : RhoName}, rhoUniqueDeref P = some x → sizeOf x < sizeOf P
  | .zero, _, h => by simp [rhoUniqueDeref] at h
  | .input _ _ _, _, h => by simp [rhoUniqueDeref] at h
  | .output _ _, _, h => by simp [rhoUniqueDeref] at h
  | .deref x, y, h => by
    simp only [rhoUniqueDeref, Option.some.injEq] at h
    subst h
    simp +arith
  | .par P Q, x, h => by
    simp only [rhoUniqueDeref] at h
    split_ifs at h with hP hQ
    · have ih := sizeOf_lt_of_rhoUniqueDeref_eq_some h
      have : sizeOf Q < sizeOf (RhoProc.par P Q) := by simp +arith
      omega
    · have ih := sizeOf_lt_of_rhoUniqueDeref_eq_some h
      have : sizeOf P < sizeOf (RhoProc.par P Q) := by simp +arith
      omega

/-- Canonical top-level atom signature of a $\rho$-name, unwrapping `@(*x)` chains. -/
def rhoCanonSig : RhoName → ℕ × ℕ × ℕ
  | .quote P =>
    match _ : rhoUniqueDeref P with
    | some x => rhoCanonSig x
    | none => rhoTopAtoms P
termination_by x => sizeOf x
decreasing_by
  have hlt := sizeOf_lt_of_rhoUniqueDeref_eq_some ‹_›
  have : sizeOf P < sizeOf (RhoName.quote P) := by simp +arith
  omega

/-- Structural congruence preserves `rhoTopAtoms` and `rhoUniqueDeref`. -/
theorem rhoStructCong_topAtoms_and_uniqueDeref {P Q : RhoProc} (h : RhoStructCong P Q) :
    rhoTopAtoms P = rhoTopAtoms Q ∧ rhoUniqueDeref P = rhoUniqueDeref Q := by
  induction h with
  | refl _ => exact ⟨rfl, rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩
  | par_comm P Q =>
    constructor
    · simp only [rhoTopAtoms]
      exact Prod.ext (Nat.add_comm _ _) (Prod.ext (Nat.add_comm _ _) (Nat.add_comm _ _))
    · simp only [rhoUniqueDeref]
      by_cases hP : rhoTopAtoms P = (0, 0, 0) <;> by_cases hQ : rhoTopAtoms Q = (0, 0, 0)
      · simp [hP, hQ, rhoUniqueDeref_eq_none_of_topAtoms_zero hP,
          rhoUniqueDeref_eq_none_of_topAtoms_zero hQ]
      · simp [hP, hQ]
      · simp [hP, hQ]
      · simp [hP, hQ]
  | par_assoc P Q R =>
    constructor
    · simp only [rhoTopAtoms]
      exact Prod.ext (Nat.add_assoc _ _ _) (Prod.ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _))
    · simp only [rhoUniqueDeref]
      by_cases hP : rhoTopAtoms P = (0, 0, 0) <;>
      by_cases hQ : rhoTopAtoms Q = (0, 0, 0) <;>
      by_cases hR : rhoTopAtoms R = (0, 0, 0) <;>
      simp [rhoTopAtoms_par_eq_zero, hP, hQ, hR]
  | par_zero P =>
    constructor
    · simp [rhoTopAtoms]
    · simp only [rhoUniqueDeref, rhoTopAtoms, ↓reduceIte]
      split_ifs with hP
      · exact (rhoUniqueDeref_eq_none_of_topAtoms_zero hP).symm
      · rfl
  | par_congr _ _ ih₁ ih₂ =>
    constructor
    · simp only [rhoTopAtoms, ih₁.1, ih₂.1]
    · simp only [rhoUniqueDeref, ih₁.1, ih₂.1, ih₁.2, ih₂.2]
  | input_congr _ _ => exact ⟨rfl, rfl⟩
  | output_congr _ _ => exact ⟨rfl, rfl⟩
  | alpha _ => exact ⟨rfl, rfl⟩

/-- Name equivalence preserves `rhoCanonSig`. -/
theorem rhoNameEq_canonSig {x y : RhoName} (h : RhoNameEq x y) :
    rhoCanonSig x = rhoCanonSig y := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | quote_drop x =>
    rw [rhoCanonSig]
    simp [rhoUniqueDeref]
  | quote_congr hPQ =>
    rw [rhoCanonSig, rhoCanonSig]
    have ⟨hatoms, hderef⟩ := rhoStructCong_topAtoms_and_uniqueDeref hPQ
    rw [hderef, hatoms]

/-- Canonical top-level atom signature of `@(x!(Q))` is `(1, 0, 0)`. -/
theorem rhoCanonSig_quote_output (x : RhoName) (Q : RhoProc) :
    rhoCanonSig (.quote (.output x Q)) = (1, 0, 0) := by
  rw [rhoCanonSig]
  rfl

/-- Canonical top-level atom signature of `@(for(y ← x) P)` is `(0, 1, 0)`. -/
theorem rhoCanonSig_quote_input (y x : RhoName) (P : RhoProc) :
    rhoCanonSig (.quote (.input y x P)) = (0, 1, 0) := by
  rw [rhoCanonSig]
  rfl

/-- Process with `k` parallel copies of `(@0)!(0)`. -/
def rhoRepOut : ℕ → RhoProc
  | 0 => .zero
  | k + 1 => .par (.output (.quote .zero) .zero) (rhoRepOut k)

/-- Countably infinite concrete family of $\rho$-names `n_k := @(rhoRepOut k)`. -/
def rhoNameOfNat (k : ℕ) : RhoName :=
  .quote (rhoRepOut k)

/-- Unfolding equation for `rhoNameOfNat`. -/
theorem rhoNameOfNat_eq (k : ℕ) : rhoNameOfNat k = .quote (rhoRepOut k) := by rfl

/-- `rhoNameOfNat 0 = @0`. -/
theorem rhoNameOfNat_zero : rhoNameOfNat 0 = .quote .zero := by rfl

/-- `rhoTopAtoms (rhoRepOut k) = (k, 0, 0)`. -/
theorem rhoTopAtoms_repOut (k : ℕ) : rhoTopAtoms (rhoRepOut k) = (k, 0, 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rhoRepOut, rhoTopAtoms, ih]
    exact Prod.ext (Nat.add_comm 1 k) rfl

/-- `rhoUniqueDeref (rhoRepOut k) = none`. -/
theorem rhoUniqueDeref_repOut (k : ℕ) : rhoUniqueDeref (rhoRepOut k) = none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rhoRepOut, rhoUniqueDeref, rhoTopAtoms, rhoTopAtoms_repOut]
    split_ifs with h1 h2
    · cases h1
    · rfl
    · rfl

/-- `rhoCanonSig (rhoNameOfNat k) = (k, 0, 0)`. -/
theorem rhoCanonSig_nameOfNat (k : ℕ) : rhoCanonSig (rhoNameOfNat k) = (k, 0, 0) := by
  unfold rhoNameOfNat
  rw [rhoCanonSig]
  split
  · rename_i heq
    rw [rhoUniqueDeref_repOut] at heq
    cases heq
  · exact rhoTopAtoms_repOut k

/-- Distinct indices give non-name-equivalent $\rho$-names. -/
theorem rhoNameOfNat_not_nameEq {i j : ℕ} (hij : i ≠ j) :
    ¬ RhoNameEq (rhoNameOfNat i) (rhoNameOfNat j) := by
  intro h
  have hsig := rhoNameEq_canonSig h
  rw [rhoCanonSig_nameOfNat, rhoCanonSig_nameOfNat] at hsig
  injection hsig with heq _
  exact hij heq

/-- Distinct indices give distinct $\rho$-names. -/
theorem rhoNameOfNat_ne {i j : ℕ} (hij : i ≠ j) : rhoNameOfNat i ≠ rhoNameOfNat j :=
  fun h ↦ rhoNameOfNat_not_nameEq hij (h ▸ .refl _)

/-- Free names of `rhoRepOut k` are contained in `{@0}`. -/
theorem rhoFreeNames_repOut_subset (k : ℕ) :
    rhoFreeNames (rhoRepOut k) ⊆ {.quote .zero} := by
  induction k with
  | zero => simp [rhoRepOut]
  | succ k ih =>
    intro x hx
    simp only [rhoRepOut, rhoFreeNames_par, rhoFreeNames_output, rhoFreeNames_zero,
      Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
    rcases hx with rfl | hxk
    · simp
    · exact ih hxk

/-! ### Operational semantics, barbs, and quotient-multiset inversion (`main.tex:900-909`) -/

/-- Single-step reduction relation of the $\rho$-calculus (`main.tex:900-909`). -/
inductive RhoRed : RhoProc → RhoProc → Prop where
  /-- Communication rule `COMM`: `x₁ ≡_N x₂ ⊢ for(y ← x₁) P | x₂!(Q) → P{@Q/y}`. -/
  | comm {y x₁ x₂ : RhoName} {P Q : RhoProc} :
      RhoNameEq x₁ x₂ → RhoRed (.par (.input y x₁ P) (.output x₂ Q)) (rhoSubst Q y P)
  /-- Parallel context rule `PAR`: `P → P' ⊢ P | Q → P' | Q`. -/
  | par {P P' Q : RhoProc} : RhoRed P P' → RhoRed (.par P Q) (.par P' Q)
  /-- Structural congruence rule `EQUIV`: `P ≡ P' ∧ P' → Q' ∧ Q' ≡ Q ⊢ P → Q`. -/
  | equiv {P P' Q' Q : RhoProc} :
      RhoStructCong P P' → RhoRed P' Q' → RhoStructCong Q' Q → RhoRed P Q

/-- Observation relation `P ↓_N x` on the $\rho$-calculus (Definition 5, `main.tex:737-750`). -/
inductive RhoBarb (N : Set RhoName) : RhoProc → RhoName → Prop where
  | out {x y : RhoName} {Q : RhoProc} : y ∈ N → RhoNameEq x y → RhoBarb N (.output x Q) x
  | parL {P Q : RhoProc} {x : RhoName} : RhoBarb N P x → RhoBarb N (.par P Q) x
  | parR {P Q : RhoProc} {x : RhoName} : RhoBarb N Q x → RhoBarb N (.par P Q) x
  | equiv {P Q : RhoProc} {x : RhoName} : RhoStructCong P Q → RhoBarb N Q x → RhoBarb N P x

/-- Barbed reduction system for the $\rho$-calculus (Definition 5 & Definition 6). -/
public def rhoBarbedSystem : BarbedSystem RhoProc RhoName where
  redSet := {p | RhoRed p.1 p.2}
  barbSet := {t | RhoBarb t.1 t.2.1 t.2.2}

/-- Reduction relation of `rhoBarbedSystem`. -/
@[simp] theorem rhoBarbedSystem_red (P Q : RhoProc) :
    rhoBarbedSystem.red P Q ↔ RhoRed P Q := by rfl

/-- Observation relation of `rhoBarbedSystem`. -/
@[simp] theorem rhoBarbedSystem_barb (N : Set RhoName) (P : RhoProc) (x : RhoName) :
    rhoBarbedSystem.barb N P x ↔ RhoBarb N P x := by rfl

/-- `N`-barbed bisimilarity on the $\rho$-calculus (Definition 6, `main.tex:765-775`). -/
def rhoWeakBarbedBisim (N : Set RhoName) (P Q : RhoProc) : Prop :=
  rhoBarbedSystem.BarbedBisimilar N P Q

/-- Characterization of `rhoWeakBarbedBisim`. -/
theorem rhoWeakBarbedBisim_iff {N : Set RhoName} {P Q : RhoProc} :
    rhoWeakBarbedBisim N P Q ↔ rhoBarbedSystem.BarbedBisimilar N P Q := by rfl

/-- Structurally congruent $\rho$-calculus processes are `N`-barbed bisimilar. -/
theorem rhoWeakBarbedBisim_of_structCong (N : Set RhoName) {P Q : RhoProc}
    (h : RhoStructCong P Q) : rhoWeakBarbedBisim N P Q :=
  rhoBarbedSystem.barbedBisimilar_of_equiv
    RhoStructCong.refl
    (fun _ _ h ↦ h.symm)
    (fun _ _ _ hPQ hstep ↦ .equiv hPQ.symm hstep (.refl _))
    (fun _ _ _ hPQ hbarb ↦ .equiv hPQ.symm hbarb)
    h

/-- No $\rho$-calculus process has an `∅`-barb. -/
theorem not_rhoBarb_empty (P : RhoProc) (x : RhoName) : ¬ RhoBarb ∅ P x := by
  intro h
  induction h with
  | out hy _ => exact Set.notMem_empty _ hy
  | parL _ ih => exact ih
  | parR _ ih => exact ih
  | equiv _ _ ih => exact ih

/-- Setoid of $\rho$-calculus processes modulo structural congruence. -/
def rhoStructCongSetoid : Setoid RhoProc where
  r := RhoStructCong
  iseqv := ⟨RhoStructCong.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid of $\rho$-calculus names modulo name equivalence. -/
def rhoNameEqSetoid : Setoid RhoName where
  r := RhoNameEq
  iseqv := ⟨RhoNameEq.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- $\rho$-calculus processes quotiented by structural congruence. -/
abbrev RhoProcQ : Type := Quotient rhoStructCongSetoid

/-- $\rho$-calculus names quotiented by name equivalence. -/
abbrev RhoNameQ : Type := Quotient rhoNameEqSetoid

/-- Quotient projection for $\rho$-calculus processes. -/
def toRhoProcQ (P : RhoProc) : RhoProcQ := Quotient.mk rhoStructCongSetoid P

/-- Quotient projection for $\rho$-calculus names. -/
def toRhoNameQ (x : RhoName) : RhoNameQ := Quotient.mk rhoNameEqSetoid x

/-- Structural congruence yields equality in `RhoProcQ`. -/
theorem toRhoProcQ_eq {P Q : RhoProc} (h : RhoStructCong P Q) :
    toRhoProcQ P = toRhoProcQ Q :=
  Quotient.sound (s := rhoStructCongSetoid) h

/-- Name equivalence yields equality in `RhoNameQ`. -/
theorem toRhoNameQ_eq {x y : RhoName} (h : RhoNameEq x y) :
    toRhoNameQ x = toRhoNameQ y :=
  Quotient.sound (s := rhoNameEqSetoid) h

/-- Equality in `RhoProcQ` implies `RhoStructCong`. -/
theorem toRhoProcQ_exact {P Q : RhoProc} (h : toRhoProcQ P = toRhoProcQ Q) :
    RhoStructCong P Q :=
  Quotient.exact (s := rhoStructCongSetoid) h

/-- Equality in `RhoNameQ` implies `RhoNameEq`. -/
theorem toRhoNameQ_exact {x y : RhoName} (h : toRhoNameQ x = toRhoNameQ y) :
    RhoNameEq x y :=
  Quotient.exact (s := rhoNameEqSetoid) h

/-- Every quotient class `q : RhoProcQ` has a concrete representative `P : RhoProc`. -/
theorem toRhoProcQ_exists_rep (q : RhoProcQ) : ∃ P : RhoProc, toRhoProcQ P = q :=
  Quotient.exists_rep q

/-- Choosing a representative of `r : RhoNameQ` projects back to `r`. -/
theorem toRhoNameQ_out (r : RhoNameQ) : toRhoNameQ r.out = r :=
  Quotient.out_eq r

/-- Canonical top-level atom signature lifted to `RhoNameQ`. -/
def rhoNameQCanonSig : RhoNameQ → ℕ × ℕ × ℕ :=
  Quotient.lift rhoCanonSig (fun _ _ h ↦ rhoNameEq_canonSig h)

/-- `rhoNameQCanonSig` on `toRhoNameQ x`. -/
@[simp] theorem rhoNameQCanonSig_toRhoNameQ (x : RhoName) :
    rhoNameQCanonSig (toRhoNameQ x) = rhoCanonSig x := by rfl

/-- Top-level atoms of a $\rho$-calculus process modulo structural congruence. -/
inductive RhoAtomQ : Type where
  | input (x : RhoName) (body : RhoProcQ) : RhoAtomQ
  | output (x : RhoName) (payload : RhoProcQ) : RhoAtomQ
  | deref (x : RhoName) : RhoAtomQ

/-- Flatten a $\rho$-calculus process into its multiset of top-level atoms modulo `≡`. -/
def rhoFlatQ : RhoProc → Multiset RhoAtomQ
  | .zero => 0
  | .input y x P => {.input x (toRhoProcQ (.input y x P))}
  | .output x Q => {.output x (toRhoProcQ Q)}
  | .deref x => {.deref x}
  | .par P Q => rhoFlatQ P + rhoFlatQ Q

/-- `rhoFlatQ` of `0`. -/
@[simp] theorem rhoFlatQ_zero : rhoFlatQ .zero = 0 := by rfl
/-- `rhoFlatQ` of `for(y ← x) P`. -/
@[simp] theorem rhoFlatQ_input (y x : RhoName) (P : RhoProc) :
    rhoFlatQ (.input y x P) = {.input x (toRhoProcQ (.input y x P))} := by rfl
/-- `rhoFlatQ` of `x!(Q)`. -/
@[simp] theorem rhoFlatQ_output (x : RhoName) (Q : RhoProc) :
    rhoFlatQ (.output x Q) = {.output x (toRhoProcQ Q)} := by rfl
/-- `rhoFlatQ` of `*x`. -/
@[simp] theorem rhoFlatQ_deref (x : RhoName) : rhoFlatQ (.deref x) = {.deref x} := by rfl
/-- `rhoFlatQ` of `P | Q`. -/
@[simp] theorem rhoFlatQ_par (P Q : RhoProc) : rhoFlatQ (.par P Q) = rhoFlatQ P + rhoFlatQ Q := by
  rfl

/-- Structural congruence preserves `rhoFlatQ`. -/
theorem rhoStructCong_flatQ {P Q : RhoProc} (h : RhoStructCong P Q) :
    rhoFlatQ P = rhoFlatQ Q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | par_comm P Q => exact add_comm (rhoFlatQ P) (rhoFlatQ Q)
  | par_assoc P Q R => exact add_assoc (rhoFlatQ P) (rhoFlatQ Q) (rhoFlatQ R)
  | par_zero P => exact add_zero (rhoFlatQ P)
  | par_congr _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂
  | input_congr hP _ => simp only [rhoFlatQ_input, toRhoProcQ_eq (.input_congr hP)]
  | output_congr hQ _ => simp only [rhoFlatQ_output, toRhoProcQ_eq hQ]
  | alpha hz => simp only [rhoFlatQ_input, toRhoProcQ_eq (.alpha hz)]

/-- If `P ↓_N x`, then `rhoFlatQ P` contains an `.output x _` atom and some `y ∈ N` satisfies
`x ≡_N y`. -/
theorem rhoBarb_flatQ {N : Set RhoName} {P : RhoProc} {x : RhoName} (h : RhoBarb N P x) :
    (∃ Q, RhoAtomQ.output x Q ∈ rhoFlatQ P) ∧ (∃ y ∈ N, RhoNameEq x y) := by
  induction h with
  | @out x y Q hy hxy => exact ⟨⟨toRhoProcQ Q, by simp⟩, ⟨y, hy, hxy⟩⟩
  | parL _ ih =>
    rcases ih with ⟨⟨Q, hQ⟩, hN⟩
    exact ⟨⟨Q, by simp [hQ]⟩, hN⟩
  | parR _ ih =>
    rcases ih with ⟨⟨Q, hQ⟩, hN⟩
    exact ⟨⟨Q, by simp [hQ]⟩, hN⟩
  | equiv hcong _ ih =>
    rw [rhoStructCong_flatQ hcong]
    exact ih

/-- Every single-step $\rho$-calculus reduction consumes one top-level input atom and one top-level
output atom on name-equivalent channels and replaces them with
`rhoFlatQ (rhoSubst payload y body)`. -/
theorem rhoRed_flatQ {P Q : RhoProc} (h : RhoRed P Q) :
    ∃ (y x₁ x₂ : RhoName) (body payload : RhoProc) (R : Multiset RhoAtomQ),
      RhoNameEq x₁ x₂ ∧
      rhoFlatQ P = {.input x₁ (toRhoProcQ (.input y x₁ body)),
                    .output x₂ (toRhoProcQ payload)} + R ∧
      rhoFlatQ Q = rhoFlatQ (rhoSubst payload y body) + R := by
  induction h with
  | @comm y x₁ x₂ body payload hx =>
    refine ⟨y, x₁, x₂, body, payload, 0, hx, ?_, ?_⟩ <;> simp
  | @par P₁ P₁' Q₁ _ ih =>
    rcases ih with ⟨y, x₁, x₂, body, payload, R, hx, h₁, h₂⟩
    refine ⟨y, x₁, x₂, body, payload, R + rhoFlatQ Q₁, hx, ?_, ?_⟩
    · simp [h₁]
    · simp [h₂, add_assoc]
  | equiv h₁ _ h₂ ih =>
    rw [rhoStructCong_flatQ h₁, ← rhoStructCong_flatQ h₂]
    exact ih

/-- Any $\rho$-process with no `.input` atom in `rhoFlatQ` has no reductions. -/
theorem not_rhoRed_of_no_input {P Q : RhoProc}
    (hno : ∀ x body, RhoAtomQ.input x body ∉ rhoFlatQ P) : ¬ RhoRed P Q := by
  intro h
  rcases rhoRed_flatQ h with ⟨y, x₁, _, body, _, _, _, h₁, _⟩
  exact hno x₁ (toRhoProcQ (.input y x₁ body)) (by rw [h₁]; simp)

/-- Replacing a name `y ∉ FN(P)` leaves `P` unchanged. -/
theorem rhoReplaceFree_of_not_mem_freeNames (z y : RhoName) :
    ∀ {P : RhoProc}, y ∉ rhoFreeNames P → rhoReplaceFree z y P = P
  | .zero, _ => rfl
  | .deref x, hy => by
    simp only [rhoFreeNames_deref, Finset.mem_singleton] at hy
    simp [rhoReplaceFree, Ne.symm hy]
  | .output x R, hy => by
    simp only [rhoFreeNames_output, Finset.mem_insert, not_or] at hy
    simp [rhoReplaceFree, Ne.symm hy.1, rhoReplaceFree_of_not_mem_freeNames z y hy.2]
  | .par P₁ P₂, hy => by
    simp only [rhoFreeNames_par, Finset.mem_union, not_or] at hy
    simp [rhoReplaceFree, rhoReplaceFree_of_not_mem_freeNames z y hy.1,
      rhoReplaceFree_of_not_mem_freeNames z y hy.2]
  | .input w x R, hy => by
    simp only [rhoFreeNames_input, Finset.mem_insert, Finset.mem_erase, not_or] at hy
    simp only [rhoReplaceFree, Ne.symm hy.1, ↓reduceIte]
    by_cases hwy : w = y
    · simp [hwy]
    · have hyR : y ∉ rhoFreeNames R := fun hR ↦ hy.2 ⟨Ne.symm hwy, hR⟩
      simp [hwy, rhoReplaceFree_of_not_mem_freeNames z y hyR]

private theorem rhoMem_freeNames_replaceFree {y₀ z₀ : RhoName} :
    ∀ {R : RhoProc}, y₀ ∈ rhoFreeNames R → z₀ ∉ rhoAllNames R →
      z₀ ∈ rhoFreeNames (rhoReplaceFree z₀ y₀ R)
  | .zero, h, _ => by simp at h
  | .deref u, hu, _ => by
    simp only [rhoFreeNames_deref, Finset.mem_singleton] at hu
    subst hu
    simp [rhoReplaceFree]
  | .output u Q, hu, hzu => by
    simp only [rhoFreeNames_output, Finset.mem_insert] at hu
    simp only [rhoAllNames, Finset.mem_insert, not_or] at hzu
    rcases hu with rfl | hQ
    · simp [rhoReplaceFree]
    · simp [rhoReplaceFree, rhoMem_freeNames_replaceFree hQ hzu.2]
  | .par R₁ R₂, hu, hzu => by
    simp only [rhoFreeNames_par, Finset.mem_union] at hu
    simp only [rhoAllNames, Finset.mem_union, not_or] at hzu
    rcases hu with h₁ | h₂
    · simp [rhoReplaceFree, rhoMem_freeNames_replaceFree h₁ hzu.1]
    · simp [rhoReplaceFree, rhoMem_freeNames_replaceFree h₂ hzu.2]
  | .input w u Q, hu, hzu => by
    simp only [rhoFreeNames_input, Finset.mem_insert, Finset.mem_erase] at hu
    simp only [rhoAllNames, Finset.mem_insert, not_or] at hzu
    rcases hu with rfl | ⟨hyw, hQ⟩
    · by_cases hwy : w = y₀ <;> simp [rhoReplaceFree, hwy]
    · have hwy : w ≠ y₀ := Ne.symm hyw
      have hzw : z₀ ≠ w := fun h ↦ hzu.1 h
      simp [rhoReplaceFree, hwy, hzw, rhoMem_freeNames_replaceFree hQ hzu.2.2]

private theorem rhoFlatQ_subst_of_zero (payload : RhoProc) (y : RhoName) :
    ∀ {B : RhoProc}, rhoFlatQ B = 0 → rhoFlatQ (rhoSubst payload y B) = 0
  | .zero, _ => by simp
  | .input _ _ _, h => by simp at h
  | .output _ _, h => by simp at h
  | .deref _, h => by simp at h
  | .par B₁ B₂, h => by
    simp only [rhoFlatQ_par] at h
    have hc := congrArg Multiset.card h
    simp only [Multiset.card_add, Multiset.card_zero, Nat.add_eq_zero_iff] at hc
    have h1 : rhoFlatQ B₁ = 0 := Multiset.card_eq_zero.mp hc.1
    have h2 : rhoFlatQ B₂ = 0 := Multiset.card_eq_zero.mp hc.2
    simp [rhoSubst_par, rhoFlatQ_subst_of_zero payload y h1, rhoFlatQ_subst_of_zero payload y h2]

private theorem rhoFlatQ_replaceFree_of_zero (w z : RhoName) :
    ∀ {B : RhoProc}, rhoFlatQ B = 0 → rhoFlatQ (rhoReplaceFree w z B) = 0
  | .zero, _ => rfl
  | .input _ _ _, h => by simp at h
  | .output _ _, h => by simp at h
  | .deref _, h => by simp at h
  | .par B₁ B₂, h => by
    simp only [rhoFlatQ_par] at h
    have hc := congrArg Multiset.card h
    simp only [Multiset.card_add, Multiset.card_zero, Nat.add_eq_zero_iff] at hc
    have h1 : rhoFlatQ B₁ = 0 := Multiset.card_eq_zero.mp hc.1
    have h2 : rhoFlatQ B₂ = 0 := Multiset.card_eq_zero.mp hc.2
    simp [rhoReplaceFree, rhoFlatQ_replaceFree_of_zero w z h1,
      rhoFlatQ_replaceFree_of_zero w z h2]

private theorem rhoFlatQ_eq_zero_of_replaceFree_zero {w z : RhoName} :
    ∀ {Q : RhoProc}, rhoFlatQ (rhoReplaceFree w z Q) = 0 → rhoFlatQ Q = 0
  | .zero, _ => rfl
  | .input _ _ _, hq => by
    simp only [rhoReplaceFree] at hq
    split_ifs at hq <;> simp at hq
  | .output _ _, hq => by simp [rhoReplaceFree] at hq
  | .deref _, hq => by simp [rhoReplaceFree] at hq
  | .par Q₁ Q₂, hq => by
    simp only [rhoReplaceFree, rhoFlatQ_par] at hq
    have hc := congrArg Multiset.card hq
    simp only [Multiset.card_add, Multiset.card_zero, Nat.add_eq_zero_iff] at hc
    have h1 : rhoFlatQ (rhoReplaceFree w z Q₁) = 0 := Multiset.card_eq_zero.mp hc.1
    have h2 : rhoFlatQ (rhoReplaceFree w z Q₂) = 0 := Multiset.card_eq_zero.mp hc.2
    simp [rhoFlatQ_eq_zero_of_replaceFree_zero h1, rhoFlatQ_eq_zero_of_replaceFree_zero h2]

private theorem rhoAtomQ_singleton_eq {a b : RhoAtomQ}
    (h : ({a} : Multiset RhoAtomQ) = {b}) : a = b :=
  Multiset.mem_singleton.mp (by rw [← h]; exact Multiset.mem_singleton_self a)

private theorem rhoFlatQ_par_eq_singleton {B₁ B₂ : RhoProc} {a : RhoAtomQ}
    (h : rhoFlatQ (.par B₁ B₂) = {a}) :
    (rhoFlatQ B₁ = 0 ∧ rhoFlatQ B₂ = {a}) ∨ (rhoFlatQ B₂ = 0 ∧ rhoFlatQ B₁ = {a}) := by
  simp only [rhoFlatQ_par] at h
  have hcard := congrArg Multiset.card h
  simp only [Multiset.card_add, Multiset.card_singleton] at hcard
  by_cases h1 : (rhoFlatQ B₁).card = 0
  · have hB1 : rhoFlatQ B₁ = 0 := Multiset.card_eq_zero.mp h1
    rw [hB1, zero_add] at h
    exact Or.inl ⟨hB1, h⟩
  · have hB2 : rhoFlatQ B₂ = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hB2, add_zero] at h
    exact Or.inr ⟨hB2, h⟩

private theorem rhoFlatQ_replaceFree_of_single_output {D : RhoProc} {w z : RhoName}
    (hzD : z ∉ rhoFreeNames D) :
    ∀ {B : RhoProc}, rhoFlatQ B = {.output z (toRhoProcQ D)} →
      rhoFlatQ (rhoReplaceFree w z B) = {.output w (toRhoProcQ D)}
  | .zero, h => by simp at h
  | .input _ _ _, h => by cases rhoAtomQ_singleton_eq h
  | .deref _, h => by cases rhoAtomQ_singleton_eq h
  | .output x R, h => by
    injection rhoAtomQ_singleton_eq h with hxz hRD
    subst hxz
    have hRcong : RhoStructCong R D := toRhoProcQ_exact hRD
    have hxR : x ∉ rhoFreeNames R := by rwa [rhoStructCong_freeNames hRcong]
    simp [rhoReplaceFree, rhoReplaceFree_of_not_mem_freeNames w x hxR, hRD]
  | .par B₁ B₂, h => by
    rcases rhoFlatQ_par_eq_singleton h with ⟨hB1, hB2⟩ | ⟨hB2, hB1⟩
    · simp [rhoReplaceFree, rhoFlatQ_replaceFree_of_zero w z hB1,
        rhoFlatQ_replaceFree_of_single_output hzD hB2]
    · simp [rhoReplaceFree, rhoFlatQ_replaceFree_of_zero w z hB2,
        rhoFlatQ_replaceFree_of_single_output hzD hB1]

private theorem rhoFlatQ_subst_of_single_output {D payload : RhoProc} {z : RhoName}
    (hzD : z ∉ rhoFreeNames D) :
    ∀ {B : RhoProc}, rhoFlatQ B = {.output z (toRhoProcQ D)} →
      rhoFlatQ (rhoSubst payload z B) = {.output (.quote payload) (toRhoProcQ D)}
  | .zero, h => by simp at h
  | .input _ _ _, h => by cases rhoAtomQ_singleton_eq h
  | .deref _, h => by cases rhoAtomQ_singleton_eq h
  | .output x R, h => by
    injection rhoAtomQ_singleton_eq h with hxz hRD
    subst hxz
    have hRcong : RhoStructCong R D := toRhoProcQ_exact hRD
    have hxR : x ∉ rhoFreeNames R := by rwa [rhoStructCong_freeNames hRcong]
    simp [rhoSubst_output, rhoSubst_of_not_mem_freeNames payload x hxR, hRD]
  | .par B₁ B₂, h => by
    rcases rhoFlatQ_par_eq_singleton h with ⟨hB1, hB2⟩ | ⟨hB2, hB1⟩
    · simp [rhoSubst_par, rhoFlatQ_subst_of_zero payload z hB1,
        rhoFlatQ_subst_of_single_output hzD hB2]
    · simp [rhoSubst_par, rhoFlatQ_subst_of_zero payload z hB2,
        rhoFlatQ_subst_of_single_output hzD hB1]

private theorem rhoFreeNames_subset_of_flatQ_output {y₀ : RhoName} {D : RhoProc} :
    ∀ {B : RhoProc}, rhoFlatQ B = {.output y₀ (toRhoProcQ D)} →
      rhoFreeNames D ⊆ rhoFreeNames B
  | .zero, h => by simp at h
  | .input _ _ _, h => by cases rhoAtomQ_singleton_eq h
  | .deref _, h => by cases rhoAtomQ_singleton_eq h
  | .output u R, h => by
    injection rhoAtomQ_singleton_eq h with _ hRD
    rw [← rhoStructCong_freeNames (toRhoProcQ_exact hRD)]
    intro w hw; simp [hw]
  | .par B₁ B₂, h => by
    rcases rhoFlatQ_par_eq_singleton h with ⟨_, hB2⟩ | ⟨_, hB1⟩
    · exact Finset.Subset.trans (rhoFreeNames_subset_of_flatQ_output hB2) Finset.subset_union_right
    · exact Finset.Subset.trans (rhoFreeNames_subset_of_flatQ_output hB1) Finset.subset_union_left

private theorem rhoFlatQ_replaceFree_single_output_rev {y₀ z₀ : RhoName} {D : RhoProc}
    (hzD' : z₀ ∉ rhoFreeNames D) :
    ∀ {B : RhoProc}, z₀ ∉ rhoAllNames B →
      rhoFlatQ (rhoReplaceFree z₀ y₀ B) = {.output z₀ (toRhoProcQ D)} →
      y₀ ∉ rhoFreeNames D ∧ rhoFlatQ B = {.output y₀ (toRhoProcQ D)}
  | .zero, _, h => by simp [rhoReplaceFree] at h
  | .input _ _ _, _, h => by
    simp only [rhoReplaceFree] at h
    split_ifs at h <;> cases rhoAtomQ_singleton_eq h
  | .deref _, _, h => by cases rhoAtomQ_singleton_eq h
  | .output u R, hzu, h => by
    simp only [rhoAllNames, Finset.mem_insert, not_or] at hzu
    injection rhoAtomQ_singleton_eq h with huz hRD
    have huy : u = y₀ := by
      split_ifs at huz with h'
      · exact h'
      · exact (hzu.1 huz.symm).elim
    subst huy
    have hRcong : RhoStructCong (rhoReplaceFree z₀ u R) D := toRhoProcQ_exact hRD
    have hfn_eq : rhoFreeNames (rhoReplaceFree z₀ u R) = rhoFreeNames D :=
      rhoStructCong_freeNames hRcong
    have huR : u ∉ rhoFreeNames R := fun huin ↦
      hzD' (hfn_eq ▸ rhoMem_freeNames_replaceFree huin hzu.2)
    rw [rhoReplaceFree_of_not_mem_freeNames z₀ u huR] at hRD hfn_eq
    exact ⟨hfn_eq ▸ huR, by simp [hRD]⟩
  | .par B₁ B₂, hzb, h => by
    simp only [rhoAllNames, Finset.mem_union, not_or] at hzb
    simp only [rhoReplaceFree] at h
    rcases rhoFlatQ_par_eq_singleton h with ⟨hB1, hB2⟩ | ⟨hB2, hB1⟩
    · rcases rhoFlatQ_replaceFree_single_output_rev hzD' hzb.2 hB2 with ⟨hyD, h2⟩
      exact ⟨hyD, by simp [rhoFlatQ_eq_zero_of_replaceFree_zero hB1, h2]⟩
    · rcases rhoFlatQ_replaceFree_single_output_rev hzD' hzb.1 hB1 with ⟨hyD, h1⟩
      exact ⟨hyD, by simp [rhoFlatQ_eq_zero_of_replaceFree_zero hB2, h1]⟩

/-- Extract the unique top-level input `(y, x, B)` when `P` flattens (dropping `0`s) to a single
input process. -/
def rhoUniqueInput : RhoProc → Option (RhoName × RhoName × RhoProc)
  | .input y x B => some (y, x, B)
  | .par P Q =>
    if rhoTopAtoms P = (0, 0, 0) then rhoUniqueInput Q
    else if rhoTopAtoms Q = (0, 0, 0) then rhoUniqueInput P
    else none
  | _ => none

private theorem rhoUniqueInput_eq_none_of_topAtoms_zero :
    ∀ {R : RhoProc}, rhoTopAtoms R = (0, 0, 0) → rhoUniqueInput R = none
  | .zero, _ => rfl
  | .input _ _ _, h => by cases h
  | .output _ _, _ => rfl
  | .deref _, _ => rfl
  | .par R₁ R₂, h => by
    have ⟨h1, h2⟩ := (rhoTopAtoms_par_eq_zero R₁ R₂).1 h
    simp [rhoUniqueInput, h1, rhoUniqueInput_eq_none_of_topAtoms_zero h2]

private theorem rhoStructCong_uniqueInput_prop {Pred : RhoName → RhoName → RhoProc → Prop}
    (hCong : ∀ {y x B B'}, RhoStructCong B B' → (Pred y x B ↔ Pred y x B'))
    (hAlpha : ∀ {y z x B}, z ∉ rhoAllNames B → (Pred y x B ↔ Pred z x (rhoReplaceFree z y B)))
    {P Q : RhoProc} (h : RhoStructCong P Q) :
    (∀ y x B, rhoUniqueInput P = some (y, x, B) → Pred y x B) ↔
    (∀ y x B, rhoUniqueInput Q = some (y, x, B) → Pred y x B) := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | par_comm A B =>
    have heq : rhoUniqueInput (.par A B) = rhoUniqueInput (.par B A) := by
      simp only [rhoUniqueInput]
      by_cases hA : rhoTopAtoms A = (0, 0, 0) <;> by_cases hB : rhoTopAtoms B = (0, 0, 0)
      · simp [hA, hB, rhoUniqueInput_eq_none_of_topAtoms_zero hA,
          rhoUniqueInput_eq_none_of_topAtoms_zero hB]
      · simp [hA, hB]
      · simp [hA, hB]
      · simp [hA, hB]
    rw [heq]
  | par_assoc A B C =>
    have heq : rhoUniqueInput (.par (.par A B) C) = rhoUniqueInput (.par A (.par B C)) := by
      simp only [rhoUniqueInput]
      by_cases hA : rhoTopAtoms A = (0, 0, 0) <;>
      by_cases hB : rhoTopAtoms B = (0, 0, 0) <;>
      by_cases hC : rhoTopAtoms C = (0, 0, 0) <;>
      simp [rhoTopAtoms_par_eq_zero, hA, hB, hC]
    rw [heq]
  | par_zero A =>
    have heq : rhoUniqueInput (.par A .zero) = rhoUniqueInput A := by
      simp only [rhoUniqueInput, rhoTopAtoms, ↓reduceIte]
      split_ifs with hA
      · exact (rhoUniqueInput_eq_none_of_topAtoms_zero hA).symm
      · rfl
    rw [heq]
  | par_congr hA hB ihA ihB =>
    have hAt := (rhoStructCong_topAtoms_and_uniqueDeref hA).1
    have hBt := (rhoStructCong_topAtoms_and_uniqueDeref hB).1
    simp only [rhoUniqueInput, hAt, hBt]
    split_ifs
    · exact ihB
    · exact ihA
    · exact Iff.rfl
  | input_congr hB _ =>
    simp only [rhoUniqueInput, Option.some.injEq, Prod.mk.injEq]
    constructor <;> intro h y x B ⟨rfl, rfl, rfl⟩
    · exact (hCong hB).1 (h _ _ _ ⟨rfl, rfl, rfl⟩)
    · exact (hCong hB).2 (h _ _ _ ⟨rfl, rfl, rfl⟩)
  | output_congr _ _ =>
    simp [rhoUniqueInput]
  | alpha hz =>
    simp only [rhoUniqueInput, Option.some.injEq, Prod.mk.injEq]
    constructor <;> intro h y x B ⟨rfl, rfl, rfl⟩
    · exact (hAlpha hz).1 (h _ _ _ ⟨rfl, rfl, rfl⟩)
    · exact (hAlpha hz).2 (h _ _ _ ⟨rfl, rfl, rfl⟩)

/-- If `for(y' ← x') body' ≡ for(y ← x) K` with `y ∉ FN(K)`, then substituting any payload for
`y'` in `body'` yields `rhoFlatQ = rhoFlatQ K`. -/
theorem rhoStructCong_input_const_subst {y x y' x' : RhoName} {K body' payload : RhoProc}
    (hyK : y ∉ rhoFreeNames K)
    (hcong : RhoStructCong (.input y x K) (.input y' x' body')) :
    rhoFlatQ (rhoSubst payload y' body') = rhoFlatQ K := by
  let Pred (y₀ _ : RhoName) (B₀ : RhoProc) : Prop :=
    y₀ ∉ rhoFreeNames B₀ ∧ rhoFlatQ B₀ = rhoFlatQ K
  have hiff := rhoStructCong_uniqueInput_prop (Pred := Pred)
    (fun hB ↦ by simp only [Pred, rhoStructCong_freeNames hB, rhoStructCong_flatQ hB])
    (fun {y₀ z₀ _ B₀} hz ↦ by
      simp only [Pred]
      constructor
      · rintro ⟨hy₀, hfl⟩
        have hrep : rhoReplaceFree z₀ y₀ B₀ = B₀ := rhoReplaceFree_of_not_mem_freeNames z₀ y₀ hy₀
        rw [hrep]
        exact ⟨fun hz' ↦ hz (rhoFreeNames_subset_allNames B₀ hz'), hfl⟩
      · rintro ⟨hz₀, hfl⟩
        have hnot : y₀ ∉ rhoFreeNames B₀ := fun hy₀ ↦
          hz₀ (rhoMem_freeNames_replaceFree hy₀ hz)
        have hrep : rhoReplaceFree z₀ y₀ B₀ = B₀ := rhoReplaceFree_of_not_mem_freeNames z₀ y₀ hnot
        rw [hrep] at hfl
        exact ⟨hnot, hfl⟩)
    hcong
  have hBase : Pred y x K := ⟨hyK, rfl⟩
  have hRes : Pred y' x' body' :=
    (hiff.1 (fun _ _ _ heq ↦ by
      simp only [rhoUniqueInput, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact hBase)) y' x' body' rfl
  rw [rhoSubst_of_not_mem_freeNames payload y' hRes.1]
  exact hRes.2

private theorem rhoFlatQ_subst_of_single_output_chan {u : RhoName} {payload : RhoProc} {y : RhoName}
    (huy : u ≠ y) :
    ∀ {B : RhoProc}, (∃ Q, rhoFlatQ B = {.output u Q}) →
      ∃ Q', rhoFlatQ (rhoSubst payload y B) = {.output u Q'}
  | .zero, ⟨_, h⟩ => by simp at h
  | .input _ _ _, ⟨_, h⟩ => by cases rhoAtomQ_singleton_eq h
  | .deref _, ⟨_, h⟩ => by cases rhoAtomQ_singleton_eq h
  | .output x R, ⟨_, h⟩ => by
    injection rhoAtomQ_singleton_eq h with hxu _
    subst hxu
    exact ⟨toRhoProcQ (rhoSubst payload y R), by simp [rhoSubst_output, huy]⟩
  | .par B₁ B₂, ⟨Q, h⟩ => by
    rcases rhoFlatQ_par_eq_singleton h with ⟨hB1, hB2⟩ | ⟨hB2, hB1⟩
    · rcases rhoFlatQ_subst_of_single_output_chan (payload := payload) huy ⟨Q, hB2⟩ with ⟨Q', hQ'⟩
      exact ⟨Q', by simp [rhoSubst_par, rhoFlatQ_subst_of_zero payload y hB1, hQ']⟩
    · rcases rhoFlatQ_subst_of_single_output_chan (payload := payload) huy ⟨Q, hB1⟩ with ⟨Q', hQ'⟩
      exact ⟨Q', by simp [rhoSubst_par, rhoFlatQ_subst_of_zero payload y hB2, hQ']⟩

private theorem rhoFlatQ_replaceFree_single_output_chan {u z y : RhoName} (huy : u ≠ y) :
    ∀ {B : RhoProc}, (∃ Q, rhoFlatQ B = {.output u Q}) →
      ∃ Q', rhoFlatQ (rhoReplaceFree z y B) = {.output u Q'}
  | .zero, ⟨_, h⟩ => by simp at h
  | .input _ _ _, ⟨_, h⟩ => by cases rhoAtomQ_singleton_eq h
  | .deref _, ⟨_, h⟩ => by cases rhoAtomQ_singleton_eq h
  | .output x R, ⟨_, h⟩ => by
    injection rhoAtomQ_singleton_eq h with hxu _
    subst hxu
    exact ⟨toRhoProcQ (rhoReplaceFree z y R), by simp [rhoReplaceFree, huy]⟩
  | .par B₁ B₂, ⟨Q, h⟩ => by
    rcases rhoFlatQ_par_eq_singleton h with ⟨hB1, hB2⟩ | ⟨hB2, hB1⟩
    · rcases rhoFlatQ_replaceFree_single_output_chan (z := z) huy ⟨Q, hB2⟩ with ⟨Q', hQ'⟩
      exact ⟨Q', by simp [rhoReplaceFree, rhoFlatQ_replaceFree_of_zero z y hB1, hQ']⟩
    · rcases rhoFlatQ_replaceFree_single_output_chan (z := z) huy ⟨Q, hB1⟩ with ⟨Q', hQ'⟩
      exact ⟨Q', by simp [rhoReplaceFree, rhoFlatQ_replaceFree_of_zero z y hB2, hQ']⟩

private theorem rhoFlatQ_replaceFree_single_output_chan_rev {u z y : RhoName} (huz : u ≠ z) :
    ∀ {B : RhoProc}, (∃ Q, rhoFlatQ (rhoReplaceFree z y B) = {.output u Q}) →
      u ≠ y ∧ ∃ Q', rhoFlatQ B = {.output u Q'}
  | .zero, ⟨_, h⟩ => by simp [rhoReplaceFree] at h
  | .input _ _ _, ⟨_, h⟩ => by
    simp only [rhoReplaceFree] at h
    split_ifs at h <;> cases rhoAtomQ_singleton_eq h
  | .deref _, ⟨_, h⟩ => by cases rhoAtomQ_singleton_eq h
  | .output x R, ⟨_, h⟩ => by
    injection rhoAtomQ_singleton_eq h with hxu _
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte] at hxu
      exact (huz hxu.symm).elim
    · simp only [hxy, ↓reduceIte] at hxu
      subst hxu
      exact ⟨hxy, toRhoProcQ R, rfl⟩
  | .par B₁ B₂, ⟨Q, h⟩ => by
    simp only [rhoReplaceFree] at h
    rcases rhoFlatQ_par_eq_singleton h with ⟨hB1, hB2⟩ | ⟨hB2, hB1⟩
    · rcases rhoFlatQ_replaceFree_single_output_chan_rev huz ⟨Q, hB2⟩ with ⟨huy, Q', hQ'⟩
      exact ⟨huy, Q', by simp [rhoFlatQ_eq_zero_of_replaceFree_zero hB1, hQ']⟩
    · rcases rhoFlatQ_replaceFree_single_output_chan_rev huz ⟨Q, hB1⟩ with ⟨huy, Q', hQ'⟩
      exact ⟨huy, Q', by simp [rhoFlatQ_eq_zero_of_replaceFree_zero hB2, hQ']⟩

private theorem rhoMem_freeNames_of_flatQ_output {u : RhoName} {Q : RhoProcQ} :
    ∀ {B : RhoProc}, rhoFlatQ B = {.output u Q} → u ∈ rhoFreeNames B
  | .zero, h => by simp at h
  | .input _ _ _, h => by cases rhoAtomQ_singleton_eq h
  | .deref _, h => by cases rhoAtomQ_singleton_eq h
  | .output x _, h => by
    injection rhoAtomQ_singleton_eq h with hxu _
    subst hxu; simp
  | .par B₁ B₂, h => by
    rcases rhoFlatQ_par_eq_singleton h with ⟨_, hB2⟩ | ⟨_, hB1⟩
    · exact Finset.mem_union_right _ (rhoMem_freeNames_of_flatQ_output hB2)
    · exact Finset.mem_union_left _ (rhoMem_freeNames_of_flatQ_output hB1)

/-- If `for(y' ← x') body' ≡ for(y ← x) (u!(R))` with `u ≠ y`, then substituting any payload for
`y'` in `body'` produces a process with `rhoFlatQ = {.output u Q'}` for some `Q'`. -/
theorem rhoStructCong_input_output_chan_subst {y x u y' x' : RhoName} {R body' payload : RhoProc}
    (huy : u ≠ y)
    (hcong : RhoStructCong (.input y x (.output u R)) (.input y' x' body')) :
    ∃ Q', rhoFlatQ (rhoSubst payload y' body') = {.output u Q'} := by
  let Pred (y₀ _ : RhoName) (B₀ : RhoProc) : Prop :=
    u ≠ y₀ ∧ ∃ Q, rhoFlatQ B₀ = {.output u Q}
  have hiff := rhoStructCong_uniqueInput_prop (Pred := Pred)
    (fun hB ↦ by simp only [Pred, rhoStructCong_flatQ hB])
    (fun {y₀ z₀ _ B₀} hz ↦ by
      simp only [Pred]
      constructor
      · rintro ⟨huy₀, Q, hQ⟩
        have huz₀ : u ≠ z₀ := fun h ↦
          hz (rhoFreeNames_subset_allNames B₀ (h ▸ rhoMem_freeNames_of_flatQ_output hQ))
        exact ⟨huz₀, rhoFlatQ_replaceFree_single_output_chan huy₀ ⟨Q, hQ⟩⟩
      · rintro ⟨huz₀, Q, hQ⟩
        exact rhoFlatQ_replaceFree_single_output_chan_rev huz₀ ⟨Q, hQ⟩)
    hcong
  have hBase : Pred y x (.output u R) := ⟨huy, toRhoProcQ R, rfl⟩
  have hRes : Pred y' x' body' :=
    (hiff.1 (fun _ _ _ heq ↦ by
      simp only [rhoUniqueInput, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact hBase)) y' x' body' rfl
  exact rhoFlatQ_subst_of_single_output_chan hRes.1 hRes.2

/-- If `for(z' ← x') body' ≡ for(z ← x) (z!(D))` with `z ∉ FN(D)`, then substituting any payload
for `z'` in `body'` yields `rhoFlatQ = {.output (@payload) ⟦D⟧}`. -/
theorem rhoStructCong_input_bound_output_subst {z x z' x' : RhoName} {D body' payload : RhoProc}
    (hzD : z ∉ rhoFreeNames D)
    (hcong : RhoStructCong (.input z x (.output z D)) (.input z' x' body')) :
    rhoFlatQ (rhoSubst payload z' body') = {.output (.quote payload) (toRhoProcQ D)} := by
  let Pred (z₀ _ : RhoName) (B₀ : RhoProc) : Prop :=
    z₀ ∉ rhoFreeNames D ∧ rhoFlatQ B₀ = {.output z₀ (toRhoProcQ D)}
  have hiff := rhoStructCong_uniqueInput_prop (Pred := Pred)
    (fun hB ↦ by simp only [Pred, rhoStructCong_flatQ hB])
    (fun {y₀ z₀ _ B₀} hz ↦ by
      simp only [Pred]
      constructor
      · rintro ⟨hyD, hfl⟩
        have hzD' : z₀ ∉ rhoFreeNames D := fun hmem ↦
          hz (rhoFreeNames_subset_allNames B₀ (rhoFreeNames_subset_of_flatQ_output hfl hmem))
        exact ⟨hzD', rhoFlatQ_replaceFree_of_single_output hyD hfl⟩
      · rintro ⟨hzD', hfl⟩
        exact rhoFlatQ_replaceFree_single_output_rev hzD' hz hfl)
    hcong
  have hBase : Pred z x (.output z D) := ⟨hzD, rfl⟩
  have hRes : Pred z' x' body' :=
    (hiff.1 (fun _ _ _ heq ↦ by
      simp only [rhoUniqueInput, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact hBase)) z' x' body' rfl
  exact rhoFlatQ_subst_of_single_output hRes.1 hRes.2

end Papers.arxiv_1703_07054
