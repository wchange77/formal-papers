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

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Relation
public import Mathlib.Logic.Relation
import Mathlib.Data.Set.Basic

/-!
# Barbed Reduction Systems and $\mathcal{N}$-Barbed Bisimulation

This module formalizes the parametric notion of observation relation ($\downarrow_{\mathcal{N}}$,
Definition 5), weak observation ($\Downarrow_{\mathcal{N}}$), $\mathcal{N}$-barbed bisimulation
(Definition 6), and $\mathcal{N}$-barbed bisimilarity
($\stackrel{\centerdot}{\approx}_{\mathcal{N}}$) from Section 2.2 of L. G. Meredith and M. Stay,
*Name-free combinators for concurrency* (`arXiv:1703.07054v2`, `main.tex:737-775`).

## Main definitions

- `BarbedSystem`: a reduction system equipped with a name-set-indexed observation predicate.
- `BarbedSystem.toLTS`: canonical packaging of the reduction relation as a `Cslib.LTS`.
- `BarbedSystem.MultiRed`: reflexive-transitive closure of reduction ($\Rightarrow$).
- `BarbedSystem.WeakBarb`: weak observation predicate ($\Downarrow_{\mathcal{N}}$).
- `BarbedSystem.IsBarbedBisim`: symmetric $\mathcal{N}$-barbed bisimulation relation.
- `BarbedSystem.BarbedBisimilar`: $\mathcal{N}$-barbed bisimilarity
  ($\stackrel{\centerdot}{\approx}_{\mathcal{N}}$).

## Main results

- `BarbedSystem.multiRed_iff_canReach`: exact agreement between `MultiRed` and
  `Cslib.LTS.CanReach` on `toLTS`.
- `BarbedSystem.barbedBisimilar_equivalence`: $\mathcal{N}$-barbed bisimilarity is an
  equivalence relation for every observation set $\mathcal{N}$.
- `BarbedSystem.barbedBisimilar_empty`: when $\mathcal{N} = \emptyset$ and no process has an
  $\emptyset$-barb, every two processes are $\emptyset$-barbed bisimilar.
- `BarbedSystem.barbedBisimilar_iff_of_sim`: preservation and reflection of $\mathcal{N}$-barbed
  bisimilarity along a map that preserves and reflects single-step reductions and barbs.
-/

public section

namespace Papers.arxiv_1703_07054

universe u v u'

/-- A parametric barbed reduction system consisting of a single-step reduction relation `red` and
an observation predicate `barb N P x` (`P ↓_N x`), matching Definition 5 (`main.tex:737-759`). -/
@[ext]
structure BarbedSystem (Proc : Type u) (Name : Type v) where
  /-- Single-step reduction relation `P → Q`, stored as a set of pairs. -/
  redSet : Set (Proc × Proc)
  /-- Observation relation `P ↓_N x` indexed by a set of observable names `N`,
  stored as a set of `(N, P, x)` triples. -/
  barbSet : Set (Set Name × Proc × Name)

namespace BarbedSystem

variable {Proc : Type u} {Name : Type v} (S : BarbedSystem Proc Name)

/-- Single-step reduction relation `P → Q`. -/
@[expose] def red (P Q : Proc) : Prop := (P, Q) ∈ S.redSet

/-- Observation relation `P ↓_N x` indexed by a set of observable names `N`
(Definition 5, `main.tex:737-750`). -/
@[expose] def barb (N : Set Name) (P : Proc) (x : Name) : Prop := (N, P, x) ∈ S.barbSet

/-- The canonical unlabelled `Cslib.LTS` view of a barbed reduction system's reduction steps. -/
def toLTS : Cslib.LTS Proc Unit where
  Tr P _ Q := S.red P Q

/-- Reflexive-transitive closure `⇒` of single-step reduction (`main.tex:748`, `main.tex:983`). -/
def MultiRed : Proc → Proc → Prop :=
  Relation.ReflTransGen S.red

/-- Weak observation `P ⇓_N x`: `P` reduces in zero or more steps to some `Q` with `Q ↓_N x`
(`main.tex:748-749`). -/
def WeakBarb (N : Set Name) (P : Proc) (x : Name) : Prop :=
  ∃ Q, S.MultiRed P Q ∧ S.barb N Q x

/-- An `N`-barbed bisimulation is a symmetric relation `R` closed under weak matching of
single-step reductions and matching of `N`-barbs by weak `N`-barbs (Definition 6,
`main.tex:765-772`). -/
structure IsBarbedBisim (N : Set Name) (R : Proc → Proc → Prop) : Prop where
  /-- Symmetry of the relation. -/
  symm : ∀ ⦃P Q⦄, R P Q → R Q P
  /-- Every single-step reduction from `P` is matched by zero or more steps from `Q`. -/
  sim_red : ∀ ⦃P Q P'⦄, R P Q → S.red P P' → ∃ Q', S.MultiRed Q Q' ∧ R P' Q'
  /-- Every strong `N`-barb of `P` is matched by a weak `N`-barb of `Q`. -/
  sim_barb : ∀ ⦃P Q x⦄, R P Q → S.barb N P x → S.WeakBarb N Q x

/-- `P` and `Q` are `N`-barbed bisimilar (`P ≈_N Q`) if related by some `N`-barbed bisimulation
(Definition 6, `main.tex:773-774`). -/
def BarbedBisimilar (N : Set Name) (P Q : Proc) : Prop :=
  ∃ R, S.IsBarbedBisim N R ∧ R P Q

/-- Characterization of `toLTS.Tr`. -/
@[simp]
theorem toLTS_tr_iff {P Q : Proc} {u : Unit} : S.toLTS.Tr P u Q ↔ S.red P Q :=
  Iff.rfl

/-- `MultiRed` coincides with `Cslib.LTS.CanReach` on `S.toLTS`. -/
theorem multiRed_iff_canReach {P Q : Proc} : S.MultiRed P Q ↔ S.toLTS.CanReach P Q := by
  rw [← Cslib.LTS.reflTransGen_unlabelledTr_iff]
  have hUnlab : S.toLTS.UnlabelledTr = S.red := by
    funext a b
    exact propext ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(), h⟩⟩
  rw [hUnlab]
  rfl

/-- Reflexivity of multi-step reduction. -/
theorem multiRed_refl (P : Proc) : S.MultiRed P P :=
  Relation.ReflTransGen.refl

/-- Single-step reduction embeds into multi-step reduction. -/
theorem multiRed_single {P Q : Proc} (h : S.red P Q) : S.MultiRed P Q :=
  Relation.ReflTransGen.single h

/-- Transitivity of multi-step reduction. -/
theorem multiRed_trans {P Q R : Proc} (h₁ : S.MultiRed P Q) (h₂ : S.MultiRed Q R) :
    S.MultiRed P R :=
  Relation.ReflTransGen.trans h₁ h₂

/-- A terminal process (one with no outgoing single-step reduction) only reaches itself under
multi-step reduction. -/
theorem multiRed_eq_of_terminal {P Q : Proc} (hterm : ∀ R, ¬ S.red P R) (h : S.MultiRed P Q) :
    Q = P := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact (hterm _ hstep).elim

/-- Invariant preservation along multi-step reduction. -/
theorem multiRed_preserves {Inv : Proc → Prop} (hInv : ∀ ⦃A B⦄, Inv A → S.red A B → Inv B)
    {P Q : Proc} (hPQ : S.MultiRed P Q) (hP : Inv P) : Inv Q := by
  induction hPQ with
  | refl => exact hP
  | tail _ hstep ih => exact hInv ih hstep

/-- A strong `N`-barb implies a weak `N`-barb. -/
theorem weakBarb_of_barb {N : Set Name} {P : Proc} {x : Name} (h : S.barb N P x) :
    S.WeakBarb N P x :=
  ⟨P, S.multiRed_refl P, h⟩

/-- Unpack a weak observation `P ⇓_N x` into a reachable process with a strong `N`-barb. -/
theorem weakBarb_iff {N : Set Name} {P : Proc} {x : Name} :
    S.WeakBarb N P x ↔ ∃ Q, S.MultiRed P Q ∧ S.barb N Q x := by
  rfl

/-- Construct `BarbedBisimilar` from a witness relation. -/
theorem barbedBisimilar_of_rel {N : Set Name} {R : Proc → Proc → Prop}
    (hR : S.IsBarbedBisim N R) {P Q : Proc} (hPQ : R P Q) : S.BarbedBisimilar N P Q :=
  ⟨R, hR, hPQ⟩

/-- Unpack `BarbedBisimilar` into an explicit witnessing `N`-barbed bisimulation. -/
theorem barbedBisimilar_iff {N : Set Name} {P Q : Proc} :
    S.BarbedBisimilar N P Q ↔ ∃ R, S.IsBarbedBisim N R ∧ R P Q := by
  rfl

/-- Weak barbs are backward-closed along multi-step reductions. -/
theorem weakBarb_of_multiRed {N : Set Name} {P Q : Proc} {x : Name}
    (hPQ : S.MultiRed P Q) (hQ : S.WeakBarb N Q x) : S.WeakBarb N P x := by
  rcases hQ with ⟨Q', hQQ', hbarb⟩
  exact ⟨Q', S.multiRed_trans hPQ hQQ', hbarb⟩

/-- In an `N`-barbed bisimulation, multi-step reductions from `P` are matched by multi-step
reductions from `Q`. -/
theorem IsBarbedBisim.sim_multiRed {S : BarbedSystem Proc Name} {N : Set Name}
    {R : Proc → Proc → Prop} (hR : S.IsBarbedBisim N R) {P Q P' : Proc}
    (hPQ : R P Q) (hred : S.MultiRed P P') :
    ∃ Q', S.MultiRed Q Q' ∧ R P' Q' := by
  induction hred generalizing Q with
  | refl => exact ⟨Q, S.multiRed_refl Q, hPQ⟩
  | tail _ hstep ih =>
    rcases ih hPQ with ⟨Q₁, hQQ₁, hR₁⟩
    rcases hR.sim_red hR₁ hstep with ⟨Q₂, hQ₁Q₂, hR₂⟩
    exact ⟨Q₂, S.multiRed_trans hQQ₁ hQ₁Q₂, hR₂⟩

/-- In an `N`-barbed bisimulation, weak `N`-barbs of `P` are matched by weak `N`-barbs of `Q`. -/
theorem IsBarbedBisim.sim_weakBarb {S : BarbedSystem Proc Name} {N : Set Name}
    {R : Proc → Proc → Prop} (hR : S.IsBarbedBisim N R) {P Q : Proc} {x : Name}
    (hPQ : R P Q) (hP : S.WeakBarb N P x) : S.WeakBarb N Q x := by
  rcases hP with ⟨P', hPP', hbarb⟩
  rcases hR.sim_multiRed hPQ hPP' with ⟨Q', hQQ', hR'⟩
  exact S.weakBarb_of_multiRed hQQ' (hR.sim_barb hR' hbarb)

/-- The identity relation is an `N`-barbed bisimulation. -/
theorem isBarbedBisim_eq (N : Set Name) : S.IsBarbedBisim N Eq where
  symm _ _ h := h.symm
  sim_red _ _ P' h hred := ⟨P', h ▸ S.multiRed_single hred, rfl⟩
  sim_barb _ _ _ h hbarb := h ▸ S.weakBarb_of_barb hbarb

/-- Composition of two `N`-barbed bisimulations is symmetric after symmetrizing; more directly,
relational composition of two `N`-barbed bisimulations is an `N`-barbed bisimulation when both
relations coincide or when symmetrized. Here we compose two symmetric bisimulations via
`Relation.Comp R₁ R₂ ∨ Relation.Comp R₂ R₁`. -/
theorem isBarbedBisim_comp_symm {N : Set Name} {R₁ R₂ : Proc → Proc → Prop}
    (h₁ : S.IsBarbedBisim N R₁) (h₂ : S.IsBarbedBisim N R₂) :
    S.IsBarbedBisim N (fun P R ↦
      (∃ Q, R₁ P Q ∧ R₂ Q R) ∨ (∃ Q, R₂ P Q ∧ R₁ Q R)) where
  symm P R h := by
    rcases h with ⟨Q, hPQ, hQR⟩ | ⟨Q, hPQ, hQR⟩
    · exact Or.inr ⟨Q, h₂.symm hQR, h₁.symm hPQ⟩
    · exact Or.inl ⟨Q, h₁.symm hQR, h₂.symm hPQ⟩
  sim_red P R P' h hred := by
    rcases h with ⟨Q, hPQ, hQR⟩ | ⟨Q, hPQ, hQR⟩
    · rcases h₁.sim_red hPQ hred with ⟨Q', hQQ', hP'Q'⟩
      rcases h₂.sim_multiRed hQR hQQ' with ⟨R', hRR', hQ'R'⟩
      exact ⟨R', hRR', Or.inl ⟨Q', hP'Q', hQ'R'⟩⟩
    · rcases h₂.sim_red hPQ hred with ⟨Q', hQQ', hP'Q'⟩
      rcases h₁.sim_multiRed hQR hQQ' with ⟨R', hRR', hQ'R'⟩
      exact ⟨R', hRR', Or.inr ⟨Q', hP'Q', hQ'R'⟩⟩
  sim_barb P R x h hbarb := by
    rcases h with ⟨Q, hPQ, hQR⟩ | ⟨Q, hPQ, hQR⟩
    · exact h₂.sim_weakBarb hQR (h₁.sim_barb hPQ hbarb)
    · exact h₁.sim_weakBarb hQR (h₂.sim_barb hPQ hbarb)

/-- Reflexivity of `N`-barbed bisimilarity. -/
theorem barbedBisimilar_refl (N : Set Name) (P : Proc) : S.BarbedBisimilar N P P :=
  ⟨Eq, S.isBarbedBisim_eq N, rfl⟩

/-- Symmetry of `N`-barbed bisimilarity. -/
theorem barbedBisimilar_symm {N : Set Name} {P Q : Proc} (h : S.BarbedBisimilar N P Q) :
    S.BarbedBisimilar N Q P := by
  rcases h with ⟨R, hR, hPQ⟩
  exact ⟨R, hR, hR.symm hPQ⟩

/-- Transitivity of `N`-barbed bisimilarity. -/
theorem barbedBisimilar_trans {N : Set Name} {P Q R : Proc}
    (h₁ : S.BarbedBisimilar N P Q) (h₂ : S.BarbedBisimilar N Q R) :
    S.BarbedBisimilar N P R := by
  rcases h₁ with ⟨R₁, hR₁, hPQ⟩
  rcases h₂ with ⟨R₂, hR₂, hQR⟩
  exact ⟨_, S.isBarbedBisim_comp_symm hR₁ hR₂, Or.inl ⟨Q, hPQ, hQR⟩⟩

/-- `N`-barbed bisimilarity is an equivalence relation for every observation set `N`. -/
theorem barbedBisimilar_equivalence (N : Set Name) : Equivalence (S.BarbedBisimilar N) where
  refl := S.barbedBisimilar_refl N
  symm h := S.barbedBisimilar_symm h
  trans h₁ h₂ := S.barbedBisimilar_trans h₁ h₂

/-- `N`-barbed bisimilar processes have the exact same weak `N`-barbs. -/
theorem BarbedBisimilar.weakBarb_iff {S : BarbedSystem Proc Name} {N : Set Name} {P Q : Proc}
    (h : S.BarbedBisimilar N P Q) (x : Name) :
    S.WeakBarb N P x ↔ S.WeakBarb N Q x := by
  rcases h with ⟨R, hR, hPQ⟩
  exact ⟨hR.sim_weakBarb hPQ, hR.sim_weakBarb (hR.symm hPQ)⟩

/-- Any multi-step reduction from one of two `N`-barbed bisimilar processes is matched by a
multi-step reduction from the other to an `N`-barbed bisimilar derivative. -/
theorem BarbedBisimilar.sim_multiRed {S : BarbedSystem Proc Name} {N : Set Name} {P Q P' : Proc}
    (h : S.BarbedBisimilar N P Q) (hred : S.MultiRed P P') :
    ∃ Q', S.MultiRed Q Q' ∧ S.BarbedBisimilar N P' Q' := by
  rcases h with ⟨R, hR, hPQ⟩
  rcases hR.sim_multiRed hPQ hred with ⟨Q', hQQ', hP'Q'⟩
  exact ⟨Q', hQQ', ⟨R, hR, hP'Q'⟩⟩

/-- If no process has any `N`-barb (in particular when `N = ∅` for standard output barbs), then
the universal relation is an `N`-barbed bisimulation and every two processes are `N`-barbed
bisimilar. -/
theorem barbedBisimilar_of_no_barbs {N : Set Name} (hno : ∀ P x, ¬ S.barb N P x)
    (P Q : Proc) : S.BarbedBisimilar N P Q := by
  refine ⟨fun _ _ ↦ True, ?_, trivial⟩
  refine ⟨fun _ _ _ ↦ trivial, ?_, ?_⟩
  · intro _ Q _ _ _
    exact ⟨Q, S.multiRed_refl Q, trivial⟩
  · intro P _ x _ hbarb
    exact (hno P x hbarb).elim

/-- Monotonicity (antitonicity in the observation set): if `barb` is monotone in `N`, then
`N₂`-barbed bisimilarity implies `N₁`-barbed bisimilarity for `N₁ ⊆ N₂`. -/
theorem barbedBisimilar_of_subset {N₁ N₂ : Set Name} (hsub : N₁ ⊆ N₂)
    (hmono : ∀ ⦃A B : Set Name⦄ ⦃P x⦄, A ⊆ B → S.barb A P x → S.barb B P x)
    (hrestr : ∀ ⦃P x⦄, S.barb N₁ P x → ∀ ⦃Q⦄, S.barb N₂ Q x → S.barb N₁ Q x)
    {P Q : Proc} (hPQ : S.BarbedBisimilar N₂ P Q) : S.BarbedBisimilar N₁ P Q := by
  rcases hPQ with ⟨R, hR, hrel⟩
  refine ⟨R, ⟨hR.symm, hR.sim_red, ?_⟩, hrel⟩
  intro A B x hAB hA
  rcases hR.sim_barb hAB (hmono hsub hA) with ⟨B', hBB', hB'⟩
  exact ⟨B', hBB', hrestr hA hB'⟩

/-- Any reflexive symmetric relation `E` that respects single-step reductions and `N`-barbs is
contained in `N`-barbed bisimilarity (used to deduce `P ≡ Q → P ≈_N Q` from structural
congruence). -/
theorem barbedBisimilar_of_equiv {N : Set Name} {E : Proc → Proc → Prop}
    (hrefl : ∀ P, E P P) (hsymm : ∀ ⦃P Q⦄, E P Q → E Q P)
    (hred : ∀ ⦃P Q P'⦄, E P Q → S.red P P' → S.red Q P')
    (hbarb : ∀ ⦃P Q x⦄, E P Q → S.barb N P x → S.barb N Q x)
    {P Q : Proc} (hPQ : E P Q) : S.BarbedBisimilar N P Q := by
  refine ⟨E, ?_, hPQ⟩
  refine ⟨hsymm, ?_, ?_⟩
  · intro _ _ P' hE hstep
    exact ⟨P', S.multiRed_single (hred hE hstep), hrefl P'⟩
  · intro _ _ _ hE hP
    exact S.weakBarb_of_barb (hbarb hE hP)

/-- If a map `f : Proc → Proc'` restricts to a forward-and-backward step and barb isomorphism on
a reduction-closed predicate `Inv : Proc → Prop`, then `f` preserves and reflects `N`-barbed
bisimilarity on `Inv`. -/
theorem barbedBisimilar_iff_of_embed {Proc' : Type u'}
    {S₁ : BarbedSystem Proc Name} {S₂ : BarbedSystem Proc' Name}
    {Inv : Proc → Prop} {f : Proc → Proc'} {N : Set Name}
    (hInv_red : ∀ ⦃P P'⦄, Inv P → S₁.red P P' → Inv P')
    (hFwd_red : ∀ ⦃P P'⦄, Inv P → S₁.red P P' → S₂.red (f P) (f P'))
    (hBwd_red : ∀ ⦃P Q'⦄, Inv P → S₂.red (f P) Q' → ∃ P', S₁.red P P' ∧ Q' = f P')
    (hBarb : ∀ ⦃P x⦄, Inv P → (S₁.barb N P x ↔ S₂.barb N (f P) x))
    {P Q : Proc} (hP : Inv P) (hQ : Inv Q) :
    S₁.BarbedBisimilar N P Q ↔ S₂.BarbedBisimilar N (f P) (f Q) := by
  have hFwd_multi : ∀ ⦃A B⦄, Inv A → S₁.MultiRed A B → Inv B ∧ S₂.MultiRed (f A) (f B) := by
    intro A B hA hAB
    induction hAB with
    | refl => exact ⟨hA, S₂.multiRed_refl (f A)⟩
    | tail _ hstep ih =>
      exact ⟨hInv_red ih.1 hstep, S₂.multiRed_trans ih.2 (S₂.multiRed_single (hFwd_red ih.1 hstep))⟩
  have hBwd_multi : ∀ ⦃A B'⦄, Inv A → S₂.MultiRed (f A) B' →
      ∃ B, Inv B ∧ S₁.MultiRed A B ∧ B' = f B := by
    intro A B' hA hAB'
    generalize hFA : f A = FA at hAB'
    induction hAB' generalizing A with
    | refl => exact ⟨A, hA, S₁.multiRed_refl A, hFA.symm⟩
    | tail _ hstep ih =>
      rcases ih hA hFA with ⟨C, hC, hAC, rfl⟩
      rcases hBwd_red hC hstep with ⟨D, hCD, rfl⟩
      exact ⟨D, hInv_red hC hCD, S₁.multiRed_trans hAC (S₁.multiRed_single hCD), rfl⟩
  constructor
  · rintro ⟨R, hR, hPQ⟩
    refine ⟨fun X Y ↦ ∃ A B, Inv A ∧ Inv B ∧ X = f A ∧ Y = f B ∧ R A B, ?_,
      ⟨P, Q, hP, hQ, rfl, rfl, hPQ⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro X Y ⟨A, B, hA, hB, rfl, rfl, hAB⟩
      exact ⟨B, A, hB, hA, rfl, rfl, hR.symm hAB⟩
    · rintro X Y X' ⟨A, B, hA, hB, rfl, rfl, hAB⟩ hstep
      rcases hBwd_red hA hstep with ⟨A', hAA', rfl⟩
      rcases hR.sim_red hAB hAA' with ⟨B', hBB', hA'B'⟩
      have hA' := hInv_red hA hAA'
      rcases hFwd_multi hB hBB' with ⟨hB', hfBB'⟩
      exact ⟨f B', hfBB', ⟨A', B', hA', hB', rfl, rfl, hA'B'⟩⟩
    · rintro X Y x ⟨A, B, hA, hB, rfl, rfl, hAB⟩ hX
      have hA_barb : S₁.barb N A x := (hBarb hA).2 hX
      rcases hR.sim_barb hAB hA_barb with ⟨B', hBB', hB'_barb⟩
      rcases hFwd_multi hB hBB' with ⟨hB', hfBB'⟩
      exact ⟨f B', hfBB', (hBarb hB').1 hB'_barb⟩
  · rintro ⟨R, hR, hPQ⟩
    refine ⟨fun A B ↦ Inv A ∧ Inv B ∧ R (f A) (f B), ?_, ⟨hP, hQ, hPQ⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro A B ⟨hA, hB, hAB⟩
      exact ⟨hB, hA, hR.symm hAB⟩
    · rintro A B A' ⟨hA, hB, hAB⟩ hstep
      have hfstep := hFwd_red hA hstep
      rcases hR.sim_red hAB hfstep with ⟨Y', hfBY', hR'⟩
      rcases hBwd_multi hB hfBY' with ⟨B', hB', hBB', rfl⟩
      exact ⟨B', hBB', ⟨hInv_red hA hstep, hB', hR'⟩⟩
    · rintro A B x ⟨hA, hB, hAB⟩ hA_barb
      rcases hR.sim_barb hAB ((hBarb hA).1 hA_barb) with ⟨Y', hfBY', hY'_barb⟩
      rcases hBwd_multi hB hfBY' with ⟨B', hB', hBB', rfl⟩
      exact ⟨B', hBB', (hBarb hB').2 hY'_barb⟩

end BarbedSystem

end Papers.arxiv_1703_07054
