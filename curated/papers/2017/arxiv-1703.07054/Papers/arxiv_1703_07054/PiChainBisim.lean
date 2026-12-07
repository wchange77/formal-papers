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

public import Papers.arxiv_1703_07054.PiCalculus
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Basic
import Papers.arxiv_1703_07054.BarbedBisimulation
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.AddSub

/-!
# Visible-Atom Inversion and Three-Stage Chain Bisimilarity in the $\pi$-Calculus

This module establishes exact singleton inversion lemmas for `piVisibleAtoms` modulo full
$\pi$-calculus structural congruence (`PiStructCong`), and uses them to prove weak
$\mathcal{N}$-barbed bisimilarity of the three-stage communication chain
`for(y ← a) b!(y) | for(z ← b) z!(d) | a!(c)` and
`for(y ← a) b!(c) | for(z ← b) z!(d) | a!(c)` over any name type `Name` with decidable
equality and any valid fresh-name generator.

## Main results

- `piStructCong_zero_of_visibleAtoms_zero`: a `rep`-free process with empty `piVisibleAtoms` is
  structurally congruent to `0`.
- `piStructCong_out_of_visibleAtoms_singleton`: a `rep`-free process whose visible atoms form
  `{some (.out x v)}` is structurally congruent to `x!(v)`.
- `piStructCong_inp_of_visibleAtoms_singleton`: a `rep`-free process whose visible atoms form
  `{some (.inp x ⟦I⟧)}` is structurally congruent to `I`.
- `pi_chain_bisim`: exact weak $\mathcal{N}$-barbed bisimilarity of the three-stage chain for
  any observation set `N`.
-/

public section

namespace Papers.arxiv_1703_07054

universe u

section ChainBisim

variable {Name : Type u} [DecidableEq Name]

/-- A `rep`-free process with empty `piVisibleAtoms B` is structurally congruent to `0`. -/
theorem piStructCong_zero_of_visibleAtoms_zero {B : Finset Name} {P : PiProc Name}
    (hrep : piHasRep P = false) (hvis : piVisibleAtoms B P = 0) :
    PiStructCong P .zero := by
  induction P generalizing B with
  | zero => exact .refl _
  | output _ _ =>
    rw [piVisibleAtoms_output] at hvis
    split_ifs at hvis <;> simp at hvis
  | input _ _ _ _ =>
    rw [piVisibleAtoms_input] at hvis
    split_ifs at hvis <;> simp at hvis
  | par P₁ P₂ ih₁ ih₂ =>
    simp only [piHasRep_par, Bool.or_eq_false_iff] at hrep
    simp only [piVisibleAtoms_par] at hvis
    have hc := congrArg Multiset.card hvis
    simp only [Multiset.card_add, Multiset.card_zero, Nat.add_eq_zero_iff] at hc
    have h1 := ih₁ hrep.1 (Multiset.card_eq_zero.mp hc.1)
    have h2 := ih₂ hrep.2 (Multiset.card_eq_zero.mp hc.2)
    exact .trans (.par_congr h1 h2) (.par_zero .zero)
  | new a P₁ ih =>
    simp only [piHasRep_new] at hrep
    simp only [piVisibleAtoms_new] at hvis
    exact .trans (.new_congr (ih hrep hvis)) (.scope_zero a)
  | rep _ => simp at hrep

private theorem piVisibleAtoms_par_eq_singleton {B : Finset Name} {P₁ P₂ : PiProc Name}
    {a : Option (PiAtomQ Name)} (hvis : piVisibleAtoms B (.par P₁ P₂) = {a}) :
    (piVisibleAtoms B P₁ = 0 ∧ piVisibleAtoms B P₂ = {a}) ∨
    (piVisibleAtoms B P₂ = 0 ∧ piVisibleAtoms B P₁ = {a}) := by
  simp only [piVisibleAtoms_par] at hvis
  have hc := congrArg Multiset.card hvis
  simp only [Multiset.card_add, Multiset.card_singleton] at hc
  by_cases h1 : (piVisibleAtoms B P₁).card = 0
  · have hz1 : piVisibleAtoms B P₁ = 0 := Multiset.card_eq_zero.mp h1
    rw [hz1, zero_add] at hvis
    exact Or.inl ⟨hz1, hvis⟩
  · have hz2 : piVisibleAtoms B P₂ = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hz2, add_zero] at hvis
    exact Or.inr ⟨hz2, hvis⟩

/-- A `rep`-free process whose visible atoms form `{some (.out x v)}` is structurally congruent
to `x!(v)`. -/
theorem piStructCong_out_of_visibleAtoms_singleton {B : Finset Name} {x v : Name}
    {P : PiProc Name} (hrep : piHasRep P = false)
    (hvis : piVisibleAtoms B P = {some (.out x v)}) :
    PiStructCong P (.output x v) := by
  induction P generalizing B with
  | zero => simp at hvis
  | output a b =>
    rw [piVisibleAtoms_output] at hvis
    split_ifs at hvis
    · have hm := Multiset.mem_singleton.mp (by rw [← hvis]; exact Multiset.mem_singleton_self _)
      cases hm
    · have hm := Multiset.mem_singleton.mp (by rw [← hvis]; exact Multiset.mem_singleton_self _)
      injection hm with h'; injection h' with hxa hvb
      subst hxa; subst hvb
      exact .refl _
  | input _ _ _ _ =>
    rw [piVisibleAtoms_input] at hvis
    split_ifs at hvis <;>
      (have hm := Multiset.mem_singleton.mp (by rw [← hvis]; exact Multiset.mem_singleton_self _);
       cases hm)
  | par P₁ P₂ ih₁ ih₂ =>
    simp only [piHasRep_par, Bool.or_eq_false_iff] at hrep
    rcases piVisibleAtoms_par_eq_singleton hvis with ⟨hz1, hv2⟩ | ⟨hz2, hv1⟩
    · exact .trans (.par_congr (piStructCong_zero_of_visibleAtoms_zero hrep.1 hz1)
        (ih₂ hrep.2 hv2)) (.zero_par _)
    · exact .trans (.par_congr (ih₁ hrep.1 hv1)
        (piStructCong_zero_of_visibleAtoms_zero hrep.2 hz2)) (.par_zero _)
  | new a P₁ ih =>
    simp only [piHasRep_new] at hrep
    simp only [piVisibleAtoms_new] at hvis
    have hcong := ih hrep hvis
    have hnot := piNotMem_of_mem_visibleAtoms_out (hvis ▸ Multiset.mem_singleton_self _)
    have haOut : a ∉ piFreeNames (.output x v) := by
      simp only [piFreeNames_output, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hnot.1 (h ▸ Finset.mem_insert_self a B),
             fun h ↦ hnot.2.1 (h ▸ Finset.mem_insert_self a B)⟩
    refine .trans (.new_congr hcong) ?_
    refine .trans (.new_congr (.symm (.par_zero _))) ?_
    refine .trans (.symm (.scope_extr haOut)) ?_
    exact .trans (.par_congr (.refl _) (.scope_zero a)) (.par_zero _)
  | rep _ => simp at hrep

/-- A `rep`-free process whose visible atoms form `{some (.inp x ⟦I⟧)}` is structurally congruent
to `I`. -/
theorem piStructCong_inp_of_visibleAtoms_singleton {B : Finset Name} {x : Name}
    {I P : PiProc Name} (hrep : piHasRep P = false)
    (hvis : piVisibleAtoms B P = {some (.inp x (toPiProcQ I))}) :
    PiStructCong P I := by
  induction P generalizing B with
  | zero => simp at hvis
  | output _ _ =>
    rw [piVisibleAtoms_output] at hvis
    split_ifs at hvis <;>
      (have hm := Multiset.mem_singleton.mp (by rw [← hvis]; exact Multiset.mem_singleton_self _);
       cases hm)
  | input y a A _ =>
    rw [piVisibleAtoms_input] at hvis
    split_ifs at hvis
    · have hm := Multiset.mem_singleton.mp (by rw [← hvis]; exact Multiset.mem_singleton_self _)
      injection hm with h'; injection h' with _ hQ
      exact toPiProcQ_exact hQ
    · have hm := Multiset.mem_singleton.mp (by rw [← hvis]; exact Multiset.mem_singleton_self _)
      cases hm
  | par P₁ P₂ ih₁ ih₂ =>
    simp only [piHasRep_par, Bool.or_eq_false_iff] at hrep
    rcases piVisibleAtoms_par_eq_singleton hvis with ⟨hz1, hv2⟩ | ⟨hz2, hv1⟩
    · exact .trans (.par_congr (piStructCong_zero_of_visibleAtoms_zero hrep.1 hz1)
        (ih₂ hrep.2 hv2)) (.zero_par _)
    · exact .trans (.par_congr (ih₁ hrep.1 hv1)
        (piStructCong_zero_of_visibleAtoms_zero hrep.2 hz2)) (.par_zero _)
  | new a P₁ ih =>
    simp only [piHasRep_new] at hrep
    simp only [piVisibleAtoms_new] at hvis
    have hcong := ih hrep hvis
    have haI : a ∉ piFreeNames I := by
      have hno : none ∉ piVisibleAtoms (insert a B) P₁ := by rw [hvis]; simp
      rcases piStructCong_strip_new_of_no_none hrep hno with ⟨S, hPS, _, hdS, _⟩
      have hSI : PiStructCong S I := .trans (.symm hPS) hcong
      rw [← piStructCong_freeNames hSI]
      exact (Finset.disjoint_insert_right.1 hdS).1
    refine .trans (.new_congr hcong) ?_
    refine .trans (.new_congr (.symm (.par_zero _))) ?_
    refine .trans (.symm (.scope_extr haI)) ?_
    exact .trans (.par_congr (.refl _) (.scope_zero a)) (.par_zero _)
  | rep _ => simp at hrep

private theorem piVisibleAtoms_zero_of_zero_other {C D : Finset Name} {Q : PiProc Name}
    (hrq : piHasRep Q = false) (hq : piVisibleAtoms C Q = 0) :
    piVisibleAtoms D Q = 0 := by
  induction Q generalizing C D with
  | zero => simp
  | output _ _ => rw [piVisibleAtoms_output] at hq; split_ifs at hq <;> simp at hq
  | input _ _ _ _ => rw [piVisibleAtoms_input] at hq; split_ifs at hq <;> simp at hq
  | par Q₁ Q₂ ih₁ ih₂ =>
    simp only [piHasRep_par, Bool.or_eq_false_iff] at hrq
    simp only [piVisibleAtoms_par] at hq ⊢
    have hcq := congrArg Multiset.card hq
    simp only [Multiset.card_add, Multiset.card_zero, Nat.add_eq_zero_iff] at hcq
    simp [ih₁ hrq.1 (Multiset.card_eq_zero.mp hcq.1), ih₂ hrq.2 (Multiset.card_eq_zero.mp hcq.2)]
  | new _ _ ihQ =>
    simp only [piHasRep_new] at hrq
    simp only [piVisibleAtoms_new] at hq ⊢
    exact ihQ hrq hq
  | rep _ => simp at hrq

private theorem piVisibleAtoms_replaceFree_of_zero {B : Finset Name} {z y : Name}
    {R : PiProc Name} (hr : piHasRep R = false) (h : piVisibleAtoms B R = 0) :
    piVisibleAtoms B (piReplaceFree z y R) = 0 := by
  induction R generalizing B with
  | zero => simp
  | output _ _ => rw [piVisibleAtoms_output] at h; split_ifs at h <;> simp at h
  | input _ _ _ _ => rw [piVisibleAtoms_input] at h; split_ifs at h <;> simp at h
  | par R₁ R₂ ih₁ ih₂ =>
    simp only [piHasRep_par, Bool.or_eq_false_iff] at hr
    simp only [piVisibleAtoms_par] at h
    have hc := congrArg Multiset.card h
    simp only [Multiset.card_add, Multiset.card_zero, Nat.add_eq_zero_iff] at hc
    simp [ih₁ hr.1 (Multiset.card_eq_zero.mp hc.1), ih₂ hr.2 (Multiset.card_eq_zero.mp hc.2)]
  | new u R₁ ihR =>
    simp only [piHasRep_new] at hr
    simp only [piVisibleAtoms_new] at h
    rw [piReplaceFree_new]
    split_ifs
    · simp only [piVisibleAtoms_new]; exact h
    · simp only [piVisibleAtoms_new]; exact ihR hr h
  | rep _ => simp at hr

private theorem piVisibleAtoms_eq_zero_of_replaceFree_zero {B : Finset Name} {z y : Name}
    {R : PiProc Name} (hr : piHasRep R = false)
    (h : piVisibleAtoms B (piReplaceFree z y R) = 0) :
    piVisibleAtoms B R = 0 := by
  induction R generalizing B with
  | zero => simp
  | output _ _ =>
    simp only [piReplaceFree_output] at h
    rw [piVisibleAtoms_output] at h; split_ifs at h <;> simp at h
  | input w _ _ _ =>
    rw [piReplaceFree_input] at h
    by_cases hw : w = y
    · simp only [hw, ↓reduceIte] at h
      rw [piVisibleAtoms_input] at h; split_ifs at h <;> simp at h
    · simp only [hw, ↓reduceIte] at h
      rw [piVisibleAtoms_input] at h; split_ifs at h <;> simp at h
  | par R₁ R₂ ih₁ ih₂ =>
    simp only [piHasRep_par, Bool.or_eq_false_iff] at hr
    simp only [piReplaceFree_par, piVisibleAtoms_par] at h ⊢
    have hc := congrArg Multiset.card h
    simp only [Multiset.card_add, Multiset.card_zero, Nat.add_eq_zero_iff] at hc
    simp [ih₁ hr.1 (Multiset.card_eq_zero.mp hc.1), ih₂ hr.2 (Multiset.card_eq_zero.mp hc.2)]
  | new u R₁ ihR =>
    simp only [piHasRep_new] at hr
    rw [piReplaceFree_new] at h
    split_ifs at h
    · exact h
    · simp only [piVisibleAtoms_new] at h ⊢
      exact ihR hr h
  | rep _ => simp at hr

private theorem piVisibleAtoms_subst_of_zero {fresh : Finset Name → Name}
    {B : Finset Name} {v y : Name} {P : PiProc Name}
    (hrep : piHasRep P = false) (hvis : piVisibleAtoms B P = 0) :
    piVisibleAtoms B (piSubst fresh v y P) = 0 := by
  induction hsz : piProcSize P using Nat.strong_induction_on generalizing P B with
  | _ n ih =>
    cases P with
    | zero => simp
    | output _ _ => rw [piVisibleAtoms_output] at hvis; split_ifs at hvis <;> simp at hvis
    | input _ _ _ => rw [piVisibleAtoms_input] at hvis; split_ifs at hvis <;> simp at hvis
    | par P₁ P₂ =>
      simp only [piProcSize_par] at hsz
      simp only [piHasRep_par, Bool.or_eq_false_iff] at hrep
      simp only [piVisibleAtoms_par] at hvis
      have hc := congrArg Multiset.card hvis
      simp only [Multiset.card_add, Multiset.card_zero, Nat.add_eq_zero_iff] at hc
      simp [ih _ (by omega) hrep.1 (Multiset.card_eq_zero.mp hc.1) rfl,
        ih _ (by omega) hrep.2 (Multiset.card_eq_zero.mp hc.2) rfl]
    | new a P₁ =>
      simp only [piProcSize_new] at hsz
      simp only [piHasRep_new] at hrep
      simp only [piVisibleAtoms_new] at hvis
      rw [piSubst_new]
      by_cases h1 : a = y ∨ y ∉ piFreeNames P₁
      · simp only [h1, ↓reduceIte, piVisibleAtoms_new]; exact hvis
      · by_cases h2 : a = v
        · simp only [h1, ↓reduceIte]
          simp only [h2, ↓reduceIte, piVisibleAtoms_new]
          have h0 : piVisibleAtoms (insert (fresh (piAllNames P₁ ∪ {v, y, v})) B)
              (piReplaceFree (fresh (piAllNames P₁ ∪ {v, y, v})) v P₁) = 0 :=
            piVisibleAtoms_replaceFree_of_zero hrep (piVisibleAtoms_zero_of_zero_other hrep hvis)
          exact ih _ (by rw [piProcSize_replaceFree]; omega)
            (by rw [piHasRep_replaceFree]; exact hrep) h0 rfl
        · simp only [h1, ↓reduceIte]
          simp only [h2, ↓reduceIte, piVisibleAtoms_new]
          exact ih _ (by omega) hrep hvis rfl
    | rep _ => simp at hrep

private theorem piVisibleAtoms_subst_of_single_out {fresh : Finset Name → Name}
    (hfresh : ∀ S, fresh S ∉ S) {B : Finset Name} {v y u w : Name} {P : PiProc Name}
    (hrep : piHasRep P = false) (hvB : v ∉ B)
    (hvis : piVisibleAtoms B P = {some (.out u w)}) :
    piVisibleAtoms B (piSubst fresh v y P) =
      {some (.out (if u = y then v else u) (if w = y then v else w))} := by
  induction hsz : piProcSize P using Nat.strong_induction_on generalizing P B with
  | _ n ih =>
    cases P with
    | zero => simp at hvis
    | output a b =>
      rw [piVisibleAtoms_output] at hvis
      split_ifs at hvis with hB
      · have hm := Multiset.mem_singleton.mp (by rw [← hvis]; exact Multiset.mem_singleton_self _)
        cases hm
      · have hm := Multiset.mem_singleton.mp (by rw [← hvis]; exact Multiset.mem_singleton_self _)
        injection hm with h'; injection h' with hua hwb
        subst hua; subst hwb
        push Not at hB
        have h1 : (if a = y then v else a) ∉ B := by split_ifs <;> [exact hvB; exact hB.1]
        have h2 : (if b = y then v else b) ∉ B := by split_ifs <;> [exact hvB; exact hB.2]
        rw [piSubst_output, piVisibleAtoms_output]
        simp [h1, h2]
    | input _ _ _ =>
      rw [piVisibleAtoms_input] at hvis
      split_ifs at hvis <;>
        (have hm := Multiset.mem_singleton.mp (by rw [← hvis]; exact Multiset.mem_singleton_self _);
         cases hm)
    | par P₁ P₂ =>
      simp only [piProcSize_par] at hsz
      simp only [piHasRep_par, Bool.or_eq_false_iff] at hrep
      rcases piVisibleAtoms_par_eq_singleton hvis with ⟨hz1, hv2⟩ | ⟨hz2, hv1⟩
      · simp [piVisibleAtoms_subst_of_zero hrep.1 hz1, ih _ (by omega) hrep.2 hvB hv2 rfl]
      · simp [piVisibleAtoms_subst_of_zero hrep.2 hz2, ih _ (by omega) hrep.1 hvB hv1 rfl]
    | new a P₁ =>
      simp only [piProcSize_new] at hsz
      simp only [piHasRep_new] at hrep
      simp only [piVisibleAtoms_new] at hvis
      have hnot := piNotMem_of_mem_visibleAtoms_out (hvis ▸ Multiset.mem_singleton_self _)
      simp only [Finset.mem_insert, not_or] at hnot
      rw [piSubst_new]
      by_cases h1 : a = y ∨ y ∉ piFreeNames P₁
      · simp only [h1, ↓reduceIte, piVisibleAtoms_new]
        rcases h1 with rfl | hyP
        · simp [hnot.1.1, hnot.2.1.1, hvis]
        · have huy : u ≠ y := fun h ↦ hyP (h ▸ hnot.2.2.1)
          have hwy : w ≠ y := fun h ↦ hyP (h ▸ hnot.2.2.2)
          simp [huy, hwy, hvis]
      · by_cases h2 : a = v
        · simp only [h1, ↓reduceIte]
          simp only [h2, ↓reduceIte, piVisibleAtoms_new]
          set w' := fresh (piAllNames P₁ ∪ {v, y, v})
          have hw'_not : w' ∉ piAllNames P₁ ∪ {v, y, v} := hfresh _
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw'_not
          have hrep' : piHasRep (piReplaceFree w' v P₁) = false := by
            rw [piHasRep_replaceFree]; exact hrep
          have hvB' : v ∉ insert w' B := by simp [Ne.symm hw'_not.2.1, hvB]
          have hvis' :
              piVisibleAtoms (insert w' B) (piReplaceFree w' v P₁) = {some (.out u w)} := by
            rw [piVisibleAtoms_replaceFree_bound_any hw'_not.1, ← h2, hvis]
          exact ih _ (by rw [piProcSize_replaceFree]; omega) hrep' hvB' hvis' rfl
        · simp only [h1, ↓reduceIte]
          simp only [h2, ↓reduceIte, piVisibleAtoms_new]
          have hvB' : v ∉ insert a B := by simp [Ne.symm h2, hvB]
          exact ih _ (by omega) hrep hvB' hvis rfl
    | rep _ => simp at hrep

private theorem piVisibleAtoms_replaceFree_of_single_out {B : Finset Name} {z y u w : Name}
    {P : PiProc Name} (hrep : piHasRep P = false) (hz : z ∉ piAllNames P) (hzB : z ∉ B)
    (hvis : piVisibleAtoms B P = {some (.out u w)}) :
    piVisibleAtoms B (piReplaceFree z y P) =
      {some (.out (if u = y then z else u) (if w = y then z else w))} := by
  induction P generalizing B with
  | zero => simp at hvis
  | output a b =>
    rw [piVisibleAtoms_output] at hvis
    split_ifs at hvis with hB
    · have hm := Multiset.mem_singleton.mp (by rw [← hvis]; exact Multiset.mem_singleton_self _)
      cases hm
    · have hm := Multiset.mem_singleton.mp (by rw [← hvis]; exact Multiset.mem_singleton_self _)
      injection hm with h'; injection h' with hua hwb
      subst hua; subst hwb
      push Not at hB
      have h1 : (if a = y then z else a) ∉ B := by split_ifs <;> [exact hzB; exact hB.1]
      have h2 : (if b = y then z else b) ∉ B := by split_ifs <;> [exact hzB; exact hB.2]
      rw [piReplaceFree_output, piVisibleAtoms_output]
      simp [h1, h2]
  | input _ _ _ _ =>
    rw [piVisibleAtoms_input] at hvis
    split_ifs at hvis <;>
      (have hm := Multiset.mem_singleton.mp (by rw [← hvis]; exact Multiset.mem_singleton_self _);
       cases hm)
  | par P₁ P₂ ih₁ ih₂ =>
    simp only [piAllNames_par, Finset.mem_union, not_or] at hz
    simp only [piHasRep_par, Bool.or_eq_false_iff] at hrep
    rcases piVisibleAtoms_par_eq_singleton hvis with ⟨hz1, hv2⟩ | ⟨hz2, hv1⟩
    · simp [piVisibleAtoms_replaceFree_of_zero hrep.1 hz1, ih₂ hrep.2 hz.2 hzB hv2]
    · simp [piVisibleAtoms_replaceFree_of_zero hrep.2 hz2, ih₁ hrep.1 hz.1 hzB hv1]
  | new a P₁ ih =>
    simp only [piAllNames_new, Finset.mem_insert, not_or] at hz
    simp only [piHasRep_new] at hrep
    simp only [piVisibleAtoms_new] at hvis
    have hnot := piNotMem_of_mem_visibleAtoms_out (hvis ▸ Multiset.mem_singleton_self _)
    simp only [Finset.mem_insert, not_or] at hnot
    rw [piReplaceFree_new]
    by_cases hay : a = y
    · subst hay
      simp only [↓reduceIte, piVisibleAtoms_new, hnot.1.1, hnot.2.1.1, hvis]
    · simp only [hay, ↓reduceIte, piVisibleAtoms_new]
      exact ih hrep hz.2 (by simp [hz.1, hzB]) hvis
  | rep _ => simp at hrep

private theorem piVisibleAtoms_replaceFree_single_out_rev {B : Finset Name} {z y u' w' : Name}
    {P : PiProc Name} (hrep : piHasRep P = false) (hz : z ∉ piAllNames P)
    (hzB : z ∉ B) (hyB : y ∉ B)
    (hvis : piVisibleAtoms B (piReplaceFree z y P) = {some (.out u' w')}) :
    (u' ≠ z → u' ≠ y) ∧ (w' ≠ z → w' ≠ y) ∧
      piVisibleAtoms B P =
        {some (.out (if u' = z then y else u') (if w' = z then y else w'))} := by
  induction P generalizing B with
  | zero => simp at hvis
  | output a b =>
    simp only [piAllNames_output, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rw [piReplaceFree_output, piVisibleAtoms_output] at hvis
    by_cases hB : (if a = y then z else a) ∈ B ∨ (if b = y then z else b) ∈ B
    · simp only [hB, ↓reduceIte] at hvis
      have hm := Multiset.mem_singleton.mp (by rw [← hvis]; exact Multiset.mem_singleton_self _)
      cases hm
    · simp only [hB, ↓reduceIte] at hvis
      have hm := Multiset.mem_singleton.mp (by rw [← hvis]; exact Multiset.mem_singleton_self _)
      injection hm with h'; injection h' with hua hwb
      push Not at hB
      have haB : a ∉ B := by
        by_cases hay : a = y
        · exact hay ▸ hyB
        · simpa [hay] using hB.1
      have hbB : b ∉ B := by
        by_cases hby : b = y
        · exact hby ▸ hyB
        · simpa [hby] using hB.2
      have ha_eq : (if u' = z then y else u') = a := by
        rw [← hua]
        by_cases hay : a = y
        · subst hay; simp
        · simp [hay, Ne.symm hz.1]
      have hb_eq : (if w' = z then y else w') = b := by
        rw [← hwb]
        by_cases hby : b = y
        · subst hby; simp
        · simp [hby, Ne.symm hz.2]
      refine ⟨?_, ?_, ?_⟩
      · intro huz; rw [← hua] at huz ⊢
        by_cases hay : a = y
        · exfalso; exact huz (by simp [hay])
        · simp [hay]
      · intro hwz; rw [← hwb] at hwz ⊢
        by_cases hby : b = y
        · exfalso; exact hwz (by simp [hby])
        · simp [hby]
      · rw [ha_eq, hb_eq, piVisibleAtoms_output]
        simp [haB, hbB]
  | input w a A _ =>
    rw [piReplaceFree_input] at hvis
    by_cases hwy : w = y
    · simp only [hwy, ↓reduceIte] at hvis
      rw [piVisibleAtoms_input] at hvis
      split_ifs at hvis <;>
        (have hm := Multiset.mem_singleton.mp (by rw [← hvis]; exact Multiset.mem_singleton_self _);
         cases hm)
    · simp only [hwy, ↓reduceIte] at hvis
      rw [piVisibleAtoms_input] at hvis
      split_ifs at hvis <;>
        (have hm := Multiset.mem_singleton.mp (by rw [← hvis]; exact Multiset.mem_singleton_self _);
         cases hm)
  | par P₁ P₂ ih₁ ih₂ =>
    simp only [piAllNames_par, Finset.mem_union, not_or] at hz
    simp only [piHasRep_par, Bool.or_eq_false_iff] at hrep
    rw [piReplaceFree_par] at hvis
    rcases piVisibleAtoms_par_eq_singleton hvis with ⟨hz1, hv2⟩ | ⟨hz2, hv1⟩
    · rcases ih₂ hrep.2 hz.2 hzB hyB hv2 with ⟨h1', h2', hv₂⟩
      exact ⟨h1', h2', by simp [piVisibleAtoms_eq_zero_of_replaceFree_zero hrep.1 hz1, hv₂]⟩
    · rcases ih₁ hrep.1 hz.1 hzB hyB hv1 with ⟨h1', h2', hv₁⟩
      exact ⟨h1', h2', by simp [piVisibleAtoms_eq_zero_of_replaceFree_zero hrep.2 hz2, hv₁]⟩
  | new a P₁ ih =>
    simp only [piAllNames_new, Finset.mem_insert, not_or] at hz
    simp only [piHasRep_new] at hrep
    rw [piReplaceFree_new] at hvis
    by_cases hay : a = y
    · subst hay
      simp only [↓reduceIte, piVisibleAtoms_new] at hvis ⊢
      have hnot := piNotMem_of_mem_visibleAtoms_out (hvis ▸ Multiset.mem_singleton_self _)
      simp only [Finset.mem_insert, not_or] at hnot
      have huz : u' ≠ z := fun h ↦ hz.2 (piFreeNames_subset_allNames P₁ (h ▸ hnot.2.2.1))
      have hwz : w' ≠ z := fun h ↦ hz.2 (piFreeNames_subset_allNames P₁ (h ▸ hnot.2.2.2))
      exact ⟨fun _ ↦ hnot.1.1, fun _ ↦ hnot.2.1.1, by simp [huz, hwz, hvis]⟩
    · simp only [hay, ↓reduceIte, piVisibleAtoms_new] at hvis ⊢
      exact ih hrep hz.2 (by simp [hz.1, hzB]) (by simp [Ne.symm hay, hyB]) hvis
  | rep _ => simp at hrep

private def piUniqueInput (B : Finset Name) : PiProc Name → Option (Name × Name × PiProc Name)
  | .input y x body =>
    if Disjoint (piFreeNames (.input y x body)) B then some (y, x, body) else none
  | .new a P => piUniqueInput (insert a B) P
  | .par P Q =>
    if (piVisibleAtoms B P).card = 0 then piUniqueInput B Q
    else if (piVisibleAtoms B Q).card = 0 then piUniqueInput B P
    else none
  | _ => none

private theorem piUniqueInput_eq_none_of_card_zero {B : Finset Name} {P : PiProc Name}
    (h : (piVisibleAtoms B P).card = 0) : piUniqueInput B P = none := by
  induction P generalizing B with
  | zero => rfl
  | output _ _ => rfl
  | input y x body _ =>
    rw [piVisibleAtoms_input] at h
    split_ifs at h <;> simp at h
  | new a P ih =>
    simp only [piVisibleAtoms_new] at h
    exact ih h
  | par P Q ihP ihQ =>
    simp only [piVisibleAtoms_par, Multiset.card_add, Nat.add_eq_zero_iff] at h
    simp [piUniqueInput, h.1, ihQ h.2]
  | rep _ => rfl

private theorem piUniqueInput_insert_of_not_mem {B : Finset Name} {x : Name} {P : PiProc Name}
    (hx : x ∉ piFreeNames P) : piUniqueInput (insert x B) P = piUniqueInput B P := by
  induction P generalizing B with
  | zero => rfl
  | output _ _ => rfl
  | input y a body _ =>
    simp only [piUniqueInput]
    have hdisj : Disjoint (piFreeNames (.input y a body)) (insert x B) ↔
        Disjoint (piFreeNames (.input y a body)) B := by
      rw [Finset.disjoint_insert_right]; exact and_iff_right hx
    simp only [hdisj]
  | new w P ih =>
    simp only [piFreeNames_new, Finset.mem_erase, not_and] at hx
    by_cases hxw : x = w
    · subst hxw
      simp only [piUniqueInput]
      congr 1; ext a; simp [Finset.mem_insert]
    · simp only [piUniqueInput]
      rw [Finset.insert_comm w x B]
      exact ih (hx hxw)
  | par P Q ihP ihQ =>
    simp only [piFreeNames_par, Finset.mem_union, not_or] at hx
    simp only [piUniqueInput, piVisibleAtoms_insert_of_not_mem hx.1,
      piVisibleAtoms_insert_of_not_mem hx.2, ihP hx.1, ihQ hx.2]
  | rep _ => rfl

private theorem piUniqueInput_replaceFree_bound {B : Finset Name} {y z : Name}
    {P : PiProc Name} (hz : z ∉ piAllNames P) (hzB : z ∉ B) :
    piUniqueInput (insert z B) (piReplaceFree z y P) = piUniqueInput (insert y B) P := by
  induction P generalizing B with
  | zero => simp [piUniqueInput]
  | output _ _ => simp [piUniqueInput]
  | input w a body _ =>
    simp only [piAllNames_input, Finset.mem_insert, not_or] at hz
    have hfn := piFreeNames_replaceFree_fresh (z := z) (y := y) (P := .input w a body)
      (by simp [hz.1, hz.2.1, hz.2.2])
    have hdisj : Disjoint (piFreeNames (piReplaceFree z y (.input w a body))) (insert z B) ↔
        Disjoint (piFreeNames (.input w a body)) (insert y B) := by
      rw [Finset.disjoint_insert_right, Finset.disjoint_insert_right]
      constructor
      · rintro ⟨hznot, hB⟩
        have hy_not : y ∉ piFreeNames (.input w a body) := fun hyin ↦
          hznot (piMem_freeNames_replaceFree hyin (by simp [hz.1, hz.2.1, hz.2.2]))
        refine ⟨hy_not, ?_⟩
        rw [Finset.disjoint_left] at hB ⊢
        intro u hu
        have hu_er : u ∈ (piFreeNames (.input w a body)).erase y :=
          Finset.mem_erase.2 ⟨fun h ↦ hy_not (h ▸ hu), hu⟩
        rw [← hfn] at hu_er
        exact hB (Finset.mem_erase.1 hu_er).2
      · rintro ⟨hynot, hB⟩
        rw [piReplaceFree_of_not_mem_freeNames z y hynot]
        refine ⟨fun hz' ↦ ?_, hB⟩
        have hall := piFreeNames_subset_allNames (.input w a body) hz'
        simp [hz.1, hz.2.1, hz.2.2] at hall
    by_cases h1 : Disjoint (piFreeNames (piReplaceFree z y (.input w a body))) (insert z B)
    · have h2 : Disjoint (piFreeNames (.input w a body)) (insert y B) := hdisj.1 h1
      have hynot : y ∉ piFreeNames (.input w a body) := (Finset.disjoint_insert_right.1 h2).1
      have hrep_eq := piReplaceFree_of_not_mem_freeNames z y hynot
      rw [hrep_eq] at h1 ⊢
      simp only [piUniqueInput, h1, h2, ↓reduceIte]
    · have h2 : ¬ Disjoint (piFreeNames (.input w a body)) (insert y B) := fun h ↦ h1 (hdisj.2 h)
      simp only [piUniqueInput, h2, ↓reduceIte]
      rw [piReplaceFree_input] at h1 ⊢
      by_cases hwy : w = y
      · simp only [hwy, ↓reduceIte] at h1 ⊢
        simp only [piUniqueInput, h1, ↓reduceIte]
      · simp only [hwy, ↓reduceIte] at h1 ⊢
        simp only [piUniqueInput, h1, ↓reduceIte]
  | par P Q ihP ihQ =>
    simp only [piAllNames_par, Finset.mem_union, not_or] at hz
    simp only [piReplaceFree_par, piUniqueInput, piVisibleAtoms_replaceFree_bound_any hz.1,
      piVisibleAtoms_replaceFree_bound_any hz.2, ihP hz.1 hzB, ihQ hz.2 hzB]
  | new w P ih =>
    simp only [piAllNames_new, Finset.mem_insert, not_or] at hz
    rw [piReplaceFree_new]
    by_cases hwy : w = y
    · subst hwy
      simp only [↓reduceIte, piUniqueInput]
      have hzP : z ∉ piFreeNames P := fun h ↦ hz.2 (piFreeNames_subset_allNames P h)
      rw [Finset.insert_comm w z B, piUniqueInput_insert_of_not_mem hzP]
      congr 1; ext a; simp [Finset.mem_insert]
    · simp only [hwy, ↓reduceIte, piUniqueInput]
      rw [Finset.insert_comm w z B, Finset.insert_comm w y B]
      exact ih hz.2 (by simp [hz.1, hzB])
  | rep _ => simp [piUniqueInput]

private theorem piUniqueInput_replaceFree_bound_any {B : Finset Name} {y z : Name}
    {R : PiProc Name} (hz : z ∉ piAllNames R) :
    piUniqueInput (insert z B) (piReplaceFree z y R) = piUniqueInput (insert y B) R := by
  by_cases hzB : z ∉ B
  · exact piUniqueInput_replaceFree_bound hz hzB
  · push Not at hzB
    let B' := B.erase z
    have hzB' : z ∉ B' := Finset.notMem_erase z B
    have h1 : insert z B' = insert z B := by ext a; simp [B', Finset.mem_insert]
    rw [← h1, piUniqueInput_replaceFree_bound hz hzB']
    have hzR : z ∉ piFreeNames R := fun h ↦ hz (piFreeNames_subset_allNames R h)
    have h3 : insert y B = insert z (insert y B') := by
      ext a; simp only [B', Finset.mem_insert, Finset.mem_erase]
      by_cases haz : a = z
      · subst haz; simp [hzB]
      · tauto
    rw [h3, piUniqueInput_insert_of_not_mem hzR]

private theorem piStructCong_uniqueInput_prop {Pred : Name → Name → PiProc Name → Prop}
    (hCong : ∀ {y x B₁ B₂}, PiStructCong B₁ B₂ → (Pred y x B₁ ↔ Pred y x B₂))
    (hAlpha : ∀ {y z x B₀}, z ∉ piAllNames B₀ → (Pred y x B₀ ↔ Pred z x (piReplaceFree z y B₀)))
    {P Q : PiProc Name} (h : PiStructCong P Q) (hrep : piHasRep P = false) :
    ∀ B : Finset Name,
      (∀ y x body, piUniqueInput B P = some (y, x, body) → Pred y x body) ↔
      (∀ y x body, piUniqueInput B Q = some (y, x, body) → Pred y x body) := by
  induction h with
  | refl _ => intro _; exact Iff.rfl
  | symm h' ih => intro B; exact (ih (by rwa [piStructCong_hasRep h']) B).symm
  | trans h₁ _ ih₁ ih₂ =>
    intro B; exact (ih₁ hrep B).trans (ih₂ (by rwa [← piStructCong_hasRep h₁]) B)
  | par_comm A C =>
    intro B
    have heq : piUniqueInput B (.par A C) = piUniqueInput B (.par C A) := by
      simp only [piUniqueInput]
      by_cases hA : (piVisibleAtoms B A).card = 0 <;> by_cases hC : (piVisibleAtoms B C).card = 0
      · simp [hA, hC, piUniqueInput_eq_none_of_card_zero hA, piUniqueInput_eq_none_of_card_zero hC]
      · simp [hA, hC]
      · simp [hA, hC]
      · simp [hA, hC]
    rw [heq]
  | par_assoc A C D =>
    intro B
    have heq : piUniqueInput B (.par (.par A C) D) = piUniqueInput B (.par A (.par C D)) := by
      simp only [piUniqueInput, piVisibleAtoms_par, Multiset.card_add, Nat.add_eq_zero_iff]
      by_cases hA : (piVisibleAtoms B A).card = 0 <;>
      by_cases hC : (piVisibleAtoms B C).card = 0 <;>
      by_cases hD : (piVisibleAtoms B D).card = 0 <;>
      simp [hA, hC, hD]
    rw [heq]
  | par_zero A =>
    intro B
    have heq : piUniqueInput B (.par A .zero) = piUniqueInput B A := by
      simp only [piUniqueInput, piVisibleAtoms_zero, Multiset.card_zero, ↓reduceIte]
      split_ifs with hA
      · exact (piUniqueInput_eq_none_of_card_zero hA).symm
      · rfl
    rw [heq]
  | scope_zero _ => intro _; exact Iff.rfl
  | scope_idem _ _ => intro B; simp only [piUniqueInput, Finset.insert_idem]
  | scope_swap x y _ => intro B; simp only [piUniqueInput, Finset.insert_comm x y B]
  | @scope_extr x A C hx =>
    intro B
    simp only [piUniqueInput, piVisibleAtoms_new, piVisibleAtoms_insert_of_not_mem hx,
      piUniqueInput_insert_of_not_mem hx]
  | rep_unfold _ => simp at hrep
  | alpha_input hz =>
    intro B
    simp only [piUniqueInput, piFreeNames_input, piFreeNames_replaceFree_fresh hz]
    split_ifs
    · simp only [Option.some.injEq, Prod.mk.injEq]
      constructor <;> intro h y x body ⟨rfl, rfl, rfl⟩
      · exact (hAlpha hz).1 (h _ _ _ ⟨rfl, rfl, rfl⟩)
      · exact (hAlpha hz).2 (h _ _ _ ⟨rfl, rfl, rfl⟩)
    · exact Iff.rfl
  | alpha_new hz =>
    intro B
    simp only [piUniqueInput, piUniqueInput_replaceFree_bound_any hz]
  | par_congr hA hC ihA ihC =>
    intro B
    simp only [piHasRep_par, Bool.or_eq_false_iff] at hrep
    simp only [piUniqueInput, piStructCong_visibleAtoms hA hrep.1 B,
      piStructCong_visibleAtoms hC hrep.2 B]
    split_ifs
    · exact ihC hrep.2 B
    · exact ihA hrep.1 B
    · exact Iff.rfl
  | input_congr hP _ =>
    intro B
    simp only [piUniqueInput, piFreeNames_input, piStructCong_freeNames hP]
    split_ifs
    · simp only [Option.some.injEq, Prod.mk.injEq]
      constructor <;> intro h y x body ⟨rfl, rfl, rfl⟩
      · exact (hCong hP).1 (h _ _ _ ⟨rfl, rfl, rfl⟩)
      · exact (hCong hP).2 (h _ _ _ ⟨rfl, rfl, rfl⟩)
    · exact Iff.rfl
  | new_congr _ ih =>
    intro B
    simp only [piHasRep_new] at hrep
    exact ih hrep (insert _ B)
  | rep_congr _ _ => simp at hrep

private theorem piStructCong_input_single_out_subst {fresh : Finset Name → Name}
    (hfresh : ∀ S, fresh S ∉ S) {y x u w y' x' v : Name} {body' : PiProc Name}
    (hcong : PiStructCong (.input y x (.output u w)) (.input y' x' body')) :
    PiStructCong (piSubst fresh v y' body')
      (.output (if u = y then v else u) (if w = y then v else w)) := by
  let Pred (y₀ _ : Name) (B₀ : PiProc Name) : Prop :=
    piHasRep B₀ = false ∧
    (u ≠ y → u ≠ y₀) ∧ (w ≠ y → w ≠ y₀) ∧
    piVisibleAtoms ∅ B₀ = {some (.out (if u = y then y₀ else u) (if w = y then y₀ else w))}
  have hiff := piStructCong_uniqueInput_prop (Pred := Pred)
    (fun {y₀ x₀ B₁ B₂} hB ↦ by
      simp only [Pred]
      constructor <;> rintro ⟨hr, h1, h2, hv⟩
      · exact ⟨by rwa [← piStructCong_hasRep hB], h1, h2,
          by rwa [← piStructCong_visibleAtoms hB hr ∅]⟩
      · have hr₁ : piHasRep B₁ = false := by rwa [piStructCong_hasRep hB]
        exact ⟨hr₁, h1, h2, by rwa [piStructCong_visibleAtoms hB hr₁ ∅]⟩)
    (fun {y₀ z₀ _ B₀} hz ↦ by
      simp only [Pred]
      constructor
      · rintro ⟨hr, hu, hw, hv⟩
        have hnot := piNotMem_of_mem_visibleAtoms_out (hv ▸ Multiset.mem_singleton_self _)
        have hrep' := piVisibleAtoms_replaceFree_of_single_out (y := y₀) hr hz
          (Finset.notMem_empty z₀) hv
        have huz : u ≠ y → u ≠ z₀ := fun huy hEq ↦ by
          have := hnot.2.2.1
          simp only [huy, ↓reduceIte] at this
          rw [hEq] at this
          exact hz (piFreeNames_subset_allNames B₀ this)
        have hwz : w ≠ y → w ≠ z₀ := fun hwy hEq ↦ by
          have := hnot.2.2.2
          simp only [hwy, ↓reduceIte] at this
          rw [hEq] at this
          exact hz (piFreeNames_subset_allNames B₀ this)
        refine ⟨by rw [piHasRep_replaceFree]; exact hr, huz, hwz, ?_⟩
        rw [hrep']
        by_cases huy : u = y <;> by_cases hwy : w = y
        · simp [huy, hwy]
        · simp [huy, hwy, hw hwy]
        · simp [huy, hwy, hu huy]
        · simp [huy, hwy, hu huy, hw hwy]
      · rintro ⟨hr, huz, hwz, hv⟩
        rw [piHasRep_replaceFree] at hr
        rcases piVisibleAtoms_replaceFree_single_out_rev hr hz (Finset.notMem_empty z₀)
          (Finset.notMem_empty y₀) hv with ⟨h1, h2, h3⟩
        refine ⟨hr, ?_, ?_, ?_⟩
        · intro huy; have := huz huy; simp only [huy, ↓reduceIte] at h1; exact h1 this
        · intro hwy; have := hwz hwy; simp only [hwy, ↓reduceIte] at h2; exact h2 this
        · rw [h3]
          by_cases huy : u = y <;> by_cases hwy : w = y
          · simp [huy, hwy]
          · simp [huy, hwy, hwz hwy]
          · simp [huy, hwy, huz huy]
          · simp [huy, hwy, huz huy, hwz hwy])
    hcong (by simp) ∅
  have hBase : Pred y x (.output u w) := by
    refine ⟨by simp, id, id, ?_⟩
    rw [piVisibleAtoms_output]
    by_cases huy : u = y <;> by_cases hwy : w = y <;> simp [huy, hwy]
  have hRes : Pred y' x' body' :=
    (hiff.1 (fun _ _ _ heq ↦ by
      simp only [piUniqueInput, Finset.disjoint_empty_right, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact hBase)) y' x' body' (by simp [piUniqueInput])
  have hsub := piVisibleAtoms_subst_of_single_out hfresh (v := v) (y := y') hRes.1
    (Finset.notMem_empty v) hRes.2.2.2
  have heq : piVisibleAtoms ∅ (piSubst fresh v y' body') =
      {some (.out (if u = y then v else u) (if w = y then v else w))} := by
    rw [hsub]
    by_cases huy : u = y <;> by_cases hwy : w = y
    · simp [huy, hwy]
    · simp [huy, hwy, hRes.2.2.1 hwy]
    · simp [huy, hwy, hRes.2.1 huy]
    · simp [huy, hwy, hRes.2.1 huy, hRes.2.2.1 hwy]
  exact piStructCong_out_of_visibleAtoms_singleton (by rw [piHasRep_subst]; exact hRes.1) heq

/-- Exact weak `N`-barbed bisimilarity in the asynchronous $\pi$-calculus of the three-stage
communication chain `for(y ← a) b!(y) | for(z ← b) z!(d) | a!(c)` and
`for(y ← a) b!(c) | for(z ← b) z!(d) | a!(c)` whenever `y ≠ b`, `y ≠ c`, and `a ≠ b`, for any
valid fresh-name generator `fresh` and any observation set `N`. -/
theorem pi_chain_bisim {fresh : Finset Name → Name} (hfresh : ∀ S, fresh S ∉ S)
    {y a b c d z : Name}
    (hyb : y ≠ b) (hyc : y ≠ c) (hab : a ≠ b) (N : Set Name) :
    piWeakBarbedBisim fresh N
      (.par (.par (.input y a (.output b y)) (.input z b (.output z d))) (.output a c))
      (.par (.par (.input y a (.output b c)) (.input z b (.output z d))) (.output a c)) := by
  let P₀ : PiProc Name :=
    .par (.par (.input y a (.output b y)) (.input z b (.output z d))) (.output a c)
  let Q₀ : PiProc Name :=
    .par (.par (.input y a (.output b c)) (.input z b (.output z d))) (.output a c)
  let M : PiProc Name := .par (.output b c) (.input z b (.output z d))
  have hP₀_rep : piHasRep P₀ = false := by simp [P₀]
  have hQ₀_rep : piHasRep Q₀ = false := by simp [Q₀]
  have hP₀_step : PiRed fresh P₀ M := by
    have hcomm : PiRed fresh (.par (.input y a (.output b y)) (.output a c)) (.output b c) := by
      have hs : piSubst fresh c y (.output b y) = .output b c := by simp [Ne.symm hyb]
      have hc := PiRed.comm (fresh := fresh) y a c (.output b y)
      rwa [hs] at hc
    have hpar := PiRed.par (Q := .input z b (.output z d)) hcomm
    have hpre : PiStructCong P₀ (.par (.par (.input y a (.output b y)) (.output a c))
        (.input z b (.output z d))) := by
      refine .trans (.par_assoc _ _ _) ?_
      refine .trans (.par_congr (.refl _) (.par_comm _ _)) ?_
      exact .symm (.par_assoc _ _ _)
    exact .equiv hpre hpar (.refl M)
  have hQ₀_step : PiRed fresh Q₀ M := by
    have hcomm : PiRed fresh (.par (.input y a (.output b c)) (.output a c)) (.output b c) := by
      have hs : piSubst fresh c y (.output b c) = .output b c := by simp [Ne.symm hyb, Ne.symm hyc]
      have hc := PiRed.comm (fresh := fresh) y a c (.output b c)
      rwa [hs] at hc
    have hpar := PiRed.par (Q := .input z b (.output z d)) hcomm
    have hpre : PiStructCong Q₀ (.par (.par (.input y a (.output b c)) (.output a c))
        (.input z b (.output z d))) := by
      refine .trans (.par_assoc _ _ _) ?_
      refine .trans (.par_congr (.refl _) (.par_comm _ _)) ?_
      exact .symm (.par_assoc _ _ _)
    exact .equiv hpre hpar (.refl M)
  have hP₀_vis : piVisibleAtoms ∅ P₀ =
      {some (.inp a (toPiProcQ (.input y a (.output b y)))),
       some (.inp b (toPiProcQ (.input z b (.output z d)))),
       some (.out a c)} := by
    simp only [P₀, piVisibleAtoms_par, piVisibleAtoms_input, piVisibleAtoms_output,
      Finset.disjoint_empty_right, Finset.notMem_empty, or_self, ↓reduceIte]
    rfl
  have hQ₀_vis : piVisibleAtoms ∅ Q₀ =
      {some (.inp a (toPiProcQ (.input y a (.output b c)))),
       some (.inp b (toPiProcQ (.input z b (.output z d)))),
       some (.out a c)} := by
    simp only [Q₀, piVisibleAtoms_par, piVisibleAtoms_input, piVisibleAtoms_output,
      Finset.disjoint_empty_right, Finset.notMem_empty, or_self, ↓reduceIte]
    rfl
  have hP₀_only : ∀ {P'}, PiRed fresh P₀ P' → PiStructCong P' M := by
    intro P' hred
    rcases piRed_of_no_none (B := ∅) hP₀_rep (by rw [hP₀_vis]; simp) hred with
      ⟨y', x, v, body, rest, _, hrR, _, _, _, _, hflat, hcong⟩
    rw [hP₀_vis] at hflat
    have hout_mem : some (.out x v) ∈
        ({some (.inp a (toPiProcQ (.input y a (.output b y)))),
          some (.inp b (toPiProcQ (.input z b (.output z d)))),
          some (.out a c)} : Multiset (Option (PiAtomQ Name))) := by
      rw [hflat]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      Option.some.injEq, PiAtomQ.out.injEq] at hout_mem
    rcases hout_mem with h1 | h2 | ⟨hxa, hvc⟩
    · cases h1
    · cases h2
    subst x; subst v
    have hinp_mem : some (.inp a (toPiProcQ (.input y' a body))) ∈
        ({some (.inp a (toPiProcQ (.input y a (.output b y)))),
          some (.inp b (toPiProcQ (.input z b (.output z d)))),
          some (.out a c)} : Multiset (Option (PiAtomQ Name))) := by
      rw [hflat]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      Option.some.injEq, PiAtomQ.inp.injEq] at hinp_mem
    rcases hinp_mem with ⟨_, hQ⟩ | ⟨hEq, _⟩ | h3
    · have hI : PiStructCong (.input y a (.output b y)) (.input y' a body) :=
        .symm (toPiProcQ_exact hQ)
      have hsub := piStructCong_input_single_out_subst hfresh (v := c) hI
      simp only [Ne.symm hyb, ↓reduceIte] at hsub
      have hrest_vis : piVisibleAtoms ∅ rest =
          {some (.inp b (toPiProcQ (.input z b (.output z d))))} := by
        rw [hQ] at hflat
        have hswap : ({some (.inp a (toPiProcQ (.input y a (.output b y)))),
            some (.inp b (toPiProcQ (.input z b (.output z d)))),
            some (.out a c)} : Multiset (Option (PiAtomQ Name))) =
          ({some (.inp a (toPiProcQ (.input y a (.output b y)))), some (.out a c)} :
            Multiset (Option (PiAtomQ Name))) +
            {some (.inp b (toPiProcQ (.input z b (.output z d))))} := by
          simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
          exact congrArg _ (Multiset.cons_swap _ _ 0)
        rw [hswap] at hflat
        exact (add_left_cancel hflat).symm
      have hrest_cong := piStructCong_inp_of_visibleAtoms_singleton hrR hrest_vis
      exact .trans hcong (.par_congr hsub hrest_cong)
    · exact (hab hEq).elim
    · cases h3
  have hQ₀_only : ∀ {Q'}, PiRed fresh Q₀ Q' → PiStructCong Q' M := by
    intro Q' hred
    rcases piRed_of_no_none (B := ∅) hQ₀_rep (by rw [hQ₀_vis]; simp) hred with
      ⟨y', x, v, body, rest, _, hrR, _, _, _, _, hflat, hcong⟩
    rw [hQ₀_vis] at hflat
    have hout_mem : some (.out x v) ∈
        ({some (.inp a (toPiProcQ (.input y a (.output b c)))),
          some (.inp b (toPiProcQ (.input z b (.output z d)))),
          some (.out a c)} : Multiset (Option (PiAtomQ Name))) := by
      rw [hflat]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      Option.some.injEq, PiAtomQ.out.injEq] at hout_mem
    rcases hout_mem with h1 | h2 | ⟨hxa, hvc⟩
    · cases h1
    · cases h2
    subst x; subst v
    have hinp_mem : some (.inp a (toPiProcQ (.input y' a body))) ∈
        ({some (.inp a (toPiProcQ (.input y a (.output b c)))),
          some (.inp b (toPiProcQ (.input z b (.output z d)))),
          some (.out a c)} : Multiset (Option (PiAtomQ Name))) := by
      rw [hflat]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      Option.some.injEq, PiAtomQ.inp.injEq] at hinp_mem
    rcases hinp_mem with ⟨_, hQ⟩ | ⟨hEq, _⟩ | h3
    · have hI : PiStructCong (.input y a (.output b c)) (.input y' a body) :=
        .symm (toPiProcQ_exact hQ)
      have hsub := piStructCong_input_single_out_subst hfresh (v := c) hI
      simp only [Ne.symm hyb, Ne.symm hyc, ↓reduceIte] at hsub
      have hrest_vis : piVisibleAtoms ∅ rest =
          {some (.inp b (toPiProcQ (.input z b (.output z d))))} := by
        rw [hQ] at hflat
        have hswap : ({some (.inp a (toPiProcQ (.input y a (.output b c)))),
            some (.inp b (toPiProcQ (.input z b (.output z d)))),
            some (.out a c)} : Multiset (Option (PiAtomQ Name))) =
          ({some (.inp a (toPiProcQ (.input y a (.output b c)))), some (.out a c)} :
            Multiset (Option (PiAtomQ Name))) +
            {some (.inp b (toPiProcQ (.input z b (.output z d))))} := by
          simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
          exact congrArg _ (Multiset.cons_swap _ _ 0)
        rw [hswap] at hflat
        exact (add_left_cancel hflat).symm
      have hrest_cong := piStructCong_inp_of_visibleAtoms_singleton hrR hrest_vis
      exact .trans hcong (.par_congr hsub hrest_cong)
    · exact (hab hEq).elim
    · cases h3
  let R : PiProc Name → PiProc Name → Prop := fun A B ↦
    (A = P₀ ∧ B = Q₀) ∨ (A = Q₀ ∧ B = P₀) ∨ PiStructCong A B
  rw [piWeakBarbedBisim_iff]
  refine (piBarbedSystem fresh).barbedBisimilar_of_rel (R := R) ⟨?_, ?_, ?_⟩ (Or.inl ⟨rfl, rfl⟩)
  · intro A B hAB
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hc
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr hc.symm)
  · intro A B A' hAB hstep
    rw [piBarbedSystem_red] at hstep
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hc
    · exact ⟨M, BarbedSystem.multiRed_single _ ((piBarbedSystem_red ..).2 hQ₀_step),
        Or.inr (Or.inr (hP₀_only hstep))⟩
    · exact ⟨M, BarbedSystem.multiRed_single _ ((piBarbedSystem_red ..).2 hP₀_step),
        Or.inr (Or.inr (hQ₀_only hstep))⟩
    · exact ⟨A', BarbedSystem.multiRed_single _
          ((piBarbedSystem_red ..).2 (.equiv hc.symm hstep (.refl A'))),
        Or.inr (Or.inr (.refl A'))⟩
  · intro A B x hAB hbarb
    rw [piBarbedSystem_barb] at hbarb
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hc
    · have hiff := (piBarb_iff_visibleAtoms hP₀_rep (by rw [hP₀_vis]; simp)).1 hbarb
      rcases hiff with ⟨⟨v, hv⟩, hxN⟩
      rw [hP₀_vis] at hv
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        Option.some.injEq, PiAtomQ.out.injEq] at hv
      rcases hv with h1 | h2 | ⟨rfl, _⟩
      · cases h1
      · cases h2
      exact BarbedSystem.weakBarb_of_barb _ ((piBarbedSystem_barb ..).2 (.parR (.out hxN)))
    · have hiff := (piBarb_iff_visibleAtoms hQ₀_rep (by rw [hQ₀_vis]; simp)).1 hbarb
      rcases hiff with ⟨⟨v, hv⟩, hxN⟩
      rw [hQ₀_vis] at hv
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        Option.some.injEq, PiAtomQ.out.injEq] at hv
      rcases hv with h1 | h2 | ⟨rfl, _⟩
      · cases h1
      · cases h2
      exact BarbedSystem.weakBarb_of_barb _ ((piBarbedSystem_barb ..).2 (.parR (.out hxN)))
    · exact BarbedSystem.weakBarb_of_barb _ ((piBarbedSystem_barb ..).2 (.equiv hc.symm hbarb))

end ChainBisim

end Papers.arxiv_1703_07054
