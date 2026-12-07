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
public import Papers.arxiv_1703_07054.PiCalculus
public import Papers.arxiv_1703_07054.RhoCalculus
import Papers.arxiv_1703_07054.PiChainBisim
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union

/-!
# The Asynchronous $\pi$-Calculus over $\rho$-Names with Name Equivalence

This module instantiates the asynchronous $\pi$-calculus of Appendix Sections 4.3–4.5 of
L. G. Meredith and M. Stay, *Name-free combinators for concurrency* (`arXiv:1703.07054v2`,
`main.tex:931-986`) over `RhoName`, incorporating all structural congruence rules including
the name-equivalence law `P ≡ P{x/y}` for `x ≡_N y` (`main.tex:963-966`).

## Main definitions

- `piRhoFree`: free-name predicate on `PiProc RhoName` respecting `RhoNameEq`.
- `PiRhoSubst`: capture-avoiding substitution `P{v/y}` modulo `RhoNameEq`.
- `PiRhoStructCong`: full Appendix §4.4 structural congruence on `PiProc RhoName` (Definition 10,
  all scope laws, recursion, $\alpha$-renaming, and `name_eq`, `main.tex:943-968`).
- `PiRhoRed`: single-step operational semantics (`COMM`, `PAR`, `NEW`, `EQUIV`) modulo
  `PiRhoStructCong` (`main.tex:970-980`).
- `PiRhoBarb`, `piRhoBarbedSystem`, `piRhoWeakBarbedBisim`: observation relation (Definition 5)
  and weak $\mathcal{N}$-barbed bisimilarity (Definition 6) on the $\pi$-calculus over `RhoName`.

## Main results

- `piRhoWeakBarbedBisim_of_structCong`: structurally congruent processes are `N`-barbed bisimilar.
- `not_piRhoRed_zero`, `not_piRhoBarb_zero`, `not_piRhoBarb_empty`: inertness of `0` and
  emptiness of `∅`-barbs under full `PiRhoStructCong`.
- `piRho_chain_bisim`: exact weak $\mathcal{N}$-barbed bisimilarity in the full $\pi$-calculus
  over `RhoName` of `for(y ← a) b!(y) | for(z ← b) z!(d) | a!(c)` and
  `for(y ← a) b!(c) | for(z ← b) z!(d) | a!(c)` whenever `¬ y ≡_N b`, `¬ y ≡_N c`, and
  `¬ a ≡_N b`, for any observation set `N`.
-/

public section

namespace Papers.arxiv_1703_07054

universe u

/-- Whether a $\rho$-name `z` occurs free modulo `RhoNameEq` in a $\pi$-process over `RhoName`. -/
def piRhoFree (z : RhoName) : PiProc RhoName → Prop
  | .zero => False
  | .input y x P => RhoNameEq z x ∨ (¬ RhoNameEq z y ∧ piRhoFree z P)
  | .output x v => RhoNameEq z x ∨ RhoNameEq z v
  | .new x P => ¬ RhoNameEq z x ∧ piRhoFree z P
  | .par P Q => piRhoFree z P ∨ piRhoFree z Q
  | .rep P => piRhoFree z P

/-- Capture-avoiding substitution `P{v/y}` modulo `RhoNameEq` on `PiProc RhoName`. -/
inductive PiRhoSubst (v y : RhoName) : PiProc RhoName → PiProc RhoName → Prop where
  | zero : PiRhoSubst v y .zero .zero
  | output {x x' u u' : RhoName} :
      (RhoNameEq x y → RhoNameEq x' v) → (¬ RhoNameEq x y → RhoNameEq x' x) →
      (RhoNameEq u y → RhoNameEq u' v) → (¬ RhoNameEq u y → RhoNameEq u' u) →
      PiRhoSubst v y (.output x u) (.output x' u')
  | par {P P' Q Q' : PiProc RhoName} :
      PiRhoSubst v y P P' → PiRhoSubst v y Q Q' → PiRhoSubst v y (.par P Q) (.par P' Q')
  | rep {P P' : PiProc RhoName} :
      PiRhoSubst v y P P' → PiRhoSubst v y (.rep P) (.rep P')
  | input_bound {w x x' : RhoName} {P : PiProc RhoName} :
      RhoNameEq w y →
      (RhoNameEq x y → RhoNameEq x' v) → (¬ RhoNameEq x y → RhoNameEq x' x) →
      PiRhoSubst v y (.input w x P) (.input w x' P)
  | input_notFree {w x x' : RhoName} {P : PiProc RhoName} :
      ¬ piRhoFree y P →
      (RhoNameEq x y → RhoNameEq x' v) → (¬ RhoNameEq x y → RhoNameEq x' x) →
      PiRhoSubst v y (.input w x P) (.input w x' P)
  | input_free {w x x' : RhoName} {P P' : PiProc RhoName} :
      ¬ RhoNameEq w y → ¬ RhoNameEq w v →
      (RhoNameEq x y → RhoNameEq x' v) → (¬ RhoNameEq x y → RhoNameEq x' x) →
      PiRhoSubst v y P P' →
      PiRhoSubst v y (.input w x P) (.input w x' P')
  | new_bound {w : RhoName} {P : PiProc RhoName} :
      RhoNameEq w y → PiRhoSubst v y (.new w P) (.new w P)
  | new_notFree {w : RhoName} {P : PiProc RhoName} :
      ¬ piRhoFree y P → PiRhoSubst v y (.new w P) (.new w P)
  | new_free {w : RhoName} {P P' : PiProc RhoName} :
      ¬ RhoNameEq w y → ¬ RhoNameEq w v → PiRhoSubst v y P P' →
      PiRhoSubst v y (.new w P) (.new w P')

/-- Full Appendix §4.4 structural congruence on `PiProc RhoName` (Definition 10,
`main.tex:943-968`), incorporating all abelian monoid laws, $\alpha$-renaming, all four scope laws,
recursion `*P ≡ P | *P`, and the name-equivalence law `P ≡ P{x/y}` for `x ≡_N y`
(`main.tex:965`). -/
inductive PiRhoStructCong : PiProc RhoName → PiProc RhoName → Prop where
  | refl (P : PiProc RhoName) : PiRhoStructCong P P
  | symm {P Q : PiProc RhoName} : PiRhoStructCong P Q → PiRhoStructCong Q P
  | trans {P Q R : PiProc RhoName} :
      PiRhoStructCong P Q → PiRhoStructCong Q R → PiRhoStructCong P R
  | par_comm (P Q : PiProc RhoName) : PiRhoStructCong (.par P Q) (.par Q P)
  | par_assoc (P Q R : PiProc RhoName) :
      PiRhoStructCong (.par (.par P Q) R) (.par P (.par Q R))
  | par_zero (P : PiProc RhoName) : PiRhoStructCong (.par P .zero) P
  | scope_zero (x : RhoName) : PiRhoStructCong (.new x .zero) .zero
  | scope_idem (x : RhoName) (P : PiProc RhoName) :
      PiRhoStructCong (.new x (.new x P)) (.new x P)
  | scope_swap (x y : RhoName) (P : PiProc RhoName) :
      PiRhoStructCong (.new x (.new y P)) (.new y (.new x P))
  | scope_extr {x : RhoName} {P Q : PiProc RhoName} (hx : ¬ piRhoFree x P) :
      PiRhoStructCong (.par P (.new x Q)) (.new x (.par P Q))
  | rep_unfold (P : PiProc RhoName) : PiRhoStructCong (.rep P) (.par P (.rep P))
  | name_eq {x y : RhoName} {P P' : PiProc RhoName} :
      RhoNameEq x y → PiRhoSubst x y P P' → PiRhoStructCong P P'
  | alpha_input {y z x : RhoName} {P P' : PiProc RhoName} :
      (∀ w ∈ piAllNames P, ¬ RhoNameEq z w) → PiRhoSubst z y P P' →
      PiRhoStructCong (.input y x P) (.input z x P')
  | alpha_new {y z : RhoName} {P P' : PiProc RhoName} :
      (∀ w ∈ piAllNames P, ¬ RhoNameEq z w) → PiRhoSubst z y P P' →
      PiRhoStructCong (.new y P) (.new z P')
  | par_congr {P P' Q Q' : PiProc RhoName} :
      PiRhoStructCong P P' → PiRhoStructCong Q Q' → PiRhoStructCong (.par P Q) (.par P' Q')
  | input_congr {y x : RhoName} {P P' : PiProc RhoName} :
      PiRhoStructCong P P' → PiRhoStructCong (.input y x P) (.input y x P')
  | new_congr {x : RhoName} {P P' : PiProc RhoName} :
      PiRhoStructCong P P' → PiRhoStructCong (.new x P) (.new x P')
  | rep_congr {P P' : PiProc RhoName} :
      PiRhoStructCong P P' → PiRhoStructCong (.rep P) (.rep P')

/-- Single-step operational semantics of the $\pi$-calculus over `RhoName` (`main.tex:970-980`). -/
inductive PiRhoRed : PiProc RhoName → PiProc RhoName → Prop where
  | comm {y x v : RhoName} {P P' : PiProc RhoName} :
      PiRhoSubst v y P P' → PiRhoRed (.par (.input y x P) (.output x v)) P'
  | par {P P' Q : PiProc RhoName} : PiRhoRed P P' → PiRhoRed (.par P Q) (.par P' Q)
  | new {x : RhoName} {P P' : PiProc RhoName} :
      PiRhoRed P P' → PiRhoRed (.new x P) (.new x P')
  | equiv {P P' Q' Q : PiProc RhoName} :
      PiRhoStructCong P P' → PiRhoRed P' Q' → PiRhoStructCong Q' Q → PiRhoRed P Q

/-- Observation relation `P ↓_N x` on the $\pi$-calculus over `RhoName` (Definition 5,
`main.tex:737-750`). -/
inductive PiRhoBarb (N : Set RhoName) : PiProc RhoName → RhoName → Prop where
  | out {x y v : RhoName} : y ∈ N → RhoNameEq x y → PiRhoBarb N (.output x v) x
  | parL {P Q : PiProc RhoName} {x : RhoName} : PiRhoBarb N P x → PiRhoBarb N (.par P Q) x
  | parR {P Q : PiProc RhoName} {x : RhoName} : PiRhoBarb N Q x → PiRhoBarb N (.par P Q) x
  | new {a x : RhoName} {P : PiProc RhoName} :
      PiRhoBarb N P x → ¬ RhoNameEq x a → PiRhoBarb N (.new a P) x
  | equiv {P Q : PiProc RhoName} {x : RhoName} :
      PiRhoStructCong P Q → PiRhoBarb N Q x → PiRhoBarb N P x

/-- Barbed reduction system for the $\pi$-calculus over `RhoName`. -/
def piRhoBarbedSystem : BarbedSystem (PiProc RhoName) RhoName where
  redSet := {p | PiRhoRed p.1 p.2}
  barbSet := {t | PiRhoBarb t.1 t.2.1 t.2.2}

/-- Reduction relation of `piRhoBarbedSystem`. -/
@[simp] theorem piRhoBarbedSystem_red (P Q : PiProc RhoName) :
    piRhoBarbedSystem.red P Q ↔ PiRhoRed P Q := by rfl

/-- Observation relation of `piRhoBarbedSystem`. -/
@[simp] theorem piRhoBarbedSystem_barb (N : Set RhoName) (P : PiProc RhoName) (x : RhoName) :
    piRhoBarbedSystem.barb N P x ↔ PiRhoBarb N P x := by rfl

/-- Weak `N`-barbed bisimilarity on the $\pi$-calculus over `RhoName` (Definition 6,
`main.tex:765-775`). -/
def piRhoWeakBarbedBisim (N : Set RhoName) (P Q : PiProc RhoName) : Prop :=
  piRhoBarbedSystem.BarbedBisimilar N P Q

/-- Characterization of `piRhoWeakBarbedBisim`. -/
theorem piRhoWeakBarbedBisim_iff {N : Set RhoName} {P Q : PiProc RhoName} :
    piRhoWeakBarbedBisim N P Q ↔ piRhoBarbedSystem.BarbedBisimilar N P Q := by rfl

/-- Structurally congruent $\pi$-processes over `RhoName` are `N`-barbed bisimilar. -/
theorem piRhoWeakBarbedBisim_of_structCong (N : Set RhoName) {P Q : PiProc RhoName}
    (h : PiRhoStructCong P Q) : piRhoWeakBarbedBisim N P Q :=
  piRhoBarbedSystem.barbedBisimilar_of_equiv
    PiRhoStructCong.refl
    (fun _ _ h ↦ h.symm)
    (fun _ _ _ hPQ hstep ↦ .equiv hPQ.symm hstep (.refl _))
    (fun _ _ _ hPQ hbarb ↦ .equiv hPQ.symm hbarb)
    h

/-- No $\pi$-process over `RhoName` has an `∅`-barb. -/
theorem not_piRhoBarb_empty (P : PiProc RhoName) (x : RhoName) : ¬ PiRhoBarb ∅ P x := by
  intro h
  induction h with
  | out hy _ => exact Set.notMem_empty _ hy
  | parL _ ih => exact ih
  | parR _ ih => exact ih
  | new _ _ ih => exact ih
  | equiv _ _ ih => exact ih

private theorem piHasTopAtom_of_piRhoSubst {v y : RhoName} {P P' : PiProc RhoName}
    (h : PiRhoSubst v y P P') : piHasTopAtom P' = piHasTopAtom P := by
  induction h with
  | zero => rfl
  | output _ _ _ _ => simp
  | par _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | rep _ _ => simp
  | input_bound _ _ _ => simp
  | input_notFree _ _ _ => simp
  | input_free _ _ _ _ _ _ => simp
  | new_bound _ => rfl
  | new_notFree _ => rfl
  | new_free _ _ _ ih => simp [ih]

private theorem piRhoStructCong_hasTopAtom {P Q : PiProc RhoName} (h : PiRhoStructCong P Q) :
    piHasTopAtom P = piHasTopAtom Q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | par_comm _ _ => simp [Bool.or_comm]
  | par_assoc _ _ _ => simp [Bool.or_assoc]
  | par_zero _ => simp
  | scope_zero _ => simp
  | scope_idem _ _ => simp
  | scope_swap _ _ _ => simp
  | scope_extr _ => simp
  | rep_unfold _ => simp
  | name_eq _ hsub => exact (piHasTopAtom_of_piRhoSubst hsub).symm
  | alpha_input _ _ => simp
  | alpha_new _ hsub => simp [piHasTopAtom_of_piRhoSubst hsub]
  | par_congr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | input_congr _ _ => simp
  | new_congr _ ih => simp [ih]
  | rep_congr _ _ => simp

/-- `0` cannot reduce in the $\pi$-calculus over `RhoName`. -/
theorem not_piRhoRed_zero (Q : PiProc RhoName) : ¬ PiRhoRed .zero Q := by
  intro h
  have htop : ∀ {A B}, PiRhoRed A B → piHasTopAtom A = true := by
    intro A B hred
    induction hred with
    | comm _ => simp
    | par _ ih => simp [ih]
    | new _ ih => simp [ih]
    | equiv h₁ _ _ ih => rw [piRhoStructCong_hasTopAtom h₁, ih]
  have hfalse : piHasTopAtom (.zero : PiProc RhoName) = true := htop h
  simp at hfalse

/-- `0` has no barbs in the $\pi$-calculus over `RhoName`. -/
theorem not_piRhoBarb_zero (N : Set RhoName) (x : RhoName) : ¬ PiRhoBarb N .zero x := by
  intro h
  have htop : ∀ {A y}, PiRhoBarb N A y → piHasTopAtom A = true := by
    intro A y hb
    induction hb with
    | out _ _ => simp
    | parL _ ih => simp [ih]
    | parR _ ih => simp [ih]
    | new _ _ ih => simp [ih]
    | equiv hcong _ ih => rw [piRhoStructCong_hasTopAtom hcong, ih]
  have hfalse : piHasTopAtom (.zero : PiProc RhoName) = true := htop h
  simp at hfalse

private theorem piProc_mapNames_comp {α β γ : Type u} (g : β → γ) (f : α → β) (P : PiProc α) :
    (P.mapNames f).mapNames g = P.mapNames (g ∘ f) := by
  induction P with
  | zero => simp
  | input _ _ _ ih => simp [ih]
  | output _ _ => simp
  | new _ _ ih => simp [ih]
  | par _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | rep _ ih => simp [ih]

private theorem piProc_mapNames_id {α : Type u} (P : PiProc α) : P.mapNames id = P := by
  induction P with
  | zero => simp
  | input _ _ _ ih => simp [ih]
  | output _ _ => simp
  | new _ _ ih => simp [ih]
  | par _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | rep _ ih => simp [ih]

private theorem piRhoSubst_refl_rep (f : RhoName → RhoName)
    (hf_eq : ∀ x, RhoNameEq (f x) x)
    {x y : RhoName} (hxy : RhoNameEq x y) (P : PiProc RhoName) :
    PiRhoSubst (f x) y (P.mapNames f) (P.mapNames f) := by
  induction P with
  | zero => simp only [PiProc.mapNames_zero]; exact .zero
  | output a b =>
    simp only [PiProc.mapNames_output]
    exact .output (fun ha ↦ ha.trans (hxy.symm.trans (hf_eq x).symm)) (fun _ ↦ .refl _)
      (fun hb ↦ hb.trans (hxy.symm.trans (hf_eq x).symm)) (fun _ ↦ .refl _)
  | par _ _ ih₁ ih₂ => simp only [PiProc.mapNames_par]; exact .par ih₁ ih₂
  | rep _ ih => simp only [PiProc.mapNames_rep]; exact .rep ih
  | input w a P ih =>
    simp only [PiProc.mapNames_input]
    by_cases hwy : RhoNameEq (f w) y
    · exact .input_bound hwy
        (fun ha ↦ ha.trans (hxy.symm.trans (hf_eq x).symm)) (fun _ ↦ .refl _)
    · exact .input_free hwy (fun hwfx ↦ hwy (hwfx.trans ((hf_eq x).trans hxy)))
        (fun ha ↦ ha.trans (hxy.symm.trans (hf_eq x).symm)) (fun _ ↦ .refl _) ih
  | new w P ih =>
    simp only [PiProc.mapNames_new]
    by_cases hwy : RhoNameEq (f w) y
    · exact .new_bound hwy
    · exact .new_free hwy (fun hwfx ↦ hwy (hwfx.trans ((hf_eq x).trans hxy))) ih

private theorem piRhoSubst_rename_fresh {z y : RhoName} {P : PiProc RhoName}
    (hz : ∀ w ∈ piAllNames P, ¬ RhoNameEq z w) :
    ∃ P', PiRhoSubst z y P P' ∧ ∀ {y'}, RhoNameEq y' y → PiRhoSubst z y' P P' := by
  classical
  let f (a : RhoName) : RhoName := if RhoNameEq a y then z else a
  have hf_pos : ∀ {a : RhoName}, RhoNameEq a y → RhoNameEq (f a) z := fun h ↦ by
    simp only [f, h, ↓reduceIte]; exact .refl _
  have hf_neg : ∀ {a : RhoName}, ¬ RhoNameEq a y → RhoNameEq (f a) a := fun h ↦ by
    simp only [f, h, ↓reduceIte]; exact .refl _
  let rec go : ∀ Q : PiProc RhoName, (∀ w ∈ piAllNames Q, ¬ RhoNameEq z w) →
      ∃ Q', PiRhoSubst z y Q Q' ∧ ∀ {y'}, RhoNameEq y' y → PiRhoSubst z y' Q Q'
    | .zero, _ => ⟨.zero, .zero, fun _ ↦ .zero⟩
    | .output a b, _ => by
      refine ⟨.output (f a) (f b),
        .output hf_pos hf_neg hf_pos hf_neg, fun hy' ↦ ?_⟩
      exact .output (fun h ↦ hf_pos (h.trans hy'))
        (fun h ↦ hf_neg fun ha ↦ h (ha.trans hy'.symm))
        (fun h ↦ hf_pos (h.trans hy'))
        (fun h ↦ hf_neg fun hb ↦ h (hb.trans hy'.symm))
    | .par Q₁ Q₂, hzq => by
      rcases go Q₁ (fun w hw ↦ hzq w (by simp [hw])) with ⟨Q₁', h₁, h₁'⟩
      rcases go Q₂ (fun w hw ↦ hzq w (by simp [hw])) with ⟨Q₂', h₂, h₂'⟩
      exact ⟨.par Q₁' Q₂', .par h₁ h₂, fun hy' ↦ .par (h₁' hy') (h₂' hy')⟩
    | .rep Q₁, hzq => by
      rcases go Q₁ (fun w hw ↦ hzq w (by simp [hw])) with ⟨Q₁', h₁, h₁'⟩
      exact ⟨.rep Q₁', .rep h₁, fun hy' ↦ .rep (h₁' hy')⟩
    | .input w a Q₁, hzq => by
      by_cases hwy : RhoNameEq w y
      · refine ⟨.input w (f a) Q₁, .input_bound hwy hf_pos hf_neg, fun hy' ↦ ?_⟩
        exact .input_bound (hwy.trans hy'.symm)
          (fun h ↦ hf_pos (h.trans hy'))
          (fun h ↦ hf_neg fun ha ↦ h (ha.trans hy'.symm))
      · rcases go Q₁ (fun u hu ↦ hzq u (by simp [hu])) with ⟨Q₁', h₁, h₁'⟩
        have hwz : ¬ RhoNameEq w z := fun h ↦ hzq w (by simp) h.symm
        refine ⟨.input w (f a) Q₁', .input_free hwy hwz hf_pos hf_neg h₁, fun hy' ↦ ?_⟩
        exact .input_free (fun h ↦ hwy (h.trans hy')) hwz
          (fun h ↦ hf_pos (h.trans hy'))
          (fun h ↦ hf_neg fun ha ↦ h (ha.trans hy'.symm))
          (h₁' hy')
    | .new w Q₁, hzq => by
      by_cases hwy : RhoNameEq w y
      · exact ⟨.new w Q₁, .new_bound hwy, fun hy' ↦ .new_bound (hwy.trans hy'.symm)⟩
      · rcases go Q₁ (fun u hu ↦ hzq u (by simp [hu])) with ⟨Q₁', h₁, h₁'⟩
        have hwz : ¬ RhoNameEq w z := fun h ↦ hzq w (by simp) h.symm
        exact ⟨.new w Q₁', .new_free hwy hwz h₁,
          fun hy' ↦ .new_free (fun h ↦ hwy (h.trans hy')) hwz (h₁' hy')⟩
  exact go P hz

private theorem piRhoStructCong_mapRep (f : RhoName → RhoName)
    (hf_eq : ∀ x, RhoNameEq (f x) x) (hf_idem : ∀ x y, RhoNameEq x y → f x = f y)
    (P : PiProc RhoName) : PiRhoStructCong P (P.mapNames f) := by
  classical
  have hfreshSig : ∀ S : Finset RhoName, ∃ z : RhoName, ∀ w ∈ S, ¬ RhoNameEq z w := by
    intro S
    refine ⟨rhoNameOfNat (S.sup (fun w ↦ (rhoCanonSig w).1) + 1), fun w hw heq ↦ ?_⟩
    have hsig := congrArg Prod.fst (rhoNameEq_canonSig heq)
    rw [rhoCanonSig_nameOfNat] at hsig
    have hle : (rhoCanonSig w).1 ≤ S.sup (fun u ↦ (rhoCanonSig u).1) :=
      Finset.le_sup (f := fun u ↦ (rhoCanonSig u).1) hw
    omega
  induction P with
  | zero => simp only [PiProc.mapNames_zero]; exact .refl _
  | output x v =>
    simp only [PiProc.mapNames_output]
    by_cases hvx : RhoNameEq v x
    · have hfv : f v = f x := hf_idem v x hvx
      rw [hfv]
      refine .name_eq (hf_eq x) (.output (fun _ ↦ .refl _) (fun h ↦ (h (.refl _)).elim)
        (fun _ ↦ .refl _) (fun h ↦ (h hvx).elim))
    · have h1 : PiRhoStructCong (.output x v) (.output (f x) v) :=
        .name_eq (hf_eq x) (.output (fun _ ↦ .refl _) (fun h ↦ (h (.refl _)).elim)
          (fun h ↦ (hvx h).elim) (fun _ ↦ .refl _))
      have h2 : PiRhoStructCong (.output (f x) v) (.output (f x) (f v)) :=
        .name_eq (hf_eq v) (.output (fun h ↦ (hvx (h.symm.trans (hf_eq x))).elim)
          (fun _ ↦ .refl _) (fun _ ↦ .refl _) (fun h ↦ (h (.refl _)).elim))
      exact .trans h1 h2
  | par _ _ ih₁ ih₂ => simp only [PiProc.mapNames_par]; exact .par_congr ih₁ ih₂
  | rep _ ih => simp only [PiProc.mapNames_rep]; exact .rep_congr ih
  | new w P ih =>
    simp only [PiProc.mapNames_new]
    have h1 : PiRhoStructCong (.new w P) (.new w (P.mapNames f)) := .new_congr ih
    rcases hfreshSig (piAllNames (P.mapNames f)) with ⟨z, hz⟩
    rcases piRhoSubst_rename_fresh (y := w) hz with ⟨Q', hsubW, hsubEq⟩
    have h2 : PiRhoStructCong (.new w (P.mapNames f)) (.new z Q') := .alpha_new hz hsubW
    have h3 : PiRhoStructCong (.new (f w) (P.mapNames f)) (.new z Q') :=
      .alpha_new hz (hsubEq (hf_eq w))
    exact .trans h1 (.trans h2 (.symm h3))
  | input w x P ih =>
    simp only [PiProc.mapNames_input]
    have h1 : PiRhoStructCong (.input w x P) (.input w x (P.mapNames f)) := .input_congr ih
    rcases hfreshSig (piAllNames (P.mapNames f)) with ⟨z, hz⟩
    rcases piRhoSubst_rename_fresh (y := w) hz with ⟨Q', hsubW, hsubEq⟩
    have h2 : PiRhoStructCong (.input w x (P.mapNames f)) (.input z x Q') :=
      .alpha_input hz hsubW
    have h3 : PiRhoStructCong (.input (f w) x (P.mapNames f)) (.input z x Q') :=
      .alpha_input hz (hsubEq (hf_eq w))
    have h4 : PiRhoStructCong (.input (f w) x (P.mapNames f))
        (.input (f w) (f x) (P.mapNames f)) := by
      by_cases hfwx : RhoNameEq (f w) x
      · exact .name_eq (hf_eq x) (.input_bound hfwx (fun _ ↦ .refl _)
          (fun h ↦ (h (.refl _)).elim))
      · exact .name_eq (hf_eq x) (.input_free hfwx (fun h ↦ hfwx (h.trans (hf_eq x)))
          (fun _ ↦ .refl _) (fun h ↦ (h (.refl _)).elim)
          (piRhoSubst_refl_rep f hf_eq (.refl x) P))
    exact .trans h1 (.trans h2 (.trans (.symm h3) h4))

/-- Exact weak `N`-barbed bisimilarity in the full $\pi$-calculus over `RhoName` (including the
name-equivalence law `main.tex:965`) of the three-stage communication chain
`for(y ← a) b!(y) | for(z ← b) z!(d) | a!(c)` and
`for(y ← a) b!(c) | for(z ← b) z!(d) | a!(c)` whenever `¬ y ≡_N b`, `¬ y ≡_N c`, and `¬ a ≡_N b`,
for any observation set `N`. -/
theorem piRho_chain_bisim {y a b c d z : RhoName}
    (hyb : ¬ RhoNameEq y b) (hyc : ¬ RhoNameEq y c) (hab : ¬ RhoNameEq a b) (N : Set RhoName) :
    piRhoWeakBarbedBisim N
      (.par (.par (.input y a (.output b y)) (.input z b (.output z d))) (.output a c))
      (.par (.par (.input y a (.output b c)) (.input z b (.output z d))) (.output a c)) := by
  classical
  let q : RhoName → RhoNameQ := toRhoNameQ
  let out : RhoNameQ → RhoName := Quotient.out
  have hq_out : ∀ r : RhoNameQ, q (out r) = r := toRhoNameQ_out
  have hout_eq : ∀ x : RhoName, RhoNameEq (out (q x)) x :=
    fun x ↦ toRhoNameQ_exact (hq_out (q x))
  have hout_idem : ∀ x₁ x₂ : RhoName, RhoNameEq x₁ x₂ → out (q x₁) = out (q x₂) :=
    fun _ _ h ↦ congrArg out (toRhoNameQ_eq h)
  have hout_inj : ∀ {r₁ r₂ : RhoNameQ}, RhoNameEq (out r₁) (out r₂) ↔ r₁ = r₂ := by
    intro r₁ r₂
    constructor
    · intro h; rw [← hq_out r₁, ← hq_out r₂]; exact toRhoNameQ_eq h
    · rintro rfl; exact .refl _
  let freshQ : Finset RhoNameQ → RhoNameQ := fun S ↦
    q (rhoNameOfNat (S.sup (fun r ↦ (rhoNameQCanonSig r).1) + 1))
  have hfreshQ : ∀ S : Finset RhoNameQ, freshQ S ∉ S := by
    intro S hmem
    have hle := Finset.le_sup (f := fun r ↦ (rhoNameQCanonSig r).1) hmem
    simp only [freshQ, q, rhoNameQCanonSig_toRhoNameQ, rhoCanonSig_nameOfNat] at hle
    omega
  have hfree_iff : ∀ (z₀ : RhoName) (P : PiProc RhoName),
      piRhoFree z₀ P ↔ q z₀ ∈ piFreeNames (P.mapNames q) := by
    intro z₀ P
    induction P with
    | zero => simp [piRhoFree]
    | output x v =>
      simp only [piRhoFree, PiProc.mapNames_output, piFreeNames_output, Finset.mem_insert,
        Finset.mem_singleton]
      exact or_congr ⟨toRhoNameQ_eq, toRhoNameQ_exact⟩ ⟨toRhoNameQ_eq, toRhoNameQ_exact⟩
    | input w x P ih =>
      simp only [piRhoFree, PiProc.mapNames_input, piFreeNames_input, Finset.mem_insert,
        Finset.mem_erase]
      exact or_congr ⟨toRhoNameQ_eq, toRhoNameQ_exact⟩
        (and_congr ⟨fun h h' ↦ h (toRhoNameQ_exact h'), fun h h' ↦ h (toRhoNameQ_eq h')⟩ ih)
    | new w P ih =>
      simp only [piRhoFree, PiProc.mapNames_new, piFreeNames_new, Finset.mem_erase]
      exact and_congr ⟨fun h h' ↦ h (toRhoNameQ_exact h'), fun h h' ↦ h (toRhoNameQ_eq h')⟩ ih
    | par _ _ ih₁ ih₂ =>
      simp only [piRhoFree, PiProc.mapNames_par, piFreeNames_par, Finset.mem_union]
      exact or_congr ih₁ ih₂
    | rep _ ih =>
      simp only [piRhoFree, PiProc.mapNames_rep, piFreeNames_rep]
      exact ih
  have hall_mem : ∀ {z₀ : RhoName} {P : PiProc RhoName},
      q z₀ ∈ piAllNames (P.mapNames q) ↔ ∃ w ∈ piAllNames P, RhoNameEq z₀ w := by
    intro z₀ P
    induction P with
    | zero => simp
    | output x v =>
      simp only [PiProc.mapNames_output, piAllNames_output, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · exact ⟨x, Or.inl rfl, toRhoNameQ_exact h⟩
        · exact ⟨v, Or.inr rfl, toRhoNameQ_exact h⟩
      · rintro ⟨w, rfl | rfl, h⟩
        · exact Or.inl (toRhoNameQ_eq h)
        · exact Or.inr (toRhoNameQ_eq h)
    | input w x P ih =>
      simp only [PiProc.mapNames_input, piAllNames_input, Finset.mem_insert]
      constructor
      · rintro (h | h | h)
        · exact ⟨w, Or.inl rfl, toRhoNameQ_exact h⟩
        · exact ⟨x, Or.inr (Or.inl rfl), toRhoNameQ_exact h⟩
        · rcases ih.1 h with ⟨u, hu, heq⟩; exact ⟨u, Or.inr (Or.inr hu), heq⟩
      · rintro ⟨u, rfl | rfl | hu, heq⟩
        · exact Or.inl (toRhoNameQ_eq heq)
        · exact Or.inr (Or.inl (toRhoNameQ_eq heq))
        · exact Or.inr (Or.inr (ih.2 ⟨u, hu, heq⟩))
    | new w P ih =>
      simp only [PiProc.mapNames_new, piAllNames_new, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact ⟨w, Or.inl rfl, toRhoNameQ_exact h⟩
        · rcases ih.1 h with ⟨u, hu, heq⟩; exact ⟨u, Or.inr hu, heq⟩
      · rintro ⟨u, rfl | hu, heq⟩
        · exact Or.inl (toRhoNameQ_eq heq)
        · exact Or.inr (ih.2 ⟨u, hu, heq⟩)
    | par _ _ ih₁ ih₂ =>
      simp only [PiProc.mapNames_par, piAllNames_par, Finset.mem_union]
      constructor
      · rintro (h | h)
        · rcases ih₁.1 h with ⟨u, hu, heq⟩; exact ⟨u, Or.inl hu, heq⟩
        · rcases ih₂.1 h with ⟨u, hu, heq⟩; exact ⟨u, Or.inr hu, heq⟩
      · rintro ⟨u, hu | hu, heq⟩
        · exact Or.inl (ih₁.2 ⟨u, hu, heq⟩)
        · exact Or.inr (ih₂.2 ⟨u, hu, heq⟩)
    | rep _ ih =>
      simp only [PiProc.mapNames_rep, piAllNames_rep]
      exact ih
  have hsubst_fwd : ∀ {v y : RhoName} {P P' : PiProc RhoName},
      PiRhoSubst v y P P' →
      P'.mapNames q = piSubst freshQ (q v) (q y) (P.mapNames q) := by
    intro v y P P' hsub
    induction hsub with
    | zero => simp
    | @output x x' u u' hx1 hx2 hu1 hu2 =>
      simp only [PiProc.mapNames_output, piSubst_output]
      have hx : q x' = if q x = q y then q v else q x := by
        split_ifs with h
        · exact toRhoNameQ_eq (hx1 (toRhoNameQ_exact h))
        · exact toRhoNameQ_eq (hx2 fun h' ↦ h (toRhoNameQ_eq h'))
      have hu : q u' = if q u = q y then q v else q u := by
        split_ifs with h
        · exact toRhoNameQ_eq (hu1 (toRhoNameQ_exact h))
        · exact toRhoNameQ_eq (hu2 fun h' ↦ h (toRhoNameQ_eq h'))
      rw [hx, hu]
    | par _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | rep _ ih => simp [ih]
    | @input_bound w x x' P hwy hx1 hx2 =>
      simp only [PiProc.mapNames_input, piSubst_input]
      have hwy' : q w = q y := toRhoNameQ_eq hwy
      have hx : q x' = if q x = q y then q v else q x := by
        split_ifs with h
        · exact toRhoNameQ_eq (hx1 (toRhoNameQ_exact h))
        · exact toRhoNameQ_eq (hx2 fun h' ↦ h (toRhoNameQ_eq h'))
      simp [hwy', hx]
    | @input_notFree w x x' P hnf hx1 hx2 =>
      simp only [PiProc.mapNames_input, piSubst_input]
      have hnf' : q y ∉ piFreeNames (P.mapNames q) := fun h ↦ hnf ((hfree_iff y P).2 h)
      have hx : q x' = if q x = q y then q v else q x := by
        split_ifs with h
        · exact toRhoNameQ_eq (hx1 (toRhoNameQ_exact h))
        · exact toRhoNameQ_eq (hx2 fun h' ↦ h (toRhoNameQ_eq h'))
      simp [hnf', hx]
    | @input_free w x x' P P' hwy hwv hx1 hx2 _ ih =>
      simp only [PiProc.mapNames_input, piSubst_input]
      have hwy' : q w ≠ q y := fun h ↦ hwy (toRhoNameQ_exact h)
      have hwv' : q w ≠ q v := fun h ↦ hwv (toRhoNameQ_exact h)
      have hx : q x' = if q x = q y then q v else q x := by
        split_ifs with h
        · exact toRhoNameQ_eq (hx1 (toRhoNameQ_exact h))
        · exact toRhoNameQ_eq (hx2 fun h' ↦ h (toRhoNameQ_eq h'))
      by_cases hyP : q y ∉ piFreeNames (P.mapNames q)
      · simp only [show q w = q y ∨ q y ∉ piFreeNames (P.mapNames q) from Or.inr hyP,
          ↓reduceIte, hx]
        rw [ih, piSubst_of_not_mem_freeNames freshQ (q v) (q y) hyP]
      · simp only [show ¬(q w = q y ∨ q y ∉ piFreeNames (P.mapNames q)) from
          not_or.2 ⟨hwy', hyP⟩, ↓reduceIte, hwv', hx, ih]
    | @new_bound w P hwy =>
      have hwy' : q w = q y := toRhoNameQ_eq hwy
      simp only [PiProc.mapNames_new, piSubst_new,
        show q w = q y ∨ q y ∉ piFreeNames (P.mapNames q) from Or.inl hwy', ↓reduceIte]
    | @new_notFree w P hnf =>
      have hnf' : q y ∉ piFreeNames (P.mapNames q) := fun h ↦ hnf ((hfree_iff y P).2 h)
      simp only [PiProc.mapNames_new, piSubst_new,
        show q w = q y ∨ q y ∉ piFreeNames (P.mapNames q) from Or.inr hnf', ↓reduceIte]
    | @new_free w P P' hwy hwv _ ih =>
      simp only [PiProc.mapNames_new, piSubst_new]
      have hwy' : q w ≠ q y := fun h ↦ hwy (toRhoNameQ_exact h)
      have hwv' : q w ≠ q v := fun h ↦ hwv (toRhoNameQ_exact h)
      by_cases hyP : q y ∉ piFreeNames (P.mapNames q)
      · simp only [show q w = q y ∨ q y ∉ piFreeNames (P.mapNames q) from Or.inr hyP, ↓reduceIte]
        rw [ih, piSubst_of_not_mem_freeNames freshQ (q v) (q y) hyP]
      · simp only [show ¬(q w = q y ∨ q y ∉ piFreeNames (P.mapNames q)) from
          not_or.2 ⟨hwy', hyP⟩, ↓reduceIte, hwv', ih]
  have hsubst_eq_replace : ∀ {z y : RhoName} {P P' : PiProc RhoName},
      (∀ w ∈ piAllNames P, ¬ RhoNameEq z w) → PiRhoSubst z y P P' →
      P'.mapNames q = piReplaceFree (q z) (q y) (P.mapNames q) := by
    intro z y P P' hz hsub
    induction hsub with
    | zero => simp
    | @output x x' u u' hx1 hx2 hu1 hu2 =>
      simp only [PiProc.mapNames_output, piReplaceFree_output]
      have hx : q x' = if q x = q y then q z else q x := by
        split_ifs with h
        · exact toRhoNameQ_eq (hx1 (toRhoNameQ_exact h))
        · exact toRhoNameQ_eq (hx2 fun h' ↦ h (toRhoNameQ_eq h'))
      have hu : q u' = if q u = q y then q z else q u := by
        split_ifs with h
        · exact toRhoNameQ_eq (hu1 (toRhoNameQ_exact h))
        · exact toRhoNameQ_eq (hu2 fun h' ↦ h (toRhoNameQ_eq h'))
      rw [hx, hu]
    | par _ _ ih₁ ih₂ =>
      simp only [PiProc.mapNames_par, piReplaceFree_par]
      rw [ih₁ (fun w hw ↦ hz w (by simp [hw])), ih₂ (fun w hw ↦ hz w (by simp [hw]))]
    | rep _ ih => simp [ih (fun w hw ↦ hz w (by simp [hw]))]
    | @input_bound w x x' P hwy hx1 hx2 =>
      have hwy' : q w = q y := toRhoNameQ_eq hwy
      simp only [PiProc.mapNames_input, piReplaceFree_input, hwy', ↓reduceIte]
      have hx : q x' = if q x = q y then q z else q x := by
        split_ifs with h
        · exact toRhoNameQ_eq (hx1 (toRhoNameQ_exact h))
        · exact toRhoNameQ_eq (hx2 fun h' ↦ h (toRhoNameQ_eq h'))
      rw [hx]
    | @input_notFree w x x' P hnf hx1 hx2 =>
      simp only [PiProc.mapNames_input, piReplaceFree_input]
      have hnf' : q y ∉ piFreeNames (P.mapNames q) := fun h ↦ hnf ((hfree_iff y P).2 h)
      have hx : q x' = if q x = q y then q z else q x := by
        split_ifs with h
        · exact toRhoNameQ_eq (hx1 (toRhoNameQ_exact h))
        · exact toRhoNameQ_eq (hx2 fun h' ↦ h (toRhoNameQ_eq h'))
      rw [hx]
      by_cases hwy' : q w = q y
      · simp only [hwy', ↓reduceIte]
      · simp only [hwy', ↓reduceIte, piReplaceFree_of_not_mem_freeNames (q z) (q y) hnf']
    | @input_free w x x' P P' hwy _ hx1 hx2 _ ih =>
      simp only [PiProc.mapNames_input, piReplaceFree_input]
      have hwy' : q w ≠ q y := fun h ↦ hwy (toRhoNameQ_exact h)
      have hx : q x' = if q x = q y then q z else q x := by
        split_ifs with h
        · exact toRhoNameQ_eq (hx1 (toRhoNameQ_exact h))
        · exact toRhoNameQ_eq (hx2 fun h' ↦ h (toRhoNameQ_eq h'))
      simp only [hwy', ↓reduceIte, hx, ih (fun u hu ↦ hz u (by simp [hu]))]
    | @new_bound w P hwy =>
      have hwy' : q w = q y := toRhoNameQ_eq hwy
      simp only [PiProc.mapNames_new, piReplaceFree_new, hwy', ↓reduceIte]
    | @new_notFree w P hnf =>
      have hnf' : q y ∉ piFreeNames (P.mapNames q) := fun h ↦ hnf ((hfree_iff y P).2 h)
      simp only [PiProc.mapNames_new, piReplaceFree_new]
      by_cases hwy' : q w = q y
      · simp only [hwy', ↓reduceIte]
      · simp only [hwy', ↓reduceIte, piReplaceFree_of_not_mem_freeNames (q z) (q y) hnf']
    | @new_free w P P' hwy _ _ ih =>
      simp only [PiProc.mapNames_new, piReplaceFree_new]
      have hwy' : q w ≠ q y := fun h ↦ hwy (toRhoNameQ_exact h)
      simp only [hwy', ↓reduceIte, ih (fun u hu ↦ hz u (by simp [hu]))]
  have hsubst_self : ∀ (v : RhoNameQ) (R : PiProc RhoNameQ), piSubst freshQ v v R = R := by
    intro v R
    induction hsz : piProcSize R using Nat.strong_induction_on generalizing R with
    | _ n ih =>
      cases R with
      | zero => simp
      | output x u =>
        rw [piSubst_output]
        by_cases h1 : x = v <;> by_cases h2 : u = v <;> simp [h1, h2]
      | par R₁ R₂ =>
        simp only [piProcSize_par] at hsz
        simp [ih _ (by omega) R₁ rfl, ih _ (by omega) R₂ rfl]
      | rep R₁ =>
        simp only [piProcSize_rep] at hsz
        simp [ih _ (by omega) R₁ rfl]
      | input w x R₁ =>
        rw [piSubst_input]
        have hx : (if x = v then v else x) = x := by by_cases h : x = v <;> simp [h]
        by_cases h1 : w = v ∨ v ∉ piFreeNames R₁
        · simp only [h1, ↓reduceIte, hx]
        · have hwv : w ≠ v := fun h ↦ h1 (Or.inl h)
          simp only [h1, ↓reduceIte]
          simp only [hwv, ↓reduceIte, hx]
          simp only [piProcSize_input] at hsz
          rw [ih _ (by omega) R₁ rfl]
      | new w R₁ =>
        rw [piSubst_new]
        by_cases h1 : w = v ∨ v ∉ piFreeNames R₁
        · simp only [h1, ↓reduceIte]
        · have hwv : w ≠ v := fun h ↦ h1 (Or.inl h)
          simp only [h1, ↓reduceIte]
          simp only [hwv, ↓reduceIte]
          simp only [piProcSize_new] at hsz
          rw [ih _ (by omega) R₁ rfl]
  have hcong_fwd : ∀ {P Q : PiProc RhoName},
      PiRhoStructCong P Q → PiStructCong (P.mapNames q) (Q.mapNames q) := by
    intro P Q h
    induction h with
    | refl _ => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | par_comm _ _ => simp only [PiProc.mapNames_par]; exact .par_comm _ _
    | par_assoc _ _ _ => simp only [PiProc.mapNames_par]; exact .par_assoc _ _ _
    | par_zero _ => simp only [PiProc.mapNames_par, PiProc.mapNames_zero]; exact .par_zero _
    | scope_zero _ => simp only [PiProc.mapNames_new, PiProc.mapNames_zero]; exact .scope_zero _
    | scope_idem _ _ => simp only [PiProc.mapNames_new]; exact .scope_idem _ _
    | scope_swap _ _ _ => simp only [PiProc.mapNames_new]; exact .scope_swap _ _ _
    | @scope_extr x P Q hx =>
      simp only [PiProc.mapNames_par, PiProc.mapNames_new]
      exact .scope_extr fun hmem ↦ hx ((hfree_iff x P).2 hmem)
    | rep_unfold _ => simp only [PiProc.mapNames_rep, PiProc.mapNames_par]; exact .rep_unfold _
    | @name_eq x y P P' hxy hsub =>
      have h1 := hsubst_fwd hsub
      have hxy' : q x = q y := toRhoNameQ_eq hxy
      rw [hxy', hsubst_self] at h1
      rw [h1]; exact .refl _
    | @alpha_input y z x P P' hz hsub =>
      have hz' : q z ∉ piAllNames (P.mapNames q) := by
        intro hmem; rcases hall_mem.1 hmem with ⟨w, hw, heq⟩; exact hz w hw heq
      rw [PiProc.mapNames_input, PiProc.mapNames_input, hsubst_eq_replace hz hsub]
      exact .alpha_input hz'
    | @alpha_new y z P P' hz hsub =>
      have hz' : q z ∉ piAllNames (P.mapNames q) := by
        intro hmem; rcases hall_mem.1 hmem with ⟨w, hw, heq⟩; exact hz w hw heq
      rw [PiProc.mapNames_new, PiProc.mapNames_new, hsubst_eq_replace hz hsub]
      exact .alpha_new hz'
    | par_congr _ _ ih₁ ih₂ => simp only [PiProc.mapNames_par]; exact .par_congr ih₁ ih₂
    | input_congr _ ih => simp only [PiProc.mapNames_input]; exact .input_congr ih
    | new_congr _ ih => simp only [PiProc.mapNames_new]; exact .new_congr ih
    | rep_congr _ ih => simp only [PiProc.mapNames_rep]; exact .rep_congr ih
  have hred_fwd : ∀ {P Q : PiProc RhoName},
      PiRhoRed P Q → PiRed freshQ (P.mapNames q) (Q.mapNames q) := by
    intro P Q h
    induction h with
    | comm hsub =>
      rw [PiProc.mapNames_par, PiProc.mapNames_input, PiProc.mapNames_output, hsubst_fwd hsub]
      exact .comm _ _ _ _
    | par _ ih => simp only [PiProc.mapNames_par]; exact .par ih
    | new _ ih => simp only [PiProc.mapNames_new]; exact .new ih
    | equiv h₁ _ h₂ ih => exact .equiv (hcong_fwd h₁) ih (hcong_fwd h₂)
  have hrep_lift_replace : ∀ {z y : RhoNameQ} {A : PiProc RhoNameQ},
      z ∉ piAllNames A →
      PiRhoSubst (out z) (out y) (A.mapNames out) ((piReplaceFree z y A).mapNames out) := by
    intro z y A hz
    have hif_pos : ∀ {a : RhoNameQ}, RhoNameEq (out a) (out y) →
        RhoNameEq (out (if a = y then z else a)) (out z) := fun h ↦ by
      simp only [hout_inj.1 h, ↓reduceIte]; exact .refl _
    have hif_neg : ∀ {a : RhoNameQ}, ¬ RhoNameEq (out a) (out y) →
        RhoNameEq (out (if a = y then z else a)) (out a) := fun {a} h ↦ by
      have hne : a ≠ y := fun h' ↦ h (hout_inj.2 h')
      simp only [hne, ↓reduceIte]; exact .refl _
    induction A with
    | zero => simp only [PiProc.mapNames_zero, piReplaceFree_zero]; exact .zero
    | output x u =>
      simp only [PiProc.mapNames_output, piReplaceFree_output]
      exact .output hif_pos hif_neg hif_pos hif_neg
    | par A₁ A₂ ih₁ ih₂ =>
      simp only [piAllNames_par, Finset.mem_union, not_or] at hz
      simp only [PiProc.mapNames_par, piReplaceFree_par]
      exact .par (ih₁ hz.1) (ih₂ hz.2)
    | rep A₁ ih =>
      simp only [piAllNames_rep] at hz
      simp only [PiProc.mapNames_rep, piReplaceFree_rep]
      exact .rep (ih hz)
    | input w x A₁ ih =>
      simp only [piAllNames_input, Finset.mem_insert, not_or] at hz
      simp only [PiProc.mapNames_input, piReplaceFree_input]
      by_cases hwy : w = y
      · simp only [hwy, ↓reduceIte, PiProc.mapNames_input]
        exact .input_bound (.refl _) hif_pos hif_neg
      · simp only [hwy, ↓reduceIte, PiProc.mapNames_input]
        exact .input_free (fun h ↦ hwy (hout_inj.1 h))
          (fun h ↦ hz.1 (hout_inj.1 h).symm) hif_pos hif_neg (ih hz.2.2)
    | new w A₁ ih =>
      simp only [piAllNames_new, Finset.mem_insert, not_or] at hz
      simp only [PiProc.mapNames_new, piReplaceFree_new]
      by_cases hwy : w = y
      · simp only [hwy, ↓reduceIte, PiProc.mapNames_new]
        exact .new_bound (.refl _)
      · simp only [hwy, ↓reduceIte, PiProc.mapNames_new]
        exact .new_free (fun h ↦ hwy (hout_inj.1 h))
          (fun h ↦ hz.1 (hout_inj.1 h).symm) (ih hz.2)
  have hcong_lift : ∀ {A B : PiProc RhoNameQ},
      PiStructCong A B → PiRhoStructCong (A.mapNames out) (B.mapNames out) := by
    intro A B h
    induction h with
    | refl _ => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | par_comm _ _ => simp only [PiProc.mapNames_par]; exact .par_comm _ _
    | par_assoc _ _ _ => simp only [PiProc.mapNames_par]; exact .par_assoc _ _ _
    | par_zero _ => simp only [PiProc.mapNames_par, PiProc.mapNames_zero]; exact .par_zero _
    | scope_zero _ => simp only [PiProc.mapNames_new, PiProc.mapNames_zero]; exact .scope_zero _
    | scope_idem _ _ => simp only [PiProc.mapNames_new]; exact .scope_idem _ _
    | scope_swap _ _ _ => simp only [PiProc.mapNames_new]; exact .scope_swap _ _ _
    | @scope_extr x A C hx =>
      simp only [PiProc.mapNames_par, PiProc.mapNames_new]
      refine .scope_extr fun hmem ↦ hx ?_
      have h1 := (hfree_iff (out x) (A.mapNames out)).1 hmem
      rw [piProc_mapNames_comp, show q ∘ out = id from funext hq_out, piProc_mapNames_id,
        hq_out] at h1
      exact h1
    | rep_unfold _ => simp only [PiProc.mapNames_rep, PiProc.mapNames_par]; exact .rep_unfold _
    | @alpha_input y z x A hz =>
      simp only [PiProc.mapNames_input]
      refine .alpha_input (fun w hw heq ↦ hz ?_) (hrep_lift_replace hz)
      have h1 : q (out z) ∈ piAllNames ((A.mapNames out).mapNames q) :=
        hall_mem.2 ⟨w, hw, heq⟩
      rw [piProc_mapNames_comp, show q ∘ out = id from funext hq_out, piProc_mapNames_id,
        hq_out] at h1
      exact h1
    | @alpha_new y z A hz =>
      simp only [PiProc.mapNames_new]
      refine .alpha_new (fun w hw heq ↦ hz ?_) (hrep_lift_replace hz)
      have h1 : q (out z) ∈ piAllNames ((A.mapNames out).mapNames q) :=
        hall_mem.2 ⟨w, hw, heq⟩
      rw [piProc_mapNames_comp, show q ∘ out = id from funext hq_out, piProc_mapNames_id,
        hq_out] at h1
      exact h1
    | par_congr _ _ ih₁ ih₂ => simp only [PiProc.mapNames_par]; exact .par_congr ih₁ ih₂
    | input_congr _ ih => simp only [PiProc.mapNames_input]; exact .input_congr ih
    | new_congr _ ih => simp only [PiProc.mapNames_new]; exact .new_congr ih
    | rep_congr _ ih => simp only [PiProc.mapNames_rep]; exact .rep_congr ih
  have hsubst_lift : ∀ (v y : RhoNameQ) (A : PiProc RhoNameQ),
      ∃ A₀ B₀ : PiProc RhoName,
        PiRhoStructCong (A.mapNames out) A₀ ∧
        PiRhoSubst (out v) (out y) A₀ B₀ ∧
        PiRhoStructCong B₀ ((piSubst freshQ v y A).mapNames out) := by
    intro v y A
    have hif_pos : ∀ {a : RhoNameQ}, RhoNameEq (out a) (out y) →
        RhoNameEq (out (if a = y then v else a)) (out v) := fun h ↦ by
      simp only [hout_inj.1 h, ↓reduceIte]; exact .refl _
    have hif_neg : ∀ {a : RhoNameQ}, ¬ RhoNameEq (out a) (out y) →
        RhoNameEq (out (if a = y then v else a)) (out a) := fun {a} h ↦ by
      have hne : a ≠ y := fun h' ↦ h (hout_inj.2 h')
      simp only [hne, ↓reduceIte]; exact .refl _
    induction hsz : piProcSize A using Nat.strong_induction_on generalizing A with
    | _ n ih =>
      cases A with
      | zero =>
        exact ⟨.zero, .zero, by simp only [PiProc.mapNames_zero]; exact .refl _,
          .zero, by simp only [piSubst_zero, PiProc.mapNames_zero]; exact .refl _⟩
      | output x u =>
        refine ⟨.output (out x) (out u),
          .output (out (if x = y then v else x)) (out (if u = y then v else u)),
          by simp only [PiProc.mapNames_output]; exact .refl _,
          .output hif_pos hif_neg hif_pos hif_neg,
          by simp only [piSubst_output, PiProc.mapNames_output]; exact .refl _⟩
      | par A₁ A₂ =>
        simp only [piProcSize_par] at hsz
        rcases ih _ (by omega) A₁ rfl with ⟨A₁₀, B₁₀, hA₁, hs₁, hB₁⟩
        rcases ih _ (by omega) A₂ rfl with ⟨A₂₀, B₂₀, hA₂, hs₂, hB₂⟩
        exact ⟨.par A₁₀ A₂₀, .par B₁₀ B₂₀,
          by simp only [PiProc.mapNames_par]; exact .par_congr hA₁ hA₂, .par hs₁ hs₂,
          by simp only [piSubst_par, PiProc.mapNames_par]; exact .par_congr hB₁ hB₂⟩
      | rep A₁ =>
        simp only [piProcSize_rep] at hsz
        rcases ih _ (by omega) A₁ rfl with ⟨A₁₀, B₁₀, hA₁, hs₁, hB₁⟩
        exact ⟨.rep A₁₀, .rep B₁₀,
          by simp only [PiProc.mapNames_rep]; exact .rep_congr hA₁, .rep hs₁,
          by simp only [piSubst_rep, PiProc.mapNames_rep]; exact .rep_congr hB₁⟩
      | input w x A₁ =>
        simp only [piProcSize_input] at hsz
        rw [piSubst_input]
        by_cases h1 : w = y ∨ y ∉ piFreeNames A₁
        · simp only [h1, ↓reduceIte, PiProc.mapNames_input]
          refine ⟨.input (out w) (out x) (A₁.mapNames out),
            .input (out w) (out (if x = y then v else x)) (A₁.mapNames out),
            .refl _, ?_, .refl _⟩
          rcases h1 with rfl | hnf
          · exact .input_bound (.refl _) hif_pos hif_neg
          · have hnf' : ¬ piRhoFree (out y) (A₁.mapNames out) := by
              intro hmem
              have hq1 := (hfree_iff (out y) (A₁.mapNames out)).1 hmem
              rw [piProc_mapNames_comp, show q ∘ out = id from funext hq_out, piProc_mapNames_id,
                hq_out] at hq1
              exact hnf hq1
            exact .input_notFree hnf' hif_pos hif_neg
        · push Not at h1
          by_cases h2 : w = v
          · simp only [show ¬(w = y ∨ y ∉ piFreeNames A₁) by tauto, ↓reduceIte]
            simp only [h2, ↓reduceIte, PiProc.mapNames_input]
            set w' := freshQ (piAllNames A₁ ∪ {v, y, v})
            have hw'_not : w' ∉ piAllNames A₁ ∪ {v, y, v} := hfreshQ _
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw'_not
            rcases ih _ (by rw [piProcSize_replaceFree]; omega) (piReplaceFree w' v A₁) rfl with
              ⟨R₀, S₀, hR₀, hsR, hS₀⟩
            have halpha : PiRhoStructCong (.input (out v) (out x) (A₁.mapNames out))
                (.input (out w') (out x) ((piReplaceFree w' v A₁).mapNames out)) := by
              have h := hcong_lift (.alpha_input (y := v) (x := x) hw'_not.1)
              simpa only [PiProc.mapNames_input] using h
            refine ⟨.input (out w') (out x) R₀,
              .input (out w') (out (if x = y then v else x)) S₀,
              .trans (h2 ▸ halpha) (.input_congr hR₀), ?_, .input_congr hS₀⟩
            exact .input_free (fun h ↦ hw'_not.2.2.1 (hout_inj.1 h))
              (fun h ↦ hw'_not.2.1 (hout_inj.1 h)) hif_pos hif_neg hsR
          · simp only [show ¬(w = y ∨ y ∉ piFreeNames A₁) by tauto, ↓reduceIte]
            simp only [h2, ↓reduceIte, PiProc.mapNames_input]
            rcases ih _ (by omega) A₁ rfl with ⟨R₀, S₀, hR₀, hsR, hS₀⟩
            refine ⟨.input (out w) (out x) R₀,
              .input (out w) (out (if x = y then v else x)) S₀,
              .input_congr hR₀, ?_, .input_congr hS₀⟩
            exact .input_free (fun h ↦ h1.1 (hout_inj.1 h))
              (fun h ↦ h2 (hout_inj.1 h)) hif_pos hif_neg hsR
      | new w A₁ =>
        simp only [piProcSize_new] at hsz
        rw [piSubst_new]
        by_cases h1 : w = y ∨ y ∉ piFreeNames A₁
        · simp only [h1, ↓reduceIte, PiProc.mapNames_new]
          refine ⟨.new (out w) (A₁.mapNames out), .new (out w) (A₁.mapNames out),
            .refl _, ?_, .refl _⟩
          rcases h1 with rfl | hnf
          · exact .new_bound (.refl _)
          · have hnf' : ¬ piRhoFree (out y) (A₁.mapNames out) := by
              intro hmem
              have hq1 := (hfree_iff (out y) (A₁.mapNames out)).1 hmem
              rw [piProc_mapNames_comp, show q ∘ out = id from funext hq_out, piProc_mapNames_id,
                hq_out] at hq1
              exact hnf hq1
            exact .new_notFree hnf'
        · push Not at h1
          by_cases h2 : w = v
          · simp only [show ¬(w = y ∨ y ∉ piFreeNames A₁) by tauto, ↓reduceIte]
            simp only [h2, ↓reduceIte, PiProc.mapNames_new]
            set w' := freshQ (piAllNames A₁ ∪ {v, y, v})
            have hw'_not : w' ∉ piAllNames A₁ ∪ {v, y, v} := hfreshQ _
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw'_not
            rcases ih _ (by rw [piProcSize_replaceFree]; omega) (piReplaceFree w' v A₁) rfl with
              ⟨R₀, S₀, hR₀, hsR, hS₀⟩
            have halpha : PiRhoStructCong (.new (out v) (A₁.mapNames out))
                (.new (out w') ((piReplaceFree w' v A₁).mapNames out)) := by
              have h := hcong_lift (.alpha_new (y := v) hw'_not.1)
              simpa only [PiProc.mapNames_new] using h
            refine ⟨.new (out w') R₀, .new (out w') S₀,
              .trans (h2 ▸ halpha) (.new_congr hR₀), ?_, .new_congr hS₀⟩
            exact .new_free (fun h ↦ hw'_not.2.2.1 (hout_inj.1 h))
              (fun h ↦ hw'_not.2.1 (hout_inj.1 h)) hsR
          · simp only [show ¬(w = y ∨ y ∉ piFreeNames A₁) by tauto, ↓reduceIte]
            simp only [h2, ↓reduceIte, PiProc.mapNames_new]
            rcases ih _ (by omega) A₁ rfl with ⟨R₀, S₀, hR₀, hsR, hS₀⟩
            refine ⟨.new (out w) R₀, .new (out w) S₀, .new_congr hR₀, ?_, .new_congr hS₀⟩
            exact .new_free (fun h ↦ h1.1 (hout_inj.1 h)) (fun h ↦ h2 (hout_inj.1 h)) hsR
  have hred_lift : ∀ {A B : PiProc RhoNameQ},
      PiRed freshQ A B → PiRhoRed (A.mapNames out) (B.mapNames out) := by
    intro A B h
    induction h with
    | comm y₀ x₀ v₀ body₀ =>
      simp only [PiProc.mapNames_par, PiProc.mapNames_input, PiProc.mapNames_output]
      rcases hsubst_lift v₀ y₀ body₀ with ⟨A₀, B₀, hA₀, hs, hB₀⟩
      exact .equiv (.par_congr (.input_congr hA₀) (.refl _)) (.comm hs) hB₀
    | par _ ih => simp only [PiProc.mapNames_par]; exact .par ih
    | new _ ih => simp only [PiProc.mapNames_new]; exact .new ih
    | equiv h₁ _ h₂ ih => exact .equiv (hcong_lift h₁) ih (hcong_lift h₂)
  have hbarb_iff : ∀ (P : PiProc RhoName) (x : RhoName),
      PiRhoBarb N P x ↔ PiBarb (q '' N) (P.mapNames q) (q x) := by
    intro P x
    constructor
    · intro h
      induction h with
      | @out x₀ y₀ v₀ hy₀ hxy =>
        simp only [PiProc.mapNames_output]
        exact .out ⟨y₀, hy₀, (toRhoNameQ_eq hxy).symm⟩
      | parL _ ih => simp only [PiProc.mapNames_par]; exact .parL ih
      | parR _ ih => simp only [PiProc.mapNames_par]; exact .parR ih
      | new _ hxa ih =>
        simp only [PiProc.mapNames_new]
        exact .new ih (fun h ↦ hxa (toRhoNameQ_exact h))
      | equiv hc _ ih => exact .equiv (hcong_fwd hc) ih
    · intro h
      have hlift : ∀ {A : PiProc RhoNameQ} {r : RhoNameQ},
          PiBarb (q '' N) A r → PiRhoBarb N (A.mapNames out) (out r) := by
        intro A r hb
        induction hb with
        | @out r₀ v₀ hr =>
          simp only [PiProc.mapNames_output]
          rcases hr with ⟨y₀, hy₀, hyr⟩
          exact .out hy₀ (toRhoNameQ_exact ((hq_out r₀).trans hyr.symm))
        | parL _ ih => simp only [PiProc.mapNames_par]; exact .parL ih
        | parR _ ih => simp only [PiProc.mapNames_par]; exact .parR ih
        | new _ hxa ih =>
          simp only [PiProc.mapNames_new]
          exact .new ih (fun h ↦ hxa (hout_inj.1 h))
        | equiv hc _ ih => exact .equiv (hcong_lift hc) ih
      have h1 := hlift h
      have h2 : PiRhoStructCong P ((P.mapNames q).mapNames out) := by
        rw [piProc_mapNames_comp]
        exact piRhoStructCong_mapRep (out ∘ q) hout_eq hout_idem P
      have h3 : PiRhoBarb N P (out (q x)) := .equiv h2 h1
      have hbarb_nameEq : ∀ {R : PiProc RhoName} {u₁ u₂ : RhoName},
          RhoNameEq u₁ u₂ → PiRhoBarb N R u₁ → PiRhoBarb N R u₂ := by
        intro R u₁ u₂ hu hb
        induction hb with
        | @out x₀ y₀ v₀ hy₀ hxy =>
          have hcong : PiRhoStructCong (.output x₀ v₀) (.output u₂ v₀) := by
            by_cases hvx : RhoNameEq v₀ x₀
            · have hA : PiRhoStructCong (.output x₀ v₀) (.output u₂ u₂) :=
                .name_eq hu.symm (.output (fun _ ↦ .refl _) (fun h ↦ (h (.refl _)).elim)
                  (fun _ ↦ .refl _) (fun h ↦ (h hvx).elim))
              have hB : PiRhoStructCong (.output u₂ v₀) (.output u₂ u₂) :=
                .name_eq (hu.symm.trans hvx.symm) (.output (fun _ ↦ .refl _) (fun _ ↦ .refl _)
                  (fun _ ↦ .refl _) (fun h ↦ (h (.refl _)).elim))
              exact .trans hA (.symm hB)
            · exact .name_eq hu.symm (.output (fun _ ↦ .refl _) (fun h ↦ (h (.refl _)).elim)
                (fun h ↦ (hvx h).elim) (fun _ ↦ .refl _))
          exact .equiv hcong (.out hy₀ (hu.symm.trans hxy))
        | parL _ ih => exact .parL (ih hu)
        | parR _ ih => exact .parR (ih hu)
        | new _ hxa ih => exact .new (ih hu) (fun h ↦ hxa (hu.trans h))
        | equiv hc _ ih => exact .equiv hc (ih hu)
      exact hbarb_nameEq (hout_eq x) h3
  let S₂ : BarbedSystem (PiProc RhoNameQ) RhoName :=
    { redSet := {p | PiRed freshQ p.1 p.2}
      barbSet := {t | PiBarb (q '' t.1) t.2.1 (q t.2.2)} }
  have hS₂_multi : ∀ {A B : PiProc RhoNameQ},
      (piBarbedSystem freshQ).MultiRed A B → S₂.MultiRed A B := fun {A _} h ↦
    BarbedSystem.multiRed_preserves (S := piBarbedSystem freshQ)
      (Inv := fun C ↦ S₂.MultiRed A C)
      (fun _ _ hAC hstep ↦ S₂.multiRed_trans hAC
        (S₂.multiRed_single ((piBarbedSystem_red ..).1 hstep)))
      h (S₂.multiRed_refl A)
  have hS₂_bisim : S₂.BarbedBisimilar N
      ((PiProc.par (.par (.input y a (.output b y)) (.input z b (.output z d)))
        (.output a c)).mapNames q)
      ((PiProc.par (.par (.input y a (.output b c)) (.input z b (.output z d)))
        (.output a c)).mapNames q) := by
    have hpi := pi_chain_bisim hfreshQ (y := q y) (a := q a) (b := q b) (c := q c) (d := q d)
      (z := q z) (fun h ↦ hyb (toRhoNameQ_exact h)) (fun h ↦ hyc (toRhoNameQ_exact h))
      (fun h ↦ hab (toRhoNameQ_exact h)) (q '' N)
    simp only [PiProc.mapNames_par, PiProc.mapNames_input, PiProc.mapNames_output]
    rw [piWeakBarbedBisim_iff, BarbedSystem.barbedBisimilar_iff] at hpi
    rcases hpi with ⟨R, hR, hrel⟩
    refine S₂.barbedBisimilar_of_rel (R := R) ⟨hR.symm, ?_, ?_⟩ hrel
    · intro A B A' hAB hstep
      rcases hR.sim_red hAB ((piBarbedSystem_red ..).2 hstep) with ⟨B', hBB', hR'⟩
      exact ⟨B', hS₂_multi hBB', hR'⟩
    · intro A B x hAB hbarb
      rcases (BarbedSystem.weakBarb_iff (S := piBarbedSystem freshQ)).1
        (hR.sim_barb hAB ((piBarbedSystem_barb ..).2 hbarb)) with ⟨B', hBB', hB'⟩
      exact (BarbedSystem.weakBarb_iff (S := S₂)).2
        ⟨B', hS₂_multi hBB', (piBarbedSystem_barb ..).1 hB'⟩
  rw [piRhoWeakBarbedBisim_iff]
  refine (BarbedSystem.barbedBisimilar_iff_of_embed (S₁ := piRhoBarbedSystem) (S₂ := S₂)
    (Inv := fun _ ↦ True) (f := fun P ↦ P.mapNames q)
    (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ hstep ↦ hred_fwd ((piRhoBarbedSystem_red ..).1 hstep))
    (fun P Q' _ hstep ↦ ?_)
    (fun P x _ ↦ (piRhoBarbedSystem_barb ..).trans (hbarb_iff P x))
    trivial trivial).2 hS₂_bisim
  refine ⟨Q'.mapNames out, (piRhoBarbedSystem_red ..).2 ?_, ?_⟩
  · have hPeq : PiRhoStructCong P ((P.mapNames q).mapNames out) := by
      rw [piProc_mapNames_comp]
      exact piRhoStructCong_mapRep (out ∘ q) hout_eq hout_idem P
    exact .equiv hPeq (hred_lift hstep) (.refl _)
  · rw [piProc_mapNames_comp, show q ∘ out = id from funext hq_out, piProc_mapNames_id]

end Papers.arxiv_1703_07054
