module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Mommen, Bart Jacobs, "Verifying C++
   Dynamic Binding", arXiv:2306.02073, https://arxiv.org/abs/2306.02073. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2306_02073.Equivariance

import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count
import Mathlib.Order.CompleteLattice.Basic

/-!
# Assertion Semantics, Knaster–Tarski Predicate Fixpoint, and Weakening Soundness

This module formalizes assertion semantics $I, h \vDash P$, the least-fixpoint predicate
interpretation $I_{\mathrm{program}}$ via Knaster–Tarski (`OrderHom.lfp`), and the assertion
weakening calculus $\Gamma \vdash P \Rightarrow_a Q$ from Niels Mommen and Bart Jacobs,
*Verifying C++ Dynamic Binding* (`arXiv:2306.02073`, Section 3.1, Appendix B, and Appendix D).

## Main definitions

- `PredInterp`: semantic interpretation of abstract predicate families.
- `Sat`: assertion satisfaction $I, h \vDash P$ with the sharp repair requiring
  `ValidPtr prog o ∧ ∃ o', Downcast o C o'` on `Asn.dyn` (aligning `dyn(o, C)` with
  `cted(o, C)` and `o -> p_C(ν̄)`).
- `predStep`, `predInterp`, `Satisfies`: monotone operator $F$, least fixpoint
  $I_{\mathrm{program}} = \mathrm{lfp}(F)$, and program-level satisfaction $h \vDash P$.
- `AsnWeaken`: assertion weakening $\Gamma \vdash P \Rightarrow_a Q$ (`ADyntype` split and
  guarded join with `C' ∉ bases(C)`, `AFrame`, `ATrans`, `AMoveCted`, `AImply`, `AMovePred`,
  `APredDef`).

## Main results

- `asn_mono` (Lemma 1, `\label{lem:asn-mono}`): monotonicity of `Sat` in `I`.
- `predStep_predInterp`: fixpoint equation $F(I_{\mathrm{program}}) = I_{\mathrm{program}}$.
- `asnWeaken_sound` (Lemma 2, Soundness of assertion weakening):
  `prog.WellFormed → AsnWeaken prog P Q → Satisfies prog h P → Satisfies prog h Q`.
- `satisfies_mono_heap`, `satisfies_add_alloc_iff`, `satisfies_subst_mono`,
  `satisfies_renameId_iff`, `asnWeaken_renameId`: structural and equivariance properties.
-/

public section

namespace Papers.arxiv_2306_02073

/-- Predicate interpretation $I \subseteq \mathrm{Heap} \times \mathcal{O} \times
\mathrm{PredName} \times \mathcal{C} \times \overline{\nu}$ (Section 3.1 & Appendix D). -/
public abbrev PredInterp := Set (Heap × ObjPtr × PredName × ClassName × List AVal)

/-- Structural depth of an assertion (invariant under substitution and ID renaming). -/
@[expose] public def Asn.depth : Asn → ℕ
  | .true | .false | .eq _ _ | .field _ _ _ | .pred _ _ _ _ | .cted _ _ | .dyn _ _ => 0
  | .and P Q | .or P Q | .sep P Q => max P.depth Q.depth + 1
  | .exists_ _ P => P.depth + 1

theorem asn_depth_substEnv (σ : VarName → Option AVal) (P : Asn) :
    (P.substEnv σ).depth = P.depth := by
  induction P generalizing σ with
  | true | false | eq _ _ | field _ _ _ | pred _ _ _ _ | cted _ _ | dyn _ _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | sep _ _ ih₁ ih₂ =>
      simp [Asn.depth, ih₁, ih₂]
  | exists_ _ _ ih => simp [Asn.depth, ih]

theorem asn_depth_renameId (π : ℕ ≃ ℕ) (P : Asn) :
    (P.renameId π).depth = P.depth := by
  induction P with
  | true | false | eq _ _ | field _ _ _ | pred _ _ _ _ | cted _ _ | dyn _ _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | sep _ _ ih₁ ih₂ =>
      simp [Asn.depth, ih₁, ih₂]
  | exists_ _ _ ih => simp [Asn.depth, ih]

/-- Assertion satisfaction $I, h \vDash P$ (Appendix B, with the sharp downcast/validity repair
on `dyn(o, C)` matching `cted(o, C)` and predicate assertions). -/
@[expose] public def Sat (prog : Program) (I : PredInterp) : Heap → Asn → Prop
  | _, .true => True
  | _, .false => False
  | _, .eq e₁ e₂ =>
      ∃ ν₁ ν₂, evalAExpr e₁ = some ν₁ ∧ evalAExpr e₂ = some ν₂ ∧ ν₁ = ν₂
  | h, .and P Q => Sat prog I h P ∧ Sat prog I h Q
  | h, .or P Q => Sat prog I h P ∨ Sat prog I h Q
  | h, .sep P Q => ∃ h₁ h₂, h = h₁ + h₂ ∧ Sat prog I h₁ P ∧ Sat prog I h₂ Q
  | h, .exists_ x P => ∃ ν : AVal, Sat prog I h (P.subst x ν)
  | h, .field e₁ f e₂ =>
      ∃ o v, evalAExpr e₁ = some (.val (.obj o)) ∧ evalAExpr e₂ = some (.val v) ∧
        Resource.field o f v ∈ h
  | h, .pred e p idx args =>
      ∃ o C νs o',
        evalAExpr e = some (.val (.obj o)) ∧
        evalAExpr idx = some (.cls C) ∧
        args.map evalAExpr = νs.map some ∧
        ValidPtr prog o ∧
        Downcast o C o' ∧
        (h, o', p, C, νs) ∈ I
  | h, .cted e idx =>
      ∃ o C o',
        evalAExpr e = some (.val (.obj o)) ∧
        evalAExpr idx = some (.cls C) ∧
        ValidPtr prog o ∧
        Downcast o C o' ∧
        Resource.cted o' C ∈ h
  | h, .dyn e idx =>
      ∃ o C o',
        evalAExpr e = some (.val (.obj o)) ∧
        evalAExpr idx = some (.cls C) ∧
        ValidPtr prog o ∧
        Downcast o C o' ∧
        dtype prog o C ≤ h
termination_by _ P => P.depth
decreasing_by
  all_goals simp [Asn.depth, Asn.subst, asn_depth_substEnv]
  all_goals omega

/-- **Lemma 1 (`\label{lem:asn-mono}`, `main.tex:989-992`)**:
The semantics of assertions is monotonic in the predicate interpretation $I$:
$I \subseteq I' \land I, h \vDash P \Rightarrow I', h \vDash P$. -/
theorem asn_mono {prog : Program} {I I' : PredInterp} (hsub : I ⊆ I') :
    ∀ {P : Asn} {h : Heap}, Sat prog I h P → Sat prog I' h P := by
  intro P
  have hrec : ∀ n, ∀ P : Asn, P.depth = n → ∀ {h : Heap},
      Sat prog I h P → Sat prog I' h P := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro P hdp h hsat
        cases P with
        | true => simp [Sat]
        | false => simp [Sat] at hsat
        | eq _ _ => simpa [Sat] using hsat
        | and P₁ P₂ =>
            simp only [Sat] at hsat ⊢
            exact ⟨ih P₁.depth (by simp [Asn.depth] at hdp; omega) P₁ rfl hsat.1,
              ih P₂.depth (by simp [Asn.depth] at hdp; omega) P₂ rfl hsat.2⟩
        | or P₁ P₂ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with h₁ | h₂
            · exact .inl (ih P₁.depth (by simp [Asn.depth] at hdp; omega) P₁ rfl h₁)
            · exact .inr (ih P₂.depth (by simp [Asn.depth] at hdp; omega) P₂ rfl h₂)
        | sep P₁ P₂ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with ⟨h₁, h₂, rfl, hp, hq⟩
            exact ⟨h₁, h₂, rfl,
              ih P₁.depth (by simp [Asn.depth] at hdp; omega) P₁ rfl hp,
              ih P₂.depth (by simp [Asn.depth] at hdp; omega) P₂ rfl hq⟩
        | exists_ x P₁ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with ⟨ν, hP⟩
            exact ⟨ν, ih P₁.depth (by simp [Asn.depth] at hdp; omega) (P₁.subst x ν)
              (by simp [Asn.subst_eq_substEnv, asn_depth_substEnv]) hP⟩
        | field _ _ _ => simpa [Sat] using hsat
        | pred _ _ _ _ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with ⟨o, C, νs, o', h1, h2, h3, h4, h5, hmem⟩
            exact ⟨o, C, νs, o', h1, h2, h3, h4, h5, hsub hmem⟩
        | cted _ _ => simpa [Sat] using hsat
        | dyn _ _ => simpa [Sat] using hsat
  exact fun {h} => hrec P.depth P rfl

/-- Predicate interpretation step operator $F(I)$ (Appendix D, `main.tex:999-1006`). -/
public def predStepFun (prog : Program) (I : PredInterp) : PredInterp :=
  { t | ∃ cls ∈ prog.classes, cls.name = t.2.2.2.1 ∧
      ∃ pd ∈ cls.preds, pd.name = t.2.2.1 ∧
      t.2.2.2.2.length = pd.params.length ∧
      Sat prog I t.1 (pd.body.substThisAArgs t.2.1 pd.params t.2.2.2.2) }

/-- Monotone `OrderHom` packaging of $F$ for Knaster–Tarski. -/
public def predStep (prog : Program) : PredInterp →o PredInterp :=
  ⟨predStepFun prog, by
    intro I I' hsub t ht
    rcases ht with ⟨cls, hcls, hname, pd, hpd, hpname, hlen, hsat⟩
    exact ⟨cls, hcls, hname, pd, hpd, hpname, hlen, asn_mono hsub hsat⟩⟩

/-- Program predicate interpretation $I_{\mathrm{program}} = \bigcap \{I \mid F(I) \subseteq I\}$
defined via Mathlib's Knaster–Tarski least fixpoint `OrderHom.lfp` (`main.tex:1008-1010`). -/
public def predInterp (prog : Program) : PredInterp :=
  OrderHom.lfp (predStep prog)

/-- Knaster–Tarski fixpoint identity $F(I_{\mathrm{program}}) = I_{\mathrm{program}}$. -/
theorem predStep_predInterp (prog : Program) :
    predStep prog (predInterp prog) = predInterp prog :=
  OrderHom.map_lfp (predStep prog)

/-- Program-level assertion satisfaction $h \vDash P \iff I_{\mathrm{program}}, h \vDash P$. -/
@[expose] public def Satisfies (prog : Program) (h : Heap) (P : Asn) : Prop :=
  Sat prog (predInterp prog) h P

/-! ### Structural Properties of `Sat` and `Satisfies` -/

/-- Heap monotonicity of `Sat` when `I` is upward-closed in the heap component. -/
theorem sat_mono_heap {prog : Program} {I : PredInterp}
    (hI : ∀ {h₁ h₂ o p C νs}, h₁ ≤ h₂ → (h₁, o, p, C, νs) ∈ I → (h₂, o, p, C, νs) ∈ I) :
    ∀ {P : Asn} {h₁ h₂ : Heap}, h₁ ≤ h₂ → Sat prog I h₁ P → Sat prog I h₂ P := by
  intro P
  have hrec : ∀ n, ∀ P : Asn, P.depth = n → ∀ {h₁ h₂ : Heap},
      h₁ ≤ h₂ → Sat prog I h₁ P → Sat prog I h₂ P := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro P hdp h₁ h₂ hle hsat
        cases P with
        | true => simp [Sat]
        | false => simp [Sat] at hsat
        | eq _ _ => simpa [Sat] using hsat
        | and P₁ P₂ =>
            simp only [Sat] at hsat ⊢
            exact ⟨ih P₁.depth (by simp [Asn.depth] at hdp; omega) P₁ rfl hle hsat.1,
              ih P₂.depth (by simp [Asn.depth] at hdp; omega) P₂ rfl hle hsat.2⟩
        | or P₁ P₂ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with h₁' | h₂'
            · exact .inl (ih P₁.depth (by simp [Asn.depth] at hdp; omega) P₁ rfl hle h₁')
            · exact .inr (ih P₂.depth (by simp [Asn.depth] at hdp; omega) P₂ rfl hle h₂')
        | sep P₁ P₂ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with ⟨ha, hb, rfl, hpa, hqb⟩
            obtain ⟨r, rfl⟩ := Multiset.le_iff_exists_add.mp hle
            exact ⟨ha + r, hb,
              by rw [Multiset.add_assoc, Multiset.add_comm hb r, ← Multiset.add_assoc],
              ih P₁.depth (by simp [Asn.depth] at hdp; omega) P₁ rfl (Multiset.le_add_right ha r)
                hpa,
              hqb⟩
        | exists_ x P₁ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with ⟨ν, hP⟩
            exact ⟨ν, ih P₁.depth (by simp [Asn.depth] at hdp; omega) (P₁.subst x ν)
              (by simp [Asn.subst_eq_substEnv, asn_depth_substEnv]) hle hP⟩
        | field _ _ _ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with ⟨o, v, h1, h2, hmem⟩
            exact ⟨o, v, h1, h2, Multiset.mem_of_le hle hmem⟩
        | pred _ _ _ _ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with ⟨o, C, νs, o', h1, h2, h3, h4, h5, hmem⟩
            exact ⟨o, C, νs, o', h1, h2, h3, h4, h5, hI hle hmem⟩
        | cted _ _ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with ⟨o, C, o', h1, h2, h3, h4, hmem⟩
            exact ⟨o, C, o', h1, h2, h3, h4, Multiset.mem_of_le hle hmem⟩
        | dyn _ _ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with ⟨o, C, o', h1, h2, h3, h4, hsub⟩
            exact ⟨o, C, o', h1, h2, h3, h4, le_trans hsub hle⟩
  exact fun {h₁ h₂} => hrec P.depth P rfl

/-- `predInterp prog` is upward-closed in the heap component. -/
theorem predInterp_mono_heap (prog : Program) {h₁ h₂ : Heap} {o : ObjPtr} {p : PredName}
    {C : ClassName} {νs : List AVal} (hle : h₁ ≤ h₂)
    (hmem : (h₁, o, p, C, νs) ∈ predInterp prog) :
    (h₂, o, p, C, νs) ∈ predInterp prog := by
  let I : PredInterp :=
    { t | ∀ h', t.1 ≤ h' → (h', t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2) ∈ predInterp prog }
  have hI_mono : ∀ {a b o' p' C' νs'}, a ≤ b →
      (a, o', p', C', νs') ∈ I → (b, o', p', C', νs') ∈ I := by
    intro a b o' p' C' νs' hab ha h' hbh'
    exact ha h' (le_trans hab hbh')
  have hpre : predStep prog I ≤ I := by
    intro t ht h' hle'
    rcases ht with ⟨cls, hcls, hname, pd, hpd, hpname, hlen, hsat⟩
    rw [← predStep_predInterp prog]
    refine ⟨cls, hcls, hname, pd, hpd, hpname, hlen, ?_⟩
    have hsat' := sat_mono_heap hI_mono hle' hsat
    have hI_sub : I ⊆ predInterp prog := fun x hx => hx x.1 le_rfl
    exact asn_mono hI_sub hsat'
  have hlfp : predInterp prog ≤ I := OrderHom.lfp_le (predStep prog) hpre
  exact hlfp hmem h₂ hle

/-- Affine / intuitionistic heap monotonicity of program-level satisfaction $h \vDash P$. -/
theorem satisfies_mono_heap {prog : Program} {h₁ h₂ : Heap} {P : Asn}
    (hle : h₁ ≤ h₂) (hsat : Satisfies prog h₁ P) : Satisfies prog h₂ P :=
  sat_mono_heap (fun hle' hm => predInterp_mono_heap prog hle' hm) hle hsat

/-- Stripping unused `Resource.alloc` tokens preserves `Sat` when `I` is closed under stripping. -/
private theorem sat_stripAlloc {prog : Program} {I : PredInterp}
    (hI : ∀ {a h o p C νs}, IsAllocHeap a → (h + a, o, p, C, νs) ∈ I → (h, o, p, C, νs) ∈ I) :
    ∀ {P : Asn} {a h : Heap}, IsAllocHeap a → Sat prog I (h + a) P → Sat prog I h P := by
  intro P
  have hrec : ∀ n, ∀ P : Asn, P.depth = n → ∀ {a h : Heap},
      IsAllocHeap a → Sat prog I (h + a) P → Sat prog I h P := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro P hdp a h ha hsat
        cases P with
        | true => simp [Sat]
        | false => simp [Sat] at hsat
        | eq _ _ => simpa [Sat] using hsat
        | and P₁ P₂ =>
            simp only [Sat] at hsat ⊢
            exact ⟨ih P₁.depth (by simp [Asn.depth] at hdp; omega) P₁ rfl ha hsat.1,
              ih P₂.depth (by simp [Asn.depth] at hdp; omega) P₂ rfl ha hsat.2⟩
        | or P₁ P₂ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with h₁ | h₂
            · exact .inl (ih P₁.depth (by simp [Asn.depth] at hdp; omega) P₁ rfl ha h₁)
            · exact .inr (ih P₂.depth (by simp [Asn.depth] at hdp; omega) P₂ rfl ha h₂)
        | sep P₁ P₂ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with ⟨h₁, h₂, heq, hp, hq⟩
            have hsplit : ∃ k₁ k₂, h = k₁ + k₂ ∧ ∃ c₁ c₂, IsAllocHeap c₁ ∧ IsAllocHeap c₂ ∧
                h₁ = k₁ + c₁ ∧ h₂ = k₂ + c₂ := by
              clear hp hq
              induction a using Multiset.induction generalizing h h₁ h₂ with
              | empty =>
                  exact ⟨h₁, h₂, by simpa using heq, 0, 0, isAllocHeap_zero, isAllocHeap_zero,
                    by simp, by simp⟩
              | cons r a' iha =>
                  have hr_alloc : ∃ id, r = Resource.alloc id :=
                    ha r (Multiset.mem_cons_self r a')
                  have ha' : IsAllocHeap a' := fun x hx => ha x (Multiset.mem_cons_of_mem hx)
                  have hrmem : r ∈ h₁ + h₂ := by
                    rw [← heq]; simp
                  rcases Multiset.mem_add.mp hrmem with hr1 | hr2
                  · obtain ⟨h₁', rfl⟩ := Multiset.exists_cons_of_mem hr1
                    have heq' : h + a' = h₁' + h₂ := by
                      have : r ::ₘ (h + a') = r ::ₘ (h₁' + h₂) := by
                        simpa [Multiset.cons_add, Multiset.add_cons] using heq
                      exact (Multiset.cons_inj_right r).mp this
                    obtain ⟨k₁, k₂, hhk, c₁, c₂, hc₁, hc₂, rfl, rfl⟩ := iha ha' h₁' h₂ heq'
                    refine ⟨k₁, k₂, hhk, r ::ₘ c₁, c₂, ?_, hc₂,
                      by simp [Multiset.add_cons], rfl⟩
                    intro x hx
                    rcases Multiset.mem_cons.mp hx with rfl | hx'
                    · exact hr_alloc
                    · exact hc₁ x hx'
                  · obtain ⟨h₂', rfl⟩ := Multiset.exists_cons_of_mem hr2
                    have heq' : h + a' = h₁ + h₂' := by
                      have : r ::ₘ (h + a') = r ::ₘ (h₁ + h₂') := by
                        simpa [Multiset.cons_add, Multiset.add_cons] using heq
                      exact (Multiset.cons_inj_right r).mp this
                    obtain ⟨k₁, k₂, hhk, c₁, c₂, hc₁, hc₂, rfl, rfl⟩ := iha ha' h₁ h₂' heq'
                    refine ⟨k₁, k₂, hhk, c₁, r ::ₘ c₂, hc₁, ?_, rfl,
                      by simp [Multiset.add_cons]⟩
                    intro x hx
                    rcases Multiset.mem_cons.mp hx with rfl | hx'
                    · exact hr_alloc
                    · exact hc₂ x hx'
            obtain ⟨k₁, k₂, rfl, c₁, c₂, hc₁, hc₂, rfl, rfl⟩ := hsplit
            exact ⟨k₁, k₂, rfl,
              ih P₁.depth (by simp [Asn.depth] at hdp; omega) P₁ rfl hc₁ hp,
              ih P₂.depth (by simp [Asn.depth] at hdp; omega) P₂ rfl hc₂ hq⟩
        | exists_ x P₁ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with ⟨ν, hP⟩
            exact ⟨ν, ih P₁.depth (by simp [Asn.depth] at hdp; omega) (P₁.subst x ν)
              (by simp [Asn.subst_eq_substEnv, asn_depth_substEnv]) ha hP⟩
        | field _ f _ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with ⟨o, v, h1, h2, hmem⟩
            have hnot : Resource.field o f v ∉ a := fun hm => by
              obtain ⟨_, hc⟩ := ha _ hm; cases hc
            exact ⟨o, v, h1, h2, (Multiset.mem_add.mp hmem).resolve_right hnot⟩
        | pred _ _ _ _ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with ⟨o, C, νs, o', h1, h2, h3, h4, h5, hmem⟩
            exact ⟨o, C, νs, o', h1, h2, h3, h4, h5, hI ha hmem⟩
        | cted _ _ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with ⟨o, C, o', h1, h2, h3, h4, hmem⟩
            have hnot : Resource.cted o' C ∉ a := fun hm => by
              obtain ⟨_, hc⟩ := ha _ hm; cases hc
            exact ⟨o, C, o', h1, h2, h3, h4, (Multiset.mem_add.mp hmem).resolve_right hnot⟩
        | dyn _ _ =>
            simp only [Sat] at hsat ⊢
            rcases hsat with ⟨o, C, o', h1, h2, h3, h4, hle⟩
            refine ⟨o, C, o', h1, h2, h3, h4, ?_⟩
            rw [Multiset.le_iff_count] at hle ⊢
            intro r
            by_cases hr : r ∈ dtype prog o C
            · have hnot : r ∉ a := by
                intro hm
                obtain ⟨id, rfl⟩ := ha r hm
                have hr' : Resource.alloc id ∈ dtypeSet prog o C := hr
                obtain ⟨_, hc, _⟩ := mem_dtypeSetAux_imp _ _ _ _ hr'
                cases hc
              have hca : a.count r = 0 := Multiset.count_eq_zero.mpr hnot
              have := hle r
              simp only [Multiset.count_add, hca, Nat.add_zero] at this
              exact this
            · rw [Multiset.count_eq_zero.mpr hr]
              exact Nat.zero_le _
  exact fun {a h} => hrec P.depth P rfl

/-- Adding or removing `Resource.alloc` tokens does not affect `Satisfies prog h P`. -/
theorem satisfies_add_alloc_iff {prog : Program} {a h : Heap} {P : Asn} (ha : IsAllocHeap a) :
    Satisfies prog (h + a) P ↔ Satisfies prog h P := by
  constructor
  · intro hsat
    have hpred : ∀ {a' h' o p C νs}, IsAllocHeap a' →
        (h' + a', o, p, C, νs) ∈ predInterp prog → (h', o, p, C, νs) ∈ predInterp prog := by
      let I : PredInterp :=
        { t | ∀ a' h', IsAllocHeap a' → t.1 = h' + a' →
            (h', t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2) ∈ predInterp prog }
      have hI_strip : ∀ {a' h' o p C νs}, IsAllocHeap a' →
          (h' + a', o, p, C, νs) ∈ I → (h', o, p, C, νs) ∈ I := by
        intro a' h' o p C νs ha' hm a'' h'' ha'' heq
        exact hm (a'' + a') h'' (isAllocHeap_add ha'' ha')
          (by dsimp at heq ⊢; rw [heq, Multiset.add_assoc])
      have hI_sub : I ⊆ predInterp prog := fun x hx =>
        hx 0 x.1 isAllocHeap_zero (by simp)
      have hpre : predStep prog I ≤ I := by
        intro t ht a' h' ha' heq
        rcases ht with ⟨cls, hcls, hname, pd, hpd, hpname, hlen, hsat'⟩
        rw [← predStep_predInterp prog]
        refine ⟨cls, hcls, hname, pd, hpd, hpname, hlen, ?_⟩
        rw [heq] at hsat'
        exact asn_mono hI_sub (sat_stripAlloc hI_strip ha' hsat')
      have hlfp : predInterp prog ≤ I := OrderHom.lfp_le (predStep prog) hpre
      intro a' h' o p C νs ha' hmem
      exact hlfp hmem a' h' ha' rfl
    exact sat_stripAlloc hpred ha hsat
  · intro hsat
    exact satisfies_mono_heap (Multiset.le_add_right h a) hsat

/-- Because the assertion language is positive and unsubstituted variables evaluate to `none`,
substituting any closed value `ν` for a variable `x` preserves satisfaction. -/
theorem sat_subst_mono {prog : Program} {I : PredInterp} :
    ∀ {P : Asn} {h : Heap} {x : VarName} {ν : AVal},
      Sat prog I h P → Sat prog I h (P.subst x ν) := by
  have hA : ∀ (e : AExpr) (x : VarName) (ν μ : AVal),
      evalAExpr e = some μ → evalAExpr (e.subst x ν) = some μ := by
    intro e x ν μ he
    induction e generalizing μ with
    | var _ => cases he
    | lit _ => exact he
    | sub e C ih =>
        simp only [evalAExpr_sub] at he
        cases h1 : evalAExpr e with
        | none => rw [h1] at he; cases he
        | some α =>
            rw [h1] at he
            cases α with
            | cls _ => cases he
            | val v =>
                cases v with
                | null => cases he
                | obj o =>
                    simp only [AExpr.subst_sub, evalAExpr_sub]
                    rw [ih (.val (.obj o)) h1]
                    exact he
  intro P
  have hrec : ∀ n, ∀ P : Asn, P.depth = n → ∀ {h : Heap} {x : VarName} {ν : AVal},
      Sat prog I h P → Sat prog I h (P.subst x ν) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro P hdp h x ν hsat
        cases P with
        | true => simp [Sat]
        | false => simp [Sat] at hsat
        | eq e₁ e₂ =>
            simp only [Asn.subst_eq, Sat] at hsat ⊢
            rcases hsat with ⟨ν₁, ν₂, h1, h2, rfl⟩
            exact ⟨ν₁, ν₁, hA e₁ x ν ν₁ h1, hA e₂ x ν ν₁ h2, rfl⟩
        | and P₁ P₂ =>
            simp only [Asn.subst_and, Sat] at hsat ⊢
            exact ⟨ih P₁.depth (by simp [Asn.depth] at hdp; omega) P₁ rfl hsat.1,
              ih P₂.depth (by simp [Asn.depth] at hdp; omega) P₂ rfl hsat.2⟩
        | or P₁ P₂ =>
            simp only [Asn.subst_or, Sat] at hsat ⊢
            rcases hsat with h₁ | h₂
            · exact .inl (ih P₁.depth (by simp [Asn.depth] at hdp; omega) P₁ rfl h₁)
            · exact .inr (ih P₂.depth (by simp [Asn.depth] at hdp; omega) P₂ rfl h₂)
        | sep P₁ P₂ =>
            simp only [Asn.subst_sep, Sat] at hsat ⊢
            rcases hsat with ⟨h₁, h₂, rfl, hp, hq⟩
            exact ⟨h₁, h₂, rfl,
              ih P₁.depth (by simp [Asn.depth] at hdp; omega) P₁ rfl hp,
              ih P₂.depth (by simp [Asn.depth] at hdp; omega) P₂ rfl hq⟩
        | exists_ y P₁ =>
            simp only [Sat] at hsat
            rcases hsat with ⟨μ, hP⟩
            simp only [Asn.subst_eq_substEnv, Asn.substEnv_exists, Sat]
            by_cases hyx : y = x
            · subst hyx
              have hrem : ∀ z,
                  envRemove (fun w => if w = y then some ν else none) y z = none := by
                intro z; by_cases hzy : z = y <;> simp [hzy]
              have hnone : ∀ Q : Asn, Q.substEnv (fun _ => none) = Q := by
                intro Q
                have hA0 : ∀ e : AExpr, e.substEnv (fun _ => none) = e := by
                  intro e; induction e with
                  | var _ => rfl | lit _ => rfl | sub _ _ ihe => simp [ihe]
                induction Q with
                | true | false => rfl
                | eq _ _ | field _ _ _ | cted _ _ | dyn _ _ => simp [hA0]
                | and _ _ ih1 ih2 | or _ _ ih1 ih2 | sep _ _ ih1 ih2 =>
                    simp [ih1, ih2]
                | exists_ z Q' ih1 =>
                    simp only [Asn.substEnv_exists]
                    have hr0 :
                        ∀ w, envRemove (fun _ : VarName => (none : Option AVal)) z w = none :=
                      fun w => by by_cases h : w = z <;> simp [h]
                    rw [asn_substEnv_congr hr0, ih1]
                | pred _ _ _ args =>
                    simp only [Asn.substEnv_pred, hA0]
                    congr 1
                    induction args with
                    | nil => rfl
                    | cons a as iha => simp [hA0, iha]
              rw [asn_substEnv_congr hrem, hnone]
              exact ⟨μ, hP⟩
            · refine ⟨μ, ?_⟩
              have hcomm :
                  (P₁.substEnv (envRemove (fun z => if z = x then some ν else none) y)).substEnv
                    (fun z => if z = y then some μ else none) = (P₁.subst y μ).subst x ν := by
                simp only [Asn.subst_eq_substEnv]
                rw [asn_substEnv_comp, asn_substEnv_comp]
                apply asn_substEnv_congr
                intro z
                by_cases hzy : z = y
                · subst hzy; simp [hyx]
                · by_cases hzx : z = x
                  · subst hzx; simp [hzy]
                  · simp [hzy, hzx]
              rw [hcomm]
              exact ih P₁.depth (by simp [Asn.depth] at hdp; omega) (P₁.subst y μ)
                (by simp [Asn.subst_eq_substEnv, asn_depth_substEnv]) hP
        | field e₁ f e₂ =>
            simp only [Asn.subst_field, Sat] at hsat ⊢
            rcases hsat with ⟨o, v, h1, h2, hmem⟩
            exact ⟨o, v, hA e₁ x ν _ h1, hA e₂ x ν _ h2, hmem⟩
        | pred e p idx args =>
            simp only [Asn.subst_pred, Sat] at hsat ⊢
            rcases hsat with ⟨o, C, νs, o', h1, h2, h3, h4, h5, hmem⟩
            refine ⟨o, C, νs, o', hA e x ν _ h1, hA idx x ν _ h2, ?_, h4, h5, hmem⟩
            clear h1 h2 h4 h5 hmem hdp
            induction args generalizing νs with
            | nil => simpa using h3
            | cons a as iha =>
                cases νs with
                | nil => cases h3
                | cons μ μs =>
                    simp only [List.map_cons, List.cons.injEq] at h3 ⊢
                    exact ⟨hA a x ν μ h3.1, iha μs h3.2⟩
        | cted e idx =>
            simp only [Asn.subst_cted, Sat] at hsat ⊢
            rcases hsat with ⟨o, C, o', h1, h2, h3, h4, hmem⟩
            exact ⟨o, C, o', hA e x ν _ h1, hA idx x ν _ h2, h3, h4, hmem⟩
        | dyn e idx =>
            simp only [Asn.subst_dyn, Sat] at hsat ⊢
            rcases hsat with ⟨o, C, o', h1, h2, h3, h4, hle⟩
            exact ⟨o, C, o', hA e x ν _ h1, hA idx x ν _ h2, h3, h4, hle⟩
  exact fun {h x ν} => hrec P.depth P rfl

/-! ### Equivariance of `Sat` and `Satisfies` -/

private theorem heap_renameId_inv (π : ℕ ≃ ℕ) (h : Heap) :
    (h.renameId π.symm).renameId π = h := by
  simpa using Heap.renameId_symm π.symm h

private theorem objPtr_renameId_inv (π : ℕ ≃ ℕ) (o : ObjPtr) :
    (o.renameId π.symm).renameId π = o := by
  simpa using ObjPtr.renameId_symm π.symm o

private theorem aval_renameId_inv (π : ℕ ≃ ℕ) (ν : AVal) :
    (ν.renameId π.symm).renameId π = ν := by
  simpa using AVal.renameId_symm π.symm ν

/-- Rename allocation IDs inside a predicate interpretation `I`. -/
public def PredInterp.renameId (π : ℕ ≃ ℕ) (I : PredInterp) : PredInterp :=
  { t | (t.1.renameId π.symm, t.2.1.renameId π.symm, t.2.2.1, t.2.2.2.1,
      t.2.2.2.2.map (AVal.renameId π.symm)) ∈ I }

theorem sat_renameId_iff (prog : Program) (π : ℕ ≃ ℕ) (I : PredInterp) :
    ∀ {P : Asn} {h : Heap},
      Sat prog (I.renameId π) (h.renameId π) (P.renameId π) ↔ Sat prog I h P := by
  have hrec : ∀ n, ∀ P : Asn, P.depth = n → ∀ {h : Heap},
      Sat prog (I.renameId π) (h.renameId π) (P.renameId π) ↔ Sat prog I h P := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro P hdp h
        cases P with
        | true => simp [Sat]
        | false => simp [Sat]
        | eq e₁ e₂ =>
            simp only [Asn.renameId_eq, Sat, evalAExpr_renameId]
            constructor
            · rintro ⟨ν₁, ν₂, h1, h2, rfl⟩
              cases h1' : evalAExpr e₁ with
              | none => rw [h1'] at h1; cases h1
              | some μ₁ =>
                  cases h2' : evalAExpr e₂ with
                  | none => rw [h2'] at h2; cases h2
                  | some μ₂ =>
                      rw [h1'] at h1; rw [h2'] at h2
                      simp only [Option.map_some, Option.some.injEq] at h1 h2
                      exact ⟨μ₁, μ₂, rfl, rfl, AVal.renameId_injective π (h1.trans h2.symm)⟩
            · rintro ⟨ν₁, ν₂, h1, h2, rfl⟩
              exact ⟨ν₁.renameId π, ν₁.renameId π, by simp [h1], by simp [h2], rfl⟩
        | and P₁ P₂ =>
            simp only [Asn.renameId_and, Sat]
            exact and_congr (ih P₁.depth (by simp [Asn.depth] at hdp; omega) P₁ rfl)
              (ih P₂.depth (by simp [Asn.depth] at hdp; omega) P₂ rfl)
        | or P₁ P₂ =>
            simp only [Asn.renameId_or, Sat]
            exact or_congr (ih P₁.depth (by simp [Asn.depth] at hdp; omega) P₁ rfl)
              (ih P₂.depth (by simp [Asn.depth] at hdp; omega) P₂ rfl)
        | sep P₁ P₂ =>
            simp only [Asn.renameId_sep, Sat]
            constructor
            · rintro ⟨h₁, h₂, heq, hp, hq⟩
              refine ⟨h₁.renameId π.symm, h₂.renameId π.symm, ?_, ?_, ?_⟩
              · have := congrArg (Heap.renameId π.symm) heq
                simpa using this
              · exact (ih P₁.depth (by simp [Asn.depth] at hdp; omega) P₁ rfl).mp
                  (by rw [heap_renameId_inv]; exact hp)
              · exact (ih P₂.depth (by simp [Asn.depth] at hdp; omega) P₂ rfl).mp
                  (by rw [heap_renameId_inv]; exact hq)
            · rintro ⟨h₁, h₂, rfl, hp, hq⟩
              exact ⟨h₁.renameId π, h₂.renameId π, by simp,
                (ih P₁.depth (by simp [Asn.depth] at hdp; omega) P₁ rfl).mpr hp,
                (ih P₂.depth (by simp [Asn.depth] at hdp; omega) P₂ rfl).mpr hq⟩
        | exists_ x P₁ =>
            simp only [Asn.renameId_exists, Sat]
            constructor
            · rintro ⟨ν, hP⟩
              refine ⟨ν.renameId π.symm, ?_⟩
              have hsub : (P₁.subst x (ν.renameId π.symm)).renameId π =
                  (P₁.renameId π).subst x ν := by
                simp only [Asn.subst_eq_substEnv]
                rw [asn_renameId_substEnv]
                apply asn_substEnv_congr
                intro y
                by_cases hy : y = x <;> simp [hy, aval_renameId_inv]
              exact (ih P₁.depth (by simp [Asn.depth] at hdp; omega)
                (P₁.subst x (ν.renameId π.symm))
                (by simp [Asn.subst_eq_substEnv, asn_depth_substEnv])).mp (hsub.symm ▸ hP)
            · rintro ⟨ν, hP⟩
              refine ⟨ν.renameId π, ?_⟩
              have hsub : (P₁.subst x ν).renameId π =
                  (P₁.renameId π).subst x (ν.renameId π) := by
                simp only [Asn.subst_eq_substEnv]
                rw [asn_renameId_substEnv]
                apply asn_substEnv_congr
                intro y
                by_cases hy : y = x <;> simp [hy]
              rw [← hsub]
              exact (ih P₁.depth (by simp [Asn.depth] at hdp; omega) (P₁.subst x ν)
                (by simp [Asn.subst_eq_substEnv, asn_depth_substEnv])).mpr hP
        | field e₁ f e₂ =>
            simp only [Asn.renameId_field, Sat, evalAExpr_renameId]
            constructor
            · rintro ⟨o, v, h1, h2, hmem⟩
              cases h1' : evalAExpr e₁ with
              | none => rw [h1'] at h1; cases h1
              | some α =>
                  rw [h1'] at h1
                  cases α with
                  | cls _ => cases h1
                  | val v₁ =>
                      cases v₁ with
                      | null => cases h1
                      | obj o₀ =>
                          simp only [Option.map_some, AVal.renameId_val, Val.renameId_obj,
                            Option.some.injEq, AVal.val.injEq, Val.obj.injEq] at h1
                          subst h1
                          cases h2' : evalAExpr e₂ with
                          | none => rw [h2'] at h2; cases h2
                          | some β =>
                              rw [h2'] at h2
                              cases β with
                              | cls _ => cases h2
                              | val v₀ =>
                                  simp only [Option.map_some, AVal.renameId_val,
                                    Option.some.injEq, AVal.val.injEq] at h2
                                  subst h2
                                  exact ⟨o₀, v₀, rfl, rfl, (Heap.mem_renameId_iff π).mp hmem⟩
            · rintro ⟨o, v, h1, h2, hmem⟩
              exact ⟨o.renameId π, v.renameId π, by simp [h1], by simp [h2],
                (Heap.mem_renameId_iff π).mpr hmem⟩
        | pred e p idx args =>
            simp only [Asn.renameId_pred, Sat, evalAExpr_renameId]
            constructor
            · rintro ⟨o, C, νs, o', h1, h2, h3, h4, h5, hmem⟩
              cases h1' : evalAExpr e with
              | none => rw [h1'] at h1; cases h1
              | some α =>
                  rw [h1'] at h1
                  cases α with
                  | cls _ => cases h1
                  | val v₁ =>
                      cases v₁ with
                      | null => cases h1
                      | obj o₀ =>
                          simp only [Option.map_some, AVal.renameId_val, Val.renameId_obj,
                            Option.some.injEq, AVal.val.injEq, Val.obj.injEq] at h1
                          subst h1
                          cases h2' : evalAExpr idx with
                          | none => rw [h2'] at h2; cases h2
                          | some β =>
                              rw [h2'] at h2
                              cases β with
                              | val _ => cases h2
                              | cls C₀ =>
                                  simp only [Option.map_some, AVal.renameId_cls,
                                    Option.some.injEq, AVal.cls.injEq] at h2
                                  subst h2
                                  have hargs : args.map evalAExpr =
                                      (νs.map (AVal.renameId π.symm)).map some := by
                                    clear h1' h2' h4 h5 hmem hdp
                                    induction args generalizing νs with
                                    | nil =>
                                        cases νs with
                                        | nil => rfl
                                        | cons _ _ => simp at h3
                                    | cons a as iha =>
                                        cases νs with
                                        | nil => simp at h3
                                        | cons ν νs' =>
                                            simp only [List.map_cons, evalAExpr_renameId,
                                              List.cons.injEq] at h3 ⊢
                                            refine ⟨?_, iha νs' h3.2⟩
                                            cases ha : evalAExpr a with
                                            | none => rw [ha] at h3; cases h3.1
                                            | some μ =>
                                                rw [ha] at h3
                                                simp only [Option.map_some, Option.some.injEq] at h3
                                                rw [← h3.1]; simp
                                  have hval : ValidPtr prog o₀ :=
                                    (validPtr_renameId_iff prog π).mp h4
                                  have hdc : Downcast o₀ C₀ (o'.renameId π.symm) := by
                                    apply (downcast_renameId_iff π).mp
                                    rw [objPtr_renameId_inv]
                                    exact h5
                                  have hmem' : (h, o'.renameId π.symm, p, C₀,
                                      νs.map (AVal.renameId π.symm)) ∈ I := by
                                    simpa [PredInterp.renameId] using hmem
                                  exact ⟨o₀, C₀, νs.map (AVal.renameId π.symm),
                                    o'.renameId π.symm, rfl, rfl, hargs, hval, hdc, hmem'⟩
            · rintro ⟨o, C, νs, o', h1, h2, h3, h4, h5, hmem⟩
              refine ⟨o.renameId π, C, νs.map (AVal.renameId π), o'.renameId π,
                by simp [h1], by simp [h2],
                ?_, (validPtr_renameId_iff prog π).mpr h4,
                (downcast_renameId_iff π).mpr h5, ?_⟩
              · clear h1 h2 h4 h5 hmem hdp
                induction args generalizing νs with
                | nil => cases νs <;> simp at h3 ⊢
                | cons a as iha =>
                    cases νs with
                    | nil => simp at h3
                    | cons ν νs' =>
                        simp only [List.map_cons, evalAExpr_renameId, List.cons.injEq] at h3 ⊢
                        exact ⟨by simp [h3.1], iha νs' h3.2⟩
              · have hmap : (νs.map (AVal.renameId π)).map (AVal.renameId π.symm) = νs := by
                  simp only [List.map_map]
                  have : (AVal.renameId π.symm ∘ AVal.renameId π) = id := by
                    funext μ; exact AVal.renameId_symm π μ
                  simp [this]
                simpa [PredInterp.renameId, hmap] using hmem
        | cted e idx =>
            simp only [Asn.renameId_cted, Sat, evalAExpr_renameId]
            constructor
            · rintro ⟨o, C, o', h1, h2, h3, h4, hmem⟩
              cases h1' : evalAExpr e with
              | none => rw [h1'] at h1; cases h1
              | some α =>
                  rw [h1'] at h1
                  cases α with
                  | cls _ => cases h1
                  | val v₁ =>
                      cases v₁ with
                      | null => cases h1
                      | obj o₀ =>
                          simp only [Option.map_some, AVal.renameId_val, Val.renameId_obj,
                            Option.some.injEq, AVal.val.injEq, Val.obj.injEq] at h1
                          subst h1
                          cases h2' : evalAExpr idx with
                          | none => rw [h2'] at h2; cases h2
                          | some β =>
                              rw [h2'] at h2
                              cases β with
                              | val _ => cases h2
                              | cls C₀ =>
                                  simp only [Option.map_some, AVal.renameId_cls,
                                    Option.some.injEq, AVal.cls.injEq] at h2
                                  subst h2
                                  have hmem' : Resource.cted (o'.renameId π.symm) C₀ ∈ h := by
                                    apply (Heap.mem_renameId_iff π).mp
                                    simp only [Resource.renameId_cted, objPtr_renameId_inv]
                                    exact hmem
                                  have hdc : Downcast o₀ C₀ (o'.renameId π.symm) := by
                                    apply (downcast_renameId_iff π).mp
                                    rw [objPtr_renameId_inv]
                                    exact h4
                                  exact ⟨o₀, C₀, o'.renameId π.symm, rfl, rfl,
                                    (validPtr_renameId_iff prog π).mp h3, hdc, hmem'⟩
            · rintro ⟨o, C, o', h1, h2, h3, h4, hmem⟩
              exact ⟨o.renameId π, C, o'.renameId π,
                by simp [h1], by simp [h2],
                (validPtr_renameId_iff prog π).mpr h3,
                (downcast_renameId_iff π).mpr h4, (Heap.mem_renameId_iff π).mpr hmem⟩
        | dyn e idx =>
            simp only [Asn.renameId_dyn, Sat, evalAExpr_renameId]
            constructor
            · rintro ⟨o, C, o', h1, h2, h3, h4, hle⟩
              cases h1' : evalAExpr e with
              | none => rw [h1'] at h1; cases h1
              | some α =>
                  rw [h1'] at h1
                  cases α with
                  | cls _ => cases h1
                  | val v₁ =>
                      cases v₁ with
                      | null => cases h1
                      | obj o₀ =>
                          simp only [Option.map_some, AVal.renameId_val, Val.renameId_obj,
                            Option.some.injEq, AVal.val.injEq, Val.obj.injEq] at h1
                          subst h1
                          cases h2' : evalAExpr idx with
                          | none => rw [h2'] at h2; cases h2
                          | some β =>
                              rw [h2'] at h2
                              cases β with
                              | val _ => cases h2
                              | cls C₀ =>
                                  simp only [Option.map_some, AVal.renameId_cls,
                                    Option.some.injEq, AVal.cls.injEq] at h2
                                  subst h2
                                  rw [dtype_renameId] at hle
                                  have hdc : Downcast o₀ C₀ (o'.renameId π.symm) := by
                                    apply (downcast_renameId_iff π).mp
                                    rw [objPtr_renameId_inv]
                                    exact h4
                                  exact ⟨o₀, C₀, o'.renameId π.symm, rfl, rfl,
                                    (validPtr_renameId_iff prog π).mp h3, hdc,
                                    (Heap.renameId_le_iff π).mp hle⟩
            · rintro ⟨o, C, o', h1, h2, h3, h4, hle⟩
              exact ⟨o.renameId π, C, o'.renameId π,
                by simp [h1], by simp [h2],
                (validPtr_renameId_iff prog π).mpr h3,
                (downcast_renameId_iff π).mpr h4,
                by rw [dtype_renameId]; exact (Heap.renameId_le_iff π).mpr hle⟩
  exact fun {P h} => hrec P.depth P rfl

private theorem substThisAArgs_renameId (π : ℕ ≃ ℕ) {P : Asn} (hP : P.renameId π = P)
    (o : ObjPtr) (xs : List VarName) (νs : List AVal) :
    (P.substThisAArgs o xs νs).renameId π =
      P.substThisAArgs (o.renameId π) xs (νs.map (AVal.renameId π)) := by
  simp only [Asn.substThisAArgs_eq_substEnv]
  rw [asn_renameId_substEnv, hP]
  apply asn_substEnv_congr
  intro y
  rw [envOfList_map]
  have hzip : (xs.zip νs).map (fun p => (p.1, p.2.renameId π)) =
      xs.zip (νs.map (AVal.renameId π)) := by
    clear hP P o y
    induction xs generalizing νs with
    | nil => simp
    | cons x xs ih =>
        cases νs with
        | nil => simp
        | cons ν νs => simp [ih]
  simp only [List.map_cons, AVal.renameId_val, Val.renameId_obj]
  congr 1
  exact congrArg (List.cons _) hzip

/-- `predInterp prog` is invariant under allocation-ID bijections fixing `prog`. -/
theorem predInterp_renameId {prog : Program} {π : ℕ ≃ ℕ} (hfix : FixesProg prog π) :
    (predInterp prog).renameId π = predInterp prog := by
  have hsub : ∀ {σ : ℕ ≃ ℕ}, FixesProg prog σ →
      predInterp prog ≤ (predInterp prog).renameId σ := by
    intro σ hfixσ
    apply OrderHom.lfp_le (predStep prog)
    intro t ht
    rcases ht with ⟨cls, hcls, hname, pd, hpd, hpname, hlen, hsat⟩
    change (t.1.renameId σ.symm, t.2.1.renameId σ.symm, t.2.2.1, t.2.2.2.1,
      t.2.2.2.2.map (AVal.renameId σ.symm)) ∈ predInterp prog
    rw [← predStep_predInterp prog]
    refine ⟨cls, hcls, hname, pd, hpd, hpname, by simpa using hlen, ?_⟩
    have h1 : (t.1.renameId σ.symm).renameId σ = t.1 := heap_renameId_inv σ t.1
    have h2 : (pd.body.substThisAArgs (t.2.1.renameId σ.symm) pd.params
        (t.2.2.2.2.map (AVal.renameId σ.symm))).renameId σ =
        pd.body.substThisAArgs t.2.1 pd.params t.2.2.2.2 := by
      rw [substThisAArgs_renameId σ (fixesProg_pred_body hfixσ hcls hpd)]
      rw [objPtr_renameId_inv]
      simp only [List.map_map]
      have : (AVal.renameId σ ∘ AVal.renameId σ.symm) = id := by
        funext μ; exact aval_renameId_inv σ μ
      simp [this]
    have hsat' : Sat prog ((predInterp prog).renameId σ)
        ((t.1.renameId σ.symm).renameId σ)
        ((pd.body.substThisAArgs (t.2.1.renameId σ.symm) pd.params
          (t.2.2.2.2.map (AVal.renameId σ.symm))).renameId σ) := by
      rw [h1, h2]; exact hsat
    exact (sat_renameId_iff prog σ (predInterp prog)).mp hsat'
  apply Set.Subset.antisymm
  · intro t ht
    have h1 := hsub (fixesProg_symm hfix) ht
    have hmap : (t.2.2.2.2.map (AVal.renameId π.symm)).map (AVal.renameId π) = t.2.2.2.2 := by
      simp only [List.map_map]
      have : (AVal.renameId π ∘ AVal.renameId π.symm) = id := by
        funext μ; exact aval_renameId_inv π μ
      simp [this]
    simpa [PredInterp.renameId, heap_renameId_inv, objPtr_renameId_inv, hmap] using h1
  · exact hsub hfix

/-- Program-level satisfaction `Satisfies prog` is equivariant under ID bijections fixing `prog`. -/
theorem satisfies_renameId_iff {prog : Program} {π : ℕ ≃ ℕ} (hfix : FixesProg prog π)
    {h : Heap} {P : Asn} :
    Satisfies prog (h.renameId π) (P.renameId π) ↔ Satisfies prog h P := by
  simp only [Satisfies]
  conv_lhs => rw [← predInterp_renameId hfix]
  exact sat_renameId_iff prog π (predInterp prog)

/-! ### Assertion Weakening Calculus $\Gamma \vdash P \Rightarrow_a Q$ (Section 3.1) -/

/-- Assertion weakening relation $\Gamma \vdash P \Rightarrow_a Q$ (Section 3.1), with the sharp
side condition `C' ∉ b :: bs` on the upward `ADyntype` rule (`dynTypeJoin`) matching `AMoveCted`
and `AMovePred`. -/
public inductive AsnWeaken (prog : Program) : Asn → Asn → Prop where
  /-- `ADyntype` (split): non-leaf dynamic type decomposes into direct bases. -/
  | dynTypeSplit {o : ObjPtr} {C C' : ClassName} {b : ClassName} {bs : List ClassName}
      (hst : o.staticType = C)
      (hbases : prog.bases C = b :: bs) :
      AsnWeaken prog
        (.dyn (.lit (.val (.obj o))) (.lit (.cls C')))
        (sepList ((b :: bs).map fun B => .dyn (.lit (.val (.obj (.sub o B)))) (.lit (.cls C'))))
  /-- `ADyntype` (join, repaired): direct bases combine into the derived object when `C'` is not
  one of the direct bases (matching `C' ≠ C''` in `AMoveCted` and `AMovePred`). -/
  | dynTypeJoin {o : ObjPtr} {C C' : ClassName} {b : ClassName} {bs : List ClassName}
      (hst : o.staticType = C)
      (hbases : prog.bases C = b :: bs)
      (hnotBase : C' ∉ b :: bs) :
      AsnWeaken prog
        (sepList ((b :: bs).map fun B => .dyn (.lit (.val (.obj (.sub o B)))) (.lit (.cls C'))))
        (.dyn (.lit (.val (.obj o))) (.lit (.cls C')))
  /-- `AFrame`: separating conjunction frame rule. -/
  | frame {P P' Q : Asn} (h : AsnWeaken prog P P') :
      AsnWeaken prog (.sep P Q) (.sep P' Q)
  /-- `ATrans`: transitivity of assertion weakening. -/
  | trans {P P' P'' : Asn} (h₁ : AsnWeaken prog P P') (h₂ : AsnWeaken prog P' P'') :
      AsnWeaken prog P P''
  /-- `AMoveCted` (derived to base). -/
  | moveCtedDown {o : ObjPtr} {C C' C'' : ClassName}
      (hst : o.staticType = C)
      (hbase : DirectBase prog C C')
      (hne : C' ≠ C'') :
      AsnWeaken prog
        (.cted (.lit (.val (.obj o))) (.lit (.cls C'')))
        (.cted (.lit (.val (.obj (.sub o C')))) (.lit (.cls C'')))
  /-- `AMoveCted` (base to derived). -/
  | moveCtedUp {o : ObjPtr} {C C' C'' : ClassName}
      (hst : o.staticType = C)
      (hbase : DirectBase prog C C')
      (hne : C' ≠ C'') :
      AsnWeaken prog
        (.cted (.lit (.val (.obj (.sub o C')))) (.lit (.cls C'')))
        (.cted (.lit (.val (.obj o))) (.lit (.cls C'')))
  /-- `AImply`: semantic implication valid under all predicate interpretations $I$ and heaps $h$. -/
  | imply {P P' : Asn} (h : ∀ I h, Sat prog I h P → Sat prog I h P') :
      AsnWeaken prog P P'
  /-- `AMovePred` (derived to base). -/
  | movePredDown {o : ObjPtr} {C C' C'' : ClassName} {p : PredName} {νs : List AVal}
      (hst : o.staticType = C)
      (hbase : DirectBase prog C C')
      (hne : C' ≠ C'') :
      AsnWeaken prog
        (.pred (.lit (.val (.obj o))) p (.lit (.cls C'')) (νs.map .lit))
        (.pred (.lit (.val (.obj (.sub o C')))) p (.lit (.cls C'')) (νs.map .lit))
  /-- `AMovePred` (base to derived). -/
  | movePredUp {o : ObjPtr} {C C' C'' : ClassName} {p : PredName} {νs : List AVal}
      (hst : o.staticType = C)
      (hbase : DirectBase prog C C')
      (hne : C' ≠ C'') :
      AsnWeaken prog
        (.pred (.lit (.val (.obj (.sub o C')))) p (.lit (.cls C'')) (νs.map .lit))
        (.pred (.lit (.val (.obj o))) p (.lit (.cls C'')) (νs.map .lit))
  /-- `APredDef` (unfold predicate family entry at its declaring class). -/
  | predUnfold {o : ObjPtr} {C : ClassName} {p : PredName} {νs : List AVal}
      {cls : ClassDecl} {pd : PredDecl}
      (hval : ValidPtr prog o)
      (hst : o.staticType = C)
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hpd : pd ∈ cls.preds)
      (hpname : pd.name = p)
      (hlen : νs.length = pd.params.length) :
      AsnWeaken prog
        (.pred (.lit (.val (.obj o))) p (.lit (.cls C)) (νs.map .lit))
        (pd.body.substThisAArgs o pd.params νs)
  /-- `APredDef` (fold predicate family entry at its declaring class). -/
  | predFold {o : ObjPtr} {C : ClassName} {p : PredName} {νs : List AVal}
      {cls : ClassDecl} {pd : PredDecl}
      (hval : ValidPtr prog o)
      (hst : o.staticType = C)
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hpd : pd ∈ cls.preds)
      (hpname : pd.name = p)
      (hlen : νs.length = pd.params.length) :
      AsnWeaken prog
        (pd.body.substThisAArgs o pd.params νs)
        (.pred (.lit (.val (.obj o))) p (.lit (.cls C)) (νs.map .lit))

private theorem sat_sepList_dyn_of_sum {prog : Program} {I : PredInterp}
    {o o' : ObjPtr} {C' : ClassName} (hval : ValidPtr prog o) (hdc : Downcast o C' o') :
    ∀ (l : List ClassName) (h : Heap),
      (∀ B ∈ l, DirectBase prog o.staticType B) →
      (l.map fun B => dtype prog (.sub o B) C').sum ≤ h →
      Sat prog I h (sepList (l.map fun B =>
        .dyn (.lit (.val (.obj (.sub o B)))) (.lit (.cls C')))) := by
  intro l
  induction l with
  | nil => intro _ _ _; simp [Sat]
  | cons B bs ih =>
      intro h hdb hle
      cases bs with
      | nil =>
          simp only [List.map_cons, List.map_nil, sepList_singleton, List.sum_cons, List.sum_nil,
            Sat] at hle ⊢
          rw [Multiset.add_zero] at hle
          exact ⟨.sub o B, C', o', rfl, rfl, .sub hval (hdb B List.mem_cons_self), .sub hdc, hle⟩
      | cons B₂ bs' =>
          simp only [List.map_cons, sepList_cons_cons, List.sum_cons, Sat] at hle ⊢
          obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hle
          refine ⟨dtype prog (.sub o B) C',
            (dtype prog (.sub o B₂) C' + (bs'.map fun B' => dtype prog (.sub o B') C').sum) + r,
            by rw [hr, Multiset.add_assoc],
            ⟨.sub o B, C', o', rfl, rfl, .sub hval (hdb B List.mem_cons_self), .sub hdc, le_rfl⟩,
            ?_⟩
          have hih := ih
            ((dtype prog (.sub o B₂) C' + (bs'.map fun B' => dtype prog (.sub o B') C').sum) + r)
            (fun X hX => hdb X (List.mem_cons_of_mem B hX))
            (by simp only [List.map_cons, List.sum_cons]; exact Multiset.le_add_right _ r)
          simpa [Sat] using hih

private theorem sat_sepList_dyn_inv {prog : Program} {I : PredInterp}
    {o : ObjPtr} {C' : ClassName} :
    ∀ (b : ClassName) (bs : List ClassName) (h : Heap),
      Sat prog I h (sepList ((b :: bs).map fun B =>
        .dyn (.lit (.val (.obj (.sub o B)))) (.lit (.cls C')))) →
      ValidPtr prog (.sub o b) ∧ (∃ o', Downcast (.sub o b) C' o') ∧
        ((b :: bs).map fun B => dtype prog (.sub o B) C').sum ≤ h := by
  intro b bs
  induction bs generalizing b with
  | nil =>
      intro h hsat
      simp only [List.map_cons, List.map_nil, sepList_singleton, List.sum_cons, List.sum_nil,
        Sat] at hsat ⊢
      rw [Multiset.add_zero]
      rcases hsat with ⟨o₁, C₁, o', h1, h2, hval, hdc, hle⟩
      simp only [evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq,
        AVal.cls.injEq] at h1 h2
      subst h1; subst h2
      exact ⟨hval, ⟨o', hdc⟩, hle⟩
  | cons b₂ bs' ih =>
      intro h hsat
      simp only [List.map_cons, sepList_cons_cons, List.sum_cons] at hsat ⊢
      rw [Sat] at hsat
      rcases hsat with ⟨h₁, h₂, rfl, hsat₁, hsat₂⟩
      rw [Sat] at hsat₁
      rcases hsat₁ with ⟨o₁, C₁, o', h1, h2, hval, hdc, hle₁⟩
      simp only [evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq,
        AVal.cls.injEq] at h1 h2
      subst h1; subst h2
      obtain ⟨_, _, hle₂⟩ := ih b₂ h₂ hsat₂
      simp only [List.map_cons, List.sum_cons] at hle₂
      exact ⟨hval, ⟨o', hdc⟩,
        le_trans (Multiset.add_le_add_right hle₁) (Multiset.add_le_add_left hle₂)⟩

/-- **Lemma 2 (Soundness of assertion weakening, `main.tex:1012-1014`)**:
If $\Gamma \vdash P \Rightarrow_a Q$ and $h \vDash P$, then $h \vDash Q$. -/
theorem asnWeaken_sound {prog : Program} (hwf : prog.WellFormed)
    {P Q : Asn} (hw : AsnWeaken prog P Q) {h : Heap} (hsat : Satisfies prog h P) :
    Satisfies prog h Q := by
  induction hw generalizing h with
  | @dynTypeSplit o C C' b bs hst hbases =>
      simp only [Satisfies, Sat] at hsat
      rcases hsat with ⟨o₁, C₁, o', h1, h2, hval, hdc, hle⟩
      simp only [evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq,
        AVal.cls.injEq] at h1 h2
      subst h1; subst h2
      have hbases' : prog.bases o.staticType = b :: bs := hst ▸ hbases
      rw [dtype_eq_sum_bases hwf hbases' C'] at hle
      exact sat_sepList_dyn_of_sum hval hdc (b :: bs) h
        (fun B hB => (findClass_mem_bases_iff hwf).mp (hbases'.symm ▸ hB)) hle
  | @dynTypeJoin o C C' b bs hst hbases hnotBase =>
      obtain ⟨hval_b, ⟨o', hdc_b⟩, hle⟩ := sat_sepList_dyn_inv b bs h hsat
      have hbases' : prog.bases o.staticType = b :: bs := hst ▸ hbases
      have hdb_b : DirectBase prog o.staticType b :=
        (findClass_mem_bases_iff hwf).mp (hbases'.symm ▸ List.mem_cons_self)
      have hval : ValidPtr prog o := (validPtr_sub_iff hdb_b).mp hval_b
      have hne_b : b ≠ C' := fun heq => hnotBase (heq ▸ List.mem_cons_self)
      have hdc : Downcast o C' o' := (downcast_sub_iff_of_ne hne_b).mp hdc_b
      rw [← dtype_eq_sum_bases hwf hbases' C'] at hle
      simp only [Satisfies, Sat]
      exact ⟨o, C', o', rfl, rfl, hval, hdc, hle⟩
  | frame _ ih =>
      simp only [Satisfies, Sat] at hsat ⊢
      rcases hsat with ⟨h₁, h₂, rfl, hp, hq⟩
      exact ⟨h₁, h₂, rfl, ih hp, hq⟩
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hsat)
  | moveCtedDown hst hbase _ =>
      simp only [Satisfies, Sat] at hsat ⊢
      rcases hsat with ⟨o₁, C₁, o', h1, h2, hval, hdc, hmem⟩
      simp only [evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq,
        AVal.cls.injEq] at h1 h2
      subst h1; subst h2
      exact ⟨_, _, o', rfl, rfl, .sub hval (hst.symm ▸ hbase), .sub hdc, hmem⟩
  | moveCtedUp hst hbase hne =>
      simp only [Satisfies, Sat] at hsat ⊢
      rcases hsat with ⟨o₁, C₁, o', h1, h2, hval, hdc, hmem⟩
      simp only [evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq,
        AVal.cls.injEq] at h1 h2
      subst h1; subst h2
      exact ⟨_, _, o', rfl, rfl, (validPtr_sub_iff (hst.symm ▸ hbase)).mp hval,
        (downcast_sub_iff_of_ne hne).mp hdc, hmem⟩
  | imply himp => exact himp (predInterp prog) h hsat
  | movePredDown hst hbase _ =>
      simp only [Satisfies, Sat] at hsat ⊢
      rcases hsat with ⟨o₁, C₁, νs', o', h1, h2, h3, hval, hdc, hmem⟩
      simp only [evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq,
        AVal.cls.injEq] at h1 h2
      subst h1; subst h2
      exact ⟨_, _, νs', o', rfl, rfl, h3, .sub hval (hst.symm ▸ hbase), .sub hdc, hmem⟩
  | movePredUp hst hbase hne =>
      simp only [Satisfies, Sat] at hsat ⊢
      rcases hsat with ⟨o₁, C₁, νs', o', h1, h2, h3, hval, hdc, hmem⟩
      simp only [evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq,
        AVal.cls.injEq] at h1 h2
      subst h1; subst h2
      exact ⟨_, _, νs', o', rfl, rfl, h3, (validPtr_sub_iff (hst.symm ▸ hbase)).mp hval,
        (downcast_sub_iff_of_ne hne).mp hdc, hmem⟩
  | @predUnfold o C p νs cls pd hval hst hcls hname hpd hpname _ =>
      simp only [Satisfies, Sat] at hsat
      rcases hsat with ⟨o₁, C₁, νs', o', h1, h2, h3, _, hdc, hmem⟩
      simp only [evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq,
        AVal.cls.injEq] at h1 h2
      subst h1; subst h2
      have hνeq : νs' = νs := by
        have hmap : νs.map some = νs'.map some := by
          simpa [List.map_map, Function.comp_def] using h3
        exact List.map_injective_iff.mpr (Option.some_injective _) hmap.symm
      subst hνeq
      have ho' : o' = o := downcast_eq_self_of_staticType hwf hval hst hdc
      subst ho'
      rw [← predStep_predInterp prog] at hmem
      rcases hmem with ⟨cls', hcls', hname', pd', hpd', hpname', _, hbody⟩
      have hceq : cls' = cls := by
        have hfc1 := (findClass_eq_some_iff hwf).mpr ⟨hcls, hname⟩
        have hfc2 := (findClass_eq_some_iff hwf).mpr ⟨hcls', hname'⟩
        rw [hfc1] at hfc2; exact (Option.some.inj hfc2).symm
      subst hceq
      have hpeq : pd' = pd := by
        have hfp1 := (findPred_eq_some_iff hwf hcls).mpr ⟨hpd, hpname⟩
        have hfp2 := (findPred_eq_some_iff hwf hcls).mpr ⟨hpd', hpname'⟩
        rw [hfp1] at hfp2; exact (Option.some.inj hfp2).symm
      subst hpeq
      exact hbody
  | @predFold o C p νs cls pd hval hst hcls hname hpd hpname hlen =>
      simp only [Satisfies, Sat]
      refine ⟨o, C, νs, o, rfl, rfl, by simp [List.map_map], hval, .refl hst, ?_⟩
      rw [← predStep_predInterp prog]
      exact ⟨cls, hcls, hname, pd, hpd, hpname, hlen, hsat⟩

/-- Reflexivity of `AsnWeaken` via `AImply`. -/
theorem asnWeaken_refl (prog : Program) (P : Asn) : AsnWeaken prog P P :=
  .imply fun _ _ h => h

/-- Equivariance of `AsnWeaken` under allocation-ID bijections fixing `prog`. -/
theorem asnWeaken_renameId {prog : Program} {π : ℕ ≃ ℕ} (hfix : FixesProg prog π)
    {P Q : Asn} (hw : AsnWeaken prog P Q) :
    AsnWeaken prog (P.renameId π) (Q.renameId π) := by
  have hsep_map : ∀ (l : List Asn), (sepList l).renameId π = sepList (l.map (Asn.renameId π)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
        cases as with
        | nil => rfl
        | cons b bs => simp only [sepList_cons_cons, Asn.renameId_sep, List.map_cons, ih]
  induction hw with
  | @dynTypeSplit o C C' b bs hst hbases =>
      have h1 := AsnWeaken.dynTypeSplit (prog := prog) (o := ObjPtr.renameId π o)
        (C := C) (C' := C') (b := b) (bs := bs) (by simpa using hst) hbases
      simpa [hsep_map, List.map_map, Function.comp_def] using h1
  | @dynTypeJoin o C C' b bs hst hbases hnotBase =>
      have h1 := AsnWeaken.dynTypeJoin (prog := prog) (o := ObjPtr.renameId π o)
        (C := C) (C' := C') (b := b) (bs := bs) (by simpa using hst) hbases hnotBase
      simpa [hsep_map, List.map_map, Function.comp_def] using h1
  | frame _ ih => exact .frame ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | moveCtedDown hst hbase hne =>
      exact .moveCtedDown (by simpa using hst) hbase hne
  | moveCtedUp hst hbase hne =>
      exact .moveCtedUp (by simpa using hst) hbase hne
  | @imply P₁ P₂ himp =>
      refine .imply fun I h hsat => ?_
      have hI : (I.renameId π.symm).renameId π = I := by
        ext t
        have hmap : t.2.2.2.2.map (AVal.renameId π ∘ AVal.renameId π.symm) = t.2.2.2.2 := by
          have : (AVal.renameId π ∘ AVal.renameId π.symm) = id := by
            funext μ; exact aval_renameId_inv π μ
          simp [this]
        simp only [PredInterp.renameId, Set.mem_ofPred_eq, List.map_map, Equiv.symm_symm]
        rw [heap_renameId_inv, objPtr_renameId_inv, hmap]
      have h1 : Sat prog (I.renameId π.symm) (h.renameId π.symm) P₁ := by
        have hiff := sat_renameId_iff prog π (I.renameId π.symm)
          (P := P₁) (h := h.renameId π.symm)
        rw [hI, heap_renameId_inv] at hiff
        exact hiff.mp hsat
      have h2 := himp _ _ h1
      have h3 := (sat_renameId_iff prog π (I.renameId π.symm)).mpr h2
      rw [hI, heap_renameId_inv] at h3
      exact h3
  | @movePredDown o C C' C'' p νs hst hbase hne =>
      have h1 := AsnWeaken.movePredDown (prog := prog) (o := ObjPtr.renameId π o)
        (C := C) (C' := C') (C'' := C'') (p := p) (νs := νs.map (AVal.renameId π))
        (by simpa using hst) hbase hne
      simpa [List.map_map, Function.comp_def] using h1
  | @movePredUp o C C' C'' p νs hst hbase hne =>
      have h1 := AsnWeaken.movePredUp (prog := prog) (o := ObjPtr.renameId π o)
        (C := C) (C' := C') (C'' := C'') (p := p) (νs := νs.map (AVal.renameId π))
        (by simpa using hst) hbase hne
      simpa [List.map_map, Function.comp_def] using h1
  | @predUnfold o C p νs cls pd hval hst hcls hname hpd hpname hlen =>
      have h1 := AsnWeaken.predUnfold (prog := prog) (o := ObjPtr.renameId π o)
        (C := C) (p := p) (νs := νs.map (AVal.renameId π))
        ((validPtr_renameId_iff prog π).mpr hval) (by simpa using hst)
        hcls hname hpd hpname (by simpa using hlen)
      rw [← substThisAArgs_renameId π (fixesProg_pred_body hfix hcls hpd)] at h1
      simpa [List.map_map, Function.comp_def] using h1
  | @predFold o C p νs cls pd hval hst hcls hname hpd hpname hlen =>
      have h1 := AsnWeaken.predFold (prog := prog) (o := ObjPtr.renameId π o)
        (C := C) (p := p) (νs := νs.map (AVal.renameId π))
        ((validPtr_renameId_iff prog π).mpr hval) (by simpa using hst)
        hcls hname hpd hpname (by simpa using hlen)
      rw [← substThisAArgs_renameId π (fixesProg_pred_body hfix hcls hpd)] at h1
      simpa [List.map_map, Function.comp_def] using h1

/-! ### Field-List Satisfaction Helpers for `OConstruct` and `ODestruct` -/

theorem satisfies_fieldNullAsn (prog : Program) (o : ObjPtr) (fs : List FieldName) :
    Satisfies prog (fieldNullRes o fs) (fieldNullAsn o fs) := by
  induction fs with
  | nil => simp [Satisfies, Sat]
  | cons f fs ih =>
      cases fs with
      | nil =>
          simp only [fieldNullRes_cons, fieldNullRes_nil, fieldNullAsn_singleton, Satisfies, Sat]
          exact ⟨o, .null, rfl, rfl, by simp⟩
      | cons f₂ fs' =>
          simp only [fieldNullRes_cons, fieldNullAsn_eq, List.map_cons, sepList_cons_cons,
            Satisfies, Sat] at ih ⊢
          refine ⟨{Resource.field o f .null}, fieldNullRes o (f₂ :: fs'), ?_,
            ⟨o, .null, rfl, rfl, by simp⟩, ih⟩
          simp only [fieldNullRes_cons, Multiset.singleton_add]

theorem satisfies_fieldAnyAsn_inv {prog : Program} {o : ObjPtr} {fs : List FieldName} {h : Heap}
    (hsat : Satisfies prog h (fieldAnyAsn o fs)) :
    ∃ r fvals, fvals.length = fs.length ∧ h = r + fieldRes o fs fvals := by
  induction fs generalizing h with
  | nil => exact ⟨h, [], rfl, by simp⟩
  | cons f fs ih =>
      cases fs with
      | nil =>
          simp only [fieldAnyAsn_singleton, Satisfies, Sat] at hsat
          rcases hsat with ⟨ν, hfield⟩
          simp only [Asn.subst_field, AExpr.subst_lit, Sat] at hfield
          rcases hfield with ⟨o₁, v, h1, _, hmem⟩
          simp only [evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq] at h1
          subst h1
          obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hmem
          refine ⟨r, [v], rfl, ?_⟩
          simp only [fieldRes_cons, fieldRes_nil_left]
          rw [Multiset.add_comm]
          simp
      | cons f₂ fs' =>
          simp only [fieldAnyAsn_eq, List.map_cons, sepList_cons_cons, Satisfies] at hsat
          rw [Sat] at hsat
          rcases hsat with ⟨h₁, h₂, rfl, hsat₁, hsat₂⟩
          rw [Sat] at hsat₁
          rcases hsat₁ with ⟨ν, hfield⟩
          simp only [Asn.subst_field, AExpr.subst_lit, Sat] at hfield
          rcases hfield with ⟨o₁, v, h1, _, hmem⟩
          simp only [evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq] at h1
          subst h1
          obtain ⟨r₁, rfl⟩ := Multiset.exists_cons_of_mem hmem
          obtain ⟨r₂, fvals, hlen, rfl⟩ := ih hsat₂
          refine ⟨r₁ + r₂, v :: fvals, by simp [hlen], ?_⟩
          simp only [fieldRes_cons, ← Multiset.singleton_add]
          rw [Multiset.add_comm {Resource.field o f v} r₁, Multiset.add_assoc r₁,
            ← Multiset.add_assoc {Resource.field o f v} r₂,
            Multiset.add_comm {Resource.field o f v} r₂, Multiset.add_assoc r₂,
            ← Multiset.add_assoc r₁ r₂]

/-! ### Public Characterization API for `Asn.depth`, `Sat`, and `Satisfies` -/

/-- Structural depth of atomic assertions. -/
@[simp] theorem Asn.depth_true : Asn.true.depth = 0 := rfl
/-- Structural depth of `Asn.false`. -/
@[simp] theorem Asn.depth_false : Asn.false.depth = 0 := rfl
/-- Structural depth of `Asn.eq`. -/
@[simp] theorem Asn.depth_eq (e₁ e₂ : AExpr) : (Asn.eq e₁ e₂).depth = 0 := rfl
/-- Structural depth of `Asn.and`. -/
@[simp] theorem Asn.depth_and (P Q : Asn) : (Asn.and P Q).depth = max P.depth Q.depth + 1 := rfl
/-- Structural depth of `Asn.or`. -/
@[simp] theorem Asn.depth_or (P Q : Asn) : (Asn.or P Q).depth = max P.depth Q.depth + 1 := rfl
/-- Structural depth of `Asn.sep`. -/
@[simp] theorem Asn.depth_sep (P Q : Asn) : (Asn.sep P Q).depth = max P.depth Q.depth + 1 := rfl
/-- Structural depth of `Asn.exists_`. -/
@[simp] theorem Asn.depth_exists (x : VarName) (P : Asn) :
    (Asn.exists_ x P).depth = P.depth + 1 := rfl
/-- Structural depth of `Asn.field`. -/
@[simp] theorem Asn.depth_field (e₁ : AExpr) (f : FieldName) (e₂ : AExpr) :
    (Asn.field e₁ f e₂).depth = 0 := rfl
/-- Structural depth of `Asn.pred`. -/
@[simp] theorem Asn.depth_pred (e : AExpr) (p : PredName) (idx : AExpr) (args : List AExpr) :
    (Asn.pred e p idx args).depth = 0 := rfl
/-- Structural depth of `Asn.cted`. -/
@[simp] theorem Asn.depth_cted (e idx : AExpr) : (Asn.cted e idx).depth = 0 := rfl
/-- Structural depth of `Asn.dyn`. -/
@[simp] theorem Asn.depth_dyn (e idx : AExpr) : (Asn.dyn e idx).depth = 0 := rfl

/-- Characterization of `Sat` on `Asn.true`. -/
theorem sat_true (prog : Program) (I : PredInterp) (h : Heap) :
    Sat prog I h .true ↔ True := by rw [Sat]

/-- Characterization of `Sat` on `Asn.false`. -/
theorem sat_false (prog : Program) (I : PredInterp) (h : Heap) :
    Sat prog I h .false ↔ False := by rw [Sat]

/-- Characterization of `Sat` on `Asn.eq`. -/
theorem sat_eq (prog : Program) (I : PredInterp) (h : Heap) (e₁ e₂ : AExpr) :
    Sat prog I h (.eq e₁ e₂) ↔
      ∃ ν₁ ν₂, evalAExpr e₁ = some ν₁ ∧ evalAExpr e₂ = some ν₂ ∧ ν₁ = ν₂ := by rw [Sat]

/-- Characterization of `Sat` on `Asn.and`. -/
theorem sat_and (prog : Program) (I : PredInterp) (h : Heap) (P Q : Asn) :
    Sat prog I h (.and P Q) ↔ Sat prog I h P ∧ Sat prog I h Q := by rw [Sat]

/-- Characterization of `Sat` on `Asn.or`. -/
theorem sat_or (prog : Program) (I : PredInterp) (h : Heap) (P Q : Asn) :
    Sat prog I h (.or P Q) ↔ Sat prog I h P ∨ Sat prog I h Q := by rw [Sat]

/-- Characterization of `Sat` on `Asn.sep`. -/
theorem sat_sep (prog : Program) (I : PredInterp) (h : Heap) (P Q : Asn) :
    Sat prog I h (.sep P Q) ↔ ∃ h₁ h₂, h = h₁ + h₂ ∧ Sat prog I h₁ P ∧ Sat prog I h₂ Q := by
  rw [Sat]

/-- Characterization of `Sat` on `Asn.exists_`. -/
theorem sat_exists (prog : Program) (I : PredInterp) (h : Heap) (x : VarName) (P : Asn) :
    Sat prog I h (.exists_ x P) ↔ ∃ ν : AVal, Sat prog I h (P.subst x ν) := by rw [Sat]

/-- Characterization of `Sat` on `Asn.field`. -/
theorem sat_field (prog : Program) (I : PredInterp) (h : Heap)
    (e₁ : AExpr) (f : FieldName) (e₂ : AExpr) :
    Sat prog I h (.field e₁ f e₂) ↔
      ∃ o v, evalAExpr e₁ = some (.val (.obj o)) ∧ evalAExpr e₂ = some (.val v) ∧
        Resource.field o f v ∈ h := by rw [Sat]

/-- Characterization of `Sat` on `Asn.pred`. -/
theorem sat_pred (prog : Program) (I : PredInterp) (h : Heap)
    (e : AExpr) (p : PredName) (idx : AExpr) (args : List AExpr) :
    Sat prog I h (.pred e p idx args) ↔
      ∃ o C νs o', evalAExpr e = some (.val (.obj o)) ∧ evalAExpr idx = some (.cls C) ∧
        args.map evalAExpr = νs.map some ∧ ValidPtr prog o ∧ Downcast o C o' ∧
        (h, o', p, C, νs) ∈ I := by rw [Sat]

/-- Characterization of `Sat` on `Asn.cted`. -/
theorem sat_cted (prog : Program) (I : PredInterp) (h : Heap) (e idx : AExpr) :
    Sat prog I h (.cted e idx) ↔
      ∃ o C o', evalAExpr e = some (.val (.obj o)) ∧ evalAExpr idx = some (.cls C) ∧
        ValidPtr prog o ∧ Downcast o C o' ∧ Resource.cted o' C ∈ h := by rw [Sat]

/-- Characterization of `Sat` on `Asn.dyn`. -/
theorem sat_dyn (prog : Program) (I : PredInterp) (h : Heap) (e idx : AExpr) :
    Sat prog I h (.dyn e idx) ↔
      ∃ o C o', evalAExpr e = some (.val (.obj o)) ∧ evalAExpr idx = some (.cls C) ∧
        ValidPtr prog o ∧ Downcast o C o' ∧ dtype prog o C ≤ h := by rw [Sat]

/-- Characterization of `Satisfies` via `Sat` at the least-fixpoint predicate interpretation. -/
theorem satisfies_iff (prog : Program) (h : Heap) (P : Asn) :
    Satisfies prog h P ↔ Sat prog (predInterp prog) h P := Iff.rfl

/-- `Satisfies` on `Asn.true`. -/
theorem satisfies_true (prog : Program) (h : Heap) : Satisfies prog h .true := by
  rw [satisfies_iff, sat_true]; trivial

/-- `Satisfies` on `Asn.false`. -/
theorem satisfies_false (prog : Program) (h : Heap) : ¬ Satisfies prog h .false := by
  rw [satisfies_iff, sat_false]; exact id

/-- `Satisfies` on `Asn.eq`. -/
theorem satisfies_eq (prog : Program) (h : Heap) (e₁ e₂ : AExpr) :
    Satisfies prog h (.eq e₁ e₂) ↔
      ∃ ν₁ ν₂, evalAExpr e₁ = some ν₁ ∧ evalAExpr e₂ = some ν₂ ∧ ν₁ = ν₂ :=
  sat_eq prog (predInterp prog) h e₁ e₂

/-- `Satisfies` on `Asn.and`. -/
theorem satisfies_and (prog : Program) (h : Heap) (P Q : Asn) :
    Satisfies prog h (.and P Q) ↔ Satisfies prog h P ∧ Satisfies prog h Q :=
  sat_and prog (predInterp prog) h P Q

/-- `Satisfies` on `Asn.or`. -/
theorem satisfies_or (prog : Program) (h : Heap) (P Q : Asn) :
    Satisfies prog h (.or P Q) ↔ Satisfies prog h P ∨ Satisfies prog h Q :=
  sat_or prog (predInterp prog) h P Q

/-- `Satisfies` on `Asn.sep`. -/
theorem satisfies_sep (prog : Program) (h : Heap) (P Q : Asn) :
    Satisfies prog h (.sep P Q) ↔
      ∃ h₁ h₂, h = h₁ + h₂ ∧ Satisfies prog h₁ P ∧ Satisfies prog h₂ Q :=
  sat_sep prog (predInterp prog) h P Q

/-- `Satisfies` on `Asn.exists_`. -/
theorem satisfies_exists (prog : Program) (h : Heap) (x : VarName) (P : Asn) :
    Satisfies prog h (.exists_ x P) ↔ ∃ ν : AVal, Satisfies prog h (P.subst x ν) :=
  sat_exists prog (predInterp prog) h x P

/-- `Satisfies` on `Asn.field`. -/
theorem satisfies_field (prog : Program) (h : Heap) (e₁ : AExpr) (f : FieldName) (e₂ : AExpr) :
    Satisfies prog h (.field e₁ f e₂) ↔
      ∃ o v, evalAExpr e₁ = some (.val (.obj o)) ∧ evalAExpr e₂ = some (.val v) ∧
        Resource.field o f v ∈ h :=
  sat_field prog (predInterp prog) h e₁ f e₂

/-- `Satisfies` on `Asn.pred`. -/
theorem satisfies_pred (prog : Program) (h : Heap)
    (e : AExpr) (p : PredName) (idx : AExpr) (args : List AExpr) :
    Satisfies prog h (.pred e p idx args) ↔
      ∃ o C νs o', evalAExpr e = some (.val (.obj o)) ∧ evalAExpr idx = some (.cls C) ∧
        args.map evalAExpr = νs.map some ∧ ValidPtr prog o ∧ Downcast o C o' ∧
        (h, o', p, C, νs) ∈ predInterp prog :=
  sat_pred prog (predInterp prog) h e p idx args

/-- `Satisfies` on `Asn.cted`. -/
theorem satisfies_cted (prog : Program) (h : Heap) (e idx : AExpr) :
    Satisfies prog h (.cted e idx) ↔
      ∃ o C o', evalAExpr e = some (.val (.obj o)) ∧ evalAExpr idx = some (.cls C) ∧
        ValidPtr prog o ∧ Downcast o C o' ∧ Resource.cted o' C ∈ h :=
  sat_cted prog (predInterp prog) h e idx

/-- `Satisfies` on `Asn.dyn`. -/
theorem satisfies_dyn (prog : Program) (h : Heap) (e idx : AExpr) :
    Satisfies prog h (.dyn e idx) ↔
      ∃ o C o', evalAExpr e = some (.val (.obj o)) ∧ evalAExpr idx = some (.cls C) ∧
        ValidPtr prog o ∧ Downcast o C o' ∧ dtype prog o C ≤ h :=
  sat_dyn prog (predInterp prog) h e idx

end Papers.arxiv_2306_02073

end
