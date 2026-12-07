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

public import Papers.arxiv_1703_07054.YoshidaCombinators
public import Papers.arxiv_1703_07054.RhoCombinators
import Papers.arxiv_1703_07054.BarbedBisimulation
import Mathlib.Data.Finset.Max

/-!
# Translation from Yoshida's Combinators to RHO Combinators and Audit of Theorem 1

This module formalizes the translation from Yoshida's combinator calculus (instantiated on
`RhoCombName`) to the RHO combinator calculus (`main.tex:538-779`), provides public disproof
theorems refuting Theorem 1 (`main.tex:777-779`) under all standing hypotheses, and proves a
positive exact-faithfulness theorem on the atomic (`new`-free, replication-free) fragment into
the strict RHO combinator calculus (omitting $*(@(P)) \equiv P$).

## Main definitions

- `yoshidaToRho2`, `yoshidaToRho`: concrete translation matching `main.tex:607-621` on all atomic
  combinators and parallel composition, with fresh canonical allocator names `yoshidaInitN` and
  `yoshidaInitP` (`main.tex:574-580`).
- `IsYoshidaToRhoTranslation`: specification capturing any translation agreeing up to structural
  congruence with the core clauses `0`, `k(a)`, `m(a, b)`, and `P | Q` (`main.tex:608-620`).
- `yoshidaAtomicToStrictRho`, `strictRhoToYoshida`: exact inverse translations between atomic
  Yoshida combinators and top-deref-free strict RHO combinators.

## Main results

- `yoshidaToRho_nonvacuity`: unconditional non-degenerate witness that `yoshidaToRho` satisfies
  `IsYoshidaToRhoTranslation` with fresh distinct allocator names and well-polarized processes.
- `theorem1_refuted_asymmetric_fn`: refutes the literal Theorem 1 (`main.tex:777-779`) via
  `P = 0`, `Q = m(@0, @0)` where `FN(P) = ∅`.
- `theorem1_refuted_backward_symmetric`: refutes `⇐` of Theorem 1 even when `FN(P) = FN(Q)` and
  for every observation set `N ∋ @0` (including `Set.univ`), via `P = m(@0, @0)` and
  `Q = k(@0) | m(@0, @0)`, caused by `*(@0) ≡ 0` and `*(a) | m(a, P) → P`.
- `theorem1_refuted_forward_symmetric`: refutes `⇒` of Theorem 1 even for `N ∋ c` with
  `c ∈ FN(P) ∩ FN(Q)` (including `FN(P)`, `FN(P) ∪ FN(Q)`, and `Set.univ`), via
  `P = m(@0, @(m(c, 0))) | k(c)` and `Q = m(@0, @0) | k(c)` with `c = @(k(@0))`.
- `theorem1_literal_refuted`: direct refutation of Theorem 1 (`main.tex:777-779`) for
  `yoshidaToRho`.
- `yoshidaAtomicToStrictRho_faithful`: removing `*(@(P)) ≡ P` restores exact `N`-barbed
  faithfulness for every `N` on the `new`-free, replication-free combinator fragment.
-/

public section

namespace Papers.arxiv_1703_07054

/-! ### Fresh allocator seed construction (`main.tex:574-580`) -/

/-- Build a RHO combinator name of depth strictly exceeding a given bound `d` with left-binder
tag, guaranteeing freshness relative to any finite set of names of depth `≤ d`. -/
def rhoCombFreshLeft : ℕ → RhoCombName
  | 0 => rhoCombNameLeft (.quote .zero)
  | k + 1 => rhoCombNameLeft (rhoCombFreshLeft k)

/-- Build a RHO combinator name of depth strictly exceeding `d` with right-binder tag. -/
def rhoCombFreshRight : ℕ → RhoCombName
  | 0 => rhoCombNameRight (.quote .zero)
  | k + 1 => rhoCombNameRight (rhoCombFreshRight k)

/-- Depth lower bound for `rhoCombFreshLeft`. -/
theorem rhoCombNameDepth_freshLeft (k : ℕ) : k + 2 ≤ rhoCombNameDepth (rhoCombFreshLeft k) := by
  induction k with
  | zero =>
    have h := rhoCombNameDepth_left (.quote .zero)
    simp only [rhoCombNameDepth_quote_zero] at h
    exact le_trans (by omega) h
  | succ k ih =>
    have h := rhoCombNameDepth_left (rhoCombFreshLeft k)
    change k + 1 + 2 ≤ rhoCombNameDepth (rhoCombNameLeft (rhoCombFreshLeft k))
    omega

/-- Depth lower bound for `rhoCombFreshRight`. -/
theorem rhoCombNameDepth_freshRight (k : ℕ) : k + 2 ≤ rhoCombNameDepth (rhoCombFreshRight k) := by
  induction k with
  | zero =>
    have h := rhoCombNameDepth_right (.quote .zero)
    simp only [rhoCombNameDepth_quote_zero] at h
    exact le_trans (by omega) h
  | succ k ih =>
    have h := rhoCombNameDepth_right (rhoCombFreshRight k)
    change k + 1 + 2 ≤ rhoCombNameDepth (rhoCombNameRight (rhoCombFreshRight k))
    omega

/-- Maximum quoting depth of the free names of a Yoshida process. -/
def yoshidaMaxFreeDepth (P : YoshidaProc RhoCombName) : ℕ :=
  (yoshidaFreeNames P).sup rhoCombNameDepth

/-- Canonical fresh first allocator name `n` for `P` (`main.tex:574-576`). -/
def yoshidaInitN (P : YoshidaProc RhoCombName) : RhoCombName :=
  rhoCombFreshLeft (yoshidaMaxFreeDepth P)

/-- Canonical fresh second allocator name `p` for `P` (`main.tex:574-576`). -/
def yoshidaInitP (P : YoshidaProc RhoCombName) : RhoCombName :=
  rhoCombFreshRight (yoshidaMaxFreeDepth P)

/-- The canonical allocator names `n` and `p` are never name-equivalent (hence `n ≠ p`). -/
theorem yoshidaInitN_not_nameEq_initP (P : YoshidaProc RhoCombName) :
    ¬ RhoCombNameEq (yoshidaInitN P) (yoshidaInitP P) := by
  unfold yoshidaInitN yoshidaInitP
  cases yoshidaMaxFreeDepth P with
  | zero => exact rhoCombNameLeft_not_nameEq_right _ _
  | succ _ => exact rhoCombNameLeft_not_nameEq_right _ _

/-- `yoshidaInitN P` is distinct from `yoshidaInitP P` (`main.tex:575`). -/
theorem yoshidaInitN_ne_initP (P : YoshidaProc RhoCombName) :
    yoshidaInitN P ≠ yoshidaInitP P :=
  fun h ↦ yoshidaInitN_not_nameEq_initP P (h ▸ .refl _)

/-- `yoshidaInitN P` is fresh with respect to `yoshidaFreeNames P` (`main.tex:575-576`). -/
theorem yoshidaInitN_not_mem_freeNames (P : YoshidaProc RhoCombName) :
    yoshidaInitN P ∉ yoshidaFreeNames P := by
  intro hmem
  have hle : rhoCombNameDepth (yoshidaInitN P) ≤ yoshidaMaxFreeDepth P :=
    Finset.le_sup (f := rhoCombNameDepth) hmem
  have hge := rhoCombNameDepth_freshLeft (yoshidaMaxFreeDepth P)
  change yoshidaMaxFreeDepth P + 2 ≤ rhoCombNameDepth (yoshidaInitN P) at hge
  omega

/-- `yoshidaInitP P` is fresh with respect to `yoshidaFreeNames P` (`main.tex:575-576`). -/
theorem yoshidaInitP_not_mem_freeNames (P : YoshidaProc RhoCombName) :
    yoshidaInitP P ∉ yoshidaFreeNames P := by
  intro hmem
  have hle : rhoCombNameDepth (yoshidaInitP P) ≤ yoshidaMaxFreeDepth P :=
    Finset.le_sup (f := rhoCombNameDepth) hmem
  have hge := rhoCombNameDepth_freshRight (yoshidaMaxFreeDepth P)
  change yoshidaMaxFreeDepth P + 2 ≤ rhoCombNameDepth (yoshidaInitP P) at hge
  omega

/-! ### Translation `[[·]]_2(n, p)` and translation specification (`main.tex:607-639`) -/

/-- Concrete translation `[[P]]_2(n, p)` from Yoshida's combinators (over `RhoCombName`) to RHO
combinators, following `main.tex:608-621` on all atomic combinators and parallel composition
(mapping `m(a, b)` to `m(a, *b)`, which is structurally congruent to `m(a, b.unquote)` under
`RhoCombStructCong`), with total clauses for `new` and `rep` (see `README.md`
`## Formalization Notes` for the literal typing and scoping discrepancies in `main.tex:628-722`). -/
def yoshidaToRho2 (n p : RhoCombName) : YoshidaProc RhoCombName → RhoCombProc
  | .zero => .zero
  | .msg a b => .msg a (.deref b)
  | .dup a b c => .dup a b c
  | .kill a => .kill a
  | .fw a b => .fw a b
  | .br a b => .br a b
  | .bl a b => .bl a b
  | .sync a b c => .sync a b c
  | .par P Q =>
    .par (yoshidaToRho2 (rhoCombNameLeft n) (rhoCombNameLeft p) P)
      (yoshidaToRho2 (rhoCombNameRight n) (rhoCombNameRight p) Q)
  | .new x P =>
    yoshidaToRho2 (rhoCombNameLeft n) (rhoCombNameLeft p) (yoshidaReplaceFree n x P)
  | .rep P =>
    let body := yoshidaToRho2 n p P
    let x := rhoCombNameLeft (rhoCombNameLeft (.quote body))
    let v := rhoCombNameRight (rhoCombNameLeft (.quote body))
    let w := rhoCombNameRight (rhoCombNameRight (.quote body))
    rhoRep x v w body
termination_by P => yoshidaProcSize P
decreasing_by
  · simp; omega
  · simp; omega
  · simp [yoshidaProcSize_replaceFree]
  · simp

/-- Top-level translation `[[P]] := [[P]]_2(n, p)` with canonical fresh allocator names
(`main.tex:578-580`). -/
def yoshidaToRho (P : YoshidaProc RhoCombName) : RhoCombProc :=
  yoshidaToRho2 (yoshidaInitN P) (yoshidaInitP P) P

/-- Core structural specification satisfied by any translation `T` agreeing up to structural
congruence with the equations of `main.tex:608-620` on `0`, `k(a)`, `m(a, b)`, and `P | Q`.
Because `*(@P) ≡ P`, the two readings `m(a, *b)` and `m(a, b.unquote)` are structurally congruent
in `RhoCombStructCong`. -/
structure IsYoshidaToRhoTranslation (T : YoshidaProc RhoCombName → RhoCombProc) : Prop where
  /-- `[[0]] ≡ 0` (`main.tex:608-610`). -/
  map_zero : RhoCombStructCong (T .zero) .zero
  /-- `[[k(a)]] ≡ k(a)` (`main.tex:611-613`). -/
  map_kill : ∀ a, RhoCombStructCong (T (.kill a)) (.kill a)
  /-- `[[m(a, b)]] ≡ m(a, b.unquote)` (equivalently `m(a, *b)`) (`main.tex:614-616`). -/
  map_msg : ∀ a b, RhoCombStructCong (T (.msg a b)) (.msg a b.unquote)
  /-- `[[P | Q]] ≡ [[P]] | [[Q]]` on atomic processes (`main.tex:617-620`). -/
  map_par_atomic : ∀ {P Q}, yoshidaIsAtomic P → yoshidaIsAtomic Q →
    RhoCombStructCong (T (.par P Q)) (.par (T P) (T Q))

private theorem yoshidaToRho2_atomic_indep (n₁ p₁ n₂ p₂ : RhoCombName)
    {P : YoshidaProc RhoCombName} (hP : yoshidaIsAtomic P) :
    yoshidaToRho2 n₁ p₁ P = yoshidaToRho2 n₂ p₂ P := by
  induction P generalizing n₁ p₁ n₂ p₂ with
  | zero => simp [yoshidaToRho2]
  | msg _ _ => simp [yoshidaToRho2]
  | dup _ _ _ => simp [yoshidaToRho2]
  | kill _ => simp [yoshidaToRho2]
  | fw _ _ => simp [yoshidaToRho2]
  | br _ _ => simp [yoshidaToRho2]
  | bl _ _ => simp [yoshidaToRho2]
  | sync _ _ _ => simp [yoshidaToRho2]
  | new a Q => exact (not_yoshidaIsAtomic_new a Q hP).elim
  | rep Q => exact (not_yoshidaIsAtomic_rep Q hP).elim
  | par P₁ P₂ ih₁ ih₂ =>
    rw [yoshidaIsAtomic_par] at hP
    simp only [yoshidaToRho2]
    rw [ih₁ _ _ _ _ hP.1, ih₂ _ _ _ _ hP.2]

/-- The concrete translation `yoshidaToRho` satisfies `IsYoshidaToRhoTranslation`. -/
theorem yoshidaToRho_isTranslation : IsYoshidaToRhoTranslation yoshidaToRho where
  map_zero := by
    simp only [yoshidaToRho, yoshidaToRho2]
    exact .refl _
  map_kill a := by
    simp only [yoshidaToRho, yoshidaToRho2]
    exact .refl _
  map_msg a b := by
    simp only [yoshidaToRho, yoshidaToRho2]
    cases b with
    | quote R =>
      simpa [RhoCombName.unquote_quote] using
        RhoCombStructCong.msg_congr (.refl a) (.deref_quote R)
  map_par_atomic hP hQ := by
    simp only [yoshidaToRho, yoshidaToRho2]
    rw [yoshidaToRho2_atomic_indep _ _ (yoshidaInitN _) (yoshidaInitP _) hP,
        yoshidaToRho2_atomic_indep _ _ (yoshidaInitN _) (yoshidaInitP _) hQ]
    exact .refl _

/-- Public standing-hypothesis non-vacuity witness for Section 2: `yoshidaToRho` inhabits
`IsYoshidaToRhoTranslation`, canonical fresh allocator names are distinct and fresh, and a
non-degenerate well-polarized Yoshida process exhibits genuine reduction and barbs. -/
theorem yoshidaToRho_nonvacuity :
    ∃ (T : YoshidaProc RhoCombName → RhoCombProc) (P Q : YoshidaProc RhoCombName)
      (Γ : PolarityEnv RhoCombName),
      IsYoshidaToRhoTranslation T ∧
      yoshidaInitN P ≠ yoshidaInitP P ∧
      yoshidaInitN P ∉ yoshidaFreeNames P ∧
      yoshidaInitP P ∉ yoshidaFreeNames P ∧
      (yoshidaFreeNames P).Nonempty ∧
      YoshidaWellPolarized Γ P ∧
      YoshidaRed P Q := by
  let a : RhoCombName := .quote .zero
  let b : RhoCombName := rhoCombNameLeft a
  let P : YoshidaProc RhoCombName := .par (.fw a b) (.msg a a)
  let Q : YoshidaProc RhoCombName := .msg b a
  let Γ : PolarityEnv RhoCombName := ⟨Set.univ, Set.univ⟩
  refine ⟨yoshidaToRho, P, Q, Γ, yoshidaToRho_isTranslation,
    yoshidaInitN_ne_initP P, yoshidaInitN_not_mem_freeNames P,
    yoshidaInitP_not_mem_freeNames P, ?_, ?_, .fw a b a⟩
  · exact ⟨a, by simp [P]⟩
  · exact yoshidaWellPolarized_fw_msg
      (by simp [Γ]) (by simp [Γ]) (by simp [Γ]) (by simp [Γ]) (by simp [Γ])

/-! ### Refutation Theorems for Theorem 1 (`main.tex:777-779`) -/

/-- **Theorem 1 Refutation (1a — Asymmetric `FN(P)` observation set)**:
For any translation `T` and any reflexive name equivalence `nameEq`, taking `P = 0` and
`Q = m(@0, @0)` gives `FN(P) = ∅`, so `T P ≈_{FN(P)} T Q` holds vacuously while `P ≉_π Q`
(`main.tex:777-779`). -/
theorem theorem1_refuted_asymmetric_fn
    (T : YoshidaProc RhoCombName → RhoCombProc)
    {nameEq : RhoCombName → RhoCombName → Prop} (hrefl : ∀ x, nameEq x x) :
    ∃ P Q : YoshidaProc RhoCombName,
      ¬ (yoshidaWeakBarbedBisim nameEq Set.univ P Q ↔
         rhoCombWeakBarbedBisim (yoshidaFreeNames P : Set RhoCombName) (T P) (T Q)) := by
  let a0 : RhoCombName := .quote .zero
  refine ⟨.zero, .msg a0 a0, ?_⟩
  intro hiff
  have hRHS : rhoCombWeakBarbedBisim (yoshidaFreeNames (.zero : YoshidaProc RhoCombName) :
      Set RhoCombName) (T .zero) (T (.msg a0 a0)) := by
    rw [yoshidaWeakBarbedBisim_iff] at *
    rw [rhoCombWeakBarbedBisim_iff]
    simp only [yoshidaFreeNames_zero, Finset.coe_empty]
    exact rhoCombBarbedSystem.barbedBisimilar_of_no_barbs
      (fun P x h ↦ not_rhoCombBarb_empty P x ((rhoCombBarbedSystem_barb ∅ P x).1 h)) _ _
  have hLHS : (yoshidaBarbedSystem nameEq).BarbedBisimilar Set.univ .zero (.msg a0 a0) :=
    (yoshidaWeakBarbedBisim_iff.1 (hiff.2 hRHS))
  have hbarbQ : (yoshidaBarbedSystem nameEq).WeakBarb Set.univ (.msg a0 a0) a0 :=
    (yoshidaBarbedSystem nameEq).weakBarb_of_barb
      ((yoshidaBarbedSystem_barb nameEq Set.univ (.msg a0 a0) a0).2
        (.out (Set.mem_univ a0) (hrefl a0)))
  have hbarbP := (hLHS.weakBarb_iff a0).2 hbarbQ
  rcases (yoshidaBarbedSystem nameEq).weakBarb_iff.1 hbarbP with ⟨P', hred, hP'⟩
  have hzero : P' = .zero :=
    (yoshidaBarbedSystem nameEq).multiRed_eq_of_terminal
      (fun R h ↦ not_yoshidaRed_zero R ((yoshidaBarbedSystem_red nameEq .zero R).1 h)) hred
  exact not_yoshidaBarb_zero Set.univ a0
    ((yoshidaBarbedSystem_barb nameEq Set.univ .zero a0).1 (hzero ▸ hP'))

/-- **Theorem 1 Refutation (1b — Reverse direction `⇐` refuted even with `FN(P) = FN(Q)` and for
every observation set `N ∋ @0`)**:
Take `a0 = @0`, `P = m(a0, a0)`, and `Q = k(a0) | m(a0, a0)`. Both processes are `new`-free and
replication-free with `FN(P) = FN(Q) = {a0}`. In Yoshida's calculus, `P` cannot reduce and always
retains barb `a0`, whereas `Q → 0` loses barb `a0`, so `¬ (P ≈_N Q)`. In the RHO combinator
calculus, because `*(@0) ≡ 0` (`main.tex:480`) and `*(a) | m(a, R) → R` (`main.tex:467`),
`T P ≡ m(@0, 0) → 0`, making `T P ≈_N T Q` hold for EVERY `N` (`main.tex:777-779`). -/
theorem theorem1_refuted_backward_symmetric
    {T : YoshidaProc RhoCombName → RhoCombProc} (hT : IsYoshidaToRhoTranslation T)
    {nameEq : RhoCombName → RhoCombName → Prop} (hrefl : ∀ x, nameEq x x) :
    ∃ P Q : YoshidaProc RhoCombName,
      yoshidaIsAtomic P ∧ yoshidaIsAtomic Q ∧
      yoshidaFreeNames P = yoshidaFreeNames Q ∧
      (∀ N : Set RhoCombName, RhoCombName.quote .zero ∈ N →
        ¬ yoshidaWeakBarbedBisim nameEq N P Q ∧
        rhoCombWeakBarbedBisim N (T P) (T Q)) := by
  let a0 : RhoCombName := .quote .zero
  let P : YoshidaProc RhoCombName := .msg a0 a0
  let Q : YoshidaProc RhoCombName := .par (.kill a0) (.msg a0 a0)
  refine ⟨P, Q, yoshidaIsAtomic_msg a0 a0,
    (yoshidaIsAtomic_par _ _).2 ⟨yoshidaIsAtomic_kill a0, yoshidaIsAtomic_msg a0 a0⟩,
    by simp [P, Q], ?_⟩
  intro N ha0N
  constructor
  · intro hbisim_w
    have hbisim : (yoshidaBarbedSystem nameEq).BarbedBisimilar N P Q :=
      yoshidaWeakBarbedBisim_iff.1 hbisim_w
    have hQred : (yoshidaBarbedSystem nameEq).MultiRed Q .zero :=
      (yoshidaBarbedSystem nameEq).multiRed_single
        ((yoshidaBarbedSystem_red nameEq Q .zero).2 (.kill a0 a0))
    rcases ((yoshidaBarbedSystem nameEq).barbedBisimilar_symm hbisim).sim_multiRed hQred with
      ⟨P', hPP', hbisim'⟩
    have hP'_eq : P' = P :=
      (yoshidaBarbedSystem nameEq).multiRed_eq_of_terminal
        (fun R h ↦ not_yoshidaRed_msg a0 a0 R ((yoshidaBarbedSystem_red nameEq P R).1 h)) hPP'
    subst hP'_eq
    have hbarbP : (yoshidaBarbedSystem nameEq).WeakBarb N P a0 :=
      (yoshidaBarbedSystem nameEq).weakBarb_of_barb
        ((yoshidaBarbedSystem_barb nameEq N P a0).2 (.out ha0N (hrefl a0)))
    have hbarb0 := (hbisim'.weakBarb_iff a0).2 hbarbP
    rcases (yoshidaBarbedSystem nameEq).weakBarb_iff.1 hbarb0 with ⟨Z, h0Z, hZbarb⟩
    have hZ0 : Z = .zero :=
      (yoshidaBarbedSystem nameEq).multiRed_eq_of_terminal
        (fun R h ↦ not_yoshidaRed_zero R ((yoshidaBarbedSystem_red nameEq .zero R).1 h)) h0Z
    exact not_yoshidaBarb_zero N a0
      ((yoshidaBarbedSystem_barb nameEq N .zero a0).1 (hZ0 ▸ hZbarb))
  · have hTP : RhoCombStructCong (T P) (.msg a0 .zero) := by
      simpa [P, a0, RhoCombName.unquote_quote] using hT.map_msg a0 a0
    have hTQ : RhoCombStructCong (T Q) (.par (.kill a0) (.msg a0 .zero)) :=
      .trans (hT.map_par_atomic (yoshidaIsAtomic_kill a0) (yoshidaIsAtomic_msg a0 a0))
        (.par_congr (hT.map_kill a0)
          (by simpa [a0, RhoCombName.unquote_quote] using hT.map_msg a0 a0))
    rw [rhoCombWeakBarbedBisim_iff]
    refine rhoCombBarbedSystem.barbedBisimilar_trans
      (rhoCombWeakBarbedBisim_iff.1 (rhoCombWeakBarbedBisim_of_structCong N hTP))
      (rhoCombBarbedSystem.barbedBisimilar_trans ?_
        (rhoCombWeakBarbedBisim_iff.1 (rhoCombWeakBarbedBisim_of_structCong N hTQ.symm)))
    let a0Q := toRhoCombNameQ a0
    let M0 : RhoCombProc := .msg a0 .zero
    let KM0 : RhoCombProc := .par (.kill a0) (.msg a0 .zero)
    let IsActive (X : RhoCombProc) : Prop := X = M0 ∨ X = KM0
    let IsDead (X : RhoCombProc) : Prop := rhoCombFlatQ X = 0 ∨ rhoCombFlatQ X = {.kill a0Q}
    let Rel (X Y : RhoCombProc) : Prop := (IsActive X ∧ IsActive Y) ∨ (IsDead X ∧ IsDead Y)
    have hDead_noRed : ∀ X X', IsDead X → ¬ RhoCombRed X X' := by
      intro X X' hX
      rcases hX with h0 | hk
      · exact not_rhoCombRed_of_flatQ_zero h0
      · exact not_rhoCombRed_of_flatQ_kill hk
    have hDead_noBarb : ∀ X x, IsDead X → ¬ RhoCombBarb N X x := by
      intro X x hX hbarb
      rcases rhoCombBarb_flatQ hbarb with ⟨⟨R, hR⟩, _⟩
      rcases hX with h0 | hk
      · rw [h0] at hR; simp at hR
      · rw [hk, Multiset.mem_singleton] at hR; cases hR
    have hActive_step_dead : ∀ X X', IsActive X → RhoCombRed X X' → IsDead X' := by
      intro X X' hX hstep
      rcases hX with rfl | rfl
      · exact Or.inl (rhoCombRed_flatQ_msg_zero (rhoCombFlatQ_msg a0 .zero) hstep)
      · exact rhoCombRed_flatQ_kill_msg_zero (by simp [KM0, a0]) hstep
    have hActive_canRed0 : ∀ Y, IsActive Y → rhoCombBarbedSystem.MultiRed Y .zero := by
      intro Y hY
      rcases hY with rfl | rfl
      · exact rhoCombBarbedSystem.multiRed_single
          ((rhoCombBarbedSystem_red M0 .zero).2 (rhoCombRed_msg_quote_zero .zero))
      · exact rhoCombBarbedSystem.multiRed_single
          ((rhoCombBarbedSystem_red KM0 .zero).2 (.kill a0 .zero))
    have hActive_barb : ∀ X Y x, IsActive X → IsActive Y →
        RhoCombBarb N X x → RhoCombBarb N Y x := by
      intro X Y x hX hY hbarb
      rcases rhoCombBarb_flatQ hbarb with ⟨⟨R, hR⟩, ⟨y, hy, hxy⟩⟩
      have hxa0 : RhoCombNameEq x a0 := by
        rcases hX with rfl | rfl
        · simp only [M0, rhoCombFlatQ_msg, Multiset.mem_singleton] at hR
          injection hR with hxq _
          exact toRhoCombNameQ_exact hxq
        · simp only [KM0, rhoCombFlatQ_par, rhoCombFlatQ_kill, rhoCombFlatQ_msg,
            Multiset.mem_add, Multiset.mem_singleton] at hR
          rcases hR with h | h
          · cases h
          · injection h with hxq _
            exact toRhoCombNameQ_exact hxq
      have hmsg_barb : RhoCombBarb N (.msg a0 .zero) x :=
        .equiv (.msg_congr hxa0.symm (.refl .zero)) (.out hy hxy)
      rcases hY with rfl | rfl
      · exact hmsg_barb
      · exact .parR hmsg_barb
    refine rhoCombBarbedSystem.barbedBisimilar_of_rel (R := Rel) ⟨?_, ?_, ?_⟩
      (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩)
    · intro X Y h
      rcases h with ⟨hX, hY⟩ | ⟨hX, hY⟩
      · exact Or.inl ⟨hY, hX⟩
      · exact Or.inr ⟨hY, hX⟩
    · intro X Y X' h hstep
      have hred : RhoCombRed X X' := (rhoCombBarbedSystem_red X X').1 hstep
      rcases h with ⟨hX, hY⟩ | ⟨hX, _⟩
      · exact ⟨.zero, hActive_canRed0 Y hY,
          Or.inr ⟨hActive_step_dead X X' hX hred, Or.inl rhoCombFlatQ_zero⟩⟩
      · exact (hDead_noRed X X' hX hred).elim
    · intro X Y x h hbarb_s
      have hbarb : RhoCombBarb N X x := (rhoCombBarbedSystem_barb N X x).1 hbarb_s
      rcases h with ⟨hX, hY⟩ | ⟨hX, _⟩
      · exact rhoCombBarbedSystem.weakBarb_of_barb
          ((rhoCombBarbedSystem_barb N Y x).2 (hActive_barb X Y x hX hY hbarb))
      · exact (hDead_noBarb X x hX hbarb).elim

/-- **Theorem 1 Refutation (1c — Forward direction `⇒` refuted even for `c ∈ FN(P) ∩ FN(Q)` and
every observation set `N ∋ c`)**:
Take `a = @0`, `c = @(k(a))`, `b = @(m(c, 0))`, `P = m(a, b) | k(c)`, and `Q = m(a, a) | k(c)`.
Both processes are `new`-free and replication-free, with `c ∈ FN(P) ∩ FN(Q)`. In Yoshida's
calculus, neither reduces and both have sole barb `a`, so `P ≈_N Q` for EVERY `N`. In the RHO
combinator calculus, `T P ≡ m(@0, m(c, 0)) | k(c) → m(c, 0) | k(c)` exhibits weak barb `c`,
whereas `T Q ≡ m(@0, 0) | k(c)` never exhibits barb `c`, so `¬ (T P ≈_N T Q)` for EVERY `N ∋ c`
(`main.tex:777-779`). -/
theorem theorem1_refuted_forward_symmetric
    {T : YoshidaProc RhoCombName → RhoCombProc} (hT : IsYoshidaToRhoTranslation T)
    (nameEq : RhoCombName → RhoCombName → Prop) :
    ∃ P Q : YoshidaProc RhoCombName,
      yoshidaIsAtomic P ∧ yoshidaIsAtomic Q ∧
      let c : RhoCombName := .quote (.kill (.quote .zero))
      c ∈ yoshidaFreeNames P ∧ c ∈ yoshidaFreeNames Q ∧
      (∀ N : Set RhoCombName, c ∈ N →
        yoshidaWeakBarbedBisim nameEq N P Q ∧
        ¬ rhoCombWeakBarbedBisim N (T P) (T Q)) := by
  let a : RhoCombName := .quote .zero
  let c : RhoCombName := .quote (.kill a)
  let b : RhoCombName := .quote (.msg c .zero)
  let P : YoshidaProc RhoCombName := .par (.msg a b) (.kill c)
  let Q : YoshidaProc RhoCombName := .par (.msg a a) (.kill c)
  have hca_ne : c ≠ a := by
    intro h
    injection h with h'
    cases h'
  have hc_not_eq_a : ¬ RhoCombNameEq c a := by
    intro h
    have hf := rhoCombNameEq_flatQ h
    simp [c, a] at hf
  refine ⟨P, Q,
    (yoshidaIsAtomic_par _ _).2 ⟨yoshidaIsAtomic_msg a b, yoshidaIsAtomic_kill c⟩,
    (yoshidaIsAtomic_par _ _).2 ⟨yoshidaIsAtomic_msg a a, yoshidaIsAtomic_kill c⟩,
    by simp [P, c, a], by simp [Q, c, a], ?_⟩
  intro N hcN
  constructor
  · let Rel (X Y : YoshidaProc RhoCombName) : Prop := (X = P ∧ Y = Q) ∨ (X = Q ∧ Y = P)
    have hP_noRed : ∀ R, ¬ YoshidaRed P R := not_yoshidaRed_msg_kill_ne hca_ne
    have hQ_noRed : ∀ R, ¬ YoshidaRed Q R := not_yoshidaRed_msg_kill_ne hca_ne
    have hPQ_barb : ∀ x, YoshidaBarb nameEq N P x ↔ YoshidaBarb nameEq N Q x := by
      intro x
      rw [yoshidaBarb_atomic_iff ((yoshidaIsAtomic_par _ _).2
            ⟨yoshidaIsAtomic_msg a b, yoshidaIsAtomic_kill c⟩),
          yoshidaBarb_atomic_iff ((yoshidaIsAtomic_par _ _).2
            ⟨yoshidaIsAtomic_msg a a, yoshidaIsAtomic_kill c⟩)]
      constructor <;> rintro ⟨⟨w, hw⟩, hN⟩
      · simp only [yoshidaAtomicFlat_par, yoshidaAtomicFlat_msg, yoshidaAtomicFlat_kill,
          Multiset.mem_add, Multiset.mem_singleton] at hw
        rcases hw with h | h
        · injection h with hxa _
          subst hxa
          exact ⟨⟨a, by simp⟩, hN⟩
        · cases h
      · simp only [yoshidaAtomicFlat_par, yoshidaAtomicFlat_msg, yoshidaAtomicFlat_kill,
          Multiset.mem_add, Multiset.mem_singleton] at hw
        rcases hw with h | h
        · injection h with hxa _
          subst hxa
          exact ⟨⟨b, by simp⟩, hN⟩
        · cases h
    rw [yoshidaWeakBarbedBisim_iff]
    refine (yoshidaBarbedSystem nameEq).barbedBisimilar_of_rel (R := Rel) ⟨?_, ?_, ?_⟩
      (Or.inl ⟨rfl, rfl⟩)
    · intro X Y h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · intro X Y X' h hstep
      have hred : YoshidaRed X X' := (yoshidaBarbedSystem_red nameEq X X').1 hstep
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hP_noRed X' hred).elim
      · exact (hQ_noRed X' hred).elim
    · intro X Y x h hbarb_s
      have hbarb : YoshidaBarb nameEq N X x := (yoshidaBarbedSystem_barb nameEq N X x).1 hbarb_s
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (yoshidaBarbedSystem nameEq).weakBarb_of_barb
          ((yoshidaBarbedSystem_barb nameEq N Q x).2 ((hPQ_barb x).1 hbarb))
      · exact (yoshidaBarbedSystem nameEq).weakBarb_of_barb
          ((yoshidaBarbedSystem_barb nameEq N P x).2 ((hPQ_barb x).2 hbarb))
  · intro hbisim_w
    have hbisim : rhoCombBarbedSystem.BarbedBisimilar N (T P) (T Q) :=
      rhoCombWeakBarbedBisim_iff.1 hbisim_w
    have hTP : RhoCombStructCong (T P) (.par (.msg a (.msg c .zero)) (.kill c)) :=
      .trans (hT.map_par_atomic (yoshidaIsAtomic_msg a b) (yoshidaIsAtomic_kill c))
        (.par_congr (by simpa [b, RhoCombName.unquote_quote] using hT.map_msg a b) (hT.map_kill c))
    have hTQ : RhoCombStructCong (T Q) (.par (.msg a .zero) (.kill c)) :=
      .trans (hT.map_par_atomic (yoshidaIsAtomic_msg a a) (yoshidaIsAtomic_kill c))
        (.par_congr (by simpa [a, RhoCombName.unquote_quote] using hT.map_msg a a) (hT.map_kill c))
    have hTP_red : RhoCombRed (T P) (.par (.msg c .zero) (.kill c)) :=
      .equiv hTP (.par (rhoCombRed_msg_quote_zero (.msg c .zero))) (.refl _)
    have hTP_wbarb : rhoCombBarbedSystem.WeakBarb N (T P) c :=
      rhoCombBarbedSystem.weakBarb_iff.2
        ⟨.par (.msg c .zero) (.kill c),
         rhoCombBarbedSystem.multiRed_single ((rhoCombBarbedSystem_red _ _).2 hTP_red),
         (rhoCombBarbedSystem_barb N _ c).2 (.parL (.out hcN (.refl c)))⟩
    have hbisim' : rhoCombBarbedSystem.BarbedBisimilar N (T P) (.par (.msg a .zero) (.kill c)) :=
      rhoCombBarbedSystem.barbedBisimilar_trans hbisim
        (rhoCombWeakBarbedBisim_iff.1 (rhoCombWeakBarbedBisim_of_structCong N hTQ))
    have hQ_wbarb := (hbisim'.weakBarb_iff c).1 hTP_wbarb
    rcases rhoCombBarbedSystem.weakBarb_iff.1 hQ_wbarb with ⟨Q', hQred, hQ'barb_s⟩
    have hQ'barb : RhoCombBarb N Q' c := (rhoCombBarbedSystem_barb N Q' c).1 hQ'barb_s
    let flatInit : Multiset RhoCombAtomQ :=
      {.msg (toRhoCombNameQ a) (toRhoCombProcQ .zero), .kill (toRhoCombNameQ c)}
    let flatAfter : Multiset RhoCombAtomQ := {.kill (toRhoCombNameQ c)}
    have hQ'flat : rhoCombFlatQ Q' = flatInit ∨ rhoCombFlatQ Q' = flatAfter :=
      rhoCombBarbedSystem.multiRed_preserves
        (Inv := fun X ↦ rhoCombFlatQ X = flatInit ∨ rhoCombFlatQ X = flatAfter)
        (fun A B hA hstep ↦ by
          have hred : RhoCombRed A B := (rhoCombBarbedSystem_red A B).1 hstep
          rcases hA with hinit | hafter
          · exact Or.inr (rhoCombRed_flatQ_msg_zero_kill_c hinit hred)
          · exact (not_rhoCombRed_of_flatQ_kill hafter hred).elim)
        hQred (Or.inl (by simp [flatInit, a, c]))
    rcases rhoCombBarb_flatQ hQ'barb with ⟨⟨R, hR⟩, _⟩
    rcases hQ'flat with hinit | hafter
    · rw [hinit] at hR
      have hmem : RhoCombAtomQ.msg (toRhoCombNameQ c) R =
            .msg (toRhoCombNameQ a) (toRhoCombProcQ .zero) ∨
          RhoCombAtomQ.msg (toRhoCombNameQ c) R = .kill (toRhoCombNameQ c) := by
        simpa [flatInit, Multiset.mem_cons, Multiset.mem_singleton] using hR
      rcases hmem with h | h
      · injection h with hca _
        exact hc_not_eq_a (toRhoCombNameQ_exact hca)
      · cases h
    · rw [hafter, Multiset.mem_singleton] at hR
      cases hR

/-- Direct refutation of the literal Theorem 1 (`main.tex:777-779`) instantiated on `yoshidaToRho`
(both with asymmetric `FN(P)` and with symmetric `FN(P) ∪ FN(Q)`). -/
theorem theorem1_literal_refuted :
    (∃ P Q : YoshidaProc RhoCombName,
      ¬ (yoshidaWeakBarbedBisim Eq Set.univ P Q ↔
         rhoCombWeakBarbedBisim (yoshidaFreeNames P : Set RhoCombName)
           (yoshidaToRho P) (yoshidaToRho Q))) ∧
    (∃ P Q : YoshidaProc RhoCombName,
      ¬ (yoshidaWeakBarbedBisim Eq (yoshidaFreeNames P ∪ yoshidaFreeNames Q : Set RhoCombName) P Q ↔
         rhoCombWeakBarbedBisim (yoshidaFreeNames P ∪ yoshidaFreeNames Q : Set RhoCombName)
           (yoshidaToRho P) (yoshidaToRho Q))) := by
  refine ⟨theorem1_refuted_asymmetric_fn yoshidaToRho (fun _ ↦ rfl), ?_⟩
  rcases theorem1_refuted_forward_symmetric yoshidaToRho_isTranslation Eq with
    ⟨P, Q, _, _, hcP, _, hAll⟩
  let N : Set RhoCombName :=
    (yoshidaFreeNames P : Set RhoCombName) ∪ (yoshidaFreeNames Q : Set RhoCombName)
  have hcN : RhoCombName.quote (.kill (.quote .zero)) ∈ N := Or.inl hcP
  rcases hAll N hcN with ⟨hLHS, hnotRHS⟩
  exact ⟨P, Q, fun hiff ↦ hnotRHS (hiff.1 hLHS)⟩

/-! ### Positive Exact Faithfulness on the Strict RHO Combinator Calculus -/

/-- Exact translation of atomic (`new`-free, replication-free) Yoshida combinators into the strict
RHO combinator calculus (omitting `*(@(P)) ≡ P`), mapping `m(a, b)` to `m(a, b.unquote)`. -/
def yoshidaAtomicToStrictRho : YoshidaProc RhoCombName → RhoCombProc
  | .zero => .zero
  | .msg a b => .msg a b.unquote
  | .dup a b c => .dup a b c
  | .kill a => .kill a
  | .fw a b => .fw a b
  | .br a b => .br a b
  | .bl a b => .bl a b
  | .sync a b c => .sync a b c
  | .new _ _ => .zero
  | .par P Q => .par (yoshidaAtomicToStrictRho P) (yoshidaAtomicToStrictRho Q)
  | .rep _ => .zero

/-- Inverse translation from top-deref-free strict RHO combinators to atomic Yoshida combinators,
mapping `m(a, P)` back to `m(a, @P)`. -/
def strictRhoToYoshida : RhoCombProc → YoshidaProc RhoCombName
  | .zero => .zero
  | .msg a P => .msg a (.quote P)
  | .dup a b c => .dup a b c
  | .kill a => .kill a
  | .fw a b => .fw a b
  | .br a b => .br a b
  | .bl a b => .bl a b
  | .sync a b c => .sync a b c
  | .deref _ => .zero
  | .par P Q => .par (strictRhoToYoshida P) (strictRhoToYoshida Q)

/-- Map a `YoshidaAtom RhoCombName` to a `StrictRhoCombAtom`. -/
def yoshidaAtomToStrictRho : YoshidaAtom RhoCombName → StrictRhoCombAtom
  | .msg a b => .msg a b.unquote
  | .dup a b c => .dup a b c
  | .kill a => .kill a
  | .fw a b => .fw a b
  | .br a b => .br a b
  | .bl a b => .bl a b
  | .sync a b c => .sync a b c

/-- `yoshidaAtomicToStrictRho` always produces a top-deref-free RHO combinator process. -/
theorem yoshidaAtomicToStrictRho_topDerefFree (P : YoshidaProc RhoCombName) :
    rhoCombIsTopDerefFree (yoshidaAtomicToStrictRho P) := by
  induction P with
  | zero => exact rhoCombIsTopDerefFree_zero
  | msg a b => exact rhoCombIsTopDerefFree_msg a b.unquote
  | dup a b c => exact rhoCombIsTopDerefFree_dup a b c
  | kill a => exact rhoCombIsTopDerefFree_kill a
  | fw a b => exact rhoCombIsTopDerefFree_fw a b
  | br a b => exact rhoCombIsTopDerefFree_br a b
  | bl a b => exact rhoCombIsTopDerefFree_bl a b
  | sync a b c => exact rhoCombIsTopDerefFree_sync a b c
  | new _ _ => exact rhoCombIsTopDerefFree_zero
  | rep _ => exact rhoCombIsTopDerefFree_zero
  | par _ _ ih₁ ih₂ => exact (rhoCombIsTopDerefFree_par _ _).2 ⟨ih₁, ih₂⟩

/-- `strictRhoToYoshida` always produces an atomic Yoshida process. -/
theorem strictRhoToYoshida_atomic : ∀ P : RhoCombProc, yoshidaIsAtomic (strictRhoToYoshida P)
  | .zero => yoshidaIsAtomic_zero
  | .msg _ _ => yoshidaIsAtomic_msg _ _
  | .dup _ _ _ => yoshidaIsAtomic_dup _ _ _
  | .kill _ => yoshidaIsAtomic_kill _
  | .fw _ _ => yoshidaIsAtomic_fw _ _
  | .br _ _ => yoshidaIsAtomic_br _ _
  | .bl _ _ => yoshidaIsAtomic_bl _ _
  | .sync _ _ _ => yoshidaIsAtomic_sync _ _ _
  | .deref _ => yoshidaIsAtomic_zero
  | .par P Q =>
    (yoshidaIsAtomic_par _ _).2 ⟨strictRhoToYoshida_atomic P, strictRhoToYoshida_atomic Q⟩

/-- Right inverse: `yoshidaAtomicToStrictRho (strictRhoToYoshida Q) = Q` for every top-deref-free
RHO combinator process `Q`. -/
theorem yoshidaAtomicToStrictRho_strictRhoToYoshida :
    ∀ {Q : RhoCombProc}, rhoCombIsTopDerefFree Q →
      yoshidaAtomicToStrictRho (strictRhoToYoshida Q) = Q
  | .zero, _ => rfl
  | .msg _ _, _ => by simp [strictRhoToYoshida, yoshidaAtomicToStrictRho]
  | .dup _ _ _, _ => rfl
  | .kill _, _ => rfl
  | .fw _ _, _ => rfl
  | .br _ _, _ => rfl
  | .bl _ _, _ => rfl
  | .sync _ _ _, _ => rfl
  | .deref a, h => (not_rhoCombIsTopDerefFree_deref a h).elim
  | .par P Q, hPQ => by
    have ⟨hP, hQ⟩ := (rhoCombIsTopDerefFree_par P Q).1 hPQ
    simp only [strictRhoToYoshida, yoshidaAtomicToStrictRho,
      yoshidaAtomicToStrictRho_strictRhoToYoshida hP,
      yoshidaAtomicToStrictRho_strictRhoToYoshida hQ]

/-- Left inverse: `strictRhoToYoshida (yoshidaAtomicToStrictRho P) = P` for every atomic Yoshida
process `P`. -/
theorem strictRhoToYoshida_yoshidaAtomicToStrictRho {P : YoshidaProc RhoCombName}
    (hP : yoshidaIsAtomic P) : strictRhoToYoshida (yoshidaAtomicToStrictRho P) = P := by
  induction P with
  | zero => rfl
  | msg _ b =>
    cases b
    simp [yoshidaAtomicToStrictRho, strictRhoToYoshida]
  | dup _ _ _ => rfl
  | kill _ => rfl
  | fw _ _ => rfl
  | br _ _ => rfl
  | bl _ _ => rfl
  | sync _ _ _ => rfl
  | new a Q => exact (not_yoshidaIsAtomic_new a Q hP).elim
  | rep Q => exact (not_yoshidaIsAtomic_rep Q hP).elim
  | par P₁ P₂ ih₁ ih₂ =>
    rw [yoshidaIsAtomic_par] at hP
    simp only [yoshidaAtomicToStrictRho, strictRhoToYoshida, ih₁ hP.1, ih₂ hP.2]

private theorem strictRhoCombFlat_yoshidaAtomicToStrictRho {P : YoshidaProc RhoCombName}
    (hP : yoshidaIsAtomic P) :
    strictRhoCombFlat (yoshidaAtomicToStrictRho P) =
      (yoshidaAtomicFlat P).map yoshidaAtomToStrictRho := by
  induction P with
  | zero => simp [yoshidaAtomicToStrictRho]
  | msg _ _ => simp [yoshidaAtomicToStrictRho, yoshidaAtomToStrictRho]
  | dup _ _ _ => simp [yoshidaAtomicToStrictRho, yoshidaAtomToStrictRho]
  | kill _ => simp [yoshidaAtomicToStrictRho, yoshidaAtomToStrictRho]
  | fw _ _ => simp [yoshidaAtomicToStrictRho, yoshidaAtomToStrictRho]
  | br _ _ => simp [yoshidaAtomicToStrictRho, yoshidaAtomToStrictRho]
  | bl _ _ => simp [yoshidaAtomicToStrictRho, yoshidaAtomToStrictRho]
  | sync _ _ _ => simp [yoshidaAtomicToStrictRho, yoshidaAtomToStrictRho]
  | new a Q => exact (not_yoshidaIsAtomic_new a Q hP).elim
  | rep Q => exact (not_yoshidaIsAtomic_rep Q hP).elim
  | par P₁ P₂ ih₁ ih₂ =>
    rw [yoshidaIsAtomic_par] at hP
    simp only [yoshidaAtomicToStrictRho, strictRhoCombFlat_par, yoshidaAtomicFlat_par,
      Multiset.map_add, ih₁ hP.1, ih₂ hP.2]

private theorem yoshidaStructCong_to_strictRho {P Q : YoshidaProc RhoCombName}
    (h : YoshidaStructCong P Q) (hP : yoshidaIsAtomic P) :
    StrictRhoCombStructCong (yoshidaAtomicToStrictRho P) (yoshidaAtomicToStrictRho Q) := by
  induction h with
  | refl _ => exact .refl _
  | symm h' ih => exact .symm (ih ((yoshidaStructCong_atomic h').1.2 hP))
  | trans h₁ _ ih₁ ih₂ => exact .trans (ih₁ hP) (ih₂ ((yoshidaStructCong_atomic h₁).1.1 hP))
  | of_alpha ha =>
    rw [(yoshidaAlphaEq_atomic ha).2 hP]
    exact .refl _
  | par_comm _ _ => exact .par_comm _ _
  | par_assoc _ _ _ => exact .par_assoc _ _ _
  | par_zero _ => exact .par_zero _
  | new_congr _ _ => exact (not_yoshidaIsAtomic_new _ _ hP).elim
  | par_congr _ _ ih₁ ih₂ =>
    rw [yoshidaIsAtomic_par] at hP
    exact .par_congr (ih₁ hP.1) (ih₂ hP.2)
  | rep_congr _ _ => exact (not_yoshidaIsAtomic_rep _ hP).elim

private theorem yoshidaRed_to_strictRho {P Q : YoshidaProc RhoCombName}
    (h : YoshidaRed P Q) (hP : yoshidaIsAtomic P) :
    StrictRhoCombRed (yoshidaAtomicToStrictRho P) (yoshidaAtomicToStrictRho Q) := by
  induction h with
  | dup a b c x => exact .dup a b c x.unquote
  | kill a x => exact .kill a x.unquote
  | fw a b x => exact .fw a b x.unquote
  | br a b x =>
    simpa [yoshidaAtomicToStrictRho, RhoCombName.quote_unquote] using
      StrictRhoCombRed.br a b x.unquote
  | bl a b x =>
    simpa [yoshidaAtomicToStrictRho, RhoCombName.quote_unquote] using
      StrictRhoCombRed.bl a b x.unquote
  | sync a b c x => exact .sync a b c x.unquote
  | rep _ => exact (not_yoshidaIsAtomic_rep _ hP).elim
  | par _ ih =>
    rw [yoshidaIsAtomic_par] at hP
    exact .par (ih hP.1)
  | equiv h₁ hstep h₂ ih =>
    have hP' := (yoshidaStructCong_atomic h₁).1.1 hP
    have hQ' := yoshidaRed_preserves_atomic hstep hP'
    exact .equiv (yoshidaStructCong_to_strictRho h₁ hP) (ih hP')
      (yoshidaStructCong_to_strictRho h₂ hQ')

private theorem strictRhoStructCong_to_yoshida {P Q : RhoCombProc}
    (h : StrictRhoCombStructCong P Q) (hP : rhoCombIsTopDerefFree P) :
    YoshidaStructCong (strictRhoToYoshida P) (strictRhoToYoshida Q) := by
  induction h with
  | refl _ => exact .refl _
  | symm h' ih => exact .symm (ih ((strictRhoCombStructCong_flat h').1.2 hP))
  | trans h₁ _ ih₁ ih₂ => exact .trans (ih₁ hP) (ih₂ ((strictRhoCombStructCong_flat h₁).1.1 hP))
  | par_comm _ _ => exact .par_comm _ _
  | par_assoc _ _ _ => exact .par_assoc _ _ _
  | par_zero _ => exact .par_zero _
  | par_congr _ _ ih₁ ih₂ =>
    rw [rhoCombIsTopDerefFree_par] at hP
    exact .par_congr (ih₁ hP.1) (ih₂ hP.2)

private theorem strictRhoRed_to_yoshida {P Q : RhoCombProc}
    (h : StrictRhoCombRed P Q) (hP : rhoCombIsTopDerefFree P) :
    YoshidaRed (strictRhoToYoshida P) (strictRhoToYoshida Q) := by
  induction h with
  | dup a b c R => exact .dup a b c (.quote R)
  | kill a R => exact .kill a (.quote R)
  | fw a b R => exact .fw a b (.quote R)
  | br a b R => exact .br a b (.quote R)
  | bl a b R => exact .bl a b (.quote R)
  | sync a b c R => exact .sync a b c (.quote R)
  | deref a _ =>
    rw [rhoCombIsTopDerefFree_par] at hP
    exact (not_rhoCombIsTopDerefFree_deref a hP.1).elim
  | par _ ih =>
    rw [rhoCombIsTopDerefFree_par] at hP
    exact .par (ih hP.1)
  | equiv h₁ hstep h₂ ih =>
    have hP' := (strictRhoCombStructCong_flat h₁).1.1 hP
    have hQ' := strictRhoCombRed_preserves_topDerefFree hstep hP'
    exact .equiv (strictRhoStructCong_to_yoshida h₁ hP) (ih hP')
      (strictRhoStructCong_to_yoshida h₂ hQ')

/-- **Positive exact faithfulness on the strict RHO combinator calculus**:
Removing the structural congruence axiom `*(@(P)) ≡ P` from RHO combinators restores exact
`N`-barbed faithfulness for every observation set `N` on the `new`-free, replication-free fragment
of Yoshida's combinator calculus. -/
theorem yoshidaAtomicToStrictRho_faithful (N : Set RhoCombName)
    {P Q : YoshidaProc RhoCombName} (hP : yoshidaIsAtomic P) (hQ : yoshidaIsAtomic Q) :
    yoshidaWeakBarbedBisim Eq N P Q ↔
      strictRhoCombWeakBarbedBisim N (yoshidaAtomicToStrictRho P) (yoshidaAtomicToStrictRho Q) := by
  rw [yoshidaWeakBarbedBisim_iff, strictRhoCombWeakBarbedBisim_iff]
  apply BarbedSystem.barbedBisimilar_iff_of_embed
    (S₁ := yoshidaBarbedSystem Eq) (S₂ := strictRhoCombBarbedSystem)
    (Inv := yoshidaIsAtomic) (f := yoshidaAtomicToStrictRho)
  · intro A B hA hAB
    exact yoshidaRed_preserves_atomic ((yoshidaBarbedSystem_red Eq A B).1 hAB) hA
  · intro A B hA hAB
    exact (strictRhoCombBarbedSystem_red _ _).2
      (yoshidaRed_to_strictRho ((yoshidaBarbedSystem_red Eq A B).1 hAB) hA)
  · intro A B' hA hAB'
    have hA_df : rhoCombIsTopDerefFree (yoshidaAtomicToStrictRho A) :=
      yoshidaAtomicToStrictRho_topDerefFree A
    have hred_s : StrictRhoCombRed (yoshidaAtomicToStrictRho A) B' :=
      (strictRhoCombBarbedSystem_red _ _).1 hAB'
    have hB'_df : rhoCombIsTopDerefFree B' := strictRhoCombRed_preserves_topDerefFree hred_s hA_df
    refine ⟨strictRhoToYoshida B', ?_, (yoshidaAtomicToStrictRho_strictRhoToYoshida hB'_df).symm⟩
    have hred := strictRhoRed_to_yoshida hred_s hA_df
    rw [strictRhoToYoshida_yoshidaAtomicToStrictRho hA] at hred
    exact (yoshidaBarbedSystem_red Eq _ _).2 hred
  · intro A x hA
    rw [yoshidaBarbedSystem_barb, strictRhoCombBarbedSystem_barb,
        yoshidaBarb_atomic_iff hA, strictRhoCombBarb_iff_flat,
        strictRhoCombFlat_yoshidaAtomicToStrictRho hA]
    constructor
    · rintro ⟨⟨b, hb⟩, ⟨y, hy, rfl⟩⟩
      exact ⟨⟨b.unquote, Multiset.mem_map.2 ⟨.msg x b, hb, rfl⟩⟩, hy⟩
    · rintro ⟨⟨R, hR⟩, hxN⟩
      rcases Multiset.mem_map.1 hR with ⟨a, ha, haeq⟩
      cases a with
      | msg x' b =>
        injection haeq with hxx' _
        subst hxx'
        exact ⟨⟨b, ha⟩, ⟨x', hxN, rfl⟩⟩
      | dup _ _ _ => cases haeq
      | kill _ => cases haeq
      | fw _ _ => cases haeq
      | br _ _ => cases haeq
      | bl _ _ => cases haeq
      | sync _ _ _ => cases haeq
  · exact hP
  · exact hQ

end Papers.arxiv_1703_07054
