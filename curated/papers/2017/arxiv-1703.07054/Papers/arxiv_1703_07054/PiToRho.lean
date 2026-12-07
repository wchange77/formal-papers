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
public import Papers.arxiv_1703_07054.PiRhoCalculus
public import Papers.arxiv_1703_07054.RhoCalculus
import Papers.arxiv_1703_07054.BarbedBisimulation
import Papers.arxiv_1703_07054.PiChainBisim
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.AddSub

/-!
# Appendix $\pi$-to-$\rho$ Translation, Theorem 2 Refutation, and Example 1

This module formalizes Appendix Section 4.6 of L. G. Meredith and M. Stay, *Name-free
combinators for concurrency* (`arXiv:1703.07054v2`, `main.tex:988-1101`): the $\pi$-to-$\rho$
translation `piToRho`, the fresh-name splitting maps `piNameLeft` / `piNameRight` (Remarks 2–3,
`main.tex:1040-1052`), a complete refutation of Theorem 2 (`main.tex:1054-1056`) under all
standing hypotheses, Appendix Example 1 (`main.tex:1069-1101`) comparing `(new v)(new v) u!(v)`
and `(new v) u!(v)`, and a repaired output clause `x!(y) ↦ x!(*y)` restoring dynamic
bound-payload propagation.

## Main definitions

- `piNameLeft`, `piNameRight`: left/right name-splitting maps $x^l = @(x!(*x))$ and
  $x^r = @(\mathsf{for}(x \leftarrow x) 0)$ (`main.tex:1032-1033`).
- `piInitN`, `piInitP`: canonical fresh allocator names disjoint up to `RhoNameEq` from each
  other and from `piFreeNames P` (`main.tex:997-1001`).
- `piToRho2nd`, `piToRho`: literal Appendix §4.6 translation (`main.tex:1004-1038`), faithfully
  implementing the quote-stripping output clause `[[x!(@Q)]]_2nd(n, p) = x!(Q)` (`main.tex:1011`).
- `IsPiToRhoLiteralTranslation`: specification capturing the `new`-free, `rep`-free clauses of
  `main.tex:1010-1017`.
- `piToRhoRepaired2nd`: repaired translation replacing `main.tex:1011` with `x!(y) ↦ x!(*y)`.
- `exDoubleNew`, `exSingleNew`: the two processes of Appendix Example 1 (`main.tex:1072-1076`).

## Main results

- `piNameLeft_not_nameEq_right`: `piNameLeft x` and `piNameRight y` are never `RhoNameEq`.
- `piToRho_isLiteralTranslation`, `piToRho_nonvacuity`: `piToRho` satisfies
  `IsPiToRhoLiteralTranslation` and exhibits non-degenerate reductions and barbs.
- `theorem2_refuted_asymmetric_fn`: refutation of Theorem 2 (`main.tex:1054-1056`) via the
  asymmetric observation set `FN(P)` (`P = 0`, `Q = a!(b)`).
- `theorem2_refuted_bound_payload`: refutation of Theorem 2 (`main.tex:1054-1056`) under
  symmetric `FN(P) = FN(Q)` and full `PiRhoStructCong` (including `name_eq`) for every
  translation satisfying `IsPiToRhoLiteralTranslation`, showing `main.tex:1011` destroys bound
  variables in output payloads.
- `theorem2_literal_refuted`: direct refutation of Theorem 2 on `piToRho` for both `FN(P)` and
  `FN(P) ∪ FN(Q)`.
- `example_doubleNew_piRhoStructCong_singleNew`, `example_doubleNew_two_steps`,
  `example_singleNew_one_step`, `example_repaired_rho_barbedBisim`: full formalization of
  Appendix Example 1 (`main.tex:1069-1101`).
- `repaired_counterexample_exhibits_barb`: the repaired clause `x!(y) ↦ x!(*y)` restores the
  expected weak `{c}`-barb on the Theorem 2 counterexample.
-/

public section

namespace Papers.arxiv_1703_07054

/-! ### Name splitting and canonical fresh allocator (`main.tex:997-1001, 1032-1033`) -/

/-- Left split name $x^l \triangleq @(x!(*x))$ (`main.tex:1032`). -/
def piNameLeft (x : RhoName) : RhoName :=
  .quote (.output x (.deref x))

/-- Right split name $x^r \triangleq @(\mathsf{for}(x \leftarrow x) 0)$ (`main.tex:1033`). -/
def piNameRight (x : RhoName) : RhoName :=
  .quote (.input x x .zero)

/-- `rhoCanonSig` of `piNameLeft x` is `(1, 0, 0)`. -/
theorem rhoCanonSig_piNameLeft (x : RhoName) : rhoCanonSig (piNameLeft x) = (1, 0, 0) :=
  rhoCanonSig_quote_output x (.deref x)

/-- `rhoCanonSig` of `piNameRight x` is `(0, 1, 0)`. -/
theorem rhoCanonSig_piNameRight (x : RhoName) : rhoCanonSig (piNameRight x) = (0, 1, 0) :=
  rhoCanonSig_quote_input x x .zero

/-- `piNameLeft x` and `piNameRight y` are never name-equivalent in the $\rho$-calculus. -/
theorem piNameLeft_not_nameEq_right (x y : RhoName) :
    ¬ RhoNameEq (piNameLeft x) (piNameRight y) := by
  intro h
  have hsig := rhoNameEq_canonSig h
  rw [rhoCanonSig_piNameLeft, rhoCanonSig_piNameRight] at hsig
  cases hsig

/-- Canonical fresh initial name `n` for a $\pi$-process `P`, separated by `rhoCanonSig` from all
free names of `P` and from `piInitP P` (`main.tex:997-1001`). -/
def piInitN (P : PiProc RhoName) : RhoName :=
  rhoNameOfNat ((piFreeNames P).sup (fun x ↦ (rhoCanonSig x).1) + 1)

/-- Canonical fresh initial allocator channel `p` for a $\pi$-process `P`, separated by
`rhoCanonSig` from all free names of `P` and from `piInitN P` (`main.tex:997-1001`). -/
def piInitP (P : PiProc RhoName) : RhoName :=
  rhoNameOfNat ((piFreeNames P).sup (fun x ↦ (rhoCanonSig x).1) + 2)

/-- `piInitN P` and `piInitP P` are never `RhoNameEq`. -/
theorem piInitN_not_nameEq_initP (P : PiProc RhoName) : ¬ RhoNameEq (piInitN P) (piInitP P) :=
  rhoNameOfNat_not_nameEq (by omega)

/-- `piInitN P ≠ piInitP P`. -/
theorem piInitN_ne_initP (P : PiProc RhoName) : piInitN P ≠ piInitP P :=
  fun h ↦ piInitN_not_nameEq_initP P (h ▸ .refl _)

/-- `piInitN P` is not `RhoNameEq` to any free name of `P`. -/
theorem piInitN_not_mem_freeNames (P : PiProc RhoName) {x : RhoName} (hx : x ∈ piFreeNames P) :
    ¬ RhoNameEq (piInitN P) x := by
  intro h
  have hsig := congrArg Prod.fst (rhoNameEq_canonSig h)
  simp only [piInitN, rhoCanonSig_nameOfNat] at hsig
  have hle : (rhoCanonSig x).1 ≤ (piFreeNames P).sup (fun u ↦ (rhoCanonSig u).1) :=
    Finset.le_sup (f := fun u ↦ (rhoCanonSig u).1) hx
  omega

/-- `piInitP P` is not `RhoNameEq` to any free name of `P`. -/
theorem piInitP_not_mem_freeNames (P : PiProc RhoName) {x : RhoName} (hx : x ∈ piFreeNames P) :
    ¬ RhoNameEq (piInitP P) x := by
  intro h
  have hsig := congrArg Prod.fst (rhoNameEq_canonSig h)
  simp only [piInitP, rhoCanonSig_nameOfNat] at hsig
  have hle : (rhoCanonSig x).1 ≤ (piFreeNames P).sup (fun u ↦ (rhoCanonSig u).1) :=
    Finset.le_sup (f := fun u ↦ (rhoCanonSig u).1) hx
  omega

/-! ### Literal Appendix §4.6 translation (`main.tex:1004-1038`) -/

/-- $\rho$-calculus replicator gadget `D(x) = for(y ← x) (*y | x!(*y))` (`main.tex:1023`). -/
def piDup (x : RhoName) : RhoProc :=
  let y := rhoFreshName {x}
  .input y x (.par (.deref y) (.output x (.deref y)))

/-- Literal Appendix §4.6 two-parameter translation `[[P]]_2nd(n, p)` (`main.tex:1009-1038`),
faithfully implementing `[[x!(@Q)]]_2nd(n, p) = x!(Q)` from `main.tex:1011`. -/
def piToRho2nd (n p : RhoName) : PiProc RhoName → RhoProc
  | .zero => .zero
  | .output x (.quote Q) => .output x Q
  | .input y x P => .input y x (piToRho2nd n p P)
  | .par P Q =>
    .par (piToRho2nd (piNameLeft n) (piNameLeft p) P)
      (piToRho2nd (piNameRight n) (piNameRight p) Q)
  | .new x P =>
    .par (.input x p (piToRho2nd (piNameLeft n) (piNameLeft p) P)) (.output p (.deref n))
  | .rep P =>
    let x := rhoFreshName (piFreeNames P ∪ {n, p, piNameLeft n, piNameRight n,
      piNameLeft p, piNameRight p})
    let body :=
      .input n (piNameRight n) (.input p (piNameRight p)
        (.par (piToRho2nd n p P)
          (.par (piDup x)
            (.par (.output (piNameRight n) (.deref (piNameLeft n)))
              (.output (piNameRight p) (.deref (piNameLeft p)))))))
    .par (.par (.output x body) (piDup x))
      (.par (.output (piNameRight n) (.deref (piNameLeft n)))
        (.output (piNameRight p) (.deref (piNameLeft p))))

/-- Top-level Appendix §4.6 translation `[[P]] = [[P]]_2nd(n, p)` (`main.tex:1004`). -/
def piToRho (P : PiProc RhoName) : RhoProc :=
  piToRho2nd (piInitN P) (piInitP P) P

/-- Predicate indicating that a $\pi$-process contains neither `new` nor `rep`. -/
def piIsNewRepFree {Name : Type*} : PiProc Name → Bool
  | .zero => true
  | .output _ _ => true
  | .input _ _ P => piIsNewRepFree P
  | .par P Q => piIsNewRepFree P && piIsNewRepFree Q
  | .new _ _ => false
  | .rep _ => false

/-- On `new`-free, `rep`-free processes, `piToRho2nd n p P` is independent of `(n, p)`. -/
theorem piToRho2nd_indep_of_newRepFree {P : PiProc RhoName} (h : piIsNewRepFree P = true)
    (n₁ p₁ n₂ p₂ : RhoName) : piToRho2nd n₁ p₁ P = piToRho2nd n₂ p₂ P := by
  induction P generalizing n₁ p₁ n₂ p₂ with
  | zero => rfl
  | output x y => cases y; rfl
  | input y x P ih =>
    simp only [piIsNewRepFree] at h
    simp only [piToRho2nd, ih h n₁ p₁ n₂ p₂]
  | par P Q ihP ihQ =>
    simp only [piIsNewRepFree, Bool.and_eq_true] at h
    simp only [piToRho2nd, ihP h.1 (piNameLeft n₁) (piNameLeft p₁) (piNameLeft n₂) (piNameLeft p₂),
      ihQ h.2 (piNameRight n₁) (piNameRight p₁) (piNameRight n₂) (piNameRight p₂)]
  | new _ _ => simp [piIsNewRepFree] at h
  | rep _ => simp [piIsNewRepFree] at h

/-- Specification capturing the four `new`-free, `rep`-free literal equations of Appendix §4.6
(`main.tex:1010-1017`), including `[[x!(@Q)]]_2nd = x!(Q)` (`main.tex:1011`). -/
structure IsPiToRhoLiteralTranslation (T : PiProc RhoName → RhoProc) : Prop where
  /-- `[[0]] ≡ 0` (`main.tex:1010`). -/
  map_zero : RhoStructCong (T .zero) .zero
  /-- `[[x!(@Q)]] ≡ x!(Q)` (`main.tex:1011`). -/
  map_output : ∀ (x : RhoName) (Q : RhoProc),
    RhoStructCong (T (.output x (.quote Q))) (.output x Q)
  /-- `[[for(y ← x) P]] ≡ for(y ← x) [[P]]` on `new`-free, `rep`-free `P` (`main.tex:1012-1014`). -/
  map_input : ∀ (y x : RhoName) (P : PiProc RhoName),
    piIsNewRepFree P = true → RhoStructCong (T (.input y x P)) (.input y x (T P))
  /-- `[[P | Q]] ≡ [[P]] | [[Q]]` on `new`-free, `rep`-free `P, Q` (`main.tex:1015-1017`). -/
  map_par : ∀ (P Q : PiProc RhoName),
    piIsNewRepFree P = true → piIsNewRepFree Q = true →
    RhoStructCong (T (.par P Q)) (.par (T P) (T Q))

/-- `piToRho` satisfies `IsPiToRhoLiteralTranslation`. -/
theorem piToRho_isLiteralTranslation : IsPiToRhoLiteralTranslation piToRho where
  map_zero := .refl _
  map_output _ _ := .refl _
  map_input y x P hP := by
    simp only [piToRho, piToRho2nd]
    rw [piToRho2nd_indep_of_newRepFree hP (piInitN (.input y x P)) (piInitP (.input y x P))
      (piInitN P) (piInitP P)]
    exact .refl _
  map_par P Q hP hQ := by
    simp only [piToRho, piToRho2nd]
    rw [piToRho2nd_indep_of_newRepFree hP _ _ (piInitN P) (piInitP P),
      piToRho2nd_indep_of_newRepFree hQ _ _ (piInitN Q) (piInitP Q)]
    exact .refl _

/-- Standing-hypothesis non-vacuity witness for `IsPiToRhoLiteralTranslation`: `piToRho` satisfies
the specification and maps a non-trivial communicating $\pi$-process to a reducing $\rho$-process
exhibiting a barb on `rhoNameOfNat 2`. -/
theorem piToRho_nonvacuity :
    ∃ (T : PiProc RhoName → RhoProc) (P : PiProc RhoName) (R : RhoProc),
      IsPiToRhoLiteralTranslation T ∧
      RhoRed (T P) R ∧
      RhoBarb {rhoNameOfNat 2} R (rhoNameOfNat 2) := by
  let a := rhoNameOfNat 1
  let b := rhoNameOfNat 2
  let y := rhoNameOfNat 6
  let P : PiProc RhoName := .par (.input y a (.output b (.quote .zero))) (.output a (.quote .zero))
  refine ⟨piToRho, P, .output b .zero, piToRho_isLiteralTranslation, ?_, ?_⟩
  · have hP : piToRho P = .par (.input y a (.output b .zero)) (.output a .zero) := rfl
    rw [hP]
    have hby : b ≠ y := rhoNameOfNat_ne (by decide)
    have hsub : rhoSubst .zero y (.output b .zero) = .output b .zero := by
      simp [rhoSubst_output, hby]
    have hc := RhoRed.comm (y := y) (P := .output b .zero) (Q := .zero) (.refl a)
    rwa [hsub] at hc
  · exact .out (Set.mem_singleton b) (.refl b)

/-! ### Refutations of Theorem 2 (`main.tex:1054-1056`) -/

/-- **Refutation of Theorem 2 (asymmetric observation set `FN(P)`, `main.tex:1054-1056`)**:
For `P = 0` and `Q = a!(b)` (`a = rhoNameOfNat 1`, `b = rhoNameOfNat 2`), `FN(P) = ∅`, so
`P` and `Q` are NOT barbed bisimilar in the $\pi$-calculus (under either `PiRed` or full
`PiRhoRed` over `Set.univ`), yet `T P ≈_{FN(P)} T Q` holds vacuously for EVERY translation `T`. -/
theorem theorem2_refuted_asymmetric_fn (T : PiProc RhoName → RhoProc) :
    ∃ P Q : PiProc RhoName,
      piFreeNames P = ∅ ∧
      ¬ piWeakBarbedBisim rhoFreshName Set.univ P Q ∧
      ¬ piRhoWeakBarbedBisim Set.univ P Q ∧
      rhoWeakBarbedBisim (piFreeNames P : Set RhoName) (T P) (T Q) := by
  let a := rhoNameOfNat 1
  let b := rhoNameOfNat 2
  refine ⟨.zero, .output a b, by simp, ?_, ?_, ?_⟩
  · intro hbis
    rw [piWeakBarbedBisim_iff] at hbis
    have hQ : (piBarbedSystem rhoFreshName).WeakBarb Set.univ (.output a b) a :=
      BarbedSystem.weakBarb_of_barb _ ((piBarbedSystem_barb ..).2 (.out (Set.mem_univ a)))
    have hP := (hbis.weakBarb_iff a).2 hQ
    rcases (BarbedSystem.weakBarb_iff (S := piBarbedSystem rhoFreshName)).1 hP with ⟨P', hred, hb⟩
    have hEq : P' = .zero := BarbedSystem.multiRed_eq_of_terminal (S := piBarbedSystem rhoFreshName)
      (fun R hR ↦ not_piRed_zero R ((piBarbedSystem_red ..).1 hR)) hred
    subst hEq
    exact not_piBarb_zero Set.univ a ((piBarbedSystem_barb ..).1 hb)
  · intro hbis
    rw [piRhoWeakBarbedBisim_iff] at hbis
    have hQ : piRhoBarbedSystem.WeakBarb Set.univ (.output a b) a :=
      BarbedSystem.weakBarb_of_barb _
        ((piRhoBarbedSystem_barb ..).2 (.out (Set.mem_univ a) (.refl a)))
    have hP := (hbis.weakBarb_iff a).2 hQ
    rcases (BarbedSystem.weakBarb_iff (S := piRhoBarbedSystem)).1 hP with ⟨P', hred, hb⟩
    have hEq : P' = .zero := BarbedSystem.multiRed_eq_of_terminal (S := piRhoBarbedSystem)
      (fun R hR ↦ not_piRhoRed_zero R ((piRhoBarbedSystem_red ..).1 hR)) hred
    subst hEq
    exact not_piRhoBarb_zero Set.univ a ((piRhoBarbedSystem_barb ..).1 hb)
  · rw [piFreeNames_zero, Finset.coe_empty, rhoWeakBarbedBisim_iff]
    exact rhoBarbedSystem.barbedBisimilar_of_no_barbs
      (fun R x hb ↦ not_rhoBarb_empty R x ((rhoBarbedSystem_barb ..).1 hb)) (T .zero)
      (T (.output a b))

private theorem rhoNotMem_freeNames_repOut {i k : ℕ} (hi : i ≠ 0) :
    rhoNameOfNat i ∉ rhoFreeNames (rhoRepOut k) := by
  intro hmem
  have hsub := rhoFreeNames_repOut_subset k hmem
  rw [Finset.mem_singleton, ← rhoNameOfNat_zero] at hsub
  exact rhoNameOfNat_ne hi hsub

/-- **Refutation of Theorem 2 (bound-payload failure under symmetric `FN(P) = FN(Q)`,
`main.tex:1054-1056`)**:
For EVERY translation `T` satisfying the literal Appendix §4.6 clauses
`IsPiToRhoLiteralTranslation T` (in particular `piToRho`), the `new`-free, `rep`-free processes
`P = for(y ← a) b!(y) | for(z ← b) z!(d) | a!(c)` and
`Q = for(y ← a) b!(c) | for(z ← b) z!(d) | a!(c)` (with pairwise non-`RhoNameEq` names
`a = n_1, b = n_2, c = n_3, d = n_4, z = n_5, y = n_6`) satisfy:
1. `piFreeNames P = piFreeNames Q` and `c ∈ piFreeNames P`,
2. `P` and `Q` are `M`-barbed bisimilar for EVERY `M` in both `PiRed` and full `PiRhoRed`
   (including the name-equivalence law `main.tex:965`),
3. `T P` and `T Q` are NOT `N`-barbed bisimilar for ANY observation set `N ∋ c` (because
   `main.tex:1011` strips the quote from bound variable `y` in `b!(y)`, disconnecting it from the
   received channel `c`). -/
theorem theorem2_refuted_bound_payload {T : PiProc RhoName → RhoProc}
    (hT : IsPiToRhoLiteralTranslation T) :
    ∃ (P Q : PiProc RhoName) (c : RhoName),
      piIsNewRepFree P = true ∧
      piIsNewRepFree Q = true ∧
      piFreeNames P = piFreeNames Q ∧
      c ∈ piFreeNames P ∧
      (∀ M : Set RhoName, piWeakBarbedBisim rhoFreshName M P Q) ∧
      (∀ M : Set RhoName, piRhoWeakBarbedBisim M P Q) ∧
      (∀ N : Set RhoName, c ∈ N → ¬ rhoWeakBarbedBisim N (T P) (T Q)) := by
  let a := rhoNameOfNat 1
  let b := rhoNameOfNat 2
  let c := rhoNameOfNat 3
  let d := rhoNameOfNat 4
  let z := rhoNameOfNat 5
  let y := rhoNameOfNat 6
  let P : PiProc RhoName :=
    .par (.par (.input y a (.output b y)) (.input z b (.output z d))) (.output a c)
  let Q : PiProc RhoName :=
    .par (.par (.input y a (.output b c)) (.input z b (.output z d))) (.output a c)
  have hyb : ¬ RhoNameEq y b := rhoNameOfNat_not_nameEq (by decide)
  have hyc : ¬ RhoNameEq y c := rhoNameOfNat_not_nameEq (by decide)
  have hab : ¬ RhoNameEq a b := rhoNameOfNat_not_nameEq (by decide)
  have hba : ¬ RhoNameEq b a := rhoNameOfNat_not_nameEq (by decide)
  have hca : ¬ RhoNameEq c a := rhoNameOfNat_not_nameEq (by decide)
  have hcb : ¬ RhoNameEq c b := rhoNameOfNat_not_nameEq (by decide)
  have hcy : ¬ RhoNameEq c y := rhoNameOfNat_not_nameEq (by decide)
  have hyb_ne : y ≠ b := rhoNameOfNat_ne (by decide)
  have hyc_ne : y ≠ c := rhoNameOfNat_ne (by decide)
  have hab_ne : a ≠ b := rhoNameOfNat_ne (by decide)
  have hdz_ne : d ≠ z := rhoNameOfNat_ne (by decide)
  have hfnP : piFreeNames P = {a, b, c, d} := by
    ext u
    simp only [P, piFreeNames_par, piFreeNames_input, piFreeNames_output, Finset.mem_union,
      Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (((rfl | ⟨huy, rfl | rfl⟩) | (rfl | ⟨huz, rfl | rfl⟩)) | (rfl | rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (huy rfl).elim
      · exact Or.inr (Or.inl rfl)
      · exact (huz rfl).elim
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Or.inr (Or.inr ⟨hdz_ne, Or.inr rfl⟩))
  have hfnQ : piFreeNames Q = {a, b, c, d} := by
    ext u
    simp only [Q, piFreeNames_par, piFreeNames_input, piFreeNames_output, Finset.mem_union,
      Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (((rfl | ⟨_, rfl | rfl⟩) | (rfl | ⟨huz, rfl | rfl⟩)) | (rfl | rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact (huz rfl).elim
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Or.inr (Or.inr ⟨hdz_ne, Or.inr rfl⟩))
  refine ⟨P, Q, c, rfl, rfl, hfnP.trans hfnQ.symm, by rw [hfnP]; simp,
    fun M ↦ pi_chain_bisim rhoFreshName_not_mem hyb_ne hyc_ne hab_ne M,
    fun M ↦ piRho_chain_bisim hyb hyc hab M, ?_⟩
  intro N hcN hbis
  let P_rho : RhoProc :=
    .par (.par (.input y a (.output b (rhoRepOut 6)))
      (.input z b (.output z (rhoRepOut 4)))) (.output a (rhoRepOut 3))
  let Q_rho : RhoProc :=
    .par (.par (.input y a (.output b (rhoRepOut 3)))
      (.input z b (.output z (rhoRepOut 4)))) (.output a (rhoRepOut 3))
  have hTP_cong : RhoStructCong (T P) P_rho := by
    have h1 := hT.map_par (.par (.input y a (.output b y)) (.input z b (.output z d)))
      (.output a c) rfl rfl
    have h2 := hT.map_par (.input y a (.output b y)) (.input z b (.output z d)) rfl rfl
    have h3 := hT.map_input y a (.output b y) rfl
    have h4 := hT.map_input z b (.output z d) rfl
    have h5 : RhoStructCong (T (.output b y)) (.output b (rhoRepOut 6)) := by
      simpa only [y, rhoNameOfNat_eq] using hT.map_output b (rhoRepOut 6)
    have h6 : RhoStructCong (T (.output z d)) (.output z (rhoRepOut 4)) := by
      simpa only [d, rhoNameOfNat_eq] using hT.map_output z (rhoRepOut 4)
    have h7 : RhoStructCong (T (.output a c)) (.output a (rhoRepOut 3)) := by
      simpa only [c, rhoNameOfNat_eq] using hT.map_output a (rhoRepOut 3)
    exact .trans h1 (.par_congr
      (.trans h2 (.par_congr (.trans h3 (.input_congr h5)) (.trans h4 (.input_congr h6)))) h7)
  have hTQ_cong : RhoStructCong (T Q) Q_rho := by
    have h1 := hT.map_par (.par (.input y a (.output b c)) (.input z b (.output z d)))
      (.output a c) rfl rfl
    have h2 := hT.map_par (.input y a (.output b c)) (.input z b (.output z d)) rfl rfl
    have h3 := hT.map_input y a (.output b c) rfl
    have h4 := hT.map_input z b (.output z d) rfl
    have h5 : RhoStructCong (T (.output b c)) (.output b (rhoRepOut 3)) := by
      simpa only [c, rhoNameOfNat_eq] using hT.map_output b (rhoRepOut 3)
    have h6 : RhoStructCong (T (.output z d)) (.output z (rhoRepOut 4)) := by
      simpa only [d, rhoNameOfNat_eq] using hT.map_output z (rhoRepOut 4)
    have h7 : RhoStructCong (T (.output a c)) (.output a (rhoRepOut 3)) := by
      simpa only [c, rhoNameOfNat_eq] using hT.map_output a (rhoRepOut 3)
    exact .trans h1 (.par_congr
      (.trans h2 (.par_congr (.trans h3 (.input_congr h5)) (.trans h4 (.input_congr h6)))) h7)
  have hbis' : rhoWeakBarbedBisim N P_rho Q_rho := by
    rw [rhoWeakBarbedBisim_iff] at hbis ⊢
    exact rhoBarbedSystem.barbedBisimilar_trans
      (rhoBarbedSystem.barbedBisimilar_symm
        (rhoWeakBarbedBisim_iff.1 (rhoWeakBarbedBisim_of_structCong N hTP_cong)))
      (rhoBarbedSystem.barbedBisimilar_trans hbis
        (rhoWeakBarbedBisim_iff.1 (rhoWeakBarbedBisim_of_structCong N hTQ_cong)))
  -- Step 1: `Q_rho` exhibits a weak `N`-barb on `c` in 2 steps.
  have hQ_weak : rhoBarbedSystem.WeakBarb N Q_rho c := by
    have hyC : y ∉ rhoFreeNames (rhoRepOut 3) := rhoNotMem_freeNames_repOut (by decide)
    have hzD : z ∉ rhoFreeNames (rhoRepOut 4) := rhoNotMem_freeNames_repOut (by decide)
    have hstep1 : RhoRed Q_rho (.par (.output b (rhoRepOut 3))
        (.input z b (.output z (rhoRepOut 4)))) := by
      have hcomm : RhoRed (.par (.input y a (.output b (rhoRepOut 3))) (.output a (rhoRepOut 3)))
          (.output b (rhoRepOut 3)) := by
        have hs : rhoSubst (rhoRepOut 3) y (.output b (rhoRepOut 3)) = .output b (rhoRepOut 3) := by
          rw [rhoSubst_output, rhoSubst_of_not_mem_freeNames _ y hyC]
          simp [Ne.symm hyb_ne]
        have hc := RhoRed.comm (y := y) (P := .output b (rhoRepOut 3))
          (Q := rhoRepOut 3) (.refl a)
        rwa [hs] at hc
      have hpre : RhoStructCong Q_rho
          (.par (.par (.input y a (.output b (rhoRepOut 3))) (.output a (rhoRepOut 3)))
            (.input z b (.output z (rhoRepOut 4)))) := by
        refine .trans (.par_assoc _ _ _) ?_
        refine .trans (.par_congr (.refl _) (.par_comm _ _)) ?_
        exact .symm (.par_assoc _ _ _)
      exact .equiv hpre (.par hcomm) (.refl _)
    have hstep2 : RhoRed (.par (.output b (rhoRepOut 3)) (.input z b (.output z (rhoRepOut 4))))
        (.output c (rhoRepOut 4)) := by
      have hcomm : RhoRed (.par (.input z b (.output z (rhoRepOut 4))) (.output b (rhoRepOut 3)))
          (.output c (rhoRepOut 4)) := by
        have hs : rhoSubst (rhoRepOut 3) z (.output z (rhoRepOut 4)) = .output c (rhoRepOut 4) := by
          rw [rhoSubst_output, rhoSubst_of_not_mem_freeNames _ z hzD]
          simp [c, rhoNameOfNat_eq]
        have hc := RhoRed.comm (y := z) (P := .output z (rhoRepOut 4))
          (Q := rhoRepOut 3) (.refl b)
        rwa [hs] at hc
      exact .equiv (.par_comm _ _) hcomm (.refl _)
    have hmulti : rhoBarbedSystem.MultiRed Q_rho (.output c (rhoRepOut 4)) :=
      rhoBarbedSystem.multiRed_trans
        (rhoBarbedSystem.multiRed_single ((rhoBarbedSystem_red ..).2 hstep1))
        (rhoBarbedSystem.multiRed_single ((rhoBarbedSystem_red ..).2 hstep2))
    exact rhoBarbedSystem.weakBarb_of_multiRed hmulti
      (rhoBarbedSystem.weakBarb_of_barb ((rhoBarbedSystem_barb ..).2 (.out hcN (.refl c))))
  -- Step 2: Every derivative of `P_rho` satisfies a 3-state invariant excluding barb `c`.
  let I₁ := toRhoProcQ (.input y a (.output b (rhoRepOut 6)))
  let I₂ := toRhoProcQ (.input z b (.output z (rhoRepOut 4)))
  let Inv (R : RhoProc) : Prop :=
    rhoFlatQ R = {.input a I₁, .input b I₂, .output a (toRhoProcQ (rhoRepOut 3))} ∨
    rhoFlatQ R = {.output b (toRhoProcQ (rhoRepOut 6)), .input b I₂} ∨
    ∃ x₀, RhoNameEq x₀ y ∧ rhoFlatQ R = {.output x₀ (toRhoProcQ (rhoRepOut 4))}
  have hInv_init : Inv P_rho := by
    left
    simp only [P_rho, rhoFlatQ_par, rhoFlatQ_input, rhoFlatQ_output, I₁, I₂]
    rfl
  have hInv_step : ∀ ⦃A B : RhoProc⦄, Inv A → rhoBarbedSystem.red A B → Inv B := by
    intro A B hA hstep
    rw [rhoBarbedSystem_red] at hstep
    rcases rhoRed_flatQ hstep with ⟨y', x₁, x₂, body, payload, rest, hx₁₂, hAflat, hBflat⟩
    rcases hA with h0 | h1 | ⟨x₀, hx₀y, h2⟩
    · -- State 0 → State 1
      rw [h0] at hAflat
      have hout : RhoAtomQ.output x₂ (toRhoProcQ payload) ∈
          ({.input a I₁, .input b I₂, .output a (toRhoProcQ (rhoRepOut 3))} :
            Multiset RhoAtomQ) := by
        rw [hAflat]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        RhoAtomQ.output.injEq] at hout
      rcases hout with h_i1 | h_i2 | ⟨rfl, hpay⟩
      · cases h_i1
      · cases h_i2
      have hinp : RhoAtomQ.input x₁ (toRhoProcQ (.input y' x₁ body)) ∈
          ({.input a I₁, .input b I₂, .output a (toRhoProcQ (rhoRepOut 3))} :
            Multiset RhoAtomQ) := by
        rw [hAflat]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        RhoAtomQ.input.injEq] at hinp
      rcases hinp with ⟨rfl, hQ⟩ | ⟨rfl, _⟩ | h_o
      · have hcongI : RhoStructCong (.input y a (.output b (rhoRepOut 6))) (.input y' a body) :=
          .symm (toRhoProcQ_exact hQ)
        have hyK : y ∉ rhoFreeNames (.output b (rhoRepOut 6)) := by
          simp only [rhoFreeNames_output, Finset.mem_insert, not_or]
          exact ⟨hyb_ne, rhoNotMem_freeNames_repOut (by decide : 6 ≠ 0)⟩
        have hsub := rhoStructCong_input_const_subst (payload := payload) hyK hcongI
        have hrest : rest = {.input b I₂} := by
          rw [hQ, hpay] at hAflat
          have hswap : ({.input a I₁, .input b I₂,
                .output a (toRhoProcQ (rhoRepOut 3))} : Multiset RhoAtomQ) =
              ({.input a I₁, .output a (toRhoProcQ (rhoRepOut 3))} : Multiset RhoAtomQ) +
                {.input b I₂} := by
            simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
            exact congrArg _ (Multiset.cons_swap _ _ 0)
          rw [hswap] at hAflat
          have heq := add_left_cancel hAflat
          exact heq.symm
        right; left
        rw [hBflat, hsub, hrest, rhoFlatQ_output]
        rfl
      · exact (hba hx₁₂).elim
      · cases h_o
    · -- State 1 → State 2
      rw [h1] at hAflat
      have hout : RhoAtomQ.output x₂ (toRhoProcQ payload) ∈
          ({.output b (toRhoProcQ (rhoRepOut 6)), .input b I₂} : Multiset RhoAtomQ) := by
        rw [hAflat]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        RhoAtomQ.output.injEq] at hout
      rcases hout with ⟨rfl, hpay⟩ | h_i
      · have hinp : RhoAtomQ.input x₁ (toRhoProcQ (.input y' x₁ body)) ∈
            ({.output b (toRhoProcQ (rhoRepOut 6)), .input b I₂} : Multiset RhoAtomQ) := by
          rw [hAflat]; simp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
          RhoAtomQ.input.injEq] at hinp
        rcases hinp with h_o | ⟨rfl, hQ⟩
        · cases h_o
        · have hcongI : RhoStructCong (.input z b (.output z (rhoRepOut 4))) (.input y' b body) :=
            .symm (toRhoProcQ_exact hQ)
          have hzD : z ∉ rhoFreeNames (rhoRepOut 4) := rhoNotMem_freeNames_repOut (by decide)
          have hsub := rhoStructCong_input_bound_output_subst (payload := payload) hzD hcongI
          have hrest : rest = 0 := by
            rw [hQ, hpay] at hAflat
            have hswap : ({.output b (toRhoProcQ (rhoRepOut 6)), .input b I₂} : Multiset RhoAtomQ) =
                ({.input b I₂, .output b (toRhoProcQ (rhoRepOut 6))} : Multiset RhoAtomQ) + 0 := by
              simp only [add_zero, Multiset.insert_eq_cons]
              exact Multiset.cons_swap _ _ 0
            rw [hswap] at hAflat
            exact (add_left_cancel hAflat).symm
          right; right
          have hqy : RhoNameEq (.quote payload) y := by
            simpa only [y, rhoNameOfNat_eq] using RhoNameEq.quote_congr (toRhoProcQ_exact hpay)
          refine ⟨.quote payload, hqy, ?_⟩
          rw [hBflat, hsub, hrest, add_zero]
      · cases h_i
    · -- State 2: stuck (no input atoms)
      exfalso
      have hinp : RhoAtomQ.input x₁ (toRhoProcQ (.input y' x₁ body)) ∈
          ({.output x₀ (toRhoProcQ (rhoRepOut 4))} : Multiset RhoAtomQ) := by
        rw [← h2, hAflat]; simp
      rw [Multiset.mem_singleton] at hinp
      cases hinp
  have hP_weak : rhoBarbedSystem.WeakBarb N P_rho c :=
    ((rhoWeakBarbedBisim_iff.1 hbis').weakBarb_iff c).2 hQ_weak
  rcases (BarbedSystem.weakBarb_iff (S := rhoBarbedSystem)).1 hP_weak with ⟨R, hmulti, hbarb⟩
  have hR_inv : Inv R := rhoBarbedSystem.multiRed_preserves hInv_step hmulti hInv_init
  rcases (rhoBarb_flatQ ((rhoBarbedSystem_barb ..).1 hbarb)).1 with ⟨Q', hQ'⟩
  rcases hR_inv with h0 | h1 | ⟨x₀, hx₀y, h2⟩
  · rw [h0] at hQ'
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      RhoAtomQ.output.injEq] at hQ'
    rcases hQ' with h_i1 | h_i2 | ⟨hEq, _⟩
    · cases h_i1
    · cases h_i2
    · exact hca (hEq ▸ .refl _)
  · rw [h1] at hQ'
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      RhoAtomQ.output.injEq] at hQ'
    rcases hQ' with ⟨hEq, _⟩ | h_i
    · exact hcb (hEq ▸ .refl _)
    · cases h_i
  · rw [h2, Multiset.mem_singleton] at hQ'
    injection hQ' with hEq _
    exact hcy (hEq ▸ hx₀y)

/-- **Literal Theorem 2 refutation (`main.tex:1054-1056`)**:
Both the literal `FN(P)` statement and the symmetrized `FN(P) ∪ FN(Q)` statement of Theorem 2
fail on the Appendix §4.6 translation `piToRho` under full `piRhoWeakBarbedBisim`. -/
theorem theorem2_literal_refuted :
    ¬ (∀ P Q : PiProc RhoName,
        piRhoWeakBarbedBisim Set.univ P Q ↔
          rhoWeakBarbedBisim (piFreeNames P : Set RhoName) (piToRho P) (piToRho Q)) ∧
    ¬ (∀ P Q : PiProc RhoName,
        piRhoWeakBarbedBisim Set.univ P Q ↔
          rhoWeakBarbedBisim ((piFreeNames P ∪ piFreeNames Q : Finset RhoName) : Set RhoName)
            (piToRho P) (piToRho Q)) := by
  constructor
  · intro h
    rcases theorem2_refuted_asymmetric_fn piToRho with ⟨P, Q, _, _, hnotPi, hRho⟩
    exact hnotPi ((h P Q).2 hRho)
  · intro h
    rcases theorem2_refuted_bound_payload piToRho_isLiteralTranslation with
      ⟨P, Q, c, _, _, _, hcP, _, hPi, hnotRho⟩
    have hcU : c ∈ ((piFreeNames P ∪ piFreeNames Q : Finset RhoName) : Set RhoName) := by
      simp [hcP]
    exact hnotRho _ hcU ((h P Q).1 (hPi Set.univ))

/-! ### Repaired output clause (`x!(y) ↦ x!(*y)`) and Appendix Example 1 (`main.tex:1069-1101`) -/

/-- Repaired $\pi$-to-$\rho$ two-parameter translation replacing the static quote-stripping
output rule `main.tex:1011` (`x!(@Q) ↦ x!(Q)`) with dynamic dereference `x!(y) ↦ x!(*y)`
(matching the authors' own intended notation in Appendix Example 1 `main.tex:1072-1076`). -/
def piToRhoRepaired2nd (n p : RhoName) : PiProc RhoName → RhoProc
  | .zero => .zero
  | .output x y => .output x (.deref y)
  | .input y x P => .input y x (piToRhoRepaired2nd n p P)
  | .par P Q =>
    .par (piToRhoRepaired2nd (piNameLeft n) (piNameLeft p) P)
      (piToRhoRepaired2nd (piNameRight n) (piNameRight p) Q)
  | .new x P =>
    .par (.input x p (piToRhoRepaired2nd (piNameLeft n) (piNameLeft p) P))
      (.output p (.deref n))
  | .rep P =>
    let x := rhoFreshName (piFreeNames P ∪ {n, p, piNameLeft n, piNameRight n,
      piNameLeft p, piNameRight p})
    let body :=
      .input n (piNameRight n) (.input p (piNameRight p)
        (.par (piToRhoRepaired2nd n p P)
          (.par (piDup x)
            (.par (.output (piNameRight n) (.deref (piNameLeft n)))
              (.output (piNameRight p) (.deref (piNameLeft p)))))))
    .par (.par (.output x body) (piDup x))
      (.par (.output (piNameRight n) (.deref (piNameLeft n)))
        (.output (piNameRight p) (.deref (piNameLeft p))))

/-- Under the repaired output clause `x!(y) ↦ x!(*y)`, the Theorem 2 counterexample process `P`
reduces in 2 steps to `(@(*c))!(*d)`, exhibiting a weak `{c}`-barb on `@(*c)` via
`RhoNameEq.quote_drop` (`@(*c) ≡_N c`). -/
theorem repaired_counterexample_exhibits_barb (n p : RhoName) :
    let a := rhoNameOfNat 1
    let b := rhoNameOfNat 2
    let c := rhoNameOfNat 3
    let d := rhoNameOfNat 4
    let z := rhoNameOfNat 5
    let y := rhoNameOfNat 6
    let P : PiProc RhoName :=
      .par (.par (.input y a (.output b y)) (.input z b (.output z d))) (.output a c)
    rhoBarbedSystem.MultiRed (piToRhoRepaired2nd n p P)
      (.output (.quote (.deref c)) (.deref d)) ∧
    rhoBarbedSystem.WeakBarb {c} (piToRhoRepaired2nd n p P) (.quote (.deref c)) := by
  intro a b c d z y P
  have hyb : y ≠ b := rhoNameOfNat_ne (by decide)
  have hdz : d ≠ z := rhoNameOfNat_ne (by decide)
  have hstep1 : RhoRed (piToRhoRepaired2nd n p P)
      (.par (.output b (.deref c)) (.input z b (.output z (.deref d)))) := by
    simp only [P, piToRhoRepaired2nd]
    have hcomm : RhoRed (.par (.input y a (.output b (.deref y))) (.output a (.deref c)))
        (.output b (.deref c)) := by
      have hs : rhoSubst (.deref c) y (.output b (.deref y)) = .output b (.deref c) := by
        simp [rhoSubst_output, rhoSubst_deref, Ne.symm hyb]
      have hc := RhoRed.comm (y := y) (P := .output b (.deref y)) (Q := .deref c) (.refl a)
      rwa [hs] at hc
    have hpre : RhoStructCong
        (.par (.par (.input y a (.output b (.deref y))) (.input z b (.output z (.deref d))))
          (.output a (.deref c)))
        (.par (.par (.input y a (.output b (.deref y))) (.output a (.deref c)))
          (.input z b (.output z (.deref d)))) := by
      refine .trans (.par_assoc _ _ _) ?_
      refine .trans (.par_congr (.refl _) (.par_comm _ _)) ?_
      exact .symm (.par_assoc _ _ _)
    exact .equiv hpre (.par hcomm) (.refl _)
  have hstep2 : RhoRed (.par (.output b (.deref c)) (.input z b (.output z (.deref d))))
      (.output (.quote (.deref c)) (.deref d)) := by
    have hcomm : RhoRed (.par (.input z b (.output z (.deref d))) (.output b (.deref c)))
        (.output (.quote (.deref c)) (.deref d)) := by
      have hs : rhoSubst (.deref c) z (.output z (.deref d)) =
          .output (.quote (.deref c)) (.deref d) := by
        simp [rhoSubst_output, rhoSubst_deref, hdz]
      have hc := RhoRed.comm (y := z) (P := .output z (.deref d)) (Q := .deref c) (.refl b)
      rwa [hs] at hc
    exact .equiv (.par_comm _ _) hcomm (.refl _)
  have hmulti : rhoBarbedSystem.MultiRed (piToRhoRepaired2nd n p P)
      (.output (.quote (.deref c)) (.deref d)) :=
    rhoBarbedSystem.multiRed_trans
      (rhoBarbedSystem.multiRed_single ((rhoBarbedSystem_red ..).2 hstep1))
      (rhoBarbedSystem.multiRed_single ((rhoBarbedSystem_red ..).2 hstep2))
  refine ⟨hmulti, rhoBarbedSystem.weakBarb_of_multiRed hmulti
    (rhoBarbedSystem.weakBarb_of_barb ((rhoBarbedSystem_barb ..).2 ?_))⟩
  exact .out (Set.mem_singleton c) (.quote_drop c)

/-- Doubly restricted output `(new v)(new v) u!(v)` of Appendix Example 1 (`main.tex:1072`). -/
def exDoubleNew (u v : RhoName) : PiProc RhoName :=
  .new v (.new v (.output u v))

/-- Singly restricted output `(new v) u!(v)` of Appendix Example 1 (`main.tex:1076`). -/
def exSingleNew (u v : RhoName) : PiProc RhoName :=
  .new v (.output u v)

/-- In the $\pi$-calculus, `(new v)(new v) u!(v) ≡ (new v) u!(v)` (`main.tex:1084`). -/
theorem example_doubleNew_structCong_singleNew (u v : RhoName) :
    PiStructCong (exDoubleNew u v) (exSingleNew u v) :=
  .scope_idem v (.output u v)

/-- In the $\pi$-calculus over `RhoName`, `(new v)(new v) u!(v) ≡ (new v) u!(v)`
(`main.tex:1084`). -/
theorem example_doubleNew_piRhoStructCong_singleNew (u v : RhoName) :
    PiRhoStructCong (exDoubleNew u v) (exSingleNew u v) :=
  .scope_idem v (.output u v)

/-- In the $\pi$-calculus, `(new v)(new v) u!(v)` and `(new v) u!(v)` are `N`-barbed bisimilar
for every observation set `N`. -/
theorem example_pi_barbedBisim (fresh : Finset RhoName → RhoName) (N : Set RhoName)
    (u v : RhoName) : piWeakBarbedBisim fresh N (exDoubleNew u v) (exSingleNew u v) :=
  piWeakBarbedBisim_of_structCong fresh N (example_doubleNew_structCong_singleNew u v)

/-- In the full $\pi$-calculus over `RhoName`, `(new v)(new v) u!(v)` and `(new v) u!(v)` are
`N`-barbed bisimilar for every observation set `N`. -/
theorem example_piRho_barbedBisim (N : Set RhoName) (u v : RhoName) :
    piRhoWeakBarbedBisim N (exDoubleNew u v) (exSingleNew u v) :=
  piRhoWeakBarbedBisim_of_structCong N (example_doubleNew_piRhoStructCong_singleNew u v)

/-- Under the repaired translation, `(new v)(new v) u!(v)` performs **two** allocation steps
(on `p` and `p^l`) before emitting on channel `u` (`main.tex:1079-1082`). -/
theorem example_doubleNew_two_steps {n p u v : RhoName}
    (hvu : v ≠ u) (hvpl : v ≠ piNameLeft p) (hvnl : v ≠ piNameLeft n) :
    ∃ M : RhoProc,
      RhoRed (piToRhoRepaired2nd n p (exDoubleNew u v)) M ∧
      RhoRed M (.output u (.deref (piNameLeft n))) ∧
      RhoBarb {u} (.output u (.deref (piNameLeft n))) u := by
  let pl := piNameLeft p
  let nl := piNameLeft n
  let M : RhoProc := .par (.input v pl (.output u (.deref v))) (.output pl (.deref nl))
  refine ⟨M, ?_, ?_, .out (Set.mem_singleton u) (.refl u)⟩
  · simp only [exDoubleNew, piToRhoRepaired2nd]
    have hvM : v ∉ rhoFreeNames M := by
      simp [M, pl, nl, hvu, hvpl, hvnl]
    have hs : rhoSubst (.deref n) v M = M := rhoSubst_of_not_mem_freeNames _ v hvM
    have hc := RhoRed.comm (y := v) (P := M) (Q := .deref n) (.refl p)
    rwa [hs] at hc
  · have hs : rhoSubst (.deref nl) v (.output u (.deref v)) = .output u (.deref nl) := by
      simp [rhoSubst_output, rhoSubst_deref, Ne.symm hvu]
    have hc := RhoRed.comm (y := v) (P := .output u (.deref v)) (Q := .deref nl) (.refl pl)
    rwa [hs] at hc

/-- Under the repaired translation, `(new v) u!(v)` performs **one** allocation step (on `p`)
before emitting on channel `u` (`main.tex:1076-1082`). -/
theorem example_singleNew_one_step {n p u v : RhoName} (hvu : v ≠ u) :
    RhoRed (piToRhoRepaired2nd n p (exSingleNew u v)) (.output u (.deref n)) ∧
    RhoBarb {u} (.output u (.deref n)) u := by
  refine ⟨?_, .out (Set.mem_singleton u) (.refl u)⟩
  simp only [exSingleNew, piToRhoRepaired2nd]
  have hs : rhoSubst (.deref n) v (.output u (.deref v)) = .output u (.deref n) := by
    simp [rhoSubst_output, rhoSubst_deref, Ne.symm hvu]
  have hc := RhoRed.comm (y := v) (P := .output u (.deref v)) (Q := .deref n) (.refl p)
  rwa [hs] at hc

private theorem rhoStructCong_zero_of_flatQ_zero :
    ∀ {A : RhoProc}, rhoFlatQ A = 0 → RhoStructCong A .zero
  | .zero, _ => .refl _
  | .input _ _ _, h => by simp at h
  | .output _ _, h => by simp at h
  | .deref _, h => by simp at h
  | .par A₁ A₂, h => by
    simp only [rhoFlatQ_par] at h
    have hc := congrArg Multiset.card h
    simp only [Multiset.card_add, Multiset.card_zero, Nat.add_eq_zero_iff] at hc
    exact .trans (.par_congr (rhoStructCong_zero_of_flatQ_zero (Multiset.card_eq_zero.mp hc.1))
      (rhoStructCong_zero_of_flatQ_zero (Multiset.card_eq_zero.mp hc.2))) (.par_zero .zero)

private theorem rhoStructCong_input_of_flatQ_singleton {x : RhoName} {I : RhoProc} :
    ∀ {A : RhoProc}, rhoFlatQ A = {.input x (toRhoProcQ I)} → RhoStructCong A I
  | .zero, h => by simp at h
  | .output _ _, h => by
    simp only [rhoFlatQ_output] at h
    have hm := Multiset.mem_singleton.mp (by rw [← h]; exact Multiset.mem_singleton_self _)
    cases hm
  | .deref _, h => by
    simp only [rhoFlatQ_deref] at h
    have hm := Multiset.mem_singleton.mp (by rw [← h]; exact Multiset.mem_singleton_self _)
    cases hm
  | .input y a B, h => by
    simp only [rhoFlatQ_input] at h
    have hm := Multiset.mem_singleton.mp (by rw [← h]; exact Multiset.mem_singleton_self _)
    injection hm with _ hQ
    exact toRhoProcQ_exact hQ
  | .par A₁ A₂, h => by
    simp only [rhoFlatQ_par] at h
    have hc := congrArg Multiset.card h
    simp only [Multiset.card_add, Multiset.card_singleton] at hc
    by_cases h1 : (rhoFlatQ A₁).card = 0
    · have hz1 : rhoFlatQ A₁ = 0 := Multiset.card_eq_zero.mp h1
      rw [hz1, zero_add] at h
      exact .trans (.par_congr (rhoStructCong_zero_of_flatQ_zero hz1)
        (rhoStructCong_input_of_flatQ_singleton h)) (.zero_par _)
    · have hz2 : rhoFlatQ A₂ = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [hz2, add_zero] at h
      exact .trans (.par_congr (rhoStructCong_input_of_flatQ_singleton h)
        (rhoStructCong_zero_of_flatQ_zero hz2)) (.par_zero _)

private theorem rhoStructCong_output_of_flatQ_singleton {x : RhoName} {Q : RhoProc} :
    ∀ {A : RhoProc}, rhoFlatQ A = {.output x (toRhoProcQ Q)} → RhoStructCong A (.output x Q)
  | .zero, h => by simp at h
  | .input _ _ _, h => by
    simp only [rhoFlatQ_input] at h
    have hm := Multiset.mem_singleton.mp (by rw [← h]; exact Multiset.mem_singleton_self _)
    cases hm
  | .deref _, h => by
    simp only [rhoFlatQ_deref] at h
    have hm := Multiset.mem_singleton.mp (by rw [← h]; exact Multiset.mem_singleton_self _)
    cases hm
  | .output a R, h => by
    simp only [rhoFlatQ_output] at h
    have hm := Multiset.mem_singleton.mp (by rw [← h]; exact Multiset.mem_singleton_self _)
    injection hm with hax hRQ
    subst hax
    exact .output_congr (toRhoProcQ_exact hRQ)
  | .par A₁ A₂, h => by
    simp only [rhoFlatQ_par] at h
    have hc := congrArg Multiset.card h
    simp only [Multiset.card_add, Multiset.card_singleton] at hc
    by_cases h1 : (rhoFlatQ A₁).card = 0
    · have hz1 : rhoFlatQ A₁ = 0 := Multiset.card_eq_zero.mp h1
      rw [hz1, zero_add] at h
      exact .trans (.par_congr (rhoStructCong_zero_of_flatQ_zero hz1)
        (rhoStructCong_output_of_flatQ_singleton h)) (.zero_par _)
    · have hz2 : rhoFlatQ A₂ = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [hz2, add_zero] at h
      exact .trans (.par_congr (rhoStructCong_output_of_flatQ_singleton h)
        (rhoStructCong_zero_of_flatQ_zero hz2)) (.par_zero _)

private theorem rhoStructCong_par_of_flatQ_pair {x y : RhoName} {I Q : RhoProc} :
    ∀ {A : RhoProc}, rhoFlatQ A = {.input x (toRhoProcQ I), .output y (toRhoProcQ Q)} →
      RhoStructCong A (.par I (.output y Q))
  | .zero, h => by simp at h
  | .input _ _ _, h => by
    have hc := congrArg Multiset.card h; simp at hc
  | .output _ _, h => by
    have hc := congrArg Multiset.card h; simp at hc
  | .deref _, h => by
    have hc := congrArg Multiset.card h; simp at hc
  | .par A₁ A₂, h => by
    simp only [rhoFlatQ_par] at h
    have hc := congrArg Multiset.card h
    simp only [Multiset.card_add, Multiset.card_pair] at hc
    by_cases h0 : (rhoFlatQ A₁).card = 0
    · have hz1 : rhoFlatQ A₁ = 0 := Multiset.card_eq_zero.mp h0
      rw [hz1, zero_add] at h
      exact .trans (.par_congr (rhoStructCong_zero_of_flatQ_zero hz1)
        (rhoStructCong_par_of_flatQ_pair h)) (.zero_par _)
    · by_cases h2 : (rhoFlatQ A₂).card = 0
      · have hz2 : rhoFlatQ A₂ = 0 := Multiset.card_eq_zero.mp h2
        rw [hz2, add_zero] at h
        exact .trans (.par_congr (rhoStructCong_par_of_flatQ_pair h)
          (rhoStructCong_zero_of_flatQ_zero hz2)) (.par_zero _)
      · have hc1 : (rhoFlatQ A₁).card = 1 := by omega
        rcases Multiset.card_eq_one.1 hc1 with ⟨a₁, ha₁⟩
        have ha₁_mem : a₁ ∈ ({.input x (toRhoProcQ I), .output y (toRhoProcQ Q)} :
            Multiset RhoAtomQ) := by
          rw [← h, ha₁]; simp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha₁_mem
        rcases ha₁_mem with rfl | rfl
        · have ha₂ : rhoFlatQ A₂ = {.output y (toRhoProcQ Q)} := by
            rw [ha₁] at h
            have h' : ({.input x (toRhoProcQ I)} : Multiset RhoAtomQ) + rhoFlatQ A₂ =
                {.input x (toRhoProcQ I)} + {.output y (toRhoProcQ Q)} := by
              simpa only [Multiset.insert_eq_cons, Multiset.singleton_add] using h
            exact add_left_cancel h'
          exact .par_congr (rhoStructCong_input_of_flatQ_singleton ha₁)
            (rhoStructCong_output_of_flatQ_singleton ha₂)
        · have ha₂ : rhoFlatQ A₂ = {.input x (toRhoProcQ I)} := by
            rw [ha₁] at h
            have h' : ({.output y (toRhoProcQ Q)} : Multiset RhoAtomQ) + rhoFlatQ A₂ =
                {.output y (toRhoProcQ Q)} + {.input x (toRhoProcQ I)} := by
              rw [h]
              simp only [Multiset.insert_eq_cons, Multiset.singleton_add]
              exact Multiset.cons_swap _ _ 0
            exact add_left_cancel h'
          exact .trans (.par_congr (rhoStructCong_output_of_flatQ_singleton ha₁)
            (rhoStructCong_input_of_flatQ_singleton ha₂)) (.par_comm _ _)

/-- **Appendix Example 1 (`main.tex:1069-1101`)**:
When `u` is separated modulo `RhoNameEq` from the allocator channels `p` and `p^l`, and `v` is
distinct from `u`, `p^l`, and `n^l`, the repaired $\rho$-calculus translations of
`(new v)(new v) u!(v)` (2 allocation steps) and `(new v) u!(v)` (1 allocation step) are
`{u}`-barbed bisimilar. -/
theorem example_repaired_rho_barbedBisim {n p u v : RhoName}
    (hup : ¬ RhoNameEq p u) (hupl : ¬ RhoNameEq (piNameLeft p) u)
    (hvu : v ≠ u) (hvpl : v ≠ piNameLeft p) (hvnl : v ≠ piNameLeft n) :
    rhoWeakBarbedBisim {u}
      (piToRhoRepaired2nd n p (exDoubleNew u v))
      (piToRhoRepaired2nd n p (exSingleNew u v)) := by
  let pl := piNameLeft p
  let nl := piNameLeft n
  let E₂ := piToRhoRepaired2nd n p (exDoubleNew u v)
  let E₁ := piToRhoRepaired2nd n p (exSingleNew u v)
  let M : RhoProc := .par (.input v pl (.output u (.deref v))) (.output pl (.deref nl))
  let F₂ : RhoProc := .output u (.deref nl)
  let F₁ : RhoProc := .output u (.deref n)
  have hE₂M : RhoRed E₂ M := by
    simp only [E₂, exDoubleNew, piToRhoRepaired2nd]
    have hvM : v ∉ rhoFreeNames M := by simp [M, pl, nl, hvu, hvpl, hvnl]
    have hs : rhoSubst (.deref n) v M = M := rhoSubst_of_not_mem_freeNames _ v hvM
    have hc := RhoRed.comm (y := v) (P := M) (Q := .deref n) (.refl p)
    rwa [hs] at hc
  have hMF₂ : RhoRed M F₂ := by
    have hs : rhoSubst (.deref nl) v (.output u (.deref v)) = F₂ := by
      simp [F₂, rhoSubst_output, rhoSubst_deref, Ne.symm hvu]
    have hc := RhoRed.comm (y := v) (P := .output u (.deref v)) (Q := .deref nl) (.refl pl)
    rwa [hs] at hc
  have hE₁F₁ : RhoRed E₁ F₁ := (example_singleNew_one_step (n := n) (p := p) hvu).1
  let S2 (R : RhoProc) : Prop :=
    rhoFlatQ R = rhoFlatQ E₂ ∨ rhoFlatQ R = rhoFlatQ M ∨ ∃ Q, rhoFlatQ R = {.output u Q}
  let S1 (R : RhoProc) : Prop :=
    rhoFlatQ R = rhoFlatQ E₁ ∨ ∃ Q, rhoFlatQ R = {.output u Q}
  have hM_to_F₂ : rhoBarbedSystem.MultiRed M F₂ :=
    rhoBarbedSystem.multiRed_single ((rhoBarbedSystem_red ..).2 hMF₂)
  have hE₂_flat : rhoFlatQ E₂ =
      {.input p (toRhoProcQ (.input v p M)), .output p (toRhoProcQ (.deref n))} := by
    simp [E₂, exDoubleNew, piToRhoRepaired2nd, M, pl, nl]
  have hM_flat : rhoFlatQ M =
      {.input pl (toRhoProcQ (.input v pl (.output u (.deref v)))),
       .output pl (toRhoProcQ (.deref nl))} := by
    simp [M]
  have hE₁_flat : rhoFlatQ E₁ =
      {.input p (toRhoProcQ (.input v p (.output u (.deref v)))),
       .output p (toRhoProcQ (.deref n))} := by
    simp [E₁, exSingleNew, piToRhoRepaired2nd]
  have hS2_step : ∀ {A B : RhoProc}, S2 A → RhoRed A B → S2 B := by
    intro A B hA hred
    rcases rhoRed_flatQ hred with ⟨y', x₁, x₂, body, payload, rest, _, hAflat, hBflat⟩
    rcases hA with h2 | hM | ⟨Q₀, hF⟩
    · -- `rhoFlatQ A = rhoFlatQ E₂` → `rhoFlatQ B = rhoFlatQ M`
      rw [h2, hE₂_flat] at hAflat
      have hinp : RhoAtomQ.input x₁ (toRhoProcQ (.input y' x₁ body)) ∈
          ({.input p (toRhoProcQ (.input v p M)), .output p (toRhoProcQ (.deref n))} :
            Multiset RhoAtomQ) := by rw [hAflat]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        RhoAtomQ.input.injEq] at hinp
      rcases hinp with ⟨hx₁, hQ⟩ | h_o
      · rw [hx₁] at hAflat hQ
        have hout : RhoAtomQ.output x₂ (toRhoProcQ payload) ∈
            ({.input p (toRhoProcQ (.input v p M)), .output p (toRhoProcQ (.deref n))} :
              Multiset RhoAtomQ) := by rw [hAflat]; simp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
          RhoAtomQ.output.injEq] at hout
        rcases hout with h_i | ⟨hx₂, hpay⟩
        · cases h_i
        · rw [hx₂] at hAflat
          have hrest : rest = 0 := by
            rw [hQ, hpay] at hAflat
            have h' : ({.input p (toRhoProcQ (.input v p M)),
                .output p (toRhoProcQ (.deref n))} : Multiset RhoAtomQ) + 0 =
                {.input p (toRhoProcQ (.input v p M)), .output p (toRhoProcQ (.deref n))} + rest :=
              by simpa using hAflat
            exact (add_left_cancel h').symm
          have hvM : v ∉ rhoFreeNames M := by simp [M, pl, nl, hvu, hvpl, hvnl]
          have hsub := rhoStructCong_input_const_subst (payload := payload) hvM
            (.symm (toRhoProcQ_exact hQ))
          right; left
          rw [hBflat, hsub, hrest, add_zero]
      · cases h_o
    · -- `rhoFlatQ A = rhoFlatQ M` → `∃ Q, rhoFlatQ B = {.output u Q}`
      rw [hM, hM_flat] at hAflat
      have hinp : RhoAtomQ.input x₁ (toRhoProcQ (.input y' x₁ body)) ∈
          ({.input pl (toRhoProcQ (.input v pl (.output u (.deref v)))),
            .output pl (toRhoProcQ (.deref nl))} : Multiset RhoAtomQ) := by rw [hAflat]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        RhoAtomQ.input.injEq] at hinp
      rcases hinp with ⟨rfl, hQ⟩ | h_o
      · have hout : RhoAtomQ.output x₂ (toRhoProcQ payload) ∈
            ({.input pl (toRhoProcQ (.input v pl (.output u (.deref v)))),
              .output pl (toRhoProcQ (.deref nl))} : Multiset RhoAtomQ) := by rw [hAflat]; simp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
          RhoAtomQ.output.injEq] at hout
        rcases hout with h_i | ⟨rfl, hpay⟩
        · cases h_i
        · have hrest : rest = 0 := by
            rw [hQ, hpay] at hAflat
            have h' : ({.input pl (toRhoProcQ (.input v pl (.output u (.deref v)))),
                .output pl (toRhoProcQ (.deref nl))} : Multiset RhoAtomQ) + 0 =
                {.input pl (toRhoProcQ (.input v pl (.output u (.deref v)))),
                 .output pl (toRhoProcQ (.deref nl))} + rest := by simpa using hAflat
            exact (add_left_cancel h').symm
          rcases rhoStructCong_input_output_chan_subst (payload := payload) (Ne.symm hvu)
            (.symm (toRhoProcQ_exact hQ)) with ⟨Q', hQ'⟩
          right; right
          exact ⟨Q', by rw [hBflat, hQ', hrest, add_zero]⟩
      · cases h_o
    · -- Terminal state
      exfalso
      have hinp : RhoAtomQ.input x₁ (toRhoProcQ (.input y' x₁ body)) ∈
          ({.output u Q₀} : Multiset RhoAtomQ) := by rw [← hF, hAflat]; simp
      rw [Multiset.mem_singleton] at hinp; cases hinp
  have hS1_step : ∀ {A B : RhoProc}, S1 A → RhoRed A B → S1 B := by
    intro A B hA hred
    rcases rhoRed_flatQ hred with ⟨y', x₁, x₂, body, payload, rest, _, hAflat, hBflat⟩
    rcases hA with h1 | ⟨Q₀, hF⟩
    · rw [h1, hE₁_flat] at hAflat
      have hinp : RhoAtomQ.input x₁ (toRhoProcQ (.input y' x₁ body)) ∈
          ({.input p (toRhoProcQ (.input v p (.output u (.deref v)))),
            .output p (toRhoProcQ (.deref n))} : Multiset RhoAtomQ) := by rw [hAflat]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        RhoAtomQ.input.injEq] at hinp
      rcases hinp with ⟨hx₁, hQ⟩ | h_o
      · rw [hx₁] at hAflat hQ
        have hout : RhoAtomQ.output x₂ (toRhoProcQ payload) ∈
            ({.input p (toRhoProcQ (.input v p (.output u (.deref v)))),
              .output p (toRhoProcQ (.deref n))} : Multiset RhoAtomQ) := by rw [hAflat]; simp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
          RhoAtomQ.output.injEq] at hout
        rcases hout with h_i | ⟨hx₂, hpay⟩
        · cases h_i
        · rw [hx₂] at hAflat
          have hrest : rest = 0 := by
            rw [hQ, hpay] at hAflat
            have h' : ({.input p (toRhoProcQ (.input v p (.output u (.deref v)))),
                .output p (toRhoProcQ (.deref n))} : Multiset RhoAtomQ) + 0 =
                {.input p (toRhoProcQ (.input v p (.output u (.deref v)))),
                 .output p (toRhoProcQ (.deref n))} + rest := by simpa using hAflat
            exact (add_left_cancel h').symm
          rcases rhoStructCong_input_output_chan_subst (payload := payload) (Ne.symm hvu)
            (.symm (toRhoProcQ_exact hQ)) with ⟨Q', hQ'⟩
          right
          exact ⟨Q', by rw [hBflat, hQ', hrest, add_zero]⟩
      · cases h_o
    · exfalso
      have hinp : RhoAtomQ.input x₁ (toRhoProcQ (.input y' x₁ body)) ∈
          ({.output u Q₀} : Multiset RhoAtomQ) := by rw [← hF, hAflat]; simp
      rw [Multiset.mem_singleton] at hinp; cases hinp
  have hS2_barb_only : ∀ {R : RhoProc} {ch : RhoName},
      S2 R → RhoBarb {u} R ch → ch = u := by
    intro R ch hR hb
    rcases rhoBarb_flatQ hb with ⟨⟨Q', hQ'⟩, ⟨y₀, hy₀, hxy⟩⟩
    rw [Set.mem_singleton_iff] at hy₀
    rw [hy₀] at hxy
    rcases hR with h2 | hM | ⟨Q₀, hF⟩
    · rw [h2, hE₂_flat] at hQ'
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        RhoAtomQ.output.injEq] at hQ'
      rcases hQ' with h_i | ⟨rfl, _⟩
      · cases h_i
      · exact (hup hxy).elim
    · rw [hM, hM_flat] at hQ'
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        RhoAtomQ.output.injEq] at hQ'
      rcases hQ' with h_i | ⟨rfl, _⟩
      · cases h_i
      · exact (hupl hxy).elim
    · rw [hF, Multiset.mem_singleton] at hQ'
      injection hQ'
  have hS1_barb_only : ∀ {R : RhoProc} {ch : RhoName}, S1 R → RhoBarb {u} R ch → ch = u := by
    intro R ch hR hb
    rcases rhoBarb_flatQ hb with ⟨⟨Q', hQ'⟩, ⟨y₀, hy₀, hxy⟩⟩
    rw [Set.mem_singleton_iff] at hy₀
    rw [hy₀] at hxy
    rcases hR with h1 | ⟨Q₀, hF⟩
    · rw [h1, hE₁_flat] at hQ'
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        RhoAtomQ.output.injEq] at hQ'
      rcases hQ' with h_i | ⟨rfl, _⟩
      · cases h_i
      · exact (hup hxy).elim
    · rw [hF, Multiset.mem_singleton] at hQ'
      injection hQ'
  have hS2_weak_u : ∀ {R : RhoProc}, S2 R → rhoBarbedSystem.WeakBarb {u} R u := by
    intro R hR
    rcases hR with h2 | hM | ⟨Q₀, hF⟩
    · have hcong : RhoStructCong R E₂ := rhoStructCong_par_of_flatQ_pair (h2.trans hE₂_flat)
      have hmulti : rhoBarbedSystem.MultiRed R F₂ := by
        have hstep1 : RhoRed R M := .equiv hcong hE₂M (.refl _)
        exact rhoBarbedSystem.multiRed_trans
          (rhoBarbedSystem.multiRed_single ((rhoBarbedSystem_red ..).2 hstep1)) hM_to_F₂
      exact rhoBarbedSystem.weakBarb_of_multiRed hmulti
        (rhoBarbedSystem.weakBarb_of_barb
          ((rhoBarbedSystem_barb ..).2 (.out (Set.mem_singleton u) (.refl u))))
    · have hcong : RhoStructCong R M := rhoStructCong_par_of_flatQ_pair (hM.trans hM_flat)
      have hstep : RhoRed R F₂ := .equiv hcong hMF₂ (.refl _)
      exact rhoBarbedSystem.weakBarb_of_multiRed
        (rhoBarbedSystem.multiRed_single ((rhoBarbedSystem_red ..).2 hstep))
        (rhoBarbedSystem.weakBarb_of_barb
          ((rhoBarbedSystem_barb ..).2 (.out (Set.mem_singleton u) (.refl u))))
    · rcases toRhoProcQ_exists_rep Q₀ with ⟨Q_rep, rfl⟩
      have hcong : RhoStructCong R (.output u Q_rep) := rhoStructCong_output_of_flatQ_singleton hF
      exact rhoBarbedSystem.weakBarb_of_barb
        ((rhoBarbedSystem_barb ..).2 (.equiv hcong (.out (Set.mem_singleton u) (.refl u))))
  have hS1_weak_u : ∀ {R : RhoProc}, S1 R → rhoBarbedSystem.WeakBarb {u} R u := by
    intro R hR
    rcases hR with h1 | ⟨Q₀, hF⟩
    · have hcong : RhoStructCong R E₁ := rhoStructCong_par_of_flatQ_pair (h1.trans hE₁_flat)
      have hstep : RhoRed R F₁ := .equiv hcong hE₁F₁ (.refl _)
      exact rhoBarbedSystem.weakBarb_of_multiRed
        (rhoBarbedSystem.multiRed_single ((rhoBarbedSystem_red ..).2 hstep))
        (rhoBarbedSystem.weakBarb_of_barb
          ((rhoBarbedSystem_barb ..).2 (.out (Set.mem_singleton u) (.refl u))))
    · rcases toRhoProcQ_exists_rep Q₀ with ⟨Q_rep, rfl⟩
      have hcong : RhoStructCong R (.output u Q_rep) := rhoStructCong_output_of_flatQ_singleton hF
      exact rhoBarbedSystem.weakBarb_of_barb
        ((rhoBarbedSystem_barb ..).2 (.equiv hcong (.out (Set.mem_singleton u) (.refl u))))
  -- Every pair `(A, B)` with `(S2 A ∧ S1 B) ∨ (S1 A ∧ S2 B)` forms a `{u}`-barbed bisimulation!
  let Rel (A B : RhoProc) : Prop := (S2 A ∧ S1 B) ∨ (S1 A ∧ S2 B)
  rw [rhoWeakBarbedBisim_iff]
  refine rhoBarbedSystem.barbedBisimilar_of_rel (R := Rel) ⟨?_, ?_, ?_⟩
    (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩)
  · intro A B hAB
    rcases hAB with ⟨h2, h1⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
  · intro A B A' hAB hstep
    rw [rhoBarbedSystem_red] at hstep
    rcases hAB with ⟨h2, h1⟩ | ⟨h1, h2⟩
    · exact ⟨B, rhoBarbedSystem.multiRed_refl B, Or.inl ⟨hS2_step h2 hstep, h1⟩⟩
    · exact ⟨B, rhoBarbedSystem.multiRed_refl B, Or.inr ⟨hS1_step h1 hstep, h2⟩⟩
  · intro A B ch hAB hbarb
    rw [rhoBarbedSystem_barb] at hbarb
    rcases hAB with ⟨h2, h1⟩ | ⟨h1, h2⟩
    · have hEq := hS2_barb_only h2 hbarb
      subst hEq
      exact hS1_weak_u h1
    · have hEq := hS1_barb_only h1 hbarb
      subst hEq
      exact hS2_weak_u h2

end Papers.arxiv_1703_07054
