module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Esparza, Vincent Fischer, "Runtime
   Verification for LTL in Stochastic Systems", arXiv:2508.07963,
   https://arxiv.org/abs/2508.07963. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07963.MaxLikelihood
import Mathlib.Tactic.NormNum

/-!
# Qualitative Verdict and Zero-One Law (Theorem 3)

This module formalizes Section 3.2 of Esparza and Fischer, *Runtime Verification for LTL in
Stochastic Systems* (`arXiv:2508.07963`):

- The conditional satisfaction probability `condSatProb M φ interp π := Pr_M(L(φ) | Cone(π))`
  (`Definition 5`).
- **Theorem 3 (`thm_vermax`)**: For every closed valid product trace `π`, `condSatProb M_π φ π`
  is either `0` or `1` (`1` iff the unique BSCC of `G_π` is good), and equals `condSatProb M φ π`
  for every Markov chain `M` with maximum likelihood of generating `π`.
- The monitor verdict `verdict` (`Definition 6`: `tt`, `ff`, `inconclusive`), together with the
  finiteness of `inconclusive` verdicts along every run of a finite-state Markov chain
  (`main.tex:778`).

## Main definitions

- `Papers.arxiv_2508_07963.satEvent`, `Papers.arxiv_2508_07963.condSatProb`
- `Papers.arxiv_2508_07963.Verdict`, `Papers.arxiv_2508_07963.verdict`

## Main results

- `Papers.arxiv_2508_07963.condSatProb_eq_ite_of_unique_bscc`
- `Papers.arxiv_2508_07963.thm_vermax_induced`, `thm_vermax_eq_of_max_likelihood`, `thm_vermax`
- `Papers.arxiv_2508_07963.eventually_verdict_ne_inconclusive`

## References

- J. Esparza, V. Fischer, *Runtime Verification for LTL in Stochastic Systems*,
  `arXiv:2508.07963`, Section 3.2, Theorem 3.
-/

public section

open Filter MeasureTheory

namespace Papers.arxiv_2508_07963

section CondSatProb

variable {Q AP S : Type*}

/-- The event of infinite product runs `ρ : ℕ → Q × S` whose state projection satisfies `φ`. -/
def satEvent (φ : LTLFormula AP) (interp : AP → Set S) : Set (ℕ → Q × S) :=
  { ρ | φ.Sat interp (fun k => (ρ k).2) }

/-- Conditional satisfaction probability `Pr_M(L(φ) | Cone(π))` (`main.tex:716`). -/
noncomputable def condSatProb (M : FinMarkovChain (Q × S)) (φ : LTLFormula AP)
    (interp : AP → Set S) (π : FinTrace (Q × S)) : ℝ :=
  M.condProb (satEvent φ interp) π

/-- When `A` recognizes `φ.language interp`, `satEvent φ interp` coincides with DRA acceptance. -/
theorem satEvent_eq_acceptsTrace {A : DRA Q (Set AP)} {φ : LTLFormula AP}
    {interp : AP → Set S} (hlang : A.traceLanguage interp = φ.language interp) :
    (satEvent (Q := Q) φ interp) = {ρ : ℕ → Q × S | A.AcceptsTrace interp (fun k => (ρ k).2)} := by
  ext ρ
  have hmem := Set.ext_iff.mp hlang (fun k => (ρ k).2)
  simpa [satEvent] using hmem.symm

/-- Measurability of `satEvent φ interp` whenever `φ` is recognized by a finite-state DRA `A`. -/
theorem measurableSet_satEvent [Finite Q] {A : DRA Q (Set AP)} {φ : LTLFormula AP}
    {interp : AP → Set S} (hlang : A.traceLanguage interp = φ.language interp) :
    MeasurableSet[pathMeasurableSpace (Q × S)] (satEvent (Q := Q) φ interp) := by
  rw [satEvent_eq_acceptsTrace hlang]
  exact A.measurableSet_acceptsTrace interp

/-- On `π.cone` for a valid product trace `π`, `satEvent φ interp` depends only on the shifted
suffix via `A.withStart π.last.1`. -/
theorem mem_satEvent_iff_shift_of_mem_cone {A : DRA Q (Set AP)} {φ : LTLFormula AP}
    {interp : AP → Set S} (hlang : A.traceLanguage interp = φ.language interp)
    {π : FinTrace (Q × S)} (hprod : A.IsProductTrace interp π)
    {ρ : ℕ → Q × S} (hρ : ρ ∈ π.cone) :
    ρ ∈ satEvent φ interp ↔
      (A.withStart π.last.1).AcceptsTrace interp (fun k => (ρ (π.len + k)).2) := by
  rw [satEvent_eq_acceptsTrace hlang]
  change A.AcceptsTrace interp (fun k => (ρ k).2) ↔ _
  rw [DRA.acceptsTrace_iff, DRA.acceptsTrace_iff,
    A.accepts_drop_iff (LTLFormula.traceWord interp (fun k => (ρ k).2)) π.len,
    A.run_eq_last_of_mem_cone hprod hρ, LTLFormula.traceWord_drop]
  have hshift : (fun i => (ρ (i + π.len)).2) = (fun k => (ρ (π.len + k)).2) := by
    funext k; rw [Nat.add_comm]
  rw [hshift]

/-- Expressing `condSatProb` as a future acceptance probability from `π.last` when
`L(M | π) > 0`. -/
theorem condSatProb_eq_pathMeasureFrom [Finite Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {M : FinMarkovChain (Q × S)} {π : FinTrace (Q × S)}
    (hprod : A.IsProductTrace interp π) (hpos : 0 < M.likelihood π) :
    condSatProb M φ interp π =
      (M.pathMeasureFrom π.last
        ((M.states_subset_of_likelihood_pos hpos).1 π.last_mem_states)
        {ρ' | (A.withStart π.last.1).AcceptsTrace interp (fun k => (ρ' k).2)}).toReal :=
  M.condProb_eq_pathMeasureFrom π
    (measurableSet_satEvent hlang)
    ((A.withStart π.last.1).measurableSet_acceptsTrace interp)
    (fun _ hρ => mem_satEvent_iff_shift_of_mem_cone hlang hprod hρ)
    hpos

/-- If `M` is product-compatible, `L(M | π) > 0`, and `B` is the unique BSCC of `M` reachable
from `π.last`, then `condSatProb M φ interp π` is `1` if `B` is good and `0` otherwise. -/
theorem condSatProb_eq_ite_of_unique_bscc [Finite Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {M : FinMarkovChain (Q × S)} (hcompat : A.IsProductCompatible interp M)
    {π : FinTrace (Q × S)} (hprod : A.IsProductTrace interp π) (hpos : 0 < M.likelihood π)
    {B : Set (Q × S)} [Decidable (A.IsGoodSCC B)]
    (huniq : ∀ B', M.IsBSCC B' → (∃ r ∈ B', DigraphReaches M.supportDigraph π.last r) → B' = B) :
    condSatProb M φ interp π = if A.IsGoodSCC B then 1 else 0 := by
  rw [condSatProb_eq_pathMeasureFrom hlang hprod hpos]
  rw [A.pathMeasureFrom_acceptsTrace_eq_ite hcompat _ huniq]
  split_ifs <;> simp

/-- If `M` is product-compatible, `L(M | π) > 0`, and `π.uniqueBSCC` is also a BSCC of `M`,
then `condSatProb M φ interp π` equals `1` if `π.uniqueBSCC` is good and `0` otherwise. -/
theorem condSatProb_eq_ite_of_bscc [Finite Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {M : FinMarkovChain (Q × S)} (hcompat : A.IsProductCompatible interp M)
    {π : FinTrace (Q × S)} (hprod : A.IsProductTrace interp π) (hpos : 0 < M.likelihood π)
    (hB : M.IsBSCC π.uniqueBSCC) [Decidable (A.IsGoodSCC π.uniqueBSCC)] :
    condSatProb M φ interp π = if A.IsGoodSCC π.uniqueBSCC then 1 else 0 := by
  refine condSatProb_eq_ite_of_unique_bscc hlang hcompat hprod hpos fun B' hB' hreach => ?_
  obtain ⟨r, hrB', hr⟩ := hreach
  have hB1 := (FinMarkovChain.isBSCC_iff M _).mp hB |>.1
  have hB'1 := (FinMarkovChain.isBSCC_iff M _).mp hB' |>.1
  have hB'scc := (digraphIsBSCC_iff.mp hB'1).1
  exact (digraphIsBSCC_eq_of_sccLE hB1 hB'scc
    (digraphSccLE_iff.mpr ⟨π.last, π.last_mem_uniqueBSCC, r, hrB', hr⟩)).symm

/-- **Theorem 3, Part 1 (`thm:vermax`)**: For every closed valid product trace `π`,
`condSatProb M_π φ π` equals `1` if `π.uniqueBSCC` is good and `0` otherwise. -/
theorem thm_vermax_induced [Finite Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {π : FinTrace (Q × S)} (hclosed : π.IsClosed) (hprod : A.IsProductTrace interp π)
    [Decidable (A.IsGoodSCC π.uniqueBSCC)] :
    condSatProb (inducedChain π hclosed) φ interp π =
      if A.IsGoodSCC π.uniqueBSCC then 1 else 0 := by
  have hB : (inducedChain π hclosed).IsBSCC π.uniqueBSCC := by
    rw [FinMarkovChain.isBSCC_iff]
    refine ⟨?_, ?_⟩
    · rw [inducedChain_supportDigraph]
      exact π.lem_onebscc_unique.1.isBSCC
    · rw [inducedChain_states]
      intro r hr
      exact π.mem_states_of_mem_uniqueBSCC hr
  exact condSatProb_eq_ite_of_bscc hlang (inducedChain_isProductCompatible hclosed hprod) hprod
    (inducedChain_likelihood_pos π hclosed) hB

/-- **Theorem 3, Part 2 (`thm:vermax`)**: Every finite-state Markov chain `M` with maximum
likelihood of generating a closed valid product trace `π` has the same conditional satisfaction
probability `condSatProb M φ π = condSatProb M_π φ π`. -/
theorem thm_vermax_eq_of_max_likelihood [Finite Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {π : FinTrace (Q × S)} (hclosed : π.IsClosed) (hprod : A.IsProductTrace interp π)
    {M : FinMarkovChain (Q × S)}
    (hmax : ∀ M' : FinMarkovChain (Q × S), M'.likelihood π ≤ M.likelihood π) :
    condSatProb (inducedChain π hclosed) φ interp π = condSatProb M φ interp π := by
  obtain ⟨hinit, hrest⟩ := (thm_mlk π hclosed M).mp hmax
  have hpos_ind := inducedChain_likelihood_pos π hclosed
  have hpos_M : 0 < M.likelihood π := lt_of_lt_of_le hpos_ind (hmax (inducedChain π hclosed))
  rw [condSatProb_eq_pathMeasureFrom hlang hprod hpos_ind,
    condSatProb_eq_pathMeasureFrom hlang hprod hpos_M]
  have hreach_last : DigraphReaches M.supportDigraph π.first π.last := by
    have hmem : π.last ∈ (M.restrictReachable π.first hinit).states := by
      rw [hrest, inducedChain_states]; exact π.last_mem_states
    exact (M.mem_restrictReachable_states_iff hinit).mp hmem
  have hmeas_eq := M.pathMeasureFrom_restrictReachable_eq hinit hreach_last
  have hrest_meas : ∀ (M₁ M₂ : FinMarkovChain (Q × S)) (hM : M₁ = M₂)
      (hs₁ : π.last ∈ M₁.states) (hs₂ : π.last ∈ M₂.states),
      M₁.pathMeasureFrom π.last hs₁ = M₂.pathMeasureFrom π.last hs₂ := by
    rintro M₁ _ rfl _ _; rfl
  congr 1
  symm
  rw [hmeas_eq, hrest_meas _ _ hrest]

/-- **Theorem 3 (`thm:vermax`, `main.tex:741-752`)**: For every finite closed valid product trace
`π`, `condSatProb M_π φ π` is either `0` or `1`, and equals `condSatProb M φ π` for every
finite-state Markov chain `M` with maximum likelihood of generating `π`. -/
theorem thm_vermax [Finite Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {π : FinTrace (Q × S)} (hclosed : π.IsClosed) (hprod : A.IsProductTrace interp π) :
    (condSatProb (inducedChain π hclosed) φ interp π = 0 ∨
      condSatProb (inducedChain π hclosed) φ interp π = 1) ∧
    (∀ M : FinMarkovChain (Q × S),
      (∀ M' : FinMarkovChain (Q × S), M'.likelihood π ≤ M.likelihood π) →
        condSatProb (inducedChain π hclosed) φ interp π = condSatProb M φ interp π) := by
  classical
  refine ⟨?_, fun M hmax => thm_vermax_eq_of_max_likelihood hlang hclosed hprod hmax⟩
  rw [thm_vermax_induced hlang hclosed hprod]
  split_ifs <;> simp

end CondSatProb

/-! ### Monitor Verdicts (Definition `def:verdict`) -/

/-- The three-valued verdict emitted by the monitor (`Definition 6`, `main.tex:763`). -/
inductive Verdict : Type
  | tt
  | ff
  | inconclusive
  deriving DecidableEq, Repr

section MonitorVerdict

variable {Q AP S : Type*}

/-- A state cannot be both universal and empty when the state universe `S` is nonempty. -/
theorem not_isUniversalState_and_isEmptyState [Nonempty S]
    (A : DRA Q (Set AP)) (interp : AP → Set S) (q : Q) :
    ¬ (A.IsUniversalState interp q ∧ A.IsEmptyState interp q) := by
  rintro ⟨huniv, hempty⟩
  obtain ⟨s₀⟩ := ‹Nonempty S›
  exact A.not_acceptsTrace_of_isEmptyState hempty (fun _ : ℕ => s₀)
    (A.acceptsTrace_of_isUniversalState huniv (fun _ : ℕ => s₀))

/-- The monitor's qualitative verdict `ν(π) ∈ {tt, ff, inconclusive}` (`Definition 6`,
`main.tex:761-776`). -/
noncomputable def verdict (A : DRA Q (Set AP)) (φ : LTLFormula AP)
    (interp : AP → Set S) (π : FinTrace (Q × S)) : Verdict := by
  classical
  exact
    if A.IsUniversalState interp π.last.1 then .tt
    else if A.IsEmptyState interp π.last.1 then .ff
    else if hclosed : π.IsClosed then
      if condSatProb (inducedChain π hclosed) φ interp π = 1 then .tt else .ff
    else .inconclusive

/-- Verdict is `tt` when `π` ends in a universal DRA state. -/
theorem verdict_eq_tt_of_universal (A : DRA Q (Set AP)) (φ : LTLFormula AP)
    (interp : AP → Set S) {π : FinTrace (Q × S)}
    (huniv : A.IsUniversalState interp π.last.1) :
    verdict A φ interp π = .tt := by
  classical
  simp [verdict, huniv]

/-- Verdict is `ff` when `π` ends in an empty DRA state. -/
theorem verdict_eq_ff_of_empty (A : DRA Q (Set AP)) (φ : LTLFormula AP)
    (interp : AP → Set S) {π : FinTrace (Q × S)}
    (hempty : A.IsEmptyState interp π.last.1) :
    verdict A φ interp π = .ff := by
  classical
  have _ : Nonempty S := ⟨π.last.2⟩
  have hnu : ¬ A.IsUniversalState interp π.last.1 :=
    fun hu => not_isUniversalState_and_isEmptyState A interp π.last.1 ⟨hu, hempty⟩
  simp [verdict, hnu, hempty]

/-- Verdict is `inconclusive` when `π` is open and ends in a neither universal nor empty state. -/
theorem verdict_eq_inconclusive_of_open (A : DRA Q (Set AP)) (φ : LTLFormula AP)
    (interp : AP → Set S) {π : FinTrace (Q × S)}
    (hnu : ¬ A.IsUniversalState interp π.last.1)
    (hne : ¬ A.IsEmptyState interp π.last.1)
    (hopen : π.IsOpen) :
    verdict A φ interp π = .inconclusive := by
  classical
  have hnc : ¬ π.IsClosed := FinTrace.isOpen_iff.mp hopen
  simp [verdict, hnu, hne, hnc]

/-- For a closed valid product trace ending in a neither universal nor empty state, `verdict` is
`tt` iff the unique BSCC of `G_π` is good, and `ff` otherwise. -/
theorem verdict_closed_eq_ite [Finite Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {π : FinTrace (Q × S)} (hclosed : π.IsClosed) (hprod : A.IsProductTrace interp π)
    (hnu : ¬ A.IsUniversalState interp π.last.1)
    (hne : ¬ A.IsEmptyState interp π.last.1)
    [Decidable (A.IsGoodSCC π.uniqueBSCC)] :
    verdict A φ interp π = if A.IsGoodSCC π.uniqueBSCC then .tt else .ff := by
  classical
  simp only [verdict, hnu, hne, hclosed, ↓reduceIte, ↓reduceDIte]
  rw [thm_vermax_induced hlang hclosed hprod]
  by_cases hgood : A.IsGoodSCC π.uniqueBSCC <;> simp [hgood]

/-- For every closed trace, the verdict is never `inconclusive`. -/
theorem verdict_ne_inconclusive_of_closed (A : DRA Q (Set AP)) (φ : LTLFormula AP)
    (interp : AP → Set S) {π : FinTrace (Q × S)} (hclosed : π.IsClosed) :
    verdict A φ interp π ≠ .inconclusive := by
  classical
  simp only [verdict]
  split_ifs <;> simp

/-- Along any infinite run staying inside a finite state set `F`, only finitely many prefixes
receive the verdict `inconclusive` (`main.tex:778`). -/
theorem eventually_verdict_ne_inconclusive (A : DRA Q (Set AP)) (φ : LTLFormula AP)
    (interp : AP → Set S) {ρ : ℕ → Q × S} {F : Finset (Q × S)} (hF : ∀ k, ρ k ∈ F) :
    ∀ᶠ n in atTop, verdict A φ interp (FinTrace.prefixOf ρ n) ≠ .inconclusive := by
  filter_upwards [FinTrace.eventually_isClosed_prefixOf hF] with n hclosed
  exact verdict_ne_inconclusive_of_closed A φ interp hclosed

end MonitorVerdict

end Papers.arxiv_2508_07963
