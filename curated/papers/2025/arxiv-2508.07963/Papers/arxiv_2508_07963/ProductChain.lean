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

public import Papers.arxiv_2508_07963.LTL
public import Papers.arxiv_2508_07963.MarkovChain
import Mathlib.Tactic.NormNum

/-!
# Product Markov Chains `A ⊗ M`, Good/Bad BSCCs, and DRA Acceptance Events

This module formalizes the product Markov chain construction `A ⊗ M` and the good/bad BSCC
acceptance characterization from Section 2 of Esparza and Fischer, *Runtime Verification for LTL
in Stochastic Systems* (`arXiv:2508.07963`).

## Main definitions

- `Papers.arxiv_2508_07963.FinMarkovChain.product`
- `Papers.arxiv_2508_07963.DRA.IsProductTrace`, `DRA.IsProductCompatible`, `DRA.IsGoodSCC`

## Main results

- `Papers.arxiv_2508_07963.FinMarkovChain.product_hasMinProb_iff`
- `Papers.arxiv_2508_07963.DRA.measurableSet_acceptsTrace`
- `Papers.arxiv_2508_07963.DRA.pathMeasureFrom_acceptsTrace_eq_ite`

## References

- J. Esparza, V. Fischer, *Runtime Verification for LTL in Stochastic Systems*,
  `arXiv:2508.07963`, Section 2.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2508_07963

namespace FinMarkovChain

variable {S : Type*}

/-- The product Markov chain `A ⊗ M` of a DRA `A` and a Markov chain `M` (Section 2). -/
noncomputable def product {Q AP : Type*} [Fintype Q]
    (A : DRA Q (Set AP)) (interp : AP → Set S) (M : FinMarkovChain S) :
    FinMarkovChain (Q × S) := by
  classical
  refine
    { states := Finset.univ ×ˢ M.states
      trans := fun p p' =>
        if p'.1 = A.tr p.1 (LTLFormula.labelOf interp p.2) then M.trans p.2 p'.2 else 0
      init := fun p => if p.1 = A.start then M.init p.2 else 0
      trans_nonneg := fun p p' => by
        split_ifs
        · exact M.trans_nonneg _ _
        · exact le_refl 0
      trans_eq_zero_of_not_mem := fun p p' h => by
        split_ifs with hq
        · rcases h with hp | hp'
          · apply M.trans_eq_zero_of_not_mem; left
            intro hs; exact hp (Finset.mem_product.mpr ⟨Finset.mem_univ _, hs⟩)
          · apply M.trans_eq_zero_of_not_mem; right
            intro hs; exact hp' (Finset.mem_product.mpr ⟨Finset.mem_univ _, hs⟩)
        · rfl
      trans_sum_eq_one := fun p hp => by
        have hs : p.2 ∈ M.states := (Finset.mem_product.mp hp).2
        rw [Finset.sum_product]
        have h1 : ∀ q' ∈ (Finset.univ : Finset Q),
            (∑ s' ∈ M.states,
              if q' = A.tr p.1 (LTLFormula.labelOf interp p.2) then M.trans p.2 s' else 0) =
              if q' = A.tr p.1 (LTLFormula.labelOf interp p.2) then 1 else 0 := by
          intro q' _
          split_ifs
          · exact M.trans_sum_eq_one p.2 hs
          · simp
        rw [Finset.sum_congr rfl h1]
        simp
      init_nonneg := fun p => by
        split_ifs
        · exact M.init_nonneg _
        · exact le_refl 0
      init_eq_zero_of_not_mem := fun p hp => by
        split_ifs
        · apply M.init_eq_zero_of_not_mem
          intro hs; exact hp (Finset.mem_product.mpr ⟨Finset.mem_univ _, hs⟩)
        · rfl
      init_sum_eq_one := by
        rw [Finset.sum_product]
        have h1 : ∀ q ∈ (Finset.univ : Finset Q),
            (∑ s ∈ M.states, if q = A.start then M.init s else 0) =
              if q = A.start then 1 else 0 := by
          intro q _
          split_ifs
          · exact M.init_sum_eq_one
          · simp
        rw [Finset.sum_congr rfl h1]
        simp }

/-- Transition probabilities of `M.product A interp` (with `[DecidableEq Q]`). -/
theorem product_trans {Q AP : Type*} [Fintype Q] [DecidableEq Q]
    (A : DRA Q (Set AP)) (interp : AP → Set S) (M : FinMarkovChain S)
    (p p' : Q × S) :
    (M.product A interp).trans p p' =
      if p'.1 = A.tr p.1 (LTLFormula.labelOf interp p.2) then M.trans p.2 p'.2 else 0 := by
  classical
  simp only [product]
  split_ifs <;> rfl

/-- Transition probability of `M.product A interp` along a DRA-consistent step. -/
theorem product_trans_eq {Q AP : Type*} [Fintype Q]
    (A : DRA Q (Set AP)) (interp : AP → Set S) (M : FinMarkovChain S)
    {p p' : Q × S} (h : p'.1 = A.tr p.1 (LTLFormula.labelOf interp p.2)) :
    (M.product A interp).trans p p' = M.trans p.2 p'.2 := by
  classical
  simp [product_trans, h]

/-- Transition probability of `M.product A interp` vanishes on a DRA-inconsistent step. -/
theorem product_trans_ne {Q AP : Type*} [Fintype Q]
    (A : DRA Q (Set AP)) (interp : AP → Set S) (M : FinMarkovChain S)
    {p p' : Q × S} (h : p'.1 ≠ A.tr p.1 (LTLFormula.labelOf interp p.2)) :
    (M.product A interp).trans p p' = 0 := by
  classical
  simp [product_trans, h]

/-- Initial distribution of `M.product A interp` (with `[DecidableEq Q]`). -/
theorem product_init {Q AP : Type*} [Fintype Q] [DecidableEq Q]
    (A : DRA Q (Set AP)) (interp : AP → Set S) (M : FinMarkovChain S) (p : Q × S) :
    (M.product A interp).init p = if p.1 = A.start then M.init p.2 else 0 := by
  classical
  simp only [product]
  split_ifs <;> rfl

/-- Initial probability of `M.product A interp` at `A.start`. -/
theorem product_init_eq {Q AP : Type*} [Fintype Q]
    (A : DRA Q (Set AP)) (interp : AP → Set S) (M : FinMarkovChain S)
    {p : Q × S} (h : p.1 = A.start) :
    (M.product A interp).init p = M.init p.2 := by
  classical
  simp [product_init, h]

/-- Initial probability of `M.product A interp` vanishes away from `A.start`. -/
theorem product_init_ne {Q AP : Type*} [Fintype Q]
    (A : DRA Q (Set AP)) (interp : AP → Set S) (M : FinMarkovChain S)
    {p : Q × S} (h : p.1 ≠ A.start) :
    (M.product A interp).init p = 0 := by
  classical
  simp [product_init, h]

/-- States of `M.product A interp`. -/
theorem product_states {Q AP : Type*} [Fintype Q]
    (A : DRA Q (Set AP)) (interp : AP → Set S) (M : FinMarkovChain S) :
    (M.product A interp).states = Finset.univ ×ˢ M.states := by
  classical
  rfl

/-- `M.product A interp` preserves `HasMinProb pmin`. -/
theorem product_hasMinProb_iff {Q AP : Type*} [Fintype Q]
    (A : DRA Q (Set AP)) (interp : AP → Set S) (M : FinMarkovChain S) (pmin : ℝ) :
    (M.product A interp).HasMinProb pmin ↔ M.HasMinProb pmin := by
  rw [FinMarkovChain.hasMinProb_iff, FinMarkovChain.hasMinProb_iff]
  constructor
  · intro h s t hpos
    have h' := h (A.start, s) (A.tr A.start (LTLFormula.labelOf interp s), t)
    rw [product_trans_eq A interp M rfl] at h'
    exact h' hpos
  · intro h p p' hpos
    by_cases hq : p'.1 = A.tr p.1 (LTLFormula.labelOf interp p.2)
    · rw [product_trans_eq A interp M hq] at hpos ⊢
      exact h p.2 p'.2 hpos
    · rw [product_trans_ne A interp M hq] at hpos
      exact absurd hpos (lt_irrefl 0)

end FinMarkovChain

section ProductAndDRA

variable {Q AP S : Type*}

/-- A finite trace `π` over `Q × S` is a valid product trace for `(A, interp)` iff it starts at
`A.start` and tracks `A.tr` at every step. -/
def DRA.IsProductTrace (A : DRA Q (Set AP)) (interp : AP → Set S) (π : FinTrace (Q × S)) : Prop :=
  π.first.1 = A.start ∧
    ∀ i : Fin π.len,
      (π.seq i.succ).1 = A.tr (π.seq i.castSucc).1 (LTLFormula.labelOf interp (π.seq i.castSucc).2)

/-- Characterization of `DRA.IsProductTrace`. -/
theorem DRA.isProductTrace_iff (A : DRA Q (Set AP)) (interp : AP → Set S) (π : FinTrace (Q × S)) :
    A.IsProductTrace interp π ↔
      π.first.1 = A.start ∧
        ∀ i : Fin π.len,
          (π.seq i.succ).1 =
            A.tr (π.seq i.castSucc).1 (LTLFormula.labelOf interp (π.seq i.castSucc).2) :=
  Iff.rfl

/-- A Markov chain `M` over `Q × S` is product-compatible with `(A, interp)` iff every positive
transition respects `A.tr`. -/
def DRA.IsProductCompatible (A : DRA Q (Set AP)) (interp : AP → Set S)
    (M : FinMarkovChain (Q × S)) : Prop :=
  ∀ r r', 0 < M.trans r r' → r'.1 = A.tr r.1 (LTLFormula.labelOf interp r.2)

/-- Characterization of `DRA.IsProductCompatible`. -/
theorem DRA.isProductCompatible_iff (A : DRA Q (Set AP)) (interp : AP → Set S)
    (M : FinMarkovChain (Q × S)) :
    A.IsProductCompatible interp M ↔
      ∀ r r', 0 < M.trans r r' → r'.1 = A.tr r.1 (LTLFormula.labelOf interp r.2) :=
  Iff.rfl

/-- Every product chain `M.product A interp` is product-compatible with `(A, interp)`. -/
theorem DRA.isProductCompatible_product [Fintype Q]
    (A : DRA Q (Set AP)) (interp : AP → Set S) (M : FinMarkovChain S) :
    A.IsProductCompatible interp (M.product A interp) := by
  intro r r' hpos
  by_contra hne
  rw [FinMarkovChain.product_trans_ne A interp M hne] at hpos
  exact lt_irrefl 0 hpos

/-- Any positive-likelihood trace of `M.product A interp` is a valid product trace. -/
theorem DRA.isProductTrace_of_product_likelihood_pos [Fintype Q]
    (A : DRA Q (Set AP)) (interp : AP → Set S) (M : FinMarkovChain S)
    {π : FinTrace (Q × S)} (hpos : 0 < (M.product A interp).likelihood π) :
    A.IsProductTrace interp π := by
  obtain ⟨hinit, htr⟩ := FinMarkovChain.likelihood_pos_iff.mp hpos
  refine ⟨?_, fun i => A.isProductCompatible_product interp M _ _ (htr i)⟩
  by_contra hne
  rw [FinMarkovChain.product_init_ne A interp M hne] at hinit
  exact lt_irrefl 0 hinit

/-- Along any run `ρ ∈ π.cone` of a valid product trace `π`, the DRA run at time `π.len` equals
`π.last.1`. -/
theorem DRA.run_eq_last_of_mem_cone {A : DRA Q (Set AP)} {interp : AP → Set S}
    {π : FinTrace (Q × S)} (hprod : A.IsProductTrace interp π)
    {ρ : ℕ → Q × S} (hρ : ρ ∈ π.cone) :
    A.run (LTLFormula.traceWord interp (fun k => (ρ k).2)) π.len = π.last.1 := by
  have hρ' := FinTrace.mem_cone_iff.mp hρ
  have hwalk : ∀ (k : ℕ) (hk : k ≤ π.len),
      A.run (LTLFormula.traceWord interp (fun j => (ρ j).2)) k =
        (π.seq ⟨k, Nat.lt_succ_of_le hk⟩).1 := by
    intro k hk
    induction k with
    | zero =>
      rw [A.run_zero]
      exact hprod.1.symm
    | succ k ih =>
      rw [A.run_succ, ih (Nat.le_of_lt hk)]
      have hρk : ρ k = π.seq (⟨k, hk⟩ : Fin π.len).castSucc := hρ' (⟨k, hk⟩ : Fin π.len).castSucc
      have hstep := hprod.2 ⟨k, hk⟩
      rw [LTLFormula.traceWord_apply, hρk]
      exact hstep.symm
  exact hwalk π.len (le_refl π.len)

/-- Along any infinite path `ρ : ℕ → Q × S` whose steps all respect `A.tr`, the DRA run starting
from `(ρ 0).1` equals `k ↦ (ρ k).1`. -/
theorem DRA.run_withStart_eq_fst {A : DRA Q (Set AP)} {interp : AP → Set S}
    {ρ : ℕ → Q × S}
    (hstep : ∀ k, (ρ (k + 1)).1 = A.tr (ρ k).1 (LTLFormula.labelOf interp (ρ k).2)) (k : ℕ) :
    (A.withStart (ρ 0).1).run (LTLFormula.traceWord interp (fun j => (ρ j).2)) k = (ρ k).1 := by
  induction k with
  | zero => exact (A.withStart (ρ 0).1).run_zero
  | succ k ih =>
    rw [(A.withStart (ρ 0).1).run_succ, ih, LTLFormula.traceWord_apply]
    exact (hstep k).symm

/-- An SCC `B ⊆ Q × S` is *good* for `A` iff some Rabin pair `(F, G) ∈ A.accept` satisfies
`B ∩ (F × S) ≠ ∅` and `B ∩ (G × S) = ∅` (Section 2, `main.tex:409-410`). -/
def DRA.IsGoodSCC (A : DRA Q (Set AP)) (B : Set (Q × S)) : Prop :=
  ∃ FG ∈ A.accept, (∃ r ∈ B, r.1 ∈ FG.1) ∧ (∀ r ∈ B, r.1 ∉ FG.2)

/-- Characterization of `DRA.IsGoodSCC`. -/
theorem DRA.isGoodSCC_iff (A : DRA Q (Set AP)) (B : Set (Q × S)) :
    A.IsGoodSCC B ↔ ∃ FG ∈ A.accept, (∃ r ∈ B, r.1 ∈ FG.1) ∧ (∀ r ∈ B, r.1 ∉ FG.2) :=
  Iff.rfl

/-- The DRA acceptance event `{ρ : ℕ → Q × S | A.AcceptsTrace interp (Prod.snd ∘ ρ)}` is
measurable in `pathMeasurableSpace (Q × S)` whenever `Q` is finite. -/
theorem DRA.measurableSet_acceptsTrace [Finite Q]
    (A : DRA Q (Set AP)) (interp : AP → Set S) :
    MeasurableSet[pathMeasurableSpace (Q × S)]
      {ρ : ℕ → Q × S | A.AcceptsTrace interp (fun k => (ρ k).2)} := by
  let _ : MeasurableSpace (Q × S) := ⊤
  let _ : MeasurableSpace Q := ⊤
  have hrun_meas : ∀ k : ℕ,
      Measurable (fun ρ : ℕ → Q × S =>
        A.run (LTLFormula.traceWord interp (fun j => (ρ j).2)) k) := by
    intro k
    induction k with
    | zero =>
      simp only [Cslib.Automata.DA.run_zero]
      exact measurable_const
    | succ k ih =>
      simp only [Cslib.Automata.DA.run_succ, LTLFormula.traceWord_apply]
      have hpair : Measurable (fun ρ : ℕ → Q × S =>
          (A.run (LTLFormula.traceWord interp (fun j => (ρ j).2)) k, ρ k)) :=
        ih.prodMk (measurable_pi_apply k)
      have hmap : Measurable (fun p : Q × (Q × S) =>
          A.tr p.1 (LTLFormula.labelOf interp p.2.2)) := by
        intro s _
        have heq : (fun p : Q × (Q × S) => A.tr p.1 (LTLFormula.labelOf interp p.2.2)) ⁻¹' s =
            ⋃ q : Q, ({q} : Set Q) ×ˢ {r : Q × S | A.tr q (LTLFormula.labelOf interp r.2) ∈ s} := by
          ext ⟨q, r⟩; simp
        rw [heq]
        exact MeasurableSet.iUnion fun q =>
          (show MeasurableSet ({q} : Set Q) from trivial).prod
            (show MeasurableSet {r : Q × S | A.tr q (LTLFormula.labelOf interp r.2) ∈ s}
              from trivial)
      exact hmap.comp hpair
  have hset_eq : {ρ : ℕ → Q × S | A.AcceptsTrace interp (fun k => (ρ k).2)} =
      ⋃ FG ∈ A.accept,
        (⋂ N : ℕ, ⋃ k ≥ N,
          (fun ρ : ℕ → Q × S =>
            A.run (LTLFormula.traceWord interp (fun j => (ρ j).2)) k) ⁻¹' FG.1) ∩
        (⋃ N : ℕ, ⋂ k ≥ N,
          (fun ρ : ℕ → Q × S =>
            A.run (LTLFormula.traceWord interp (fun j => (ρ j).2)) k) ⁻¹' FG.2ᶜ) := by
    ext ρ
    simp only [DRA.acceptsTrace_iff, DRA.accepts_iff, Filter.frequently_atTop,
      Filter.eventually_atTop, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff, exists_prop]
  rw [hset_eq]
  have _ : Finite (Set Q × Set Q) := inferInstance
  exact MeasurableSet.biUnion (Set.to_countable A.accept) fun FG _ =>
    (MeasurableSet.iInter fun N =>
      MeasurableSet.biUnion (Set.to_countable _) fun k _ =>
        (show MeasurableSet FG.1 from trivial).preimage (hrun_meas k)).inter
    (MeasurableSet.iUnion fun N =>
      MeasurableSet.biInter (Set.to_countable _) fun k _ =>
        (show MeasurableSet FG.2ᶜ from trivial).preimage (hrun_meas k))

/-- If a path `ρ` of a product-compatible chain eventually stays in a set `B` and visits every
state of `B` infinitely often, then `(A.withStart (ρ 0).1)` accepts `Prod.snd ∘ ρ` iff `B` is
a good SCC. -/
theorem DRA.acceptsTrace_withStart_iff_isGoodSCC {A : DRA Q (Set AP)} {interp : AP → Set S}
    {ρ : ℕ → Q × S} {B : Set (Q × S)}
    (hstep : ∀ k, (ρ (k + 1)).1 = A.tr (ρ k).1 (LTLFormula.labelOf interp (ρ k).2))
    (hstay : ∃ N, ∀ k ≥ N, ρ k ∈ B)
    (hinf : ∀ r ∈ B, {k | ρ k = r}.Infinite) :
    (A.withStart (ρ 0).1).AcceptsTrace interp (fun k => (ρ k).2) ↔ A.IsGoodSCC B := by
  rw [DRA.acceptsTrace_iff, DRA.accepts_iff]
  simp_rw [DRA.run_withStart_eq_fst hstep]
  change (∃ FG ∈ A.accept, (∃ᶠ k in atTop, (ρ k).1 ∈ FG.1) ∧ (∀ᶠ k in atTop, (ρ k).1 ∉ FG.2)) ↔ _
  refine exists_congr fun FG => and_congr_right fun _ => and_congr ?_ ?_
  · constructor
    · intro hfreq
      obtain ⟨N, hN⟩ := hstay
      obtain ⟨k, hkN, hkF⟩ := Filter.frequently_atTop.mp hfreq N
      exact ⟨ρ k, hN k hkN, hkF⟩
    · rintro ⟨r, hrB, hrF⟩
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨k, hk, hgt⟩ := (hinf r hrB).exists_gt N
      exact ⟨k, le_of_lt hgt, by rw [hk]; exact hrF⟩
  · constructor
    · intro hev r hrB hrG
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      obtain ⟨k, hk, hgt⟩ := (hinf r hrB).exists_gt N
      exact hN k (le_of_lt hgt) (by rw [hk]; exact hrG)
    · intro hall
      obtain ⟨N, hN⟩ := hstay
      exact Filter.eventually_atTop.mpr ⟨N, fun k hk => hall (ρ k) (hN k hk)⟩

/-- On a product-compatible chain `M`, if `B` is the unique BSCC reachable from `s ∈ M.states`,
then the acceptance probability from `s` under `A.withStart s.1` is `1` when `B` is good and `0`
when `B` is bad. -/
theorem DRA.pathMeasureFrom_acceptsTrace_eq_ite [Finite Q]
    {A : DRA Q (Set AP)} {interp : AP → Set S} {M : FinMarkovChain (Q × S)}
    (hcompat : A.IsProductCompatible interp M)
    {s : Q × S} (hs : s ∈ M.states) {B : Set (Q × S)} [Decidable (A.IsGoodSCC B)]
    (huniq : ∀ B', M.IsBSCC B' → (∃ r ∈ B', DigraphReaches M.supportDigraph s r) → B' = B) :
    M.pathMeasureFrom s hs {ρ | (A.withStart s.1).AcceptsTrace interp (fun k => (ρ k).2)} =
      if A.IsGoodSCC B then 1 else 0 := by
  have hae := M.ae_exists_bscc_inf_visits_from s hs
  set E := {ρ : ℕ → Q × S | (A.withStart s.1).AcceptsTrace interp (fun k => (ρ k).2)}
  split_ifs with hgood
  · have hae_E : ∀ᵐ ρ ∂M.pathMeasureFrom s hs, ρ ∈ E := by
      filter_upwards [hae] with ρ ⟨h0, _, hpos, B', hB', hreach, hstay, hinf⟩
      have hBeq : B' = B := huniq B' hB' hreach
      subst hBeq
      have hstep : ∀ k, (ρ (k + 1)).1 = A.tr (ρ k).1 (LTLFormula.labelOf interp (ρ k).2) :=
        fun k => hcompat _ _ (hpos k)
      change (A.withStart s.1).AcceptsTrace interp (fun k => (ρ k).2)
      rw [← h0]
      exact (A.acceptsTrace_withStart_iff_isGoodSCC hstep hstay hinf).mpr hgood
    have hcompl : M.pathMeasureFrom s hs Eᶜ = 0 := ae_iff.mp hae_E
    have hmeas : MeasurableSet[pathMeasurableSpace (Q × S)] E :=
      (A.withStart s.1).measurableSet_acceptsTrace interp
    have hsum : M.pathMeasureFrom s hs E + M.pathMeasureFrom s hs Eᶜ = 1 := by
      let _ : MeasurableSpace (Q × S) := ⊤
      rw [measure_add_measure_compl hmeas, M.pathMeasureFrom_univ]
    rw [hcompl, add_zero] at hsum
    exact hsum
  · have hae_nE : ∀ᵐ ρ ∂M.pathMeasureFrom s hs, ρ ∉ E := by
      filter_upwards [hae] with ρ ⟨h0, _, hpos, B', hB', hreach, hstay, hinf⟩
      have hBeq : B' = B := huniq B' hB' hreach
      subst hBeq
      have hstep : ∀ k, (ρ (k + 1)).1 = A.tr (ρ k).1 (LTLFormula.labelOf interp (ρ k).2) :=
        fun k => hcompat _ _ (hpos k)
      change ¬ (A.withStart s.1).AcceptsTrace interp (fun k => (ρ k).2)
      rw [← h0]
      exact fun hacc => hgood ((A.acceptsTrace_withStart_iff_isGoodSCC hstep hstay hinf).mp hacc)
    have hset : {a | ¬a ∉ E} = E := by ext a; simp
    rw [← hset]
    exact ae_iff.mp hae_nE

end ProductAndDRA

end Papers.arxiv_2508_07963
