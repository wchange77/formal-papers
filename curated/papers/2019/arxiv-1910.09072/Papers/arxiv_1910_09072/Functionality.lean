module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_09072.FateTracking
public import Papers.arxiv_1910_09072.DomainNBA

/-!
# Theorem 3 (Functionality & Functional Equivalence) and Section 4 RMC Rules

This module formalizes **Theorem 3 (`thm:AlurFiliotTrivedi12`, `main.tex:998-1002`)** and the
Section 4 unbounded regular model checking verification rules (`main.tex:996-1018`):

1. **Decidability of functionality (`isFunctionalBool`, `isFunctionalBool_iff`,
   `decidableIsFunctionalRel`)**: Reduces non-functionality of a concrete `FinNBT a b` `T` to
   zero-sum reachability (`ZeroSumGraph.lean`) in a finite product fate-tracking graph
   (`FateTracking.lean`) paired with suffix domain non-emptiness via `domainNBA` (`DomainNBA.lean`).
2. **Decidability of functional equivalence (`isEquivFunctionalBool`,
   `isEquivFunctionalBool_iff`, `decidableFunctionalEq`)**: Reduces equality of two functional
   `FinNBT`s `T₁, T₂` to domain equality (`(domainNBA T₁).langEqBool (domainNBA T₂)`) and
   functionality of their disjoint union `T₁.union T₂`.
3. **Section 4 RMC rules**: Functional fixed-point stabilization (`relPow_eq_of_succ_eq`,
   `relStar_eq_biUnion_le_of_succ_eq`, `safety_of_functional_fixedPoint`), a concrete witness
   (`exists_fixedPoint_relPow_ne_relStar`) clarifying the `main.tex:1005` fixed-point formula,
   the `main.tex:1006-1008` example of a non-functional `T` whose square `T²` is functional
   (`exists_nonFunctional_nbt_functional_square`), and inductive / `k`-inductive invariant rules
   (`safety_of_inductiveInvariant`, `safety_of_kInductiveInvariant`).

## Main definitions
- `Papers.arxiv_1910_09072.isFunctionalBool`: computable functionality checker for `FinNBT`.
- `Papers.arxiv_1910_09072.FinNBT.union`: disjoint union of two concrete `FinNBT`s.
- `Papers.arxiv_1910_09072.isEquivFunctionalBool`: computable functional equivalence checker.

## Main results
- `Papers.arxiv_1910_09072.isFunctionalBool_iff`, `decidableIsFunctionalRel` (**Theorem 3a**).
- `Papers.arxiv_1910_09072.isEquivFunctionalBool_iff`, `decidableFunctionalEq` (**Theorem 3b**).
- `Papers.arxiv_1910_09072.safety_of_functional_fixedPoint`, `safety_of_inductiveInvariant`,
  `safety_of_kInductiveInvariant`, `exists_fixedPoint_relPow_ne_relStar`,
  `exists_nonFunctional_nbt_functional_square`.
-/

namespace Papers.arxiv_1910_09072

open Cslib Filter

public section

/-! ### Helper for Unpacking `FinNBT.rel` -/

private theorem mem_finNBT_rel_iff {a b : ℕ} (T : FinNBT a b)
    (w : ωSequence (Fin a)) (v : ωSequence (Fin b)) :
    (w, v) ∈ T.rel ↔
      ∃ (ρ : ωSequence (Fin T.numStates)) (us : ωSequence (VarUpdate (Fin T.numVars) (Fin b))),
        ρ 0 ∈ T.init ∧ (∀ k, (ρ k, w k, us k, ρ (k + 1)) ∈ T.trans) ∧
        (∃ᶠ k in atTop, ρ k ∈ T.accept) ∧
        ConvergesTo (fun n => runVal us n T.outVar) v := by
  constructor
  · rintro ⟨ρ, us, ⟨⟨h0, htr⟩, ⟨s, hsinf, hsacc⟩⟩, hconv⟩
    exact ⟨ρ, us, h0, htr, ωSequence.frequently_in_finite_type.mpr ⟨s, hsacc, hsinf⟩, hconv⟩
  · rintro ⟨ρ, us, h0, htr, hacc, hconv⟩
    have hacc' : ∃ᶠ k in atTop, ρ k ∈ {s : Fin T.numStates | s ∈ T.accept} := hacc
    obtain ⟨s, hsacc, hsinf⟩ := ωSequence.frequently_in_finite_type.mp hacc'
    exact ⟨ρ, us, ⟨⟨h0, htr⟩, ⟨s, hsinf, hsacc⟩⟩, hconv⟩

/-! ### Computable Functionality Decision Procedure (Theorem 3a) -/

/-- State of the two-run product fate tracker for `T`. -/
abbrev FuncNode {a b : ℕ} (T : FinNBT a b) : Type :=
  (Fin T.numStates × FateState T.numVars) × (Fin T.numStates × FateState T.numVars)

/-- Number of vertices in the product fate graph of `T`. -/
@[expose] def funcNumNodes {a b : ℕ} (T : FinNBT a b) : ℕ :=
  (T.numStates * (2 ^ T.numVars * (T.numVars + 1))) *
    (T.numStates * (2 ^ T.numVars * (T.numVars + 1)))

/-- Explicit computable equivalence between `FuncNode T` and `Fin (funcNumNodes T)`. -/
@[expose] def funcNodeEquiv {a b : ℕ} (T : FinNBT a b) :
    FuncNode T ≃ Fin (funcNumNodes T) :=
  let half : (Fin T.numStates × FateState T.numVars) ≃
      Fin (T.numStates * (2 ^ T.numVars * (T.numVars + 1))) :=
    ((Equiv.refl (Fin T.numStates)).prodCongr (fateStateEquiv T.numVars)).trans finProdFinEquiv
  (half.prodCongr half).trans finProdFinEquiv

/-- Settled fate state where `outVar` holds the target letter and all other variables are
ignored. -/
@[expose] def settledFate {a b : ℕ} (T : FinNBT a b) : FateState T.numVars :=
  (fun _ => false, some T.outVar)

/-- Weighted product-graph edge predicate for target mismatch pair `(b₁, b₂)`. -/
@[expose] def funcEdge {a b : ℕ} (T : FinNBT a b) (b₁ b₂ : Fin b) :
    Fin (funcNumNodes T) → Fin (2 * maxTransLits T + 1) → Fin (funcNumNodes T) → Bool :=
  let e := funcNodeEquiv T
  let M := maxTransLits T
  fun u d v =>
    let ((s₁, f₁), (s₂, f₂)) := e.symm u
    let ((s₁', f₁'), (s₂', f₂')) := e.symm v
    T.trans.any fun tr₁ =>
      decide (tr₁.1 = s₁) && decide (tr₁.2.2.2 = s₁') &&
      T.trans.any fun tr₂ =>
        decide (tr₂.1 = s₂) && decide (tr₂.2.1 = tr₁.2.1) && decide (tr₂.2.2.2 = s₂') &&
        (List.finRange (M + 1)).any fun Δ₁ =>
          fateStepBool tr₁.2.2.1 b₁ f₁ f₁' Δ₁.val &&
          (List.finRange (M + 1)).any fun Δ₂ =>
            fateStepBool tr₂.2.2.1 b₂ f₂ f₂' Δ₂.val &&
            decide (d.val + Δ₂.val = M + Δ₁.val)

/-- Phase-2 suffix check: starting from `(s₁, s₂)`, there is a common ω-word accepted with
infinite output by `T` from both `s₁` and `s₂`. -/
@[expose] def hasCommonSuffixBool {a b : ℕ} (T : FinNBT a b) (s₁ s₂ : Fin T.numStates) : Bool :=
  let T₁ : FinNBT a b := { T with init := [s₁] }
  let T₂ : FinNBT a b := { T with init := [s₂] }
  !((domainNBA T₁).inter (domainNBA T₂)).isEmptyBool

/-- Computable check for existence of a non-functionality mismatch witness in `T`. -/
@[expose] def hasMismatchBool {a b : ℕ} (T : FinNBT a b) : Bool :=
  let e := funcNodeEquiv T
  (List.finRange b).any fun b₁ =>
    (List.finRange b).any fun b₂ =>
      decide (b₁ ≠ b₂) &&
      (List.finRange (funcNumNodes T)).any fun u =>
        let ((s₁, f₁), (s₂, f₂)) := e.symm u
        decide (s₁ ∈ T.init) && decide (f₁.2 = none) &&
        decide (s₂ ∈ T.init) && decide (f₂.2 = none) &&
        (List.finRange T.numStates).any fun t₁ =>
          (List.finRange T.numStates).any fun t₂ =>
            hasCommonSuffixBool T t₁ t₂ &&
            zeroSumReachBool (funcEdge T b₁ b₂) u
              (e ((t₁, settledFate T), (t₂, settledFate T)))

/-- Computable decision procedure for functionality of a concrete ω-NBT (`Theorem 3a`). -/
@[expose] def isFunctionalBool {a b : ℕ} (T : FinNBT a b) : Bool :=
  !hasMismatchBool T

private theorem maxTransLits_ge {a b : ℕ} (T : FinNBT a b)
    {tr : Fin T.numStates × Fin a × VarUpdate (Fin T.numVars) (Fin b) × Fin T.numStates}
    (htr : tr ∈ T.trans) :
    (List.finRange T.numVars).foldl (fun acc y => acc + (tr.2.2.1 y).length) 0 ≤
      maxTransLits T := by
  have hfold : ∀ (l : List (Fin T.numStates × Fin a × VarUpdate (Fin T.numVars) (Fin b) ×
      Fin T.numStates)) (init : ℕ),
      init ≤ l.foldl (fun m t =>
        max m ((List.finRange T.numVars).foldl (fun acc y => acc + (t.2.2.1 y).length) 0)) init ∧
      ∀ t ∈ l, (List.finRange T.numVars).foldl (fun acc y => acc + (t.2.2.1 y).length) 0 ≤
        l.foldl (fun m t =>
          max m ((List.finRange T.numVars).foldl (fun acc y => acc + (t.2.2.1 y).length) 0))
            init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons hd tl ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init ((List.finRange T.numVars).foldl
        (fun acc y => acc + (hd.2.2.1 y).length) 0))
      refine ⟨(le_max_left _ _).trans h1, fun t ht => ?_⟩
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact (le_max_right _ _).trans h1
      · exact h2 t ht
  exact (hfold T.trans 0).2 tr htr

private theorem hasCommonSuffixBool_iff {a b : ℕ} (T : FinNBT a b) (s₁ s₂ : Fin T.numStates) :
    hasCommonSuffixBool T s₁ s₂ = true ↔
      ∃ (w' : ωSequence (Fin a))
        (ρ₁ : ωSequence (Fin T.numStates)) (us₁ : ωSequence (VarUpdate (Fin T.numVars) (Fin b)))
        (ρ₂ : ωSequence (Fin T.numStates)) (us₂ : ωSequence (VarUpdate (Fin T.numVars) (Fin b))),
        ρ₁ 0 = s₁ ∧ (∀ k, (ρ₁ k, w' k, us₁ k, ρ₁ (k + 1)) ∈ T.trans) ∧
        (∃ᶠ k in atTop, ρ₁ k ∈ T.accept) ∧ (∀ k, ∃ n, k ≤ (runVal us₁ n T.outVar).length) ∧
        ρ₂ 0 = s₂ ∧ (∀ k, (ρ₂ k, w' k, us₂ k, ρ₂ (k + 1)) ∈ T.trans) ∧
        (∃ᶠ k in atTop, ρ₂ k ∈ T.accept) ∧ (∀ k, ∃ n, k ≤ (runVal us₂ n T.outVar).length) := by
  have hrun_dom : ∀ (s₀ : Fin T.numStates) (w' : ωSequence (Fin a)),
      w' ∈ relDom ({ T with init := [s₀] } : FinNBT a b).rel ↔
        ∃ (ρ : ωSequence (Fin T.numStates)) (us : ωSequence (VarUpdate (Fin T.numVars) (Fin b))),
          ρ 0 = s₀ ∧ (∀ k, (ρ k, w' k, us k, ρ (k + 1)) ∈ T.trans) ∧
          (∃ᶠ k in atTop, ρ k ∈ T.accept) ∧ (∀ k, ∃ n, k ≤ (runVal us n T.outVar).length) := by
    intro s₀ w'
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨ρ, us, h0, htr, hacc, hconv⟩ :=
        (mem_finNBT_rel_iff { T with init := [s₀] } w' v).mp hv
      exact ⟨ρ, us, by simpa using h0, htr, hacc, hconv.2⟩
    · rintro ⟨ρ, us, h0, htr, hacc, hunb⟩
      have hpref : ∀ n, runVal us n T.outVar <+: runVal us (n + 1) T.outVar := fun n =>
        Valuation.prefix_apply_of_appendOnly (T.appendOnly _ (htr n)) (runVal us n)
      obtain ⟨v, hv⟩ := exists_convergesTo_of_prefix_unbounded hpref hunb
      exact ⟨v, (mem_finNBT_rel_iff { T with init := [s₀] } w' v).mpr
        ⟨ρ, us, by simpa using h0, htr, hacc, hv⟩⟩
  simp only [hasCommonSuffixBool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    FinNBA.isEmptyBool_iff, FinNBA.inter_lang, domainNBA_lang, Set.eq_empty_iff_forall_notMem]
  push Not
  constructor
  · rintro ⟨w', hw1, hw2⟩
    obtain ⟨ρ₁, us₁, h10, h1tr, h1acc, h1unb⟩ := (hrun_dom s₁ w').mp hw1
    obtain ⟨ρ₂, us₂, h20, h2tr, h2acc, h2unb⟩ := (hrun_dom s₂ w').mp hw2
    exact ⟨w', ρ₁, us₁, ρ₂, us₂, h10, h1tr, h1acc, h1unb, h20, h2tr, h2acc, h2unb⟩
  · rintro ⟨w', ρ₁, us₁, ρ₂, us₂, h10, h1tr, h1acc, h1unb, h20, h2tr, h2acc, h2unb⟩
    exact ⟨w', (hrun_dom s₁ w').mpr ⟨ρ₁, us₁, h10, h1tr, h1acc, h1unb⟩,
      (hrun_dom s₂ w').mpr ⟨ρ₂, us₂, h20, h2tr, h2acc, h2unb⟩⟩

private theorem hasMismatchBool_iff {a b : ℕ} (T : FinNBT a b) :
    hasMismatchBool T = true ↔ ¬ IsFunctionalRel T.rel := by
  let e := funcNodeEquiv T
  let M := maxTransLits T
  simp only [hasMismatchBool, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, zeroSumReachBool_iff]
  constructor
  · rintro ⟨b₁, b₂, hbne, u, ⟨⟨⟨⟨hs₁0, hf₁0⟩, hs₂0⟩, hf₂0⟩, t₁, t₂, hsuf, hwalk⟩⟩
    obtain ⟨L, ρ, dw, hρ0, hρlast, hρedge, hsum⟩ := hwalk
    have hstep_ex : ∀ i : Fin L,
        ∃ (c : Fin a) (u₁ u₂ : VarUpdate (Fin T.numVars) (Fin b)) (Δ₁ Δ₂ : ℕ),
          ((e.symm (ρ i.castSucc)).1.1, c, u₁, (e.symm (ρ i.succ)).1.1) ∈ T.trans ∧
          ((e.symm (ρ i.castSucc)).2.1, c, u₂, (e.symm (ρ i.succ)).2.1) ∈ T.trans ∧
          fateStepBool u₁ b₁ (e.symm (ρ i.castSucc)).1.2 (e.symm (ρ i.succ)).1.2 Δ₁ = true ∧
          fateStepBool u₂ b₂ (e.symm (ρ i.castSucc)).2.2 (e.symm (ρ i.succ)).2.2 Δ₂ = true ∧
          ((dw i).val : ℤ) - (M : ℤ) = (Δ₁ : ℤ) - (Δ₂ : ℤ) := by
      intro i
      have hed := hρedge i
      simp only [funcEdge, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq] at hed
      obtain ⟨tr₁, htr₁, ⟨h1s, h1t⟩, tr₂, htr₂, ⟨⟨h2s, hc⟩, h2t⟩, Δ₁, hf₁, Δ₂, hf₂, hd⟩ := hed
      refine ⟨tr₁.2.1, tr₁.2.2.1, tr₂.2.2.1, Δ₁.val, Δ₂.val, ?_, ?_, hf₁, hf₂, by omega⟩
      · rcases tr₁ with ⟨s, c, u₁, s'⟩; simp only at h1s h1t; subst h1s h1t; exact htr₁
      · rcases tr₂ with ⟨s, c, u₂, s'⟩; simp only at h2s hc h2t; subst h2s hc h2t; exact htr₂
    choose cP uP₁ uP₂ ΔP₁ ΔP₂ htrP₁ htrP₂ hfP₁ hfP₂ hdwP using hstep_ex
    obtain ⟨w', ρS₁, usS₁, ρS₂, usS₂, hS10, hS1tr, hS1acc, hS1unb,
      hS20, hS2tr, hS2acc, hS2unb⟩ := (hasCommonSuffixBool_iff T t₁ t₂).mp hsuf
    let w : ωSequence (Fin a) := ⟨fun k => if h : k < L then cP ⟨k, h⟩ else w' (k - L)⟩
    let ρ₁ : ωSequence (Fin T.numStates) := ⟨fun k =>
      if h : k < L then (e.symm (ρ ⟨k, by omega⟩)).1.1 else ρS₁ (k - L)⟩
    let ρ₂ : ωSequence (Fin T.numStates) := ⟨fun k =>
      if h : k < L then (e.symm (ρ ⟨k, by omega⟩)).2.1 else ρS₂ (k - L)⟩
    let us₁ : ωSequence (VarUpdate (Fin T.numVars) (Fin b)) := ⟨fun k =>
      if h : k < L then uP₁ ⟨k, h⟩ else usS₁ (k - L)⟩
    let us₂ : ωSequence (VarUpdate (Fin T.numVars) (Fin b)) := ⟨fun k =>
      if h : k < L then uP₂ ⟨k, h⟩ else usS₂ (k - L)⟩
    have hw_get : ∀ k, w k = if h : k < L then cP ⟨k, h⟩ else w' (k - L) := fun _ => rfl
    have hρ1_get : ∀ k, ρ₁ k =
        if h : k < L then (e.symm (ρ ⟨k, by omega⟩)).1.1 else ρS₁ (k - L) := fun _ => rfl
    have hρ2_get : ∀ k, ρ₂ k =
        if h : k < L then (e.symm (ρ ⟨k, by omega⟩)).2.1 else ρS₂ (k - L) := fun _ => rfl
    have hus1_get : ∀ k, us₁ k = if h : k < L then uP₁ ⟨k, h⟩ else usS₁ (k - L) := fun _ => rfl
    have hus2_get : ∀ k, us₂ k = if h : k < L then uP₂ ⟨k, h⟩ else usS₂ (k - L) := fun _ => rfl
    have hρL1 : (e.symm (ρ (Fin.last L))).1 = (t₁, settledFate T) := by
      rw [hρlast]; simp [e]
    have hρL2 : (e.symm (ρ (Fin.last L))).2 = (t₂, settledFate T) := by
      rw [hρlast]; simp [e]
    have htr_full1 : ∀ k, (ρ₁ k, w k, us₁ k, ρ₁ (k + 1)) ∈ T.trans := by
      intro k
      by_cases h1 : k + 1 < L
      · have h0 : k < L := by omega
        simp only [hρ1_get, hw_get, hus1_get, h0, h1, ↓reduceDIte]
        exact htrP₁ ⟨k, h0⟩
      · by_cases h0 : k < L
        · have hk : k + 1 = L := by omega
          simp only [hρ1_get, hw_get, hus1_get, h0, hk, lt_irrefl, ↓reduceDIte, Nat.sub_self, hS10]
          have hstep := htrP₁ ⟨k, h0⟩
          have hcast : (⟨k, h0⟩ : Fin L).succ = Fin.last L := Fin.ext hk
          rw [hcast, hρL1] at hstep; exact hstep
        · have hsub : k + 1 - L = k - L + 1 := by omega
          simp only [hρ1_get, hw_get, hus1_get, h0, h1, ↓reduceDIte, hsub]
          exact hS1tr (k - L)
    have htr_full2 : ∀ k, (ρ₂ k, w k, us₂ k, ρ₂ (k + 1)) ∈ T.trans := by
      intro k
      by_cases h1 : k + 1 < L
      · have h0 : k < L := by omega
        simp only [hρ2_get, hw_get, hus2_get, h0, h1, ↓reduceDIte]
        exact htrP₂ ⟨k, h0⟩
      · by_cases h0 : k < L
        · have hk : k + 1 = L := by omega
          simp only [hρ2_get, hw_get, hus2_get, h0, hk, lt_irrefl, ↓reduceDIte, Nat.sub_self, hS20]
          have hstep := htrP₂ ⟨k, h0⟩
          have hcast : (⟨k, h0⟩ : Fin L).succ = Fin.last L := Fin.ext hk
          rw [hcast, hρL2] at hstep; exact hstep
        · have hsub : k + 1 - L = k - L + 1 := by omega
          simp only [hρ2_get, hw_get, hus2_get, h0, h1, ↓reduceDIte, hsub]
          exact hS2tr (k - L)
    have hinit1 : ρ₁ 0 ∈ T.init := by
      by_cases h0 : 0 < L
      · simp only [hρ1_get, h0, ↓reduceDIte]
        have : (⟨0, by omega⟩ : Fin (L + 1)) = 0 := rfl
        rw [this, hρ0]; exact hs₁0
      · have hL0 : L = 0 := by omega
        simp only [hρ1_get, h0, ↓reduceDIte, Nat.zero_sub, hS10]
        have hlast0 : Fin.last L = 0 := Fin.ext hL0
        have ht1 : t₁ = (e.symm u).1.1 := by
          have := congrArg Prod.fst hρL1
          rw [hlast0, hρ0] at this; exact this.symm
        rw [ht1]; exact hs₁0
    have hinit2 : ρ₂ 0 ∈ T.init := by
      by_cases h0 : 0 < L
      · simp only [hρ2_get, h0, ↓reduceDIte]
        have : (⟨0, by omega⟩ : Fin (L + 1)) = 0 := rfl
        rw [this, hρ0]; exact hs₂0
      · have hL0 : L = 0 := by omega
        simp only [hρ2_get, h0, ↓reduceDIte, Nat.zero_sub, hS20]
        have hlast0 : Fin.last L = 0 := Fin.ext hL0
        have ht2 : t₂ = (e.symm u).2.1 := by
          have := congrArg Prod.fst hρL2
          rw [hlast0, hρ0] at this; exact this.symm
        rw [ht2]; exact hs₂0
    have hacc1 : ∃ᶠ k in atTop, ρ₁ k ∈ T.accept := by
      rw [Filter.frequently_atTop] at hS1acc ⊢
      intro N
      obtain ⟨m, hm, hma⟩ := hS1acc N
      refine ⟨L + m, by omega, ?_⟩
      simp only [hρ1_get, show ¬ (L + m < L) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      exact hma
    have hacc2 : ∃ᶠ k in atTop, ρ₂ k ∈ T.accept := by
      rw [Filter.frequently_atTop] at hS2acc ⊢
      intro N
      obtain ⟨m, hm, hma⟩ := hS2acc N
      refine ⟨L + m, by omega, ?_⟩
      simp only [hρ2_get, show ¬ (L + m < L) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
      exact hma
    have hshift : ∀ (us : ωSequence (VarUpdate (Fin T.numVars) (Fin b)))
        (usS : ωSequence (VarUpdate (Fin T.numVars) (Fin b))),
        (∀ m, us (L + m) = usS m) →
        ∀ m, runVal us (L + m) = Nat.rec (runVal us L) (fun k α => α.apply (usS k)) m := by
      intro us usS hsh m
      induction m with
      | zero => rfl
      | succ m ih =>
        have hadd : L + (m + 1) = (L + m) + 1 := by omega
        rw [hadd, runVal_succ, hsh m, ih]
    have hunb1 : ∀ k, ∃ n, k ≤ (runVal us₁ n T.outVar).length := by
      have hiff := runVal_from_unbounded_iff T (runVal us₁ L) usS₁
        (fun m => T.copyless _ (hS1tr m))
      intro k
      obtain ⟨m, hm⟩ := hiff.mpr hS1unb k
      refine ⟨L + m, ?_⟩
      rw [hshift us₁ usS₁ (fun j => by simp [hus1_get, show ¬ (L + j < L) by omega]) m]
      exact hm
    have hunb2 : ∀ k, ∃ n, k ≤ (runVal us₂ n T.outVar).length := by
      have hiff := runVal_from_unbounded_iff T (runVal us₂ L) usS₂
        (fun m => T.copyless _ (hS2tr m))
      intro k
      obtain ⟨m, hm⟩ := hiff.mpr hS2unb k
      refine ⟨L + m, ?_⟩
      rw [hshift us₂ usS₂ (fun j => by simp [hus2_get, show ¬ (L + j < L) by omega]) m]
      exact hm
    obtain ⟨v₁, hv₁⟩ := exists_convergesTo_of_prefix_unbounded
      (fun n => Valuation.prefix_apply_of_appendOnly (T.appendOnly _ (htr_full1 n)) (runVal us₁ n))
      hunb1
    obtain ⟨v₂, hv₂⟩ := exists_convergesTo_of_prefix_unbounded
      (fun n => Valuation.prefix_apply_of_appendOnly (T.appendOnly _ (htr_full2 n)) (runVal us₂ n))
      hunb2
    have hrel1 : (w, v₁) ∈ T.rel :=
      (mem_finNBT_rel_iff T w v₁).mpr ⟨ρ₁, us₁, hinit1, htr_full1, hacc1, hv₁⟩
    have hrel2 : (w, v₂) ∈ T.rel :=
      (mem_finNBT_rel_iff T w v₂).mpr ⟨ρ₂, us₂, hinit2, htr_full2, hacc2, hv₂⟩
    let P₁ (k : ℕ) : ℕ :=
      Nat.rec 0 (fun j acc => if hj : j < L then acc + ΔP₁ ⟨j, hj⟩ else acc) k
    let P₂ (k : ℕ) : ℕ :=
      Nat.rec 0 (fun j acc => if hj : j < L then acc + ΔP₂ ⟨j, hj⟩ else acc) k
    have hinv_both : ∀ k (hk : k ≤ L),
        FateInv (runVal us₁ k) b₁ (e.symm (ρ ⟨k, by omega⟩)).1.2 (P₁ k) ∧
        FateInv (runVal us₂ k) b₂ (e.symm (ρ ⟨k, by omega⟩)).2.2 (P₂ k) ∧
        (Int.ofNat (P₁ k) - Int.ofNat (P₂ k) = walkSum dw k) := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0eq : (⟨0, by omega⟩ : Fin (L + 1)) = 0 := rfl
        rw [h0eq, hρ0]
        refine ⟨?_, ?_, by simp [P₁, P₂, walkSum_zero]⟩
        · rw [show (e.symm u).1.2 = ((e.symm u).1.2.1, none) from Prod.ext rfl hf₁0]
          simp [fateInv_none_iff, Valuation.empty_var, P₁]
        · rw [show (e.symm u).2.2 = ((e.symm u).2.2.1, none) from Prod.ext rfl hf₂0]
          simp [fateInv_none_iff, Valuation.empty_var, P₂]
      | succ k ih =>
        intro hk
        obtain ⟨hi1, hi2, hdiff⟩ := ih (by omega)
        have hlt : k < L := by omega
        have hus1 : us₁ k = uP₁ ⟨k, hlt⟩ := by simp [hus1_get, hlt]
        have hus2 : us₂ k = uP₂ ⟨k, hlt⟩ := by simp [hus2_get, hlt]
        have hP1s : P₁ (k + 1) = P₁ k + ΔP₁ ⟨k, hlt⟩ := by simp [P₁, hlt]
        have hP2s : P₂ (k + 1) = P₂ k + ΔP₂ ⟨k, hlt⟩ := by simp [P₂, hlt]
        refine ⟨?_, ?_, ?_⟩
        · rw [runVal_succ, hus1, hP1s]
          exact fateStep_sound (T.copyless _ (htrP₁ ⟨k, hlt⟩)) hi1 (hfP₁ ⟨k, hlt⟩)
        · rw [runVal_succ, hus2, hP2s]
          exact fateStep_sound (T.copyless _ (htrP₂ ⟨k, hlt⟩)) hi2 (hfP₂ ⟨k, hlt⟩)
        · rw [hP1s, hP2s]
          simp only [walkSum_succ_of_lt _ hlt, Int.ofNat_eq_natCast] at hdiff ⊢
          have := hdwP ⟨k, hlt⟩
          omega
    obtain ⟨hinv1L, hinv2L, hdiffL⟩ := hinv_both L le_rfl
    have hcast : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L := rfl
    rw [hcast, hρL1] at hinv1L
    rw [hcast, hρL2] at hinv2L
    simp only [settledFate, fateInv_some_iff, Bool.false_eq_true, Finset.filter_false,
      Finset.sum_empty, Nat.add_zero] at hinv1L hinv2L
    rcases hinv1L with ⟨_, L₁, R₁, hval1, hP1L⟩
    rcases hinv2L with ⟨_, L₂, R₂, hval2, hP2L⟩
    have hPeql : P₁ L = P₂ L := by
      simp only [Int.ofNat_eq_natCast] at hdiffL; omega
    have hlen1 : P₁ L < (runVal us₁ L T.outVar).length := by rw [hval1, hP1L]; simp
    have hlen2 : P₁ L < (runVal us₂ L T.outVar).length := by rw [hval2, hPeql, hP2L]; simp
    have hv1p : v₁ (P₁ L) = b₁ := by
      have htake := hv₁.1 L
      have hget : (v₁.take (runVal us₁ L T.outVar).length)[P₁ L]'(by simp [hlen1]) = v₁ (P₁ L) := by
        simp
      rw [← hget]
      have h1 : (runVal us₁ L T.outVar)[P₁ L]'hlen1 = b₁ := by
        simp only [hval1, hP1L, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero]
      simpa [← htake] using h1
    have hv2p : v₂ (P₁ L) = b₂ := by
      have htake := hv₂.1 L
      have hget : (v₂.take (runVal us₂ L T.outVar).length)[P₁ L]'(by simp [hlen2]) = v₂ (P₁ L) := by
        simp
      rw [← hget]
      have h2 : (runVal us₂ L T.outVar)[P₁ L]'hlen2 = b₂ := by
        simp only [hval2, hPeql, hP2L, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero]
      simpa [← htake] using h2
    intro hfunc
    have hv12 := hfunc w v₁ v₂ hrel1 hrel2
    exact hbne (hv1p.symm.trans ((congrArg (fun s => s (P₁ L)) hv12).trans hv2p))
  · intro hnf
    change ¬ ∀ w v₁ v₂, (w, v₁) ∈ T.rel → (w, v₂) ∈ T.rel → v₁ = v₂ at hnf
    push Not at hnf
    obtain ⟨w, v₁, v₂, hrel1, hrel2, hvne⟩ := hnf
    obtain ⟨ρ₁, us₁, h0₁, htr₁, hacc₁, hv₁⟩ := (mem_finNBT_rel_iff T w v₁).mp hrel1
    obtain ⟨ρ₂, us₂, h0₂, htr₂, hacc₂, hv₂⟩ := (mem_finNBT_rel_iff T w v₂).mp hrel2
    have hex_p : ∃ p : ℕ, v₁ p ≠ v₂ p := by
      by_contra hall; push Not at hall; exact hvne (ωSequence.ext fun p => hall p)
    obtain ⟨p, hp⟩ := hex_p
    obtain ⟨n₁, hn₁⟩ := hv₁.2 (p + 1)
    obtain ⟨n₂, hn₂⟩ := hv₂.2 (p + 1)
    dsimp only at hn₁ hn₂
    let L := max n₁ n₂
    have hmono1 : ∀ a b, a ≤ b → runVal us₁ a T.outVar <+: runVal us₁ b T.outVar := by
      intro a b hle
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => exact List.prefix_refl _
      | succ d ih =>
        exact ih.trans (Valuation.prefix_apply_of_appendOnly (T.appendOnly _ (htr₁ (a + d))) _)
    have hmono2 : ∀ a b, a ≤ b → runVal us₂ a T.outVar <+: runVal us₂ b T.outVar := by
      intro a b hle
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => exact List.prefix_refl _
      | succ d ih =>
        exact ih.trans (Valuation.prefix_apply_of_appendOnly (T.appendOnly _ (htr₂ (a + d))) _)
    have hlenL1 : p < (runVal us₁ L T.outVar).length := by
      have := (hmono1 n₁ L (le_max_left _ _)).length_le; omega
    have hlenL2 : p < (runVal us₂ L T.outVar).length := by
      have := (hmono2 n₂ L (le_max_right _ _)).length_le; omega
    have hinvL1 : FateInv (runVal us₁ L) (v₁ p) (settledFate T) p := by
      refine ⟨rfl, (runVal us₁ L T.outVar).take p, (runVal us₁ L T.outVar).drop (p + 1), ?_,
        by simp [settledFate, Nat.le_of_lt hlenL1]⟩
      have hget : (runVal us₁ L T.outVar)[p]'hlenL1 = v₁ p := by
        have htake := hv₁.1 L
        have hg : (v₁.take (runVal us₁ L T.outVar).length)[p]'(by simp [hlenL1]) = v₁ p := by simp
        simpa [← htake] using hg
      conv_lhs => rw [← List.take_append_drop p (runVal us₁ L T.outVar),
        List.drop_eq_getElem_cons hlenL1, hget]
    have hinvL2 : FateInv (runVal us₂ L) (v₂ p) (settledFate T) p := by
      refine ⟨rfl, (runVal us₂ L T.outVar).take p, (runVal us₂ L T.outVar).drop (p + 1), ?_,
        by simp [settledFate, Nat.le_of_lt hlenL2]⟩
      have hget : (runVal us₂ L T.outVar)[p]'hlenL2 = v₂ p := by
        have htake := hv₂.1 L
        have hg : (v₂.take (runVal us₂ L T.outVar).length)[p]'(by simp [hlenL2]) = v₂ p := by simp
        simpa [← htake] using hg
      conv_lhs => rw [← List.take_append_drop p (runVal us₂ L T.outVar),
        List.drop_eq_getElem_cons hlenL2, hget]
    have hback : ∀ (us : ωSequence (VarUpdate (Fin T.numVars) (Fin b)))
        (hcopy : ∀ k, (us k).IsCopyless)
        (hM : ∀ k, (List.finRange T.numVars).foldl (fun acc y => acc + (us k y).length) 0 ≤ M)
        (b_tgt : Fin b) (k : ℕ) (stEnd : FateState T.numVars) (Pend : ℕ),
        FateInv (runVal us k) b_tgt stEnd Pend →
        ∃ (f : Fin (k + 1) → FateState T.numVars) (Δ : Fin k → ℕ) (P : ℕ → ℕ),
          (f 0).2 = none ∧ P 0 = 0 ∧ f (Fin.last k) = stEnd ∧ P k = Pend ∧
          (∀ i : Fin k, fateStepBool (us i.val) b_tgt (f i.castSucc) (f i.succ) (Δ i) = true ∧
            Δ i ≤ M ∧ P (i.val + 1) = P i.val + Δ i) := by
      intro us hcopy hM b_tgt k
      induction k with
      | zero =>
        intro stEnd Pend hinv
        rcases stEnd with ⟨befEnd, tgtEnd⟩
        have hnone : tgtEnd = none := by
          cases tgtEnd with
          | none => rfl
          | some xStar =>
            simp only [fateInv_some_iff, runVal_zero, Valuation.empty_var] at hinv
            rcases hinv with ⟨_, L₀, R₀, heq, _⟩
            have := congrArg List.length heq; simp at this
        subst hnone
        have hP0 : Pend = 0 := by
          simp only [fateInv_none_iff, runVal_zero, Valuation.empty_var, List.length_nil,
            Finset.sum_const_zero] at hinv
          exact hinv
        exact ⟨fun _ => (befEnd, none), fun i => Fin.elim0 i, fun _ => 0, rfl, rfl, rfl, hP0.symm,
          fun i => Fin.elim0 i⟩
      | succ k ih =>
        intro stEnd Pend hinv
        obtain ⟨stPrev, Pprev, Δk, hst_k, hinv_prev, hPk, hΔ_le⟩ :=
          fateStep_complete (hcopy k) hinv
        obtain ⟨f, Δ, P, hf0, hP0, hflast, hPlast, hsteps⟩ := ih stPrev Pprev hinv_prev
        refine ⟨fun i => if h : i.val ≤ k then f ⟨i.val, by omega⟩ else stEnd,
          fun i => if h : i.val < k then Δ ⟨i.val, h⟩ else Δk,
          fun m => if m ≤ k then P m else Pend,
          by simp [hf0], by simp [hP0], by simp, by simp, fun i => ?_⟩
        by_cases hi : i.val < k
        · simp only [Fin.val_castSucc, Fin.val_succ, hi, show i.val ≤ k by omega,
            show i.val + 1 ≤ k by omega, ↓reduceDIte, ↓reduceIte]
          exact hsteps ⟨i.val, hi⟩
        · have hieq : i.val = k := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hieq, le_refl, lt_irrefl, ↓reduceDIte,
            Nat.not_succ_le_self, ↓reduceIte]
          have hlast' : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
          rw [hlast', hflast, hPlast]
          exact ⟨hst_k, hΔ_le.trans (hM k), hPk⟩
    obtain ⟨f₁, Δ₁, P₁, hf10, hP10, hf1L, hP1L, hst1⟩ :=
      hback us₁ (fun k => T.copyless _ (htr₁ k)) (fun k => maxTransLits_ge T (htr₁ k))
        (v₁ p) L (settledFate T) p hinvL1
    obtain ⟨f₂, Δ₂, P₂, hf20, hP20, hf2L, hP2L, hst2⟩ :=
      hback us₂ (fun k => T.copyless _ (htr₂ k)) (fun k => maxTransLits_ge T (htr₂ k))
        (v₂ p) L (settledFate T) p hinvL2
    have hsuf : hasCommonSuffixBool T (ρ₁ L) (ρ₂ L) = true := by
      rw [hasCommonSuffixBool_iff]
      refine ⟨⟨fun m => w (L + m)⟩, ⟨fun m => ρ₁ (L + m)⟩, ⟨fun m => us₁ (L + m)⟩,
        ⟨fun m => ρ₂ (L + m)⟩, ⟨fun m => us₂ (L + m)⟩, rfl, fun m => ?_, ?_, ?_,
        rfl, fun m => ?_, ?_, ?_⟩
      · have hadd : L + (m + 1) = (L + m) + 1 := by omega
        change (ρ₁ (L + m), w (L + m), us₁ (L + m), ρ₁ (L + (m + 1))) ∈ T.trans
        rw [hadd]; exact htr₁ (L + m)
      · rw [Filter.frequently_atTop] at hacc₁ ⊢
        intro N; obtain ⟨k, hk, hka⟩ := hacc₁ (L + N)
        refine ⟨k - L, by omega, ?_⟩
        change ρ₁ (L + (k - L)) ∈ T.accept
        rw [show L + (k - L) = k by omega]; exact hka
      · have hiff := runVal_from_unbounded_iff T (runVal us₁ L) ⟨fun m => us₁ (L + m)⟩
          (fun m => T.copyless _ (htr₁ (L + m)))
        apply hiff.mp
        intro k
        obtain ⟨n, hn⟩ := hv₁.2 k
        dsimp only at hn
        refine ⟨n, ?_⟩
        dsimp only
        have hsh : ∀ m, Nat.rec (motive := fun _ => Valuation (Fin T.numVars) (Fin b))
            (runVal us₁ L) (fun j α => α.apply ((⟨fun r => us₁ (L + r)⟩ :
              ωSequence (VarUpdate (Fin T.numVars) (Fin b))) j)) m =
            runVal us₁ (L + m) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
            have hadd : L + (m + 1) = (L + m) + 1 := by omega
            change (Nat.rec (motive := fun _ => Valuation (Fin T.numVars) (Fin b)) (runVal us₁ L)
              (fun j α => α.apply ((⟨fun r => us₁ (L + r)⟩ :
                ωSequence (VarUpdate (Fin T.numVars) (Fin b))) j)) m).apply (us₁ (L + m)) = _
            rw [ih, hadd, runVal_succ]
        rw [hsh n]
        exact hn.trans (hmono1 n (L + n) (by omega)).length_le
      · have hadd : L + (m + 1) = (L + m) + 1 := by omega
        change (ρ₂ (L + m), w (L + m), us₂ (L + m), ρ₂ (L + (m + 1))) ∈ T.trans
        rw [hadd]; exact htr₂ (L + m)
      · rw [Filter.frequently_atTop] at hacc₂ ⊢
        intro N; obtain ⟨k, hk, hka⟩ := hacc₂ (L + N)
        refine ⟨k - L, by omega, ?_⟩
        change ρ₂ (L + (k - L)) ∈ T.accept
        rw [show L + (k - L) = k by omega]; exact hka
      · have hiff := runVal_from_unbounded_iff T (runVal us₂ L) ⟨fun m => us₂ (L + m)⟩
          (fun m => T.copyless _ (htr₂ (L + m)))
        apply hiff.mp
        intro k
        obtain ⟨n, hn⟩ := hv₂.2 k
        dsimp only at hn
        refine ⟨n, ?_⟩
        dsimp only
        have hsh : ∀ m, Nat.rec (motive := fun _ => Valuation (Fin T.numVars) (Fin b))
            (runVal us₂ L) (fun j α => α.apply ((⟨fun r => us₂ (L + r)⟩ :
              ωSequence (VarUpdate (Fin T.numVars) (Fin b))) j)) m =
            runVal us₂ (L + m) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
            have hadd : L + (m + 1) = (L + m) + 1 := by omega
            change (Nat.rec (motive := fun _ => Valuation (Fin T.numVars) (Fin b)) (runVal us₂ L)
              (fun j α => α.apply ((⟨fun r => us₂ (L + r)⟩ :
                ωSequence (VarUpdate (Fin T.numVars) (Fin b))) j)) m).apply (us₂ (L + m)) = _
            rw [ih, hadd, runVal_succ]
        rw [hsh n]
        exact hn.trans (hmono2 n (L + n) (by omega)).length_le
    let u₀ := e ((ρ₁ 0, f₁ 0), (ρ₂ 0, f₂ 0))
    refine ⟨v₁ p, v₂ p, hp, u₀, ⟨⟨⟨⟨by simpa [u₀, e] using h0₁, by simpa [u₀, e] using hf10⟩,
      by simpa [u₀, e] using h0₂⟩, by simpa [u₀, e] using hf20⟩, ρ₁ L, ρ₂ L, hsuf, ?_⟩⟩
    let ρW : Fin (L + 1) → Fin (funcNumNodes T) := fun i => e ((ρ₁ i.val, f₁ i), (ρ₂ i.val, f₂ i))
    let dw : Fin L → Fin (2 * M + 1) := fun i =>
      ⟨M + Δ₁ i - Δ₂ i, by
        have := (hst1 i).2.1; have := (hst2 i).2.1; omega⟩
    have hws : ∀ k ≤ L, walkSum dw k = Int.ofNat (P₁ k) - Int.ofNat (P₂ k) := by
      intro k
      induction k with
      | zero => intro _; simp [walkSum_zero, hP10, hP20]
      | succ k ih =>
        intro hk
        have hlt : k < L := by omega
        simp only [walkSum_succ_of_lt _ hlt, dw]
        rw [ih (by omega), (hst1 ⟨k, hlt⟩).2.2, (hst2 ⟨k, hlt⟩).2.2]
        simp only [Int.ofNat_eq_natCast]
        have := (hst1 ⟨k, hlt⟩).2.1; have := (hst2 ⟨k, hlt⟩).2.1
        omega
    refine ⟨L, ρW, dw, rfl, ?_, fun i => ?_, ?_⟩
    · simp only [ρW, e, Fin.val_last, hf1L, hf2L]
    · simp only [funcEdge, ρW, e, Equiv.symm_apply_apply, List.any_eq_true, List.mem_finRange,
        true_and, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨(ρ₁ i.val, w i.val, us₁ i.val, ρ₁ (i.val + 1)), htr₁ i.val, ⟨rfl, rfl⟩,
        (ρ₂ i.val, w i.val, us₂ i.val, ρ₂ (i.val + 1)), htr₂ i.val, ⟨⟨rfl, rfl⟩, rfl⟩,
        ⟨Δ₁ i, by have := (hst1 i).2.1; omega⟩, (hst1 i).1,
        ⟨Δ₂ i, by have := (hst2 i).2.1; omega⟩, (hst2 i).1, ?_⟩
      simp only [dw]
      have := (hst1 i).2.1; have := (hst2 i).2.1; omega
    · rw [hws L le_rfl, hP1L, hP2L, sub_self]

/-- **Theorem 3a (`thm:AlurFiliotTrivedi12`, `main.tex:1000`)**:
Exact soundness and completeness of `isFunctionalBool` for `FinNBT`. -/
theorem isFunctionalBool_iff {a b : ℕ} (T : FinNBT a b) :
    isFunctionalBool T = true ↔ IsFunctionalRel T.rel := by
  simp only [isFunctionalBool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hasMismatchBool_iff,
    not_not]

/-- **Theorem 3a (`thm:AlurFiliotTrivedi12`, `main.tex:1000`)**:
Given an ω-NSST (`FinNBT`), it is decidable whether `⟦T⟧` is a function. -/
instance decidableIsFunctionalRel {a b : ℕ} (T : FinNBT a b) :
    Decidable (IsFunctionalRel T.rel) :=
  decidable_of_iff (isFunctionalBool T = true) (isFunctionalBool_iff T)

/-! ### Disjoint Union and Functional Equivalence (Theorem 3b) -/

/-- Lift a variable update from `Fin x` to `Fin m` (`x ≤ m`) after swapping `outVar` with `0`,
leaving extra variables empty. -/
@[expose] def liftUpdateTo {x m b : ℕ} (hx : x ≤ m) (outV : Fin x)
    (u : VarUpdate (Fin x) (Fin b)) : VarUpdate (Fin m) (Fin b) :=
  have hpos : 0 < x := Fin.pos outV
  let sw : Equiv.Perm (Fin x) := Equiv.swap outV ⟨0, hpos⟩
  fun y =>
    if hy : y.val < x then
      (u (sw ⟨y.val, hy⟩)).map (Sum.map (fun v => (⟨(sw v).val, by omega⟩ : Fin m)) id)
    else []

/-- Disjoint union of two concrete `FinNBT`s realizing `T₁.rel ∪ T₂.rel`. -/
@[expose] def FinNBT.union {a b : ℕ} (T₁ T₂ : FinNBT a b) : FinNBT a b :=
  let m := max T₁.numVars T₂.numVars
  have hm1 : T₁.numVars ≤ m := le_max_left _ _
  have hm2 : T₂.numVars ≤ m := le_max_right _ _
  have hmpos : 0 < m := lt_of_lt_of_le (Fin.pos T₁.outVar) hm1
  let e : (Fin T₁.numStates ⊕ Fin T₂.numStates) ≃ Fin (T₁.numStates + T₂.numStates) :=
    finSumFinEquiv
  let tr₁ := T₁.trans.map fun tr =>
    (e (Sum.inl tr.1), tr.2.1, liftUpdateTo hm1 T₁.outVar tr.2.2.1, e (Sum.inl tr.2.2.2))
  let tr₂ := T₂.trans.map fun tr =>
    (e (Sum.inr tr.1), tr.2.1, liftUpdateTo hm2 T₂.outVar tr.2.2.1, e (Sum.inr tr.2.2.2))
  have hcopy_lift : ∀ {x : ℕ} (hx : x ≤ m) (outV : Fin x) {u : VarUpdate (Fin x) (Fin b)},
      u.IsCopyless → (liftUpdateTo hx outV u).IsCopyless := by
    intro x hx outV u hc y₁ y₂ i₁ i₂ v hv₁ hv₂
    have hpos : 0 < x := Fin.pos outV
    let sw : Equiv.Perm (Fin x) := Equiv.swap outV ⟨0, hpos⟩
    have hy1 : y₁.val < x := by
      by_contra h; have := i₁.isLt; simp [liftUpdateTo, h] at this
    have hy2 : y₂.val < x := by
      by_contra h; have := i₂.isLt; simp [liftUpdateTo, h] at this
    have hlt1 : i₁.val < (u (sw ⟨y₁.val, hy1⟩)).length := by
      have := i₁.isLt; simpa [liftUpdateTo, sw, hy1] using this
    have hlt2 : i₂.val < (u (sw ⟨y₂.val, hy2⟩)).length := by
      have := i₂.isLt; simpa [liftUpdateTo, sw, hy2] using this
    have hg1 : Sum.map (fun w : Fin x => (⟨(sw w).val, by omega⟩ : Fin m)) id
        ((u (sw ⟨y₁.val, hy1⟩))[i₁.val]'hlt1) = Sum.inl v := by
      have h' : (liftUpdateTo hx outV u y₁)[i₁.val]'i₁.isLt = Sum.inl v := hv₁
      simp only [liftUpdateTo, hy1, ↓reduceDIte, List.getElem_map] at h'
      exact h'
    have hg2 : Sum.map (fun w : Fin x => (⟨(sw w).val, by omega⟩ : Fin m)) id
        ((u (sw ⟨y₂.val, hy2⟩))[i₂.val]'hlt2) = Sum.inl v := by
      have h' : (liftUpdateTo hx outV u y₂)[i₂.val]'i₂.isLt = Sum.inl v := hv₂
      simp only [liftUpdateTo, hy2, ↓reduceDIte, List.getElem_map] at h'
      exact h'
    cases h1 : (u (sw ⟨y₁.val, hy1⟩))[i₁.val]'hlt1 with
    | inr _ => simp [h1] at hg1
    | inl w₁ =>
      cases h2 : (u (sw ⟨y₂.val, hy2⟩))[i₂.val]'hlt2 with
      | inr _ => simp [h2] at hg2
      | inl w₂ =>
        simp only [h1, Sum.map_inl, Sum.inl.injEq] at hg1
        simp only [h2, Sum.map_inl, Sum.inl.injEq] at hg2
        have hwval : (sw w₁).val = (sw w₂).val := by
          have h := congrArg Fin.val (hg1.trans hg2.symm)
          exact h
        have hw : w₁ = w₂ := sw.injective (Fin.ext hwval)
        subst hw
        obtain ⟨hy_eq, hi_eq⟩ := hc _ _ ⟨i₁.val, hlt1⟩ ⟨i₂.val, hlt2⟩ w₁ h1 h2
        have hy_fin : (⟨y₁.val, hy1⟩ : Fin x) = ⟨y₂.val, hy2⟩ := sw.injective hy_eq
        exact ⟨Fin.ext (congrArg (Fin.val (n := x)) hy_fin), hi_eq⟩
  have happ_lift : ∀ {x : ℕ} (hx : x ≤ m) (outV : Fin x) {u : VarUpdate (Fin x) (Fin b)},
      u.IsAppendOnly outV → (liftUpdateTo hx outV u).IsAppendOnly ⟨0, hmpos⟩ := by
    intro x hx outV u ⟨w, hw⟩
    have hpos : 0 < x := Fin.pos outV
    let sw : Equiv.Perm (Fin x) := Equiv.swap outV ⟨0, hpos⟩
    refine ⟨w.map (Sum.map (fun v : Fin x => (⟨(sw v).val, by omega⟩ : Fin m)) id), ?_⟩
    have hsw : sw ⟨0, hpos⟩ = outV := Equiv.swap_apply_right outV ⟨0, hpos⟩
    have hsw0 : sw outV = ⟨0, hpos⟩ := Equiv.swap_apply_left outV ⟨0, hpos⟩
    have hl : liftUpdateTo hx outV u ⟨0, hmpos⟩ =
        (u (sw ⟨0, hpos⟩)).map
          (Sum.map (fun v : Fin x => (⟨(sw v).val, by omega⟩ : Fin m)) id) := by
      simp [liftUpdateTo, sw, hpos]
    rw [hl, hsw, hw, List.map_cons]
    simp [hsw0]
  { numStates := T₁.numStates + T₂.numStates
    numVars := m
    outVar := ⟨0, hmpos⟩
    init := T₁.init.map (fun s => e (Sum.inl s)) ++ T₂.init.map (fun s => e (Sum.inr s))
    accept := T₁.accept.map (fun s => e (Sum.inl s)) ++ T₂.accept.map (fun s => e (Sum.inr s))
    trans := tr₁ ++ tr₂
    copyless := fun tr htr => by
      simp only [List.mem_append, tr₁, tr₂, List.mem_map] at htr
      rcases htr with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact hcopy_lift hm1 T₁.outVar (T₁.copyless t ht)
      · exact hcopy_lift hm2 T₂.outVar (T₂.copyless t ht)
    appendOnly := fun tr htr => by
      simp only [List.mem_append, tr₁, tr₂, List.mem_map] at htr
      rcases htr with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact happ_lift hm1 T₁.outVar (T₁.appendOnly t ht)
      · exact happ_lift hm2 T₂.outVar (T₂.appendOnly t ht) }

private theorem runVal_liftUpdateTo {x m b : ℕ} (hx : x ≤ m) (outV : Fin x)
    (us : ωSequence (VarUpdate (Fin x) (Fin b))) :
    let hpos : 0 < x := Fin.pos outV
    let sw : Equiv.Perm (Fin x) := Equiv.swap outV ⟨0, hpos⟩
    ∀ n (y : Fin m),
      runVal ⟨fun k => liftUpdateTo hx outV (us k)⟩ n y =
        if hy : y.val < x then runVal us n (sw ⟨y.val, hy⟩) else [] := by
  intro hpos sw n
  induction n with
  | zero => intro y; split_ifs <;> rfl
  | succ n ih =>
    intro y
    have hus_n : (⟨fun k => liftUpdateTo hx outV (us k)⟩ :
        ωSequence (VarUpdate (Fin m) (Fin b))) n = liftUpdateTo hx outV (us n) := rfl
    rw [runVal_succ, Valuation.apply_var, hus_n]
    by_cases hy : y.val < x
    · have hl : liftUpdateTo hx outV (us n) y =
          (us n (sw ⟨y.val, hy⟩)).map
            (Sum.map (fun v : Fin x => (⟨(sw v).val, by omega⟩ : Fin m)) id) := by
        simp [liftUpdateTo, sw, hy]
      rw [hl, dite_eq_left hy]
      have heval : ∀ w : List (Fin x ⊕ Fin b),
          (runVal ⟨fun k => liftUpdateTo hx outV (us k)⟩ n).evalWord
            (w.map (Sum.map (fun v : Fin x => (⟨(sw v).val, by omega⟩ : Fin m)) id)) =
            (runVal us n).evalWord w := by
        intro w
        induction w with
        | nil => rfl
        | cons s rest ihr =>
          cases s with
          | inl v =>
            simp only [List.map_cons, Sum.map_inl, Valuation.evalWord_cons_inl, ih,
              (sw v).isLt, ↓reduceDIte, ihr]
            have hsw2 : sw (sw v) = v := Equiv.swap_apply_self _ _ v
            congr 2
          | inr c => simp [ihr]
      exact heval (us n (sw ⟨y.val, hy⟩))
    · have hl : liftUpdateTo hx outV (us n) y = [] := by simp [liftUpdateTo, hy]
      rw [hl, dite_eq_right hy]; rfl

/-- The relation of `T₁.union T₂` is the set-theoretic union `T₁.rel ∪ T₂.rel`. -/
theorem FinNBT.union_rel {a b : ℕ} (T₁ T₂ : FinNBT a b) :
    (T₁.union T₂).rel = T₁.rel ∪ T₂.rel := by
  let m := max T₁.numVars T₂.numVars
  have hm1 : T₁.numVars ≤ m := le_max_left _ _
  have hm2 : T₂.numVars ≤ m := le_max_right _ _
  have hmpos : 0 < m := lt_of_lt_of_le (Fin.pos T₁.outVar) hm1
  let e : (Fin T₁.numStates ⊕ Fin T₂.numStates) ≃ Fin (T₁.numStates + T₂.numStates) :=
    finSumFinEquiv
  ext ⟨w, v⟩
  simp only [Set.mem_union, mem_finNBT_rel_iff]
  constructor
  · rintro ⟨ρ_raw, us_raw, h0, htr, hacc, hconv⟩
    let ρ : ωSequence (Fin (T₁.numStates + T₂.numStates)) := ρ_raw
    let us : ωSequence (VarUpdate (Fin m) (Fin b)) := us_raw
    have h0' : ρ 0 ∈ T₁.init.map (fun s => e (Sum.inl s)) ∨
        ρ 0 ∈ T₂.init.map (fun s => e (Sum.inr s)) := List.mem_append.mp h0
    rcases h0' with h1 | h2
    · left
      rw [List.mem_map] at h1
      obtain ⟨s₀, hs₀, hρ0⟩ := h1
      have hstay : ∀ k, ∃ s : Fin T₁.numStates, ρ k = e (Sum.inl s) := by
        intro k
        induction k with
        | zero => exact ⟨s₀, hρ0.symm⟩
        | succ k ih =>
          obtain ⟨sk, hsk⟩ := ih
          have hk : (ρ k, w k, us k, ρ (k + 1)) ∈
              T₁.trans.map (fun tr => (e (Sum.inl tr.1), tr.2.1,
                liftUpdateTo hm1 T₁.outVar tr.2.2.1, e (Sum.inl tr.2.2.2))) ++
              T₂.trans.map (fun tr => (e (Sum.inr tr.1), tr.2.1,
                liftUpdateTo hm2 T₂.outVar tr.2.2.1, e (Sum.inr tr.2.2.2))) := htr k
          simp only [List.mem_append, List.mem_map] at hk
          rcases hk with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
          · exact ⟨t.2.2.2, (congrArg (fun x => x.2.2.2) ht).symm⟩
          · have heq := (congrArg Prod.fst ht).trans hsk
            have := e.injective heq; cases this
      choose ρ₁ hρ₁ using hstay
      have hstep1 : ∀ k, ∃ u : VarUpdate (Fin T₁.numVars) (Fin b),
          (ρ₁ k, w k, u, ρ₁ (k + 1)) ∈ T₁.trans ∧ us k = liftUpdateTo hm1 T₁.outVar u := by
        intro k
        have hk : (ρ k, w k, us k, ρ (k + 1)) ∈
            T₁.trans.map (fun tr => (e (Sum.inl tr.1), tr.2.1,
              liftUpdateTo hm1 T₁.outVar tr.2.2.1, e (Sum.inl tr.2.2.2))) ++
            T₂.trans.map (fun tr => (e (Sum.inr tr.1), tr.2.1,
              liftUpdateTo hm2 T₂.outVar tr.2.2.1, e (Sum.inr tr.2.2.2))) := htr k
        simp only [List.mem_append, List.mem_map, hρ₁ k, hρ₁ (k + 1)] at hk
        rcases hk with ⟨t, ht, heq⟩ | ⟨t, _, heq⟩
        · have hs1 : t.1 = ρ₁ k := Sum.inl.inj (e.injective (congrArg Prod.fst heq))
          have hc : t.2.1 = w k := congrArg (fun x => x.2.1) heq
          have hu : liftUpdateTo hm1 T₁.outVar t.2.2.1 = us k :=
            congrArg (fun x => x.2.2.1) heq
          have hs2 : t.2.2.2 = ρ₁ (k + 1) :=
            Sum.inl.inj (e.injective (congrArg (fun x => x.2.2.2) heq))
          rcases t with ⟨a1, a2, a3, a4⟩
          simp only at hs1 hc hu hs2
          subst hs1 hc hs2
          exact ⟨a3, ht, hu.symm⟩
        · have := e.injective (congrArg Prod.fst heq); cases this
      choose us₁ hus₁ hus_eq using hstep1
      refine ⟨⟨ρ₁⟩, ⟨us₁⟩, ?_, hus₁, ?_, ?_⟩
      · have : ρ₁ 0 = s₀ := Sum.inl.inj (e.injective ((hρ₁ 0).symm.trans hρ0.symm))
        change ρ₁ 0 ∈ T₁.init; rwa [this]
      · rw [Filter.frequently_atTop] at hacc ⊢
        intro N; obtain ⟨k, hk, hka⟩ := hacc N
        change ρ k ∈ T₁.accept.map (fun s => e (Sum.inl s)) ++
            T₂.accept.map (fun s => e (Sum.inr s)) at hka
        simp only [List.mem_append, List.mem_map, hρ₁ k] at hka
        rcases hka with ⟨s, hs, heq⟩ | ⟨s, _, heq⟩
        · have : s = ρ₁ k := Sum.inl.inj (e.injective heq)
          exact ⟨k, hk, by change ρ₁ k ∈ T₁.accept; rwa [← this]⟩
        · have := e.injective heq; cases this
      · have heq_us : us = ⟨fun k => liftUpdateTo hm1 T₁.outVar ((⟨us₁⟩ : ωSequence _) k)⟩ :=
          ωSequence.ext fun k => hus_eq k
        have hval : ∀ n, runVal us n (⟨0, hmpos⟩ : Fin m) = runVal ⟨us₁⟩ n T₁.outVar := fun n => by
          rw [heq_us, runVal_liftUpdateTo hm1 T₁.outVar ⟨us₁⟩ n]
          have hpos : 0 < T₁.numVars := Fin.pos T₁.outVar
          simp [hpos]
        exact (show ConvergesTo (fun n => runVal us n (⟨0, hmpos⟩ : Fin m)) v from hconv) |>
          fun h => by simpa only [hval] using h
    · right
      rw [List.mem_map] at h2
      obtain ⟨s₀, hs₀, hρ0⟩ := h2
      have hstay : ∀ k, ∃ s : Fin T₂.numStates, ρ k = e (Sum.inr s) := by
        intro k
        induction k with
        | zero => exact ⟨s₀, hρ0.symm⟩
        | succ k ih =>
          obtain ⟨sk, hsk⟩ := ih
          have hk : (ρ k, w k, us k, ρ (k + 1)) ∈
              T₁.trans.map (fun tr => (e (Sum.inl tr.1), tr.2.1,
                liftUpdateTo hm1 T₁.outVar tr.2.2.1, e (Sum.inl tr.2.2.2))) ++
              T₂.trans.map (fun tr => (e (Sum.inr tr.1), tr.2.1,
                liftUpdateTo hm2 T₂.outVar tr.2.2.1, e (Sum.inr tr.2.2.2))) := htr k
          simp only [List.mem_append, List.mem_map] at hk
          rcases hk with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
          · have heq := (congrArg Prod.fst ht).trans hsk
            have := e.injective heq; cases this
          · exact ⟨t.2.2.2, (congrArg (fun x => x.2.2.2) ht).symm⟩
      choose ρ₂ hρ₂ using hstay
      have hstep2 : ∀ k, ∃ u : VarUpdate (Fin T₂.numVars) (Fin b),
          (ρ₂ k, w k, u, ρ₂ (k + 1)) ∈ T₂.trans ∧ us k = liftUpdateTo hm2 T₂.outVar u := by
        intro k
        have hk : (ρ k, w k, us k, ρ (k + 1)) ∈
            T₁.trans.map (fun tr => (e (Sum.inl tr.1), tr.2.1,
              liftUpdateTo hm1 T₁.outVar tr.2.2.1, e (Sum.inl tr.2.2.2))) ++
            T₂.trans.map (fun tr => (e (Sum.inr tr.1), tr.2.1,
              liftUpdateTo hm2 T₂.outVar tr.2.2.1, e (Sum.inr tr.2.2.2))) := htr k
        simp only [List.mem_append, List.mem_map, hρ₂ k, hρ₂ (k + 1)] at hk
        rcases hk with ⟨t, _, heq⟩ | ⟨t, ht, heq⟩
        · have := e.injective (congrArg Prod.fst heq); cases this
        · have hs1 : t.1 = ρ₂ k := Sum.inr.inj (e.injective (congrArg Prod.fst heq))
          have hc : t.2.1 = w k := congrArg (fun x => x.2.1) heq
          have hu : liftUpdateTo hm2 T₂.outVar t.2.2.1 = us k :=
            congrArg (fun x => x.2.2.1) heq
          have hs2 : t.2.2.2 = ρ₂ (k + 1) :=
            Sum.inr.inj (e.injective (congrArg (fun x => x.2.2.2) heq))
          rcases t with ⟨a1, a2, a3, a4⟩
          simp only at hs1 hc hu hs2
          subst hs1 hc hs2
          exact ⟨a3, ht, hu.symm⟩
      choose us₂ hus₂ hus_eq using hstep2
      refine ⟨⟨ρ₂⟩, ⟨us₂⟩, ?_, hus₂, ?_, ?_⟩
      · have : ρ₂ 0 = s₀ := Sum.inr.inj (e.injective ((hρ₂ 0).symm.trans hρ0.symm))
        change ρ₂ 0 ∈ T₂.init; rwa [this]
      · rw [Filter.frequently_atTop] at hacc ⊢
        intro N; obtain ⟨k, hk, hka⟩ := hacc N
        change ρ k ∈ T₁.accept.map (fun s => e (Sum.inl s)) ++
            T₂.accept.map (fun s => e (Sum.inr s)) at hka
        simp only [List.mem_append, List.mem_map, hρ₂ k] at hka
        rcases hka with ⟨s, _, heq⟩ | ⟨s, hs, heq⟩
        · have := e.injective heq; cases this
        · have : s = ρ₂ k := Sum.inr.inj (e.injective heq)
          exact ⟨k, hk, by change ρ₂ k ∈ T₂.accept; rwa [← this]⟩
      · have heq_us : us = ⟨fun k => liftUpdateTo hm2 T₂.outVar ((⟨us₂⟩ : ωSequence _) k)⟩ :=
          ωSequence.ext fun k => hus_eq k
        have hval : ∀ n, runVal us n (⟨0, hmpos⟩ : Fin m) = runVal ⟨us₂⟩ n T₂.outVar := fun n => by
          rw [heq_us, runVal_liftUpdateTo hm2 T₂.outVar ⟨us₂⟩ n]
          have hpos : 0 < T₂.numVars := Fin.pos T₂.outVar
          simp [hpos]
        exact (show ConvergesTo (fun n => runVal us n (⟨0, hmpos⟩ : Fin m)) v from hconv) |>
          fun h => by simpa only [hval] using h
  · rintro (⟨ρ, us, h0, htr, hacc, hconv⟩ | ⟨ρ, us, h0, htr, hacc, hconv⟩)
    · refine ⟨⟨fun k => e (Sum.inl (ρ k))⟩, ⟨fun k => liftUpdateTo hm1 T₁.outVar (us k)⟩,
        ?_, fun k => ?_, ?_, ?_⟩
      · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨ρ 0, h0, rfl⟩))
      · exact List.mem_append.mpr
          (Or.inl (List.mem_map.mpr ⟨(ρ k, w k, us k, ρ (k + 1)), htr k, rfl⟩))
      · rw [Filter.frequently_atTop] at hacc ⊢
        intro N; obtain ⟨k, hk, hka⟩ := hacc N
        exact ⟨k, hk, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨ρ k, hka, rfl⟩))⟩
      · change ConvergesTo
          (fun n => runVal ⟨fun k => liftUpdateTo hm1 T₁.outVar (us k)⟩ n (⟨0, hmpos⟩ : Fin m)) v
        have hval : ∀ n,
            runVal ⟨fun k => liftUpdateTo hm1 T₁.outVar (us k)⟩ n (⟨0, hmpos⟩ : Fin m) =
            runVal us n T₁.outVar := fun n => by
          rw [runVal_liftUpdateTo hm1 T₁.outVar us n]
          have hpos : 0 < T₁.numVars := Fin.pos T₁.outVar
          simp [hpos]
        simpa only [hval] using hconv
    · refine ⟨⟨fun k => e (Sum.inr (ρ k))⟩, ⟨fun k => liftUpdateTo hm2 T₂.outVar (us k)⟩,
        ?_, fun k => ?_, ?_, ?_⟩
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨ρ 0, h0, rfl⟩))
      · exact List.mem_append.mpr
          (Or.inr (List.mem_map.mpr ⟨(ρ k, w k, us k, ρ (k + 1)), htr k, rfl⟩))
      · rw [Filter.frequently_atTop] at hacc ⊢
        intro N; obtain ⟨k, hk, hka⟩ := hacc N
        exact ⟨k, hk, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨ρ k, hka, rfl⟩))⟩
      · change ConvergesTo
          (fun n => runVal ⟨fun k => liftUpdateTo hm2 T₂.outVar (us k)⟩ n (⟨0, hmpos⟩ : Fin m)) v
        have hval : ∀ n,
            runVal ⟨fun k => liftUpdateTo hm2 T₂.outVar (us k)⟩ n (⟨0, hmpos⟩ : Fin m) =
            runVal us n T₂.outVar := fun n => by
          rw [runVal_liftUpdateTo hm2 T₂.outVar us n]
          have hpos : 0 < T₂.numVars := Fin.pos T₂.outVar
          simp [hpos]
        simpa only [hval] using hconv

/-- Computable equivalence checker for a pair of functional `FinNBT`s (`Theorem 3b`). -/
@[expose] def isEquivFunctionalBool {a b : ℕ} (T₁ T₂ : FinNBT a b) : Bool :=
  (domainNBA T₁).langEqBool (domainNBA T₂) && isFunctionalBool (T₁.union T₂)

/-- **Theorem 3b (`thm:AlurFiliotTrivedi12`, `main.tex:1001`)**:
For `FinNBT`s `T₁` and `T₂` with `T₁` functional (in particular, for any pair of functional
`FinNBT`s), `isEquivFunctionalBool T₁ T₂ = true ↔ T₁.rel = T₂.rel`. -/
theorem isEquivFunctionalBool_iff {a b : ℕ} (T₁ T₂ : FinNBT a b)
    (h₁ : IsFunctionalRel T₁.rel) :
    isEquivFunctionalBool T₁ T₂ = true ↔ T₁.rel = T₂.rel := by
  simp only [isEquivFunctionalBool, Bool.and_eq_true, FinNBA.langEqBool_iff, domainNBA_lang,
    isFunctionalBool_iff, FinNBT.union_rel]
  constructor
  · rintro ⟨hdom, hfun⟩
    ext ⟨w, v⟩
    constructor
    · intro h1
      have hw : w ∈ relDom T₂.rel := (Set.ext_iff.mp hdom w).mp ⟨v, h1⟩
      obtain ⟨v', h2⟩ := hw
      have hv : v = v' := hfun w v v' (Or.inl h1) (Or.inr h2)
      rwa [hv]
    · intro h2
      have hw : w ∈ relDom T₁.rel := (Set.ext_iff.mp hdom w).mpr ⟨v, h2⟩
      obtain ⟨v', h1⟩ := hw
      have hv : v = v' := hfun w v v' (Or.inr h2) (Or.inl h1)
      rwa [hv]
  · intro heq
    rw [← heq, Set.union_self]
    exact ⟨rfl, h₁⟩

/-- **Theorem 3b (`thm:AlurFiliotTrivedi12`, `main.tex:1001`)**:
Given a pair of functional ω-NSSTs (`FinNBT`), it is decidable whether `⟦T₁⟧ = ⟦T₂⟧`. -/
def decidableFunctionalEq {a b : ℕ} (T₁ T₂ : FinNBT a b)
    (h₁ : IsFunctionalRel T₁.rel) (_h₂ : IsFunctionalRel T₂.rel) :
    Decidable (T₁.rel = T₂.rel) :=
  decidable_of_iff (isEquivFunctionalBool T₁ T₂ = true) (isEquivFunctionalBool_iff T₁ T₂ h₁)

/-! ### Section 4 Regular Model Checking Verification Rules -/

/-- Functional fixed-point stabilization (`main.tex:1003-1004`):
if `R^k = R^{k+1}`, then `R^{k+m} = R^k` for all `m ≥ 0`. -/
theorem relPow_eq_of_succ_eq {A : Type*} (R : Set (ωSequence A × ωSequence A)) (k : ℕ)
    (hfix : relPow R k = relPow R (k + 1)) :
    ∀ m : ℕ, relPow R (k + m) = relPow R k := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have hadd : k + (m + 1) = (k + m) + 1 := by omega
    rw [hadd, relPow_succ, ih, ← relPow_succ, ← hfix]

/-- Exact closure identity under fixed-point stabilization (`main.tex:1004-1005`):
if `R^k = R^{k+1}`, then `R* = ⋃ j ≤ k, R^j`. -/
theorem relStar_eq_biUnion_le_of_succ_eq {A : Type*} (R : Set (ωSequence A × ωSequence A)) (k : ℕ)
    (hfix : relPow R k = relPow R (k + 1)) :
    relStar R = ⋃ j ≤ k, relPow R j := by
  ext ⟨x, y⟩
  simp only [mem_relStar, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨n, hn⟩
    by_cases hle : n ≤ k
    · exact ⟨n, hle, hn⟩
    · refine ⟨k, le_rfl, ?_⟩
      have heq : n = k + (n - k) := by omega
      rw [heq, relPow_eq_of_succ_eq R k hfix (n - k)] at hn
      exact hn
  · rintro ⟨j, _, hj⟩
    exact ⟨j, hj⟩

/-- Safety from fixed-point stabilization (`main.tex:1003-1005`, repaired):
if `R^j(Init) ⊆ Badᶜ` for all `j ≤ k` and `R^k = R^{k+1}`, then `R*(Init) ⊆ Badᶜ`. -/
theorem safety_of_functional_fixedPoint {A : Type*} (R : Set (ωSequence A × ωSequence A))
    (Init Bad : ωLanguage A) (k : ℕ)
    (hsafe : ∀ j ≤ k, relImage (relPow R j) Init ⊆ Badᶜ)
    (hfix : relPow R k = relPow R (k + 1)) :
    relImage (relStar R) Init ⊆ Badᶜ := by
  rw [relStar_eq_biUnion_le_of_succ_eq R k hfix]
  rintro y ⟨x, hx, hy⟩
  simp only [Set.mem_iUnion, exists_prop] at hy
  obtain ⟨j, hjk, hxy⟩ := hy
  exact hsafe j hjk ⟨x, hx, hxy⟩

/-- Counterexample to the literal equality `⟦T^k⟧ = ⟦T*⟧` written at `main.tex:1005`:
for the functional `FinNBT 2 2` mapping every input to `1^ω`, `relPow T.rel 2 = relPow T.rel 3`
holds, yet `relPow T.rel 2 ≠ relStar T.rel` (`(0^ω, 0^ω) ∈ relStar T.rel \ relPow T.rel 2`). -/
theorem exists_fixedPoint_relPow_ne_relStar :
    ∃ T : FinNBT 2 2,
      IsFunctionalRel T.rel ∧
      relPow T.rel 2 = relPow T.rel 3 ∧
      relPow T.rel 2 ≠ relStar T.rel := by
  let u1 : VarUpdate (Fin 1) (Fin 2) := fun _ => [Sum.inl 0, Sum.inr 1]
  have hcopy : u1.IsCopyless := by
    intro y₁ y₂ i₁ i₂ x h1 h2
    have hy1 : y₁ = 0 := Subsingleton.elim _ _
    have hy2 : y₂ = 0 := Subsingleton.elim _ _
    subst hy1 hy2
    fin_cases i₁ <;> fin_cases i₂ <;> simp [u1] at h1 h2 ⊢
  have happ : u1.IsAppendOnly 0 := ⟨[Sum.inr 1], rfl⟩
  let T : FinNBT 2 2 :=
    { numStates := 1
      numVars := 1
      outVar := 0
      init := [0]
      accept := [0]
      trans := [(0, 0, u1, 0), (0, 1, u1, 0)]
      copyless := fun tr htr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
        rcases htr with rfl | rfl <;> exact hcopy
      appendOnly := fun tr htr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
        rcases htr with rfl | rfl <;> exact happ }
  let ones : ωSequence (Fin 2) := ⟨fun _ => 1⟩
  let zeros : ωSequence (Fin 2) := ⟨fun _ => 0⟩
  have hT_rel : ∀ w v, (w, v) ∈ T.rel ↔ v = ones := by
    intro w v
    rw [mem_finNBT_rel_iff]
    constructor
    · rintro ⟨ρ, us, _, htr, _, hconv⟩
      have hus : ∀ k, us k = u1 := fun k => by
        have hk := htr k
        simp only [T, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
        rcases hk with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> exact h
      have hrv : ∀ n, runVal us n 0 = List.replicate n (1 : Fin 2) := fun n => by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [runVal_succ, hus n]
          simp [Valuation.apply_var, u1, ih, List.replicate_succ']
      have hconv_ones : ConvergesTo (fun n => runVal us n 0) ones :=
        ⟨fun n => by
           dsimp only; rw [hrv n]
           apply List.ext_getElem
           · simp
           · intro i hi _; simp [ones],
         fun k => ⟨k, by dsimp only; simp [hrv]⟩⟩
      exact hconv.unique hconv_ones
    · rintro rfl
      refine ⟨⟨fun _ => 0⟩, ⟨fun _ => u1⟩, by simp [T], fun k => ?_,
        Filter.Frequently.of_forall (fun _ => by simp [T]), ?_⟩
      · simp only [T, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        generalize w k = c; fin_cases c <;> simp
      · have hrv : ∀ n, runVal ⟨fun _ => u1⟩ n 0 = List.replicate n (1 : Fin 2) := fun n => by
          induction n with
          | zero => rfl
          | succ n ih => simp [runVal_succ, Valuation.apply_var, u1, ih, List.replicate_succ']
        exact ⟨fun n => by
            dsimp only; change runVal ⟨fun _ => u1⟩ n 0 = _; rw [hrv n]
            apply List.ext_getElem
            · simp
            · intro i hi _; simp [ones],
          fun k => ⟨k, by dsimp only; change k ≤ (runVal ⟨fun _ => u1⟩ k 0).length; simp [hrv]⟩⟩
  have hpow : ∀ k ≥ 1, ∀ w v, (w, v) ∈ relPow T.rel k ↔ v = ones := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction d with
    | zero =>
      intro w v
      simp only [relPow_succ, relPow_zero, mem_relComp, mem_relId, exists_eq_left']
      exact hT_rel w v
    | succ d ih =>
      intro w v
      simp only [show 1 + (d + 1) = (1 + d) + 1 by omega, relPow_succ, mem_relComp, ih, hT_rel]
      simp
  refine ⟨T, fun w v₁ v₂ h1 h2 => ((hT_rel w v₁).mp h1).trans ((hT_rel w v₂).mp h2).symm, ?_, ?_⟩
  · ext ⟨w, v⟩; rw [hpow 2 (by omega), hpow 3 (by omega)]
  · intro heq
    have hmem : (zeros, zeros) ∈ relStar T.rel := mem_relStar.mpr ⟨0, rfl⟩
    rw [← heq, hpow 2 (by omega)] at hmem
    have := congrArg (fun s => (s 0).val) hmem
    simp [zeros, ones] at this

/-- Example from `main.tex:1006-1008`: a non-functional `FinNBT` `T` (mapping `0^ω ↦ {1^ω, 2^ω}`
and `1^ω, 2^ω, 3^ω ↦ 3^ω`) whose square `T² = relComp T.rel T.rel` is functional. -/
theorem exists_nonFunctional_nbt_functional_square :
    ∃ T : FinNBT 4 4, ¬ IsFunctionalRel T.rel ∧ IsFunctionalRel (relComp T.rel T.rel) := by
  let uEmit (c : Fin 4) : VarUpdate (Fin 1) (Fin 4) := fun _ => [Sum.inl 0, Sum.inr c]
  have hcopy : ∀ c, (uEmit c).IsCopyless := by
    intro c y₁ y₂ i₁ i₂ x h1 h2
    have hy1 : y₁ = 0 := Subsingleton.elim _ _
    have hy2 : y₂ = 0 := Subsingleton.elim _ _
    subst hy1 hy2
    fin_cases i₁ <;> fin_cases i₂ <;> simp [uEmit] at h1 h2 ⊢
  have happ : ∀ c, (uEmit c).IsAppendOnly 0 := fun c => ⟨[Sum.inr c], rfl⟩
  let T : FinNBT 4 4 :=
    { numStates := 3
      numVars := 1
      outVar := 0
      init := [0, 1, 2]
      accept := [0, 1, 2]
      trans := [(0, 0, uEmit 1, 0), (1, 0, uEmit 2, 1),
                (2, 1, uEmit 3, 2), (2, 2, uEmit 3, 2), (2, 3, uEmit 3, 2)]
      copyless := fun tr htr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
        rcases htr with rfl | rfl | rfl | rfl | rfl <;> exact hcopy _
      appendOnly := fun tr htr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
        rcases htr with rfl | rfl | rfl | rfl | rfl <;> exact happ _ }
  let constSeq (c : Fin 4) : ωSequence (Fin 4) := ⟨fun _ => c⟩
  have hconv_const : ∀ c : Fin 4,
      ConvergesTo (fun n => runVal ⟨fun _ => uEmit c⟩ n 0) (constSeq c) := fun c => by
    have hrv : ∀ n, runVal ⟨fun _ => uEmit c⟩ n 0 = List.replicate n c := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp [runVal_succ, Valuation.apply_var, uEmit, ih, List.replicate_succ']
    exact ⟨fun n => by
        dsimp only; rw [hrv n]
        apply List.ext_getElem
        · simp
        · intro i hi _; simp [constSeq],
      fun k => ⟨k, by dsimp only; simp [hrv]⟩⟩
  have h01 : (constSeq 0, constSeq 1) ∈ T.rel :=
    (mem_finNBT_rel_iff T _ _).mpr ⟨⟨fun _ => 0⟩, ⟨fun _ => uEmit 1⟩, by simp [T], fun _ => by
      simp [T, constSeq], Filter.Frequently.of_forall (fun _ => by simp [T]), hconv_const 1⟩
  have h02 : (constSeq 0, constSeq 2) ∈ T.rel :=
    (mem_finNBT_rel_iff T _ _).mpr ⟨⟨fun _ => 1⟩, ⟨fun _ => uEmit 2⟩, by simp [T], fun _ => by
      simp [T, constSeq], Filter.Frequently.of_forall (fun _ => by simp [T]), hconv_const 2⟩
  have hT_out : ∀ w v, (w, v) ∈ T.rel →
      (v = constSeq 1 ∨ v = constSeq 2 ∨ v = constSeq 3) ∧
      (w 0 ≠ 0 → v = constSeq 3) := by
    intro w v hrel
    obtain ⟨ρ, us, _, htr, _, hconv⟩ := (mem_finNBT_rel_iff T w v).mp hrel
    have hconst_st : ∀ k, ρ k = ρ 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk := htr k
        simp only [T, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
        rcases hk with ⟨h1, _, _, h2⟩ | ⟨h1, _, _, h2⟩ | ⟨h1, _, _, h2⟩ |
          ⟨h1, _, _, h2⟩ | ⟨h1, _, _, h2⟩ <;> rw [← ih, h1, h2]
    have hcase : ∀ (s : Fin 3) (c : Fin 4), ρ 0 = s →
        (∀ k, us k = uEmit c) → v = constSeq c := by
      intro s c _ hus
      have heq : us = ⟨fun _ => uEmit c⟩ := ωSequence.ext fun k => hus k
      rw [heq] at hconv
      exact hconv.unique (hconv_const c)
    have hρ_cases : ρ 0 = 0 ∨ ρ 0 = 1 ∨ ρ 0 = 2 := by
      have hlt : (ρ 0).val < 3 := (ρ 0).isLt
      rcases h : (ρ 0).val with _ | _ | _ | k
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
      · omega
    rcases hρ_cases with hρ0 | hρ0 | hρ0
    · have hus : ∀ k, us k = uEmit 1 := fun k => by
        have hk := htr k; rw [hconst_st k, hρ0] at hk
        simp only [T, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
        rcases hk with ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        all_goals cases h
      have hw0 : w 0 = 0 := by
        have hk := htr 0; rw [hρ0] at hk
        simp only [T, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
        rcases hk with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        all_goals cases h
      have hv := hcase 0 1 hρ0 hus
      exact ⟨Or.inl hv, fun hne => absurd hw0 hne⟩
    · have hus : ∀ k, us k = uEmit 2 := fun k => by
        have hk := htr k; rw [hconst_st k, hρ0] at hk
        simp only [T, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
        rcases hk with ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · cases h
        · exact h
        all_goals cases h
      have hw0 : w 0 = 0 := by
        have hk := htr 0; rw [hρ0] at hk
        simp only [T, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
        rcases hk with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · cases h
        · exact h
        all_goals cases h
      have hv := hcase 1 2 hρ0 hus
      exact ⟨Or.inr (Or.inl hv), fun hne => absurd hw0 hne⟩
    · have hus : ∀ k, us k = uEmit 3 := fun k => by
        have hk := htr k; rw [hconst_st k, hρ0] at hk
        simp only [T, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
        rcases hk with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
        · cases h
        · cases h
        · exact h
        · exact h
        · exact h
      have hv := hcase 2 3 hρ0 hus
      exact ⟨Or.inr (Or.inr hv), fun _ => hv⟩
  refine ⟨T, ?_, ?_⟩
  · intro hf
    have heq := hf (constSeq 0) (constSeq 1) (constSeq 2) h01 h02
    have := congrArg (fun s => (s 0).val) heq
    simp [constSeq] at this
  · intro w v₁ v₂ ⟨y₁, hy₁, hv₁⟩ ⟨y₂, hy₂, hv₂⟩
    have h1 : y₁ 0 ≠ 0 := by
      rcases (hT_out w y₁ hy₁).1 with rfl | rfl | rfl <;> decide
    have h2 : y₂ 0 ≠ 0 := by
      rcases (hT_out w y₂ hy₂).1 with rfl | rfl | rfl <;> decide
    rw [(hT_out y₁ v₁ hv₁).2 h1, (hT_out y₂ v₂ hv₂).2 h2]

/-- Inductive invariant safety rule (`main.tex:1010-1015`):
if `Init ⊆ L`, `R(L) ⊆ L`, and `L ⊆ Badᶜ`, then `R*(Init) ⊆ Badᶜ`. -/
theorem safety_of_inductiveInvariant {A : Type*} (R : Set (ωSequence A × ωSequence A))
    (Init Bad L : ωLanguage A)
    (hinit : Init ⊆ L) (hind : relImage R L ⊆ L) (hsafe : L ⊆ Badᶜ) :
    relImage (relStar R) Init ⊆ Badᶜ := by
  have hpow : ∀ k, relImage (relPow R k) Init ⊆ L := by
    intro k
    induction k with
    | zero =>
      intro y ⟨x, hx, hxy⟩
      simp only [relPow_zero, mem_relId] at hxy
      exact hxy ▸ hinit hx
    | succ k ih =>
      intro z ⟨x, hx, y, hxy, hyz⟩
      exact hind ⟨y, ih ⟨x, hx, hxy⟩, hyz⟩
  rintro y ⟨x, hx, hxy⟩
  rw [mem_relStar] at hxy
  obtain ⟨k, hk⟩ := hxy
  exact hsafe (hpow k ⟨x, hx, hk⟩)

/-- `k`-inductive invariant safety rule (`main.tex:1016-1017`):
if `0 < k`, `R^j(Init) ⊆ L` for all `j < k`, `R^k(L) ⊆ L`, and `L ⊆ Badᶜ`, then
`R*(Init) ⊆ Badᶜ`. -/
theorem safety_of_kInductiveInvariant {A : Type*} (R : Set (ωSequence A × ωSequence A))
    (Init Bad L : ωLanguage A) (k : ℕ) (hk : 0 < k)
    (hbase : ∀ j < k, relImage (relPow R j) Init ⊆ L)
    (hstep : relImage (relPow R k) L ⊆ L)
    (hsafe : L ⊆ Badᶜ) :
    relImage (relStar R) Init ⊆ Badᶜ := by
  have hpow_add : ∀ a b, relPow R (a + b) = relComp (relPow R b) (relPow R a) := by
    intro a b
    induction b with
    | zero =>
      ext ⟨x, y⟩; simp [mem_relComp]
    | succ b ih =>
      ext ⟨x, z⟩
      simp only [← Nat.add_assoc, relPow_succ, ih, mem_relComp]
      constructor
      · rintro ⟨w, ⟨y, h1, h2⟩, h3⟩; exact ⟨y, h1, w, h2, h3⟩
      · rintro ⟨y, h1, w, h2, h3⟩; exact ⟨w, ⟨y, h1, h2⟩, h3⟩
  have hall : ∀ n, relImage (relPow R n) Init ⊆ L := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hlt : n < k
      · exact hbase n hlt
      · have hle : k ≤ n := Nat.not_lt.mp hlt
        have heq : n = (n - k) + k := by omega
        intro z ⟨x, hx, hxz⟩
        rw [heq, hpow_add] at hxz
        obtain ⟨y, hxy, hyz⟩ := hxz
        exact hstep ⟨y, ih (n - k) (by omega) ⟨x, hx, hxy⟩, hyz⟩
  rintro y ⟨x, hx, hxy⟩
  rw [mem_relStar] at hxy
  obtain ⟨n, hn⟩ := hxy
  exact hsafe (hall n ⟨x, hx, hn⟩)

end

end Papers.arxiv_1910_09072
