module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Baumeister, Paul Eichler, Swen Jacobs,
   Mouhammad Sakr, Marcus Völp, "Parameterized Verification of Round-based Distributed
   Algorithms via Extended Threshold Automata", arXiv:2406.19880,
   https://arxiv.org/abs/2406.19880. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Order.WellQuasiOrder
public import Papers.arxiv_2406_19880.Defs

import Mathlib.Data.Finset.Image
import Mathlib.Order.Antichain
import Mathlib.Order.WellFoundedSet

/-!
# Well-Structured Transition Systems and Abstract Counter Systems

This module formalizes Section 5.1 (well-structured transition systems), Section 5.2 (Abstract
Counter Systems as WSTS: Lemma `lem:abcsWSTS`, Lemma `lem:predbasis`, `BasisTrans`, and
Corollary `cor:compStatesPred`), and the `(0, 1)`-WSTS order `≲^z` of Appendix C
(`apx:zcscover`) from Baumeister et al., `arXiv:2406.19880`.

## Main definitions

* `IsBasis`, `minBasis`, `Compatible`, `StronglyCompatible`, `IsWSTS`, `pred`,
  `HasEffectivePredBasis`: WSTS theory built on `Cslib.LTS`, `Mathlib.Order.WellQuasiOrder`,
  `Mathlib.Order.UpperLower.Closure`, and `Mathlib.Order.Minimal`.
* `predCounter`, `basisTrans`, `cPredBasis`: Computable predecessor-basis transitions and
  predecessor basis for `ACS(Ā)`.

## Main results

* `wqo_ascending_upperSet_stabilizes`: Every ascending chain of upward-closed sets in a WQO
  eventually stabilizes (Finkel & Schnoebelen 2001).
* `wqo_minBasis_finite`, `wqo_minBasis_isBasis`: Every upward-closed set in a well-quasi-ordered
  partial order has a unique finite minimal basis.
* `lem_abcs_wsts`: Lemma 3 (`lem:abcsWSTS`), `(ACS(Ā), ≲)` is a (strongly compatible) WSTS.
* `lem_predbasis`: Lemma 4 (`lem:predbasis`), `(ACS(Ā), ≲)` has an effective `pred`-basis
  realized by the computable function `cPredBasis`.
* `cor_compStatesPred`: Corollary 1 (`cor:compStatesPred`), comparable target states have the
  same incoming rule sets in `basisTrans`.
* `zcs_wsts`: `(ZCS(Ā), ≲^z)` is a finite-state strongly compatible WSTS (Appendix C).
-/

public section

namespace Papers.arxiv_2406_19880

universe u v w

/-! ### General WSTS Theory (`sec:checking-coverability`, Section 5.1) -/

/-- `B` is a basis of `R` if `↑B = R` (Section 5.1). -/
def IsBasis {S : Type u} [Preorder S] (B R : Set S) : Prop :=
  (upperClosure B : Set S) = R

theorem isBasis_iff {S : Type u} [Preorder S] {B R : Set S} :
    IsBasis B R ↔ (upperClosure B : Set S) = R :=
  Iff.rfl

/-- The set of minimal elements of `R`, i.e., `minBasis(R)` (Section 5.1). -/
def minBasis {S : Type u} [LE S] (R : Set S) : Set S :=
  { s | Minimal (· ∈ R) s }

theorem mem_minBasis_iff {S : Type u} [LE S] {R : Set S} {s : S} :
    s ∈ minBasis R ↔ Minimal (· ∈ R) s :=
  Iff.rfl

/-- Compatibility of a preorder with an LTS (Section 5.1): single transitions from `s` are
simulated by multistep paths from any `s_x ≥ s`. -/
def Compatible {S : Type u} {Lab : Type v} (lts : Cslib.LTS S Lab) [Preorder S] : Prop :=
  ∀ s s' sx : S, lts.UnlabelledTr s s' → s ≤ sx → ∃ sx' : S, s' ≤ sx' ∧ lts.CanReach sx sx'

/-- Strong compatibility: single transitions from `s` with label `r` are simulated by single
transitions from any `s_x ≥ s` with the same label `r`. -/
def StronglyCompatible {S : Type u} {Lab : Type v} (lts : Cslib.LTS S Lab) [Preorder S] : Prop :=
  ∀ s r s' sx, lts.Tr s r s' → s ≤ sx → ∃ sx' : S, s' ≤ sx' ∧ lts.Tr sx r sx'

theorem StronglyCompatible.compatible {S : Type u} {Lab : Type v}
    {lts : Cslib.LTS S Lab} [Preorder S] (h : StronglyCompatible lts) : Compatible lts := by
  intro s s' sx ⟨r, htr⟩ hle
  obtain ⟨sx', hle', htr'⟩ := h s r s' sx htr hle
  exact ⟨sx', hle', [r], .single _ htr'⟩

/-- A well-structured transition system `(M, ≤)` (Section 5.1). -/
def IsWSTS {S : Type u} {Lab : Type v} (lts : Cslib.LTS S Lab) [Preorder S] : Prop :=
  WellQuasiOrderedLE S ∧ Compatible lts

/-- Immediate predecessors `pred(R)` of a state set `R` (Section 5.1). -/
def pred {S : Type u} {Lab : Type v} (lts : Cslib.LTS S Lab) (R : Set S) : Set S :=
  { s | ∃ s' ∈ R, lts.UnlabelledTr s s' }

theorem mem_pred_iff {S : Type u} {Lab : Type v} {lts : Cslib.LTS S Lab} {R : Set S} {s : S} :
    s ∈ pred lts R ↔ ∃ s' ∈ R, ∃ r : Lab, lts.Tr s r s' :=
  Iff.rfl

theorem isUpperSet_pred_of_stronglyCompatible {S : Type u} {Lab : Type v}
    {lts : Cslib.LTS S Lab} [Preorder S] (hcomp : StronglyCompatible lts)
    {R : Set S} (hR : IsUpperSet R) : IsUpperSet (pred lts R) := by
  intro s₁ s₂ hle ⟨s₁', hs₁', r, htr⟩
  obtain ⟨s₂', hle', htr'⟩ := hcomp s₁ r s₁' s₂ htr hle
  exact ⟨s₂', hR hle' hs₁', r, htr'⟩

/-- Effective `pred`-basis property: existence of a function mapping every finite set `E` to a
finite basis of `pred(↑E)` (Section 5.1). -/
def HasEffectivePredBasis {S : Type u} {Lab : Type v}
    (lts : Cslib.LTS S Lab) [Preorder S] : Prop :=
  ∃ f : Finset S → Finset S,
    ∀ E : Finset S, IsBasis (f E : Set S) (pred lts (upperClosure (E : Set S) : Set S))

/-- Every ascending sequence of upward-closed sets in a WQO eventually stabilizes
(Finkel & Schnoebelen 2001; used in Lemma `lem:ConstructCE`). -/
theorem wqo_ascending_upperSet_stabilizes {S : Type u} [Preorder S] [WellQuasiOrderedLE S]
    (U : ℕ → Set S) (hmono : ∀ i, U i ⊆ U (i + 1)) (hup : ∀ i, IsUpperSet (U i)) :
    ∃ N : ℕ, ∀ i ≥ N, U i = U N := by
  have hmono_le : ∀ {i j}, i ≤ j → U i ⊆ U j := by
    intro i j hij
    induction hij with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact ih.trans (hmono k)
  by_contra hnot
  push Not at hnot
  have hstep : ∀ k : ℕ, ∃ i ≥ k, (U (i + 1) \ U i).Nonempty := by
    intro k
    obtain ⟨j, hkj, hne⟩ := hnot k
    have hnot_sub : ¬ U j ⊆ U k := fun h => hne (Set.Subset.antisymm h (hmono_le hkj))
    by_contra hall
    push Not at hall
    have heq : ∀ n ≥ k, U n ⊆ U k := by
      intro n hn
      induction hn with
      | refl => exact Set.Subset.rfl
      | @step m hkm ih =>
        exact (Set.sdiff_eq_empty.mp (hall m hkm)).trans ih
    exact hnot_sub (heq j hkj)
  classical
  let nextIdx : ℕ → ℕ := fun k => (hstep k).choose
  have hnext_ge : ∀ k, k ≤ nextIdx k := fun k => (hstep k).choose_spec.1
  have hnext_ne : ∀ k, (U (nextIdx k + 1) \ U (nextIdx k)).Nonempty :=
    fun k => (hstep k).choose_spec.2
  let idx : ℕ → ℕ := Nat.rec (nextIdx 0) (fun _ prev => nextIdx (prev + 1))
  have hidx_strict : ∀ m n, m < n → idx m + 1 ≤ idx n := by
    intro m n hmn
    induction hmn with
    | refl => exact hnext_ge (idx m + 1)
    | @step k _ ih => exact le_trans ih (le_trans (Nat.le_succ _) (hnext_ge (idx k + 1)))
  let x : ℕ → S := fun n => (hnext_ne (if n = 0 then 0 else idx (n - 1) + 1)).some
  have hx_mem : ∀ n, x n ∈ U (idx n + 1) \ U (idx n) := by
    intro n
    cases n with
    | zero => exact (hnext_ne 0).some_mem
    | succ k => exact (hnext_ne (idx k + 1)).some_mem
  obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le x
  have hxm : x m ∈ U (idx m + 1) := (hx_mem m).1
  have hxn_not : x n ∉ U (idx n) := (hx_mem n).2
  have hxm_in_n : x m ∈ U (idx n) := hmono_le (hidx_strict m n hmn) hxm
  exact hxn_not (hup (idx n) hle hxm_in_n)

/-- In a well-quasi-ordered partial order, `minBasis R` is finite for every set `R`. -/
theorem wqo_minBasis_finite {S : Type u} [PartialOrder S] [WellQuasiOrderedLE S] (R : Set S) :
    (minBasis R).Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro a ha b hb hab hle
  exact hab (le_antisymm hle (hb.2 ha.1 hle))

/-- In a well-quasi-ordered partial order, every element of `R` lies above a minimal element of `R`,
so `minBasis R` is a basis of any upward-closed set `R` (Section 5.1). -/
theorem wqo_minBasis_isBasis {S : Type u} [PartialOrder S] [WellQuasiOrderedLE S]
    {R : Set S} (hR : IsUpperSet R) : IsBasis (minBasis R) R := by
  rw [isBasis_iff]
  ext x
  rw [SetLike.mem_coe, mem_upperClosure]
  constructor
  · rintro ⟨m, hm, hmx⟩
    exact hR hmx hm.1
  · intro hx
    have hwf : WellFounded (· < · : S → S → Prop) := wellFounded_lt
    obtain ⟨m, hmR, hmin⟩ := hwf.has_min { y ∈ R | y ≤ x } ⟨x, hx, le_rfl⟩
    refine ⟨m, ⟨hmR.1, fun y hyR hym => ?_⟩, hmR.2⟩
    by_contra hnot
    have hlt : y < m := lt_of_le_not_ge hym hnot
    exact hmin y ⟨hyR, le_trans hym hmR.2⟩ hlt

/-- Uniqueness of the minimal basis: every basis `B` of `R` contains `minBasis R`. -/
theorem minBasis_subset_of_isBasis {S : Type u} [PartialOrder S] {B R : Set S}
    (hB : IsBasis B R) : minBasis R ⊆ B := by
  intro m hm
  have hmR : m ∈ (upperClosure B : Set S) := (isBasis_iff.mp hB).symm ▸ hm.1
  obtain ⟨b, hbB, hbm⟩ := mem_upperClosure.mp hmR
  have hbR : b ∈ R := by
    rw [← isBasis_iff.mp hB]
    exact subset_upperClosure hbB
  have hmb : m ≤ b := hm.2 hbR hbm
  exact (le_antisymm hbm hmb) ▸ hbB

/-! ### Abstract Counter Systems as WSTS (`sec:acsWSTS`: Lemmas 3, 4, Corollary 1) -/

/-- **Dickson's lemma for abstract configurations**: `(AbsConfig L Γ d, ≲)` is well-quasi-ordered
whenever `L` and `Γ` are finite (`lem:abcsWSTS`). -/
instance instWellQuasiOrderedLEAbsConfig {L : Type u} {Γ : Type v} {d : ℕ}
    [Finite L] [Finite Γ] : WellQuasiOrderedLE (AbsConfig L Γ d) where
  wqo := by
    classical
    have _ : Fintype Γ := Fintype.ofFinite Γ
    intro f
    have h1 : WellQuasiOrdered (· ≤ · : (L → ℕ) → (L → ℕ) → Prop) := wellQuasiOrdered_le
    have h2 : WellQuasiOrdered (· = · : (Γ → Fin (d + 2)) → (Γ → Fin (d + 2)) → Prop) :=
      Finite.wellQuasiOrdered (· = ·)
    have hprod := h1.prod h2
    obtain ⟨m, n, hmn, hkle, hgeq⟩ := hprod (fun i => ((f i).k, (f i).g))
    exact ⟨m, n, hmn, AbsConfig.le_iff.mpr ⟨hkle, hgeq⟩⟩

/-- Strong compatibility of `≲` with `ACS(Ā)` (proof of Lemma 3 `lem:abcsWSTS`). -/
theorem absCounterSystem_stronglyCompatible {L : Type u} {Γ : Type v} {d : ℕ}
    [DecidableEq L] [DecidableEq Γ] (A : AbsThresholdAutomaton L Γ d) :
    StronglyCompatible (absCounterSystem A) := by
  intro σ₁ r σ₁' σ₂ htr hle
  obtain ⟨hrmem, hck, hguard, hsh⟩ := absCounterSystem_tr_iff.mp htr
  obtain ⟨hkle, hgeq⟩ := AbsConfig.le_iff.mp hle
  obtain ⟨k₂', hck₂, hkle'⟩ := counterStep_mono hck hkle
  refine ⟨⟨k₂', σ₁'.g⟩, AbsConfig.le_iff.mpr ⟨hkle', rfl⟩, ?_⟩
  rw [absCounterSystem_tr_iff]
  exact ⟨hrmem, hck₂, hgeq ▸ hguard, hgeq ▸ hsh⟩

/-- **Lemma 3 (`lem:abcsWSTS`)**: `(ACS(Ā), ≲)` is a well-structured transition system. -/
theorem lem_abcs_wsts {L : Type u} {Γ : Type v} {d : ℕ}
    [Finite L] [DecidableEq L] [Finite Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) :
    IsWSTS (absCounterSystem A) :=
  ⟨inferInstance, (absCounterSystem_stronglyCompatible A).compatible⟩

/-- Minimal predecessor counter vector of `k'` along rule `fromLoc → toLoc` (Lemma 4). -/
@[expose]
def predCounter {L : Type u} [DecidableEq L] (k' : L → ℕ) (fromLoc toLoc : L) : L → ℕ :=
  if k' toLoc = 0 then
    fun l => k' l + (if l = fromLoc then 1 else 0)
  else
    fun l => k' l + (if l = fromLoc then 1 else 0) - (if l = toLoc then 1 else 0)

theorem counterStep_predCounter_zero {L : Type u} [DecidableEq L]
    {k' : L → ℕ} {l₁ l₂ : L} (h0 : k' l₂ = 0) :
    counterStep (predCounter k' l₁ l₂) (fun l => k' l + if l = l₂ then 1 else 0) l₁ l₂ := by
  rw [counterStep_iff]
  refine ⟨?_, fun l => ?_⟩
  · simp [predCounter, h0]
  · simp only [predCounter, h0, ↓reduceIte]
    omega

theorem counterStep_predCounter_pos {L : Type u} [DecidableEq L]
    {k' : L → ℕ} {l₁ l₂ : L} (hpos : k' l₂ ≠ 0) :
    counterStep (predCounter k' l₁ l₂) k' l₁ l₂ := by
  rw [counterStep_iff]
  refine ⟨?_, fun l => ?_⟩
  · simp only [predCounter, hpos, ↓reduceIte]
    by_cases h12 : l₁ = l₂
    · rw [h12]; simp; omega
    · simp [h12]
  · simp only [predCounter, hpos, ↓reduceIte]
    by_cases hfl : l = l₁
    · rw [hfl]
      by_cases htl : l₁ = l₂
      · rw [htl]; simp
      · simp [htl]
    · by_cases htl : l = l₂
      · rw [htl] at hfl ⊢; simp [hfl]; omega
      · simp [hfl, htl]

theorem counterStep_eq_predCounter {L : Type u} [DecidableEq L]
    {k k' : L → ℕ} {l₁ l₂ : L} (hstep : counterStep k k' l₁ l₂) :
    k' l₂ ≠ 0 ∧ k = predCounter k' l₁ l₂ := by
  obtain ⟨h1, heq⟩ := counterStep_iff.mp hstep
  have hto : k' l₂ ≠ 0 := by
    have h := heq l₂
    by_cases h12 : l₂ = l₁
    · rw [h12] at h ⊢; simp at h; omega
    · simp [h12] at h; omega
  refine ⟨hto, funext fun l => ?_⟩
  have hl := heq l
  simp only [predCounter, hto, ↓reduceIte]
  by_cases hfl : l = l₁
  · rw [hfl] at hl ⊢
    by_cases htl : l₁ = l₂
    · rw [htl] at hl ⊢; simp at hl ⊢; omega
    · simp [htl] at hl ⊢; omega
  · by_cases htl : l = l₂
    · rw [htl] at hfl hl ⊢; simp [hfl] at hl ⊢; omega
    · simp [hfl, htl] at hl ⊢; omega

/-- Computable finite set `BasisTrans(E') ⊆ Σ̄ × ℛ̄ × Σ̄` (Section 5.2, lines 786–795). -/
def basisTrans {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (E : Finset (AbsConfig L Γ d)) :
    Finset (AbsConfig L Γ d × AbsRule L Γ d × AbsConfig L Γ d) :=
  E.biUnion fun σ' =>
    A.rules.biUnion fun r =>
      ((Finset.univ : Finset (Γ → Fin (d + 2))).filter fun g =>
          AbsGuard.eval r.guard g ∧ absSharedStep r g σ'.g).image fun g =>
        (⟨predCounter σ'.k r.fromLoc r.toLoc, g⟩, r, σ')

/-- Characterization of `basisTrans A E` matching the definition in Section 5.2. -/
theorem mem_basisTrans_iff {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {E : Finset (AbsConfig L Γ d)}
    {σ σ' : AbsConfig L Γ d} {r : AbsRule L Γ d} :
    (σ, r, σ') ∈ basisTrans A E ↔
      σ' ∈ E ∧ r ∈ A.rules ∧
      ((absCounterSystem A).Tr σ r σ' ∨
        ((absCounterSystem A).Tr σ r
          ⟨fun l => σ'.k l + if l = r.toLoc then 1 else 0, σ'.g⟩ ∧ σ'.k r.toLoc = 0)) := by
  simp only [basisTrans, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨σ'', hσ'', r', hr', g, ⟨hguard, hsh⟩, hσ, rfl, rfl⟩
    refine ⟨hσ'', hr', ?_⟩
    by_cases h0 : σ''.k r'.toLoc = 0
    · right
      refine ⟨?_, h0⟩
      rw [absCounterSystem_tr_iff]
      refine ⟨hr', ?_, ?_, ?_⟩
      · rw [← hσ]; exact counterStep_predCounter_zero h0
      · rw [← hσ]; exact hguard
      · rw [← hσ]; exact hsh
    · left
      rw [absCounterSystem_tr_iff]
      refine ⟨hr', ?_, ?_, ?_⟩
      · rw [← hσ]; exact counterStep_predCounter_pos h0
      · rw [← hσ]; exact hguard
      · rw [← hσ]; exact hsh
  · rintro ⟨hσ', hrmem, htr | ⟨htr, h0⟩⟩
    · obtain ⟨_, hck, hguard, hsh⟩ := absCounterSystem_tr_iff.mp htr
      obtain ⟨_, hkeq⟩ := counterStep_eq_predCounter hck
      refine ⟨σ', hσ', r, hrmem, σ.g, ⟨hguard, hsh⟩, ?_, rfl, rfl⟩
      ext l <;> simp [hkeq]
    · obtain ⟨_, hck, hguard, hsh⟩ := absCounterSystem_tr_iff.mp htr
      obtain ⟨_, hkeq⟩ := counterStep_eq_predCounter hck
      have hpred : predCounter (fun l => σ'.k l + if l = r.toLoc then 1 else 0)
          r.fromLoc r.toLoc = predCounter σ'.k r.fromLoc r.toLoc := by
        funext l
        simp only [predCounter, h0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        split_ifs <;> omega
      refine ⟨σ', hσ', r, hrmem, σ.g, ⟨hguard, hsh⟩, ?_, rfl, rfl⟩
      ext l
      · simp [hkeq, hpred]
      · rfl

/-- Computable predecessor basis `CPredBasis(E')` (Lemma 4 `lem:predbasis`). -/
def cPredBasis {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (E : Finset (AbsConfig L Γ d)) :
    Finset (AbsConfig L Γ d) :=
  (basisTrans A E).image Prod.fst

theorem mem_cPredBasis_iff {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {E : Finset (AbsConfig L Γ d)} {σ : AbsConfig L Γ d} :
    σ ∈ cPredBasis A E ↔ ∃ r σ', (σ, r, σ') ∈ basisTrans A E := by
  simp only [cPredBasis, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨a, r, σ', hmem, rfl⟩; exact ⟨r, σ', hmem⟩
  · rintro ⟨r, σ', hmem⟩; exact ⟨σ, r, σ', hmem, rfl⟩

/-- Key backward-step lemma for both Lemma 4 (`lem:predbasis`) and Lemma 5 (`lem:ConstructCE`):
for any transition `σ₁ →_r σ₁'` with `σ₂' ≤ σ₁'` and `σ₂' ∈ E`, there exists `σ₂ ≤ σ₁` with
`(σ₂, r, σ₂') ∈ basisTrans A E`. -/
theorem exists_basisTrans_le {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} {E : Finset (AbsConfig L Γ d)}
    {σ₁ σ₁' σ₂' : AbsConfig L Γ d} {r : AbsRule L Γ d}
    (htr : (absCounterSystem A).Tr σ₁ r σ₁') (hσ₂' : σ₂' ∈ E) (hle : σ₂' ≤ σ₁') :
    ∃ σ₂ : AbsConfig L Γ d, (σ₂, r, σ₂') ∈ basisTrans A E ∧ σ₂ ≤ σ₁ := by
  obtain ⟨hrmem, hck, hguard, hsh⟩ := absCounterSystem_tr_iff.mp htr
  obtain ⟨hk1from, hk1eq⟩ := counterStep_iff.mp hck
  obtain ⟨hkle, hgeq⟩ := AbsConfig.le_iff.mp hle
  let σ₂ : AbsConfig L Γ d := ⟨predCounter σ₂'.k r.fromLoc r.toLoc, σ₁.g⟩
  refine ⟨σ₂, ?_, ?_⟩
  · rw [mem_basisTrans_iff]
    refine ⟨hσ₂', hrmem, ?_⟩
    by_cases h0 : σ₂'.k r.toLoc = 0
    · right
      refine ⟨?_, h0⟩
      rw [absCounterSystem_tr_iff]
      exact ⟨hrmem, counterStep_predCounter_zero h0, hguard, hgeq.symm ▸ hsh⟩
    · left
      rw [absCounterSystem_tr_iff]
      exact ⟨hrmem, counterStep_predCounter_pos h0, hguard, hgeq.symm ▸ hsh⟩
  · rw [AbsConfig.le_iff]
    refine ⟨fun l => ?_, rfl⟩
    change predCounter σ₂'.k r.fromLoc r.toLoc l ≤ σ₁.k l
    have hl1 := hk1eq l
    have hle_l := hkle l
    by_cases h0 : σ₂'.k r.toLoc = 0
    · simp only [predCounter, h0, ↓reduceIte]
      by_cases hfl : l = r.fromLoc
      · rw [hfl] at hl1 hle_l ⊢
        by_cases htl : r.fromLoc = r.toLoc
        · rw [htl] at hk1from ⊢; rw [h0]; simp; omega
        · simp [htl] at hl1 ⊢; omega
      · by_cases htl : l = r.toLoc
        · rw [htl] at hfl ⊢; rw [h0]; simp [hfl]
        · simp [hfl, htl] at hl1 ⊢; omega
    · simp only [predCounter, h0, ↓reduceIte]
      by_cases hfl : l = r.fromLoc
      · rw [hfl] at hl1 hle_l ⊢
        by_cases htl : r.fromLoc = r.toLoc
        · rw [htl] at hl1 hle_l ⊢; simp at hl1 ⊢; omega
        · simp [htl] at hl1 ⊢; omega
      · by_cases htl : l = r.toLoc
        · rw [htl] at hfl hl1 hle_l ⊢; simp [hfl] at hl1 ⊢; omega
        · simp [hfl, htl] at hl1 ⊢; omega

/-- `CPredBasis(E') ⊆ pred(↑E')` (first inclusion of Lemma 4). -/
theorem cPredBasis_subset_pred {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (E : Finset (AbsConfig L Γ d)) :
    (cPredBasis A E : Set (AbsConfig L Γ d)) ⊆
      pred (absCounterSystem A) (upperClosure (E : Set (AbsConfig L Γ d)) : Set _) := by
  intro σ hσ
  obtain ⟨r, σ', hmem⟩ := mem_cPredBasis_iff.mp hσ
  obtain ⟨hσ', _, htr | ⟨htr, _⟩⟩ := mem_basisTrans_iff.mp hmem
  · exact ⟨σ', subset_upperClosure hσ', r, htr⟩
  · refine ⟨⟨fun l => σ'.k l + if l = r.toLoc then 1 else 0, σ'.g⟩, ?_, r, htr⟩
    exact mem_upperClosure.mpr ⟨σ', hσ', AbsConfig.le_iff.mpr ⟨fun l => Nat.le_add_right _ _, rfl⟩⟩

/-- `CPredBasis(E')` is a finite basis of `pred(↑E')` (`↑CPredBasis(E') = pred(↑E')`). -/
theorem cPredBasis_isBasis {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (E : Finset (AbsConfig L Γ d)) :
    IsBasis (cPredBasis A E : Set (AbsConfig L Γ d))
      (pred (absCounterSystem A) (upperClosure (E : Set (AbsConfig L Γ d)) : Set _)) := by
  rw [isBasis_iff]
  apply Set.Subset.antisymm
  · exact upperClosure_min (cPredBasis_subset_pred A E)
      (isUpperSet_pred_of_stronglyCompatible (absCounterSystem_stronglyCompatible A)
        (upperClosure (E : Set (AbsConfig L Γ d))).upper)
  · intro σ₁ ⟨σ₁', hσ₁', r, htr⟩
    obtain ⟨σ₂', hσ₂', hle'⟩ := mem_upperClosure.mp hσ₁'
    obtain ⟨σ₂, hmem, hle⟩ := exists_basisTrans_le htr hσ₂' hle'
    exact mem_upperClosure.mpr ⟨σ₂, mem_cPredBasis_iff.mpr ⟨r, σ₂', hmem⟩, hle⟩

/-- `minBasis(pred(↑E')) ⊆ CPredBasis(E')` (proof of Lemma 4). -/
theorem minBasis_subset_cPredBasis {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) (E : Finset (AbsConfig L Γ d)) :
    minBasis (pred (absCounterSystem A) (upperClosure (E : Set (AbsConfig L Γ d)) : Set _)) ⊆
      (cPredBasis A E : Set (AbsConfig L Γ d)) :=
  minBasis_subset_of_isBasis (cPredBasis_isBasis A E)

/-- **Lemma 4 (`lem:predbasis`)**: The WSTS `(ACS(Ā), ≲)` has an effective `pred`-basis. -/
theorem lem_predbasis {L : Type u} {Γ : Type v} {d : ℕ}
    [Finite L] [DecidableEq L] [Finite Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) :
    HasEffectivePredBasis (absCounterSystem A) := by
  have _ : Fintype L := Fintype.ofFinite L
  have _ : Fintype Γ := Fintype.ofFinite Γ
  exact ⟨cPredBasis A, cPredBasis_isBasis A⟩

/-- **Corollary 1 (`cor:compStatesPred`)**: Comparable target configurations `σ'₁ ≲ σ'₂` admit
exactly the same set of incoming rules in `BasisTrans`. -/
theorem cor_compStatesPred {L : Type u} {Γ : Type v} {d : ℕ}
    [Fintype L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) {σ₁' σ₂' : AbsConfig L Γ d} (hle : σ₁' ≤ σ₂') :
    { r : AbsRule L Γ d | ∃ σ₁, (σ₁, r, σ₁') ∈ basisTrans A {σ₁'} } =
    { r : AbsRule L Γ d | ∃ σ₂, (σ₂, r, σ₂') ∈ basisTrans A {σ₂'} } := by
  have hg : σ₁'.g = σ₂'.g := (AbsConfig.le_iff.mp hle).2
  have hchar : ∀ (σ' : AbsConfig L Γ d) (r : AbsRule L Γ d),
      (∃ σ, (σ, r, σ') ∈ basisTrans A {σ'}) ↔
        r ∈ A.rules ∧ ∃ g : Γ → Fin (d + 2), AbsGuard.eval r.guard g ∧ absSharedStep r g σ'.g := by
    intro σ' r
    simp only [basisTrans, Finset.singleton_biUnion, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨σ, r', hr', g, ⟨hguard, hsh⟩, _, rfl, _⟩
      exact ⟨hr', g, hguard, hsh⟩
    · rintro ⟨hr, g, hguard, hsh⟩
      exact ⟨⟨predCounter σ'.k r.fromLoc r.toLoc, g⟩, r, hr, g, ⟨hguard, hsh⟩, rfl, rfl, trivial⟩
  ext r
  simp only [Set.mem_ofPred_eq, hchar, hg]

/-! ### Appendix C: `(ZCS(Ā), ≲^z)` as a Finite-State WSTS (`apx:zcscover`) -/

/-- `(ZConfig L Γ d, ≲^z)` is well-quasi-ordered (being finite). -/
instance instWellQuasiOrderedLEZConfig {L : Type u} {Γ : Type v} {d : ℕ}
    [Finite L] [Finite Γ] :
    WellQuasiOrderedLE (ZConfig L Γ d) := by
  classical
  have _ : Fintype L := Fintype.ofFinite L
  have _ : Fintype Γ := Fintype.ofFinite Γ
  exact Finite.to_wellQuasiOrderedLE

/-- Strong compatibility of `≲^z` with `ZCS(Ā)` (Appendix C `apx:zcscover`). -/
theorem zCounterSystem_stronglyCompatible {L : Type u} {Γ : Type v} {d : ℕ}
    [DecidableEq Γ] (A : AbsThresholdAutomaton L Γ d) :
    StronglyCompatible (zCounterSystem A) := by
  classical
  intro z₁ r z₁' z₂ htr hle
  obtain ⟨hrmem, ⟨hfrom, hto, hother⟩, hguard, hsh⟩ := zCounterSystem_tr_iff.mp htr
  obtain ⟨hkle, hgeq⟩ := ZConfig.le_iff.mp hle
  let k₂' : L → Bool := fun l =>
    if l = r.toLoc then true
    else if l = r.fromLoc then z₁'.k r.fromLoc
    else z₂.k l
  refine ⟨⟨k₂', z₁'.g⟩, ZConfig.le_iff.mpr ⟨fun l => ?_, rfl⟩, ?_⟩
  · dsimp only [k₂']
    by_cases htl : l = r.toLoc
    · subst htl; simp [hto]
    · by_cases hfl : l = r.fromLoc
      · subst hfl; simp [htl]
      · simp [htl, hfl, hother l hfl htl, hkle l]
  · rw [zCounterSystem_tr_iff]
    refine ⟨hrmem, ⟨?_, ?_, fun l hfl htl => ?_⟩, hgeq ▸ hguard, hgeq ▸ hsh⟩
    · have h := hkle r.fromLoc
      rw [hfrom] at h
      cases hz : z₂.k r.fromLoc
      · rw [hz] at h; exact absurd h (by decide)
      · rfl
    · simp [k₂']
    · simp [k₂', htl, hfl]

/-- `(ZCS(Ā), ≲^z)` is a well-structured transition system (Appendix C `apx:zcscover`). -/
theorem zcs_wsts {L : Type u} {Γ : Type v} {d : ℕ}
    [Finite L] [Finite Γ] [DecidableEq Γ]
    (A : AbsThresholdAutomaton L Γ d) :
    IsWSTS (zCounterSystem A) :=
  ⟨inferInstance, (zCounterSystem_stronglyCompatible A).compatible⟩

end Papers.arxiv_2406_19880
