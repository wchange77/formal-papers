module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Borrill, "Lamport's Arrow of Time: The
   Category Mistake in Logical Clocks", arXiv:2602.21730, https://arxiv.org/abs/2602.21730.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Distributed.FLP.Impossibility
public import Cslib.Computability.Languages.SafetyLiveness
public import CslibFrontier.Probability.MutualInformation
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Ring

/-!
# Mutual Information Symmetry, TLA+ Forward Semantics, and FLP Impossibility

This module formalizes the information-theoretic, temporal-logic, and distributed-impossibility
results referenced in §4 (`eq:mutual`, `main.tex:317-325`), §5 (`sec:tla`, `main.tex:337-405`),
and §6 (`sec:impossibility`, `main.tex:409-430`) of Paul Borrill, *"Lamport's Arrow of Time: The
Category Mistake in Logical Clocks"* (`arXiv:2602.21730`).

## Main definitions

* `Papers.arxiv_2602_21730.Always`, `Papers.arxiv_2602_21730.Eventually`,
  `Papers.arxiv_2602_21730.LeadsTo`: forward-only TLA+ temporal operators (`□ P`, `◇ P`,
  `P ⇝ Q`) on `Cslib.ωSequence σ`.
* `Papers.arxiv_2602_21730.IsStutterExpansion`: forward finite-repetition stuttering relation on
  infinite behaviors `Cslib.ωSequence σ`.
* `Papers.arxiv_2602_21730.WeakFairness`, `Papers.arxiv_2602_21730.StrongFairness`:
  forward-looking TLA+ weak and strong fairness conditions (`WF`, `SF`).

## Main results

* `Papers.arxiv_2602_21730.mutualInfo_symm` and
  `Papers.arxiv_2602_21730.mutualInfo_map_symm` (`eq:mutual`): symmetry of Shannon mutual
  information `I(X; Y) = I(Y; X)` on finite `PMF`s, with concrete witness
  `Papers.arxiv_2602_21730.mutualInfo_correlated_bool_eq_one`.
* `Papers.arxiv_2602_21730.isStutterExpansion_always_state_iff`,
  `Papers.arxiv_2602_21730.isStutterExpansion_eventually_state_iff`, and
  `Papers.arxiv_2602_21730.stutter_non_reversible`: stuttering preserves forward state
  properties and is idempotent/transitive, yet does not permit revisiting prior states.
* `Papers.arxiv_2602_21730.safety_liveness_decomposition`: 1:1 recall of the Alpern--Schneider
  safety/liveness decomposition (`Cslib.ωLanguage.exists_safetyLivenessDecomposition`).
* `Papers.arxiv_2602_21730.strongFairness_imp_weakFairness` and
  `Papers.arxiv_2602_21730.exists_weakFair_not_strongFair`: hierarchy and strict separation of
  strong and weak fairness.
* `Papers.arxiv_2602_21730.flp_impossibility_one` and
  `Papers.arxiv_2602_21730.flp_impossibility`: 1:1 recalls of the FLP asynchronous consensus
  impossibility theorem from `Cslib.Computability.Distributed.FLP.Impossibility`.
-/

public section

namespace Papers.arxiv_2602_21730

open Cslib
open Cslib.Probability

universe u v w

/-! ### §4 Equation (2) (`eq:mutual`): Symmetry of Shannon mutual information -/

/-- **Equation (2) (`eq:mutual`, `main.tex:318-321`)**: Shannon mutual information is symmetric:
`I(X; Y) = I(Y; X)` for every joint distribution `joint : PMF (α × β)` on finite spaces. -/
theorem mutualInfo_symm {α : Type u} {β : Type v} [Finite α] [Finite β]
    (joint : PMF (α × β)) :
    PMF.mutualInfo (joint.map Prod.swap) = PMF.mutualInfo joint := by
  have hswap_eq : joint.map Prod.swap = joint.map (fun p : α × β ↦ (p.2, p.1)) := rfl
  have hid : joint = joint.map (fun p : α × β ↦ (p.1, p.2)) := (PMF.map_id joint).symm
  have hswap_inj : Function.Injective (Prod.swap : α × β → β × α) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  have hswap_ent : PMF.entropy (joint.map (fun p : α × β ↦ (p.2, p.1))) =
      PMF.entropy (joint.map (fun p : α × β ↦ (p.1, p.2))) := by
    rw [← hid]
    exact PMF.entropy_map_of_injective joint hswap_inj
  rw [hswap_eq, PMF.mutualInfo_map]
  conv_rhs => rw [hid, PMF.mutualInfo_map]
  rw [hswap_ent]
  ring

/-- **Equation (2) (`eq:mutual`, `main.tex:318-321`)** for two random variables `X`, `Y` defined on
a common probability space `ν : PMF Ω`: `I(X; Y) = I(Y; X)`. -/
theorem mutualInfo_map_symm {Ω : Type w} {α : Type u} {β : Type v} [Finite α] [Finite β]
    (ν : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    PMF.mutualInfo (ν.map fun ω ↦ (X ω, Y ω)) = PMF.mutualInfo (ν.map fun ω ↦ (Y ω, X ω)) := by
  have h := mutualInfo_symm (ν.map fun ω ↦ (X ω, Y ω))
  rw [PMF.map_comp] at h
  exact h.symm

/-- Non-degenerate witness for `mutualInfo_symm`: a perfectly correlated uniform pair of bits has
mutual information equal to `1` bit (strictly positive). -/
theorem mutualInfo_correlated_bool_eq_one :
    PMF.mutualInfo ((PMF.uniformOfFintype Bool).map fun b ↦ (b, b)) = 1 := by
  rw [PMF.mutualInfo_map]
  have hdiag : Function.Injective (fun b : Bool ↦ (b, b)) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  have hid : (PMF.uniformOfFintype Bool).map (fun b : Bool ↦ b) = PMF.uniformOfFintype Bool :=
    PMF.map_id _
  rw [hid, PMF.entropy_map_of_injective _ hdiag, add_sub_cancel_right, PMF.entropy_uniform]
  simp only [Fintype.card_bool, Nat.cast_ofNat]
  exact Real.logb_self_eq_one one_lt_two

/-! ### §5 TLA+ forward-only temporal operators, stuttering, safety/liveness, and fairness -/

private theorem drop_drop {σ : Type u} (xs : ωSequence σ) (k m : ℕ) :
    (xs.drop k).drop m = xs.drop (k + m) := by
  refine DFunLike.ext _ _ fun i ↦ ?_
  change xs ((i + m) + k) = xs (i + (k + m))
  exact congrArg xs (by omega)

private theorem drop_zero {σ : Type u} (xs : ωSequence σ) : xs.drop 0 = xs := by
  refine DFunLike.ext _ _ fun i ↦ ?_
  change xs (i + 0) = xs i
  exact congrArg xs (Nat.add_zero i)

/-- Forward-only TLA+ "always" operator `□ P` (`main.tex:358`): `P` holds on every future suffix
`xs.drop k`. -/
def Always {σ : Type u} (P : ωSequence σ → Prop) (xs : ωSequence σ) : Prop :=
  ∀ k : ℕ, P (xs.drop k)

/-- Forward-only TLA+ "eventually" operator `◇ P` (`main.tex:359`): `P` holds on some future suffix
`xs.drop k`. -/
def Eventually {σ : Type u} (P : ωSequence σ → Prop) (xs : ωSequence σ) : Prop :=
  ∃ k : ℕ, P (xs.drop k)

/-- Forward-only TLA+ "leads to" operator `P ⇝ Q` (`main.tex:360`): whenever `P` holds at a suffix,
`Q` eventually holds at some later suffix. -/
def LeadsTo {σ : Type u} (P Q : ωSequence σ → Prop) (xs : ωSequence σ) : Prop :=
  Always (fun ys ↦ P ys → Eventually Q ys) xs

/-- `□ P` implies `◇ P`. -/
theorem always_imp_eventually {σ : Type u} {P : ωSequence σ → Prop} {xs : ωSequence σ}
    (h : Always P xs) : Eventually P xs :=
  ⟨0, h 0⟩

/-- Duality of `□` and `◇`: `¬ □ P ↔ ◇ (¬ P)`. -/
theorem not_always_iff_eventually_not {σ : Type u} (P : ωSequence σ → Prop) (xs : ωSequence σ) :
    ¬ Always P xs ↔ Eventually (fun ys ↦ ¬ P ys) xs := by
  simp only [Always, Eventually, not_forall]

/-- `□` is idempotent: `□ □ P ↔ □ P`. -/
theorem always_always_iff {σ : Type u} (P : ωSequence σ → Prop) (xs : ωSequence σ) :
    Always (Always P) xs ↔ Always P xs := by
  constructor
  · intro h k
    simpa only [drop_zero] using h k 0
  · intro h k m
    rw [drop_drop]
    exact h (k + m)

/-- `⇝` is reflexive: `P ⇝ P`. -/
theorem leadsTo_refl {σ : Type u} (P : ωSequence σ → Prop) (xs : ωSequence σ) :
    LeadsTo P P xs :=
  fun _ hP ↦ ⟨0, by simpa only [drop_zero] using hP⟩

/-- `⇝` is transitive: if `P ⇝ Q` and `Q ⇝ R`, then `P ⇝ R`. -/
theorem leadsTo_trans {σ : Type u} {P Q R : ωSequence σ → Prop} {xs : ωSequence σ}
    (hPQ : LeadsTo P Q xs) (hQR : LeadsTo Q R xs) : LeadsTo P R xs := by
  intro k hP
  obtain ⟨m, hQ⟩ := hPQ k hP
  rw [drop_drop] at hQ
  obtain ⟨n, hR⟩ := hQR (k + m) hQ
  rw [drop_drop] at hR
  exact ⟨m + n, by rw [drop_drop, ← Nat.add_assoc]; exact hR⟩

/-- Forward stuttering expansion (§5 `main.tex:367-376`): `xs` is obtained from `ys` by repeating
each state finitely many times in forward temporal order via a monotone surjection `f : ℕ → ℕ`. -/
def IsStutterExpansion {σ : Type u} (xs ys : ωSequence σ) : Prop :=
  ∃ f : ℕ → ℕ, Monotone f ∧ Function.Surjective f ∧ ∀ k : ℕ, xs k = ys (f k)

/-- Forward stuttering expansion is reflexive. -/
theorem isStutterExpansion_refl {σ : Type u} (xs : ωSequence σ) :
    IsStutterExpansion xs xs :=
  ⟨id, monotone_id, Function.surjective_id, fun _ ↦ rfl⟩

/-- Forward stuttering expansion is transitive (closed under repeated stuttering). -/
theorem isStutterExpansion_trans {σ : Type u} {xs ys zs : ωSequence σ}
    (h₁ : IsStutterExpansion xs ys) (h₂ : IsStutterExpansion ys zs) :
    IsStutterExpansion xs zs := by
  obtain ⟨f, hf_mono, hf_surj, hf_eq⟩ := h₁
  obtain ⟨g, hg_mono, hg_surj, hg_eq⟩ := h₂
  exact ⟨g ∘ f, hg_mono.comp hf_mono, hg_surj.comp hf_surj,
    fun k ↦ (hf_eq k).trans (hg_eq (f k))⟩

/-- Stuttering expansion preserves and reflects state-level `□ P` (`main.tex:369`). -/
theorem isStutterExpansion_always_state_iff {σ : Type u} {xs ys : ωSequence σ}
    (h : IsStutterExpansion xs ys) (P : σ → Prop) :
    Always (fun zs ↦ P (zs 0)) xs ↔ Always (fun zs ↦ P (zs 0)) ys := by
  obtain ⟨f, _, hf_surj, hf_eq⟩ := h
  constructor
  · intro hxs n
    obtain ⟨k, rfl⟩ := hf_surj n
    have hk := hxs k
    change P (xs (0 + k)) at hk
    rw [Nat.zero_add, hf_eq k] at hk
    change P (ys (0 + f k))
    rwa [Nat.zero_add]
  · intro hys k
    have hk := hys (f k)
    change P (ys (0 + f k)) at hk
    rw [Nat.zero_add, ← hf_eq k] at hk
    change P (xs (0 + k))
    rwa [Nat.zero_add]

/-- Stuttering expansion preserves and reflects state-level `◇ P` (`main.tex:369`). -/
theorem isStutterExpansion_eventually_state_iff {σ : Type u} {xs ys : ωSequence σ}
    (h : IsStutterExpansion xs ys) (P : σ → Prop) :
    Eventually (fun zs ↦ P (zs 0)) xs ↔ Eventually (fun zs ↦ P (zs 0)) ys := by
  obtain ⟨f, _, hf_surj, hf_eq⟩ := h
  constructor
  · rintro ⟨k, hk⟩
    change P (xs (0 + k)) at hk
    rw [Nat.zero_add, hf_eq k] at hk
    refine ⟨f k, ?_⟩
    change P (ys (0 + f k))
    rwa [Nat.zero_add]
  · rintro ⟨n, hn⟩
    obtain ⟨k, rfl⟩ := hf_surj n
    change P (ys (0 + f k)) at hn
    rw [Nat.zero_add, ← hf_eq k] at hn
    refine ⟨k, ?_⟩
    change P (xs (0 + k))
    rwa [Nat.zero_add]

/-- **Directionality of stuttering (`main.tex:373-376`)**: revisiting a prior state `a` after
advancing to `b` (`a ≠ b`) is never a forward stuttering expansion of the monotone transition
`a, b, b, b, ...`. -/
theorem stutter_non_reversible {σ : Type u} {a b : σ} (hab : a ≠ b) :
    let rev : ωSequence σ := ⟨fun n ↦ if n = 1 then b else a⟩
    let fwd : ωSequence σ := ⟨fun n ↦ if n = 0 then a else b⟩
    ¬ IsStutterExpansion rev fwd := by
  intro rev fwd ⟨f, hf_mono, _, hf_eq⟩
  have h1 : b = (if f 1 = 0 then a else b) := hf_eq 1
  have hf1_ne : f 1 ≠ 0 := by
    intro h0
    rw [h0] at h1
    exact hab h1.symm
  have hf2_ne : f 2 ≠ 0 := by
    have hle : f 1 ≤ f 2 := hf_mono (by omega)
    omega
  have h2 : a = (if f 2 = 0 then a else b) := hf_eq 2
  simp only [hf2_ne, ↓reduceIte] at h2
  exact hab h2

/-- **Safety characterization (§5, `main.tex:381`)**: a property is a safety property iff every
violation is witnessed by a finite prefix (`Cslib.ωLanguage.isSafety_iff`). -/
theorem safety_iff_finite_prefix_violation {α : Type u} (p : ωLanguage α) :
    p.IsSafety ↔ ∀ xs, xs ∉ p → ∃ n, ∀ ys, (xs.take n) ++ω ys ∉ p :=
  ωLanguage.isSafety_iff p

/-- **Liveness characterization (§5, `main.tex:382`)**: a property is a liveness property iff every
finite prefix can be extended to an infinite behavior in `p` (`Cslib.ωLanguage.isLiveness_iff`). -/
theorem liveness_iff_every_prefix_extensible {α : Type u} (p : ωLanguage α) :
    p.IsLiveness ↔ ∀ (xs : ωSequence α) (n : ℕ), ∃ ys, (xs.take n) ++ω ys ∈ p :=
  ωLanguage.isLiveness_iff p

/-- **Alpern--Schneider safety/liveness decomposition (§5, `main.tex:379-382`)**: every linear-time
property is the intersection of a safety property and a liveness property
(`Cslib.ωLanguage.exists_safetyLivenessDecomposition`). -/
theorem safety_liveness_decomposition {α : Type u} (p : ωLanguage α) :
    ∃ q r : ωLanguage α, q.IsSafety ∧ r.IsLiveness ∧ p = q ⊓ r :=
  ωLanguage.exists_safetyLivenessDecomposition p

/-- Weak fairness `WF` (§5, `main.tex:392`): if an action is continuously enabled from some point
onward (`◇ □ enabled`), it must be taken infinitely often (`□ ◇ taken`). -/
def WeakFairness (enabled taken : ℕ → Prop) : Prop :=
  (∃ N : ℕ, ∀ n, N ≤ n → enabled n) → ∀ m : ℕ, ∃ k, m ≤ k ∧ taken k

/-- Strong fairness `SF` (§5, `main.tex:393`): if an action is infinitely often enabled
(`□ ◇ enabled`), it must be taken infinitely often (`□ ◇ taken`). -/
def StrongFairness (enabled taken : ℕ → Prop) : Prop :=
  (∀ m : ℕ, ∃ n, m ≤ n ∧ enabled n) → ∀ m : ℕ, ∃ k, m ≤ k ∧ taken k

/-- Strong fairness implies weak fairness. -/
theorem strongFairness_imp_weakFairness {enabled taken : ℕ → Prop}
    (h : StrongFairness enabled taken) : WeakFairness enabled taken := by
  intro ⟨N, hN⟩
  refine h fun m ↦ ⟨max m N, le_max_left m N, hN (max m N) (le_max_right m N)⟩

/-- Weak fairness is strictly weaker than strong fairness: an action enabled on even steps and
never taken satisfies `WeakFairness` but violates `StrongFairness`. -/
theorem exists_weakFair_not_strongFair :
    ∃ enabled taken : ℕ → Prop,
      WeakFairness enabled taken ∧ ¬ StrongFairness enabled taken := by
  refine ⟨fun n ↦ Even n, fun _ ↦ False, ?_, ?_⟩
  · rintro ⟨N, hN⟩
    have h1 := hN N le_rfl
    have h2 := hN (N + 1) (Nat.le_succ N)
    obtain ⟨k, hk⟩ := h1
    obtain ⟨l, hl⟩ := h2
    omega
  · intro hsf
    obtain ⟨_, _, hfalse⟩ := hsf (fun m ↦ ⟨2 * m, by omega, ⟨m, by omega⟩⟩) 0
    exact hfalse

/-! ### §6 FLP impossibility theorem (`main.tex:420-423`) -/

/-- **FLP impossibility for one crash fault (§6, `main.tex:420-423`)**: no deterministic
asynchronous message-passing protocol over `≥ 2` processes solves consensus tolerating `1` crash
fault (`Cslib.FLP.Consensus.one_not_exists`). -/
theorem flp_impossibility_one {P M S : Type*} [Fintype P] [DecidableEq P] [DecidableEq M]
    (hc : 2 ≤ Fintype.card P) :
    ¬ ∃ a : FLP.Algorithm P M S, a.Consensus 1 :=
  FLP.Consensus.one_not_exists hc

/-- **FLP impossibility for `f ≥ 1` crash faults (§6, `main.tex:420-423`)**: no deterministic
asynchronous message-passing protocol over `≥ 2` processes solves consensus tolerating `f ≥ 1`
crash faults (`Cslib.FLP.Consensus.ge_one_not_exists`). -/
theorem flp_impossibility {P M S : Type*} [Fintype P] [DecidableEq P] [DecidableEq M] {f : ℕ}
    (hc : 2 ≤ Fintype.card P) (hf : 1 ≤ f) :
    ¬ ∃ a : FLP.Algorithm P M S, a.Consensus f :=
  FLP.Consensus.ge_one_not_exists hc hf

end Papers.arxiv_2602_21730
