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

public import Papers.arxiv_2406_19880.Concretization

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Bounded Compression for Monotone Acyclic Threshold Automata

This module establishes the key bounded-compression theorem for monotone control-flow acyclic
threshold automata (`A.IsMonotone` and `A.ControlFlowAcyclic`), which powers the repaired
termination and completeness theorems for both Algorithm 1 (`th:ParamCC-Term`) and Algorithm 2 /
PRA (`th:ParamMC-Term`).

## Main definitions

* `monotoneAcyclicBound`: Explicit computable upper bound
  `(Fintype.card Γ * (d + 1) + 1) * A.rules.card + Fintype.card Γ * (d + 1)` on the compressed
  abstract path length of any concrete run of a monotone acyclic threshold automaton.
* `CompressedBlockRun`: A sequence of concrete blocks `rᵢ^{cᵢ}` whose interval trace is valid in
  `ZCS(Ā)` and witnesses `Concretize` with the exact final configuration of a concrete run.

## Main results

* `absSharedStep_monotone_le`: In a monotone abstract TA (`uv ≥ 0`, `τ = ∅`), abstract shared
  variable intervals are nondecreasing along every transition, so cycles have constant `ḡ`.
* `monotone_acyclic_compress`: Every concrete execution of a monotone control-flow acyclic TA
  compresses to a `CompressedBlockRun` of length at most `monotoneAcyclicBound`.
-/

public section

namespace Papers.arxiv_2406_19880

universe u v w

/-! ### Monotonicity of Shared-Variable Intervals -/

/-- Under nonnegative updates and no resets, `absIntervalUpdate` is nondecreasing. -/
theorem absIntervalUpdate_mono_le {d : ℕ} {u : ℤ} (hu : 0 ≤ u) {c c' : Fin (d + 2)}
    (hstep : absIntervalUpdate u false c c') : c ≤ c' := by
  by_cases hu0 : u = 0
  · rw [hu0, absIntervalUpdate_zero] at hstep; rw [hstep]
  · by_cases hu1 : u = 1
    · rw [hu1, absIntervalUpdate_one] at hstep
      by_cases hc0 : c = 0
      · subst hc0; simp only [↓reduceIte] at hstep; rw [hstep]; exact le_nextInterval 0
      · simp only [hc0, ↓reduceIte] at hstep
        rcases hstep with rfl | rfl
        · exact le_rfl
        · exact le_nextInterval c
    · have hum1 : u ≠ -1 := by omega
      exact absurd hstep (absIntervalUpdate_of_ne hu0 hu1 hum1 _ _)

/-- Under `A.IsMonotone`, every abstract shared-variable transition is componentwise nondecreasing.
-/
theorem absSharedStep_monotone_le {L : Type u} {Γ : Type v} {d : ℕ} [DecidableEq Γ]
    {A : AbsThresholdAutomaton L Γ d} (hmono : A.IsMonotone)
    {r : AbsRule L Γ d} (hr : r ∈ A.rules) {g g' : Γ → Fin (d + 2)}
    (hsh : absSharedStep r g g') (x : Γ) : g x ≤ g' x := by
  obtain ⟨hu, hrst⟩ := (AbsThresholdAutomaton.isMonotone_iff.mp hmono) r hr
  have hx := hsh x
  have hnotmem : x ∉ r.resets := by rw [hrst]; exact Finset.notMem_empty x
  simp only [hnotmem, decide_false] at hx
  exact absIntervalUpdate_mono_le (hu x) hx

/-- Concrete shared-variable monotonicity in `D.abstractVal`: if `g₁ ≤ g₂` under `StrictlyOrdered`,
then `D.abstractVal p g₁ ≤ D.abstractVal p g₂`. -/
theorem abstractVal_mono {P : Type w} {d : ℕ} [Fintype P]
    {D : ThresholdDomain P d} {RC : LIAFormula P} (hord : D.StrictlyOrdered RC)
    {p : P → ℕ} (hp : RC.eval p) {g₁ g₂ : ℕ} (hle : g₁ ≤ g₂) :
    D.abstractVal p g₁ ≤ D.abstractVal p g₂ := by
  by_contra hlt
  push Not at hlt
  have h1 := ThresholdDomain.inInterval_iff.mp (D.inInterval_abstractVal p g₁)
  have h2 := ThresholdDomain.inInterval_iff.mp (D.inInterval_abstractVal p g₂)
  set c₁ := D.abstractVal p g₁
  set c₂ := D.abstractVal p g₂
  have hsucc : c₂.val + 1 < d + 2 := by omega
  have hle_idx : (⟨c₂.val + 1, hsucc⟩ : Fin (d + 2)) ≤ c₁ := by
    change c₂.val + 1 ≤ c₁.val; omega
  have hth : (D.thresh ⟨c₂.val + 1, hsucc⟩).eval p ≤ (D.thresh c₁).eval p := by
    rcases eq_or_lt_of_le hle_idx with hEq | hLt
    · rw [hEq]
    · exact le_of_lt ((ThresholdDomain.strictlyOrdered_iff.mp hord) p hp _ _ hLt)
  have hcast : (g₁ : ℚ) ≤ (g₂ : ℚ) := by exact_mod_cast hle
  linarith [h1.1, h2.2 hsucc]

/-! ### Explicit Bound & Compressed Block Runs -/

/-- Explicit computable upper bound on the compressed path length of a monotone acyclic TA. -/
@[expose]
def monotoneAcyclicBound {L : Type u} {Γ : Type v} {P : Type w}
    [Fintype Γ] (A : ThresholdAutomaton L Γ P) (d : ℕ) : ℕ :=
  (Fintype.card Γ * (d + 1) + 1) * A.rules.card + Fintype.card Γ * (d + 1)

/-- A compressed concrete run from `σStart` to `σEnd` consisting of blocks `rᵢ^{cᵢ}` where each
block induces a single valid `(0, 1)`-transition in `ZCS(A.toAbsTA D)` and expands to `cᵢ`
concrete transitions in `CS(A)`. -/
structure CompressedBlockRun {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    (A : ThresholdAutomaton L Γ P) (D : ThresholdDomain P d)
    (σStart σEnd : Config L Γ P) where
  /-- Parameter valuation (constant along the run). -/
  p : P → ℕ
  /-- Concrete counter vectors at block boundaries. -/
  ks : List (L → ℕ)
  /-- Concrete shared-variable vectors at block boundaries. -/
  cgs : List (Γ → ℕ)
  /-- Concrete rules `r₀, ..., r_{m-1} ∈ A.rules`. -/
  crs : List (Rule L Γ P)
  /-- Positive block multiplicities `c₀, ..., c_{m-1} ≥ 1`. -/
  cs : List ℕ
  /-- Length invariants. -/
  ks_len : ks.length = crs.length + 1
  /-- Length invariant for `cgs`. -/
  cgs_len : cgs.length = crs.length + 1
  /-- Length invariant for `cs`. -/
  cs_len : cs.length = crs.length
  /-- Parameter matches endpoints. -/
  p_start : p = σStart.p
  /-- End parameter matches. -/
  p_end : σEnd.p = σStart.p
  /-- Start configuration matches. -/
  start_eq : ks[0]'(by omega) = σStart.k ∧ cgs[0]'(by omega) = σStart.g
  /-- End configuration matches. -/
  end_eq : ks[crs.length]'(by omega) = σEnd.k ∧ cgs[crs.length]'(by omega) = σEnd.g
  /-- Every rule belongs to `A.rules`. -/
  rule_mem : ∀ i (hi : i < crs.length), crs[i]'hi ∈ A.rules
  /-- Block counter relation. -/
  counter_rel : ∀ i (hi : i < crs.length),
    counterStepPow (ks[i]'(by omega)) (ks[i + 1]'(by omega))
      (crs[i]'hi).fromLoc (crs[i]'hi).toLoc (cs[i]'(by omega))
  /-- Non-reset shared-variable updates. -/
  shared_update : ∀ i (hi : i < crs.length), ∀ x : Γ,
    x ∉ (crs[i]'hi).resets →
      ((cgs[i + 1]'(by omega)) x : ℤ) =
        ((cgs[i]'(by omega)) x : ℤ) + ((cs[i]'(by omega)) : ℤ) * (crs[i]'hi).update x
  /-- Reset shared-variable updates. -/
  shared_reset : ∀ i (hi : i < crs.length), ∀ x : Γ,
    x ∈ (crs[i]'hi).resets → (cgs[i + 1]'(by omega)) x = 0
  /-- Guard holds before first firing of each block. -/
  guard_start : ∀ i (hi : i < crs.length),
    Guard.eval (crs[i]'hi).guard p (cgs[i]'(by omega))
  /-- Guard holds before final firing when `cᵢ > 1`. -/
  pre_last_guard : ∀ i (hi : i < crs.length),
    1 < cs[i]'(by omega) →
      Guard.evalInt (crs[i]'hi).guard p (preLastShared (crs[i]'hi) (cgs[i + 1]'(by omega)))
  /-- Each block induces a valid abstract shared-variable transition. -/
  abs_shared : ∀ i (hi : i < crs.length),
    absSharedStep (D.absRule (crs[i]'hi))
      (fun x => D.abstractVal p ((cgs[i]'(by omega)) x))
      (fun x => D.abstractVal p ((cgs[i + 1]'(by omega)) x))
  /-- Any block with multiplicity `cᵢ > 1` keeps the abstract shared-variable vector constant. -/
  const_if_gt_one : ∀ i (hi : i < crs.length),
    1 < cs[i]'(by omega) →
      (fun x => D.abstractVal p ((cgs[i]'(by omega)) x)) =
        (fun x => D.abstractVal p ((cgs[i + 1]'(by omega)) x))

/-- Convert a `CompressedBlockRun` starting from an initial configuration `σ₀` into a
`ConcretizeWitness` and a matching valid `ZCSPath` of the exact same length `run.crs.length`. -/
theorem CompressedBlockRun.toZCSPath_and_witness {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hord : D.StrictlyOrdered A.resilience)
    {σ₀ σₘ : Config L Γ P} (hinit : IsInitialConfig A N σ₀)
    (run : CompressedBlockRun A D σ₀ σₘ) :
    ∃ (z₀ zₘ : ZConfig L Γ d) (zs : List (ZConfig L Γ d)),
      ZCSPath (A.toAbsTA D) z₀ (run.crs.map D.absRule) zₘ zs ∧
      zₘ = (σₘ.toAbsConfig D).toZConfig ∧
      ∃ w : ConcretizeWitness A N D (run.crs.map D.absRule) (zs.map ZConfig.g),
        w.lastK = σₘ.k := by
  have hinit' := isInitialConfig_iff.mp hinit
  let mkZ : ℕ → ZConfig L Γ d := fun i =>
    if hi : i < run.crs.length + 1 then
      ⟨fun l => decide (0 < (run.ks[i]'(by rw [run.ks_len]; exact hi)) l),
       fun x => D.abstractVal run.p ((run.cgs[i]'(by rw [run.cgs_len]; exact hi)) x)⟩
    else
      ⟨fun _ => false, fun _ => 0⟩
  let zs : List (ZConfig L Γ d) := (List.range (run.crs.length + 1)).map mkZ
  have hzs_len : zs.length = (run.crs.map D.absRule).length + 1 := by simp [zs]
  have hzs_get : ∀ i (hi : i < run.crs.length + 1),
      zs[i]'(by simp [zs]; omega) =
        ⟨fun l => decide (0 < (run.ks[i]'(by rw [run.ks_len]; exact hi)) l),
         fun x => D.abstractVal run.p ((run.cgs[i]'(by rw [run.cgs_len]; exact hi)) x)⟩ := by
    intro i hi
    simp only [zs, List.getElem_map, List.getElem_range]
    simp only [mkZ, hi, ↓reduceDIte]
  have hz0_eq : zs[0]'(by simp [zs]) = (σ₀.toAbsConfig D).toZConfig := by
    rw [hzs_get 0 (by omega)]
    ext l
    · simp only [AbsConfig.toZConfig_k, Config.toAbsConfig_k, run.start_eq.1]; rfl
    · simp only [AbsConfig.toZConfig_g, Config.toAbsConfig_g, run.start_eq.2, run.p_start]
  have hzm_eq : zs[zs.length - 1]'(by simp [zs]) = (σₘ.toAbsConfig D).toZConfig := by
    have hidx : zs.length - 1 = run.crs.length := by simp [zs]
    simp only [hidx]
    rw [hzs_get run.crs.length (by omega)]
    ext l
    · simp only [AbsConfig.toZConfig_k, Config.toAbsConfig_k, run.end_eq.1]; rfl
    · simp only [AbsConfig.toZConfig_g, Config.toAbsConfig_g, run.end_eq.2, run.p_start, run.p_end]
  have hex : (zCounterSystem (A.toAbsTA D)).Execution
      (σ₀.toAbsConfig D).toZConfig (run.crs.map D.absRule) (σₘ.toAbsConfig D).toZConfig zs := by
    refine Cslib.LTS.Execution.mk hzs_len hz0_eq hzm_eq fun i hi => ?_
    simp only [List.length_map] at hi
    rw [hzs_get i (by omega), hzs_get (i + 1) (by omega), List.getElem_map, zCounterSystem_tr_iff]
    have hrmem : run.crs[i]'hi ∈ A.rules := run.rule_mem i hi
    obtain ⟨hc1, hkfrom, _, hkeq⟩ := counterStepPow_iff.mp (run.counter_rel i hi)
    refine ⟨Finset.mem_image_of_mem _ hrmem, ⟨?_, ?_, fun l hfl htl => ?_⟩, ?_, run.abs_shared i hi⟩
    · simp only [ThresholdDomain.absRule_fromLoc]
      rw [decide_eq_true_eq]; omega
    · simp only [ThresholdDomain.absRule_toLoc]
      rw [decide_eq_true_eq]
      have hto := hkeq (run.crs[i]'hi).toLoc
      by_cases hft : (run.crs[i]'hi).toLoc = (run.crs[i]'hi).fromLoc
      · simp only [hft, ↓reduceIte] at hto ⊢; omega
      · simp only [hft, ↓reduceIte] at hto; omega
    · simp only [ThresholdDomain.absRule_fromLoc, ThresholdDomain.absRule_toLoc] at hfl htl
      have hl := hkeq l
      simp only [hfl, htl, ↓reduceIte, add_zero] at hl
      dsimp only
      rw [hl]
    · exact (D.absGuard_eval_iff hord (run.p_start ▸ hinit'.1)
        (fun x => D.inInterval_abstractVal run.p ((run.cgs[i]'(by rw [run.cgs_len]; omega)) x))
        ((ThresholdDomain.coversTA_iff.mp hcov) (run.crs[i]'hi) hrmem)).mpr (run.guard_start i hi)
  have hzinit : IsInitialZConfig (A.toAbsTA D) (σ₀.toAbsConfig D).toZConfig := by
    refine ⟨fun x => ?_, fun l hl => ?_⟩
    · change D.abstractVal σ₀.p (σ₀.g x) = 0
      rw [hinit'.2.1 x, D.abstractVal_zero hord hinit'.1]
    · have hl' : 0 < σ₀.k l := of_decide_eq_true hl
      by_contra hnot
      rw [hinit'.2.2.2 l hnot] at hl'
      exact lt_irrefl 0 hl'
  let w : ConcretizeWitness A N D (run.crs.map D.absRule) (zs.map ZConfig.g) :=
    { p := run.p
      ks := run.ks
      cgs := run.cgs
      crs := run.crs
      cs := run.cs
      ks_len := by simp [run.ks_len]
      cgs_len := by simp [run.cgs_len]
      crs_len := by simp
      cs_len := by simp [run.cs_len]
      init := by
        have hmk : (⟨run.ks[0]'(by rw [run.ks_len]; omega),
            run.cgs[0]'(by rw [run.cgs_len]; omega), run.p⟩ : Config L Γ P) = σ₀ := by
          ext <;> simp [run.start_eq.1, run.start_eq.2, run.p_start]
        rw [hmk]; exact hinit
      rule_mem := fun i hi => by
        simp only [List.length_map] at hi
        exact ⟨run.rule_mem i hi, by simp⟩
      counter_rel := fun i hi => by
        simp only [List.length_map] at hi
        exact run.counter_rel i hi
      shared_update := fun i hi x hx => by
        simp only [List.length_map] at hi
        exact run.shared_update i hi x hx
      shared_reset := fun i hi x hx => by
        simp only [List.length_map] at hi
        exact run.shared_reset i hi x hx
      in_interval := fun i hi hgs x => by
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        rw [hzs_get i hi]
        exact D.inInterval_abstractVal run.p ((run.cgs[i]'(by rw [run.cgs_len]; exact hi)) x)
      pre_last_guard := fun i hi hc => by
        simp only [List.length_map] at hi
        exact run.pre_last_guard i hi hc }
  refine ⟨(σ₀.toAbsConfig D).toZConfig, (σₘ.toAbsConfig D).toZConfig, zs,
    zcsPath_iff.mpr ⟨hzinit, hex⟩, rfl, w, ?_⟩
  rw [ConcretizeWitness.lastK_eq]
  simp only [w, List.length_map]
  exact run.end_eq.1

/-! ### Concatenation and Single-Step Construction of `CompressedBlockRun` -/

private def CompressedBlockRun.refl {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    (A : ThresholdAutomaton L Γ P) (D : ThresholdDomain P d) (σ : Config L Γ P) :
    CompressedBlockRun A D σ σ where
  p := σ.p
  ks := [σ.k]
  cgs := [σ.g]
  crs := []
  cs := []
  ks_len := rfl
  cgs_len := rfl
  cs_len := rfl
  p_start := rfl
  p_end := rfl
  start_eq := ⟨rfl, rfl⟩
  end_eq := ⟨rfl, rfl⟩
  rule_mem := fun _ hi => absurd hi (Nat.not_lt_zero _)
  counter_rel := fun _ hi => absurd hi (Nat.not_lt_zero _)
  shared_update := fun _ hi => absurd hi (Nat.not_lt_zero _)
  shared_reset := fun _ hi => absurd hi (Nat.not_lt_zero _)
  guard_start := fun _ hi => absurd hi (Nat.not_lt_zero _)
  pre_last_guard := fun _ hi => absurd hi (Nat.not_lt_zero _)
  abs_shared := fun _ hi => absurd hi (Nat.not_lt_zero _)
  const_if_gt_one := fun _ hi => absurd hi (Nat.not_lt_zero _)

private def CompressedBlockRun.single {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {D : ThresholdDomain P d}
    (hsep : D.UnitSeparated A.resilience) (hunit : A.UnitUpdates)
    {σ₁ σ₂ : Config L Γ P} {r : Rule L Γ P} (htr : (counterSystem A).Tr σ₁ r σ₂) :
    CompressedBlockRun A D σ₁ σ₂ where
  p := σ₁.p
  ks := [σ₁.k, σ₂.k]
  cgs := [σ₁.g, σ₂.g]
  crs := [r]
  cs := [1]
  ks_len := rfl
  cgs_len := rfl
  cs_len := rfl
  p_start := rfl
  p_end := (counterSystem_tr_iff.mp htr).2.2.1
  start_eq := ⟨rfl, rfl⟩
  end_eq := ⟨rfl, rfl⟩
  rule_mem := fun i hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact (counterSystem_tr_iff.mp htr).2.1
  counter_rel := fun i hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    have hck := counterStep_iff.mp (counterSystem_tr_iff.mp htr).2.2.2.1
    exact counterStepPow_iff.mpr ⟨le_rfl, hck.1, fun _ => hck.1, hck.2⟩
  shared_update := fun i hi x hx => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    have hsh := ((counterSystem_tr_iff.mp htr).2.2.2.2.2 x).2 hx
    simpa using hsh
  shared_reset := fun i hi x hx => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact ((counterSystem_tr_iff.mp htr).2.2.2.2.2 x).1 hx
  guard_start := fun i hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact (counterSystem_tr_iff.mp htr).2.2.2.2.1
  pre_last_guard := fun i hi hc => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp at hc
  abs_shared := fun i hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    obtain ⟨hadm, hrmem, _, _, _, hsh⟩ := counterSystem_tr_iff.mp htr
    exact concrete_to_abs_sharedStep hsep hunit hadm hrmem hsh
  const_if_gt_one := fun i hi hc => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp at hc

private def CompressedBlockRun.append {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {D : ThresholdDomain P d}
    {σ₁ σ₂ σ₃ : Config L Γ P}
    (r₁ : CompressedBlockRun A D σ₁ σ₂) (r₂ : CompressedBlockRun A D σ₂ σ₃) :
    CompressedBlockRun A D σ₁ σ₃ := by
  have hp_eq : r₂.p = r₁.p := by rw [r₂.p_start, r₁.p_end, r₁.p_start]
  have hks1_ne : r₁.ks ≠ [] := by intro h; have := r₁.ks_len; simp [h] at this
  have hcgs1_ne : r₁.cgs ≠ [] := by intro h; have := r₁.cgs_len; simp [h] at this
  have hks2_ne : r₂.ks ≠ [] := by intro h; have := r₂.ks_len; simp [h] at this
  have hcgs2_ne : r₂.cgs ≠ [] := by intro h; have := r₂.cgs_len; simp [h] at this
  let ks := r₁.ks ++ r₂.ks.tail
  let cgs := r₁.cgs ++ r₂.cgs.tail
  have hks_len : ks.length = (r₁.crs ++ r₂.crs).length + 1 := by
    simp only [ks, List.length_append, List.length_tail, r₁.ks_len, r₂.ks_len]
    omega
  have hcgs_len : cgs.length = (r₁.crs ++ r₂.crs).length + 1 := by
    simp only [cgs, List.length_append, List.length_tail, r₁.cgs_len, r₂.cgs_len]
    omega
  have hks_lt : ∀ i (hi : i < r₁.crs.length + 1),
      ks[i]'(by rw [hks_len, List.length_append]; omega) =
        r₁.ks[i]'(by rw [r₁.ks_len]; exact hi) := by
    intro i hi
    simp only [ks, List.getElem_append_left (by rw [r₁.ks_len]; exact hi)]
  have hcgs_lt : ∀ i (hi : i < r₁.crs.length + 1),
      cgs[i]'(by rw [hcgs_len, List.length_append]; omega) =
        r₁.cgs[i]'(by rw [r₁.cgs_len]; exact hi) := by
    intro i hi
    simp only [cgs, List.getElem_append_left (by rw [r₁.cgs_len]; exact hi)]
  have hks_ge : ∀ j (hj : j < r₂.crs.length + 1),
      ks[r₁.crs.length + j]'(by rw [hks_len, List.length_append]; omega) =
        r₂.ks[j]'(by rw [r₂.ks_len]; exact hj) := by
    intro j hj
    cases j with
    | zero =>
      simp only [Nat.add_zero]
      rw [hks_lt r₁.crs.length (by omega), r₁.end_eq.1, r₂.start_eq.1]
    | succ j' =>
      have hge : r₁.ks.length ≤ r₁.crs.length + (j' + 1) := by rw [r₁.ks_len]; omega
      simp only [ks, List.getElem_append_right hge, List.getElem_tail]
      congr 1; rw [r₁.ks_len]; omega
  have hcgs_ge : ∀ j (hj : j < r₂.crs.length + 1),
      cgs[r₁.crs.length + j]'(by rw [hcgs_len, List.length_append]; omega) =
        r₂.cgs[j]'(by rw [r₂.cgs_len]; exact hj) := by
    intro j hj
    cases j with
    | zero =>
      simp only [Nat.add_zero]
      rw [hcgs_lt r₁.crs.length (by omega), r₁.end_eq.2, r₂.start_eq.2]
    | succ j' =>
      have hge : r₁.cgs.length ≤ r₁.crs.length + (j' + 1) := by rw [r₁.cgs_len]; omega
      simp only [cgs, List.getElem_append_right hge, List.getElem_tail]
      congr 1; rw [r₁.cgs_len]; omega
  refine
    { p := r₁.p
      ks := ks
      cgs := cgs
      crs := r₁.crs ++ r₂.crs
      cs := r₁.cs ++ r₂.cs
      ks_len := hks_len
      cgs_len := hcgs_len
      cs_len := by simp [r₁.cs_len, r₂.cs_len]
      p_start := r₁.p_start
      p_end := r₂.p_end.trans r₁.p_end
      start_eq := ⟨by rw [hks_lt 0 (by omega)]; exact r₁.start_eq.1,
                   by rw [hcgs_lt 0 (by omega)]; exact r₁.start_eq.2⟩
      end_eq := ⟨by
          have h := hks_ge r₂.crs.length (by omega)
          simpa [List.length_append] using h.trans r₂.end_eq.1,
        by
          have h := hcgs_ge r₂.crs.length (by omega)
          simpa [List.length_append] using h.trans r₂.end_eq.2⟩
      rule_mem := fun i hi => by
        by_cases hlt : i < r₁.crs.length
        · rw [List.getElem_append_left hlt]; exact r₁.rule_mem i hlt
        · have hj : i - r₁.crs.length < r₂.crs.length := by simp at hi; omega
          rw [List.getElem_append_right (by omega)]; exact r₂.rule_mem _ hj
      counter_rel := fun i hi => by
        by_cases hlt : i < r₁.crs.length
        · rw [hks_lt i (by omega), hks_lt (i + 1) (by omega),
            List.getElem_append_left hlt, List.getElem_append_left (by rw [r₁.cs_len]; exact hlt)]
          exact r₁.counter_rel i hlt
        · set j := i - r₁.crs.length
          have hi_eq : i = r₁.crs.length + j := by omega
          have hj : j < r₂.crs.length := by simp at hi; omega
          have h1 : ks[i]'(by rw [hks_len]; omega) = r₂.ks[j]'(by rw [r₂.ks_len]; omega) := by
            simp only [hi_eq]; exact hks_ge j (by omega)
          have h2 : ks[i + 1]'(by rw [hks_len]; omega) =
              r₂.ks[j + 1]'(by rw [r₂.ks_len]; omega) := by
            have : i + 1 = r₁.crs.length + (j + 1) := by omega
            simp only [this]; exact hks_ge (j + 1) (by omega)
          rw [h1, h2, List.getElem_append_right (by omega),
            List.getElem_append_right (by rw [r₁.cs_len]; omega)]
          have hcs_idx : i - r₁.cs.length = j := by rw [r₁.cs_len]
          simp only [hcs_idx]
          exact r₂.counter_rel j hj
      shared_update := fun i hi x hx => by
        by_cases hlt : i < r₁.crs.length
        · rw [hcgs_lt i (by omega), hcgs_lt (i + 1) (by omega),
            List.getElem_append_left hlt, List.getElem_append_left (by rw [r₁.cs_len]; exact hlt)]
          rw [List.getElem_append_left hlt] at hx
          exact r₁.shared_update i hlt x hx
        · set j := i - r₁.crs.length
          have hi_eq : i = r₁.crs.length + j := by omega
          have hj : j < r₂.crs.length := by simp at hi; omega
          have h1 : cgs[i]'(by rw [hcgs_len]; omega) = r₂.cgs[j]'(by rw [r₂.cgs_len]; omega) := by
            simp only [hi_eq]; exact hcgs_ge j (by omega)
          have h2 : cgs[i + 1]'(by rw [hcgs_len]; omega) =
              r₂.cgs[j + 1]'(by rw [r₂.cgs_len]; omega) := by
            have : i + 1 = r₁.crs.length + (j + 1) := by omega
            simp only [this]; exact hcgs_ge (j + 1) (by omega)
          have hle_crs : r₁.crs.length ≤ i := by omega
          have hle_cs : r₁.cs.length ≤ i := by rw [r₁.cs_len]; omega
          rw [List.getElem_append_right hle_crs] at hx
          rw [h1, h2, List.getElem_append_right hle_crs, List.getElem_append_right hle_cs]
          have hcs_idx : i - r₁.cs.length = j := by rw [r₁.cs_len]
          simp only [hcs_idx]
          exact r₂.shared_update j hj x hx
      shared_reset := fun i hi x hx => by
        by_cases hlt : i < r₁.crs.length
        · rw [hcgs_lt (i + 1) (by omega)]
          rw [List.getElem_append_left hlt] at hx
          exact r₁.shared_reset i hlt x hx
        · set j := i - r₁.crs.length
          have hj : j < r₂.crs.length := by simp at hi; omega
          have h2 : cgs[i + 1]'(by rw [hcgs_len]; omega) =
              r₂.cgs[j + 1]'(by rw [r₂.cgs_len]; omega) := by
            have : i + 1 = r₁.crs.length + (j + 1) := by omega
            simp only [this]; exact hcgs_ge (j + 1) (by omega)
          rw [List.getElem_append_right (by omega)] at hx
          rw [h2]
          exact r₂.shared_reset j hj x hx
      guard_start := fun i hi => by
        by_cases hlt : i < r₁.crs.length
        · rw [hcgs_lt i (by omega), List.getElem_append_left hlt]
          exact r₁.guard_start i hlt
        · set j := i - r₁.crs.length
          have hi_eq : i = r₁.crs.length + j := by omega
          have hj : j < r₂.crs.length := by simp at hi; omega
          have h1 : cgs[i]'(by rw [hcgs_len]; omega) = r₂.cgs[j]'(by rw [r₂.cgs_len]; omega) := by
            simp only [hi_eq]; exact hcgs_ge j (by omega)
          rw [h1, List.getElem_append_right (by omega), ← hp_eq]
          exact r₂.guard_start j hj
      pre_last_guard := fun i hi hc => by
        by_cases hlt : i < r₁.crs.length
        · rw [hcgs_lt (i + 1) (by omega), List.getElem_append_left hlt]
          rw [List.getElem_append_left (by rw [r₁.cs_len]; exact hlt)] at hc
          exact r₁.pre_last_guard i hlt hc
        · set j := i - r₁.crs.length
          have hj : j < r₂.crs.length := by simp at hi; omega
          have h2 : cgs[i + 1]'(by rw [hcgs_len]; omega) =
              r₂.cgs[j + 1]'(by rw [r₂.cgs_len]; omega) := by
            have : i + 1 = r₁.crs.length + (j + 1) := by omega
            simp only [this]; exact hcgs_ge (j + 1) (by omega)
          rw [List.getElem_append_right (by rw [r₁.cs_len]; omega)] at hc
          have hcs_idx : i - r₁.cs.length = j := by rw [r₁.cs_len]
          simp only [hcs_idx] at hc
          rw [h2, List.getElem_append_right (by omega), ← hp_eq]
          exact r₂.pre_last_guard j hj hc
      abs_shared := fun i hi => by
        by_cases hlt : i < r₁.crs.length
        · rw [hcgs_lt i (by omega), hcgs_lt (i + 1) (by omega), List.getElem_append_left hlt]
          exact r₁.abs_shared i hlt
        · set j := i - r₁.crs.length
          have hi_eq : i = r₁.crs.length + j := by omega
          have hj : j < r₂.crs.length := by simp at hi; omega
          have h1 : cgs[i]'(by rw [hcgs_len]; omega) = r₂.cgs[j]'(by rw [r₂.cgs_len]; omega) := by
            simp only [hi_eq]; exact hcgs_ge j (by omega)
          have h2 : cgs[i + 1]'(by rw [hcgs_len]; omega) =
              r₂.cgs[j + 1]'(by rw [r₂.cgs_len]; omega) := by
            have : i + 1 = r₁.crs.length + (j + 1) := by omega
            simp only [this]; exact hcgs_ge (j + 1) (by omega)
          rw [h1, h2, List.getElem_append_right (by omega), ← hp_eq]
          exact r₂.abs_shared j hj
      const_if_gt_one := fun i hi hc => by
        by_cases hlt : i < r₁.crs.length
        · rw [hcgs_lt i (by omega), hcgs_lt (i + 1) (by omega)]
          rw [List.getElem_append_left (by rw [r₁.cs_len]; exact hlt)] at hc
          exact r₁.const_if_gt_one i hlt hc
        · set j := i - r₁.crs.length
          have hi_eq : i = r₁.crs.length + j := by omega
          have hj : j < r₂.crs.length := by simp at hi; omega
          have h1 : cgs[i]'(by rw [hcgs_len]; omega) = r₂.cgs[j]'(by rw [r₂.cgs_len]; omega) := by
            simp only [hi_eq]; exact hcgs_ge j (by omega)
          have h2 : cgs[i + 1]'(by rw [hcgs_len]; omega) =
              r₂.cgs[j + 1]'(by rw [r₂.cgs_len]; omega) := by
            have : i + 1 = r₁.crs.length + (j + 1) := by omega
            simp only [this]; exact hcgs_ge (j + 1) (by omega)
          rw [List.getElem_append_right (by rw [r₁.cs_len]; omega)] at hc
          have hcs_idx : i - r₁.cs.length = j := by rw [r₁.cs_len]
          simp only [hcs_idx] at hc
          rw [h1, h2, ← hp_eq]
          exact r₂.const_if_gt_one j hj hc }

/-! ### Topological Reordering of Constant-`ḡ` Segments -/

/-- Topological rank on a finite control-flow DAG: number of strict ancestors of location `l`. -/
private noncomputable def topoRank {L : Type u} {Γ : Type v} {P : Type w}
    [Fintype L] (A : ThresholdAutomaton L Γ P) (l : L) : ℕ := by
  classical
  exact (Finset.univ.filter fun l' : L => Relation.TransGen A.ControlFlowEdge l' l).card

private lemma topoRank_lt_of_edge {L : Type u} {Γ : Type v} {P : Type w}
    [Fintype L] {A : ThresholdAutomaton L Γ P} (hacyc : A.ControlFlowAcyclic)
    {l₁ l₂ : L} (hedge : A.ControlFlowEdge l₁ l₂) :
    topoRank A l₁ < topoRank A l₂ := by
  classical
  unfold topoRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨l₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.single hedge⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (ThresholdAutomaton.controlFlowAcyclic_iff.mp hacyc).irrefl l₁
  · intro l' hl'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl' ⊢
    exact Relation.TransGen.tail hl' hedge

/-- Summary of total counter inflow/outflow and shared-variable deltas along a concrete run. -/
private lemma mtr_monotone_balance {L : Type u} {Γ : Type v} {P : Type w}
    [DecidableEq L] [Fintype P]
    {A : ThresholdAutomaton L Γ P} (hmono : A.IsMonotone)
    {σ₁ σ₂ : Config L Γ P} {rs : List (Rule L Γ P)}
    (hmtr : (counterSystem A).MTr σ₁ rs σ₂) :
    σ₂.p = σ₁.p ∧
    (∀ r ∈ rs, r ∈ A.rules) ∧
    (∀ l : L, σ₂.k l + (rs.filter fun r => r.fromLoc = l).length =
      σ₁.k l + (rs.filter fun r => r.toLoc = l).length) ∧
    (∀ x : Γ, (σ₂.g x : ℤ) = (σ₁.g x : ℤ) + (rs.map fun r => r.update x).sum) := by
  induction hmtr with
  | refl =>
    exact ⟨rfl, fun _ h => absurd h List.not_mem_nil, fun _ => by simp, fun _ => by simp⟩
  | @stepL s₁ r s₂ rs' s₃ htr _ ih =>
    obtain ⟨hadm, hrmem, hp, hck, _, hsh⟩ := counterSystem_tr_iff.mp htr
    obtain ⟨_, hkeq⟩ := counterStep_iff.mp hck
    obtain ⟨hp_ih, hmem_ih, hk_ih, hg_ih⟩ := ih
    refine ⟨hp_ih.trans hp, fun r' hr' => ?_, fun l => ?_, fun x => ?_⟩
    · rcases List.mem_cons.mp hr' with rfl | hr''
      · exact hrmem
      · exact hmem_ih r' hr''
    · have h1 := hkeq l
      have h2 := hk_ih l
      simp only [List.filter_cons]
      split_ifs at h1 with hfl htl htl
      · have hfl' : r.fromLoc = l := hfl.symm
        have htl' : r.toLoc = l := htl.symm
        simp only [hfl', htl', decide_true, ↓reduceIte, List.length_cons]
        omega
      · have hfl' : r.fromLoc = l := hfl.symm
        have htl' : r.toLoc ≠ l := Ne.symm htl
        simp only [hfl', htl', decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        omega
      · have hfl' : r.fromLoc ≠ l := Ne.symm hfl
        have htl' : r.toLoc = l := htl.symm
        simp only [hfl', htl', decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        omega
      · have hfl' : r.fromLoc ≠ l := Ne.symm hfl
        have htl' : r.toLoc ≠ l := Ne.symm htl
        simp only [hfl', htl', decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
    · have hrst := ((ThresholdAutomaton.isMonotone_iff.mp hmono) r hrmem).2
      have hnotmem : x ∉ r.resets := by rw [hrst]; exact Finset.notMem_empty x
      have hupd := (hsh x).2 hnotmem
      have hgx := hg_ih x
      simp only [List.map_cons, List.sum_cons]
      linarith

/-- Compress a constant-`ḡ` concrete execution of a monotone control-flow acyclic TA into a
`CompressedBlockRun` of length at most `A.rules.card`. -/
private lemma compress_const_segment {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [Finite L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hsep : D.UnitSeparated A.resilience) (hunit : A.UnitUpdates)
    (hmono : A.IsMonotone) (hacyc : A.ControlFlowAcyclic)
    {σ₁ σ₂ : Config L Γ P} {rs : List (Rule L Γ P)} {ss : List (Config L Γ P)}
    (hadm : A.Admissible σ₁.p)
    (hex : (counterSystem A).Execution σ₁ rs σ₂ ss)
    (hconst : ∀ s ∈ ss, (s.toAbsConfig D).g = (σ₁.toAbsConfig D).g) :
    ∃ run : CompressedBlockRun A D σ₁ σ₂, run.crs.length ≤ A.rules.card := by
  classical
  have _ : Fintype L := Fintype.ofFinite L
  have hord := hsep.strictlyOrdered
  set gBar : Γ → Fin (d + 2) := (σ₁.toAbsConfig D).g
  obtain ⟨hp_eq, hmem_all, hk_bal, hg_bal⟩ := mtr_monotone_balance hmono hex.to_mTr
  -- Every rule appearing in `rs` has its abstract guard satisfied at `gBar`, with `gBar → gBar`.
  have hrule_props : ∀ r ∈ rs,
      r ∈ A.rules ∧
      AbsGuard.eval (D.absRule r).guard gBar ∧
      absSharedStep (D.absRule r) gBar gBar := by
    intro r hr
    obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hr
    have htr := counterSystem_tr_iff.mp (hex.trans i hi)
    have hsi_mem : ss[i]'(by rw [hex.length]; omega) ∈ ss := List.getElem_mem _
    have hsj_mem : ss[i + 1]'(by rw [hex.length]; omega) ∈ ss := List.getElem_mem _
    have hgi : ((ss[i]'(by rw [hex.length]; omega)).toAbsConfig D).g = gBar := hconst _ hsi_mem
    have hgj : ((ss[i + 1]'(by rw [hex.length]; omega)).toAbsConfig D).g = gBar := hconst _ hsj_mem
    rw [hri] at htr
    refine ⟨htr.2.1, ?_, ?_⟩
    · have hg_eval := (D.absGuard_eval_iff hord htr.1
        (fun x => D.inInterval_abstractVal _ _)
        ((ThresholdDomain.coversTA_iff.mp hcov) r htr.2.1)).mpr htr.2.2.2.2.1
      change AbsGuard.eval (D.absGuard r.guard) gBar
      rw [← hgi]
      exact hg_eval
    · have hsh := concrete_to_abs_sharedStep hsep hunit htr.1 htr.2.1 htr.2.2.2.2.2
      have hgj' : (fun x => D.abstractVal (ss[i]'(by rw [hex.length]; omega)).p
          ((ss[i + 1]'(by rw [hex.length]; omega)).g x)) = gBar := by
        rw [← htr.2.2.1]; exact hgj
      rw [hgj'] at hsh
      change absSharedStep (D.absRule r)
        ((ss[i]'(by rw [hex.length]; omega)).toAbsConfig D).g gBar at hsh
      rw [hgi] at hsh
      exact hsh
  -- Active rules appearing in `rs`, sorted by non-decreasing `topoRank r.fromLoc`.
  let activeSet : Finset (Rule L Γ P) := A.rules.filter fun r => 0 < rs.count r
  let active : List (Rule L Γ P) :=
    activeSet.toList.mergeSort (fun r₁ r₂ => decide (topoRank A r₁.fromLoc ≤ topoRank A r₂.fromLoc))
  have hactive_perm : active.Perm activeSet.toList := List.mergeSort_perm _ _
  have hactive_nodup : active.Nodup := hactive_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hactive_len : active.length ≤ A.rules.card := by
    rw [hactive_perm.length_eq, Finset.length_toList]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hactive_mem : ∀ r, r ∈ active ↔ r ∈ rs := by
    intro r
    rw [hactive_perm.mem_iff, Finset.mem_toList, Finset.mem_filter, List.count_pos_iff]
    exact ⟨fun h => h.2, fun h => ⟨hmem_all r h, h⟩⟩
  have hactive_sorted :
      active.Pairwise fun r₁ r₂ => topoRank A r₁.fromLoc ≤ topoRank A r₂.fromLoc := by
    have hp := List.pairwise_mergeSort
      (le := fun r₁ r₂ : Rule L Γ P => decide (topoRank A r₁.fromLoc ≤ topoRank A r₂.fromLoc))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (by intro a b; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact le_total _ _)
      activeSet.toList
    exact hp.imp fun h => of_decide_eq_true h
  -- Rewrite sums over `rs` in terms of `active` with multiplicities `rs.count r`.
  have hfilter_sum : ∀ (P_pred : Rule L Γ P → Bool),
      (rs.filter P_pred).length =
        ((active.filter P_pred).map fun r => rs.count r).sum := by
    intro P_pred
    have hcount_sum : ∀ (ys l : List (Rule L Γ P)),
        l.Nodup → (∀ r ∈ ys, r ∈ l) →
        (ys.filter P_pred).length = ((l.filter P_pred).map fun r => ys.count r).sum := by
      intro ys
      induction ys with
      | nil =>
        intro l _ _
        simp only [List.filter_nil, List.length_nil, List.count_nil]
        exact (List.sum_eq_zero fun n hn => by
          simp only [List.mem_map] at hn
          rcases hn with ⟨_, _, rfl⟩
          rfl).symm
      | cons r₀ tl ih =>
        intro l hnd hcov_l
        have hcov_tl : ∀ r ∈ tl, r ∈ l := fun r hr => hcov_l r (List.mem_cons_of_mem _ hr)
        have hih := ih l hnd hcov_tl
        have hr0_mem : r₀ ∈ l := hcov_l r₀ (List.mem_cons_self ..)
        have hstep : ∀ (xs : List (Rule L Γ P)), xs.Nodup →
            ((xs.map fun r => (r₀ :: tl).count r).sum) =
              (xs.map fun r => tl.count r).sum + if r₀ ∈ xs then 1 else 0 := by
          intro xs hxs
          induction xs with
          | nil => simp
          | cons a as iha =>
            obtain ⟨hanot, hasnd⟩ := List.nodup_cons.mp hxs
            simp only [List.map_cons, List.sum_cons, iha hasnd]
            by_cases ha : a = r₀
            · subst ha
              simp [hanot]; omega
            · simp [Ne.symm ha]; omega
        rw [List.filter_cons]
        have hnd_f : (l.filter P_pred).Nodup := hnd.filter _
        rw [hstep (l.filter P_pred) hnd_f, ← hih]
        by_cases hP : P_pred r₀ = true
        · simp [hP, hr0_mem]
        · simp [hP]
    exact hcount_sum rs active hactive_nodup (fun r hr => (hactive_mem r).mpr hr)
  have hg_sum_active : ∀ x : Γ,
      (rs.map fun r => r.update x).sum =
        (active.map fun r => (rs.count r : ℤ) * r.update x).sum := by
    intro x
    have haux : ∀ (ys l : List (Rule L Γ P)), l.Nodup → (∀ r ∈ ys, r ∈ l) →
        (ys.map fun r => r.update x).sum =
          (l.map fun r => (ys.count r : ℤ) * r.update x).sum := by
      intro ys
      induction ys with
      | nil =>
        intro l _ _
        simp only [List.map_nil, List.sum_nil, List.count_nil, Nat.cast_zero, zero_mul]
        exact (List.sum_eq_zero fun n hn => by
          simp only [List.mem_map] at hn
          rcases hn with ⟨_, _, rfl⟩
          rfl).symm
      | cons r₀ tl ih =>
        intro l hnd hcov_l
        have hih := ih l hnd (fun r hr => hcov_l r (List.mem_cons_of_mem _ hr))
        have hr0_mem : r₀ ∈ l := hcov_l r₀ (List.mem_cons_self ..)
        have hstep : ∀ (xs : List (Rule L Γ P)), xs.Nodup →
            (xs.map fun r => ((r₀ :: tl).count r : ℤ) * r.update x).sum =
              (xs.map fun r => (tl.count r : ℤ) * r.update x).sum +
                if r₀ ∈ xs then r₀.update x else 0 := by
          intro xs hxs
          induction xs with
          | nil => simp
          | cons a as iha =>
            obtain ⟨hanot, hasnd⟩ := List.nodup_cons.mp hxs
            simp only [List.map_cons, List.sum_cons, iha hasnd]
            by_cases ha : a = r₀
            · subst ha
              simp only [List.count_cons_self, Nat.cast_add, Nat.cast_one, List.mem_cons,
                true_or, ↓reduceIte, hanot]
              linarith
            · have hne : (r₀ == a) = false := beq_false_of_ne (Ne.symm ha)
              simp only [List.count_cons, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
                List.mem_cons, Ne.symm ha, false_or]
              linarith
        simp only [List.map_cons, List.sum_cons, hih, hstep l hnd, hr0_mem, ↓reduceIte]
        linarith
    exact haux rs active hactive_nodup (fun r hr => (hactive_mem r).mpr hr)
  -- Build the compressed block run inductively over suffixes of `active`.
  have hbuild : ∀ (pref suff : List (Rule L Γ P)),
      pref ++ suff = active →
      ∀ (kCur : L → ℕ) (gCur : Γ → ℕ),
      (∀ l : L, kCur l + ((pref.filter fun r => r.fromLoc = l).map fun r => rs.count r).sum =
        σ₁.k l + ((pref.filter fun r => r.toLoc = l).map fun r => rs.count r).sum) →
      (∀ x : Γ, (gCur x : ℤ) =
        (σ₁.g x : ℤ) + (pref.map fun r => (rs.count r : ℤ) * r.update x).sum) →
      ∃ run : CompressedBlockRun A D ⟨kCur, gCur, σ₁.p⟩ σ₂,
        run.crs.length = suff.length := by
    intro pref suff
    induction suff generalizing pref with
    | nil =>
      intro hps kCur gCur hk_cur hg_cur
      rw [List.append_nil] at hps
      subst hps
      have hkeq : kCur = σ₂.k := by
        funext l
        have h1 := hk_cur l
        have h2 := hk_bal l
        rw [hfilter_sum (fun r => decide (r.fromLoc = l)),
            hfilter_sum (fun r => decide (r.toLoc = l))] at h2
        omega
      have hgeq : gCur = σ₂.g := by
        funext x
        have h1 := hg_cur x
        have h2 := hg_bal x
        rw [hg_sum_active x] at h2
        omega
      have hcfg : (⟨kCur, gCur, σ₁.p⟩ : Config L Γ P) = σ₂ :=
        Config.ext hkeq hgeq hp_eq.symm
      rw [hcfg]
      exact ⟨CompressedBlockRun.refl A D σ₂, rfl⟩
    | cons r rest ih =>
      intro hps kCur gCur hk_cur hg_cur
      have hr_in_active : r ∈ active := by rw [← hps]; simp
      have hr_in_rs : r ∈ rs := (hactive_mem r).mp hr_in_active
      obtain ⟨hrmem, hguard_r, hsh_r⟩ := hrule_props r hr_in_rs
      have hc_pos : 1 ≤ rs.count r := List.count_pos_iff.mpr hr_in_rs
      have hfrom_ne_to : r.fromLoc ≠ r.toLoc := by
        intro heq
        have hlt := topoRank_lt_of_edge hacyc
          (ThresholdAutomaton.controlFlowEdge_iff.mpr ⟨r, hrmem, rfl, rfl⟩)
        rw [heq] at hlt; exact lt_irrefl _ hlt
      -- Every rule in `r :: rest` has `topoRank r.fromLoc ≤ topoRank r'.fromLoc`,
      -- hence no rule in `r :: rest` has `r'.toLoc = r.fromLoc`!
      have hno_in_suff : ∀ r' ∈ r :: rest, r'.toLoc ≠ r.fromLoc := by
        intro r' hr' hto
        have hr'_in_active : r' ∈ active := by rw [← hps]; exact List.mem_append_right _ hr'
        have hr'_mem : r' ∈ A.rules := (hrule_props r' ((hactive_mem r').mp hr'_in_active)).1
        have hrank_lt : topoRank A r'.fromLoc < topoRank A r.fromLoc := by
          rw [← hto]
          exact topoRank_lt_of_edge hacyc
            (ThresholdAutomaton.controlFlowEdge_iff.mpr ⟨r', hr'_mem, rfl, rfl⟩)
        rcases List.mem_cons.mp hr' with rfl | hr'_rest
        · exact lt_irrefl _ hrank_lt
        · have hpw := hactive_sorted
          rw [← hps, List.pairwise_append] at hpw
          have hle := (List.pairwise_cons.mp hpw.2.1).1 r' hr'_rest
          omega
      have hfilt_in : (active.filter fun r' => decide (r'.toLoc = r.fromLoc)) =
          (pref.filter fun r' => decide (r'.toLoc = r.fromLoc)) := by
        rw [← hps, List.filter_append]
        have hempty : ((r :: rest).filter fun r' => decide (r'.toLoc = r.fromLoc)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro r' hr'
          simp [hno_in_suff r' hr']
        rw [hempty, List.append_nil]
      have hfilt_out : ((active.filter fun r' => decide (r'.fromLoc = r.fromLoc)).map
            fun r' => rs.count r').sum =
          ((pref.filter fun r' => decide (r'.fromLoc = r.fromLoc)).map
            fun r' => rs.count r').sum +
          (((r :: rest).filter fun r' => decide (r'.fromLoc = r.fromLoc)).map
            fun r' => rs.count r').sum := by
        rw [← hps, List.filter_append, List.map_append, List.sum_append]
      have hk_avail : rs.count r ≤ kCur r.fromLoc := by
        have h1 := hk_cur r.fromLoc
        have h2 := hk_bal r.fromLoc
        rw [hfilter_sum (fun r' => decide (r'.fromLoc = r.fromLoc)),
            hfilter_sum (fun r' => decide (r'.toLoc = r.fromLoc)), hfilt_in, hfilt_out] at h2
        have hhead : rs.count r ≤
            (((r :: rest).filter fun r' => decide (r'.fromLoc = r.fromLoc)).map
              fun r' => rs.count r').sum := by
          simp only [List.filter_cons, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
          exact Nat.le_add_right _ _
        omega
      -- Shared-variable monotonicity: `σ₁.g x ≤ gCur x ≤ gNext x ≤ σ₂.g x`, so all lie in `gBar x`.
      have hmono_nonneg : ∀ r' ∈ active, ∀ x : Γ, 0 ≤ r'.update x := fun r' hr' x =>
        ((ThresholdAutomaton.isMonotone_iff.mp hmono) r'
          (hrule_props r' ((hactive_mem r').mp hr')).1).1 x
      have hr_rst_empty : r.resets = ∅ := ((ThresholdAutomaton.isMonotone_iff.mp hmono) r hrmem).2
      let c := rs.count r
      let kNext : L → ℕ := fun l =>
        if l = r.fromLoc then kCur r.fromLoc - c
        else if l = r.toLoc then kCur r.toLoc + c
        else kCur l
      let gNext : Γ → ℕ := fun x => gCur x + c * (r.update x).toNat
      have hr_upd_nonneg : ∀ x : Γ, 0 ≤ r.update x :=
        ((ThresholdAutomaton.isMonotone_iff.mp hmono) r hrmem).1
      have hgNext_eq : ∀ x : Γ, (gNext x : ℤ) = (gCur x : ℤ) + (c : ℤ) * r.update x := by
        intro x
        simp only [gNext, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (hr_upd_nonneg x)]
      have hsum_nonneg : ∀ (xs : List (Rule L Γ P)), (∀ r' ∈ xs, r' ∈ active) → ∀ x : Γ,
          0 ≤ (xs.map fun r' => (rs.count r' : ℤ) * r'.update x).sum := by
        intro xs hxs x
        induction xs with
        | nil => simp
        | cons a as iha =>
          simp only [List.map_cons, List.sum_cons]
          have ha := mul_nonneg (Int.natCast_nonneg (rs.count a))
            (hmono_nonneg a (hxs a (List.mem_cons_self ..)) x)
          have has := iha (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
          linarith
      have hg_bounds : ∀ x : Γ,
          σ₁.g x ≤ gCur x ∧ gCur x ≤ gNext x ∧ gNext x ≤ σ₂.g x := by
        intro x
        have hpref_nn : 0 ≤ (pref.map fun r' => (rs.count r' : ℤ) * r'.update x).sum :=
          hsum_nonneg pref (fun r' hr' => by rw [← hps]; exact List.mem_append_left _ hr') x
        have hrest_nn : 0 ≤ (rest.map fun r' => (rs.count r' : ℤ) * r'.update x).sum :=
          hsum_nonneg rest (fun r' hr' => by
            rw [← hps]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hr')) x
        have htot := hg_bal x
        rw [hg_sum_active x, ← hps, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons] at htot
        have hcur_eq := hg_cur x
        have hnxt_eq := hgNext_eq x
        have hcu_nn : 0 ≤ (c : ℤ) * r.update x :=
          mul_nonneg (Int.natCast_nonneg _) (hr_upd_nonneg x)
        have h1 : (σ₁.g x : ℤ) ≤ (gCur x : ℤ) := by linarith
        have h2 : (gCur x : ℤ) ≤ (gNext x : ℤ) := by linarith
        have h3 : (gNext x : ℤ) ≤ (σ₂.g x : ℤ) := by linarith
        exact ⟨Int.ofNat_le.mp h1, Int.ofNat_le.mp h2, Int.ofNat_le.mp h3⟩
      have hmem_end : σ₂ ∈ ss := by
        have := hex.last
        rw [← this]; exact List.getElem_mem _
      have hg2_abs : (σ₂.toAbsConfig D).g = gBar := hconst σ₂ hmem_end
      have hin_gBar : ∀ g : Γ → ℕ, (∀ x, σ₁.g x ≤ g x ∧ g x ≤ σ₂.g x) →
          ∀ x : Γ, D.InInterval σ₁.p (g x) (gBar x) := by
        intro g hgb x
        have h1 : D.abstractVal σ₁.p (σ₁.g x) ≤ D.abstractVal σ₁.p (g x) :=
          abstractVal_mono hord hadm (hgb x).1
        have h2 : D.abstractVal σ₁.p (g x) ≤ D.abstractVal σ₁.p (σ₂.g x) :=
          abstractVal_mono hord hadm (hgb x).2
        have h2eq : D.abstractVal σ₁.p (σ₂.g x) = gBar x := by
          have := congrFun hg2_abs x
          simpa [Config.toAbsConfig_g, hp_eq] using this
        have heq : D.abstractVal σ₁.p (g x) = gBar x :=
          le_antisymm (h2eq ▸ h2) h1
        exact (D.abstractVal_eq_iff hord hadm (g x) (gBar x)).mp heq
      have hcur_in : ∀ x, D.InInterval σ₁.p (gCur x) (gBar x) :=
        hin_gBar gCur (fun x => ⟨(hg_bounds x).1, le_trans (hg_bounds x).2.1 (hg_bounds x).2.2⟩)
      have hnxt_in : ∀ x, D.InInterval σ₁.p (gNext x) (gBar x) :=
        hin_gBar gNext (fun x => ⟨le_trans (hg_bounds x).1 (hg_bounds x).2.1, (hg_bounds x).2.2⟩)
      have hcur_abs : (fun x => D.abstractVal σ₁.p (gCur x)) = gBar :=
        funext fun x => (D.abstractVal_eq_iff hord hadm _ _).mpr (hcur_in x)
      have hnxt_abs : (fun x => D.abstractVal σ₁.p (gNext x)) = gBar :=
        funext fun x => (D.abstractVal_eq_iff hord hadm _ _).mpr (hnxt_in x)
      -- Construct the 1-block run for `r^c`.
      let stepRun : CompressedBlockRun A D ⟨kCur, gCur, σ₁.p⟩ ⟨kNext, gNext, σ₁.p⟩ :=
        { p := σ₁.p
          ks := [kCur, kNext]
          cgs := [gCur, gNext]
          crs := [r]
          cs := [c]
          ks_len := rfl
          cgs_len := rfl
          cs_len := rfl
          p_start := rfl
          p_end := rfl
          start_eq := ⟨rfl, rfl⟩
          end_eq := ⟨rfl, rfl⟩
          rule_mem := fun i hi => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; exact hrmem
          counter_rel := fun i hi => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            refine counterStepPow_iff.mpr ⟨hc_pos, by omega, fun _ => hk_avail, fun l => ?_⟩
            by_cases hfl : l = r.fromLoc
            · subst hfl; simp [kNext, hfrom_ne_to]; omega
            · by_cases htl : l = r.toLoc
              · subst htl; simp [kNext, hfl]
              · simp [kNext, hfl, htl]
          shared_update := fun i hi x _ => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            exact hgNext_eq x
          shared_reset := fun i hi x hx => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hx ⊢
            rw [hr_rst_empty] at hx; exact absurd hx (Finset.notMem_empty x)
          guard_start := fun i hi => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            simp only [List.getElem_cons_zero]
            exact (D.absGuard_eval_iff hord hadm hcur_in
              ((ThresholdDomain.coversTA_iff.mp hcov) r hrmem)).mp hguard_r
          pre_last_guard := fun i hi hc1 => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hc1 ⊢
            -- `gNext x - r.update x` lies between `gCur x` and `gNext x`, hence in `gBar x`!
            let gPre : Γ → ℕ := fun x => gCur x + (c - 1) * (r.update x).toNat
            have hgPre_eq : ∀ x : Γ, preLastShared r gNext x = (gPre x : ℤ) := by
              intro x
              have hnot : x ∉ r.resets := by rw [hr_rst_empty]; exact Finset.notMem_empty x
              simp only [preLastShared_of_notMem hnot, gPre, hgNext_eq x,
                Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (hr_upd_nonneg x)]
              have hc1' : (c - 1 : ℕ) + 1 = c := by omega
              have hcast : ((c - 1 : ℕ) : ℤ) + 1 = (c : ℤ) := by exact_mod_cast hc1'
              rw [← hcast, add_mul, one_mul]
              linarith
            have hpre_in : ∀ x, D.InInterval σ₁.p (gPre x) (gBar x) :=
              hin_gBar gPre (fun x => ⟨le_trans (hg_bounds x).1 (Nat.le_add_right _ _), by
                have h1 : gPre x ≤ gNext x := by
                  dsimp only [gPre, gNext]
                  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le c 1)) _
                exact le_trans h1 (hg_bounds x).2.2⟩)
            have hguard_pre : Guard.eval r.guard σ₁.p gPre :=
              (D.absGuard_eval_iff hord hadm hpre_in
                ((ThresholdDomain.coversTA_iff.mp hcov) r hrmem)).mp hguard_r
            have hguard_int := (Guard.eval_iff_evalInt r.guard σ₁.p gPre).mp hguard_pre
            have hfun : preLastShared r gNext = fun x => (gPre x : ℤ) := funext hgPre_eq
            rw [hfun]; exact hguard_int
          abs_shared := fun i hi => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            change absSharedStep (D.absRule r)
              (fun x => D.abstractVal σ₁.p (gCur x)) (fun x => D.abstractVal σ₁.p (gNext x))
            rw [hcur_abs, hnxt_abs]
            exact hsh_r
          const_if_gt_one := fun i hi _ => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            rw [hcur_abs, hnxt_abs] }
      have hps' : (pref ++ [r]) ++ rest = active := by simpa [List.append_assoc] using hps
      obtain ⟨restRun, hrest_len⟩ := ih (pref ++ [r]) hps' kNext gNext
        (fun l => by
          have h1 := hk_cur l
          simp only [List.filter_append, List.map_append, List.sum_append, List.filter_cons,
            List.filter_nil]
          by_cases hfl : l = r.fromLoc
          · subst hfl
            have hnt : r.toLoc ≠ r.fromLoc := Ne.symm hfrom_ne_to
            simp [kNext, hnt]; omega
          · by_cases htl : l = r.toLoc
            · subst htl
              have hnf : r.fromLoc ≠ r.toLoc := hfrom_ne_to
              simp [kNext, hfl, hnf]; omega
            · have hnf : r.fromLoc ≠ l := Ne.symm hfl
              have hnt : r.toLoc ≠ l := Ne.symm htl
              simp [kNext, hfl, htl, hnf, hnt]; omega)
        (fun x => by
          rw [hgNext_eq x, hg_cur x]
          simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          linarith)
      exact ⟨stepRun.append restRun, by simp [CompressedBlockRun.append, stepRun, hrest_len]⟩
  obtain ⟨run, hlen⟩ := hbuild [] active rfl σ₁.k σ₁.g (fun _ => by simp) (fun _ => by simp)
  exact ⟨run, hlen ▸ hactive_len⟩

/-! ### Main Compression Theorem for Monotone Acyclic TAs -/

/-- Potential function `∑ x, (ḡ x).val ≤ |Γ| * (d + 1)`. -/
private def intervalPotential {Γ : Type v} {d : ℕ} [Fintype Γ]
    (g : Γ → Fin (d + 2)) : ℕ :=
  ∑ x : Γ, (g x).val

private lemma intervalPotential_le {Γ : Type v} {d : ℕ} [Fintype Γ] (g : Γ → Fin (d + 2)) :
    intervalPotential g ≤ Fintype.card Γ * (d + 1) := by
  unfold intervalPotential
  calc ∑ x : Γ, (g x).val ≤ ∑ _x : Γ, (d + 1) := Finset.sum_le_sum fun x _ => by omega
    _ = Fintype.card Γ * (d + 1) := by simp

private lemma intervalPotential_lt_of_le_ne {Γ : Type v} {d : ℕ} [Fintype Γ]
    {g₁ g₂ : Γ → Fin (d + 2)} (hle : ∀ x, g₁ x ≤ g₂ x) (hne : g₁ ≠ g₂) :
    intervalPotential g₁ < intervalPotential g₂ := by
  have hex : ∃ x : Γ, g₁ x < g₂ x := by
    by_contra hall
    push Not at hall
    apply hne
    funext x
    exact le_antisymm (hle x) (hall x)
  obtain ⟨x₀, hx₀⟩ := hex
  exact Finset.sum_lt_sum (fun x _ => hle x) ⟨x₀, Finset.mem_univ _, hx₀⟩

/-- **Bounded Compression Theorem for Monotone Acyclic Threshold Automata**:
every concrete execution of a monotone (`uv ≥ 0, τ = ∅`) control-flow acyclic TA with unit updates
and unit-separated thresholds compresses to a `CompressedBlockRun` of length at most
`monotoneAcyclicBound A d`. -/
theorem monotone_acyclic_compress {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [Finite L] [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hsep : D.UnitSeparated A.resilience) (hunit : A.UnitUpdates)
    (hmono : A.IsMonotone) (hacyc : A.ControlFlowAcyclic)
    {σ₁ σ₂ : Config L Γ P} {rs : List (Rule L Γ P)} {ss : List (Config L Γ P)}
    (hadm : A.Admissible σ₁.p)
    (hex : (counterSystem A).Execution σ₁ rs σ₂ ss) :
    ∃ run : CompressedBlockRun A D σ₁ σ₂, run.crs.length ≤ monotoneAcyclicBound A d := by
  have _ : Fintype L := Fintype.ofFinite L
  have hord := hsep.strictlyOrdered
  -- Monotonicity of `toAbsConfig.g` along any execution.
  have hstep_le : ∀ {s₁ s₂ : Config L Γ P} {r : Rule L Γ P},
      (counterSystem A).Tr s₁ r s₂ →
      ∀ x : Γ, (s₁.toAbsConfig D).g x ≤ (s₂.toAbsConfig D).g x := by
    intro s₁ s₂ r htr x
    obtain ⟨hs1_adm, hrmem, hp, _, _, hsh⟩ := counterSystem_tr_iff.mp htr
    obtain ⟨hu, hrst⟩ := (ThresholdAutomaton.isMonotone_iff.mp hmono) r hrmem
    have hnot : x ∉ r.resets := by rw [hrst]; exact Finset.notMem_empty x
    have hupd := (hsh x).2 hnot
    have hgle : s₁.g x ≤ s₂.g x := by have := hu x; omega
    change D.abstractVal s₁.p (s₁.g x) ≤ D.abstractVal s₂.p (s₂.g x)
    rw [hp]
    exact abstractVal_mono hord hs1_adm hgle
  have hmtr_le : ∀ {s₁ s₂ : Config L Γ P} {rs' : List (Rule L Γ P)},
      (counterSystem A).MTr s₁ rs' s₂ →
      ∀ x : Γ, (s₁.toAbsConfig D).g x ≤ (s₂.toAbsConfig D).g x := by
    intro s₁ s₂ rs' hmtr
    induction hmtr with
    | refl => intro _; exact le_rfl
    | stepL htr _ ih => intro x; exact le_trans (hstep_le htr x) (ih x)
  -- Strong induction on the potential gap `Δ = Φ(ḡ₂) - Φ(ḡ₁)`.
  have hind : ∀ Δ : ℕ, ∀ {s₁ s₂ : Config L Γ P} {rs' : List (Rule L Γ P)}
      {ss' : List (Config L Γ P)},
      A.Admissible s₁.p →
      (counterSystem A).Execution s₁ rs' s₂ ss' →
      intervalPotential (s₂.toAbsConfig D).g - intervalPotential (s₁.toAbsConfig D).g ≤ Δ →
      ∃ run : CompressedBlockRun A D s₁ s₂,
        run.crs.length ≤ (Δ + 1) * A.rules.card + Δ := by
    intro Δ
    induction Δ with
    | zero =>
      intro s₁ s₂ rs' ss' hs1_adm hex' hΔ
      have hge : intervalPotential (s₁.toAbsConfig D).g ≤
          intervalPotential (s₂.toAbsConfig D).g :=
        Finset.sum_le_sum fun x _ => hmtr_le hex'.to_mTr x
      have hconst : ∀ s ∈ ss', (s.toAbsConfig D).g = (s₁.toAbsConfig D).g := by
        intro s hs
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
        have h1 : ∀ x, (s₁.toAbsConfig D).g x ≤ ((ss'[i]'hi).toAbsConfig D).g x :=
          hmtr_le (hex'.take i hi).to_mTr
        have h2 : ∀ x, ((ss'[i]'hi).toAbsConfig D).g x ≤ (s₂.toAbsConfig D).g x :=
          hmtr_le (hex'.drop i hi).to_mTr
        by_contra hne
        have hlt := intervalPotential_lt_of_le_ne h1 (Ne.symm hne)
        have hle2 : intervalPotential ((ss'[i]'hi).toAbsConfig D).g ≤
            intervalPotential (s₂.toAbsConfig D).g := Finset.sum_le_sum fun x _ => h2 x
        omega
      obtain ⟨run, hlen⟩ := compress_const_segment hcov hsep hunit hmono hacyc hs1_adm hex' hconst
      exact ⟨run, by simpa using hlen⟩
    | succ Δ ih =>
      intro s₁ s₂ rs' ss' hs1_adm hex' hΔ
      by_cases hconst_all : ∀ s ∈ ss', (s.toAbsConfig D).g = (s₁.toAbsConfig D).g
      · obtain ⟨run, hlen⟩ :=
          compress_const_segment hcov hsep hunit hmono hacyc hs1_adm hex' hconst_all
        refine ⟨run, le_trans hlen ?_⟩
        nlinarith
      · -- Find the first index `t + 1` in `ss'` where `toAbsConfig.g` differs from `s₁`.
        push Not at hconst_all
        obtain ⟨sBad, hsBad_mem, hsBad_ne⟩ := hconst_all
        obtain ⟨iBad, hiBad, rfl⟩ := List.getElem_of_mem hsBad_mem
        let badIdxs : Finset (Fin ss'.length) :=
          Finset.univ.filter fun i => (ss'[i.val].toAbsConfig D).g ≠ (s₁.toAbsConfig D).g
        have hbad_ne : badIdxs.Nonempty :=
          ⟨⟨iBad, hiBad⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsBad_ne⟩⟩
        let iMin : Fin ss'.length := badIdxs.min' hbad_ne
        have hiMin_ne : (ss'[iMin.val].toAbsConfig D).g ≠ (s₁.toAbsConfig D).g :=
          (Finset.mem_filter.mp (Finset.min'_mem badIdxs hbad_ne)).2
        have hiMin_pos : 0 < iMin.val := by
          by_contra h0
          have hval0 : iMin.val = 0 := by omega
          have hs0 : ss'[iMin.val] = s₁ := by simp only [hval0]; exact hex'.start
          exact hiMin_ne (congrArg (fun s => (s.toAbsConfig D).g) hs0)
        let t : ℕ := iMin.val - 1
        have ht_lt : t < rs'.length := by have := hex'.length; omega
        have ht1_eq : t + 1 = iMin.val := by omega
        -- Prefix `[0..t]` has constant `toAbsConfig.g = s₁.toAbsConfig.g`.
        have hex_pref := hex'.take t (by have := hex'.length; omega)
        have hconst_pref : ∀ s ∈ ss'.take (t + 1), (s.toAbsConfig D).g = (s₁.toAbsConfig D).g := by
          intro s hs
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
          simp only [List.length_take, lt_min_iff] at hj
          simp only [List.getElem_take]
          by_contra hne
          have hmem : (⟨j, hj.2⟩ : Fin ss'.length) ∈ badIdxs :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          have hle := Finset.min'_le badIdxs ⟨j, hj.2⟩ hmem
          have : iMin.val ≤ j := hle
          omega
        obtain ⟨runPref, hlenPref⟩ :=
          compress_const_segment hcov hsep hunit hmono hacyc hs1_adm hex_pref hconst_pref
        -- Single boundary step `ss'[t] → ss'[t + 1]` strictly increases `intervalPotential`.
        have htr_mid : (counterSystem A).Tr (ss'[t]'(by have := hex'.length; omega))
            (rs'[t]'ht_lt) (ss'[t + 1]'(by have := hex'.length; omega)) := hex'.trans t ht_lt
        let runMid := CompressedBlockRun.single hsep hunit htr_mid
        -- Suffix `[t + 1 ..]` has strictly smaller potential gap `≤ Δ`.
        have hex_suff := hex'.drop (t + 1) (by have := hex'.length; omega)
        have hst_mem : ss'[t]'(by have := hex'.length; omega) ∈ ss'.take (t + 1) := by
          have : (ss'.take (t + 1))[t]'(by rw [List.length_take]; have := hex'.length; omega) =
              ss'[t]'(by have := hex'.length; omega) := List.getElem_take
          rw [← this]; exact List.getElem_mem _
        have hgt_eq : ((ss'[t]'(by have := hex'.length; omega)).toAbsConfig D).g =
            (s₁.toAbsConfig D).g := hconst_pref _ hst_mem
        have hgt1_ne : ((ss'[t + 1]'(by have := hex'.length; omega)).toAbsConfig D).g ≠
            (s₁.toAbsConfig D).g := by simp only [ht1_eq]; exact hiMin_ne
        have hgt1_le : ∀ x, (s₁.toAbsConfig D).g x ≤
            ((ss'[t + 1]'(by have := hex'.length; omega)).toAbsConfig D).g x := by
          rw [← hgt_eq]; exact hstep_le htr_mid
        have hpot_lt : intervalPotential (s₁.toAbsConfig D).g <
            intervalPotential ((ss'[t + 1]'(by have := hex'.length; omega)).toAbsConfig D).g :=
          intervalPotential_lt_of_le_ne hgt1_le (Ne.symm hgt1_ne)
        have hs1_p_eq : (ss'[t + 1]'(by have := hex'.length; omega)).p = s₁.p :=
          counterSystem_mtr_p_eq (hex'.take (t + 1) (by have := hex'.length; omega)).to_mTr
        obtain ⟨runSuff, hlenSuff⟩ := ih (hs1_p_eq.symm ▸ hs1_adm) hex_suff (by omega)
        refine ⟨(runPref.append runMid).append runSuff, ?_⟩
        have hlen_app : ((runPref.append runMid).append runSuff).crs.length =
            runPref.crs.length + runMid.crs.length + runSuff.crs.length := by
          simp [CompressedBlockRun.append]
          omega
        have hmid_len : runMid.crs.length = 1 := rfl
        rw [hlen_app, hmid_len]
        nlinarith
  have hpot_bound : intervalPotential (σ₂.toAbsConfig D).g -
      intervalPotential (σ₁.toAbsConfig D).g ≤ Fintype.card Γ * (d + 1) :=
    le_trans (Nat.sub_le _ _) (intervalPotential_le _)
  exact hind (Fintype.card Γ * (d + 1)) hadm hex hpot_bound

end Papers.arxiv_2406_19880
