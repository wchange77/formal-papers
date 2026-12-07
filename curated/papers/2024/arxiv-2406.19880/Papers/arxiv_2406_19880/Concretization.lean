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

public import Papers.arxiv_2406_19880.Defs

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concretization, Spuriousness, and Abstraction Equivalences

This module formalizes Section 4 (`sec:spurious`: `Concretize`, `Cover`, `Reach`, Lemmas
`lem:gen-cov-pathequiv` and `lem:reach-cov-pathequiv`) and Section 6 (`sec:01-abstraction`:
Lemma `lem:zcsacs` and the unconditional equivalence `ZCS(Ā) ⊨ L_spec ↔ CS(A) ⊨ L_spec`)
from Baumeister et al., `arXiv:2406.19880`.

## Main definitions

* `counterStepPow`, `ConcretizeWitness`, `Concretize`: Concretization constraints for a sequence of
  abstract rules and abstract shared-variable vectors (Section 4).
* `IsNonSpuriousCover`, `IsNonSpuriousReach`, `IsNonSpuriousZReach`: Non-spuriousness predicates
  combining `Concretize` with `Cover` or `Reach`.
* `NonSelfDisabling`: Sharp guard/reset condition characterizing when `ZCS(Ā)` abstract paths
  lift directly to `ACS(Ā)` paths (`lem:zcsacs`).

## Main results

* `concretize_sound`: Every satisfying `ConcretizeWitness` expands to a valid concrete execution
  in `CS(A)`.
* `lem_gen_cov_pathequiv`: Lemma 1 (`lem:gen-cov-pathequiv`), equivalence of general coverability
  between `CS(A)` and non-spurious paths of `ACS(Ā)` under unit updates and unit-separated
  thresholds.
* `lem_reach_cov_pathequiv`: Lemma 2 (`lem:reach-cov-pathequiv`), equivalence of reachability
  between `CS(A)` and non-spurious paths of `ACS(Ā)`.
* `acs_path_to_zcs`, `lem_zcsacs_reach`, `lem_zcsacs_cover`: Lemma 6 (`lem:zcsacs`), unconditional
  `ACS → ZCS` projection and sharp repaired `ZCS ↔ ACS` equivalence under `NonSelfDisabling`.
* `zcs_nonspurious_reach_iff_cs`, `zcs_nonspurious_cover_iff_cs`: Unconditional precision of the
  `(0, 1)`-abstraction for non-spurious reachability and coverability (Section 6, line 967).
-/

public section

namespace Papers.arxiv_2406_19880

universe u v w

/-! ### Multi-Step Counter Updates and Concretization (`sec:spurious`) -/

/-- Effect of firing a single rule `fromLoc → toLoc` exactly `c ≥ 1` times on counter vectors. -/
def counterStepPow {L : Type u} [DecidableEq L]
    (k k' : L → ℕ) (fromLoc toLoc : L) (c : ℕ) : Prop :=
  1 ≤ c ∧
  1 ≤ k fromLoc ∧
  (fromLoc ≠ toLoc → c ≤ k fromLoc) ∧
  ∀ l : L, k' l + (if l = fromLoc then c else 0) = k l + (if l = toLoc then c else 0)

theorem counterStepPow_iff {L : Type u} [DecidableEq L]
    {k k' : L → ℕ} {fromLoc toLoc : L} {c : ℕ} :
    counterStepPow k k' fromLoc toLoc c ↔
      1 ≤ c ∧
      1 ≤ k fromLoc ∧
      (fromLoc ≠ toLoc → c ≤ k fromLoc) ∧
      ∀ l : L, k' l + (if l = fromLoc then c else 0) = k l + (if l = toLoc then c else 0) :=
  Iff.rfl

/-- The concrete shared-variable valuation immediately before the final (`c`-th) firing of rule `r`
in a block `r^c` (`c > 1`): reset variables are `0` (already reset by the first firing), while
non-reset variables equal `g_next x - r.update x`. -/
@[expose]
def preLastShared {L : Type u} {Γ : Type v} {P : Type w} [DecidableEq Γ]
    (r : Rule L Γ P) (gNext : Γ → ℕ) : Γ → ℤ :=
  fun x => if x ∈ r.resets then 0 else (gNext x : ℤ) - r.update x

@[simp]
theorem preLastShared_of_mem {L : Type u} {Γ : Type v} {P : Type w} [DecidableEq Γ]
    {r : Rule L Γ P} {gNext : Γ → ℕ} {x : Γ} (hx : x ∈ r.resets) :
    preLastShared r gNext x = 0 := by
  simp [preLastShared, hx]

@[simp]
theorem preLastShared_of_notMem {L : Type u} {Γ : Type v} {P : Type w} [DecidableEq Γ]
    {r : Rule L Γ P} {gNext : Γ → ℕ} {x : Γ} (hx : x ∉ r.resets) :
    preLastShared r gNext x = (gNext x : ℤ) - r.update x := by
  simp [preLastShared, hx]

/-- A satisfying assignment witnessing `Concretize(π̄)` for a sequence of abstract rules `rs`
and abstract shared-variable valuations `gs` (Section 4). -/
structure ConcretizeWitness {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    (A : ThresholdAutomaton L Γ P) (N : (P → ℕ) → ℕ) (D : ThresholdDomain P d)
    (rs : List (AbsRule L Γ d)) (gs : List (Γ → Fin (d + 2))) where
  /-- Parameter valuation `p ∈ P_RC`. -/
  p : P → ℕ
  /-- Concrete counter vectors `σ₀.k, ..., σₘ.k`. -/
  ks : List (L → ℕ)
  /-- Concrete shared-variable vectors `σ₀.g, ..., σₘ.g`. -/
  cgs : List (Γ → ℕ)
  /-- Concrete rules `r₀, ..., r_{m-1} ∈ A.rules` abstracting to `rs`. -/
  crs : List (Rule L Γ P)
  /-- Positive firing multiplicities `c₀, ..., c_{m-1} ≥ 1`. -/
  cs : List ℕ
  /-- Length match for counter vectors. -/
  ks_len : ks.length = rs.length + 1
  /-- Length match for shared-variable vectors. -/
  cgs_len : cgs.length = rs.length + 1
  /-- Length match for concrete rules. -/
  crs_len : crs.length = rs.length
  /-- Length match for multiplicities. -/
  cs_len : cs.length = rs.length
  /-- Initial configuration condition (`σ₀ ∈ Σ₀`). -/
  init : IsInitialConfig A N ⟨ks[0]'(by omega), cgs[0]'(by omega), p⟩
  /-- Each concrete rule belongs to `A.rules` and abstracts to the corresponding abstract rule. -/
  rule_mem : ∀ i (hi : i < rs.length),
    crs[i]'(by omega) ∈ A.rules ∧ D.absRule (crs[i]'(by omega)) = rs[i]
  /-- Counter-vector constraints for each block `rᵢ^{cᵢ}`. -/
  counter_rel : ∀ i (hi : i < rs.length),
    counterStepPow (ks[i]'(by omega)) (ks[i + 1]'(by omega))
      (crs[i]'(by omega)).fromLoc (crs[i]'(by omega)).toLoc (cs[i]'(by omega))
  /-- Non-reset shared-variable update constraints. -/
  shared_update : ∀ i (hi : i < rs.length), ∀ x : Γ,
    x ∉ (crs[i]'(by omega)).resets →
      ((cgs[i + 1]'(by omega)) x : ℤ) =
        ((cgs[i]'(by omega)) x : ℤ) + ((cs[i]'(by omega)) : ℤ) * (crs[i]'(by omega)).update x
  /-- Reset shared-variable constraints. -/
  shared_reset : ∀ i (hi : i < rs.length), ∀ x : Γ,
    x ∈ (crs[i]'(by omega)).resets → (cgs[i + 1]'(by omega)) x = 0
  /-- Interval membership `σᵢ.g[x] ∈ σ̄ᵢ.ḡ[x]` at every position. -/
  in_interval : ∀ i (hi : i < rs.length + 1) (hgs : i < gs.length), ∀ x : Γ,
    D.InInterval p ((cgs[i]'(by omega)) x) ((gs[i]'hgs) x)
  /-- Pre-final-firing guard check when `cᵢ > 1`. -/
  pre_last_guard : ∀ i (hi : i < rs.length),
    1 < cs[i]'(by omega) →
      Guard.evalInt (crs[i]'(by omega)).guard p
        (preLastShared (crs[i]'(by omega)) (cgs[i + 1]'(by omega)))

/-- Final concrete counter vector of a `ConcretizeWitness`. -/
@[expose]
def ConcretizeWitness.lastK {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    {rs : List (AbsRule L Γ d)} {gs : List (Γ → Fin (d + 2))}
    (w : ConcretizeWitness A N D rs gs) : L → ℕ :=
  w.ks[rs.length]'(by rw [w.ks_len]; omega)

theorem ConcretizeWitness.lastK_eq {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    {rs : List (AbsRule L Γ d)} {gs : List (Γ → Fin (d + 2))}
    (w : ConcretizeWitness A N D rs gs) :
    w.lastK = w.ks[rs.length]'(by rw [w.ks_len]; omega) := rfl

/-- Final concrete shared-variable vector of a `ConcretizeWitness`. -/
@[expose]
def ConcretizeWitness.lastG {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    {rs : List (AbsRule L Γ d)} {gs : List (Γ → Fin (d + 2))}
    (w : ConcretizeWitness A N D rs gs) : Γ → ℕ :=
  w.cgs[rs.length]'(by rw [w.cgs_len]; omega)

/-- Final concrete configuration of a `ConcretizeWitness`. -/
@[expose]
def ConcretizeWitness.lastConfig {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    {rs : List (AbsRule L Γ d)} {gs : List (Γ → Fin (d + 2))}
    (w : ConcretizeWitness A N D rs gs) : Config L Γ P :=
  ⟨w.lastK, w.lastG, w.p⟩

/-- Satisfiability of `Concretize(π̄) ∧ Cover(π̄)` (Section 4 & Algorithm 1). -/
def IsNonSpuriousCover {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    (A : ThresholdAutomaton L Γ P) (N : (P → ℕ) → ℕ) (D : ThresholdDomain P d)
    (rs : List (AbsRule L Γ d)) (gs : List (Γ → Fin (d + 2)))
    (kEnd : L → ℕ) : Prop :=
  ∃ w : ConcretizeWitness A N D rs gs, ∀ l : L, kEnd l ≤ w.lastK l

theorem isNonSpuriousCover_iff {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    {rs : List (AbsRule L Γ d)} {gs : List (Γ → Fin (d + 2))} {kEnd : L → ℕ} :
    IsNonSpuriousCover A N D rs gs kEnd ↔
      ∃ w : ConcretizeWitness A N D rs gs, ∀ l : L, kEnd l ≤ w.lastK l :=
  Iff.rfl

/-- Satisfiability of `Concretize(π̄) ∧ Reach(π̄)` for an abstract path (Section 4). -/
def IsNonSpuriousReach {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    (A : ThresholdAutomaton L Γ P) (N : (P → ℕ) → ℕ) (D : ThresholdDomain P d)
    (rs : List (AbsRule L Γ d)) (gs : List (Γ → Fin (d + 2)))
    (kEnd : L → ℕ) : Prop :=
  ∃ w : ConcretizeWitness A N D rs gs, ∀ l : L, (0 < w.lastK l) ↔ (0 < kEnd l)

theorem isNonSpuriousReach_iff {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    {rs : List (AbsRule L Γ d)} {gs : List (Γ → Fin (d + 2))} {kEnd : L → ℕ} :
    IsNonSpuriousReach A N D rs gs kEnd ↔
      ∃ w : ConcretizeWitness A N D rs gs, ∀ l : L, (0 < w.lastK l) ↔ (0 < kEnd l) :=
  Iff.rfl

/-- Satisfiability of `Concretize(π^z) ∧ Reach(π^z)` for a `(0, 1)`-path (Section 6 & PRA). -/
def IsNonSpuriousZReach {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    (A : ThresholdAutomaton L Γ P) (N : (P → ℕ) → ℕ) (D : ThresholdDomain P d)
    (rs : List (AbsRule L Γ d)) (gs : List (Γ → Fin (d + 2)))
    (kEnd : L → Bool) : Prop :=
  ∃ w : ConcretizeWitness A N D rs gs, ∀ l : L, (0 < w.lastK l) ↔ (kEnd l = true)

theorem isNonSpuriousZReach_iff {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    {rs : List (AbsRule L Γ d)} {gs : List (Γ → Fin (d + 2))} {kEnd : L → Bool} :
    IsNonSpuriousZReach A N D rs gs kEnd ↔
      ∃ w : ConcretizeWitness A N D rs gs, ∀ l : L, (0 < w.lastK l) ↔ (kEnd l = true) :=
  Iff.rfl

/-! ### Soundness of Concretization: Expanding `r^c` into Concrete Transitions -/

private lemma guardAtom_between {Γ : Type v} {P : Type w} [Fintype P]
    {a : GuardAtom Γ P} {p : P → ℕ} {g₀ g₁ g₂ : Γ → ℤ}
    (h₀ : a.evalInt p g₀) (h₂ : a.evalInt p g₂)
    (hmid : (g₀ a.var ≤ g₁ a.var ∧ g₁ a.var ≤ g₂ a.var) ∨
            (g₂ a.var ≤ g₁ a.var ∧ g₁ a.var ≤ g₀ a.var)) :
    a.evalInt p g₁ := by
  cases a with
  | lower θ x =>
    simp only [GuardAtom.evalInt_lower, GuardAtom.var_lower] at h₀ h₂ hmid ⊢
    rcases hmid with ⟨h01, _⟩ | ⟨h21, _⟩
    · have : (g₀ x : ℚ) ≤ (g₁ x : ℚ) := by exact_mod_cast h01
      linarith
    · have : (g₂ x : ℚ) ≤ (g₁ x : ℚ) := by exact_mod_cast h21
      linarith
  | upper θ x =>
    simp only [GuardAtom.evalInt_upper, GuardAtom.var_upper] at h₀ h₂ hmid ⊢
    rcases hmid with ⟨_, h12⟩ | ⟨_, h10⟩
    · have : (g₁ x : ℚ) ≤ (g₂ x : ℚ) := by exact_mod_cast h12
      linarith
    · have : (g₁ x : ℚ) ≤ (g₀ x : ℚ) := by exact_mod_cast h10
      linarith

/-- Expand a single block `r^c` (`c ≥ 1`) satisfying the `Concretize` block constraints into a
concrete `c`-step execution `(counterSystem A).MTr σ (List.replicate c r) σ'`. -/
theorem counterSystem_mtr_replicate {L : Type u} {Γ : Type v} {P : Type w}
    [DecidableEq L] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {r : Rule L Γ P} (hr : r ∈ A.rules)
    {c : ℕ} {σ σ' : Config L Γ P}
    (hadm : A.Admissible σ.p) (hp : σ'.p = σ.p)
    (hk : counterStepPow σ.k σ'.k r.fromLoc r.toLoc c)
    (hg_upd : ∀ x : Γ, x ∉ r.resets → (σ'.g x : ℤ) = (σ.g x : ℤ) + (c : ℤ) * r.update x)
    (hg_rst : ∀ x : Γ, x ∈ r.resets → σ'.g x = 0)
    (hguard₀ : Guard.eval r.guard σ.p σ.g)
    (hguardLast : 1 < c → Guard.evalInt r.guard σ.p (preLastShared r σ'.g)) :
    (counterSystem A).MTr σ (List.replicate c r) σ' := by
  obtain ⟨hc1, hkfrom, hkge, hkeq⟩ := hk
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
  induction n generalizing σ with
  | zero =>
    rw [List.replicate_one, Cslib.LTS.MTr.singleton_iff, counterSystem_tr_iff]
    refine ⟨hadm, hr, hp, counterStep_iff.mpr ⟨hkfrom, fun l => by simpa using hkeq l⟩,
      hguard₀, fun x => ⟨hg_rst x, ?_⟩⟩
    intro hx
    have h := hg_upd x hx
    simpa using h
  | succ m ih =>
    have h1lt : 1 < m + 2 := by omega
    have hlast := hguardLast h1lt
    let k₁ : L → ℕ :=
      fun l => σ.k l + (if l = r.toLoc then 1 else 0) - (if l = r.fromLoc then 1 else 0)
    let g₁ : Γ → ℕ :=
      fun x => if x ∈ r.resets then 0 else ((σ.g x : ℤ) + r.update x).toNat
    let σ₁ : Config L Γ P := ⟨k₁, g₁, σ.p⟩
    have hg₁_nonneg : ∀ x : Γ, x ∉ r.resets → 0 ≤ (σ.g x : ℤ) + r.update x := by
      intro x hx
      have hfin := hg_upd x hx
      have h0 : (0 : ℤ) ≤ (σ.g x : ℤ) := Int.natCast_nonneg _
      have hfin0 : (0 : ℤ) ≤ (σ'.g x : ℤ) := Int.natCast_nonneg _
      have hm2 : (2 : ℤ) ≤ ((m + 2 : ℕ) : ℤ) := by omega
      by_cases hu : 0 ≤ r.update x
      · linarith
      · have hneg : r.update x ≤ -1 := by omega
        nlinarith
    have hstep1_k : ∀ l : L,
        k₁ l + (if l = r.fromLoc then 1 else 0) = σ.k l + (if l = r.toLoc then 1 else 0) := by
      intro l
      dsimp only [k₁]
      have hsub : (if l = r.fromLoc then 1 else 0) ≤ σ.k l + (if l = r.toLoc then 1 else 0) := by
        by_cases hfl : l = r.fromLoc
        · subst hfl
          by_cases htl : r.fromLoc = r.toLoc
          · simp [htl]
          · simp [htl]; omega
        · simp [hfl]
      exact Nat.sub_add_cancel hsub
    have hstep1 : (counterSystem A).Tr σ r σ₁ := by
      rw [counterSystem_tr_iff]
      refine ⟨hadm, hr, rfl, counterStep_iff.mpr ⟨hkfrom, hstep1_k⟩, hguard₀, fun x => ⟨?_, ?_⟩⟩
      · intro hx; simp [σ₁, g₁, hx]
      · intro hx
        simp only [σ₁, g₁, hx, ↓reduceIte]
        exact Int.toNat_of_nonneg (hg₁_nonneg x hx)
    have hguard₁ : Guard.eval r.guard σ₁.p σ₁.g := by
      rw [Guard.eval_iff_evalInt]
      intro a ha
      have ha₀ : a.evalInt σ.p (fun x => (σ.g x : ℤ)) :=
        (GuardAtom.eval_iff_evalInt a σ.p σ.g).mp (hguard₀ a ha)
      have haLast : a.evalInt σ.p (preLastShared r σ'.g) := hlast a ha
      by_cases hxr : a.var ∈ r.resets
      · have hg1x : (σ₁.g a.var : ℤ) = preLastShared r σ'.g a.var := by
          simp [σ₁, g₁, preLastShared, hxr]
        cases a with
        | lower θ x =>
          simp only [GuardAtom.var_lower] at hg1x
          simp only [GuardAtom.evalInt_lower, σ₁] at haLast ⊢
          rw [hg1x]; exact haLast
        | upper θ x =>
          simp only [GuardAtom.var_upper] at hg1x
          simp only [GuardAtom.evalInt_upper, σ₁] at haLast ⊢
          rw [hg1x]; exact haLast
      · have hupd := hg_upd a.var hxr
        have hg1x : (σ₁.g a.var : ℤ) = (σ.g a.var : ℤ) + r.update a.var := by
          simp only [σ₁, g₁, hxr, ↓reduceIte]
          exact Int.toNat_of_nonneg (hg₁_nonneg a.var hxr)
        have hlastx : preLastShared r σ'.g a.var =
            (σ.g a.var : ℤ) + ((m + 1 : ℕ) : ℤ) * r.update a.var := by
          simp only [preLastShared, hxr, ↓reduceIte]
          push_cast at hupd ⊢
          linarith
        have hmid :
            ((σ.g a.var : ℤ) ≤ (σ₁.g a.var : ℤ) ∧
              (σ₁.g a.var : ℤ) ≤ preLastShared r σ'.g a.var) ∨
            (preLastShared r σ'.g a.var ≤ (σ₁.g a.var : ℤ) ∧
              (σ₁.g a.var : ℤ) ≤ (σ.g a.var : ℤ)) := by
          rw [hg1x, hlastx]
          have hm1 : (1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by omega
          by_cases hu : 0 ≤ r.update a.var
          · left; constructor <;> nlinarith
          · right; constructor <;> nlinarith
        exact guardAtom_between ha₀ haLast hmid
    have hrest : (counterSystem A).MTr σ₁ (List.replicate (m + 1) r) σ' := by
      refine ih (σ := σ₁) hadm hp hguard₁ ?_ ?_ (fun _ => hlast) (by omega) ?_ ?_
      · by_cases hne : r.fromLoc = r.toLoc
        · have h1 := hstep1_k r.fromLoc
          change 1 ≤ k₁ r.fromLoc
          simp [hne] at h1 hkfrom ⊢; omega
        · have h1 := hstep1_k r.fromLoc
          have hge := hkge hne
          simp [hne] at h1
          change 1 ≤ k₁ r.fromLoc; omega
      · intro x hx
        have hupd := hg_upd x hx
        have hg1x : (σ₁.g x : ℤ) = (σ.g x : ℤ) + r.update x := by
          simp only [σ₁, g₁, hx, ↓reduceIte]
          exact Int.toNat_of_nonneg (hg₁_nonneg x hx)
        rw [hg1x]
        push_cast at hupd ⊢
        linarith
      · intro hne
        have h1 := hstep1_k r.fromLoc
        have hge := hkge hne
        simp [hne] at h1
        change m + 1 ≤ k₁ r.fromLoc; omega
      · intro l
        have h1 := hstep1_k l
        have hall := hkeq l
        by_cases hfl : l = r.fromLoc
        · subst hfl
          by_cases htl : r.fromLoc = r.toLoc
          · simp only [htl, ↓reduceIte] at h1 hall ⊢; change σ'.k _ + _ = k₁ _ + _; omega
          · simp only [htl, ↓reduceIte, add_zero] at h1 hall ⊢; change σ'.k _ + _ = k₁ _; omega
        · by_cases htl : l = r.toLoc
          · subst htl
            simp only [hfl, ↓reduceIte, add_zero] at h1 hall ⊢; change σ'.k _ = k₁ _ + _; omega
          · simp only [hfl, htl, ↓reduceIte, add_zero] at h1 hall ⊢; change σ'.k l = k₁ l; omega
    rw [List.replicate_succ]
    exact Cslib.LTS.MTr.stepL hstep1 hrest

/-- **Soundness of `Concretize`** (Section 4): if `w` is a satisfying `ConcretizeWitness` for
abstract rule sequence `rs` and interval trace `gs` where every abstract guard `rs[i].guard`
holds at `gs[i]`, then `w.lastConfig` is reachable in `CS(A)`. -/
theorem concretize_sound {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hord : D.StrictlyOrdered A.resilience)
    {rs : List (AbsRule L Γ d)} {gs : List (Γ → Fin (d + 2))}
    (hgs_len : gs.length = rs.length + 1)
    (hguard : ∀ i (hi : i < rs.length), AbsGuard.eval rs[i].guard (gs[i]'(by omega)))
    (w : ConcretizeWitness A N D rs gs) :
    ReachableCS A N w.lastConfig := by
  have hprefix : ∀ t (ht : t < rs.length + 1),
      ReachableCS A N ⟨w.ks[t]'(by rw [w.ks_len]; exact ht),
                       w.cgs[t]'(by rw [w.cgs_len]; exact ht), w.p⟩ := by
    intro t
    induction t with
    | zero =>
      intro _
      exact reachableCS_iff.mpr ⟨_, [], w.init, .refl⟩
    | succ t ih =>
      intro ht
      have ht' : t < rs.length := by omega
      obtain ⟨σ₀, path, hinit, hmtr⟩ := reachableCS_iff.mp (ih (by omega))
      set r := w.crs[t]'(by rw [w.crs_len]; exact ht')
      set c := w.cs[t]'(by rw [w.cs_len]; exact ht')
      obtain ⟨hr_mem, hr_abs⟩ := w.rule_mem t ht'
      have hadm : A.Admissible w.p := (isInitialConfig_iff.mp w.init).1
      have hguard_t : Guard.eval r.guard w.p (w.cgs[t]'(by rw [w.cgs_len]; omega)) := by
        have habs := hguard t ht'
        rw [← hr_abs] at habs
        exact (D.absGuard_eval_iff hord hadm
          (fun x => w.in_interval t (by omega) (by omega) x)
          ((ThresholdDomain.coversTA_iff.mp hcov) r hr_mem)).mp habs
      have hblock :
          (counterSystem A).MTr
            ⟨w.ks[t]'(by rw [w.ks_len]; omega), w.cgs[t]'(by rw [w.cgs_len]; omega), w.p⟩
            (List.replicate c r)
            ⟨w.ks[t + 1]'(by rw [w.ks_len]; exact ht),
             w.cgs[t + 1]'(by rw [w.cgs_len]; exact ht), w.p⟩ :=
        counterSystem_mtr_replicate hr_mem hadm rfl
          (w.counter_rel t ht') (w.shared_update t ht') (w.shared_reset t ht')
          hguard_t (w.pre_last_guard t ht')
      exact reachableCS_iff.mpr ⟨σ₀, path ++ List.replicate c r, hinit, hmtr.comp _ hblock⟩
  exact hprefix rs.length (by omega)

/-! ### Concrete-to-Abstract Simulation under Unit Updates & Unit-Separated Thresholds -/

/-- A single concrete shared-variable transition simulates an abstract shared-variable transition
under unit updates (`uv ∈ {-1, 0, 1}`) and unit-separated thresholds (`dᵢ + 1 ≤ d_{i+1}`). -/
theorem concrete_to_abs_sharedStep {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {D : ThresholdDomain P d}
    (hsep : D.UnitSeparated A.resilience) (hunit : A.UnitUpdates)
    {p : P → ℕ} (hp : A.Admissible p) {r : Rule L Γ P} (hr : r ∈ A.rules)
    {g g' : Γ → ℕ}
    (hg : ∀ x : Γ, (x ∈ r.resets → g' x = 0) ∧
      (x ∉ r.resets → (g' x : ℤ) = (g x : ℤ) + r.update x)) :
    absSharedStep (D.absRule r)
      (fun x => D.abstractVal p (g x)) (fun x => D.abstractVal p (g' x)) := by
  have hord := hsep.strictlyOrdered
  have hsep' := ThresholdDomain.unitSeparated_iff.mp hsep
  have hunit' := ThresholdAutomaton.unitUpdates_iff.mp hunit
  intro x
  by_cases hxr : x ∈ r.resets
  · simp only [ThresholdDomain.absRule_resets, hxr, decide_true, absIntervalUpdate_reset]
    rw [(hg x).1 hxr, D.abstractVal_zero hord hp]
  · simp only [ThresholdDomain.absRule_update, ThresholdDomain.absRule_resets, hxr, decide_false]
    have hupd := (hg x).2 hxr
    rcases hunit' r hr x with hu | hu | hu
    · rw [hu, absIntervalUpdate_neg_one]
      have hgx_pos : 1 ≤ g x := by omega
      have hc_ne0 : D.abstractVal p (g x) ≠ 0 := by
        intro hc0
        have := (D.inInterval_zero_iff p (g x)).mp
          ((D.abstractVal_eq_iff hord hp (g x) 0).mp hc0)
        omega
      simp only [hc_ne0, ↓reduceIte]
      set c := D.abstractVal p (g x)
      have hc_in := ThresholdDomain.inInterval_iff.mp (D.inInterval_abstractVal p (g x))
      have hgp_eq : g' x + 1 = g x := by omega
      by_cases hge : (D.thresh c).eval p ≤ (g' x : ℚ)
      · left
        refine (D.abstractVal_eq_iff hord hp (g' x) c).mpr
          (ThresholdDomain.inInterval_iff.mpr ⟨hge, fun hsucc => ?_⟩)
        have hlt := hc_in.2 hsucc
        have : (g' x : ℚ) < (g x : ℚ) := by exact_mod_cast (by omega : g' x < g x)
        linarith
      · right
        push Not at hge
        have hcpos : 0 < c.val := Fin.pos_of_ne_zero hc_ne0
        have hprev_succ : (prevInterval c).val + 1 = c.val := by
          rw [prevInterval_val]; omega
        refine (D.abstractVal_eq_iff hord hp (g' x) (prevInterval c)).mpr
          (ThresholdDomain.inInterval_iff.mpr ⟨?_, fun hsucc => ?_⟩)
        · have hsep_c : (D.thresh (prevInterval c)).eval p + 1 ≤ (D.thresh c).eval p := by
            have := hsep' p hp ⟨c.val - 1, by omega⟩
            have h1 : (⟨c.val - 1, by omega⟩ : Fin (d + 1)).castSucc = prevInterval c := by
              ext; simp
            have h2 : (⟨c.val - 1, by omega⟩ : Fin (d + 1)).succ = c := by
              ext; simp; omega
            rwa [h1, h2] at this
          have hcast : (g x : ℚ) = (g' x : ℚ) + 1 := by exact_mod_cast hgp_eq.symm
          linarith [hc_in.1]
        · have hEq : (⟨(prevInterval c).val + 1, hsucc⟩ : Fin (d + 2)) = c := by
            ext; exact hprev_succ
          rw [hEq]; exact hge
    · rw [hu, absIntervalUpdate_zero]
      have hgx : g' x = g x := by omega
      rw [hgx]
    · rw [hu, absIntervalUpdate_one]
      have hgp_eq : g' x = g x + 1 := by omega
      set c := D.abstractVal p (g x)
      have hc_in := ThresholdDomain.inInterval_iff.mp (D.inInterval_abstractVal p (g x))
      by_cases hc0 : c = 0
      · simp only [hc0, ↓reduceIte, nextInterval_zero]
        have hgx0 : g x = 0 :=
          (D.inInterval_zero_iff p (g x)).mp (hc0 ▸ D.inInterval_abstractVal p (g x))
        have hgp1 : g' x = 1 := by omega
        rw [hgp1]
        refine (D.abstractVal_eq_iff hord hp 1 1).mpr
          (ThresholdDomain.inInterval_iff.mpr ⟨?_, fun hsucc => ?_⟩)
        · simp [D.thresh_one]
        · have hsucc' : 2 < d + 2 := by
            simp only [Fin.val_one] at hsucc; exact hsucc
          have h12 := hsep' p hp ⟨1, by omega⟩
          have h1 : (⟨1, by omega⟩ : Fin (d + 1)).castSucc = (1 : Fin (d + 2)) := by
            ext; simp
          have h2 : (⟨1, by omega⟩ : Fin (d + 1)).succ =
              (⟨(1 : Fin (d + 2)).val + 1, hsucc⟩ : Fin (d + 2)) := by
            ext; simp
          rw [h1, h2, D.thresh_one, Threshold.eval_one] at h12
          have h12' : (2 : ℚ) ≤ (D.thresh ⟨(1 : Fin (d + 2)).val + 1, hsucc⟩).eval p := by
            linarith
          have hcast1 : ((1 : ℕ) : ℚ) = 1 := by norm_num
          rw [hcast1]; linarith
      · simp only [hc0, ↓reduceIte]
        by_cases hlt : c.val + 1 < d + 2
        · by_cases hstay : (g' x : ℚ) < (D.thresh ⟨c.val + 1, hlt⟩).eval p
          · left
            refine (D.abstractVal_eq_iff hord hp (g' x) c).mpr
              (ThresholdDomain.inInterval_iff.mpr ⟨?_, fun _ => hstay⟩)
            have : (g x : ℚ) ≤ (g' x : ℚ) := by exact_mod_cast (by omega : g x ≤ g' x)
            linarith [hc_in.1]
          · right
            push Not at hstay
            have hnext : nextInterval c = ⟨c.val + 1, hlt⟩ := Fin.ext (nextInterval_val_of_lt hlt)
            rw [hnext]
            refine (D.abstractVal_eq_iff hord hp (g' x) ⟨c.val + 1, hlt⟩).mpr
              (ThresholdDomain.inInterval_iff.mpr ⟨hstay, fun hsucc => ?_⟩)
            have hsucc' : c.val + 1 + 1 < d + 2 := hsucc
            have hsep_next := hsep' p hp ⟨c.val + 1, by omega⟩
            have h1 : (⟨c.val + 1, by omega⟩ : Fin (d + 1)).castSucc =
                (⟨c.val + 1, hlt⟩ : Fin (d + 2)) := by ext; simp
            have h2 : (⟨c.val + 1, by omega⟩ : Fin (d + 1)).succ =
                (⟨(⟨c.val + 1, hlt⟩ : Fin (d + 2)).val + 1, hsucc⟩ : Fin (d + 2)) := by ext; simp
            rw [h1, h2] at hsep_next
            have hcast : (g' x : ℚ) = (g x : ℚ) + 1 := by exact_mod_cast hgp_eq
            linarith [hc_in.2 hlt]
        · left
          refine (D.abstractVal_eq_iff hord hp (g' x) c).mpr
            (ThresholdDomain.inInterval_iff.mpr ⟨?_, fun hsucc => absurd hsucc hlt⟩)
          have : (g x : ℚ) ≤ (g' x : ℚ) := by exact_mod_cast (by omega : g x ≤ g' x)
          linarith [hc_in.1]

/-- Project a concrete configuration `σ` to an abstract configuration via `D.abstractVal`. -/
@[expose]
def Config.toAbsConfig {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ} [Fintype P]
    (D : ThresholdDomain P d) (σ : Config L Γ P) : AbsConfig L Γ d where
  k := σ.k
  g x := D.abstractVal σ.p (σ.g x)

@[simp]
theorem Config.toAbsConfig_k {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ} [Fintype P]
    (D : ThresholdDomain P d) (σ : Config L Γ P) : (σ.toAbsConfig D).k = σ.k := rfl

@[simp]
theorem Config.toAbsConfig_g {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ} [Fintype P]
    (D : ThresholdDomain P d) (σ : Config L Γ P) (x : Γ) :
    (σ.toAbsConfig D).g x = D.abstractVal σ.p (σ.g x) := rfl

/-- Lift any concrete execution in `CS(A)` to a valid abstract execution in `ACS(A.toAbsTA D)`
with a canonical unit-multiplicity `ConcretizeWitness` (`cᵢ = 1`) preserving the final counter
vector exactly. -/
theorem cs_path_to_acs_nonspurious {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hsep : D.UnitSeparated A.resilience) (hunit : A.UnitUpdates)
    {σ₀ σₘ : Config L Γ P} {rs : List (Rule L Γ P)} {ss : List (Config L Γ P)}
    (hpath : CSPath A N σ₀ rs σₘ ss) :
    ACSPath (A.toAbsTA D) (σ₀.toAbsConfig D) (rs.map D.absRule) (σₘ.toAbsConfig D)
      (ss.map (Config.toAbsConfig D)) ∧
    ∃ w : ConcretizeWitness A N D (rs.map D.absRule)
        ((ss.map (Config.toAbsConfig D)).map AbsConfig.g),
      w.lastK = σₘ.k := by
  have hord := hsep.strictlyOrdered
  obtain ⟨hinit, hex⟩ := csPath_iff.mp hpath
  have hinit' := isInitialConfig_iff.mp hinit
  have hinit_abs : IsInitialAbsConfig (A.toAbsTA D) (σ₀.toAbsConfig D) := by
    refine ⟨fun x => ?_, hinit'.2.2.2⟩
    change D.abstractVal σ₀.p (σ₀.g x) = 0
    rw [hinit'.2.1 x, D.abstractVal_zero hord hinit'.1]
  have hex_abs : (absCounterSystem (A.toAbsTA D)).Execution
      (σ₀.toAbsConfig D) (rs.map D.absRule) (σₘ.toAbsConfig D)
      (ss.map (Config.toAbsConfig D)) := by
    clear hpath hinit hinit' hinit_abs
    induction hex with
    | refl s => exact .refl (s.toAbsConfig D)
    | @stepL s₁ s₂ s₃ r rs' ss' htr _ ih =>
      refine .stepL ?_ ih
      rw [absCounterSystem_tr_iff]
      obtain ⟨hadm, hrmem, hp, hk, hg, hsh⟩ := counterSystem_tr_iff.mp htr
      refine ⟨Finset.mem_image_of_mem _ hrmem, hk, ?_, ?_⟩
      · exact (D.absGuard_eval_iff hord hadm
          (fun x => D.inInterval_abstractVal s₁.p (s₁.g x))
          ((ThresholdDomain.coversTA_iff.mp hcov) r hrmem)).mpr hg
      · change absSharedStep (D.absRule r)
          (fun x => D.abstractVal s₁.p (s₁.g x)) (fun x => D.abstractVal s₂.p (s₂.g x))
        rw [hp]
        exact concrete_to_abs_sharedStep hsep hunit hadm hrmem hsh
  have hp_all : ∀ i (hi : i < ss.length), (ss[i]'hi).p = σ₀.p := by
    intro i hi
    have htake := hex.take i hi
    exact counterSystem_mtr_p_eq htake.to_mTr
  have hlen : ss.length = rs.length + 1 := hex.length
  let w : ConcretizeWitness A N D (rs.map D.absRule)
      ((ss.map (Config.toAbsConfig D)).map AbsConfig.g) :=
    { p := σ₀.p
      ks := ss.map Config.k
      cgs := ss.map Config.g
      crs := rs
      cs := List.replicate rs.length 1
      ks_len := by simp [hlen]
      cgs_len := by simp [hlen]
      crs_len := by simp
      cs_len := by simp
      init := by
        have hs0 : ss[0]'(by omega) = σ₀ := hex.start
        have hmk : (⟨(ss.map Config.k)[0]'(by simp [hlen]),
            (ss.map Config.g)[0]'(by simp [hlen]), σ₀.p⟩ : Config L Γ P) = σ₀ := by
          ext <;> simp [hs0]
        rw [hmk]; exact hinit
      rule_mem := by
        intro i hi
        simp only [List.length_map] at hi
        have htr := counterSystem_tr_iff.mp (hex.trans i hi)
        exact ⟨htr.2.1, by simp⟩
      counter_rel := by
        intro i hi
        simp only [List.length_map] at hi
        have htr := counterSystem_tr_iff.mp (hex.trans i hi)
        have hck := counterStep_iff.mp htr.2.2.2.1
        refine ⟨by simp, ?_, fun _ => ?_, fun l => ?_⟩
        · simp only [List.getElem_map]; exact hck.1
        · simp only [List.getElem_replicate, List.getElem_map]; exact hck.1
        · simp only [List.getElem_map, List.getElem_replicate]; exact hck.2 l
      shared_update := by
        intro i hi x hx
        simp only [List.length_map] at hi
        have htr := counterSystem_tr_iff.mp (hex.trans i hi)
        have hupd := (htr.2.2.2.2.2 x).2 hx
        simp only [List.getElem_map, List.getElem_replicate]
        simpa using hupd
      shared_reset := by
        intro i hi x hx
        simp only [List.length_map] at hi
        have htr := counterSystem_tr_iff.mp (hex.trans i hi)
        simp only [List.getElem_map]
        exact (htr.2.2.2.2.2 x).1 hx
      in_interval := by
        intro i hi _ x
        simp only [List.length_map] at hi ⊢
        have hi' : i < ss.length := by omega
        simp only [List.getElem_map]
        change D.InInterval σ₀.p ((ss[i]'hi').g x) (D.abstractVal (ss[i]'hi').p ((ss[i]'hi').g x))
        rw [hp_all i hi']
        exact D.inInterval_abstractVal σ₀.p ((ss[i]'hi').g x)
      pre_last_guard := by
        intro i hi h1
        simp only [List.getElem_replicate] at h1
        omega }
  refine ⟨acsPath_iff.mpr ⟨hinit_abs, hex_abs⟩, w, ?_⟩
  simp only [ConcretizeWitness.lastK, w, List.length_map, List.getElem_map]
  exact congrArg Config.k hex.last'

/-! ### Lemma 1 (`lem:gen-cov-pathequiv`) and Lemma 2 (`lem:reach-cov-pathequiv`) -/

private lemma acsExecution_guard_eval {L : Type u} {Γ : Type v} {d : ℕ}
    [DecidableEq L] [DecidableEq Γ] {A : AbsThresholdAutomaton L Γ d}
    {σ₀ σₘ : AbsConfig L Γ d} {rs : List (AbsRule L Γ d)} {ss : List (AbsConfig L Γ d)}
    (hex : (absCounterSystem A).Execution σ₀ rs σₘ ss) :
    ∀ i (hi : i < rs.length),
      AbsGuard.eval rs[i].guard ((ss.map AbsConfig.g)[i]'(by simp [hex.length]; omega)) := by
  intro i hi
  simp only [List.getElem_map]
  exact (absCounterSystem_tr_iff.mp (hex.trans i hi)).2.2.1

/-- **Lemma 1 (`lem:gen-cov-pathequiv`)**: Under unit updates and unit-separated thresholds,
`ACS(Ā)` has a non-spurious path covering `Σ_spec` if and only if `CS(A)` has a path covering
`Σ_spec`. -/
theorem lem_gen_cov_pathequiv {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hsep : D.UnitSeparated A.resilience) (hunit : A.UnitUpdates)
    (spec : GenCoverSpec L Γ P) :
    (∃ σ₀ rs σₘ ss, ACSPath (A.toAbsTA D) σ₀ rs σₘ ss ∧ CoversSpec spec σₘ.k ∧
      IsNonSpuriousCover A N D rs (ss.map AbsConfig.g) σₘ.k) ↔
    CSCoversSpec A N spec := by
  have hord := hsep.strictlyOrdered
  constructor
  · rintro ⟨σ₀, rs, σₘ, ss, hacs, hcovs, hns⟩
    obtain ⟨_, hex⟩ := acsPath_iff.mp hacs
    obtain ⟨σs, hσs, hle_spec⟩ := coversSpec_iff.mp hcovs
    obtain ⟨w, hcov_w⟩ := isNonSpuriousCover_iff.mp hns
    have hreach :=
      concretize_sound hcov hord (by simp [hex.length]) (acsExecution_guard_eval hex) w
    exact csCoversSpec_iff.mpr
      ⟨w.lastConfig, hreach,
        coversSpec_iff.mpr ⟨σs, hσs, fun l => le_trans (hle_spec l) (hcov_w l)⟩⟩
  · intro hcs
    obtain ⟨σₘ, hreach, hspec⟩ := csCoversSpec_iff.mp hcs
    obtain ⟨σ₀, rs, ss, hpath⟩ := reachableCS_iff_exists_path.mp hreach
    obtain ⟨habs, w, hlastK⟩ := cs_path_to_acs_nonspurious hcov hsep hunit hpath
    refine ⟨σ₀.toAbsConfig D, rs.map D.absRule, σₘ.toAbsConfig D,
      ss.map (Config.toAbsConfig D), habs, hspec, isNonSpuriousCover_iff.mpr ⟨w, fun l => ?_⟩⟩
    rw [hlastK, Config.toAbsConfig_k]

/-- Non-general coverability corollary of Lemma 1 (Section 4, line 711). -/
theorem lem_cov_pathequiv {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hsep : D.UnitSeparated A.resilience) (hunit : A.UnitUpdates)
    (Lpos : CoverSpec L) :
    (∃ σ₀ rs σₘ ss, ACSPath (A.toAbsTA D) σ₀ rs σₘ ss ∧ SatisfiesCover Lpos σₘ.k ∧
      IsNonSpuriousCover A N D rs (ss.map AbsConfig.g) σₘ.k) ↔
    CSSatisfiesCover A N Lpos := by
  have hord := hsep.strictlyOrdered
  constructor
  · rintro ⟨σ₀, rs, σₘ, ss, hacs, hsat, hns⟩
    obtain ⟨_, hex⟩ := acsPath_iff.mp hacs
    obtain ⟨w, hcov_w⟩ := isNonSpuriousCover_iff.mp hns
    have hsat' := satisfiesCover_iff.mp hsat
    have hreach :=
      concretize_sound hcov hord (by simp [hex.length]) (acsExecution_guard_eval hex) w
    exact csSatisfiesCover_iff.mpr
      ⟨w.lastConfig, hreach,
        satisfiesCover_iff.mpr fun l hl => lt_of_lt_of_le (hsat' l hl) (hcov_w l)⟩
  · intro hcs
    obtain ⟨σₘ, hreach, hsat⟩ := csSatisfiesCover_iff.mp hcs
    obtain ⟨σ₀, rs, ss, hpath⟩ := reachableCS_iff_exists_path.mp hreach
    obtain ⟨habs, w, hlastK⟩ := cs_path_to_acs_nonspurious hcov hsep hunit hpath
    refine ⟨σ₀.toAbsConfig D, rs.map D.absRule, σₘ.toAbsConfig D,
      ss.map (Config.toAbsConfig D), habs, hsat, isNonSpuriousCover_iff.mpr ⟨w, fun l => ?_⟩⟩
    rw [hlastK, Config.toAbsConfig_k]

/-- **Lemma 2 (`lem:reach-cov-pathequiv`)**: Under unit updates and unit-separated thresholds,
`ACS(Ā)` has a non-spurious path satisfying reachability specification `L_spec` if and only if
`CS(A)` has a path satisfying `L_spec`. -/
theorem lem_reach_cov_pathequiv {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hsep : D.UnitSeparated A.resilience) (hunit : A.UnitUpdates)
    (spec : ReachSpec L) :
    (∃ σ₀ rs σₘ ss, ACSPath (A.toAbsTA D) σ₀ rs σₘ ss ∧ SatisfiesReach spec σₘ.k ∧
      IsNonSpuriousReach A N D rs (ss.map AbsConfig.g) σₘ.k) ↔
    CSSatisfiesReach A N spec := by
  have hord := hsep.strictlyOrdered
  constructor
  · rintro ⟨σ₀, rs, σₘ, ss, hacs, hsat, hns⟩
    obtain ⟨_, hex⟩ := acsPath_iff.mp hacs
    obtain ⟨hzero, hpos⟩ := satisfiesReach_iff.mp hsat
    obtain ⟨w, hreach_w⟩ := isNonSpuriousReach_iff.mp hns
    have hreach :=
      concretize_sound hcov hord (by simp [hex.length]) (acsExecution_guard_eval hex) w
    refine csSatisfiesReach_iff.mpr
      ⟨w.lastConfig, hreach, satisfiesReach_iff.mpr ⟨fun l hl => ?_, fun l hl => ?_⟩⟩
    · have h0 := hzero l hl
      have hiff := hreach_w l
      change w.lastK l = 0
      omega
    · exact (hreach_w l).mpr (hpos l hl)
  · intro hcs
    obtain ⟨σₘ, hreach, hsat⟩ := csSatisfiesReach_iff.mp hcs
    obtain ⟨σ₀, rs, ss, hpath⟩ := reachableCS_iff_exists_path.mp hreach
    obtain ⟨habs, w, hlastK⟩ := cs_path_to_acs_nonspurious hcov hsep hunit hpath
    refine ⟨σ₀.toAbsConfig D, rs.map D.absRule, σₘ.toAbsConfig D,
      ss.map (Config.toAbsConfig D), habs, hsat, isNonSpuriousReach_iff.mpr ⟨w, fun l => ?_⟩⟩
    rw [hlastK, Config.toAbsConfig_k]

/-! ### Section 6: `(0, 1)`-Abstraction Precision (`lem:zcsacs` and `ZCS ↔ CS`) -/

/-- Unconditional `ACS → ZCS` projection (the `⇐` direction of Lemma 6 `lem:zcsacs`):
every path of `ACS(Ā)` projects pointwise to a valid path of `ZCS(Ā)`. -/
theorem acs_path_to_zcs {L : Type u} {Γ : Type v} {d : ℕ}
    [DecidableEq L] [DecidableEq Γ] {A : AbsThresholdAutomaton L Γ d}
    {σ₀ σₘ : AbsConfig L Γ d} {rs : List (AbsRule L Γ d)} {ss : List (AbsConfig L Γ d)}
    (hpath : ACSPath A σ₀ rs σₘ ss) :
    ZCSPath A σ₀.toZConfig rs σₘ.toZConfig (ss.map AbsConfig.toZConfig) := by
  obtain ⟨hinit, hex⟩ := acsPath_iff.mp hpath
  refine zcsPath_iff.mpr ⟨⟨hinit.1, fun l hl => ?_⟩, ?_⟩
  · by_contra hnot
    have hk0 := hinit.2 l hnot
    simp [hk0] at hl
  · clear hpath hinit
    induction hex with
    | refl s => exact .refl s.toZConfig
    | @stepL s₁ s₂ s₃ r rs' ss' htr _ ih =>
      refine .stepL ?_ ih
      rw [zCounterSystem_tr_iff]
      obtain ⟨hrmem, hck, hguard, hsh⟩ := absCounterSystem_tr_iff.mp htr
      obtain ⟨hkfrom, hkeq⟩ := counterStep_iff.mp hck
      refine ⟨hrmem, ⟨?_, ?_, fun l hfl htl => ?_⟩, hguard, hsh⟩
      · simp only [AbsConfig.toZConfig_k, decide_eq_true_eq]; omega
      · simp only [AbsConfig.toZConfig_k, decide_eq_true_eq]
        have hto := hkeq r.toLoc
        by_cases hft : r.toLoc = r.fromLoc
        · simp [hft] at hto ⊢; omega
        · simp [hft] at hto; omega
      · simp only [AbsConfig.toZConfig_k]
        have hl := hkeq l
        simp only [hfl, htl, ↓reduceIte, add_zero] at hl
        rw [hl]

/-- **Unconditional precision of `(0, 1)`-abstraction for reachability** (Section 6, line 967):
`ZCS(Ā)` has a non-spurious path satisfying `L_spec` iff `CS(A)` has a path satisfying `L_spec`.
Notably, this requires no guard or reset restrictions beyond unit updates and unit-separated
thresholds. -/
theorem zcs_nonspurious_reach_iff_cs {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hsep : D.UnitSeparated A.resilience) (hunit : A.UnitUpdates)
    (spec : ReachSpec L) :
    (∃ z₀ rs zₘ zs, ZCSPath (A.toAbsTA D) z₀ rs zₘ zs ∧ SatisfiesReachZ spec zₘ.k ∧
      IsNonSpuriousZReach A N D rs (zs.map ZConfig.g) zₘ.k) ↔
    CSSatisfiesReach A N spec := by
  have hord := hsep.strictlyOrdered
  constructor
  · rintro ⟨z₀, rs, zₘ, zs, hzpath, ⟨hzero, hpos⟩, hns⟩
    obtain ⟨_, hex⟩ := zcsPath_iff.mp hzpath
    obtain ⟨w, hreach_w⟩ := isNonSpuriousZReach_iff.mp hns
    have hguard : ∀ i (hi : i < rs.length),
        AbsGuard.eval rs[i].guard ((zs.map ZConfig.g)[i]'(by simp [hex.length]; omega)) := by
      intro i hi
      simp only [List.getElem_map]
      exact (zCounterSystem_tr_iff.mp (hex.trans i hi)).2.2.1
    have hreach := concretize_sound hcov hord (by simp [hex.length]) hguard w
    refine csSatisfiesReach_iff.mpr
      ⟨w.lastConfig, hreach, satisfiesReach_iff.mpr ⟨fun l hl => ?_, fun l hl => ?_⟩⟩
    · have hfalse := hzero l hl
      have hiff := hreach_w l
      change w.lastK l = 0
      by_contra hne
      have hgt : 0 < w.lastK l := Nat.pos_of_ne_zero hne
      have htrue := hiff.mp hgt
      rw [hfalse] at htrue
      exact Bool.false_ne_true htrue
    · exact (hreach_w l).mpr (hpos l hl)
  · intro hcs
    obtain ⟨σₘ, hreach, hsat⟩ := csSatisfiesReach_iff.mp hcs
    obtain ⟨σ₀, rs, ss, hpath⟩ := reachableCS_iff_exists_path.mp hreach
    obtain ⟨habs, w, hlastK⟩ := cs_path_to_acs_nonspurious hcov hsep hunit hpath
    have hzpath := acs_path_to_zcs habs
    have hgmap : ((ss.map (Config.toAbsConfig D)).map AbsConfig.toZConfig).map ZConfig.g =
        (ss.map (Config.toAbsConfig D)).map AbsConfig.g := by
      simp [List.map_map]
    refine ⟨(σ₀.toAbsConfig D).toZConfig, rs.map D.absRule, (σₘ.toAbsConfig D).toZConfig,
      (ss.map (Config.toAbsConfig D)).map AbsConfig.toZConfig, hzpath, ?_, ?_⟩
    · exact (satisfiesReachZ_toZConfig_iff spec (σₘ.toAbsConfig D)).mpr hsat
    · rw [hgmap]
      refine isNonSpuriousZReach_iff.mpr ⟨w, fun l => ?_⟩
      rw [hlastK, AbsConfig.toZConfig_k, Config.toAbsConfig_k, decide_eq_true_eq]

/-- **Unconditional precision of `(0, 1)`-abstraction for coverability** (Section 6 & Appendix C):
`ZCS(Ā)` has a non-spurious path satisfying `L_{>0}` iff `CS(A)` satisfies `L_{>0}`. -/
theorem zcs_nonspurious_cover_iff_cs {L : Type u} {Γ : Type v} {P : Type w} {d : ℕ}
    [DecidableEq L] [Fintype Γ] [DecidableEq Γ] [Fintype P]
    {A : ThresholdAutomaton L Γ P} {N : (P → ℕ) → ℕ} {D : ThresholdDomain P d}
    (hcov : D.CoversTA A) (hsep : D.UnitSeparated A.resilience) (hunit : A.UnitUpdates)
    (Lpos : CoverSpec L) :
    (∃ z₀ rs zₘ zs, ZCSPath (A.toAbsTA D) z₀ rs zₘ zs ∧ SatisfiesCoverZ Lpos zₘ.k ∧
      IsNonSpuriousZReach A N D rs (zs.map ZConfig.g) zₘ.k) ↔
    CSSatisfiesCover A N Lpos := by
  have h := zcs_nonspurious_reach_iff_cs (N := N) hcov hsep hunit Lpos.toReachSpec
  simpa only [satisfiesReachZ_toReachSpec_iff, csSatisfiesReach_iff, csSatisfiesCover_iff,
    satisfiesReach_toReachSpec_iff] using h

/-! ### Sharp Repaired Lemma 6 (`lem:zcsacs`): Lifting `ZCS(Ā)` Paths to `ACS(Ā)` -/

/-- Sharp non-self-disabling condition ensuring every enabled abstract rule `r̄` can be fired
multiple times in succession within `ACS(Ā)` (required for the `⇒` direction of Lemma 6
`lem:zcsacs`; see `ExamplesAndNotes` for counterexamples when either clause fails). -/
def NonSelfDisabling {L : Type u} {Γ : Type v} {d : ℕ}
    (A : AbsThresholdAutomaton L Γ d) : Prop :=
  ∀ r ∈ A.rules,
    (∀ x : Γ, r.update x = 1 → x ∉ r.resets → AbsGuardAtom.upper 1 x ∉ r.guard) ∧
    (∀ x ∈ r.resets, ∀ j : Fin (d + 2), j ≠ 0 → AbsGuardAtom.lower j x ∉ r.guard)

theorem nonSelfDisabling_iff {L : Type u} {Γ : Type v} {d : ℕ}
    {A : AbsThresholdAutomaton L Γ d} :
    NonSelfDisabling A ↔
      ∀ r ∈ A.rules,
        (∀ x : Γ, r.update x = 1 → x ∉ r.resets → AbsGuardAtom.upper 1 x ∉ r.guard) ∧
        (∀ x ∈ r.resets, ∀ j : Fin (d + 2), j ≠ 0 → AbsGuardAtom.lower j x ∉ r.guard) :=
  Iff.rfl

private lemma abs_repeat_step {L : Type u} {Γ : Type v} {d : ℕ}
    [DecidableEq L] [DecidableEq Γ] {A : AbsThresholdAutomaton L Γ d}
    (hnsd : NonSelfDisabling A) {r : AbsRule L Γ d} (hr : r ∈ A.rules)
    {g g' : Γ → Fin (d + 2)} (hguard : AbsGuard.eval r.guard g) (hsh : absSharedStep r g g')
    {c : ℕ} (hc : 1 ≤ c) {k k' : L → ℕ}
    (hk : counterStepPow k k' r.fromLoc r.toLoc c) :
    (absCounterSystem A).MTr ⟨k, g⟩ (List.replicate c r) ⟨k', g'⟩ := by
  let gMid : Γ → Fin (d + 2) := fun x =>
    if x ∈ r.resets then 0
    else if r.update x = 1 ∧ g x = 0 then 1
    else g x
  have hstep_g_mid : absSharedStep r g gMid := by
    intro x
    have hx := hsh x
    by_cases hxr : x ∈ r.resets
    · simp [gMid, hxr]
    · simp only [hxr, decide_false] at hx ⊢
      by_cases hu0 : r.update x = 0
      · rw [hu0, absIntervalUpdate_zero]; simp [gMid, hxr, hu0]
      · by_cases hu1 : r.update x = 1
        · rw [hu1, absIntervalUpdate_one]
          by_cases hgx0 : g x = 0
          · simp [gMid, hxr, hu1, hgx0, nextInterval_zero]
          · simp [gMid, hxr, hu1, hgx0]
        · by_cases hum1 : r.update x = -1
          · rw [hum1, absIntervalUpdate_neg_one]
            by_cases hgx0 : g x = 0
            · simp [gMid, hxr, hu1, hgx0]
            · simp [gMid, hxr, hu1, hgx0]
          · exact absurd hx (absIntervalUpdate_of_ne hu0 hu1 hum1 _ _)
  have hstep_mid_mid : absSharedStep r gMid gMid := by
    intro x
    have hx := hsh x
    by_cases hxr : x ∈ r.resets
    · simp [gMid, hxr]
    · simp only [hxr, decide_false] at hx ⊢
      by_cases hu0 : r.update x = 0
      · rw [hu0, absIntervalUpdate_zero]
      · by_cases hu1 : r.update x = 1
        · rw [hu1, absIntervalUpdate_one]
          by_cases hgx0 : g x = 0
          · have h1ne0 : (1 : Fin (d + 2)) ≠ 0 := by
              intro h; exact absurd (congrArg Fin.val h) (by simp)
            simp [gMid, hxr, hu1, hgx0, h1ne0]
          · simp [gMid, hxr, hu1, hgx0]
        · by_cases hum1 : r.update x = -1
          · rw [hum1, absIntervalUpdate_neg_one]
            by_cases hgx0 : g x = 0
            · simp [gMid, hxr, hu1, hgx0]
            · simp [gMid, hxr, hu1, hgx0]
          · exact absurd hx (absIntervalUpdate_of_ne hu0 hu1 hum1 _ _)
  have hstep_mid_end : absSharedStep r gMid g' := by
    intro x
    have hx := hsh x
    by_cases hxr : x ∈ r.resets
    · simp only [hxr, decide_true, absIntervalUpdate_reset] at hx ⊢; exact hx
    · simp only [hxr, decide_false] at hx ⊢
      by_cases hu0 : r.update x = 0
      · rw [hu0, absIntervalUpdate_zero] at hx ⊢; simp [gMid, hxr, hu0, hx]
      · by_cases hu1 : r.update x = 1
        · rw [hu1, absIntervalUpdate_one] at hx ⊢
          by_cases hgx0 : g x = 0
          · simp only [hgx0, ↓reduceIte, nextInterval_zero] at hx
            have h1ne0 : (1 : Fin (d + 2)) ≠ 0 := by
              intro h; exact absurd (congrArg Fin.val h) (by simp)
            simp [gMid, hxr, hu1, hgx0, h1ne0, hx]
          · simp only [hgx0, ↓reduceIte] at hx
            simp [gMid, hxr, hu1, hgx0, hx]
        · by_cases hum1 : r.update x = -1
          · rw [hum1, absIntervalUpdate_neg_one] at hx ⊢
            simp only [gMid, hxr, hu1, false_and, ↓reduceIte]
            exact hx
          · exact absurd hx (absIntervalUpdate_of_ne hu0 hu1 hum1 _ _)
  have hguard_mid : AbsGuard.eval r.guard gMid := by
    intro a ha
    have ha0 := hguard a ha
    obtain ⟨hnsd_inc, hnsd_rst⟩ := hnsd r hr
    cases a with
    | lower j x =>
      simp only [AbsGuardAtom.eval_lower] at ha0 ⊢
      by_cases hxr : x ∈ r.resets
      · by_cases hj0 : j = 0
        · subst hj0; exact Fin.zero_le _
        · exact absurd ha (hnsd_rst x hxr j hj0)
      · by_cases h1 : r.update x = 1 ∧ g x = 0
        · simp only [gMid, hxr, h1, ↓reduceIte]
          have hj0 : j = 0 := by
            rw [h1.2] at ha0; exact le_antisymm ha0 (Fin.zero_le _)
          subst hj0; exact Fin.zero_le _
        · simp only [gMid, hxr, h1, ↓reduceIte]; exact ha0
    | upper j x =>
      simp only [AbsGuardAtom.eval_upper] at ha0 ⊢
      by_cases hxr : x ∈ r.resets
      · simp only [gMid, hxr, ↓reduceIte]
        exact lt_of_le_of_lt (Fin.zero_le (g x)) ha0
      · by_cases h1 : r.update x = 1 ∧ g x = 0
        · simp only [gMid, hxr, h1, ↓reduceIte]
          rw [h1.2] at ha0
          have hjne1 : j ≠ 1 := by
            intro hj1; subst hj1; exact hnsd_inc x h1.1 hxr ha
          have hjpos : 0 < j.val := ha0
          have hjne1' : j.val ≠ 1 := fun h => hjne1 (Fin.ext (by simp [h]))
          change (1 : Fin (d + 2)).val < j.val
          simp; omega
        · simp only [gMid, hxr, h1, ↓reduceIte]; exact ha0
  have hgen : ∀ n : ℕ, ∀ (k₀ : L → ℕ) (gCur : Γ → Fin (d + 2)),
      (gCur = g ∨ gCur = gMid) →
      counterStepPow k₀ k' r.fromLoc r.toLoc (n + 1) →
      (absCounterSystem A).MTr ⟨k₀, gCur⟩ (List.replicate (n + 1) r) ⟨k', g'⟩ := by
    intro n
    induction n with
    | zero =>
      intro k₀ gCur hcur hk₀
      rw [List.replicate_one, Cslib.LTS.MTr.singleton_iff, absCounterSystem_tr_iff]
      refine ⟨hr, counterStep_iff.mpr ⟨hk₀.2.1, fun l => by simpa using hk₀.2.2.2 l⟩, ?_, ?_⟩
      · rcases hcur with rfl | rfl <;> assumption
      · rcases hcur with rfl | rfl <;> assumption
    | succ m ih =>
      intro k₀ gCur hcur hk₀
      obtain ⟨_, hkfrom, hkge, hkeq⟩ := hk₀
      let k₁ : L → ℕ :=
        fun l => k₀ l + (if l = r.toLoc then 1 else 0) - (if l = r.fromLoc then 1 else 0)
      have hstep1_k : ∀ l : L,
          k₁ l + (if l = r.fromLoc then 1 else 0) = k₀ l + (if l = r.toLoc then 1 else 0) := by
        intro l
        dsimp only [k₁]
        have hsub : (if l = r.fromLoc then 1 else 0) ≤ k₀ l + (if l = r.toLoc then 1 else 0) := by
          by_cases hfl : l = r.fromLoc
          · subst hfl
            by_cases htl : r.fromLoc = r.toLoc
            · simp [htl]
            · simp [htl]; omega
          · simp [hfl]
        exact Nat.sub_add_cancel hsub
      have htr1 : (absCounterSystem A).Tr ⟨k₀, gCur⟩ r ⟨k₁, gMid⟩ := by
        rw [absCounterSystem_tr_iff]
        refine ⟨hr, counterStep_iff.mpr ⟨hkfrom, hstep1_k⟩, ?_, ?_⟩
        · rcases hcur with rfl | rfl <;> assumption
        · rcases hcur with rfl | rfl <;> assumption
      have hk₁ : counterStepPow k₁ k' r.fromLoc r.toLoc (m + 1) := by
        refine ⟨by omega, ?_, ?_, fun l => ?_⟩
        · by_cases hne : r.fromLoc = r.toLoc
          · have h1 := hstep1_k r.fromLoc
            simp [hne] at h1 hkfrom ⊢; omega
          · have h1 := hstep1_k r.fromLoc
            have hge := hkge hne
            simp [hne] at h1; omega
        · intro hne
          have h1 := hstep1_k r.fromLoc
          have hge := hkge hne
          simp [hne] at h1; omega
        · have h1 := hstep1_k l
          have hall := hkeq l
          by_cases hfl : l = r.fromLoc
          · subst hfl
            by_cases htl : r.fromLoc = r.toLoc
            · simp [htl] at h1 hall ⊢; omega
            · simp [htl] at h1 hall ⊢; omega
          · by_cases htl : l = r.toLoc
            · subst htl; simp [hfl] at h1 hall ⊢; omega
            · simp [hfl, htl] at h1 hall ⊢; omega
      rw [List.replicate_succ]
      exact .stepL htr1 (ih k₁ gMid (Or.inr rfl) hk₁)
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
  exact hgen n k g (Or.inl rfl) hk

private def keepCount {L : Type u} {Γ : Type v} {d : ℕ} [DecidableEq L] :
    List (AbsRule L Γ d) → List (ZConfig L Γ d) → ℕ
  | [], _ => 0
  | r :: rs, _ :: z₂ :: zs =>
      (if r.fromLoc ≠ r.toLoc ∧ z₂.k r.fromLoc = true then 1 else 0) +
        keepCount rs (z₂ :: zs)
  | _ :: _, _ => 0

/-- Lift a `ZCS(Ā)` execution to an `ACS(Ā)` execution via the paper's `2^b` halving invariant
(proof of Lemma 6 `lem:zcsacs`, generalized to arbitrary `Ā.initLocs` under `NonSelfDisabling`). -/
theorem zcs_path_to_acs_of_nonSelfDisabling {L : Type u} {Γ : Type v} {d : ℕ}
    [DecidableEq L] [DecidableEq Γ] {A : AbsThresholdAutomaton L Γ d}
    (hnsd : NonSelfDisabling A)
    {z₀ zₘ : ZConfig L Γ d} {rs : List (AbsRule L Γ d)} {zs : List (ZConfig L Γ d)}
    (hpath : ZCSPath A z₀ rs zₘ zs) :
    ∃ (σ₀ σₘ : AbsConfig L Γ d) (rs' : List (AbsRule L Γ d)) (ss : List (AbsConfig L Γ d)),
      ACSPath A σ₀ rs' σₘ ss ∧ σₘ.toZConfig = zₘ := by
  obtain ⟨hinit, hex⟩ := zcsPath_iff.mp hpath
  have hlift : ∀ {z₁ z₂ : ZConfig L Γ d} {rs : List (AbsRule L Γ d)}
      {zs : List (ZConfig L Γ d)} (hex : (zCounterSystem A).Execution z₁ rs z₂ zs)
      (b : ℕ) (hb : keepCount rs zs ≤ b) (k₁ : L → ℕ),
      (∀ l : L, 0 < k₁ l ↔ z₁.k l = true) →
      (∀ l : L, 2 ^ b ∣ k₁ l) →
      ∃ (rs' : List (AbsRule L Γ d)) (k₂ : L → ℕ),
        (absCounterSystem A).MTr ⟨k₁, z₁.g⟩ rs' ⟨k₂, z₂.g⟩ ∧
        (∀ l : L, 0 < k₂ l ↔ z₂.k l = true) := by
    intro z₁ z₂ rs zs hex
    induction hex with
    | refl z =>
      intro b _ k₁ hocc _
      exact ⟨[], k₁, .refl, hocc⟩
    | stepL htr hex' ih =>
      rename_i z₁ z₂ z₃ r rs' zs'
      intro b hb k₁ hocc hdiv
      have hstart : zs' = z₂ :: zs'.tail := by
        cases zs' with
        | nil => exact absurd rfl hex'.ss_ne_nil
        | cons z' rest =>
          have hz' : z' = z₂ := by simpa using hex'.head
          subst hz'; rfl
      obtain ⟨hrmem, ⟨hfrom, hto, hother⟩, hguard, hsh⟩ := zCounterSystem_tr_iff.mp htr
      have hk1_pos : 0 < k₁ r.fromLoc := (hocc r.fromLoc).mpr hfrom
      by_cases hft : r.fromLoc = r.toLoc
      · have hkc : keepCount (r :: rs') (z₁ :: zs') = keepCount rs' zs' := by
          rw [hstart]; simp [keepCount, hft]
        have hstep1 : counterStepPow k₁ k₁ r.fromLoc r.toLoc 1 :=
          ⟨le_rfl, hk1_pos, fun h => absurd hft h, fun l => by simp [hft]⟩
        have hmtr1 := abs_repeat_step hnsd hrmem hguard hsh le_rfl hstep1
        have hocc2 : ∀ l : L, 0 < k₁ l ↔ z₂.k l = true := by
          intro l
          by_cases hl : l = r.fromLoc
          · subst hl
            have hto' : z₂.k r.fromLoc = true := hft ▸ hto
            exact ⟨fun _ => hto', fun _ => hk1_pos⟩
          · have hlt : l ≠ r.toLoc := fun h => hl (h.trans hft.symm)
            rw [hother l hl hlt]; exact hocc l
        obtain ⟨rs₂, k₃, hmtr2, hocc3⟩ := ih b (by omega) k₁ hocc2 hdiv
        exact ⟨List.replicate 1 r ++ rs₂, k₃, hmtr1.comp _ hmtr2, hocc3⟩
      · by_cases hkeep : z₂.k r.fromLoc = true
        · have hkc : keepCount (r :: rs') (z₁ :: zs') = 1 + keepCount rs' zs' := by
            rw [hstart]; simp [keepCount, hft, hkeep]
          have hbpos : 1 ≤ b := by omega
          obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
          have hdiv_from : 2 ^ (b' + 1) ∣ k₁ r.fromLoc := hdiv r.fromLoc
          obtain ⟨q, hq⟩ := hdiv_from
          have hq_pos : 0 < q := by
            by_contra hq0
            have : q = 0 := by omega
            subst this; simp at hq; omega
          let half : ℕ := 2 ^ b' * q
          have h2half : 2 * half = k₁ r.fromLoc := by
            dsimp only [half]; rw [hq, pow_succ]; ring
          have hhalf_pos : 1 ≤ half := by
            have : 1 ≤ 2 ^ b' := Nat.one_le_pow _ _ (by omega)
            dsimp only [half]; nlinarith
          let k₂ : L → ℕ := fun l =>
            if l = r.fromLoc then half
            else if l = r.toLoc then k₁ r.toLoc + half
            else k₁ l
          have hstep : counterStepPow k₁ k₂ r.fromLoc r.toLoc half := by
            refine ⟨hhalf_pos, hk1_pos, fun _ => by omega, fun l => ?_⟩
            by_cases hfl : l = r.fromLoc
            · subst hfl; simp [k₂, hft]; omega
            · by_cases htl : l = r.toLoc
              · subst htl; simp [k₂, hfl]
              · simp [k₂, hfl, htl]
          have hmtr1 := abs_repeat_step hnsd hrmem hguard hsh hhalf_pos hstep
          have hocc2 : ∀ l : L, 0 < k₂ l ↔ z₂.k l = true := by
            intro l
            by_cases hfl : l = r.fromLoc
            · subst hfl; simp [k₂, hkeep]; omega
            · by_cases htl : l = r.toLoc
              · subst htl; simp [k₂, hfl, hto]; omega
              · simp [k₂, hfl, htl, hother l hfl htl, hocc l]
          have hdiv2 : ∀ l : L, 2 ^ b' ∣ k₂ l := by
            intro l
            by_cases hfl : l = r.fromLoc
            · subst hfl; simp only [k₂, ↓reduceIte]; exact ⟨q, rfl⟩
            · by_cases htl : l = r.toLoc
              · subst htl
                simp only [k₂, hfl, ↓reduceIte]
                have hdiv_to : 2 ^ b' ∣ k₁ r.toLoc :=
                  dvd_trans (pow_dvd_pow 2 (Nat.le_succ b')) (hdiv r.toLoc)
                exact Nat.dvd_add hdiv_to ⟨q, rfl⟩
              · simp only [k₂, hfl, htl, ↓reduceIte]
                exact dvd_trans (pow_dvd_pow 2 (Nat.le_succ b')) (hdiv l)
          obtain ⟨rs₂, k₃, hmtr2, hocc3⟩ := ih b' (by omega) k₂ hocc2 hdiv2
          exact ⟨List.replicate half r ++ rs₂, k₃, hmtr1.comp _ hmtr2, hocc3⟩
        · have hkc : keepCount (r :: rs') (z₁ :: zs') = keepCount rs' zs' := by
            rw [hstart]; simp [keepCount, hft, hkeep]
          have hkeepF : z₂.k r.fromLoc = false := Bool.eq_false_iff.mpr hkeep
          let c : ℕ := k₁ r.fromLoc
          let k₂ : L → ℕ := fun l =>
            if l = r.fromLoc then 0
            else if l = r.toLoc then k₁ r.toLoc + c
            else k₁ l
          have hstep : counterStepPow k₁ k₂ r.fromLoc r.toLoc c := by
            refine ⟨hk1_pos, hk1_pos, fun _ => le_rfl, fun l => ?_⟩
            by_cases hfl : l = r.fromLoc
            · subst hfl; simp [k₂, c, hft]
            · by_cases htl : l = r.toLoc
              · subst htl; simp [k₂, hfl]
              · simp [k₂, hfl, htl]
          have hmtr1 := abs_repeat_step hnsd hrmem hguard hsh hk1_pos hstep
          have hocc2 : ∀ l : L, 0 < k₂ l ↔ z₂.k l = true := by
            intro l
            by_cases hfl : l = r.fromLoc
            · subst hfl; simp [k₂, hkeepF]
            · by_cases htl : l = r.toLoc
              · subst htl; simp [k₂, hfl, hto, c]; omega
              · simp [k₂, hfl, htl, hother l hfl htl, hocc l]
          have hdiv2 : ∀ l : L, 2 ^ b ∣ k₂ l := by
            intro l
            by_cases hfl : l = r.fromLoc
            · subst hfl; simp [k₂]
            · by_cases htl : l = r.toLoc
              · subst htl; simp only [k₂, hfl, ↓reduceIte]
                exact Nat.dvd_add (hdiv r.toLoc) (hdiv r.fromLoc)
              · simp only [k₂, hfl, htl, ↓reduceIte]; exact hdiv l
          obtain ⟨rs₂, k₃, hmtr2, hocc3⟩ := ih b (by omega) k₂ hocc2 hdiv2
          exact ⟨List.replicate c r ++ rs₂, k₃, hmtr1.comp _ hmtr2, hocc3⟩
  let b := keepCount rs zs
  let k₀ : L → ℕ := fun l => if z₀.k l = true then 2 ^ b else 0
  have hocc0 : ∀ l : L, 0 < k₀ l ↔ z₀.k l = true := by
    intro l
    by_cases hl : z₀.k l = true
    · simp only [k₀, hl, ↓reduceIte, iff_true]; exact Nat.two_pow_pos b
    · simp [k₀, hl]
  have hdiv0 : ∀ l : L, 2 ^ b ∣ k₀ l := by
    intro l
    by_cases hl : z₀.k l = true
    · simp [k₀, hl]
    · simp [k₀, hl]
  obtain ⟨rs', kₘ, hmtr, hoccₘ⟩ := hlift hex b le_rfl k₀ hocc0 hdiv0
  obtain ⟨ss, hex_abs⟩ := Cslib.LTS.Execution.of_mTr hmtr
  have hinit_abs : IsInitialAbsConfig A ⟨k₀, z₀.g⟩ := by
    refine ⟨hinit.1, fun l hl => ?_⟩
    by_cases hz : z₀.k l = true
    · exact absurd (hinit.2 l hz) hl
    · simp [k₀, hz]
  refine ⟨⟨k₀, z₀.g⟩, ⟨kₘ, zₘ.g⟩, rs', ss, acsPath_iff.mpr ⟨hinit_abs, hex_abs⟩, ?_⟩
  ext l
  · simp [hoccₘ l]
  · rfl

/-- **Sharp Repaired Lemma 6 (`lem:zcsacs`) for reachability**: under `NonSelfDisabling Ā`,
`ZCS(Ā)` has a path satisfying reachability specification `L_spec` if and only if `ACS(Ā)` has
a path satisfying `L_spec` (for arbitrary initial location set `ℐ`). -/
theorem lem_zcsacs_reach {L : Type u} {Γ : Type v} {d : ℕ}
    [DecidableEq L] [DecidableEq Γ] {A : AbsThresholdAutomaton L Γ d}
    (hnsd : NonSelfDisabling A) (spec : ReachSpec L) :
    (∃ z, ReachableZCS A z ∧ SatisfiesReachZ spec z.k) ↔
    (∃ σ, ReachableACS A σ ∧ SatisfiesReach spec σ.k) := by
  constructor
  · rintro ⟨z, hreach, hsat⟩
    obtain ⟨z₀, rs, zs, hpath⟩ := reachableZCS_iff_exists_path.mp hreach
    obtain ⟨σ₀, σₘ, rs', ss, habs, hproj⟩ := zcs_path_to_acs_of_nonSelfDisabling hnsd hpath
    refine ⟨σₘ, reachableACS_iff_exists_path.mpr ⟨σ₀, rs', ss, habs⟩, ?_⟩
    exact (satisfiesReachZ_toZConfig_iff spec σₘ).mp (hproj.symm ▸ hsat)
  · rintro ⟨σ, hreach, hsat⟩
    obtain ⟨σ₀, rs, ss, hpath⟩ := reachableACS_iff_exists_path.mp hreach
    have hzpath := acs_path_to_zcs hpath
    exact ⟨σ.toZConfig, reachableZCS_iff_exists_path.mpr ⟨_, _, _, hzpath⟩,
      (satisfiesReachZ_toZConfig_iff spec σ).mpr hsat⟩

/-- **Sharp Repaired Lemma 6 (`lem:zcsacs`) for coverability**: under `NonSelfDisabling Ā`,
`ZCS(Ā)` has a path satisfying coverability specification `L_{>0}` if and only if `ACS(Ā)` has
a path satisfying `L_{>0}`. -/
theorem lem_zcsacs_cover {L : Type u} {Γ : Type v} {d : ℕ}
    [DecidableEq L] [DecidableEq Γ] {A : AbsThresholdAutomaton L Γ d}
    (hnsd : NonSelfDisabling A) (Lpos : CoverSpec L) :
    (∃ z, ReachableZCS A z ∧ SatisfiesCoverZ Lpos z.k) ↔
    (∃ σ, ReachableACS A σ ∧ SatisfiesCover Lpos σ.k) := by
  have h := lem_zcsacs_reach hnsd Lpos.toReachSpec
  simpa only [satisfiesReachZ_toReachSpec_iff, satisfiesReach_toReachSpec_iff] using h

end Papers.arxiv_2406_19880
