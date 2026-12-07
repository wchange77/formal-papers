module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Xie, Minquan Cheng, Yongbing Zhang,
   "Freshness-Optimal Caching for Information Updating Systems with Limited Cache Storage
   Capacity", arXiv:2012.14323 (v1), https://arxiv.org/abs/2012.14323v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_14323.Defs
public import TauCeti.Probability.Distributions.Zipf.Finite

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Cache Updating Schemes, AFOCUP Formulation, and Zipf Popularity

Formalizes binary cache updating strategies, their bijection with capacity-feasible file-to-relay
assignments, the integer Average Freshness-Optimal Cache Updating Problem (AFOCUP), objective
monotonicity in user and server update rates, and finite Zipf file popularity distributions from
`arXiv:2012.14323v1`.

## Main declarations

- `Papers.arxiv_2012_14323.CacheNetwork.IsBinaryScheme`,
  `Papers.arxiv_2012_14323.CacheNetwork.IsCapacityFeasible`,
  `Papers.arxiv_2012_14323.CacheNetwork.schemeOfAssign`: binary cache schemes, relay capacity
  feasibility, and exact bijection between binary schemes and capacity-feasible assignments.
- `Papers.arxiv_2012_14323.CacheNetwork.IsBudgetFeasibleRates`,
  `Papers.arxiv_2012_14323.CacheNetwork.IsAFOCUPFeasible`,
  `Papers.arxiv_2012_14323.CacheNetwork.afocupObj`: AFOCUP constraints and system-wide average
  freshness objective.
- `Papers.arxiv_2012_14323.afocupObj_mono_userRate`,
  `Papers.arxiv_2012_14323.afocupObj_anti_serverRate`: monotonicity of `afocupObj` in user and
  server update rates.
- `Papers.arxiv_2012_14323.zipfFileProb`, `isProbDist_zipfFileProb`: finite Zipf file request
  popularity bridged to `TauCeti.Probability.finiteZipfNormalizer` and
  `TauCeti.Probability.finiteZipfMeasure`.

## Source correspondence

Source file: `Freshness-2020-12-25.tex` (`arXiv:2012.14323v1`):

- Section II.B: `CacheNetwork.IsBinaryScheme`,
  `CacheNetwork.IsCapacityFeasible`, `CacheNetwork.schemeOfAssign`,
  `CacheNetwork.fileExpectedFreshness`, `CacheNetwork.userExpectedFreshness`,
  `CacheNetwork.afocupObj`.
- Section III.A & III.B (–, ):
  `CacheNetwork.IsBudgetFeasibleRates`, `CacheNetwork.IsAFOCUPFeasible`,
  `CacheNetwork.afocupObj_schemeOfAssign`, `afocupObj_mono_userRate`, `afocupObj_anti_serverRate`.
- Section IV (Zipf popularity): `zipfFileProb`, `zipfFileProb_eq_finiteZipfMeasure_real`,
  `isProbDist_zipfFileProb`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in Section III.C
and Appendix A.
-/

public section

noncomputable section

open scoped BigOperators
open ProbabilityTheory Set

namespace Papers.arxiv_2012_14323

/-! ### 1. Binary Cache Updating Schemes, Relay Assignments, and AFOCUP -/

section AFOCUP

variable {ιR ιU ιF : Type*} [Fintype ιR] [Fintype ιU] [Fintype ιF]

/-- Binary cache scheme predicate capturing binary indicators on user file sets, vanishing outside
each user's file set, unique relay assignment per file, user file count consistency, and per-relay
storage capacity limits. -/
def CacheNetwork.IsBinaryScheme (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (x : ιR → ιU → ιF → ℝ) : Prop :=
  (∀ k u f, f ∈ N.userFiles u → x k u f = 0 ∨ x k u f = 1) ∧
  (∀ k u f, f ∉ N.userFiles u → x k u f = 0) ∧
  (∀ u f, f ∈ N.userFiles u → ∑ k : ιR, x k u f = 1) ∧
  (∀ u, ∑ f ∈ N.userFiles u, ∑ k : ιR, x k u f = (N.userFileCount u : ℝ)) ∧
  (∀ k, ∑ u : ιU, ∑ f ∈ N.userFiles u, x k u f ≤ (N.relayCap k : ℝ))

/-- Unfolding formula for `CacheNetwork.IsBinaryScheme`. -/
theorem CacheNetwork.isBinaryScheme_def (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (x : ιR → ιU → ιF → ℝ) :
    N.IsBinaryScheme x =
      ((∀ k u f, f ∈ N.userFiles u → x k u f = 0 ∨ x k u f = 1) ∧
       (∀ k u f, f ∉ N.userFiles u → x k u f = 0) ∧
       (∀ u f, f ∈ N.userFiles u → ∑ k : ιR, x k u f = 1) ∧
       (∀ u, ∑ f ∈ N.userFiles u, ∑ k : ιR, x k u f = (N.userFileCount u : ℝ)) ∧
       (∀ k, ∑ u : ιU, ∑ f ∈ N.userFiles u, x k u f ≤ (N.relayCap k : ℝ))) := by rfl

/-- Storage capacity feasibility of a file-to-relay assignment map `a : ιF → ιR`. -/
@[expose]
def CacheNetwork.IsCapacityFeasible (N : CacheNetwork ιR ιU ιF) [DecidableEq ιR]
    (a : ιF → ιR) : Prop :=
  ∀ k : ιR, (Finset.univ.filter (fun f ↦ a f = k)).card ≤ N.relayCap k

/-- Unfolding formula for `CacheNetwork.IsCapacityFeasible`. -/
theorem CacheNetwork.isCapacityFeasible_def (N : CacheNetwork ιR ιU ιF) [DecidableEq ιR]
    (a : ιF → ιR) :
    N.IsCapacityFeasible a =
      ∀ k : ιR, (Finset.univ.filter (fun f ↦ a f = k)).card ≤ N.relayCap k := by rfl

@[simp, grind =]
lemma CacheNetwork.isCapacityFeasible_iff (N : CacheNetwork ιR ιU ιF) [DecidableEq ιR]
    (a : ιF → ιR) :
    N.IsCapacityFeasible a ↔
      ∀ k : ιR, (Finset.univ.filter (fun f ↦ a f = k)).card ≤ N.relayCap k := by rfl

/-- Indicator tensor `x_{r_k, u_i, f_j}` induced by a file-to-relay assignment `a : ιF → ιR`. -/
def CacheNetwork.schemeOfAssign (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR] (a : ιF → ιR) (k : ιR) (u : ιU) (f : ιF) : ℝ :=
  if N.owner f = u ∧ a f = k then 1 else 0

/-- Unfolding formula for `CacheNetwork.schemeOfAssign`. -/
theorem CacheNetwork.schemeOfAssign_def (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR] (a : ιF → ιR) :
    N.schemeOfAssign a = fun k u f ↦ if N.owner f = u ∧ a f = k then 1 else 0 := by rfl

@[simp, grind =]
lemma CacheNetwork.schemeOfAssign_apply (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR] (a : ιF → ιR) (k : ιR) (u : ιU) (f : ιF) :
    N.schemeOfAssign a k u f = if N.owner f = u ∧ a f = k then 1 else 0 := by rfl

/-- `CacheNetwork.schemeOfAssign` is injective in the file-to-relay assignment `a`. -/
theorem CacheNetwork.schemeOfAssign_injective (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR] :
    Function.Injective N.schemeOfAssign := by
  intro a₁ a₂ heq
  ext f
  have h1 := congr_fun (congr_fun (congr_fun heq (a₂ f)) (N.owner f)) f
  simp only [schemeOfAssign_apply, and_self, ↓reduceIte, true_and] at h1
  by_contra hne
  simp [hne] at h1

private lemma sum_schemeOfAssign_relay (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR] (a : ιF → ιR) (k : ιR) :
    ∑ u : ιU, ∑ f ∈ N.userFiles u, N.schemeOfAssign a k u f =
      ((Finset.univ.filter (fun f ↦ a f = k)).card : ℝ) := by
  classical
  have h1 : ∀ u : ιU, ∑ f ∈ N.userFiles u, N.schemeOfAssign a k u f =
      ∑ f ∈ N.userFiles u, (if a f = k then (1 : ℝ) else 0) := by
    intro u
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    simp [N.mem_userFiles_iff.mp hf]
  simp_rw [h1]
  have hpart :
      ∑ u : ιU, ∑ f ∈ N.userFiles u, (if a f = k then (1 : ℝ) else 0) =
        ∑ f : ιF, (if a f = k then (1 : ℝ) else 0) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext f
      simp [CacheNetwork.mem_userFiles_iff]
    · exact fun _ _ _ _ huv ↦ N.disjoint_userFiles huv
  rw [hpart, Finset.sum_boole]

/-- `schemeOfAssign N a` satisfies `IsBinaryScheme` iff `a` is capacity-feasible. -/
theorem CacheNetwork.isBinaryScheme_schemeOfAssign_iff (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR] (a : ιF → ιR) :
    N.IsBinaryScheme (N.schemeOfAssign a) ↔ N.IsCapacityFeasible a := by
  constructor
  · intro ⟨_, _, _, _, hcap⟩ k
    have hk := hcap k
    rw [sum_schemeOfAssign_relay] at hk
    exact Nat.cast_le.mp hk
  · intro hcap
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k u f _
      by_cases h : N.owner f = u ∧ a f = k <;> simp [h]
    · intro k u f hf
      have hne : N.owner f ≠ u := fun h ↦ hf (N.mem_userFiles_iff.mpr h)
      simp [hne]
    · intro u f hf
      simp [N.mem_userFiles_iff.mp hf]
    · intro u
      have hsub : ∀ f ∈ N.userFiles u, ∑ k : ιR, N.schemeOfAssign a k u f = 1 := by
        intro f hf
        simp [N.mem_userFiles_iff.mp hf]
      rw [Finset.sum_congr rfl hsub, Finset.sum_const, nsmul_eq_mul, mul_one,
        N.userFileCount_def]
    · intro k
      rw [sum_schemeOfAssign_relay]
      exact Nat.cast_le.mpr (hcap k)

/-- Every binary cache scheme `x` arises from a capacity-feasible assignment `a`. -/
theorem CacheNetwork.exists_assign_eq_of_isBinaryScheme (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR] {x : ιR → ιU → ιF → ℝ}
    (hx : N.IsBinaryScheme x) :
    ∃ a : ιF → ιR, N.IsCapacityFeasible a ∧ x = N.schemeOfAssign a := by
  obtain ⟨hbin, hzero, hsum, hcnt, hcap⟩ := hx
  have hex : ∀ f : ιF, ∃ k : ιR, x k (N.owner f) f = 1 := by
    intro f
    have hmem : f ∈ N.userFiles (N.owner f) := N.mem_userFiles_iff.mpr rfl
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ k, x k (N.owner f) f = 0 := fun k ↦
      (hbin k (N.owner f) f hmem).resolve_right (hnone k)
    have hs := hsum (N.owner f) f hmem
    simp [hall0] at hs
  choose a ha using hex
  have heq : x = N.schemeOfAssign a := by
    ext k u f
    by_cases hown : N.owner f = u
    · subst hown
      by_cases hk : a f = k
      · subst hk
        simp [ha f]
      · have hmem : f ∈ N.userFiles (N.owner f) := N.mem_userFiles_iff.mpr rfl
        have hs := hsum (N.owner f) f hmem
        have hnonneg : ∀ r : ιR, 0 ≤ x r (N.owner f) f := fun r ↦ by
          rcases hbin r (N.owner f) f hmem with h0 | h1 <;> linarith
        have hle : x (a f) (N.owner f) f + x k (N.owner f) f ≤
            ∑ r : ιR, x r (N.owner f) f := by
          have hsub : ({a f, k} : Finset ιR) ⊆ Finset.univ := Finset.subset_univ _
          calc
            x (a f) (N.owner f) f + x k (N.owner f) f
                = ∑ r ∈ ({a f, k} : Finset ιR), x r (N.owner f) f := by
                  rw [Finset.sum_pair hk]
            _ ≤ ∑ r : ιR, x r (N.owner f) f :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hnonneg r
        have hk0 : x k (N.owner f) f = 0 := by
          rcases hbin k (N.owner f) f hmem with h0 | h1
          · exact h0
          · exfalso
            rw [ha f, hs, h1] at hle
            linarith
        simp [hk, hk0]
    · have hmem : f ∉ N.userFiles u := fun hm ↦ hown (N.mem_userFiles_iff.mp hm)
      simp [hzero k u f hmem, hown]
  refine ⟨a, ?_, heq⟩
  rw [← N.isBinaryScheme_schemeOfAssign_iff, ← heq]
  exact ⟨hbin, hzero, hsum, hcnt, hcap⟩

/-- Relay total update rate budget constraint for continuous rate vectors `lam : ιR → ιF → ℝ`. -/
def CacheNetwork.IsBudgetFeasibleRates (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (x : ιR → ιU → ιF → ℝ) (lam : ιR → ιF → ℝ) : Prop :=
  (∀ k f, 0 ≤ lam k f) ∧
  ∀ k : ιR, ∑ u : ιU, ∑ f ∈ N.userFiles u, lam k f * x k u f ≤ N.relayBudget k

/-- Unfolding formula for `CacheNetwork.IsBudgetFeasibleRates`. -/
theorem CacheNetwork.isBudgetFeasibleRates_def (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (x : ιR → ιU → ιF → ℝ) (lam : ιR → ιF → ℝ) :
    N.IsBudgetFeasibleRates x lam =
      ((∀ k f, 0 ≤ lam k f) ∧
       ∀ k : ιR, ∑ u : ιU, ∑ f ∈ N.userFiles u, lam k f * x k u f ≤ N.relayBudget k) := by rfl

/-- Integer AFOCUP feasibility predicate combining binary scheme constraints with nonnegative
integer relay update rates `lam : ιR → ιF → ℕ` obeying each relay's total update rate budget. -/
def CacheNetwork.IsAFOCUPFeasible (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (x : ιR → ιU → ιF → ℝ) (lam : ιR → ιF → ℕ) : Prop :=
  N.IsBinaryScheme x ∧ N.IsBudgetFeasibleRates x (fun k f ↦ (lam k f : ℝ))

/-- Unfolding formula for `CacheNetwork.IsAFOCUPFeasible`. -/
theorem CacheNetwork.isAFOCUPFeasible_def (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (x : ιR → ιU → ιF → ℝ) (lam : ιR → ιF → ℕ) :
    N.IsAFOCUPFeasible x lam =
      (N.IsBinaryScheme x ∧ N.IsBudgetFeasibleRates x (fun k f ↦ (lam k f : ℝ))) := by rfl

/-- Expected freshness $F_{u_i, f_j}$ of file `f` at user `u` across relays. -/
def CacheNetwork.fileExpectedFreshness (N : CacheNetwork ιR ιU ιF)
    (x : ιR → ιU → ιF → ℝ) (lam : ιR → ιF → ℝ) (u : ιU) (f : ιF) : ℝ :=
  ∑ k : ιR,
    N.relayPref u k * pairFreshness (N.userRate f) (N.serverRate f) (lam k f) * x k u f

/-- Unfolding formula for `CacheNetwork.fileExpectedFreshness`. -/
theorem CacheNetwork.fileExpectedFreshness_def (N : CacheNetwork ιR ιU ιF)
    (x : ιR → ιU → ιF → ℝ) (lam : ιR → ιF → ℝ) (u : ιU) (f : ιF) :
    N.fileExpectedFreshness x lam u f =
      ∑ k : ιR,
        N.relayPref u k * pairFreshness (N.userRate f) (N.serverRate f) (lam k f) *
          x k u f := by rfl

/-- Expected freshness $F_{u_i}$ of all files requested by user `u`. -/
def CacheNetwork.userExpectedFreshness (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (x : ιR → ιU → ιF → ℝ) (lam : ιR → ιF → ℝ) (u : ιU) : ℝ :=
  ∑ f ∈ N.userFiles u, N.userFileProb u f * N.fileExpectedFreshness x lam u f

/-- Unfolding formula for `CacheNetwork.userExpectedFreshness`. -/
theorem CacheNetwork.userExpectedFreshness_def (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (x : ιR → ιU → ιF → ℝ) (lam : ιR → ιF → ℝ) (u : ιU) :
    N.userExpectedFreshness x lam u =
      ∑ f ∈ N.userFiles u, N.userFileProb u f * N.fileExpectedFreshness x lam u f := by rfl

/-- System-wide average freshness objective $F = \frac{1}{M} \sum_{i=1}^M F_{u_i}$ of AFOCUP. -/
def CacheNetwork.afocupObj (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (x : ιR → ιU → ιF → ℝ) (lam : ιR → ιF → ℝ) : ℝ :=
  ((Fintype.card ιU : ℝ))⁻¹ * ∑ u : ιU, N.userExpectedFreshness x lam u

/-- Unfolding formula for `CacheNetwork.afocupObj`. -/
theorem CacheNetwork.afocupObj_def (N : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (x : ιR → ιU → ιF → ℝ) (lam : ιR → ιF → ℝ) :
    N.afocupObj x lam =
      ((Fintype.card ιU : ℝ))⁻¹ *
        ∑ u : ιU, ∑ f ∈ N.userFiles u, N.userFileProb u f *
          ∑ k : ιR,
            N.relayPref u k * pairFreshness (N.userRate f) (N.serverRate f) (lam k f) *
              x k u f := by rfl

/-- When `x = schemeOfAssign N a`, the AFOCUP objective simplifies to a single sum over files. -/
theorem CacheNetwork.afocupObj_schemeOfAssign (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR] (a : ιF → ιR) (lam : ιR → ιF → ℝ) :
    N.afocupObj (N.schemeOfAssign a) lam =
      ((Fintype.card ιU : ℝ))⁻¹ *
        ∑ f : ιF,
          N.relayPref (N.owner f) (a f) * N.userFileProb (N.owner f) f *
            pairFreshness (N.userRate f) (N.serverRate f) (lam (a f) f) := by
  classical
  rw [afocupObj_def]
  congr 1
  have h1 : ∀ u : ιU,
      ∑ f ∈ N.userFiles u, N.userFileProb u f *
        ∑ k : ιR, N.relayPref u k * pairFreshness (N.userRate f) (N.serverRate f) (lam k f) *
          N.schemeOfAssign a k u f =
        ∑ f ∈ N.userFiles u,
          N.relayPref (N.owner f) (a f) * N.userFileProb (N.owner f) f *
            pairFreshness (N.userRate f) (N.serverRate f) (lam (a f) f) := by
    intro u
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hown : N.owner f = u := N.mem_userFiles_iff.mp hf
    rw [hown]
    have hsum :
        ∑ k : ιR, N.relayPref u k * pairFreshness (N.userRate f) (N.serverRate f) (lam k f) *
            N.schemeOfAssign a k u f =
          N.relayPref u (a f) * pairFreshness (N.userRate f) (N.serverRate f) (lam (a f) f) := by
      rw [Finset.sum_eq_single (a f)]
      · simp [hown]
      · intro k _ hk
        simp [hown, Ne.symm hk]
      · intro hnot
        exact absurd (Finset.mem_univ (a f)) hnot
    rw [hsum]
    ring
  simp_rw [h1]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext f
    simp [CacheNetwork.mem_userFiles_iff]
  · exact fun _ _ _ _ huv ↦ N.disjoint_userFiles huv

/-- For `x = schemeOfAssign N a`, the budget constraint on relay `k` sums over `{f | a f = k}`. -/
theorem CacheNetwork.isBudgetFeasibleRates_schemeOfAssign_iff (N : CacheNetwork ιR ιU ιF)
    [DecidableEq ιU] [DecidableEq ιR] (a : ιF → ιR) (lam : ιR → ιF → ℝ) :
    N.IsBudgetFeasibleRates (N.schemeOfAssign a) lam ↔
      (∀ k f, 0 ≤ lam k f) ∧
      ∀ k : ιR, ∑ f ∈ Finset.univ.filter (fun f ↦ a f = k), lam k f ≤ N.relayBudget k := by
  classical
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have h1 : ∀ u : ιU,
      ∑ f ∈ N.userFiles u, lam k f * N.schemeOfAssign a k u f =
        ∑ f ∈ N.userFiles u, (if a f = k then lam k f else 0) := by
    intro u
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hown := N.mem_userFiles_iff.mp hf
    by_cases hk : a f = k <;> simp [hown, hk]
  simp_rw [h1]
  have hpart :
      ∑ u : ιU, ∑ f ∈ N.userFiles u, (if a f = k then lam k f else 0) =
        ∑ f : ιF, (if a f = k then lam k f else 0) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext f
      simp [CacheNetwork.mem_userFiles_iff]
    · exact fun _ _ _ _ huv ↦ N.disjoint_userFiles huv
  rw [hpart, ← Finset.sum_filter]

/-- `afocupObj` is monotone nondecreasing in user update rates for nonnegative schemes and
relay update rates. -/
theorem afocupObj_mono_userRate (N₁ N₂ : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (howner : N₁.owner = N₂.owner) (hs : N₁.serverRate = N₂.serverRate)
    (hfp : N₁.fileProb = N₂.fileProb) (hrp : N₁.relayPref = N₂.relayPref)
    (hle : ∀ f, N₁.userRate f ≤ N₂.userRate f)
    {x : ιR → ιU → ιF → ℝ} (hx : ∀ k u f, 0 ≤ x k u f)
    {lam : ιR → ιF → ℝ} (hlam : ∀ k f, 0 ≤ lam k f) :
    N₁.afocupObj x lam ≤ N₂.afocupObj x lam := by
  have hu_files : ∀ u, N₁.userFiles u = N₂.userFiles u := fun u ↦ by
    ext f; simp [CacheNetwork.mem_userFiles_iff, howner]
  have hufp : ∀ u f, N₁.userFileProb u f = N₂.userFileProb u f := fun u f ↦ by
    simp [CacheNetwork.userFileProb_def, howner, hfp, hu_files u]
  rw [CacheNetwork.afocupObj_def, CacheNetwork.afocupObj_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) (by positivity)
  rw [hu_files u]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  have hprob_nn : 0 ≤ N₁.userFileProb u f := N₁.userFileProb_nonneg u f
  rw [← hufp u f]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hprob_nn
  have hpref_nn : 0 ≤ N₁.relayPref u k := (N₁.relayPref_dist u).nonneg k
  rw [← hrp]
  refine mul_le_mul_of_nonneg_right ?_ (hx k u f)
  refine mul_le_mul_of_nonneg_left ?_ hpref_nn
  rw [hs]
  exact mono_pairFreshness_user (N₁.userRate_nonneg f) (hle f)
    (N₂.serverRate_pos f) (hlam k f)

/-- `afocupObj` is monotone nonincreasing in server update rates for nonnegative schemes and
relay update rates. -/
theorem afocupObj_anti_serverRate (N₁ N₂ : CacheNetwork ιR ιU ιF) [DecidableEq ιU]
    (howner : N₁.owner = N₂.owner) (hu : N₁.userRate = N₂.userRate)
    (hfp : N₁.fileProb = N₂.fileProb) (hrp : N₁.relayPref = N₂.relayPref)
    (hle : ∀ f, N₁.serverRate f ≤ N₂.serverRate f)
    {x : ιR → ιU → ιF → ℝ} (hx : ∀ k u f, 0 ≤ x k u f)
    {lam : ιR → ιF → ℝ} (hlam : ∀ k f, 0 ≤ lam k f) :
    N₂.afocupObj x lam ≤ N₁.afocupObj x lam := by
  have hu_files : ∀ u, N₁.userFiles u = N₂.userFiles u := fun u ↦ by
    ext f; simp [CacheNetwork.mem_userFiles_iff, howner]
  have hufp : ∀ u f, N₁.userFileProb u f = N₂.userFileProb u f := fun u f ↦ by
    simp [CacheNetwork.userFileProb_def, howner, hfp, hu_files u]
  rw [CacheNetwork.afocupObj_def, CacheNetwork.afocupObj_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) (by positivity)
  rw [hu_files u]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  have hprob_nn : 0 ≤ N₁.userFileProb u f := N₁.userFileProb_nonneg u f
  rw [← hufp u f]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hprob_nn
  have hpref_nn : 0 ≤ N₁.relayPref u k := (N₁.relayPref_dist u).nonneg k
  rw [← hrp]
  refine mul_le_mul_of_nonneg_right ?_ (hx k u f)
  refine mul_le_mul_of_nonneg_left ?_ hpref_nn
  rw [hu]
  exact anti_pairFreshness_server (N₂.userRate_nonneg f)
    (N₁.serverRate_pos f) (hle f) (hlam k f)

end AFOCUP

/-! ### 2. Zipf File Popularity Distribution -/

section Zipf

/-- Finite Zipf file popularity distribution $p_f = (f + 1)^{-\alpha} / \sum_{i=1}^n i^{-\alpha}$
on `Fin n`, built from `TauCeti.Probability.finiteZipfNormalizer`. -/
def zipfFileProb (n : ℕ) (α : ℝ) (f : Fin n) : ℝ :=
  ((f.1 + 1 : ℕ) : ℝ) ^ (-α) / TauCeti.Probability.finiteZipfNormalizer n α

/-- Unfolding formula for `zipfFileProb`. -/
theorem zipfFileProb_def (n : ℕ) (α : ℝ) (f : Fin n) :
    zipfFileProb n α f =
      ((f.1 + 1 : ℕ) : ℝ) ^ (-α) / TauCeti.Probability.finiteZipfNormalizer n α := by rfl

/-- For `n > 0`, every Zipf probability weight is strictly positive. -/
theorem zipfFileProb_pos {n : ℕ} (hn : 0 < n) (α : ℝ) (f : Fin n) :
    0 < zipfFileProb n α f :=
  div_pos (Real.rpow_pos_of_pos (by positivity) _)
    (TauCeti.Probability.finiteZipfNormalizer_pos hn α)

/-- Equivalence between `zipfFileProb n α` and singleton masses of
`TauCeti.Probability.finiteZipfMeasure n α`. -/
theorem zipfFileProb_eq_finiteZipfMeasure_real (n : ℕ) (α : ℝ) (f : Fin n) :
    zipfFileProb n α f =
      (TauCeti.Probability.finiteZipfMeasure n α).real {(f.1 + 1 : ℕ)} := by
  have hmem : f.1 + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, f.2⟩
  have hnn : 0 ≤ ((f.1 + 1 : ℕ) : ℝ) ^ (-α) / TauCeti.Probability.finiteZipfNormalizer n α :=
    div_nonneg (Real.rpow_nonneg (by positivity) _)
      (TauCeti.Probability.finiteZipfNormalizer_nonneg n α)
  rw [zipfFileProb_def, MeasureTheory.measureReal_def,
    TauCeti.Probability.finiteZipfMeasure_apply,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), Finset.sum_eq_single (f.1 + 1)]
  · exact (ENNReal.toReal_ofReal hnn).symm
  · intro k hk hne
    exfalso
    simp only [Finset.mem_filter, Set.mem_singleton_iff] at hk
    exact hne hk.2
  · intro hnot
    exfalso
    apply hnot
    simp only [Finset.mem_filter, Set.mem_singleton_iff]
    exact ⟨hmem, trivial⟩

/-- For `n > 0`, `zipfFileProb n α` forms a canonical `ProbabilityTheory.IsProbDist` on `Fin n`. -/
theorem isProbDist_zipfFileProb {n : ℕ} (hn : 0 < n) (α : ℝ) :
    IsProbDist (zipfFileProb n α) := by
  refine isProbDist_iff.mpr ⟨fun f ↦ (zipfFileProb_pos hn α f).le, ?_⟩
  simp only [zipfFileProb_def, ← Finset.sum_div]
  have hsum : ∑ f : Fin n, ((f.1 + 1 : ℕ) : ℝ) ^ (-α) =
      TauCeti.Probability.finiteZipfNormalizer n α := by
    rw [TauCeti.Probability.finiteZipfNormalizer_def]
    refine Finset.sum_bij (fun f _ ↦ f.1 + 1)
      (fun f _ ↦ Finset.mem_Icc.mpr ⟨by omega, f.2⟩)
      (fun f₁ _ f₂ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
        refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only
        omega)
      (fun _ _ ↦ rfl)
  rw [hsum, div_self (TauCeti.Probability.finiteZipfNormalizer_pos hn α).ne']

end Zipf

end Papers.arxiv_2012_14323
