module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaya Alpturer, Ron van der Meyden, Sushmita
   Ruj, Godfrey Wong, "Optimality of Simultaneous Consensus with Limited Information Exchange
   (Extended Abstract)", arXiv:2511.22380, https://arxiv.org/abs/2511.22380, DOI:
   https://doi.org/10.4204/EPTCS.437.17. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2511_22380.Framework
public import Papers.arxiv_2511_22380.Optimality
public import Papers.arxiv_2511_22380.FloodSet
public import Papers.arxiv_2511_22380.Counting
public import Papers.arxiv_2511_22380.Vectorized
public import Papers.arxiv_2511_22380.SendWaste
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Dwork–Moses Waste Characterization and Comparison with SendWaste

This module formalizes the remaining definitions and results of Section 7 (`sec:send`, lines
1201–1221 and 1305–1342) of Alpturer, van der Meyden, Ruj, and Wong, *Optimality of Simultaneous
Consensus with Limited Information Exchange (Extended Abstract)* (`arXiv:2511.22380`), proved
unconditionally under standard Lean axioms.

## Main definitions

- `knownFailedSet` and `numKnownFailed` (`#KF(r, k)`): agents whose failure is distributedly known
  among the nonfailed agents at `(r, k)` (`sec:send`, lines 1213–1216).
- `atLeastFailed`: point proposition `"ℓ agents have failed"`.
- `diff` (`\diff(r, k) = #KF(r, k) - k`) and `waste` (`\W(r) = max_{k ≥ 0} \diff(r, k)`).
- `fipVals`, `fipKnownFailedBy`, and `dmDecision`: the Dwork–Moses protocol (`[DM90, Figure 3]`)
  running on the full-information exchange `fipExchange`.
- `FirstDecisionRound`: predicate identifying the earliest decision round of a protocol on a run.

## Main results

- `numKnownFailed_eq_distributedKnowledge`: verifies `#KF(r, k)` matches the distributed-knowledge
  definition `max {ℓ ≤ t | (I, r, k) ⊨ D_N("ℓ agents have failed")}` (lines 1213–1216).
- `dmDecision_decides_iff`: Dwork–Moses decision characterization
  `m' ≥ min (t + 1) (n - 1) - \W(r)` (lines 1205–1208).
- `dmDecision_isSBA`, `dmDecision_selfAgreement`, `dmDecision_termination`: SBA correctness of the
  Dwork–Moses protocol.
- `sendWaste_vs_dworkMoses`: Section 7 Theorem 2 (lines 1313–1320), showing that if the
  Dwork–Moses protocol first decides at round `m'`, then SendWaste first decides at some `m` with
  `m' ≤ m ≤ m' + 1`.
- `sendWaste_vs_dworkMoses_sharp`: concrete `n = 4, t = 2` witness where `m' = 2` and `m = 3`.
- `nonvacuity_witness_n4_t2`: concrete non-degenerate joint witness inhabiting all main protocol
  optimality and SBA theorems across Sections 4–7.
-/

namespace Papers.arxiv_2511_22380

public section

private theorem dm_mem_nonfailed_of_deliver_true {n t : ℕ} {F : Adversary n t} {m : ℕ}
    {k i : Fin n} (hki : F.deliver m k i = true) : k ∈ F.nonfailed m := by
  rw [F.mem_nonfailed]
  by_contra hne
  have hdrop := F.deliver_eq_false_of_isAlive_false (j := i) (Bool.eq_false_iff.mpr hne)
  simp [hdrop] at hki

/-! ### Distributedly Known Failed Agents, Difference, and Waste (`sec:send`, L1206–1216) -/

/-- Set of agents whose failure is detected by at least one nonfailed agent at round `k`
(`0` yields `∅`; round `k ≥ 1` yields `{a | ∃ i ∈ N(F, k), F.deliver (k - 1) a i = false}`). -/
def knownFailedSet {n t : ℕ} (F : Adversary n t) (k : ℕ) : Finset (Fin n) :=
  match k with
  | 0 => ∅
  | k₀ + 1 =>
      Finset.univ.filter fun a : Fin n ↦ ∃ i ∈ F.nonfailed (k₀ + 1), F.deliver k₀ a i = false

/-- At time `0`, `knownFailedSet F 0 = ∅`. -/
@[simp]
theorem knownFailedSet_zero {n t : ℕ} (F : Adversary n t) : knownFailedSet F 0 = ∅ := by rfl

/-- Characterization of `knownFailedSet` at round `k₀ + 1`. -/
theorem mem_knownFailedSet_succ {n t : ℕ} (F : Adversary n t) (k₀ : ℕ) (a : Fin n) :
    a ∈ knownFailedSet F (k₀ + 1) ↔ ∃ i ∈ F.nonfailed (k₀ + 1), F.deliver k₀ a i = false := by
  change a ∈ Finset.univ.filter
    (fun b : Fin n ↦ ∃ i ∈ F.nonfailed (k₀ + 1), F.deliver k₀ b i = false) ↔ _
  simp

/-- Every agent in `knownFailedSet F k` has crashed by time `k`. -/
theorem knownFailedSet_subset_crashedBy {n t : ℕ} (F : Adversary n t) (k : ℕ) :
    knownFailedSet F k ⊆ F.crashedBy k := by
  cases k with
  | zero => simp
  | succ k₀ =>
    intro a ha
    obtain ⟨i, _, hdrop⟩ := (mem_knownFailedSet_succ F k₀ a).mp ha
    rw [F.mem_crashedBy, F.isAlive_succ]
    exact F.crash_of_drop k₀ a i hdrop

/-- When `t < n`, every agent already crashed by time `k₀` belongs to `knownFailedSet F (k₀ + 1)`.
-/
theorem crashedBy_subset_knownFailedSet_succ {n t : ℕ} (ht : t < n) (F : Adversary n t) (k₀ : ℕ) :
    F.crashedBy k₀ ⊆ knownFailedSet F (k₀ + 1) := by
  intro a ha
  rw [F.mem_crashedBy] at ha
  obtain ⟨i, hi⟩ := F.nonfailed_nonempty ht (k₀ + 1)
  rw [mem_knownFailedSet_succ]
  exact ⟨i, hi, F.deliver_eq_false_of_isAlive_false ha⟩

/-- Number `#KF(r, k)` of agents known by `D_N` to have failed by round `k`
(`sec:send`, lines 1213–1216). -/
def numKnownFailed {n t : ℕ} (F : Adversary n t) (k : ℕ) : ℕ :=
  (knownFailedSet F k).card

/-- At time `0`, `numKnownFailed F 0 = 0`. -/
@[simp]
theorem numKnownFailed_zero {n t : ℕ} (F : Adversary n t) : numKnownFailed F 0 = 0 := by
  rw [numKnownFailed, knownFailedSet_zero F, Finset.card_empty]

/-- `#KF(r, k) ≤ (F.crashedBy k).card`. -/
theorem numKnownFailed_le_card_crashedBy {n t : ℕ} (F : Adversary n t) (k : ℕ) :
    numKnownFailed F k ≤ (F.crashedBy k).card :=
  Finset.card_le_card (knownFailedSet_subset_crashedBy F k)

/-- `#KF(r, k) ≤ t`. -/
theorem numKnownFailed_le_t {n t : ℕ} (F : Adversary n t) (k : ℕ) :
    numKnownFailed F k ≤ t :=
  le_trans (numKnownFailed_le_card_crashedBy F k) (F.card_crashedBy_le k)

/-- Every missing message observed by a nonfailed agent `i ∈ N(F, k)` counts toward `#KF(r, k)`. -/
theorem missingCount_le_numKnownFailed {n t : ℕ} (F : Adversary n t) (k : ℕ) {i : Fin n}
    (hi : i ∈ F.nonfailed k) : missingCount F k i ≤ numKnownFailed F k := by
  cases k with
  | zero => simp
  | succ k₀ =>
    rw [missingCount_succ, numKnownFailed]
    apply Finset.card_le_card
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact (mem_knownFailedSet_succ F k₀ a).mpr ⟨i, hi, ha⟩

/-- Point-level proposition `"at least ℓ agents have failed"` at `(r, k)` (`sec:send`, L1215). -/
def atLeastFailed {n t : ℕ} (ℓ : ℕ) (r : RunId n t) (k : ℕ) : Prop :=
  ℓ ≤ (r.adv.crashedBy k).card

/-- Characterization of `atLeastFailed`. -/
theorem atLeastFailed_iff {n t : ℕ} (ℓ : ℕ) (r : RunId n t) (k : ℕ) :
    atLeastFailed ℓ r k ↔ ℓ ≤ (r.adv.crashedBy k).card := by rfl

private theorem fip_deliver_false_of_indist {n t : ℕ} {r r' : RunId n t} {k₀ : ℕ} {i a : Fin n}
    (hi : i ∈ r.adv.nonfailed (k₀ + 1))
    (hind : Indist (fipExchange n) DecisionProtocol.noop i r (k₀ + 1) r' (k₀ + 1))
    (hdrop : r.adv.deliver k₀ a i = false) : r'.adv.deliver k₀ a i = false := by
  have hi_m : i ∈ r.adv.nonfailed k₀ := r.adv.nonfailed_anti (Nat.le_succ k₀) hi
  have hi' : i ∈ r'.adv.nonfailed (k₀ + 1) := hind.mem_nonfailed hi
  have hi'_m : i ∈ r'.adv.nonfailed k₀ := r'.adv.nonfailed_anti (Nat.le_succ k₀) hi'
  have hdel_ii : r.adv.deliver k₀ i i = true := by
    have := (r.adv.mem_nonfailed (k₀ + 1) i).mp hi
    rwa [r.adv.isAlive_succ] at this
  have hdel'_ii : r'.adv.deliver k₀ i i = true := by
    have := (r'.adv.mem_nonfailed (k₀ + 1) i).mp hi'
    rwa [r'.adv.isAlive_succ] at this
  obtain ⟨si, hsi⟩ := Option.ne_none_iff_exists'.mp
    ((runState_ne_none_iff_mem_nonfailed (fipExchange n) DecisionProtocol.noop r k₀ i).mpr hi_m)
  obtain ⟨si', hsi'⟩ := Option.ne_none_iff_exists'.mp
    ((runState_ne_none_iff_mem_nonfailed (fipExchange n) DecisionProtocol.noop r' k₀ i).mpr hi'_m)
  have heq : runState (fipExchange n) DecisionProtocol.noop r (k₀ + 1) i =
      runState (fipExchange n) DecisionProtocol.noop r' (k₀ + 1) i :=
    (indist_iff _ _ _ _ _ _ _).mp hind
  rw [runState_succ, runState_succ, hsi, hsi'] at heq
  simp only [hdel_ii, hdel'_ii, Bool.true_eq_false, ↓reduceIte, fipExchange_send,
    fipExchange_update, Option.some.injEq] at heq
  have hrecv := congrFun (FIPState.step.inj heq).2 a
  by_contra hne
  have htr : r'.adv.deliver k₀ a i = true := Bool.eq_true_of_not_eq_false hne
  have ha'_m : a ∈ r'.adv.nonfailed k₀ := dm_mem_nonfailed_of_deliver_true htr
  obtain ⟨sa', hsa'⟩ := Option.ne_none_iff_exists'.mp
    ((runState_ne_none_iff_mem_nonfailed (fipExchange n) DecisionProtocol.noop r' k₀ a).mpr ha'_m)
  simp only [hdrop, Bool.false_eq_true, ↓reduceIte, htr, hsa'] at hrecv
  cases hrecv

/-- Distributed-knowledge characterization of `#KF(r, k)` (`sec:send`, lines 1213–1216):
under `t < n`, in the full-information system `I_{fipExchange, Crash_t}`, the group `N(r, k)` has
distributed knowledge that at least `ℓ` agents have failed if and only if
`ℓ ≤ numKnownFailed r.adv k`. Consequently, `numKnownFailed r.adv k` is the maximum `0 ≤ ℓ ≤ t`
with `(I, r, k) ⊨ D_N("ℓ agents have failed")`. -/
theorem numKnownFailed_eq_distributedKnowledge {n t : ℕ} (ht : t < n) (r : RunId n t) (k ℓ : ℕ) :
    DistributedKnowledge (fipExchange n) DecisionProtocol.noop (atLeastFailed ℓ) r k ↔
      ℓ ≤ numKnownFailed r.adv k := by
  rw [distributedKnowledge_iff]
  constructor
  · intro hD
    cases k with
    | zero =>
      have h0 := hD r (fun i _ ↦ Indist.refl (fipExchange n) DecisionProtocol.noop i r 0)
      rw [atLeastFailed_iff] at h0
      have hc0 : r.adv.crashedBy 0 = ∅ := by
        ext a
        simp [r.adv.mem_crashedBy]
      rw [hc0, Finset.card_empty] at h0
      simp only [numKnownFailed_zero]
      exact h0
    | succ k₀ =>
      let K := knownFailedSet r.adv (k₀ + 1)
      have hprev_sub : ∀ s < k₀, ∀ a : Fin n, r.adv.deliver s a a = false → a ∈ K := by
        intro s hs a hdrop
        have ha_c : a ∈ r.adv.crashedBy k₀ := by
          rw [r.adv.mem_crashedBy]
          by_contra hne
          have hal : r.adv.isAlive k₀ a = true := Bool.eq_true_of_not_eq_false hne
          have htr := (r.adv.isAlive_iff_forall_lt k₀ a).mp hal s hs
          rw [hdrop] at htr
          cases htr
        exact crashedBy_subset_knownFailedSet_succ ht r.adv k₀ ha_c
      let F' : Adversary n t :=
        { deliver := fun s a b ↦
            if s < k₀ then r.adv.deliver s a b
            else if s = k₀ then if a ∈ K then r.adv.deliver k₀ a b else true
            else if a ∈ K then false else true
          crash_of_drop := fun s a b hdrop ↦ by
            by_cases hs : s < k₀
            · simp only [hs, ↓reduceIte] at hdrop ⊢
              exact r.adv.crash_of_drop s a b hdrop
            · by_cases heq : s = k₀
              · subst heq
                simp only [lt_self_iff_false, ↓reduceIte] at hdrop ⊢
                by_cases ha : a ∈ K
                · simp only [ha, ↓reduceIte] at hdrop ⊢
                  exact r.adv.crash_of_drop s a b hdrop
                · simp [ha] at hdrop
              · simp only [hs, heq, ↓reduceIte] at hdrop ⊢
                by_cases ha : a ∈ K
                · simp [ha]
                · simp [ha] at hdrop
          stay_crashed := fun s₁ s₂ a b hlt hdrop ↦ by
            by_cases h1 : s₁ < k₀
            · simp only [h1, ↓reduceIte] at hdrop
              have haK : a ∈ K := hprev_sub s₁ h1 a hdrop
              by_cases h2 : s₂ < k₀
              · simp only [h2, ↓reduceIte]
                exact r.adv.stay_crashed s₁ s₂ a b hlt hdrop
              · by_cases heq2 : s₂ = k₀
                · subst heq2
                  simp only [lt_self_iff_false, ↓reduceIte, haK]
                  exact r.adv.stay_crashed s₁ s₂ a b hlt hdrop
                · simp [h2, heq2, haK]
            · by_cases heq1 : s₁ = k₀
              · subst heq1
                simp only [lt_self_iff_false, ↓reduceIte] at hdrop
                have haK : a ∈ K := by
                  by_contra hnot
                  simp [hnot] at hdrop
                have h2not : ¬ s₂ < s₁ := by omega
                have h2ne : s₂ ≠ s₁ := by omega
                simp [h2not, h2ne, haK]
              · simp only [h1, heq1, ↓reduceIte] at hdrop
                have haK : a ∈ K := by
                  by_contra hnot
                  simp [hnot] at hdrop
                have h2not : ¬ s₂ < k₀ := by omega
                have h2ne : s₂ ≠ k₀ := by omega
                simp [h2not, h2ne, haK]
          card_faulty_le := fun S hS ↦ by
            have hsub : S ⊆ K := by
              intro a ha
              obtain ⟨s, hs⟩ := hS a ha
              by_cases h1 : s < k₀
              · simp only [h1, ↓reduceIte] at hs
                exact hprev_sub s h1 a hs
              · by_cases heq1 : s = k₀
                · subst heq1
                  simp only [lt_self_iff_false, ↓reduceIte] at hs
                  by_contra hnot; simp [hnot] at hs
                · simp only [h1, heq1, ↓reduceIte] at hs
                  by_contra hnot; simp [hnot] at hs
            exact le_trans (Finset.card_le_card hsub) (numKnownFailed_le_t r.adv (k₀ + 1)) }
      let r' : RunId n t := ⟨r.initVal, F'⟩
      have hst_le : ∀ s ≤ k₀, ∀ j : Fin n,
          runState (fipExchange n) DecisionProtocol.noop r s j =
            runState (fipExchange n) DecisionProtocol.noop r' s j := by
        intro s hs
        induction s with
        | zero => intro j; simp [r', runState_zero]
        | succ u ih =>
          intro j
          have hu_lt : u < k₀ := by omega
          have hdel : ∀ a b, F'.deliver u a b = r.adv.deliver u a b := by
            intro a b; simp [F', hu_lt]
          rw [runState_succ, runState_succ, ih (by omega) j]
          cases hprev : runState (fipExchange n) DecisionProtocol.noop r' u j with
          | none => rfl
          | some sj =>
            simp only [r', hdel]
            by_cases hjj : r.adv.deliver u j j = false
            · simp [hjj]
            · simp only [hjj, fipExchange_send, fipExchange_update]
              refine congrArg some (congrArg (FIPState.step sj) (funext fun a ↦ ?_))
              by_cases haj : r.adv.deliver u a j = true
              · simp only [haj, ↓reduceIte, ih (by omega) a]
                rfl
              · simp [haj]
      have hind_all : ∀ i ∈ r.adv.nonfailed (k₀ + 1),
          Indist (fipExchange n) DecisionProtocol.noop i r (k₀ + 1) r' (k₀ + 1) := by
        intro i hi
        have hdel_i : ∀ a : Fin n, F'.deliver k₀ a i = r.adv.deliver k₀ a i := by
          intro a
          simp only [F', lt_self_iff_false, ↓reduceIte]
          by_cases haK : a ∈ K
          · simp [haK]
          · simp only [haK, ↓reduceIte]
            symm
            by_contra hne
            have hf : r.adv.deliver k₀ a i = false := Bool.eq_false_iff.mpr hne
            exact haK ((mem_knownFailedSet_succ r.adv k₀ a).mpr ⟨i, hi, hf⟩)
        rw [indist_iff]
        rw [runState_succ, runState_succ, hst_le k₀ (le_refl k₀) i]
        cases hprev : runState (fipExchange n) DecisionProtocol.noop r' k₀ i with
        | none => rfl
        | some si =>
          have hdel_ii : r'.adv.deliver k₀ i i = r.adv.deliver k₀ i i := hdel_i i
          rw [hdel_ii]
          by_cases hii : r.adv.deliver k₀ i i = false
          · simp [hii]
          · simp only [hii, fipExchange_send, fipExchange_update]
            refine congrArg some (congrArg (FIPState.step si) (funext fun a ↦ ?_))
            have hdel_ai : r'.adv.deliver k₀ a i = r.adv.deliver k₀ a i := hdel_i a
            rw [hdel_ai]
            by_cases hai : r.adv.deliver k₀ a i = true
            · simp only [hai, ↓reduceIte, hst_le k₀ (le_refl k₀) a]
            · simp [hai]
      have hcard' : (F'.crashedBy (k₀ + 1)).card ≤ K.card := by
        apply Finset.card_le_card
        intro a ha
        rw [F'.mem_crashedBy, F'.isAlive_succ] at ha
        simp only [F', lt_self_iff_false, ↓reduceIte] at ha
        by_contra hnot
        simp [hnot] at ha
      have hres := hD r' hind_all
      rw [atLeastFailed_iff] at hres
      exact le_trans hres hcard'
  · intro hle r' hind
    rw [atLeastFailed_iff]
    cases k with
    | zero =>
      simp only [numKnownFailed_zero] at hle
      omega
    | succ k₀ =>
      have hsub : knownFailedSet r.adv (k₀ + 1) ⊆ r'.adv.crashedBy (k₀ + 1) := by
        intro a ha
        obtain ⟨i, hi, hdrop⟩ := (mem_knownFailedSet_succ r.adv k₀ a).mp ha
        have hdrop' := fip_deliver_false_of_indist hi (hind i hi) hdrop
        rw [r'.adv.mem_crashedBy, r'.adv.isAlive_succ]
        exact r'.adv.crash_of_drop k₀ a i hdrop'
      exact le_trans hle (Finset.card_le_card hsub)

/-- Difference `\diff(r, k) = #KF(r, k) - k` (truncated at `0`, since `diff(r, 0) = 0`)
(`sec:send`, lines 1209–1211). -/
def diff {n t : ℕ} (F : Adversary n t) (k : ℕ) : ℕ :=
  numKnownFailed F k - k

/-- At time `0`, `diff F 0 = 0`. -/
@[simp]
theorem diff_zero {n t : ℕ} (F : Adversary n t) : diff F 0 = 0 := by
  rw [diff, numKnownFailed_zero F, Nat.zero_sub]

/-- For every `k > t`, `diff F k = 0`. -/
theorem diff_eq_zero_of_gt {n t : ℕ} (F : Adversary n t) {k : ℕ} (hk : t < k) :
    diff F k = 0 := by
  have hle := numKnownFailed_le_t F k
  simp only [diff]
  omega

/-- Waste `\W(r) = max_{k ≥ 0} \diff(r, k)` (`sec:send`, lines 1207–1208). Since `diff F k = 0` for
all `k > t`, the maximum over all `k ≥ 0` is attained on `{0, ..., t}`. -/
def waste {n t : ℕ} (F : Adversary n t) : ℕ :=
  (Finset.range (t + 1)).sup fun k ↦ diff F k

/-- For every round `k ≥ 0`, `diff F k ≤ waste F`. -/
theorem diff_le_waste {n t : ℕ} (F : Adversary n t) (k : ℕ) : diff F k ≤ waste F := by
  by_cases hk : k ≤ t
  · exact Finset.le_sup (f := fun j ↦ diff F j) (Finset.mem_range.mpr (by omega))
  · rw [diff_eq_zero_of_gt F (by omega)]
    exact Nat.zero_le _

/-- `waste F` is attained at some round `k ≤ t`. -/
theorem exists_diff_eq_waste {n t : ℕ} (F : Adversary n t) :
    ∃ k ≤ t, diff F k = waste F := by
  have hne : (Finset.range (t + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range (t + 1)) (fun j ↦ diff F j) hne
  refine ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), ?_⟩
  exact le_antisymm (diff_le_waste F k) (Finset.sup_le fun j hj ↦ hmax j hj)

/-- `waste F ≤ t`. -/
theorem waste_le_t {n t : ℕ} (F : Adversary n t) : waste F ≤ t := by
  obtain ⟨k, _, hk⟩ := exists_diff_eq_waste F
  rw [← hk, diff]
  have := numKnownFailed_le_t F k
  omega

/-! ### Dwork–Moses Protocol on `fipExchange` (`[DM90, Figure 3]`) -/

private def fipValsAux {n : ℕ} : ℕ → FIPState n → Finset (Fin 2)
  | _, .init v => {v}
  | 0, .step prev _ => {prev.initVal}
  | fuel + 1, .step prev recv =>
      fipValsAux fuel prev ∪ Finset.univ.biUnion fun j : Fin n ↦
        match recv j with
        | none => ∅
        | some sj => fipValsAux fuel sj

/-- Set of initial values recursively visible in a full-information state `s : FIPState n`. -/
def fipVals {n : ℕ} (s : FIPState n) : Finset (Fin 2) :=
  fipValsAux s.time s

/-- `fipVals` of an initial state `.init v` is `{v}`. -/
@[simp]
theorem fipVals_init {n : ℕ} (v : Fin 2) : fipVals (FIPState.init (n := n) v) = {v} := by
  simp [fipVals, fipValsAux]

private theorem fipValsAux_eq_floodVals {n t : ℕ} (P : DecisionProtocol n (fun _ ↦ FIPState n))
    (r : RunId n t) (m : ℕ) :
    ∀ (i : Fin n) (s : FIPState n),
      runState (fipExchange n) P r m i = some s → fipValsAux m s = floodVals r m i := by
  induction m with
  | zero =>
    intro i s hs
    simp only [runState_zero, fipExchange_init, Option.some.injEq] at hs
    rw [← hs, fipValsAux, floodVals_zero]
  | succ m ih =>
    intro i s hs
    have hi : i ∈ r.adv.nonfailed (m + 1) :=
      (runState_ne_none_iff_mem_nonfailed (fipExchange n) P r (m + 1) i).mp (by simp [hs])
    have hi_m : i ∈ r.adv.nonfailed m := r.adv.nonfailed_anti (Nat.le_succ m) hi
    have hdel_ii : r.adv.deliver m i i = true := by
      have := (r.adv.mem_nonfailed (m + 1) i).mp hi
      rwa [r.adv.isAlive_succ] at this
    obtain ⟨si, hsi⟩ := Option.ne_none_iff_exists'.mp
      ((runState_ne_none_iff_mem_nonfailed (fipExchange n) P r m i).mpr hi_m)
    rw [runState_succ, hsi] at hs
    simp only [hdel_ii, Bool.true_eq_false, ↓reduceIte, fipExchange_send, fipExchange_update,
      Option.some.injEq] at hs
    rw [← hs, fipValsAux, ih i si hsi, floodVals_succ r m i hi]
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro (hv | ⟨j, hj⟩)
      · exact ⟨i, hdel_ii, hv⟩
      · by_cases hji : r.adv.deliver m j i = true
        · simp only [hji, ↓reduceIte] at hj
          cases hst : runState (fipExchange n) P r m j with
          | none => simp [hst] at hj
          | some sj =>
            simp only [hst] at hj
            exact ⟨j, hji, (ih j sj hst) ▸ hj⟩
        · simp [hji] at hj
    · rintro ⟨j, hji, hvj⟩
      right
      refine ⟨j, ?_⟩
      simp only [hji, ↓reduceIte]
      have hj_m : j ∈ r.adv.nonfailed m := dm_mem_nonfailed_of_deliver_true hji
      obtain ⟨sj, hsj⟩ := Option.ne_none_iff_exists'.mp
        ((runState_ne_none_iff_mem_nonfailed (fipExchange n) P r m j).mpr hj_m)
      simp only [hsj]
      exact (ih j sj hsj).symm ▸ hvj

/-- At every nonfailed point `(r, m)`, `fipVals` of agent `i`'s full-information state equals
`floodVals r m i`. -/
theorem fipVals_eq_floodVals {n t : ℕ} (P : DecisionProtocol n (fun _ ↦ FIPState n))
    (r : RunId n t) (m : ℕ) (i : Fin n) {s : FIPState n}
    (hs : runState (fipExchange n) P r m i = some s) :
    fipVals s = floodVals r m i := by
  have htime : s.time = m := by
    have := time_of_runState_eq_some (fipExchange n) P r m i hs
    rwa [fipExchange_time] at this
  rw [fipVals, htime]
  exact fipValsAux_eq_floodVals P r m i s hs

private def fipKnownFailedByAux {n : ℕ} : ℕ → FIPState n → ℕ → Finset (Fin n)
  | _, .init _, _ => ∅
  | 0, .step _ _, _ => ∅
  | fuel + 1, .step _ recv, k =>
      if k = 0 then ∅
      else if k = fuel + 1 then
        Finset.univ.filter fun a : Fin n ↦ (recv a).isNone
      else if k ≤ fuel then
        Finset.univ.biUnion fun j : Fin n ↦
          match recv j with
          | none => ∅
          | some sj => fipKnownFailedByAux fuel sj k
      else ∅

/-- Set of agents known locally by an agent in full-information state `s` to have failed by
round `k` (via its causal chain of received states). -/
def fipKnownFailedBy {n : ℕ} (s : FIPState n) (k : ℕ) : Finset (Fin n) :=
  fipKnownFailedByAux s.time s k

/-- At `k = 0`, `fipKnownFailedBy s 0 = ∅`. -/
@[simp]
theorem fipKnownFailedBy_zero {n : ℕ} (s : FIPState n) : fipKnownFailedBy s 0 = ∅ := by
  rw [fipKnownFailedBy]
  cases h : s.time with
  | zero => cases s <;> rfl
  | succ fuel => cases s <;> simp [fipKnownFailedByAux]

/-- Causal past cone looking `d` rounds back from `(m, i)` under adversary `F`: the set of agents
whose round-`(m - d)` local state reaches agent `i` by round `m`. -/
private def causalConeBack {n t : ℕ} (F : Adversary n t) : ℕ → ℕ → Fin n → Finset (Fin n)
  | _, 0, i => {i}
  | 0, _ + 1, _ => ∅
  | m + 1, d + 1, i =>
      (Finset.univ.filter fun j : Fin n ↦ F.deliver m j i = true).biUnion
        fun j ↦ causalConeBack F m d j

private theorem causalConeBack_subset_nonfailed {n t : ℕ} (F : Adversary n t) (m : ℕ) :
    ∀ d ≤ m, ∀ i ∈ F.nonfailed m, causalConeBack F m d i ⊆ F.nonfailed (m - d) := by
  induction m with
  | zero =>
    intro d hd i hi
    have hd0 : d = 0 := by omega
    subst hd0
    simpa [causalConeBack] using hi
  | succ m ih =>
    intro d hd i hi
    cases d with
    | zero => simpa [causalConeBack] using hi
    | succ d' =>
      intro u hu
      simp only [causalConeBack, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and] at hu
      obtain ⟨j, hji, huj⟩ := hu
      have hj : j ∈ F.nonfailed m := dm_mem_nonfailed_of_deliver_true hji
      have hsub := ih d' (by omega) j hj huj
      have hidx : m + 1 - (d' + 1) = m - d' := by omega
      rwa [hidx]

private theorem mem_causalConeBack_self {n t : ℕ} (F : Adversary n t) (m : ℕ) :
    ∀ d ≤ m, ∀ i ∈ F.nonfailed m, i ∈ causalConeBack F m d i := by
  induction m with
  | zero =>
    intro d hd i _
    have hd0 : d = 0 := by omega
    subst hd0
    simp [causalConeBack]
  | succ m ih =>
    intro d hd i hi
    cases d with
    | zero => simp [causalConeBack]
    | succ d' =>
      have hi_m : i ∈ F.nonfailed m := F.nonfailed_anti (Nat.le_succ m) hi
      have hdel_ii : F.deliver m i i = true := by
        have := (F.mem_nonfailed (m + 1) i).mp hi
        rwa [F.isAlive_succ] at this
      simp only [causalConeBack, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hdel_ii, ih d' (by omega) i hi_m⟩

private theorem mem_causalConeBack_succ {n t : ℕ} (F : Adversary n t) (m : ℕ) :
    ∀ d, d + 1 ≤ m → ∀ i ∈ F.nonfailed m, ∀ u : Fin n,
      u ∈ causalConeBack F m (d + 1) i ↔
        ∃ w ∈ causalConeBack F m d i, F.deliver (m - (d + 1)) u w = true := by
  induction m with
  | zero => intro d hd; omega
  | succ m ih =>
    intro d hd i hi u
    cases d with
    | zero =>
      simp only [causalConeBack, Nat.add_sub_cancel, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨j, hji, huj⟩ ↦ ⟨i, rfl, huj ▸ hji⟩, fun ⟨w, hw, huw⟩ ↦ ⟨u, hw ▸ huw, rfl⟩⟩
    | succ d' =>
      have hidx : m + 1 - (d' + 1 + 1) = m - (d' + 1) := by omega
      rw [hidx]
      simp only [causalConeBack, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hji, huj⟩
        have hj : j ∈ F.nonfailed m := dm_mem_nonfailed_of_deliver_true hji
        obtain ⟨w, hw, huw⟩ := (ih d' (by omega) j hj u).mp huj
        exact ⟨w, ⟨j, hji, hw⟩, huw⟩
      · rintro ⟨w, ⟨j, hji, hw⟩, huw⟩
        have hj : j ∈ F.nonfailed m := dm_mem_nonfailed_of_deliver_true hji
        exact ⟨j, hji, (ih d' (by omega) j hj u).mpr ⟨w, hw, huw⟩⟩

private theorem fipKnownFailedByAux_eq_causalConeBack {n t : ℕ}
    (P : DecisionProtocol n (fun _ ↦ FIPState n)) (r : RunId n t) (m : ℕ) :
    ∀ (i : Fin n) (s : FIPState n),
      runState (fipExchange n) P r m i = some s →
      ∀ k, 1 ≤ k → k ≤ m →
        fipKnownFailedByAux m s k =
          Finset.univ.filter fun a : Fin n ↦
            ∃ u ∈ causalConeBack r.adv m (m - k) i, r.adv.deliver (k - 1) a u = false := by
  induction m with
  | zero => intro _ _ _ k hk1 hk0; omega
  | succ m ih =>
    intro i s hs k hk1 hkm
    have hi : i ∈ r.adv.nonfailed (m + 1) :=
      (runState_ne_none_iff_mem_nonfailed (fipExchange n) P r (m + 1) i).mp (by simp [hs])
    have hi_m : i ∈ r.adv.nonfailed m := r.adv.nonfailed_anti (Nat.le_succ m) hi
    have hdel_ii : r.adv.deliver m i i = true := by
      have := (r.adv.mem_nonfailed (m + 1) i).mp hi
      rwa [r.adv.isAlive_succ] at this
    obtain ⟨si, hsi⟩ := Option.ne_none_iff_exists'.mp
      ((runState_ne_none_iff_mem_nonfailed (fipExchange n) P r m i).mpr hi_m)
    rw [runState_succ, hsi] at hs
    simp only [hdel_ii, Bool.true_eq_false, ↓reduceIte, fipExchange_send, fipExchange_update,
      Option.some.injEq] at hs
    rw [← hs]
    have hk0 : k ≠ 0 := by omega
    by_cases hkeq : k = m + 1
    · subst hkeq
      simp only [fipKnownFailedByAux, hk0, ↓reduceIte, Nat.sub_self, causalConeBack,
        Nat.add_sub_cancel]
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        exists_eq_left]
      by_cases hai : r.adv.deliver m a i = true
      · have ha_m : a ∈ r.adv.nonfailed m := dm_mem_nonfailed_of_deliver_true hai
        obtain ⟨sa, hsa⟩ := Option.ne_none_iff_exists'.mp
          ((runState_ne_none_iff_mem_nonfailed (fipExchange n) P r m a).mpr ha_m)
        simp [hai, hsa]
      · have haf : r.adv.deliver m a i = false := Bool.eq_false_iff.mpr hai
        simp [haf]
    · have hkle : k ≤ m := by omega
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      simp only [fipKnownFailedByAux, hk0, hkeq, hkle, ↓reduceIte, hsub, causalConeBack]
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨j, hj⟩
        by_cases hji : r.adv.deliver m j i = true
        · simp only [hji, ↓reduceIte] at hj
          cases hst : runState (fipExchange n) P r m j with
          | none => simp [hst] at hj
          | some sj =>
            simp only [hst] at hj
            rw [ih j sj hst k hk1 hkle] at hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            obtain ⟨u, hu, hdrop⟩ := hj
            exact ⟨u, ⟨j, hji, hu⟩, hdrop⟩
        · simp [hji] at hj
      · rintro ⟨u, ⟨j, hji, huj⟩, hdrop⟩
        have hj_m : j ∈ r.adv.nonfailed m := dm_mem_nonfailed_of_deliver_true hji
        obtain ⟨sj, hsj⟩ := Option.ne_none_iff_exists'.mp
          ((runState_ne_none_iff_mem_nonfailed (fipExchange n) P r m j).mpr hj_m)
        refine ⟨j, ?_⟩
        simp only [hji, ↓reduceIte, hsj]
        rw [ih j sj hsj k hk1 hkle]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨u, huj, hdrop⟩

private theorem fipKnownFailedBy_eq_causalConeBack {n t : ℕ}
    (P : DecisionProtocol n (fun _ ↦ FIPState n)) (r : RunId n t) (m : ℕ) (i : Fin n)
    {s : FIPState n} (hs : runState (fipExchange n) P r m i = some s)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    fipKnownFailedBy s k =
      Finset.univ.filter fun a : Fin n ↦
        ∃ u ∈ causalConeBack r.adv m (m - k) i, r.adv.deliver (k - 1) a u = false := by
  have htime : s.time = m := by
    have := time_of_runState_eq_some (fipExchange n) P r m i hs
    rwa [fipExchange_time] at this
  rw [fipKnownFailedBy, htime]
  exact fipKnownFailedByAux_eq_causalConeBack P r m i s hs k hk1 hkm

private theorem fipKnownFailedBy_subset_knownFailedSet {n t : ℕ}
    (P : DecisionProtocol n (fun _ ↦ FIPState n)) (r : RunId n t) (m : ℕ) (i : Fin n)
    {s : FIPState n} (hs : runState (fipExchange n) P r m i = some s) {k : ℕ} (hk : k ≤ m) :
    fipKnownFailedBy s k ⊆ knownFailedSet r.adv k := by
  cases k with
  | zero => simp
  | succ k₀ =>
    have hi : i ∈ r.adv.nonfailed m :=
      (runState_ne_none_iff_mem_nonfailed (fipExchange n) P r m i).mp (by simp [hs])
    rw [fipKnownFailedBy_eq_causalConeBack P r m i hs (Nat.succ_pos k₀) hk]
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨u, hu, hdrop⟩ := ha
    have hu_nf : u ∈ r.adv.nonfailed (k₀ + 1) := by
      have hsub := causalConeBack_subset_nonfailed r.adv m (m - (k₀ + 1)) (by omega) i hi hu
      have hidx : m - (m - (k₀ + 1)) = k₀ + 1 := by omega
      rwa [hidx] at hsub
    exact (mem_knownFailedSet_succ r.adv k₀ a).mpr ⟨u, hu_nf, hdrop⟩

/-- Dwork–Moses early-stopping decision protocol (`[DM90, Figure 3]`, cited in `sec:send`, lines
1201–1221, 1305–1320) running on `fipExchange n`: agent `i` in state `s` at time `m = s.time`
decides `minVal (fipVals s)` as soon as some `k ≤ m` satisfies
`min (t + 1) (n - 1) + k ≤ m + (fipKnownFailedBy s k).card` (equivalently
`m ≥ min (t + 1) (n - 1) - ((fipKnownFailedBy s k).card - k)`). -/
def dmDecision (n t : ℕ) : DecisionProtocol n (fun _ ↦ FIPState n) :=
  fun _ s ↦
    if ∃ k : Fin (s.time + 1),
        min (t + 1) (n - 1) + k.val ≤ s.time + (fipKnownFailedBy s k.val).card then
      Action.decide (minVal (fipVals s))
    else
      Action.noop

/-- Exact decision characterization for the Dwork–Moses protocol (`sec:send`, lines 1205–1208):
under `t < n`, a nonfailed agent `i ∈ N(r, m')` decides at `(r, m')` in `dmDecision n t` if and
only if `min (t + 1) (n - 1) ≤ m' + waste r.adv`. -/
theorem dmDecision_decides_iff {n t : ℕ} (ht : t < n) (r : RunId n t) (m' : ℕ) {i : Fin n}
    (hi : i ∈ r.adv.nonfailed m') :
    (∃ v, isDeciding (fipExchange n) (dmDecision n t) i v r m') ↔
      min (t + 1) (n - 1) ≤ m' + waste r.adv := by
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp
    ((runState_ne_none_iff_mem_nonfailed (fipExchange n) (dmDecision n t) r m' i).mpr hi)
  have htime : s.time = m' := by
    have := time_of_runState_eq_some (fipExchange n) (dmDecision n t) r m' i hs
    rwa [fipExchange_time] at this
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨s', hs', hP⟩ := (isDeciding_iff _ _ _ _ _ _).mp hv
    rw [hs, Option.some.injEq] at hs'
    subst hs'
    simp only [dmDecision] at hP
    by_cases hcond : ∃ k : Fin (s.time + 1),
        min (t + 1) (n - 1) + k.val ≤ s.time + (fipKnownFailedBy s k.val).card
    · obtain ⟨k, hk⟩ := hcond
      have hkle : k.val ≤ m' := by omega
      have hsub := fipKnownFailedBy_subset_knownFailedSet (dmDecision n t) r m' i hs hkle
      have hcard : (fipKnownFailedBy s k.val).card ≤ numKnownFailed r.adv k.val :=
        Finset.card_le_card hsub
      have hdw : diff r.adv k.val ≤ waste r.adv := diff_le_waste r.adv k.val
      simp only [diff] at hdw
      omega
    · simp only [hcond, ↓reduceIte] at hP
      cases hP
  · intro hge
    suffices hcond : ∃ k : Fin (s.time + 1),
        min (t + 1) (n - 1) + k.val ≤ s.time + (fipKnownFailedBy s k.val).card by
      refine ⟨minVal (fipVals s), (isDeciding_iff _ _ _ _ _ _).mpr ⟨s, hs, ?_⟩⟩
      simp [dmDecision, hcond]
    obtain ⟨kStar, hkStar_le, hkStar_eq⟩ := exists_diff_eq_waste r.adv
    by_cases hw0 : waste r.adv = 0
    · refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
      simp only [fipKnownFailedBy_zero, Finset.card_empty, htime]
      omega
    · have hw_pos : 1 ≤ waste r.adv := by omega
      have hdiff_pos : 1 ≤ numKnownFailed r.adv kStar - kStar := by
        rw [← diff, hkStar_eq]; exact hw_pos
      have hkStar_pos : 1 ≤ kStar := by
        by_contra h0
        have hk0 : kStar = 0 := by omega
        subst hk0
        simp [diff] at hkStar_eq
        omega
      have hkStar_le_m' : kStar ≤ m' := by
        have hkf_t := numKnownFailed_le_t r.adv kStar
        rw [← hkStar_eq, diff] at hge
        omega
      by_cases hkm_eq : kStar = m'
      · have hkf_t := numKnownFailed_le_t r.adv kStar
        have hkf_c := numKnownFailed_le_card_crashedBy r.adv kStar
        have hsum := r.adv.card_nonfailed_add_card_crashedBy kStar
        have hnf_one : (r.adv.nonfailed m').card = 1 := by
          rw [← hkStar_eq, diff] at hge
          subst hkm_eq
          have hi_card : 1 ≤ (r.adv.nonfailed kStar).card := Finset.card_pos.mpr ⟨i, hi⟩
          omega
        have hnf_eq : r.adv.nonfailed m' = {i} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi)
            (by rw [Finset.card_singleton, hnf_one])).symm
        refine ⟨⟨m', by omega⟩, ?_⟩
        have hfip_eq : fipKnownFailedBy s m' = knownFailedSet r.adv m' := by
          rw [fipKnownFailedBy_eq_causalConeBack (dmDecision n t) r m' i hs (by omega)
            (le_refl m')]
          cases hm' : m' with
          | zero => omega
          | succ m₀ =>
            ext a
            simp only [Nat.sub_self, causalConeBack, Nat.add_sub_cancel, Finset.mem_filter,
              Finset.mem_univ, true_and, mem_knownFailedSet_succ]
            rw [← hm', hnf_eq]
        dsimp only
        rw [htime, hfip_eq]
        change min (t + 1) (n - 1) + m' ≤ m' + numKnownFailed r.adv m'
        rw [← hkStar_eq, diff] at hge
        rw [← hkm_eq]
        omega
      · have hkStar_lt : kStar < m' := by omega
        by_contra hno
        push Not at hno
        have hlt_star := hno ⟨kStar, by omega⟩
        have hlt_succ := hno ⟨kStar + 1, by omega⟩
        dsimp only at hlt_star hlt_succ
        rw [htime] at hlt_star hlt_succ
        have hkf_lt : (fipKnownFailedBy s kStar).card < numKnownFailed r.adv kStar := by
          rw [← hkStar_eq, diff] at hge
          omega
        have hsucc_le : (fipKnownFailedBy s (kStar + 1)).card ≤ numKnownFailed r.adv kStar := by
          rw [← hkStar_eq, diff] at hge
          omega
        let C := causalConeBack r.adv m' (m' - kStar) i
        let U := Finset.univ \ C
        have hU_sub : U ⊆ fipKnownFailedBy s (kStar + 1) := by
          intro a ha
          simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and] at ha
          rw [fipKnownFailedBy_eq_causalConeBack (dmDecision n t) r m' i hs
            (Nat.succ_pos kStar) (by omega)]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨i, mem_causalConeBack_self r.adv m' (m' - (kStar + 1)) (by omega) i hi, ?_⟩
          by_contra hne
          have htr : r.adv.deliver kStar a i = true := Bool.eq_true_of_not_eq_false hne
          have hmemC : a ∈ C := by
            have hstep := mem_causalConeBack_succ r.adv m' (m' - (kStar + 1)) (by omega) i hi a
            have hidx1 : m' - (kStar + 1) + 1 = m' - kStar := by omega
            have hidx2 : m' - (m' - kStar) = kStar := by omega
            rw [hidx1] at hstep
            apply hstep.mpr
            rw [hidx2]
            exact ⟨i, mem_causalConeBack_self r.adv m' (m' - (kStar + 1)) (by omega) i hi, htr⟩
          exact ha hmemC
        have hcr_sub : r.adv.crashedBy kStar ⊆ U := by
          intro a ha
          simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro haC
          have hsub := causalConeBack_subset_nonfailed r.adv m' (m' - kStar) (by omega) i hi haC
          have hidx : m' - (m' - kStar) = kStar := by omega
          rw [hidx, r.adv.mem_nonfailed] at hsub
          rw [r.adv.mem_crashedBy] at ha
          rw [ha] at hsub
          cases hsub
        have hcr_eq_U : r.adv.crashedBy kStar = U := by
          apply Finset.eq_of_subset_of_card_le hcr_sub
          have h1 := Finset.card_le_card hU_sub
          have h2 := numKnownFailed_le_card_crashedBy r.adv kStar
          omega
        have hC_eq_nf : C = r.adv.nonfailed kStar := by
          ext u
          rw [r.adv.mem_nonfailed]
          have hu_iff : u ∈ r.adv.crashedBy kStar ↔ u ∉ C := by
            rw [hcr_eq_U]
            simp [U]
          rw [r.adv.mem_crashedBy] at hu_iff
          cases hal : r.adv.isAlive kStar u <;> simp_all
        have hfip_eq : fipKnownFailedBy s kStar = knownFailedSet r.adv kStar := by
          rw [fipKnownFailedBy_eq_causalConeBack (dmDecision n t) r m' i hs hkStar_pos
            (by omega)]
          cases hk : kStar with
          | zero => omega
          | succ k₀ =>
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_sub_cancel,
              mem_knownFailedSet_succ]
            have hC_eq' : causalConeBack r.adv m' (m' - (k₀ + 1)) i = r.adv.nonfailed (k₀ + 1) := by
              rw [← hk]; exact hC_eq_nf
            rw [hC_eq']
        rw [hfip_eq] at hkf_lt
        exact lt_irrefl _ hkf_lt

/-- Under `t < n` and `min (t + 1) (n - 1) ≤ m + waste r.adv`, all nonfailed agents at time `m`
have the same set `floodVals r m i`. -/
theorem dm_uniform_of_cond {n t : ℕ} (ht : t < n) (r : RunId n t) (m : ℕ)
    (hge : min (t + 1) (n - 1) ≤ m + waste r.adv) :
    ∀ i ∈ r.adv.nonfailed m, ∀ j ∈ r.adv.nonfailed m, floodVals r m i = floodVals r m j := by
  obtain ⟨kStar, _, hkStar_eq⟩ := exists_diff_eq_waste r.adv
  by_cases hw0 : waste r.adv = 0
  · rw [hw0, add_zero] at hge
    intro i hi j hj
    exact floodVals_eq_of_ge_min r hge hi hj
  · have hkf_t := numKnownFailed_le_t r.adv kStar
    have hdiff_pos : 1 ≤ numKnownFailed r.adv kStar - kStar := by
      rw [← diff, hkStar_eq]; omega
    have hkStar_le : kStar ≤ m := by
      rw [← hkStar_eq, diff] at hge
      omega
    rcases r.adv.exists_noNewCrash_or_card_crashedBy_ge kStar (m - kStar) with
        ⟨s, hs1, hs2, hnc⟩ | hcard
    · have hsm : s ≤ m := by omega
      have hclean : r.adv.CleanRound s := r.adv.cleanRound_of_noNewCrash hnc
      have hs_eq : ∀ u ∈ r.adv.nonfailed s, ∀ w ∈ r.adv.nonfailed s,
          floodVals r s u = floodVals r s w :=
        fun u hu w hw ↦ lynch_lem1 r s hclean hu hw
      intro i hi j hj
      have hi_s : i ∈ r.adv.nonfailed s := r.adv.nonfailed_anti hsm hi
      have hj_s : j ∈ r.adv.nonfailed s := r.adv.nonfailed_anti hsm hj
      rw [lynch_lem2_stable r s hs_eq m hsm i hi, lynch_lem2_stable r s hs_eq m hsm j hj]
      exact hs_eq i hi_s j hj_s
    · have hidx : kStar + (m - kStar) = m := by omega
      rw [hidx] at hcard
      have hkf_cr := numKnownFailed_le_card_crashedBy r.adv kStar
      have hcm_t := r.adv.card_crashedBy_le m
      have hsum := r.adv.card_nonfailed_add_card_crashedBy m
      have hnf_le : (r.adv.nonfailed m).card ≤ 1 := by
        rw [← hkStar_eq, diff] at hge
        omega
      intro i hi j hj
      have hij : i = j := Finset.card_le_one.mp hnf_le i hi j hj
      rw [hij]

/-- Under `t < n`, the Dwork–Moses protocol `dmDecision n t` satisfies SBA (Agreement, Validity,
and Simultaneity) with respect to `fipExchange n` in `Crash_t`. -/
theorem dmDecision_isSBA {n t : ℕ} (ht : t < n) :
    IsSBA t (fipExchange n) (dmDecision n t) where
  agreement := by
    rw [agreement_iff]
    intro r m₁ m₂ i j v v' hdec₁ hdec₂
    have helper : ∀ (m₁ m₂ : ℕ) (i j : Fin n) (v v' : Fin 2), m₁ ≤ m₂ →
        isDeciding (fipExchange n) (dmDecision n t) i v r m₁ →
        isDeciding (fipExchange n) (dmDecision n t) j v' r m₂ → v = v' := by
      intro a b p q vp vq hle hp hq
      obtain ⟨sp, hsp, hPp⟩ := (isDeciding_iff _ _ _ _ _ _).mp hp
      obtain ⟨sq, hsq, hPq⟩ := (isDeciding_iff _ _ _ _ _ _).mp hq
      have hp_nf : p ∈ r.adv.nonfailed a :=
        (runState_ne_none_iff_mem_nonfailed (fipExchange n) (dmDecision n t) r a p).mp
          (by simp [hsp])
      have hq_nf : q ∈ r.adv.nonfailed b :=
        (runState_ne_none_iff_mem_nonfailed (fipExchange n) (dmDecision n t) r b q).mp
          (by simp [hsq])
      have hge := (dmDecision_decides_iff ht r a hp_nf).mp ⟨vp, hp⟩
      have hvp : vp = minVal (floodVals r a p) := by
        simp only [dmDecision] at hPp
        split_ifs at hPp
        rw [← fipVals_eq_floodVals (dmDecision n t) r a p hsp]
        exact (Action.decide.inj hPp).symm
      have hvq : vq = minVal (floodVals r b q) := by
        simp only [dmDecision] at hPq
        split_ifs at hPq
        rw [← fipVals_eq_floodVals (dmDecision n t) r b q hsq]
        exact (Action.decide.inj hPq).symm
      have hunif := dm_uniform_of_cond ht r a hge
      have hq_a : q ∈ r.adv.nonfailed a := r.adv.nonfailed_anti hle hq_nf
      rw [hvp, hvq, lynch_lem2_stable r a hunif b hle q hq_nf, hunif p hp_nf q hq_a]
    rcases le_total m₁ m₂ with hle | hle
    · exact helper m₁ m₂ i j v v' hle hdec₁ hdec₂
    · exact (helper m₂ m₁ j i v' v hle hdec₂ hdec₁).symm
  validity := by
    rw [validity_iff]
    intro r m i v hdec
    obtain ⟨s, hs, hP⟩ := (isDeciding_iff _ _ _ _ _ _).mp hdec
    have hi : i ∈ r.adv.nonfailed m :=
      (runState_ne_none_iff_mem_nonfailed (fipExchange n) (dmDecision n t) r m i).mp
        (by simp [hs])
    have hv : v = minVal (floodVals r m i) := by
      simp only [dmDecision] at hP
      split_ifs at hP
      rw [← fipVals_eq_floodVals (dmDecision n t) r m i hs]
      exact (Action.decide.inj hP).symm
    rw [hv]
    exact mem_floodVals_imp_existsInitVal r m i (minVal_mem (floodVals_nonempty r m i hi))
  simultaneity := by
    rw [simultaneity_iff]
    intro r m i j v hdec hj
    obtain ⟨s, hs, _⟩ := (isDeciding_iff _ _ _ _ _ _).mp hdec
    have hi : i ∈ r.adv.nonfailed m :=
      (runState_ne_none_iff_mem_nonfailed (fipExchange n) (dmDecision n t) r m i).mp
        (by simp [hs])
    have hge := (dmDecision_decides_iff ht r m hi).mp ⟨v, hdec⟩
    exact (dmDecision_decides_iff ht r m hj).mpr hge

/-- Under `t < n`, `dmDecision n t` satisfies Self-Agreement. -/
theorem dmDecision_selfAgreement {n t : ℕ} (ht : t < n) :
    SelfAgreement t (fipExchange n) (dmDecision n t) := by
  rw [selfAgreement_iff]
  intro r m₁ m₂ i v v' _ hdec₁ hdec₂
  exact (agreement_iff t (fipExchange n) (dmDecision n t)).mp
    (dmDecision_isSBA ht).agreement r m₁ m₂ i i v v' hdec₁ hdec₂

/-- Under `t < n`, `dmDecision n t` satisfies Termination (deciding by round `min (t + 1) (n - 1)`
at latest). -/
theorem dmDecision_termination {n t : ℕ} (ht : t < n) :
    Termination t (fipExchange n) (dmDecision n t) := by
  rw [termination_iff]
  intro r i
  refine ⟨min (t + 1) (n - 1), ?_⟩
  by_cases hi : i ∈ r.adv.nonfailed (min (t + 1) (n - 1))
  · right
    exact (dmDecision_decides_iff ht r (min (t + 1) (n - 1)) hi).mpr (Nat.le_add_right _ _)
  · exact Or.inl hi

/-! ### Comparison of SendWaste and Dwork–Moses (`sec:send`, Theorem 2, L1305–1320) -/

/-- Every nonfailed agent's SendWaste estimate `d_i(r, m)` is bounded above by the true waste
`\W(r)` of the run. -/
theorem sendWasteEst_le_waste {n t : ℕ} (F : Adversary n t) (m : ℕ) :
    ∀ i ∈ F.nonfailed m, sendWasteEst F m i ≤ waste F := by
  induction m with
  | zero => intro i _; simp
  | succ m ih =>
    intro i hi
    have hi_m : i ∈ F.nonfailed m := F.nonfailed_anti (Nat.le_succ m) hi
    rw [sendWasteEst_succ]
    refine max_le (max_le (ih i hi_m) ?_) ?_
    · apply Finset.sup_le
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ih j (dm_mem_nonfailed_of_deliver_true hj)
    · have hm_le := missingCount_le_numKnownFailed F (m + 1) hi
      have hdw := diff_le_waste F (m + 1)
      simp only [diff] at hdw
      omega

/-- If Dwork–Moses decides at round `m'`, then every agent at round `m' + 1` satisfies
SendWaste's early-stopping condition `min (t + 1) (n - 1) ≤ (m' + 1) + d_i(r, m' + 1)`. -/
theorem sendWaste_decides_by_dm_succ {n t : ℕ} (ht : t < n) (r : RunId n t) (m' : ℕ)
    (hdm : min (t + 1) (n - 1) ≤ m' + waste r.adv) (i : Fin n) :
    min (t + 1) (n - 1) ≤ (m' + 1) + sendWasteEst r.adv (m' + 1) i := by
  obtain ⟨kStar, _, hkStar_eq⟩ := exists_diff_eq_waste r.adv
  by_cases hw0 : waste r.adv = 0
  · omega
  · have hkf_t := numKnownFailed_le_t r.adv kStar
    have hkStar_le : kStar ≤ m' := by
      rw [← hkStar_eq, diff] at hdm
      omega
    have h1 := sendWasteEst_mono r.adv (show kStar + 1 ≤ m' + 1 by omega) i
    have h2 := missingCount_sub_le_sendWasteEst r.adv kStar i
    have h3 := card_crashedBy_le_missingCount_succ r.adv kStar i
    have h4 := numKnownFailed_le_card_crashedBy r.adv kStar
    rw [← hkStar_eq, diff] at hdm hw0
    omega

/-- Predicate expressing that `m` is the earliest (first) decision round of protocol `(E, P)` on
run `r`: every nonfailed agent decides at round `m`, and no nonfailed agent decides at any round
`k < m`. -/
def FirstDecisionRound {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) (r : RunId n t) (m : ℕ) : Prop :=
  (∀ i ∈ r.adv.nonfailed m, ∃ v : Fin 2, isDeciding E P i v r m) ∧
  (∀ k < m, ∀ i ∈ r.adv.nonfailed k, ∀ v : Fin 2, ¬ isDeciding E P i v r k)

/-- Characterization of `FirstDecisionRound`. -/
theorem firstDecisionRound_iff {n t : ℕ} {State Msg : Fin n → Type*}
    (E : Exchange n State Msg) (P : DecisionProtocol n State) (r : RunId n t) (m : ℕ) :
    FirstDecisionRound E P r m ↔
      (∀ i ∈ r.adv.nonfailed m, ∃ v : Fin 2, isDeciding E P i v r m) ∧
      (∀ k < m, ∀ i ∈ r.adv.nonfailed k, ∀ v : Fin 2, ¬ isDeciding E P i v r k) := by rfl

/-- Under `t < n`, `dmDecision n t` has a unique first decision round on every run `r`, namely
`min (t + 1) (n - 1) - waste r.adv`. -/
theorem dmDecision_firstDecisionRound {n t : ℕ} (ht : t < n) (r : RunId n t) :
    FirstDecisionRound (fipExchange n) (dmDecision n t) r (min (t + 1) (n - 1) - waste r.adv) := by
  rw [firstDecisionRound_iff]
  constructor
  · intro i hi
    exact (dmDecision_decides_iff ht r _ hi).mpr (by omega)
  · intro k hk i hi v hv
    have hge := (dmDecision_decides_iff ht r k hi).mp ⟨v, hv⟩
    omega

/-- Under `t < n`, `FirstDecisionRound` for `dmDecision n t` determines `m'` uniquely as
`min (t + 1) (n - 1) - waste r.adv`. -/
theorem firstDecisionRound_dm_eq {n t : ℕ} (ht : t < n) {r : RunId n t} {m' : ℕ}
    (hfirst : FirstDecisionRound (fipExchange n) (dmDecision n t) r m') :
    m' = min (t + 1) (n - 1) - waste r.adv := by
  obtain ⟨hdec, hno⟩ := (firstDecisionRound_iff _ _ _ _).mp hfirst
  obtain ⟨i, hi⟩ := r.adv.nonfailed_nonempty ht m'
  have hge := (dmDecision_decides_iff ht r m' hi).mp (hdec i hi)
  by_contra hne
  have hlt : min (t + 1) (n - 1) - waste r.adv < m' := by omega
  obtain ⟨j, hj⟩ := r.adv.nonfailed_nonempty ht (min (t + 1) (n - 1) - waste r.adv)
  obtain ⟨v, hv⟩ := (dmDecision_decides_iff ht r _ hj).mpr (by omega)
  exact hno _ hlt j hj v hv

/-- Section 7 Theorem 2 (`sec:send`, lines 1313–1320): let `r` be a run in `Crash_t` (`t < n`).
If Dwork and Moses' protocol (`dmDecision n t`) first decides on `r` at round `m'`, then
SendWaste (`sendWasteDecision n t`) first decides on the corresponding run `r` at some round `m`
satisfying `m' ≤ m ∧ m ≤ m' + 1`. -/
theorem sendWaste_vs_dworkMoses {n t : ℕ} (ht : t < n) (r : RunId n t) (m' : ℕ)
    (hdm : FirstDecisionRound (fipExchange n) (dmDecision n t) r m') :
    ∃ m : ℕ, FirstDecisionRound (sendWasteExchange n) (sendWasteDecision n t) r m ∧
      m' ≤ m ∧ m ≤ m' + 1 := by
  have hm'_eq : m' = min (t + 1) (n - 1) - waste r.adv := firstDecisionRound_dm_eq ht hdm
  have hdm_ge : min (t + 1) (n - 1) ≤ m' + waste r.adv := by omega
  have hno_lt : ∀ k < m', ∀ i ∈ r.adv.nonfailed k, ∀ v : Fin 2,
      ¬ isDeciding (sendWasteExchange n) (sendWasteDecision n t) i v r k := by
    intro k hk i hi v hv
    have hsw := (sendWaste_decides_iff r k hi).mp ⟨v, hv⟩
    have hle := sendWasteEst_le_waste r.adv k i hi
    omega
  by_cases hnow : ∀ i ∈ r.adv.nonfailed m',
      ∃ v : Fin 2, isDeciding (sendWasteExchange n) (sendWasteDecision n t) i v r m'
  · exact ⟨m', (firstDecisionRound_iff _ _ _ _).mpr ⟨hnow, hno_lt⟩, le_refl m', Nat.le_succ m'⟩
  · refine ⟨m' + 1, (firstDecisionRound_iff _ _ _ _).mpr ⟨?_, ?_⟩, Nat.le_succ m', le_refl _⟩
    · intro i hi
      exact (sendWaste_decides_iff r (m' + 1) hi).mpr
        (sendWaste_decides_by_dm_succ ht r m' hdm_ge i)
    · intro k hk i hi v hv
      by_cases hkm : k < m'
      · exact hno_lt k hkm i hi v hv
      · have hkeq : k = m' := by omega
        subst hkeq
        apply hnow
        intro j hj
        have hsba := ((isOptimumSBA_iff t (sendWasteExchange n) (sendWasteDecision n t)).mp
          (sendWaste_isOptimumSBA ht)).1
        exact (simultaneity_iff t (sendWasteExchange n) (sendWasteDecision n t)).mp
          hsba.simultaneity r k i j v hv hj

/-! ### Sharpness Witness (`m = m' + 1` at `n = 4, t = 2`) and Joint Non-Vacuity Witness -/

/-- Concrete `Crash_2` adversary on `n = 4` agents: in round 1, agent `2` crashes (delivering to
`{1, 3}`, dropping to `{0, 2}`) and agent `3` crashes (delivering to `{0, 2}`, dropping to
`{1, 3}`); agents `0, 1` never crash. Here `#KF(r, 1) = 2`, `waste = 1`, while each survivor sees
only `1` missing message in round 1, so `sendWasteEst = 0` in every round. -/
def sharpAdv42 : Adversary 4 2 where
  deliver m a b :=
    if m = 0 then
      if a = 2 then (b == 1 || b == 3)
      else if a = 3 then (b == 0 || b == 2)
      else true
    else
      !(a == 2 || a == 3)
  crash_of_drop m a b h := by
    fin_cases a <;> fin_cases b <;> cases m <;> simp_all
  stay_crashed m₁ m₂ a b hlt h := by
    have hm₂ : m₂ ≠ 0 := by omega
    fin_cases a <;> fin_cases b <;> cases m₁ <;> simp_all
  card_faulty_le S hS := by
    have hsub : S ⊆ ({2, 3} : Finset (Fin 4)) := by
      intro a ha
      obtain ⟨m, hm⟩ := hS a ha
      fin_cases a <;> cases m <;> simp_all
    exact le_trans (Finset.card_le_card hsub) (by decide)

/-- Non-constant initial-value assignment on `4` agents: agents `0, 2` start with `0`, agents
`1, 3` start with `1`. -/
def witnessInit4 : Fin 4 → Fin 2 :=
  fun i ↦ if i = 0 ∨ i = 2 then 0 else 1

/-- Concrete run on `n = 4, t = 2` with non-constant initial values and asymmetric round-1 crash
pattern `sharpAdv42`. -/
def sharpRun42 : RunId 4 2 :=
  ⟨witnessInit4, sharpAdv42⟩

private theorem sharpAdv42_nonfailed_succ (k : ℕ) :
    sharpAdv42.nonfailed (k + 1) = ({0, 1} : Finset (Fin 4)) := by
  ext i
  rw [sharpAdv42.mem_nonfailed, sharpAdv42.isAlive_succ]
  fin_cases i <;> cases k <;> simp [sharpAdv42]

private theorem sharpAdv42_knownFailed_one :
    knownFailedSet sharpAdv42 1 = ({2, 3} : Finset (Fin 4)) := by
  ext a
  rw [mem_knownFailedSet_succ, sharpAdv42_nonfailed_succ]
  fin_cases a <;> simp [sharpAdv42]

private theorem sharpAdv42_waste : waste sharpAdv42 = 1 := by
  apply le_antisymm
  · obtain ⟨k, _, hk⟩ := exists_diff_eq_waste sharpAdv42
    rw [← hk, diff]
    cases k with
    | zero => simp
    | succ k₀ =>
      have hkf := numKnownFailed_le_t sharpAdv42 (k₀ + 1)
      omega
  · have h1 := diff_le_waste sharpAdv42 1
    have hd1 : diff sharpAdv42 1 = 1 := by
      simp [diff, numKnownFailed, sharpAdv42_knownFailed_one]
    omega

private theorem sharpAdv42_missing_le (m : ℕ) (i : Fin 4) :
    missingCount sharpAdv42 (m + 1) i - (m + 1) = 0 := by
  cases m with
  | zero =>
    have hmc : missingCount sharpAdv42 1 i ≤ 1 := by
      rw [missingCount_succ]
      fin_cases i
      · change (Finset.univ.filter fun j : Fin 4 ↦ sharpAdv42.deliver 0 j 0 = false).card ≤ 1
        have : (Finset.univ.filter fun j : Fin 4 ↦ sharpAdv42.deliver 0 j 0 = false) = {2} := by
          ext j; fin_cases j <;> simp [sharpAdv42]
        rw [this]; decide
      · change (Finset.univ.filter fun j : Fin 4 ↦ sharpAdv42.deliver 0 j 1 = false).card ≤ 1
        have : (Finset.univ.filter fun j : Fin 4 ↦ sharpAdv42.deliver 0 j 1 = false) = {3} := by
          ext j; fin_cases j <;> simp [sharpAdv42]
        rw [this]; decide
      · change (Finset.univ.filter fun j : Fin 4 ↦ sharpAdv42.deliver 0 j 2 = false).card ≤ 1
        have : (Finset.univ.filter fun j : Fin 4 ↦ sharpAdv42.deliver 0 j 2 = false) = {2} := by
          ext j; fin_cases j <;> simp [sharpAdv42]
        rw [this]; decide
      · change (Finset.univ.filter fun j : Fin 4 ↦ sharpAdv42.deliver 0 j 3 = false).card ≤ 1
        have : (Finset.univ.filter fun j : Fin 4 ↦ sharpAdv42.deliver 0 j 3 = false) = {3} := by
          ext j; fin_cases j <;> simp [sharpAdv42]
        rw [this]; decide
    change missingCount sharpAdv42 1 i - 1 = 0
    omega
  | succ m₀ =>
    have hmc := missingCount_le_t sharpAdv42 (m₀ + 1 + 1) i
    omega

private theorem sharpAdv42_sendWasteEst (m : ℕ) (i : Fin 4) :
    sendWasteEst sharpAdv42 m i = 0 := by
  induction m generalizing i with
  | zero => exact sendWasteEst_zero sharpAdv42 i
  | succ m ih =>
    have hsup : ((Finset.univ.filter fun j : Fin 4 ↦ sharpAdv42.deliver m j i = true).sup
        fun j ↦ sendWasteEst sharpAdv42 m j) = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro j _
      simp [ih j]
    rw [sendWasteEst_succ, ih i, hsup, sharpAdv42_missing_le]
    simp

/-- Sharpness of Section 7 Theorem 2 (`sendWaste_vs_dworkMoses`): on the concrete `n = 4, t = 2`
run `sharpRun42`, Dwork–Moses first decides at round `m' = 2` whereas SendWaste first decides at
round `m = 3 = m' + 1`. -/
theorem sendWaste_vs_dworkMoses_sharp :
    FirstDecisionRound (fipExchange 4) (dmDecision 4 2) sharpRun42 2 ∧
    FirstDecisionRound (sendWasteExchange 4) (sendWasteDecision 4 2) sharpRun42 3 := by
  have ht : (2 : ℕ) < 4 := by decide
  constructor
  · have h := dmDecision_firstDecisionRound ht sharpRun42
    simpa [sharpRun42, sharpAdv42_waste] using h
  · rw [firstDecisionRound_iff]
    constructor
    · intro i hi
      exact (sendWaste_decides_iff sharpRun42 3 hi).mpr
        (by simp [sharpRun42, sharpAdv42_sendWasteEst])
    · intro k hk i hi v hv
      have hge := (sendWaste_decides_iff sharpRun42 k hi).mp ⟨v, hv⟩
      simp only [sharpRun42, sharpAdv42_sendWasteEst, add_zero] at hge
      omega

/-- Joint non-vacuity witness on a non-degenerate `n = 4, t = 2` system with non-constant initial
values (`0` and `1` both present) and non-trivial crash failures (`sharpRun42`): all main protocol
optimality and SBA theorems across Sections 4–7 are simultaneously inhabited, and every protocol
decides on `sharpRun42` by round `3`. -/
theorem nonvacuity_witness_n4_t2 :
    (existsInitVal 0 sharpRun42 0 ∧ existsInitVal 1 sharpRun42 0) ∧
    IsOptimumSBA 2 (floodExchange 4) (floodPlusDecision 4 2) ∧
    IsOptimumSBA 2 (countExchange 4) (countDecision 4 2) ∧
    IsOptimumSBA 2 (countPRExchange 4) (countPRDecision 4 2) ∧
    IsOptimumSBA 2 (vecExchange 4) (vecOptDecision 4 2) ∧
    IsOptimumSBA 2 (sendWasteExchange 4) (sendWasteDecision 4 2) ∧
    IsSBA 2 (fipExchange 4) (dmDecision 4 2) ∧
    (∃ v, isDeciding (fipExchange 4) (dmDecision 4 2) 0 v sharpRun42 2) ∧
    (∃ v, isDeciding (sendWasteExchange 4) (sendWasteDecision 4 2) 0 v sharpRun42 3) := by
  have ht : (2 : ℕ) < 4 := by decide
  have h0_nf2 : (0 : Fin 4) ∈ sharpRun42.adv.nonfailed 2 := by
    change (0 : Fin 4) ∈ sharpAdv42.nonfailed 2
    rw [sharpAdv42_nonfailed_succ]
    simp
  have h0_nf3 : (0 : Fin 4) ∈ sharpRun42.adv.nonfailed 3 := by
    change (0 : Fin 4) ∈ sharpAdv42.nonfailed 3
    rw [sharpAdv42_nonfailed_succ]
    simp
  refine ⟨⟨(existsInitVal_iff 0 sharpRun42 0).mpr ⟨0, rfl⟩,
      (existsInitVal_iff 1 sharpRun42 0).mpr ⟨1, rfl⟩⟩,
    floodPlus_isOptimumSBA ht, count_isOptimumSBA ht,
    countPR_isOptimumSBA ht, vecOpt_isOptimumSBA ht, sendWaste_isOptimumSBA ht,
    dmDecision_isSBA ht, ?_, ?_⟩
  · exact ((firstDecisionRound_iff _ _ _ _).mp sendWaste_vs_dworkMoses_sharp.1).1 0 h0_nf2
  · exact ((firstDecisionRound_iff _ _ _ _).mp sendWaste_vs_dworkMoses_sharp.2).1 0 h0_nf3

end

end Papers.arxiv_2511_22380
