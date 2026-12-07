module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Berger, Arman Rouhani, Marc Schröder,
   "Fixed Order Scheduling with Deadlines", arXiv:2412.10760, https://arxiv.org/abs/2412.10760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10760.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# First-Fit 2-Approximation for Monotone Slacks and Deadlines

This module formalizes Section 3.2 (`main.tex:324-405`), Section 3.3 (`main.tex:406-416`),
Appendix A.1 (`main.tex:571-628`), and Appendix A.2 (`main.tex:630-698`) of Andre Berger,
Arman Rouhani, and Marc Schröder, *Fixed Order Scheduling with Deadlines* (`arXiv:2412.10760`).

## Main definitions

* `Papers.arxiv_2412_10760.lastJobOn`: the lowest-priority (largest-indexed) job `l*_i` on
  an optimal machine `i`.
* `Papers.arxiv_2412_10760.maxFFJobOn`: the lowest-priority job `e*_i` among those in `J*_i`
  placed on the maximum First-Fit machine (Appendix A.2).
* `Papers.arxiv_2412_10760.example1`: the tight `(2k + 1) / (k + 1)` instance family from
  Example 1 (`\label{ex1}`, `main.tex:401-405`).

## Main results

* `nfSchedule_eq_ffSchedule_of_antitone_slack` (Lemma 2): for
  non-increasing slacks, Next-Fit and First-Fit produce identical schedules.
* `claim_ub1` (Claim 3) and `claim_ub2` (Claim 4).
* `ffCount_lt_two_mul_opt_of_antitone_slack`, `ffCount_le_two_mul_opt_of_antitone_slack`, and
  `example1_tight_antitone_slack` (Theorem 2): First-Fit (and Next-Fit) is a
  tight `2`-approximation for non-increasing slacks.
* `ffCount_example1`, `opt_example1`, `example1_ratio`, `example1_slack` (Example 1 and
  Remark at `main.tex:626-628`).
* `claim_ub2_nds` (Claim 5), `ffCount_lt_two_mul_opt_of_monotone_slack`,
  and `example1_tight_monotone_slack` (Theorem 3): First-Fit is a tight
  `2`-approximation for non-decreasing slacks.
* `claim_ub2_nid` (Claim 6, `main.tex:660-666`) and `ffCount_lt_two_mul_opt_of_antitone_d`
  (Theorem 4): First-Fit is a `2`-approximation for non-increasing
  deadlines.
-/

public section

namespace Papers.arxiv_2412_10760

/-! ### Helper: last job on each optimal machine and greedy matching contradiction -/

/-- The last (highest-indexed / lowest-priority) job `l*_i` assigned to machine `i` under a
surjective schedule `τ* : Fin n → Fin m`. -/
def lastJobOn {n m : ℕ} (τ : Fin n → Fin m) (hsurj : Function.Surjective τ) (i : Fin m) : Fin n :=
  (machineJobs τ i).max' (by
    obtain ⟨j, hj⟩ := hsurj i
    exact ⟨j, mem_machineJobs.2 hj⟩)

theorem lastJobOn_mem {n m : ℕ} (τ : Fin n → Fin m) (hsurj : Function.Surjective τ) (i : Fin m) :
    τ (lastJobOn τ hsurj i) = i :=
  mem_machineJobs.1 (Finset.max'_mem _ _)

theorem le_lastJobOn {n m : ℕ} (τ : Fin n → Fin m) (hsurj : Function.Surjective τ) (i : Fin m)
    {j : Fin n} (hj : τ j = i) : j ≤ lastJobOn τ hsurj i :=
  Finset.le_max' _ j (mem_machineJobs.2 hj)

theorem lastJobOn_injective {n m : ℕ} (τ : Fin n → Fin m) (hsurj : Function.Surjective τ) :
    Function.Injective (lastJobOn τ hsurj) := by
  intro i₁ i₂ h
  have h1 := lastJobOn_mem τ hsurj i₁
  have h2 := lastJobOn_mem τ hsurj i₂
  rw [h] at h1
  exact h1.symm.trans h2

theorem machineLoad_le_d_lastJobOn {n m : ℕ} {I : Instance n} {τ : Fin n → Fin m}
    (hfeas : IsFeasibleSchedule I τ) (hsurj : Function.Surjective τ) (i : Fin m) :
    machineLoad I τ i ≤ I.d (lastJobOn τ hsurj i) := by
  have hmem := lastJobOn_mem τ hsurj i
  have hmax : ∀ k, τ k = τ (lastJobOn τ hsurj i) → k ≤ lastJobOn τ hsurj i := by
    intro k hk
    rw [hmem] at hk
    exact le_lastJobOn τ hsurj i hk
  calc machineLoad I τ i
      = machineLoad I τ (τ (lastJobOn τ hsurj i)) := by rw [hmem]
    _ = completionTime I τ (lastJobOn τ hsurj i) := machineLoad_eq_completionTime_of_max I τ hmax
    _ ≤ I.d (lastJobOn τ hsurj i) := hfeas.le_deadline (lastJobOn τ hsurj i)

/-- Greedy injective assignment of distinct First-Fit machines avoiding a forbidden set `M`:
if for each `i : Fin m` the candidate pool `Finset.range (bound i) \ M` has size `> i`, then
there is an injective map `q : Fin m → ℕ` with `q i < bound i` and `q i ∉ M`. -/
private theorem exists_inj_avoiding {m : ℕ} (bound : Fin m → ℕ) (M : Finset ℕ)
    (hcard : ∀ i : Fin m, i.val < ((Finset.range (bound i)) \ M).card) :
    ∃ q : Fin m → ℕ, Function.Injective q ∧ ∀ i : Fin m, q i < bound i ∧ q i ∉ M := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨q₀, hq₀_inj, hq₀_prop⟩ := ih (fun i => bound i.castSucc)
      (fun i => hcard i.castSucc)
    let used : Finset ℕ := Finset.univ.image q₀
    have hused_le : used.card ≤ m := by
      calc used.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := by rw [Finset.card_univ, Fintype.card_fin]
    have hlast_card : used.card < ((Finset.range (bound (Fin.last m))) \ M).card :=
      lt_of_le_of_lt hused_le (hcard (Fin.last m))
    obtain ⟨y, hy_in, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlast_card
    have hy_lt : y < bound (Fin.last m) := Finset.mem_range.1 (Finset.mem_sdiff.1 hy_in).1
    have hy_notM : y ∉ M := (Finset.mem_sdiff.1 hy_in).2
    let q : Fin (m + 1) → ℕ := Fin.snoc q₀ y
    refine ⟨q, ?_, ?_⟩
    · intro a b
      refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
      · intro _; rfl
      · intro hab
        simp only [q, Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd (Finset.mem_image.2 ⟨b', Finset.mem_univ _, hab.symm⟩) hy_not
      · intro hab
        simp only [q, Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd (Finset.mem_image.2 ⟨a', Finset.mem_univ _, hab⟩) hy_not
      · intro hab
        simp only [q, Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (hq₀_inj hab)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [q, Fin.snoc_last]
        exact ⟨hy_lt, hy_notM⟩
      · simp only [q, Fin.snoc_castSucc]
        exact hq₀_prop i'

/-- Shared load-summation contradiction powering Theorems 2, 3, and 4: if `FF(I) = 2k + 2` and
each of the `k + 1` optimal machines `i` has a distinct representative `rep i` with
`L*_i < L_q + p_{rep i}` for all `q < bound i`, where `|(range (bound i)) \ M_rep| > i`,
then `∑ L*_i < ∑ L_q = ∑ L*_i`, a contradiction. -/
private theorem contradiction_of_rep_bounds {n k : ℕ} {I : Instance n}
    (hff : ffCount I = 2 * k + 2)
    (τ : Fin n → Fin (k + 1)) (rep : Fin (k + 1) → Fin n)
    (hrep_opt : ∀ i, τ (rep i) = i)
    (bound : Fin (k + 1) → ℕ) (hbound_le : ∀ i, bound i ≤ 2 * k + 2)
    (hlb : ∀ (i : Fin (k + 1)) (q : ℕ), q < bound i →
      machineLoad I τ i < machineLoad I (ffSchedule I) q + I.p (rep i))
    (hcard : ∀ i : Fin (k + 1),
      i.val < ((Finset.range (bound i)) \
        Finset.univ.image (fun v : Fin (k + 1) => ffSchedule I (rep v))).card) :
    False := by
  let M : Finset ℕ := Finset.univ.image (fun v : Fin (k + 1) => ffSchedule I (rep v))
  have hM_sub : M ⊆ Finset.range (2 * k + 2) := by
    intro q hq
    rcases Finset.mem_image.1 hq with ⟨v, _, rfl⟩
    rw [Finset.mem_range, ← hff]
    exact ffSchedule_lt_ffCount I (rep v)
  have hrep_inj : Function.Injective rep := by
    intro a b hab
    have h1 := hrep_opt a
    have h2 := hrep_opt b
    rw [hab] at h1
    exact h1.symm.trans h2
  -- Step 1: `∑_i p_{rep i} ≤ ∑_{q ∈ M} L_q`
  have hsum_rep : ∑ i : Fin (k + 1), I.p (rep i) ≤
      ∑ q ∈ M, machineLoad I (ffSchedule I) q := by
    have hfib : ∑ i : Fin (k + 1), I.p (rep i) =
        ∑ q ∈ M, ∑ i ∈ Finset.univ.filter (fun v : Fin (k + 1) => ffSchedule I (rep v) = q),
          I.p (rep i) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : Fin (k + 1) => ffSchedule I (rep v))
        (fun v _ => Finset.mem_image_of_mem (fun w => ffSchedule I (rep w)) (Finset.mem_univ v))]
    rw [hfib]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [machineLoad_eq_sum]
    have himg := Finset.sum_image (f := I.p)
      (s := Finset.univ.filter (fun v : Fin (k + 1) => ffSchedule I (rep v) = q))
      (g := rep) (fun _ _ _ _ h => hrep_inj h)
    rw [← himg]
    refine Finset.sum_le_sum_of_subset ?_
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨v, hv, rfl⟩
    exact mem_machineJobs.2 (Finset.mem_filter.1 hv).2
  -- Step 2: greedily assign distinct `q i ∈ Finset.range (bound i) \ M`
  obtain ⟨q, hq_inj, hq_prop⟩ := exists_inj_avoiding bound M hcard
  have hq_sub : Finset.univ.image q ⊆ Finset.range (2 * k + 2) \ M := by
    intro m hm
    rcases Finset.mem_image.1 hm with ⟨i, _, rfl⟩
    exact Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (lt_of_lt_of_le (hq_prop i).1 (hbound_le i)),
      (hq_prop i).2⟩
  have hsum_q : ∑ i : Fin (k + 1), machineLoad I (ffSchedule I) (q i) ≤
      ∑ m ∈ Finset.range (2 * k + 2) \ M, machineLoad I (ffSchedule I) m := by
    rw [← Finset.sum_image (fun _ _ _ _ h => hq_inj h)]
    exact Finset.sum_le_sum_of_subset hq_sub
  -- Step 3: strict sum inequality `∑ L*_i < ∑ L_m`
  have hstrict : ∑ i : Fin (k + 1), machineLoad I τ i <
      ∑ i : Fin (k + 1), (machineLoad I (ffSchedule I) (q i) + I.p (rep i)) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hlb i (q i) (hq_prop i).1
  rw [Finset.sum_add_distrib] at hstrict
  have htotal_opt : ∑ i : Fin (k + 1), machineLoad I τ i = ∑ j : Fin n, I.p j :=
    sum_machineLoad_eq_total I τ
  have htotal_ff : ∑ m ∈ Finset.range (2 * k + 2), machineLoad I (ffSchedule I) m =
      ∑ j : Fin n, I.p j := by
    rw [← hff]
    exact sum_ffCount_machineLoad I
  have hsplit : ∑ m ∈ Finset.range (2 * k + 2) \ M, machineLoad I (ffSchedule I) m +
      ∑ m ∈ M, machineLoad I (ffSchedule I) m =
      ∑ m ∈ Finset.range (2 * k + 2), machineLoad I (ffSchedule I) m :=
    Finset.sum_sdiff hM_sub
  omega

/-- Permuting a surjective schedule so `lastJobOn` is strictly increasing. -/
private theorem exists_sorted_lastJob_schedule {n m : ℕ} (I : Instance n) (hm : opt I = m) :
    ∃ (τ : Fin n → Fin m) (_ : IsFeasibleSchedule I τ) (hsurj : Function.Surjective τ),
      StrictMono (lastJobOn τ hsurj) := by
  obtain ⟨τ₀, hfeas₀, hsurj₀⟩ := exists_optimal_surjective_schedule I
  let τ₁ : Fin n → Fin m := fun j => Fin.cast hm (τ₀ j)
  have hfeas₁ : IsFeasibleSchedule I τ₁ :=
    isFeasibleSchedule_comp_injective hfeas₀ (Fin.cast_injective hm)
  have hsurj₁ : Function.Surjective τ₁ := (finCongr hm).surjective.comp hsurj₀
  let key : Fin m → Fin n := lastJobOn τ₁ hsurj₁
  let σ : Equiv.Perm (Fin m) := Tuple.sort key
  let τ : Fin n → Fin m := σ.symm ∘ τ₁
  have hfeas : IsFeasibleSchedule I τ :=
    isFeasibleSchedule_comp_injective hfeas₁ σ.symm.injective
  have hsurj : Function.Surjective τ := σ.symm.surjective.comp hsurj₁
  have hlast_eq : ∀ i : Fin m, lastJobOn τ hsurj i = key (σ i) := by
    intro i
    apply le_antisymm
    · apply le_lastJobOn τ₁ hsurj₁ (σ i)
      have h := lastJobOn_mem τ hsurj i
      change σ.symm (τ₁ (lastJobOn τ hsurj i)) = i at h
      exact (Equiv.symm_apply_eq σ).1 h
    · apply le_lastJobOn τ hsurj i
      change σ.symm (τ₁ (key (σ i))) = i
      rw [lastJobOn_mem τ₁ hsurj₁ (σ i), Equiv.symm_apply_apply]
  refine ⟨τ, hfeas, hsurj, ?_⟩
  have hmono : Monotone (lastJobOn τ hsurj) := by
    intro a b hab
    rw [hlast_eq a, hlast_eq b]
    exact Tuple.monotone_sort key hab
  exact hmono.strictMono_of_injective (lastJobOn_injective τ hsurj)

/-! ### Section 3.2: Non-Increasing Slacks (Lemma 2, Claims 3–4, Theorem 2, Example 1) -/

/-- **Lemma 2** (`\label{lm:FF=NF}`, `main.tex:328-330`): if the fixed order has non-increasing
slacks (`Antitone I.slack`), then Next-Fit and First-Fit produce the exact same schedule. -/
theorem nfSchedule_eq_ffSchedule_of_antitone_slack {n : ℕ} {I : Instance n}
    (hslack : Antitone I.slack) :
    nfSchedule I = ffSchedule I := by
  refine eq_ffSchedule_of_spec I (nfSchedule I) (nfSchedule_fit I) fun j m hm => ?_
  -- Find the earliest job `j₀ ≤ j` placed on a machine `> m` by Next-Fit
  let S : Finset (Fin n) := Finset.univ.filter (fun x => m < nfSchedule I x)
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩⟩
  let j₀ : Fin n := S.min' hS
  have hj₀_gt : m < nfSchedule I j₀ := (Finset.mem_filter.1 (Finset.min'_mem S hS)).2
  have hj₀_le : j₀ ≤ j := Finset.min'_le S j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)
  have hj₀_pos : 0 < j₀.val := by
    by_contra h0
    have heq0 : j₀ = ⟨0, lt_of_le_of_lt (Nat.zero_le _) j₀.isLt⟩ :=
      Fin.ext (by change j₀.val = 0; omega)
    rw [heq0, nfSchedule_zero] at hj₀_gt
    exact Nat.not_lt_zero m hj₀_gt
  let r : ℕ := j₀.val - 1
  have hr_succ : r + 1 < n := by have := j₀.isLt; omega
  have hj₀_eq : j₀ = ⟨r + 1, hr_succ⟩ := Fin.ext (by change j₀.val = r + 1; omega)
  have hprev_le : nfSchedule I ⟨r, Nat.lt_of_succ_lt hr_succ⟩ ≤ m := by
    by_contra hgt
    have hmem : (⟨r, Nat.lt_of_succ_lt hr_succ⟩ : Fin n) ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_of_not_ge hgt⟩
    have hle := Finset.min'_le S _ hmem
    change j₀.val ≤ r at hle
    omega
  have hstep := nfSchedule_succ I hr_succ
  rw [← hj₀_eq] at hstep
  have hprev_eq : nfSchedule I ⟨r, Nat.lt_of_succ_lt hr_succ⟩ = m := by
    split_ifs at hstep <;> omega
  have hrej : I.d j₀ < prefixLoad I (nfSchedule I) j₀ m + I.p j₀ := by
    by_contra hfit
    have hfit' : prefixLoad I (nfSchedule I) j₀ (nfSchedule I ⟨r, Nat.lt_of_succ_lt hr_succ⟩) +
        I.p j₀ ≤ I.d j₀ := by
      rw [hprev_eq]
      exact Nat.le_of_not_lt hfit
    simp only [hfit', ↓reduceIte] at hstep
    omega
  have hslack_le : I.slack j ≤ I.slack j₀ := hslack hj₀_le
  have hpl_le : prefixLoad I (nfSchedule I) j₀ m ≤ prefixLoad I (nfSchedule I) j m :=
    prefixLoad_mono I (nfSchedule I) hj₀_le m
  have h1 := I.slack_add_p j₀
  have h2 := I.slack_add_p j
  omega

/-- Corollary of Lemma 2: for non-increasing slacks, `NF(I) = FF(I)`. -/
theorem nfCount_eq_ffCount_of_antitone_slack {n : ℕ} {I : Instance n}
    (hslack : Antitone I.slack) :
    nfCount I = ffCount I := by
  rw [nfCount_eq_openMachineCount, ffCount_eq_openMachineCount,
    nfSchedule_eq_ffSchedule_of_antitone_slack hslack]

/-- **Claim 3** (`\label{lm:ub1}`, `main.tex:356-361`): in a minimal instance with
`OPT(I) = k + 1`, `FF(I) = 2k + 2`, last job `n - 1` alone on machine `2k + 1`, and optimal
machines sorted by `l*_0 < ⋯ < l*_k`, we have `L*_k < L_q + p_{l*_k}` for all
`q ∈ {0, ..., 2k}`. -/
theorem claim_ub1 {n k : ℕ} {I : Instance n} (hn : 0 < n)
    (hlast_ff : ∀ j : Fin n, ffSchedule I j = 2 * k + 1 ↔ j.val = n - 1)
    {τ : Fin n → Fin (k + 1)} (hfeas : IsFeasibleSchedule I τ) (hsurj : Function.Surjective τ)
    (hsorted : StrictMono (lastJobOn τ hsurj)) :
    lastJobOn τ hsurj (Fin.last k) = ⟨n - 1, by omega⟩ ∧
    ∀ q < 2 * k + 1,
      machineLoad I τ (Fin.last k) <
        machineLoad I (ffSchedule I) q + I.p (lastJobOn τ hsurj (Fin.last k)) := by
  let jlast : Fin n := ⟨n - 1, by omega⟩
  have hlk : lastJobOn τ hsurj (Fin.last k) = jlast := by
    have hle : lastJobOn τ hsurj (Fin.last k) ≤ jlast := by
      change (lastJobOn τ hsurj (Fin.last k)).val ≤ n - 1
      have := (lastJobOn τ hsurj (Fin.last k)).isLt
      omega
    have hge : jlast ≤ lastJobOn τ hsurj (Fin.last k) := by
      have h1 : jlast ≤ lastJobOn τ hsurj (τ jlast) := le_lastJobOn τ hsurj (τ jlast) rfl
      have h2 : lastJobOn τ hsurj (τ jlast) ≤ lastJobOn τ hsurj (Fin.last k) :=
        hsorted.monotone (Fin.le_last _)
      exact le_trans h1 h2
    exact le_antisymm hle hge
  refine ⟨hlk, fun q hq => ?_⟩
  have hopt_le : machineLoad I τ (Fin.last k) ≤ I.d jlast := by
    rw [← hlk]
    exact machineLoad_le_d_lastJobOn hfeas hsurj (Fin.last k)
  have hff_eq : ffSchedule I jlast = 2 * k + 1 := (hlast_ff jlast).2 rfl
  have hrej : I.d jlast < prefixLoad I (ffSchedule I) jlast q + I.p jlast :=
    ffSchedule_minimal I jlast (by omega)
  have hpl_le : prefixLoad I (ffSchedule I) jlast q ≤ machineLoad I (ffSchedule I) q :=
    prefixLoad_le_machineLoad I (ffSchedule I) jlast q
  rw [hlk]
  omega

/-- **Claim 4** (`\label{lm:ub2}`, `main.tex:369-375`): under non-increasing slacks and the
induction hypothesis for `OPT ≤ k`, in a minimal counterexample (`OPT = k + 1`, `FF = 2k + 2`),
every optimal machine `i < k` satisfies `ffSchedule I (l*_i) ≥ 2(i + 1)` and hence
`L*_i < L_q + p_{l*_i}` for all `q < 2(i + 1)`. -/
theorem claim_ub2 {n k : ℕ} {I : Instance n} (hslack : Antitone I.slack)
    (hff : ffCount I = 2 * k + 2)
    (hih : ∀ (m : ℕ), 0 < m → m ≤ k →
      ∀ (n' : ℕ) (I' : Instance n'), Antitone I'.slack → opt I' = m → ffCount I' < 2 * m)
    {τ : Fin n → Fin (k + 1)} (hfeas : IsFeasibleSchedule I τ) (hsurj : Function.Surjective τ)
    (hsorted : StrictMono (lastJobOn τ hsurj))
    {i : Fin (k + 1)} (hi : i.val < k) :
    2 * (i.val + 1) ≤ ffSchedule I (lastJobOn τ hsurj i) ∧
    ∀ q < 2 * (i.val + 1),
      machineLoad I τ i < machineLoad I (ffSchedule I) q + I.p (lastJobOn τ hsurj i) := by
  have hge : 2 * (i.val + 1) ≤ ffSchedule I (lastJobOn τ hsurj i) := by
    by_contra hlt
    set r : ℕ := ffSchedule I (lastJobOn τ hsurj i)
    have hr_lt : r < 2 * (i.val + 1) := Nat.lt_of_not_ge hlt
    let S : Finset (Fin n) := Finset.univ.filter (fun j => r + 1 ≤ ffSchedule I j)
    let e : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
    have hsub_slack : Antitone (I.sub e).slack := Instance.antitone_slack_sub hslack e
    have hff_sub : ffCount (I.sub e) = 2 * k + 2 - (r + 1) := by
      have h := ffCount_tailMachines I (q := r + 1) (by omega)
      dsimp only at h
      rw [h, hff]
    -- Every job in `S` has `ffSchedule ≥ r + 1 > r = ffSchedule (l*_i)`, so by Lemma 2
    -- (`ffSchedule = nfSchedule` is monotone), `l*_i < j` and hence `i < τ j`
    have hmaps : ∀ j : Fin S.card, τ (e j) ∈ Finset.univ.filter (fun v : Fin (k + 1) => i < v) := by
      intro j
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have hmemS : r + 1 ≤ ffSchedule I (e j) :=
        (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem S rfl j)).2
      have hmono_ff : Monotone (ffSchedule I) := by
        rw [← nfSchedule_eq_ffSchedule_of_antitone_slack hslack]
        exact nfSchedule_monotone I
      have hgt_job : lastJobOn τ hsurj i < e j := by
        by_contra hle
        have := hmono_ff (le_of_not_gt hle)
        omega
      by_contra hle_i
      have hle_last : e j ≤ lastJobOn τ hsurj (τ (e j)) := le_lastJobOn τ hsurj _ rfl
      have hle_li : lastJobOn τ hsurj (τ (e j)) ≤ lastJobOn τ hsurj i :=
        hsorted.monotone (le_of_not_gt hle_i)
      exact not_lt_of_ge (le_trans hle_last hle_li) hgt_job
    have hcard_upper : (Finset.univ.filter (fun v : Fin (k + 1) => i < v)).card = k - i.val := by
      let f : Fin (k - i.val) ↪ Fin (k + 1) :=
        ⟨fun t => ⟨i.val + 1 + t.val, by omega⟩, fun a b h => Fin.ext (by
          have hval : i.val + 1 + a.val = i.val + 1 + b.val := congrArg Fin.val h
          omega)⟩
      have heq : Finset.univ.filter (fun v : Fin (k + 1) => i < v) = Finset.univ.map f := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
        constructor
        · intro hv
          have hv' : i.val < v.val := hv
          exact ⟨⟨v.val - (i.val + 1), by omega⟩, Fin.ext (by
            change i.val + 1 + (v.val - (i.val + 1)) = v.val; omega)⟩
        · rintro ⟨t, rfl⟩
          change i.val < i.val + 1 + t.val
          omega
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hopt_le : opt (I.sub e) ≤ k - i.val := by
      rw [← hcard_upper]
      exact opt_sub_le_card_of_maps_to hfeas e hmaps
    have hS_pos : 0 < S.card := by
      obtain ⟨j, hj⟩ := exists_ffSchedule_eq I (show 2 * k + 1 < ffCount I by omega)
      exact Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩
    have hopt_pos : 0 < opt (I.sub e) := opt_pos hS_pos (I.sub e)
    have hcontra := hih (opt (I.sub e)) hopt_pos (by omega) S.card (I.sub e) hsub_slack rfl
    omega
  refine ⟨hge, fun q hq => ?_⟩
  have hopt_le : machineLoad I τ i ≤ I.d (lastJobOn τ hsurj i) :=
    machineLoad_le_d_lastJobOn hfeas hsurj i
  have hrej : I.d (lastJobOn τ hsurj i) <
      prefixLoad I (ffSchedule I) (lastJobOn τ hsurj i) q + I.p (lastJobOn τ hsurj i) :=
    ffSchedule_minimal I (lastJobOn τ hsurj i) (lt_of_lt_of_le hq hge)
  have hpl_le : prefixLoad I (ffSchedule I) (lastJobOn τ hsurj i) q ≤
      machineLoad I (ffSchedule I) q :=
    prefixLoad_le_machineLoad I (ffSchedule I) (lastJobOn τ hsurj i) q
  omega

private theorem card_fin_filter_lt {m r : ℕ} (hr : r ≤ m) :
    (Finset.univ.filter (fun v : Fin m => v.val < r)).card = r := by
  let f : Fin r ↪ Fin m :=
    ⟨fun t => ⟨t.val, lt_of_lt_of_le t.isLt hr⟩,
      fun _ _ h => Fin.ext (by simpa using h)⟩
  have hf : Finset.univ.filter (fun v : Fin m => v.val < r) = Finset.univ.map f := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
    exact ⟨fun h => ⟨⟨v.val, h⟩, Fin.ext rfl⟩, fun ⟨t, ht⟩ => ht ▸ t.isLt⟩
  rw [hf, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem ffCount_lt_two_mul_opt_of_hereditary
    (P : ∀ {n : ℕ}, Instance n → Prop)
    (hP_take : ∀ {n len : ℕ} {I : Instance n} (hlen : len ≤ n), P I → P (I.take len hlen))
    (hstep : ∀ (k : ℕ)
      (_ih : ∀ (m : ℕ), 0 < m → m ≤ k + 1 → ∀ (n' : ℕ) (I' : Instance n'),
        P I' → opt I' = m → ffCount I' < 2 * m)
      (len : ℕ) (I₀ : Instance len),
      0 < len → P I₀ → opt I₀ = k + 2 → ffCount I₀ = 2 * (k + 1) + 2 →
      (∀ j : Fin len, ffSchedule I₀ j = 2 * (k + 1) + 1 ↔ j.val = len - 1) → False)
    {n : ℕ} {I : Instance n} (hP : P I) (hn : 0 < n) :
    ffCount I < 2 * opt I := by
  have hmain : ∀ m : ℕ, 0 < m → ∀ (n' : ℕ) (I' : Instance n'),
      P I' → opt I' = m → ffCount I' < 2 * m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm n' I' hP' hopt'
      rcases m with _ | m
      · exact absurd hm (lt_irrefl 0)
      rcases m with _ | k
      · rw [ffCount_eq_one_of_opt_eq_one hopt']; decide
      · by_contra hge
        have hle_ff : 2 * (k + 1) + 2 ≤ ffCount I' := by omega
        obtain ⟨len, hlen, hlen_pos, hff_pre, hlast_ff⟩ :=
          exists_minimal_prefix_ffCount I' (t := 2 * (k + 1) + 2) (by omega) hle_ff
        set I₀ := I'.take len hlen
        have hP₀ : P I₀ := hP_take hlen hP'
        have hopt₀_le : opt I₀ ≤ k + 2 := by
          rw [← hopt']
          exact opt_take_le I' hlen
        have hopt₀_pos : 0 < opt I₀ := opt_pos hlen_pos I₀
        have hopt₀_eq : opt I₀ = k + 2 := by
          by_contra hne
          have hlt : opt I₀ < k + 2 := lt_of_le_of_ne hopt₀_le hne
          have hcontra := ih (opt I₀) hlt hopt₀_pos len I₀ hP₀ rfl
          omega
        exact hstep k (fun m' hm' hle' => ih m' (by omega) hm')
          len I₀ hlen_pos hP₀ hopt₀_eq hff_pre hlast_ff
  exact hmain (opt I) (opt_pos hn I) n I hP rfl

private theorem card_sdiff_range_bound {k : ℕ} (g : Fin (k + 2) → ℕ)
    (hge : ∀ v : Fin (k + 2), v.val < k + 1 → 2 * (v.val + 1) ≤ g v)
    (hlast : g (Fin.last (k + 1)) = 2 * (k + 1) + 1) (i : Fin (k + 2)) :
    i.val + 1 ≤
      (Finset.range (if i.val < k + 1 then 2 * (i.val + 1) else 2 * (k + 1) + 1) \
        Finset.univ.image g).card := by
  set bound : ℕ := if i.val < k + 1 then 2 * (i.val + 1) else 2 * (k + 1) + 1
  set M := Finset.univ.image g
  have hinter_sub : Finset.range bound ∩ M ⊆
      (Finset.univ.filter (fun v : Fin (k + 2) => v.val < i.val)).image g := by
    intro q hq
    rcases Finset.mem_inter.1 hq with ⟨hq_r, hq_M⟩
    rw [Finset.mem_range] at hq_r
    rcases Finset.mem_image.1 hq_M with ⟨v, _, rfl⟩
    refine Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    by_contra hge_v
    have hv_ge : i.val ≤ v.val := Nat.le_of_not_lt hge_v
    by_cases hi : i.val < k + 1
    · simp only [bound, hi, ↓reduceIte] at hq_r
      by_cases hv : v.val < k + 1
      · have := hge v hv
        omega
      · have hv_last : v = Fin.last (k + 1) :=
          Fin.ext (by change v.val = k + 1; have := v.isLt; omega)
        rw [hv_last, hlast] at hq_r
        omega
    · simp only [bound, hi, ↓reduceIte] at hq_r
      have hv_last : v = Fin.last (k + 1) :=
        Fin.ext (by change v.val = k + 1; have := v.isLt; omega)
      rw [hv_last, hlast] at hq_r
      omega
  have hcard_inter : (Finset.range bound ∩ M).card ≤ i.val := by
    calc (Finset.range bound ∩ M).card
        ≤ ((Finset.univ.filter (fun v : Fin (k + 2) => v.val < i.val)).image g).card :=
          Finset.card_le_card hinter_sub
      _ ≤ (Finset.univ.filter (fun v : Fin (k + 2) => v.val < i.val)).card :=
          Finset.card_image_le
      _ = i.val := card_fin_filter_lt (le_of_lt i.isLt)
  have hsdiff := Finset.card_sdiff_add_card_inter (Finset.range bound) M
  rw [Finset.card_range] at hsdiff
  have hbi : 2 * i.val + 1 ≤ bound := by
    dsimp only [bound]
    have := i.isLt
    split_ifs <;> omega
  omega

/-- **Theorem 2 (Strict Bound)** (`\label{th:NF=2}`, `main.tex:340-342`): for any nonempty
instance with non-increasing slacks, `FF(I) < 2 * OPT(I)`. -/
theorem ffCount_lt_two_mul_opt_of_antitone_slack {n : ℕ} {I : Instance n}
    (hslack : Antitone I.slack) (hn : 0 < n) :
    ffCount I < 2 * opt I := by
  refine ffCount_lt_two_mul_opt_of_hereditary (fun I' => Antitone I'.slack)
    (fun hlen h => Instance.antitone_slack_take h hlen) ?_ hslack hn
  intro k ih len I₀ hlen_pos hslack₀ hopt₀_eq hff_pre hlast_ff
  obtain ⟨τ, hfeas, hsurj, hsorted⟩ := exists_sorted_lastJob_schedule I₀ hopt₀_eq
  have hub1 := claim_ub1 hlen_pos hlast_ff hfeas hsurj hsorted
  have hub2 : ∀ (i : Fin (k + 2)) (hi : i.val < k + 1),
      2 * (i.val + 1) ≤ ffSchedule I₀ (lastJobOn τ hsurj i) ∧
      ∀ q < 2 * (i.val + 1),
        machineLoad I₀ τ i < machineLoad I₀ (ffSchedule I₀) q + I₀.p (lastJobOn τ hsurj i) :=
    fun i hi => claim_ub2 hslack₀ hff_pre ih hfeas hsurj hsorted hi
  let bound : Fin (k + 2) → ℕ := fun i =>
    if i.val < k + 1 then 2 * (i.val + 1) else 2 * (k + 1) + 1
  refine contradiction_of_rep_bounds (k := k + 1) hff_pre τ (lastJobOn τ hsurj)
    (lastJobOn_mem τ hsurj) bound (fun i => by dsimp [bound]; split_ifs <;> omega) ?_ ?_
  · intro i q hq
    dsimp only [bound] at hq
    by_cases hi : i.val < k + 1
    · simp only [hi, ↓reduceIte] at hq
      exact (hub2 i hi).2 q hq
    · simp only [hi, ↓reduceIte] at hq
      have hi_last : i = Fin.last (k + 1) :=
        Fin.ext (by change i.val = k + 1; have := i.isLt; omega)
      rw [hi_last]
      exact hub1.2 q hq
  · intro i
    exact card_sdiff_range_bound (fun v => ffSchedule I₀ (lastJobOn τ hsurj v))
      (fun v hv => (hub2 v hv).1)
      (by rw [hub1.1]; exact (hlast_ff ⟨len - 1, by omega⟩).2 rfl) i

/-- **Theorem 2 (2-Approximation)** (`\label{th:NF=2}`, `main.tex:340-342`): First-Fit (and
equivalently Next-Fit) is a `2`-approximation algorithm for non-increasing slacks (`FF(I) ≤
2 * OPT(I)` for all `n`). -/
theorem ffCount_le_two_mul_opt_of_antitone_slack {n : ℕ} {I : Instance n}
    (hslack : Antitone I.slack) :
    ffCount I ≤ 2 * opt I := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(ffCount_eq_zero_iff I).2 rfl]
    exact Nat.zero_le _
  · exact le_of_lt (ffCount_lt_two_mul_opt_of_antitone_slack hslack hn)

/-- Next-Fit is also a `2`-approximation for non-increasing slacks (by Lemma 2 and Theorem 2). -/
theorem nfCount_le_two_mul_opt_of_antitone_slack {n : ℕ} {I : Instance n}
    (hslack : Antitone I.slack) :
    nfCount I ≤ 2 * opt I := by
  rw [nfCount_eq_ffCount_of_antitone_slack hslack]
  exact ffCount_le_two_mul_opt_of_antitone_slack hslack

/-! ### Example 1 and Tightness Remark -/

/-- **Example 1** (`\label{ex1}`, `main.tex:401-405`): instance on `n = 3k + 1` jobs (`k ≥ 1`)
ordered `a_1 < b_1 < a_2 < b_2 < ⋯ < a_k < b_k < c_1 < ⋯ < c_{k+1}` with `(p_{a_i}, d_{a_i}) =
(k, 2k)`, `(p_{b_i}, d_{b_i}) = (1, k + 1)`, and `(p_{c_i}, d_{c_i}) = (k + 1, 2k + 1)`. -/
def example1 (k : ℕ) (hk : 0 < k) : Instance (3 * k + 1) where
  p j := if j.val < 2 * k then (if j.val % 2 = 0 then k else 1) else k + 1
  d j := if j.val < 2 * k then (if j.val % 2 = 0 then 2 * k else k + 1) else 2 * k + 1
  p_pos j := by split_ifs <;> omega
  p_le_d j := by split_ifs <;> omega

/-- Every job in Example 1 has constant slack `k` (Remark, `main.tex:626-628`). -/
theorem example1_slack (k : ℕ) (hk : 0 < k) (j : Fin (3 * k + 1)) :
    (example1 k hk).slack j = k := by
  rw [Instance.slack_eq_sub]
  change (if j.val < 2 * k then (if j.val % 2 = 0 then 2 * k else k + 1) else 2 * k + 1) -
    (if j.val < 2 * k then (if j.val % 2 = 0 then k else 1) else k + 1) = k
  split_ifs <;> omega

/-- Example 1 satisfies non-increasing slacks (`Antitone`). -/
theorem example1_antitone_slack (k : ℕ) (hk : 0 < k) : Antitone (example1 k hk).slack :=
  fun a b _ => by rw [example1_slack, example1_slack]

/-- Example 1 satisfies non-decreasing slacks (`Monotone`; Remark at `main.tex:626-628`). -/
theorem example1_monotone_slack (k : ℕ) (hk : 0 < k) : Monotone (example1 k hk).slack :=
  fun a b _ => by rw [example1_slack, example1_slack]

/-- Explicit First-Fit schedule on Example 1: `a_i` and `b_i` share machine `i` (`0 ≤ i < k`),
and each `c_r` occupies its own machine `k + r` (`0 ≤ r ≤ k`). -/
theorem ffSchedule_example1 (k : ℕ) (hk : 0 < k) (j : Fin (3 * k + 1)) :
    ffSchedule (example1 k hk) j =
      if j.val < 2 * k then j.val / 2 else j.val - k := by
  let τ : Fin (3 * k + 1) → ℕ := fun x =>
    if x.val < 2 * k then x.val / 2 else x.val - k
  have hpl_val : ∀ (x : Fin (3 * k + 1)) (m : ℕ),
      prefixLoad (example1 k hk) τ x m =
        if m < τ x then k + 1
        else if m = τ x ∧ x.val < 2 * k ∧ x.val % 2 = 1 then k
        else 0 := by
    intro x m
    rw [prefixLoad_eq_sum]
    by_cases hlt : m < τ x
    · simp only [hlt, ↓reduceIte]
      by_cases hm_k : m < k
      · -- Machine `m < k` holds both `2m` (`p = k`) and `2m + 1` (`p = 1`) before `x`
        have h2m : 2 * m < 3 * k + 1 := by omega
        have h2m1 : 2 * m + 1 < 3 * k + 1 := by omega
        have hx_gt : 2 * m + 1 < x.val := by
          dsimp only [τ] at hlt
          split_ifs at hlt <;> omega
        have hfilt : Finset.univ.filter (fun r : Fin (3 * k + 1) => r < x ∧ τ r = m) =
            {⟨2 * m, h2m⟩, ⟨2 * m + 1, h2m1⟩} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          constructor
          · rintro ⟨_, hτr⟩
            dsimp only [τ] at hτr
            split_ifs at hτr <;> omega
          · rintro (hr | hr)
            · refine ⟨show r.val < x.val by omega, ?_⟩
              dsimp only [τ]
              rw [hr]; split_ifs <;> omega
            · refine ⟨show r.val < x.val by omega, ?_⟩
              dsimp only [τ]
              rw [hr]; split_ifs <;> omega
        rw [hfilt, Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        change (if 2 * m < 2 * k then (if 2 * m % 2 = 0 then k else 1) else k + 1) +
          (if 2 * m + 1 < 2 * k then (if (2 * m + 1) % 2 = 0 then k else 1) else k + 1) = k + 1
        have h1 : 2 * m < 2 * k := by omega
        have h2 : 2 * m % 2 = 0 := by omega
        have h3 : 2 * m + 1 < 2 * k := by omega
        have h4 : (2 * m + 1) % 2 ≠ 0 := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]
      · -- Machine `m ≥ k` holds the single job `m + k` (`p = k + 1`) before `x`
        have hmk : m + k < 3 * k + 1 := by
          dsimp only [τ] at hlt
          have := x.isLt
          split_ifs at hlt <;> omega
        have hx_gt : m + k < x.val := by
          dsimp only [τ] at hlt
          split_ifs at hlt <;> omega
        have hfilt : Finset.univ.filter (fun r : Fin (3 * k + 1) => r < x ∧ τ r = m) =
            {⟨m + k, hmk⟩} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          constructor
          · rintro ⟨_, hτr⟩
            dsimp only [τ] at hτr
            split_ifs at hτr <;> omega
          · intro hr
            refine ⟨show r.val < x.val by omega, ?_⟩
            dsimp only [τ]
            rw [hr]; split_ifs <;> omega
        rw [hfilt, Finset.sum_singleton]
        change (if m + k < 2 * k then (if (m + k) % 2 = 0 then k else 1) else k + 1) = k + 1
        have h1 : ¬ m + k < 2 * k := by omega
        simp only [h1, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
      by_cases hmid : m = τ x ∧ x.val < 2 * k ∧ x.val % 2 = 1
      · have hrhs : (if m = τ x ∧ x.val < 2 * k ∧ x.val % 2 = 1 then k else 0) = k := by
          simp only [hmid, and_self, ↓reduceIte]
        rw [hrhs]
        have hx1 : x.val - 1 < 3 * k + 1 := by omega
        have hfilt : Finset.univ.filter (fun r : Fin (3 * k + 1) => r < x ∧ τ r = m) =
            {⟨x.val - 1, hx1⟩} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          constructor
          · rintro ⟨hr_lt, hτr⟩
            change r.val < x.val at hr_lt
            dsimp only [τ] at hτr hmid
            split_ifs at hτr hmid <;> omega
          · intro hr
            refine ⟨show r.val < x.val by omega, ?_⟩
            dsimp only [τ] at hmid ⊢
            rw [hr]; split_ifs at hmid ⊢ <;> omega
        rw [hfilt, Finset.sum_singleton]
        change (if x.val - 1 < 2 * k then (if (x.val - 1) % 2 = 0 then k else 1) else k + 1) = k
        have h1 : x.val - 1 < 2 * k := by omega
        have h2 : (x.val - 1) % 2 = 0 := by omega
        simp only [h1, h2, ↓reduceIte]
      · simp only [hmid, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rcases hr with ⟨hr_lt, hτr⟩
        change r.val < x.val at hr_lt
        exfalso
        dsimp only [τ] at hlt hmid hτr
        split_ifs at hlt hmid hτr <;> omega
  have heq : τ = ffSchedule (example1 k hk) := by
    refine eq_ffSchedule_of_spec (example1 k hk) τ (fun x => ?_) (fun x m hm => ?_)
    · rw [hpl_val x (τ x)]
      simp only [lt_irrefl, true_and, ↓reduceIte]
      change (if x.val < 2 * k ∧ x.val % 2 = 1 then k else 0) +
        (if x.val < 2 * k then (if x.val % 2 = 0 then k else 1) else k + 1) ≤
        if x.val < 2 * k then (if x.val % 2 = 0 then 2 * k else k + 1) else 2 * k + 1
      split_ifs <;> omega
    · rw [hpl_val x m]
      simp only [hm, ↓reduceIte]
      change (if x.val < 2 * k then (if x.val % 2 = 0 then 2 * k else k + 1) else 2 * k + 1) <
        k + 1 + (if x.val < 2 * k then (if x.val % 2 = 0 then k else 1) else k + 1)
      split_ifs <;> omega
  exact (congrFun heq j).symm

/-- First-Fit opens exactly `2k + 1` machines on Example 1 (`k ≥ 1`). -/
theorem ffCount_example1 (k : ℕ) (hk : 0 < k) : ffCount (example1 k hk) = 2 * k + 1 := by
  rw [ffCount_eq_openMachineCount, openMachineCount_eq_card, openMachines_eq_image]
  have himg : Finset.univ.image (ffSchedule (example1 k hk)) = Finset.range (2 * k + 1) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, ffSchedule_example1]
    constructor
    · rintro ⟨j, rfl⟩
      have := j.isLt
      split_ifs <;> omega
    · intro hm
      by_cases hmk : m < k
      · refine ⟨⟨2 * m, by omega⟩, ?_⟩
        dsimp only
        have h1 : 2 * m < 2 * k := by omega
        simp only [h1, ↓reduceIte]
        omega
      · refine ⟨⟨m + k, by omega⟩, ?_⟩
        dsimp only
        have h1 : ¬ m + k < 2 * k := by omega
        simp only [h1, ↓reduceIte]
        omega
  rw [himg, Finset.card_range]

/-- The optimal schedule for Example 1 (`k ≥ 1`) uses exactly `k + 1` machines. -/
theorem opt_example1 (k : ℕ) (hk : 0 < k) : opt (example1 k hk) = k + 1 := by
  -- Upper bound: `b_0..b_{k-1}, c_0 ↦ 0`; `a_i, c_{i+1} ↦ i + 1`
  let τ : Fin (3 * k + 1) → Fin (k + 1) := fun j =>
    if h1 : j.val < 2 * k then
      if j.val % 2 = 0 then ⟨j.val / 2 + 1, by omega⟩ else ⟨0, by omega⟩
    else if h2 : j.val = 2 * k then ⟨0, by omega⟩
    else ⟨j.val - 2 * k, by have := j.isLt; omega⟩
  have hfeas : IsFeasibleSchedule (example1 k hk) τ := by
    rw [isFeasibleSchedule_iff]
    intro j
    rw [completionTime_eq_sum]
    by_cases hj1 : j.val < 2 * k
    · by_cases hpar : j.val % 2 = 0
      · -- Job `a_i` (`j = 2i`): sole job `≤ j` on machine `i + 1`
        have hτj : τ j = ⟨j.val / 2 + 1, by omega⟩ := by
          simp only [τ, hj1, hpar, ↓reduceDIte, ↓reduceIte]
        have hfilt : Finset.univ.filter (fun r : Fin (3 * k + 1) => r ≤ j ∧ τ r = τ j) = {j} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hτj]
          constructor
          · rintro ⟨hr_le, hr_eq⟩
            change r.val ≤ j.val at hr_le
            dsimp only [τ] at hr_eq
            split_ifs at hr_eq
            · have := congrArg Fin.val hr_eq; dsimp at this; exact Fin.ext (by omega)
            · have := congrArg Fin.val hr_eq; dsimp at this; omega
            · omega
            · omega
          · rintro rfl
            exact ⟨le_rfl, hτj⟩
        rw [hfilt, Finset.sum_singleton]
        exact (example1 k hk).p_le_d j
      · -- Job `b_i` (`j = 2i + 1`): on machine `0`, preceded only by `b_0, ..., b_i` (all `p = 1`)
        have hτj : τ j = ⟨0, by omega⟩ := by simp only [τ, hj1, hpar, ↓reduceDIte, ↓reduceIte]
        have hsub : Finset.univ.filter (fun r : Fin (3 * k + 1) => r ≤ j ∧ τ r = τ j) ⊆
            (Finset.range k).image
              (fun t => if h : 2 * t + 1 < 3 * k + 1 then ⟨2 * t + 1, h⟩ else j) := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hτj] at hr
          rcases hr with ⟨hr_le, hr_eq⟩
          change r.val ≤ j.val at hr_le
          have hr_odd : r.val % 2 = 1 := by
            dsimp only [τ] at hr_eq
            split_ifs at hr_eq
            · have := congrArg Fin.val hr_eq; dsimp at this; omega
            · omega
            · omega
            · omega
          refine Finset.mem_image.2 ⟨r.val / 2, Finset.mem_range.2 (by omega), ?_⟩
          have hlt : 2 * (r.val / 2) + 1 < 3 * k + 1 := by omega
          simp only [hlt, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        have hle_sum : ∑ r ∈ Finset.univ.filter (fun r => r ≤ j ∧ τ r = τ j), (example1 k hk).p r ≤
            ∑ r ∈ Finset.univ.filter (fun r => r ≤ j ∧ τ r = τ j), (1 : ℕ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hτj] at hr
          rcases hr with ⟨hr_le, hr_eq⟩
          change r.val ≤ j.val at hr_le
          have hr1 : r.val < 2 * k := by omega
          have hr2 : r.val % 2 ≠ 0 := by
            dsimp only [τ] at hr_eq
            split_ifs at hr_eq
            · have := congrArg Fin.val hr_eq; dsimp at this; omega
            · assumption
          change (if r.val < 2 * k then (if r.val % 2 = 0 then k else 1) else k + 1) ≤ 1
          simp only [hr1, hr2, ↓reduceIte, le_refl]
        have hcard_le : (Finset.univ.filter (fun r => r ≤ j ∧ τ r = τ j)).card ≤ k := by
          calc (Finset.univ.filter (fun r => r ≤ j ∧ τ r = τ j)).card
              ≤ ((Finset.range k).image _).card := Finset.card_le_card hsub
            _ ≤ (Finset.range k).card := Finset.card_image_le
            _ = k := Finset.card_range k
        have hd : (example1 k hk).d j = k + 1 := by
          change (if j.val < 2 * k then (if j.val % 2 = 0 then 2 * k else k + 1)
            else 2 * k + 1) = k + 1
          simp only [hj1, hpar, ↓reduceIte]
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle_sum
        omega
    · by_cases hj2 : j.val = 2 * k
      · -- Job `c_0` (`j = 2k`): on machine `0` after `b_0, ..., b_{k-1}`
        have hτj : τ j = ⟨0, by omega⟩ := by
          dsimp only [τ]
          rw [dite_eq_right_of_eq_false (eq_false hj1), dite_eq_left_of_eq_true (eq_true hj2)]
        have hsplit : Finset.univ.filter (fun r : Fin (3 * k + 1) => r ≤ j ∧ τ r = τ j) =
            insert j (Finset.univ.filter (fun r : Fin (3 * k + 1) => r < j ∧ τ r = τ j)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun ⟨hle, heq⟩ => (eq_or_lt_of_le hle).imp id fun hlt => ⟨hlt, heq⟩,
            fun h => h.elim (fun hr => hr ▸ ⟨le_rfl, rfl⟩) fun ⟨hlt, heq⟩ => ⟨le_of_lt hlt, heq⟩⟩
        rw [hsplit, Finset.sum_insert (by simp)]
        have hsub : Finset.univ.filter (fun r : Fin (3 * k + 1) => r < j ∧ τ r = τ j) ⊆
            (Finset.range k).image
              (fun t => if h : 2 * t + 1 < 3 * k + 1 then ⟨2 * t + 1, h⟩ else j) := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hτj] at hr
          rcases hr with ⟨hr_lt, hr_eq⟩
          change r.val < j.val at hr_lt
          have hr_odd : r.val % 2 = 1 := by
            dsimp only [τ] at hr_eq
            split_ifs at hr_eq
            · have := congrArg Fin.val hr_eq; dsimp at this; omega
            · omega
            · omega
            · omega
          refine Finset.mem_image.2 ⟨r.val / 2, Finset.mem_range.2 (by omega), ?_⟩
          have hlt : 2 * (r.val / 2) + 1 < 3 * k + 1 := by omega
          simp only [hlt, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        have hle_sum : ∑ r ∈ Finset.univ.filter (fun r => r < j ∧ τ r = τ j), (example1 k hk).p r ≤
            ∑ r ∈ Finset.univ.filter (fun r => r < j ∧ τ r = τ j), (1 : ℕ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hτj] at hr
          rcases hr with ⟨hr_lt, hr_eq⟩
          change r.val < j.val at hr_lt
          have hr1 : r.val < 2 * k := by omega
          have hr2 : r.val % 2 ≠ 0 := by
            dsimp only [τ] at hr_eq
            split_ifs at hr_eq
            · have := congrArg Fin.val hr_eq; dsimp at this; omega
            · assumption
          change (if r.val < 2 * k then (if r.val % 2 = 0 then k else 1) else k + 1) ≤ 1
          simp only [hr1, hr2, ↓reduceIte, le_refl]
        have hcard_le : (Finset.univ.filter (fun r => r < j ∧ τ r = τ j)).card ≤ k := by
          calc (Finset.univ.filter (fun r => r < j ∧ τ r = τ j)).card
              ≤ ((Finset.range k).image _).card := Finset.card_le_card hsub
            _ ≤ (Finset.range k).card := Finset.card_image_le
            _ = k := Finset.card_range k
        have hpj : (example1 k hk).p j = k + 1 := by
          change (if j.val < 2 * k then _ else k + 1) = k + 1
          simp only [hj1, ↓reduceIte]
        have hdj : (example1 k hk).d j = 2 * k + 1 := by
          change (if j.val < 2 * k then _ else 2 * k + 1) = 2 * k + 1
          simp only [hj1, ↓reduceIte]
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle_sum
        omega
      · -- Job `c_{i+1}` (`j > 2k`): shares machine `j - 2k` with only `a_{j - 2k - 1}`
        have hτj : τ j = ⟨j.val - 2 * k, by have := j.isLt; omega⟩ := by
          simp only [τ, hj1, hj2, ↓reduceDIte]
        let a_idx : Fin (3 * k + 1) := ⟨2 * (j.val - 2 * k - 1), by have := j.isLt; omega⟩
        have hfilt : Finset.univ.filter (fun r : Fin (3 * k + 1) => r ≤ j ∧ τ r = τ j) =
            {a_idx, j} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hτj]
          constructor
          · rintro ⟨hr_le, hr_eq⟩
            change r.val ≤ j.val at hr_le
            dsimp only [τ] at hr_eq
            split_ifs at hr_eq
            · have := congrArg Fin.val hr_eq; dsimp at this
              exact Or.inl (Fin.ext (by dsimp [a_idx]; omega))
            · have := congrArg Fin.val hr_eq; dsimp at this; omega
            · have := congrArg Fin.val hr_eq; dsimp at this; omega
            · have := congrArg Fin.val hr_eq; dsimp at this
              exact Or.inr (Fin.ext (by omega))
          · rintro (rfl | rfl)
            · refine ⟨show a_idx.val ≤ j.val by dsimp [a_idx]; omega, ?_⟩
              dsimp only [τ, a_idx]
              have h1 : 2 * (j.val - 2 * k - 1) < 2 * k := by have := j.isLt; omega
              have h2 : 2 * (j.val - 2 * k - 1) % 2 = 0 := by omega
              simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
              exact Fin.ext (by dsimp; omega)
            · exact ⟨le_rfl, hτj⟩
        rw [hfilt, Finset.sum_pair (by
          intro h; have := congrArg Fin.val h; dsimp [a_idx] at this; have := j.isLt; omega)]
        have ha1 : a_idx.val < 2 * k := by dsimp [a_idx]; have := j.isLt; omega
        have ha2 : a_idx.val % 2 = 0 := by dsimp [a_idx]; omega
        change (if a_idx.val < 2 * k then (if a_idx.val % 2 = 0 then k else 1) else k + 1) +
          (if j.val < 2 * k then (if j.val % 2 = 0 then k else 1) else k + 1) ≤
          if j.val < 2 * k then (if j.val % 2 = 0 then 2 * k else k + 1) else 2 * k + 1
        simp only [ha1, ha2, hj1, ↓reduceIte]
        omega
  have hle : opt (example1 k hk) ≤ k + 1 := opt_le_of_feasible_fin hfeas
  -- Lower bound via total load `∑ p_j = 2k^2 + 3k + 1 > k(2k + 1)`
  have hge : k + 1 ≤ opt (example1 k hk) := by
    obtain ⟨σ, hσ_feas, hσ_surj⟩ := exists_optimal_surjective_schedule (example1 k hk)
    have hload_le : ∀ i : Fin (opt (example1 k hk)),
        machineLoad (example1 k hk) σ i ≤ 2 * k + 1 := by
      intro i
      refine le_trans (machineLoad_le_d_lastJobOn hσ_feas hσ_surj i) ?_
      change (if (lastJobOn σ hσ_surj i).val < 2 * k then _ else 2 * k + 1) ≤ 2 * k + 1
      split_ifs <;> omega
    have hsum_upper : ∑ j : Fin (3 * k + 1), (example1 k hk).p j ≤
        opt (example1 k hk) * (2 * k + 1) := by
      rw [← sum_machineLoad_eq_total (example1 k hk) σ]
      calc ∑ i : Fin (opt (example1 k hk)), machineLoad (example1 k hk) σ i
          ≤ ∑ _i : Fin (opt (example1 k hk)), (2 * k + 1) := Finset.sum_le_sum fun i _ => hload_le i
        _ = opt (example1 k hk) * (2 * k + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    -- Compute total processing time `≥ (k + 1) * (k + 1) + k * k + k`
    have hsum_total : ∑ j : Fin (3 * k + 1), (example1 k hk).p j =
        k * k + k + (k + 1) * (k + 1) := by
      let A : Finset (Fin (3 * k + 1)) :=
        Finset.univ.filter (fun j => j.val < 2 * k ∧ j.val % 2 = 0)
      let B : Finset (Fin (3 * k + 1)) :=
        Finset.univ.filter (fun j => j.val < 2 * k ∧ j.val % 2 ≠ 0)
      let C : Finset (Fin (3 * k + 1)) := Finset.univ.filter (fun j => ¬ j.val < 2 * k)
      have hunion : (Finset.univ : Finset (Fin (3 * k + 1))) = A ∪ B ∪ C := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, A, B, C]
        by_cases h1 : j.val < 2 * k <;> by_cases h2 : j.val % 2 = 0 <;> simp [h1, h2]
      have hd1 : Disjoint A B := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at h1 h2
        exact h2.2 h1.2
      have hd2 : Disjoint (A ∪ B) C := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B, C] at h1 h2
        rcases h1 with h1 | h1 <;> exact h2 h1.1
      have hcardA : A.card = k := by
        let f : Fin k ↪ Fin (3 * k + 1) :=
          ⟨fun t => ⟨2 * t.val, by omega⟩, fun a b h => Fin.ext (by
            have hval : 2 * a.val = 2 * b.val := congrArg Fin.val h; omega)⟩
        have hf : A = Finset.univ.map f := by
          ext j; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨j.val / 2, by omega⟩, Fin.ext (by
              change 2 * (j.val / 2) = j.val; omega)⟩,
            fun ⟨t, ht⟩ => by
              have hv : 2 * t.val = j.val := congrArg Fin.val ht
              have := t.isLt; omega⟩
        rw [hf, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hcardB : B.card = k := by
        let f : Fin k ↪ Fin (3 * k + 1) :=
          ⟨fun t => ⟨2 * t.val + 1, by omega⟩, fun a b h => Fin.ext (by
            have hval : 2 * a.val + 1 = 2 * b.val + 1 := congrArg Fin.val h; omega)⟩
        have hf : B = Finset.univ.map f := by
          ext j; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨j.val / 2, by omega⟩, Fin.ext (by
              change 2 * (j.val / 2) + 1 = j.val; omega)⟩,
            fun ⟨t, ht⟩ => by
              have hv : 2 * t.val + 1 = j.val := congrArg Fin.val ht
              have := t.isLt; omega⟩
        rw [hf, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hcardC : C.card = k + 1 := by
        let f : Fin (k + 1) ↪ Fin (3 * k + 1) :=
          ⟨fun t => ⟨2 * k + t.val, by omega⟩, fun a b h => Fin.ext (by
            have hval : 2 * k + a.val = 2 * k + b.val := congrArg Fin.val h; omega)⟩
        have hf : C = Finset.univ.map f := by
          ext j; simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
          exact ⟨fun h1 => ⟨⟨j.val - 2 * k, by have := j.isLt; omega⟩, Fin.ext (by
              change 2 * k + (j.val - 2 * k) = j.val; omega)⟩,
            fun ⟨t, ht⟩ => by
              have hv : 2 * k + t.val = j.val := congrArg Fin.val ht
              omega⟩
        rw [hf, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hsumA : ∑ j ∈ A, (example1 k hk).p j = k * k := by
        calc ∑ j ∈ A, (example1 k hk).p j = ∑ _j ∈ A, k := Finset.sum_congr rfl fun j hj => by
              have h := (Finset.mem_filter.1 hj).2
              change (if j.val < 2 * k then (if j.val % 2 = 0 then k else 1) else k + 1) = k
              simp only [h.1, h.2, ↓reduceIte]
          _ = k * k := by rw [Finset.sum_const, hcardA, smul_eq_mul]
      have hsumB : ∑ j ∈ B, (example1 k hk).p j = k := by
        calc ∑ j ∈ B, (example1 k hk).p j = ∑ _j ∈ B, 1 := Finset.sum_congr rfl fun j hj => by
              have h := (Finset.mem_filter.1 hj).2
              change (if j.val < 2 * k then (if j.val % 2 = 0 then k else 1) else k + 1) = 1
              simp only [h.1, h.2, ↓reduceIte]
          _ = k := by rw [Finset.sum_const, hcardB, smul_eq_mul, mul_one]
      have hsumC : ∑ j ∈ C, (example1 k hk).p j = (k + 1) * (k + 1) := by
        calc ∑ j ∈ C, (example1 k hk).p j = ∑ _j ∈ C, (k + 1) := Finset.sum_congr rfl fun j hj => by
              have h := (Finset.mem_filter.1 hj).2
              change (if j.val < 2 * k then (if j.val % 2 = 0 then k else 1) else k + 1) = k + 1
              simp only [h, ↓reduceIte]
          _ = (k + 1) * (k + 1) := by rw [Finset.sum_const, hcardC, smul_eq_mul]
      rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1, hsumA, hsumB, hsumC]
    rw [hsum_total] at hsum_upper
    by_contra hlt
    have hle_k : opt (example1 k hk) ≤ k := by omega
    have : opt (example1 k hk) * (2 * k + 1) ≤ k * (2 * k + 1) := Nat.mul_le_mul_right _ hle_k
    nlinarith
  omega

/-- Exact approximation ratio on Example 1: `(2k + 1) / (k + 1) < 2`. -/
theorem example1_ratio (k : ℕ) (hk : 0 < k) :
    (ffCount (example1 k hk) : ℝ) / (opt (example1 k hk) : ℝ) =
      (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) ∧
    (ffCount (example1 k hk) : ℝ) / (opt (example1 k hk) : ℝ) < 2 := by
  rw [ffCount_example1, opt_example1]
  push_cast
  refine ⟨rfl, ?_⟩
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hpos]
  linarith

/-- **Tightness of Theorems 2 and 3** (`\label{ex1}`, Remark `main.tex:626-628`): Example 1
attains approximation ratios arbitrarily close to `2`, and has both non-increasing and
non-decreasing slacks. -/
theorem example1_tight_two (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (hk : 0 < k),
      2 - ε < (ffCount (example1 k hk) : ℝ) / (opt (example1 k hk) : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  refine ⟨max k 1, by omega, ?_⟩
  rw [(example1_ratio (max k 1) (by omega)).1]
  have hpos : (0 : ℝ) < (max k 1 : ℕ) + 1 := by positivity
  have hk_le : (k : ℝ) ≤ (max k 1 : ℕ) := by exact_mod_cast le_max_left k 1
  have hmul : 1 < ε * ((max k 1 : ℕ) + 1 : ℝ) := by
    have h1 : 1 < ε * (k : ℝ) := by
      have := (div_lt_iff₀ hε).1 hk
      linarith
    nlinarith
  rw [lt_div_iff₀ hpos]
  nlinarith

/-- Tightness witness for Theorem 2 (non-increasing slacks). -/
theorem example1_tight_antitone_slack (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (I : Instance n), 0 < n ∧ Antitone I.slack ∧
      2 - ε < (ffCount I : ℝ) / (opt I : ℝ) := by
  obtain ⟨k, hk, hratio⟩ := example1_tight_two ε hε
  exact ⟨3 * k + 1, example1 k hk, by omega, example1_antitone_slack k hk, hratio⟩

/-- Tightness witness for Theorem 3 (non-decreasing slacks). -/
theorem example1_tight_monotone_slack (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (I : Instance n), 0 < n ∧ Monotone I.slack ∧
      2 - ε < (ffCount I : ℝ) / (opt I : ℝ) := by
  obtain ⟨k, hk, hratio⟩ := example1_tight_two ε hε
  exact ⟨3 * k + 1, example1 k hk, by omega, example1_monotone_slack k hk, hratio⟩

/-! ### Appendix A.1: Non-Decreasing Slacks (Claim 5, Theorem 3) -/

/-- **Claim 5** (`\label{lm:ub2-NDS}`, `main.tex:590-596`): for non-decreasing slacks, in a
minimal counterexample (`OPT = k + 1`, `FF = 2k + 2`, last job alone on machine `2k + 1`),
every optimal machine `i` satisfies `L*_i < L_q + p_{l*_i}` for all `q ∈ {0, ..., 2k}`. -/
theorem claim_ub2_nds {n k : ℕ} {I : Instance n} (hn : 0 < n) (hslack : Monotone I.slack)
    (hlast_ff : ∀ j : Fin n, ffSchedule I j = 2 * k + 1 ↔ j.val = n - 1)
    {τ : Fin n → Fin (k + 1)} (hfeas : IsFeasibleSchedule I τ) (hsurj : Function.Surjective τ)
    (i : Fin (k + 1)) (q : ℕ) (hq : q < 2 * k + 1) :
    machineLoad I τ i < machineLoad I (ffSchedule I) q + I.p (lastJobOn τ hsurj i) := by
  let jlast : Fin n := ⟨n - 1, by omega⟩
  have hff_last : ffSchedule I jlast = 2 * k + 1 := (hlast_ff jlast).2 rfl
  have hrej : I.d jlast < prefixLoad I (ffSchedule I) jlast q + I.p jlast :=
    ffSchedule_minimal I jlast (by omega)
  have hpl_le : prefixLoad I (ffSchedule I) jlast q ≤ machineLoad I (ffSchedule I) q :=
    prefixLoad_le_machineLoad I (ffSchedule I) jlast q
  have hle_last : lastJobOn τ hsurj i ≤ jlast := by
    change (lastJobOn τ hsurj i).val ≤ n - 1
    have := (lastJobOn τ hsurj i).isLt
    omega
  have hslack_le : I.slack (lastJobOn τ hsurj i) ≤ I.slack jlast := hslack hle_last
  have hopt_le : machineLoad I τ i ≤ I.d (lastJobOn τ hsurj i) :=
    machineLoad_le_d_lastJobOn hfeas hsurj i
  have hs1 := I.slack_add_p jlast
  have hs2 := I.slack_add_p (lastJobOn τ hsurj i)
  omega

/-- **Theorem 3 (Strict Bound)** (`\label{th:FF=2-NDS}`, `main.tex:410, 576`): for any nonempty
instance with non-decreasing slacks, `FF(I) < 2 * OPT(I)`. -/
theorem ffCount_lt_two_mul_opt_of_monotone_slack {n : ℕ} {I : Instance n}
    (hslack : Monotone I.slack) (hn : 0 < n) :
    ffCount I < 2 * opt I := by
  refine ffCount_lt_two_mul_opt_of_hereditary (fun I' => Monotone I'.slack)
    (fun hlen h => Instance.monotone_slack_take h hlen) ?_ hslack hn
  intro k _ len I₀ hlen_pos hslack₀ hopt₀_eq hff_pre hlast_ff
  obtain ⟨τ, hfeas, hsurj, hsorted⟩ := exists_sorted_lastJob_schedule I₀ hopt₀_eq
  have hlk : lastJobOn τ hsurj (Fin.last (k + 1)) = ⟨len - 1, by omega⟩ :=
    (claim_ub1 hlen_pos hlast_ff hfeas hsurj hsorted).1
  refine contradiction_of_rep_bounds (k := k + 1) hff_pre τ (lastJobOn τ hsurj)
    (lastJobOn_mem τ hsurj) (fun _ => 2 * (k + 1) + 1) (fun _ => by omega)
    (fun i q hq => claim_ub2_nds hlen_pos hslack₀ hlast_ff hfeas hsurj i q hq) ?_
  intro i
  set M := Finset.univ.image (fun v : Fin (k + 2) => ffSchedule I₀ (lastJobOn τ hsurj v))
  have hinter_sub : Finset.range (2 * (k + 1) + 1) ∩ M ⊆
      (Finset.univ.filter (fun v : Fin (k + 2) => v.val < k + 1)).image
        (fun v => ffSchedule I₀ (lastJobOn τ hsurj v)) := by
    intro q hq
    rcases Finset.mem_inter.1 hq with ⟨hq_r, hq_M⟩
    rw [Finset.mem_range] at hq_r
    rcases Finset.mem_image.1 hq_M with ⟨v, _, rfl⟩
    refine Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    by_contra hge_v
    have hv_last : v = Fin.last (k + 1) :=
      Fin.ext (by change v.val = k + 1; have := v.isLt; omega)
    rw [hv_last, hlk] at hq_r
    have hlast_eq : ffSchedule I₀ ⟨len - 1, by omega⟩ = 2 * (k + 1) + 1 :=
      (hlast_ff ⟨len - 1, by omega⟩).2 rfl
    omega
  have hcard_inter : (Finset.range (2 * (k + 1) + 1) ∩ M).card ≤ k + 1 := by
    calc (Finset.range (2 * (k + 1) + 1) ∩ M).card
        ≤ ((Finset.univ.filter (fun v : Fin (k + 2) => v.val < k + 1)).image
            (fun v => ffSchedule I₀ (lastJobOn τ hsurj v))).card :=
          Finset.card_le_card hinter_sub
      _ ≤ (Finset.univ.filter (fun v : Fin (k + 2) => v.val < k + 1)).card :=
          Finset.card_image_le
      _ = k + 1 := card_fin_filter_lt (by omega)
  have hsdiff := Finset.card_sdiff_add_card_inter (Finset.range (2 * (k + 1) + 1)) M
  rw [Finset.card_range] at hsdiff
  have := i.isLt
  omega

/-- **Theorem 3 (2-Approximation)** (`\label{th:FF=2-NDS}`, `main.tex:410, 576`): First-Fit is
a `2`-approximation algorithm for non-decreasing slacks (`FF(I) ≤ 2 * OPT(I)`). -/
theorem ffCount_le_two_mul_opt_of_monotone_slack {n : ℕ} {I : Instance n}
    (hslack : Monotone I.slack) :
    ffCount I ≤ 2 * opt I := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(ffCount_eq_zero_iff I).2 rfl]
    exact Nat.zero_le _
  · exact le_of_lt (ffCount_lt_two_mul_opt_of_monotone_slack hslack hn)

/-! ### Appendix A.2: Non-Increasing Deadlines (Claim 6, Theorem 4) -/

/-- For an optimal machine `i`, the maximum First-Fit machine index among jobs in `J*_i`
(`main.tex:646`). -/
def maxFFMachineOn {n m : ℕ} (I : Instance n) (τ : Fin n → Fin m)
    (hsurj : Function.Surjective τ) (i : Fin m) : ℕ :=
  (machineJobs τ i).sup' (by obtain ⟨j, hj⟩ := hsurj i; exact ⟨j, mem_machineJobs.2 hj⟩)
    (ffSchedule I)

/-- The set `E_i = {j ∈ J*_i | τ_FF(j) = max_{k ∈ J*_i} τ_FF(k)}` (`main.tex:646`). -/
def maxFFJobsOn {n m : ℕ} (I : Instance n) (τ : Fin n → Fin m)
    (hsurj : Function.Surjective τ) (i : Fin m) : Finset (Fin n) :=
  (machineJobs τ i).filter (fun j => ffSchedule I j = maxFFMachineOn I τ hsurj i)

/-- The highest-indexed job `e*_i = max E_i` (`main.tex:646`). -/
def maxFFJobOn {n m : ℕ} (I : Instance n) (τ : Fin n → Fin m)
    (hsurj : Function.Surjective τ) (i : Fin m) : Fin n :=
  (maxFFJobsOn I τ hsurj i).max' (by
    have hne : (machineJobs τ i).Nonempty := by
      obtain ⟨j, hj⟩ := hsurj i; exact ⟨j, mem_machineJobs.2 hj⟩
    obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_mem_eq_sup' hne (ffSchedule I)
    exact ⟨j, Finset.mem_filter.2 ⟨hj_mem, hj_max.symm⟩⟩)

theorem maxFFJobOn_mem_opt {n m : ℕ} (I : Instance n) (τ : Fin n → Fin m)
    (hsurj : Function.Surjective τ) (i : Fin m) :
    τ (maxFFJobOn I τ hsurj i) = i :=
  mem_machineJobs.1 (Finset.mem_filter.1 (Finset.max'_mem _ _)).1

theorem ffSchedule_maxFFJobOn {n m : ℕ} (I : Instance n) (τ : Fin n → Fin m)
    (hsurj : Function.Surjective τ) (i : Fin m) :
    ffSchedule I (maxFFJobOn I τ hsurj i) = maxFFMachineOn I τ hsurj i := by
  unfold maxFFJobOn
  exact (Finset.mem_filter.1 (Finset.max'_mem (maxFFJobsOn I τ hsurj i) _)).2

theorem ffSchedule_le_maxFFJobOn {n m : ℕ} (I : Instance n) (τ : Fin n → Fin m)
    (hsurj : Function.Surjective τ) (i : Fin m) {j : Fin n} (hj : τ j = i) :
    ffSchedule I j ≤ ffSchedule I (maxFFJobOn I τ hsurj i) := by
  rw [ffSchedule_maxFFJobOn]
  exact Finset.le_sup' (ffSchedule I) (mem_machineJobs.2 hj)

private theorem exists_sorted_maxFF_schedule {n m : ℕ} (I : Instance n) (hm : opt I = m) :
    ∃ (τ : Fin n → Fin m) (_ : IsFeasibleSchedule I τ) (hsurj : Function.Surjective τ),
      Monotone (fun i => ffSchedule I (maxFFJobOn I τ hsurj i)) := by
  obtain ⟨τ₀, hfeas₀, hsurj₀⟩ := exists_optimal_surjective_schedule I
  let τ₁ : Fin n → Fin m := fun j => Fin.cast hm (τ₀ j)
  have hfeas₁ : IsFeasibleSchedule I τ₁ :=
    isFeasibleSchedule_comp_injective hfeas₀ (Fin.cast_injective hm)
  have hsurj₁ : Function.Surjective τ₁ := (finCongr hm).surjective.comp hsurj₀
  let key : Fin m → ℕ := fun i => ffSchedule I (maxFFJobOn I τ₁ hsurj₁ i)
  let σ : Equiv.Perm (Fin m) := Tuple.sort key
  let τ : Fin n → Fin m := σ.symm ∘ τ₁
  have hfeas : IsFeasibleSchedule I τ :=
    isFeasibleSchedule_comp_injective hfeas₁ σ.symm.injective
  have hsurj : Function.Surjective τ := σ.symm.surjective.comp hsurj₁
  have hjobs_eq : ∀ i : Fin m, machineJobs τ i = machineJobs τ₁ (σ i) := by
    intro i; ext j
    simp only [mem_machineJobs, τ, Function.comp_apply]
    exact Equiv.symm_apply_eq σ
  have hff_eq : ∀ i : Fin m, ffSchedule I (maxFFJobOn I τ hsurj i) = key (σ i) := by
    intro i
    apply le_antisymm
    · apply ffSchedule_le_maxFFJobOn I τ₁ hsurj₁ (σ i)
      exact mem_machineJobs.1 (hjobs_eq i ▸ mem_machineJobs.2 (maxFFJobOn_mem_opt I τ hsurj i))
    · apply ffSchedule_le_maxFFJobOn I τ hsurj i
      exact mem_machineJobs.1 ((hjobs_eq i).symm ▸
        mem_machineJobs.2 (maxFFJobOn_mem_opt I τ₁ hsurj₁ (σ i)))
  refine ⟨τ, hfeas, hsurj, fun a b hab => ?_⟩
  dsimp only
  rw [hff_eq a, hff_eq b]
  exact Tuple.monotone_sort key hab

/-- **Claim 6** (`main.tex:660-666`): under non-increasing deadlines and the induction
hypothesis for `OPT ≤ k`, in a minimal counterexample (`OPT = k + 1`, `FF = 2k + 2`), every
optimal machine `i < k` satisfies `ffSchedule I (e*_i) ≥ 2(i + 1)` and hence
`L*_i < L_q + p_{e*_i}` for all `q < 2(i + 1)`. -/
theorem claim_ub2_nid {n k : ℕ} {I : Instance n} (hd : Antitone I.d)
    (hff : ffCount I = 2 * k + 2)
    (hih : ∀ (m : ℕ), 0 < m → m ≤ k →
      ∀ (n' : ℕ) (I' : Instance n'), Antitone I'.d → opt I' = m → ffCount I' < 2 * m)
    {τ : Fin n → Fin (k + 1)} (hfeas : IsFeasibleSchedule I τ) (hsurj : Function.Surjective τ)
    (hsorted : Monotone (fun i => ffSchedule I (maxFFJobOn I τ hsurj i)))
    {i : Fin (k + 1)} (hi : i.val < k) :
    2 * (i.val + 1) ≤ ffSchedule I (maxFFJobOn I τ hsurj i) ∧
    ∀ q < 2 * (i.val + 1),
      machineLoad I τ i < machineLoad I (ffSchedule I) q + I.p (maxFFJobOn I τ hsurj i) := by
  have hge : 2 * (i.val + 1) ≤ ffSchedule I (maxFFJobOn I τ hsurj i) := by
    by_contra hlt
    set r : ℕ := ffSchedule I (maxFFJobOn I τ hsurj i)
    have hr_lt : r < 2 * (i.val + 1) := Nat.lt_of_not_ge hlt
    let S : Finset (Fin n) := Finset.univ.filter (fun j => r + 1 ≤ ffSchedule I j)
    let e : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
    have hsub_d : Antitone (I.sub e).d := Instance.antitone_d_sub hd e
    have hff_sub : ffCount (I.sub e) = 2 * k + 2 - (r + 1) := by
      have h := ffCount_tailMachines I (q := r + 1) (by omega)
      dsimp only at h
      rw [h, hff]
    -- Every job in `S` has `ffSchedule ≥ r + 1 > r ≥ ffSchedule (e*_s)` for all `s ≤ i`,
    -- so `i < τ (e j)`
    have hmaps : ∀ j : Fin S.card, τ (e j) ∈ Finset.univ.filter (fun v : Fin (k + 1) => i < v) := by
      intro j
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have hmemS : r + 1 ≤ ffSchedule I (e j) :=
        (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem S rfl j)).2
      by_contra hle_i
      have h1 := ffSchedule_le_maxFFJobOn I τ hsurj (τ (e j)) rfl
      have h2 : ffSchedule I (maxFFJobOn I τ hsurj (τ (e j))) ≤ r := hsorted (le_of_not_gt hle_i)
      omega
    have hcard_upper : (Finset.univ.filter (fun v : Fin (k + 1) => i < v)).card = k - i.val := by
      let f : Fin (k - i.val) ↪ Fin (k + 1) :=
        ⟨fun t => ⟨i.val + 1 + t.val, by omega⟩, fun a b h => Fin.ext (by
          have hval : i.val + 1 + a.val = i.val + 1 + b.val := congrArg Fin.val h
          omega)⟩
      have heq : Finset.univ.filter (fun v : Fin (k + 1) => i < v) = Finset.univ.map f := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
        constructor
        · intro hv
          have hv' : i.val < v.val := hv
          exact ⟨⟨v.val - (i.val + 1), by omega⟩, Fin.ext (by
            change i.val + 1 + (v.val - (i.val + 1)) = v.val; omega)⟩
        · rintro ⟨t, rfl⟩
          change i.val < i.val + 1 + t.val
          omega
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hopt_le : opt (I.sub e) ≤ k - i.val := by
      rw [← hcard_upper]
      exact opt_sub_le_card_of_maps_to hfeas e hmaps
    have hS_pos : 0 < S.card := by
      obtain ⟨j, hj⟩ := exists_ffSchedule_eq I (show 2 * k + 1 < ffCount I by omega)
      exact Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩
    have hopt_pos : 0 < opt (I.sub e) := opt_pos hS_pos (I.sub e)
    have hcontra := hih (opt (I.sub e)) hopt_pos (by omega) S.card (I.sub e) hsub_d rfl
    omega
  refine ⟨hge, fun q hq => ?_⟩
  have hopt_le : machineLoad I τ i ≤ I.d (lastJobOn τ hsurj i) :=
    machineLoad_le_d_lastJobOn hfeas hsurj i
  have he_le_last : maxFFJobOn I τ hsurj i ≤ lastJobOn τ hsurj i :=
    le_lastJobOn τ hsurj i (maxFFJobOn_mem_opt I τ hsurj i)
  have hd_le : I.d (lastJobOn τ hsurj i) ≤ I.d (maxFFJobOn I τ hsurj i) := hd he_le_last
  have hrej : I.d (maxFFJobOn I τ hsurj i) <
      prefixLoad I (ffSchedule I) (maxFFJobOn I τ hsurj i) q + I.p (maxFFJobOn I τ hsurj i) :=
    ffSchedule_minimal I (maxFFJobOn I τ hsurj i) (lt_of_lt_of_le hq hge)
  have hpl_le : prefixLoad I (ffSchedule I) (maxFFJobOn I τ hsurj i) q ≤
      machineLoad I (ffSchedule I) q :=
    prefixLoad_le_machineLoad I (ffSchedule I) (maxFFJobOn I τ hsurj i) q
  omega

/-- **Theorem 4 (Strict Bound)** (`\label{th:FF=2-NID}`, `main.tex:414, 633`): for any nonempty
instance with non-increasing deadlines, `FF(I) < 2 * OPT(I)`. -/
theorem ffCount_lt_two_mul_opt_of_antitone_d {n : ℕ} {I : Instance n}
    (hd : Antitone I.d) (hn : 0 < n) :
    ffCount I < 2 * opt I := by
  refine ffCount_lt_two_mul_opt_of_hereditary (fun I' => Antitone I'.d)
    (fun hlen h => Instance.antitone_d_take h hlen) ?_ hd hn
  intro k ih len I₀ hlen_pos hd₀ hopt₀_eq hff_pre hlast_ff
  obtain ⟨τ, hfeas, hsurj, hsorted⟩ := exists_sorted_maxFF_schedule I₀ hopt₀_eq
  let jlast : Fin len := ⟨len - 1, by omega⟩
  have hjlast_ff : ffSchedule I₀ jlast = 2 * (k + 1) + 1 := (hlast_ff jlast).2 rfl
  have he_last_ff : ffSchedule I₀ (maxFFJobOn I₀ τ hsurj (Fin.last (k + 1))) =
      2 * (k + 1) + 1 := by
    have hle : ffSchedule I₀ (maxFFJobOn I₀ τ hsurj (Fin.last (k + 1))) <
        2 * (k + 1) + 2 := by
      rw [← hff_pre]; exact ffSchedule_lt_ffCount I₀ _
    have hge1 : 2 * (k + 1) + 1 ≤
        ffSchedule I₀ (maxFFJobOn I₀ τ hsurj (τ jlast)) := by
      rw [← hjlast_ff]
      exact ffSchedule_le_maxFFJobOn I₀ τ hsurj (τ jlast) rfl
    have hge2 : ffSchedule I₀ (maxFFJobOn I₀ τ hsurj (τ jlast)) ≤
        ffSchedule I₀ (maxFFJobOn I₀ τ hsurj (Fin.last (k + 1))) :=
      hsorted (Fin.le_last (τ jlast))
    omega
  have he_last_eq : maxFFJobOn I₀ τ hsurj (Fin.last (k + 1)) = jlast :=
    Fin.ext ((hlast_ff _).1 he_last_ff)
  have hub2 : ∀ (i : Fin (k + 2)) (hi : i.val < k + 1),
      2 * (i.val + 1) ≤ ffSchedule I₀ (maxFFJobOn I₀ τ hsurj i) ∧
      ∀ q < 2 * (i.val + 1),
        machineLoad I₀ τ i <
          machineLoad I₀ (ffSchedule I₀) q + I₀.p (maxFFJobOn I₀ τ hsurj i) :=
    fun i hi => claim_ub2_nid hd₀ hff_pre ih hfeas hsurj hsorted hi
  let bound : Fin (k + 2) → ℕ := fun i =>
    if i.val < k + 1 then 2 * (i.val + 1) else 2 * (k + 1) + 1
  refine contradiction_of_rep_bounds (k := k + 1) hff_pre τ (maxFFJobOn I₀ τ hsurj)
    (maxFFJobOn_mem_opt I₀ τ hsurj) bound
    (fun i => by dsimp [bound]; split_ifs <;> omega) ?_ ?_
  · intro i q hq
    dsimp only [bound] at hq
    by_cases hi : i.val < k + 1
    · simp only [hi, ↓reduceIte] at hq
      exact (hub2 i hi).2 q hq
    · simp only [hi, ↓reduceIte] at hq
      have hi_last : i = Fin.last (k + 1) :=
        Fin.ext (by change i.val = k + 1; have := i.isLt; omega)
      rw [hi_last, he_last_eq]
      have hopt_le : machineLoad I₀ τ (Fin.last (k + 1)) ≤ I₀.d jlast := by
        have hlk : lastJobOn τ hsurj (Fin.last (k + 1)) = jlast := by
          apply le_antisymm
          · change (lastJobOn τ hsurj (Fin.last (k + 1))).val ≤ len - 1
            have := (lastJobOn τ hsurj (Fin.last (k + 1))).isLt; omega
          · rw [← he_last_eq]
            exact le_lastJobOn τ hsurj _ (maxFFJobOn_mem_opt I₀ τ hsurj _)
        rw [← hlk]
        exact machineLoad_le_d_lastJobOn hfeas hsurj (Fin.last (k + 1))
      have hrej : I₀.d jlast < prefixLoad I₀ (ffSchedule I₀) jlast q + I₀.p jlast :=
        ffSchedule_minimal I₀ jlast (by omega)
      have hpl_le : prefixLoad I₀ (ffSchedule I₀) jlast q ≤
          machineLoad I₀ (ffSchedule I₀) q :=
        prefixLoad_le_machineLoad I₀ (ffSchedule I₀) jlast q
      omega
  · intro i
    exact card_sdiff_range_bound (fun v => ffSchedule I₀ (maxFFJobOn I₀ τ hsurj v))
      (fun v hv => (hub2 v hv).1) he_last_ff i

/-- **Theorem 4 (2-Approximation)** (`\label{th:FF=2-NID}`, `main.tex:414, 633`): First-Fit is
a `2`-approximation algorithm for non-increasing deadlines (`FF(I) ≤ 2 * OPT(I)`). -/
theorem ffCount_le_two_mul_opt_of_antitone_d {n : ℕ} {I : Instance n}
    (hd : Antitone I.d) :
    ffCount I ≤ 2 * opt I := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(ffCount_eq_zero_iff I).2 rfl]
    exact Nat.zero_le _
  · exact le_of_lt (ffCount_lt_two_mul_opt_of_antitone_d hd hn)

/-- Non-degenerate intended-domain witness for **Theorem 4**: there exists a `3`-job instance
with strictly decreasing deadlines (`p = (2, 1, 2)`, `d = (4, 3, 2)`) and `OPT(I) = 2`. -/
theorem exists_nontrivial_antitone_d_instance :
    ∃ I : Instance 3, Antitone I.d ∧ opt I = 2 := by
  let I : Instance 3 :=
    { p := fun j => if j.val = 1 then 1 else 2
      d := fun j => 4 - j.val
      p_pos := fun j => by split_ifs <;> omega
      p_le_d := fun j => by
        have := j.isLt
        split_ifs <;> omega }
  have hd : Antitone I.d := fun a b hab => by
    change 4 - b.val ≤ 4 - a.val
    have : a.val ≤ b.val := hab
    omega
  have hle : opt I ≤ 2 := by
    let τ : Fin 3 → Fin 2 := fun j => if j.val < 2 then 0 else 1
    have hfeas : IsFeasibleSchedule I τ := by
      rw [isFeasibleSchedule_iff]
      intro j
      rw [completionTime_eq_sum]
      rcases j with ⟨v, hv⟩
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hv' with rfl | rfl | rfl <;> decide +revert
    exact opt_le_of_feasible_fin hfeas
  have hge : 2 ≤ opt I := by
    have hpos := opt_pos (by decide : 0 < 3) I
    by_contra hlt
    have h1 : opt I = 1 := by omega
    obtain ⟨σ, hσ, -⟩ := exists_optimal_surjective_schedule I
    have hct := hσ.le_deadline ⟨2, by decide⟩
    rw [completionTime_eq_sum] at hct
    have hall : Finset.univ.filter (fun k : Fin 3 =>
        k ≤ ⟨2, by decide⟩ ∧ σ k = σ ⟨2, by decide⟩) = Finset.univ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨show k.val ≤ 2 by omega, ?_⟩
      have h0 := (σ k).isLt
      have h1' := (σ ⟨2, by decide⟩).isLt
      exact Fin.ext (by omega)
    rw [hall] at hct
    have hsum : (∑ k : Fin 3, I.p k) = 5 := by decide
    have hd2 : I.d ⟨2, by decide⟩ = 2 := rfl
    omega
  exact ⟨I, hd, by omega⟩

end Papers.arxiv_2412_10760
