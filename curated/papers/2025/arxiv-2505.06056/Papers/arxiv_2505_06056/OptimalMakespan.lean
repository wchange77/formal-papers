module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Simon Märtens, Uwe Naumann,
"Scheduled Jacobian Chaining", arXiv:2505.06056 (v1),
https://arxiv.org/abs/2505.06056v1. Original paper copyright (c) 2025 Simon Märtens,
Uwe Naumann, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06056.Optimality
public import Papers.arxiv_2505_06056.Scheduling

import Mathlib.Tactic.Linarith

/-!
# Real Global Optimal Makespan, Saturation, Useful Machines, and Complete Theorem 2.2

True global optimal parallel makespan `fmaOpt`, in-tree recoloring machine saturation,
useful-machine threshold `usefulMachines` ($m^*$), Appendix A.1 Observations 1–4 on `fmaOpt`,
and the complete Theorem 2.2 (matrix correctness, schedule invariance, non-empty machine pools,
deadlock freedom, and terminating schedule realizability) for Simon Märtens and Uwe Naumann,
*"Scheduled Jacobian Chaining"* (`arXiv:2505.06056v1`), inside `namespace Papers.arxiv_2505_06056`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Real Global Optimal Makespan (`fmaOpt`)**: minimum `treeScheduleMakespan` over all
   memory-feasible elimination trees `T : ElimTree i j` and valid `m`-machine schedules `(S, mach)`,
   lower-bounded by `fmaInftyLimitedMemory`, upper-bounded by `fmaScheduledLimitedMemory`,
   antitone in machine count `m` and memory bound `Mbar`, and strictly positive under positive
   dimensions and edge counts.
2. **Observations 1–3 & Recoloring Saturation**: `obs3_fmaOpt_one_eq`, `obs2_fmaOpt_gt_one_div`,
   in-tree recoloring `ElimTree.exists_mach_le_chainLength_of_isValidTreeSchedule` via
   `Scheduling.exists_mach_le_card_inTreeLeaves`, and exact saturation
   `fmaOpt_eq_fmaInftyLimitedMemory_of_ge` for `j - i + 1 ≤ m`.
3. **Useful Machines (`usefulMachines`, $m^*$) & Observation 4**: minimal machine count achieving
   `fmaInftyLimitedMemory`, bounds `1 ≤ m* ≤ j - i + 1`, `obs4_fmaOpt_eq_usefulMachines`,
   `obs4_fmaOpt_usefulMachines_le`, and strict lower bound `1 < m*` whenever parallel execution
   strictly improves on the sequential optimum.
4. **Complete Theorem 2.2**: `theorem_2_2_scheduled_correctness_and_determinism` and
   `theorem_2_2_dp_correctness_and_determinism`.

## Main declarations

* `Papers.arxiv_2505_06056.exists_validTreeScheduleMakespan`,
  `Papers.arxiv_2505_06056.fmaOpt`, `Papers.arxiv_2505_06056.fmaOpt_spec`
* `Papers.arxiv_2505_06056.fmaOpt_le_makespan`,
  `Papers.arxiv_2505_06056.fmaOpt_le_fmaDP`,
  `Papers.arxiv_2505_06056.fmaInftyLimitedMemory_le_fmaOpt`,
  `Papers.arxiv_2505_06056.fmaOpt_anti_machines`
* `Papers.arxiv_2505_06056.obs3_fmaOpt_one_eq`,
  `Papers.arxiv_2505_06056.obs2_fmaOpt_gt_one_div`,
  `Papers.arxiv_2505_06056.ElimTree.exists_mach_le_chainLength_of_isValidTreeSchedule`,
  `Papers.arxiv_2505_06056.fmaOpt_eq_fmaInftyLimitedMemory_of_ge`
* `Papers.arxiv_2505_06056.usefulMachines`,
  `Papers.arxiv_2505_06056.obs4_fmaOpt_eq_usefulMachines`,
  `Papers.arxiv_2505_06056.obs4_fmaOpt_usefulMachines_le`,
  `Papers.arxiv_2505_06056.one_lt_usefulMachines_of_infty_lt_serial`
* `Papers.arxiv_2505_06056.theorem_2_2_scheduled_correctness_and_determinism`,
  `Papers.arxiv_2505_06056.theorem_2_2_dp_correctness_and_determinism`

## Source correspondence

* Section 2.4 (`\label{ssec:correctness}`, Theorem 2.2,
  `content/02_scheduled_jacobian_chaining.tex:192-199`):
  `theorem_2_2_scheduled_correctness_and_determinism`,
  `theorem_2_2_dp_correctness_and_determinism`.
* Section 3 (`content/03_results.tex`) & Appendix A.1 Observations 1–4
  (`content/99_appendix.tex:12-38`, Eqs. (A.1)–(A.4)):
  `fmaOpt`, `obs1_fmaOpt_step_anti`, `obs1_fmaOpt_le_serial`, `obs2_fmaOpt_gt_one_div`,
  `obs3_fmaOpt_one_eq`, `usefulMachines`, `obs4_fmaOpt_eq_usefulMachines`,
  `obs4_fmaOpt_usefulMachines_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_06056

/-! ### 1. Real Global Optimal Makespan `fmaOpt` -/

private lemma exists_isValidTreeSchedule_of_eq {i j m : ℕ} {T₁ T₂ : ElimTree i j}
    (h : T₁ = T₂) {n m_dim E : ℕ → ℕ}
    (h₁ : ∃ (S : Fin T₁.numSteps → ℕ) (mach : Fin T₁.numSteps → Fin m),
      IsValidTreeSchedule T₁ n m_dim E S mach) :
    ∃ (S : Fin T₂.numSteps → ℕ) (mach : Fin T₂.numSteps → Fin m),
      IsValidTreeSchedule T₂ n m_dim E S mach := by
  subst h
  exact h₁

/-- For any valid sub-chain $i \le j$ and positive machine budget $1 \le m$, there exists a
memory-feasible elimination tree and a valid non-preemptive $m$-machine schedule achieving some
natural-number makespan $C$. -/
theorem exists_validTreeScheduleMakespan {i j m : ℕ} (hij : i ≤ j) (hm : 1 ≤ m)
    (n m_dim E : ℕ → ℕ) (Mbar : ℕ) :
    ∃ C : ℕ, ∃ (T : ElimTree i j) (S : Fin T.numSteps → ℕ) (mach : Fin T.numSteps → Fin m),
      T.IsMemoryFeasible E Mbar ∧ IsValidTreeSchedule T n m_dim E S mach ∧
        treeScheduleMakespan T n m_dim E S = C := by
  let T : ElimTree i j := ElimTree.canonicalTanTree i j hij
  have hfeas : T.IsMemoryFeasible E Mbar :=
    ElimTree.isMemoryFeasible_canonicalTanTree E Mbar hij
  obtain ⟨S₀, mach₀, hvalid₀, _⟩ :=
    (T.toSerialScheduled m).exists_isValidTreeSchedule n m_dim E hm
  obtain ⟨S, mach, hvalid⟩ := exists_isValidTreeSchedule_of_eq
    (T.toElimTree_toSerialScheduled m) ⟨S₀, mach₀, hvalid₀⟩
  exact ⟨treeScheduleMakespan T n m_dim E S, T, S, mach, hfeas, hvalid, rfl⟩

/-- Global minimum parallel makespan achievable by any memory-feasible elimination tree over
sub-chain $[i, j]$ with $m$ machines under non-preemptive precedence scheduling, defaulting to
`0` outside $i \le j$ and $1 \le m$. -/
noncomputable def fmaOpt (n m_dim E : ℕ → ℕ) (Mbar m j i : ℕ) : ℕ :=
  if h : i ≤ j ∧ 1 ≤ m then
    @Nat.find _ (Classical.decPred _) (exists_validTreeScheduleMakespan h.1 h.2 n m_dim E Mbar)
  else 0

/-- Definitional unfolding of `fmaOpt`. -/
theorem fmaOpt_def (n m_dim E : ℕ → ℕ) (Mbar m j i : ℕ) :
    fmaOpt n m_dim E Mbar m j i =
      if h : i ≤ j ∧ 1 ≤ m then
        @Nat.find _ (Classical.decPred _)
          (exists_validTreeScheduleMakespan h.1 h.2 n m_dim E Mbar)
      else 0 := by
  rfl

/-- Outside the valid domain $i \le j \wedge 1 \le m$, `fmaOpt` defaults to `0`. -/
theorem fmaOpt_of_not_valid (n m_dim E : ℕ → ℕ) (Mbar m j i : ℕ)
    (h : ¬ (i ≤ j ∧ 1 ≤ m)) :
    fmaOpt n m_dim E Mbar m j i = 0 := by
  classical
  rw [fmaOpt_def, dite_eq_right_of_eq_false (eq_false h)]

/-- When $j < i$, `fmaOpt` defaults to `0`. -/
theorem fmaOpt_of_gt (n m_dim E : ℕ → ℕ) (Mbar m : ℕ) {i j : ℕ} (h : j < i) :
    fmaOpt n m_dim E Mbar m j i = 0 :=
  fmaOpt_of_not_valid n m_dim E Mbar m j i (fun hc ↦ absurd hc.1 (not_le_of_gt h))

/-- With zero machines ($m = 0$), `fmaOpt` defaults to `0`. -/
theorem fmaOpt_zero_machines (n m_dim E : ℕ → ℕ) (Mbar j i : ℕ) :
    fmaOpt n m_dim E Mbar 0 j i = 0 :=
  fmaOpt_of_not_valid n m_dim E Mbar 0 j i (fun hc ↦ absurd hc.2 (by omega))

/-- For $i \le j$ and $1 \le m$, `fmaOpt` is attained by some memory-feasible elimination tree
`T : ElimTree i j` and valid $m$-machine schedule `(S, mach)`. -/
theorem fmaOpt_spec (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {m j i : ℕ} (hij : i ≤ j) (hm : 1 ≤ m) :
    ∃ (T : ElimTree i j) (S : Fin T.numSteps → ℕ) (mach : Fin T.numSteps → Fin m),
      T.IsMemoryFeasible E Mbar ∧ IsValidTreeSchedule T n m_dim E S mach ∧
        treeScheduleMakespan T n m_dim E S = fmaOpt n m_dim E Mbar m j i := by
  classical
  have h : i ≤ j ∧ 1 ≤ m := ⟨hij, hm⟩
  rw [fmaOpt_def, dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.find_spec (exists_validTreeScheduleMakespan h.1 h.2 n m_dim E Mbar)

/-- Any memory-feasible elimination tree `T` with a valid $m$-machine schedule has makespan at
least `fmaOpt n m_dim E Mbar m j i`. -/
theorem fmaOpt_le_makespan (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {m j i : ℕ}
    (T : ElimTree i j) (hT : T.IsMemoryFeasible E Mbar)
    {S : Fin T.numSteps → ℕ} {mach : Fin T.numSteps → Fin m}
    (hsched : IsValidTreeSchedule T n m_dim E S mach) :
    fmaOpt n m_dim E Mbar m j i ≤ treeScheduleMakespan T n m_dim E S := by
  classical
  have hij : i ≤ j := T.le
  have hm : 1 ≤ m := Fin.pos (mach T.rootIdx)
  have h : i ≤ j ∧ 1 ≤ m := ⟨hij, hm⟩
  rw [fmaOpt_def, dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.find_min' (exists_validTreeScheduleMakespan h.1 h.2 n m_dim E Mbar)
    ⟨T, S, mach, hT, hsched, rfl⟩

/-- Every memory-feasible scheduled elimination tree `S : ScheduledElimTree i j m` ($1 \le m$)
has scheduled cost at least `fmaOpt n m_dim E Mbar m j i`. -/
theorem fmaOpt_le_scheduledCost (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {i j m : ℕ}
    (S : ScheduledElimTree i j m) (hm : 1 ≤ m)
    (hfeas : S.toElimTree.IsMemoryFeasible E Mbar) :
    fmaOpt n m_dim E Mbar m j i ≤ S.scheduledCost n m_dim E := by
  obtain ⟨start, mach, hvalid, hmake⟩ := S.exists_isValidTreeSchedule n m_dim E hm
  exact (fmaOpt_le_makespan n m_dim E Mbar S.toElimTree hfeas hvalid).trans hmake

/-- The true global optimal makespan `fmaOpt` never exceeds the limited-memory scheduled DP
solution `fmaScheduledLimitedMemory` for $i \le j$ and $1 \le m$. -/
theorem fmaOpt_le_fmaDP (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {m j i : ℕ}
    (hij : i ≤ j) (hm : 1 ≤ m) :
    fmaOpt n m_dim E Mbar m j i ≤ fmaScheduledLimitedMemory n m_dim E Mbar m j i := by
  obtain ⟨S, hfeas, hcost⟩ :=
    exists_scheduledElimTree_scheduledCost_eq_fmaScheduledLimitedMemory n m_dim E Mbar hij m
  exact hcost ▸ fmaOpt_le_scheduledCost n m_dim E Mbar S hm hfeas

/-- The unlimited-parallelism DP optimum `fmaInftyLimitedMemory` lower-bounds `fmaOpt` for
every $i \le j$ and $1 \le m$. -/
theorem fmaInftyLimitedMemory_le_fmaOpt (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {m j i : ℕ}
    (hij : i ≤ j) (hm : 1 ≤ m) :
    fmaInftyLimitedMemory n m_dim E Mbar j i ≤ fmaOpt n m_dim E Mbar m j i := by
  obtain ⟨T, S, mach, hfeas, hvalid, hmake⟩ := fmaOpt_spec n m_dim E Mbar hij hm
  calc
    fmaInftyLimitedMemory n m_dim E Mbar j i ≤ T.parallelCost n m_dim E :=
      fmaInftyLimitedMemory_le_elimTree_parallelCost n m_dim E Mbar T hfeas
    _ ≤ treeScheduleMakespan T n m_dim E S := hvalid.parallelCost_le_makespan
    _ = fmaOpt n m_dim E Mbar m j i := hmake

/-- Increasing the machine budget from $m_1$ to $m_2$ ($1 \le m_1 \le m_2$) can only decrease or
preserve `fmaOpt`. -/
theorem fmaOpt_anti_machines (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {m₁ m₂ j i : ℕ}
    (hij : i ≤ j) (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m₂) :
    fmaOpt n m_dim E Mbar m₂ j i ≤ fmaOpt n m_dim E Mbar m₁ j i := by
  obtain ⟨T, S, mach, hfeas, hvalid, hmake⟩ := fmaOpt_spec n m_dim E Mbar hij hm₁
  exact (fmaOpt_le_makespan n m_dim E Mbar T hfeas (hvalid.castLE hm)).trans_eq hmake

/-- Increasing the persistent tape memory limit from $M_1$ to $M_2$ ($M_1 \le M_2$) can only
decrease or preserve `fmaOpt`. -/
theorem fmaOpt_anti_memory (n m_dim E : ℕ → ℕ) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (m j i : ℕ) :
    fmaOpt n m_dim E M₂ m j i ≤ fmaOpt n m_dim E M₁ m j i := by
  by_cases h : i ≤ j ∧ 1 ≤ m
  · obtain ⟨T, S, mach, hfeas, hvalid, hmake⟩ := fmaOpt_spec n m_dim E M₁ h.1 h.2
    exact (fmaOpt_le_makespan n m_dim E M₂ T (hfeas.mono hM) hvalid).trans_eq hmake
  · rw [fmaOpt_of_not_valid n m_dim E M₂ m j i h,
      fmaOpt_of_not_valid n m_dim E M₁ m j i h]

/-- With $1 \le t$ threads, the global optimal makespan under shared persistent memory is at most
that under distributed persistent memory. -/
theorem fmaOpt_shared_le_distributed (n m_dim E : ℕ → ℕ) (M_total numMachines : ℕ)
    {t : ℕ} (ht : 1 ≤ t) (m j i : ℕ) :
    fmaOpt n m_dim E (sharedMemoryLimitNat M_total numMachines t) m j i ≤
      fmaOpt n m_dim E (distributedMemoryLimitNat M_total numMachines) m j i :=
  fmaOpt_anti_memory n m_dim E (distributedMemoryLimitNat_le_sharedMemoryLimitNat ht) m j i

/-- Under strictly positive dimensions and edge counts on $[i, j]$ ($i \le j$) and $1 \le m$,
the global optimal makespan `fmaOpt` is strictly positive. -/
theorem fmaOpt_pos {n m_dim E : ℕ → ℕ} (Mbar : ℕ) {m j i : ℕ} (hij : i ≤ j) (hm : 1 ≤ m)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν) :
    0 < fmaOpt n m_dim E Mbar m j i :=
  lt_of_lt_of_le (fmaInftyLimitedMemory_pos Mbar hij hpos)
    (fmaInftyLimitedMemory_le_fmaOpt n m_dim E Mbar hij hm)

/-! ### 2. Observations 1–3 on `fmaOpt` and In-Tree Recoloring Saturation -/

/-- Monotonicity of `fmaOpt` at adjacent machine counts ($2 \le m$):
$\mathrm{fma}_{\mathrm{opt}}^{(m)} \le \mathrm{fma}_{\mathrm{opt}}^{(m-1)}$. -/
theorem obs1_fmaOpt_step_anti (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {m j i : ℕ}
    (hij : i ≤ j) (hm : 2 ≤ m) :
    fmaOpt n m_dim E Mbar m j i ≤ fmaOpt n m_dim E Mbar (m - 1) j i :=
  fmaOpt_anti_machines n m_dim E Mbar hij (by omega) (Nat.sub_le m 1)

/-- The $m$-machine global optimal makespan never exceeds the $1$-machine optimal makespan for
$i \le j$ and $1 \le m$. -/
theorem obs1_fmaOpt_le_serial (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {m j i : ℕ}
    (hij : i ≤ j) (hm : 1 ≤ m) :
    fmaOpt n m_dim E Mbar m j i ≤ fmaOpt n m_dim E Mbar 1 j i :=
  fmaOpt_anti_machines n m_dim E Mbar hij le_rfl hm

/-- Single-machine optimality: for $i \le j$, `fmaOpt` at $m = 1$ equals the sequential
limited-memory DP solution `fmaLimitedMemory`. -/
theorem obs3_fmaOpt_one_eq (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {i j : ℕ} (hij : i ≤ j) :
    fmaOpt n m_dim E Mbar 1 j i = fmaLimitedMemory n m_dim E Mbar j i := by
  apply le_antisymm
  · exact (fmaOpt_le_fmaDP n m_dim E Mbar hij le_rfl).trans_eq
      (fmaScheduledLimitedMemory_one n m_dim E Mbar j i)
  · obtain ⟨T, S, mach, hfeas, hvalid, hmake⟩ := fmaOpt_spec n m_dim E Mbar hij le_rfl
    have hseq := hvalid.seqCost_add_root_le_mul_makespan
    simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul] at hseq
    exact (fmaLimitedMemory_le_elimTree_seqCost n m_dim E Mbar T hfeas).trans
      (hseq.trans_eq hmake)

/-- For $i \le j$, the single-machine global optimum `fmaOpt` agrees with the single-machine
scheduled DP solution `fmaScheduledLimitedMemory`. -/
theorem fmaOpt_one_eq_fmaDP_one (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {i j : ℕ} (hij : i ≤ j) :
    fmaOpt n m_dim E Mbar 1 j i = fmaScheduledLimitedMemory n m_dim E Mbar 1 j i := by
  rw [obs3_fmaOpt_one_eq n m_dim E Mbar hij, fmaScheduledLimitedMemory_one]

/-- Strict imperfect-scaling bound on real `fmaOpt`: for $1 < m$, $i \le j$, and strictly
positive dimensions and edge counts on $[i, j]$,
$(1 / m) \cdot \mathrm{fma}_{\mathrm{opt}}^{(1)} < \mathrm{fma}_{\mathrm{opt}}^{(m)}$. -/
theorem obs2_fmaOpt_gt_one_div {n m_dim E : ℕ → ℕ} (Mbar : ℕ) {m j i : ℕ}
    (hm : 1 < m) (hij : i ≤ j)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν) :
    (1 / (m : ℝ)) * (fmaOpt n m_dim E Mbar 1 j i : ℝ) <
      (fmaOpt n m_dim E Mbar m j i : ℝ) := by
  obtain ⟨T, S, mach, hfeas, hvalid, hmake⟩ := fmaOpt_spec n m_dim E Mbar hij (le_of_lt hm)
  have hlt := hvalid.one_div_mul_seqCost_lt_makespan hm hpos
  have hseq : fmaOpt n m_dim E Mbar 1 j i ≤ T.seqCost n m_dim E := by
    rw [obs3_fmaOpt_one_eq n m_dim E Mbar hij]
    exact fmaLimitedMemory_le_elimTree_seqCost n m_dim E Mbar T hfeas
  have hseqR : (fmaOpt n m_dim E Mbar 1 j i : ℝ) ≤ (T.seqCost n m_dim E : ℝ) := by
    exact_mod_cast hseq
  have hm_nonneg : (0 : ℝ) ≤ 1 / (m : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg m)
  rw [hmake] at hlt
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hseqR hm_nonneg) hlt

/-- Natural-number form of the strict imperfect-scaling bound:
$\mathrm{fma}_{\mathrm{opt}}^{(1)} < m \cdot \mathrm{fma}_{\mathrm{opt}}^{(m)}$ for $1 < m$ under
positive dimensions and edge counts on $[i, j]$. -/
theorem fmaOpt_one_lt_mul_fmaOpt {n m_dim E : ℕ → ℕ} (Mbar : ℕ) {m j i : ℕ}
    (hm : 1 < m) (hij : i ≤ j)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν) :
    fmaOpt n m_dim E Mbar 1 j i < m * fmaOpt n m_dim E Mbar m j i := by
  have hreal := obs2_fmaOpt_gt_one_div Mbar hm hij hpos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [one_div, inv_mul_lt_iff₀ hm_pos] at hreal
  exact_mod_cast hreal

/-- Any valid $m$-machine schedule `(S, mach)` for an elimination tree `T` can be recolored to use
at most `T.numAccumulations` machines while keeping the exact same start times `S` (and hence the
same makespan). -/
theorem ElimTree.exists_mach_le_numAccumulations_of_isValidTreeSchedule {i j m : ℕ}
    {T : ElimTree i j} {n m_dim E : ℕ → ℕ} {S : Fin T.numSteps → ℕ}
    {mach : Fin T.numSteps → Fin m} (h : IsValidTreeSchedule T n m_dim E S mach) :
    ∃ mach' : Fin T.numSteps → Fin T.numAccumulations,
      IsValidTreeSchedule T n m_dim E S mach' := by
  classical
  have hc : (Finset.univ.filter T.depDigraph.IsInTreeLeaf).card ≤ T.numAccumulations := by
    rw [T.card_inTreeLeaf_depDigraph]
  obtain ⟨mach', hpar⟩ := Scheduling.exists_mach_le_card_inTreeLeaves
    T.depDigraph_isStrictRootedInTree h.respectsPrecedence
    (fun _ ↦ Nat.cast_nonneg _) h.isParallelSchedule.1 hc
  exact ⟨mach', isValidTreeSchedule_iff.mpr ⟨h.respectsPrecedence, hpar⟩⟩

/-- Any valid $m$-machine schedule `(S, mach)` for `T : ElimTree i j` can be recolored to use at
most $j - i + 1$ machines while keeping the exact same start times `S` and makespan. -/
theorem ElimTree.exists_mach_le_chainLength_of_isValidTreeSchedule {i j m : ℕ}
    {T : ElimTree i j} {n m_dim E : ℕ → ℕ} {S : Fin T.numSteps → ℕ}
    {mach : Fin T.numSteps → Fin m} (h : IsValidTreeSchedule T n m_dim E S mach) :
    ∃ mach' : Fin T.numSteps → Fin (j - i + 1),
      IsValidTreeSchedule T n m_dim E S mach' := by
  classical
  have hc : (Finset.univ.filter T.depDigraph.IsInTreeLeaf).card ≤ j - i + 1 := by
    rw [← Digraph.leafCount_reverse_eq_card_leaves, T.leafCount_reverse_depDigraph]
    exact T.numAccumulations_le
  obtain ⟨mach', hpar⟩ := Scheduling.exists_mach_le_card_inTreeLeaves
    T.depDigraph_isStrictRootedInTree h.respectsPrecedence
    (fun _ ↦ Nat.cast_nonneg _) h.isParallelSchedule.1 hc
  exact ⟨mach', isValidTreeSchedule_iff.mpr ⟨h.respectsPrecedence, hpar⟩⟩

/-- By in-tree recoloring, $j - i + 1$ machines already achieve a global optimal makespan no larger
than that of any machine count $1 \le m$. -/
theorem fmaOpt_chainLength_le (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {m j i : ℕ}
    (hij : i ≤ j) (hm : 1 ≤ m) :
    fmaOpt n m_dim E Mbar (j - i + 1) j i ≤ fmaOpt n m_dim E Mbar m j i := by
  obtain ⟨T, S, mach, hfeas, hvalid, hmake⟩ := fmaOpt_spec n m_dim E Mbar hij hm
  obtain ⟨mach', hvalid'⟩ := T.exists_mach_le_chainLength_of_isValidTreeSchedule hvalid
  exact (fmaOpt_le_makespan n m_dim E Mbar T hfeas hvalid').trans_eq hmake

/-- Saturation of the global optimal makespan: whenever $j - i + 1 \le m$ ($i \le j$), `fmaOpt`
equals the unlimited-parallelism DP cost `fmaInftyLimitedMemory`. -/
theorem fmaOpt_eq_fmaInftyLimitedMemory_of_ge (n m_dim E : ℕ → ℕ) (Mbar : ℕ)
    {m j i : ℕ} (hij : i ≤ j) (hm : j - i + 1 ≤ m) :
    fmaOpt n m_dim E Mbar m j i = fmaInftyLimitedMemory n m_dim E Mbar j i := by
  have hm_pos : 1 ≤ m := by omega
  refine le_antisymm ?_ (fmaInftyLimitedMemory_le_fmaOpt n m_dim E Mbar hij hm_pos)
  exact (fmaOpt_le_fmaDP n m_dim E Mbar hij hm_pos).trans_eq
    (fmaScheduledLimitedMemory_eq_fmaInftyLimitedMemory_of_ge n m_dim E Mbar hm)

/-- Whenever $j - i + 1 \le m$ ($i \le j$), the global optimal makespan `fmaOpt` coincides with the
scheduled DP solution `fmaScheduledLimitedMemory`. -/
theorem fmaOpt_eq_fmaDP_of_ge (n m_dim E : ℕ → ℕ) (Mbar : ℕ)
    {m j i : ℕ} (hij : i ≤ j) (hm : j - i + 1 ≤ m) :
    fmaOpt n m_dim E Mbar m j i = fmaScheduledLimitedMemory n m_dim E Mbar m j i := by
  rw [fmaOpt_eq_fmaInftyLimitedMemory_of_ge n m_dim E Mbar hij hm,
    fmaScheduledLimitedMemory_eq_fmaInftyLimitedMemory_of_ge n m_dim E Mbar hm]

/-- All machine counts $m \ge j - i + 1$ ($i \le j$) yield the same global optimal makespan as
$j - i + 1$ machines. -/
theorem fmaOpt_stabilizes (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {m j i : ℕ}
    (hij : i ≤ j) (hm : j - i + 1 ≤ m) :
    fmaOpt n m_dim E Mbar m j i = fmaOpt n m_dim E Mbar (j - i + 1) j i := by
  rw [fmaOpt_eq_fmaInftyLimitedMemory_of_ge n m_dim E Mbar hij hm,
    fmaOpt_eq_fmaInftyLimitedMemory_of_ge n m_dim E Mbar hij le_rfl]

/-- Base case of `fmaOpt` on a length-1 chain $[i, i]$ for $1 \le m$. -/
theorem fmaOpt_self (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    fmaOpt n m_dim E Mbar m i i = E i * (if Mbar < E i then n i else min (n i) (m_dim i)) := by
  rw [fmaOpt_eq_fmaInftyLimitedMemory_of_ge n m_dim E Mbar le_rfl (by simpa using hm),
    fmaInftyLimitedMemory_self]

/-! ### 3. Useful Machines `usefulMachines` ($m^*$) and Observation 4 -/

/-- For any $i \le j$, some positive machine count (at most $j - i + 1$) achieves the
unlimited-parallelism DP optimum `fmaInftyLimitedMemory`. -/
theorem exists_machines_achieving_fmaInfty {i j : ℕ} (hij : i ≤ j)
    (n m_dim E : ℕ → ℕ) (Mbar : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ fmaOpt n m_dim E Mbar k j i = fmaInftyLimitedMemory n m_dim E Mbar j i :=
  ⟨j - i + 1, by omega, fmaOpt_eq_fmaInftyLimitedMemory_of_ge n m_dim E Mbar hij le_rfl⟩

/-- Minimum number of useful machines $m^* \in [1, j - i + 1]$ needed to attain the
unlimited-parallelism optimal makespan `fmaInftyLimitedMemory` on $[i, j]$, defaulting to `0`
when $j < i$. -/
noncomputable def usefulMachines (n m_dim E : ℕ → ℕ) (Mbar j i : ℕ) : ℕ :=
  if h : i ≤ j then
    @Nat.find _ (Classical.decPred _) (exists_machines_achieving_fmaInfty h n m_dim E Mbar)
  else 0

/-- Definitional unfolding of `usefulMachines`. -/
theorem usefulMachines_def (n m_dim E : ℕ → ℕ) (Mbar j i : ℕ) :
    usefulMachines n m_dim E Mbar j i =
      if h : i ≤ j then
        @Nat.find _ (Classical.decPred _) (exists_machines_achieving_fmaInfty h n m_dim E Mbar)
      else 0 := by
  rfl

/-- When $j < i$, `usefulMachines` defaults to `0`. -/
theorem usefulMachines_of_gt (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {j i : ℕ} (h : j < i) :
    usefulMachines n m_dim E Mbar j i = 0 := by
  rw [usefulMachines_def, dite_eq_right_of_eq_false (eq_false (not_le_of_gt h))]

/-- For $i \le j$, at least one machine is useful (`1 ≤ usefulMachines ...`). -/
theorem one_le_usefulMachines (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {j i : ℕ} (hij : i ≤ j) :
    1 ≤ usefulMachines n m_dim E Mbar j i := by
  rw [usefulMachines_def, dite_eq_left_of_eq_true (eq_true hij)]
  exact (@Nat.find_spec _ (Classical.decPred _)
    (exists_machines_achieving_fmaInfty hij n m_dim E Mbar)).1

/-- The number of useful machines never exceeds the sub-chain length $j - i + 1$. -/
theorem usefulMachines_le_chainLength (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {j i : ℕ} (hij : i ≤ j) :
    usefulMachines n m_dim E Mbar j i ≤ j - i + 1 := by
  rw [usefulMachines_def, dite_eq_left_of_eq_true (eq_true hij)]
  exact @Nat.find_min' _ (Classical.decPred _)
    (exists_machines_achieving_fmaInfty hij n m_dim E Mbar) _
    ⟨by omega, fmaOpt_eq_fmaInftyLimitedMemory_of_ge n m_dim E Mbar hij le_rfl⟩

/-- At $m = m^*$, `fmaOpt` attains `fmaInftyLimitedMemory`. -/
theorem fmaOpt_usefulMachines_eq_infty (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {j i : ℕ}
    (hij : i ≤ j) :
    fmaOpt n m_dim E Mbar (usefulMachines n m_dim E Mbar j i) j i =
      fmaInftyLimitedMemory n m_dim E Mbar j i := by
  rw [usefulMachines_def, dite_eq_left_of_eq_true (eq_true hij)]
  exact (@Nat.find_spec _ (Classical.decPred _)
    (exists_machines_achieving_fmaInfty hij n m_dim E Mbar)).2

/-- For every positive machine count $1 \le m$ and $i \le j$, the makespan at `usefulMachines`
lower-bounds `fmaOpt` at $m$. -/
theorem fmaOpt_usefulMachines_le (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {m j i : ℕ}
    (hij : i ≤ j) (hm : 1 ≤ m) :
    fmaOpt n m_dim E Mbar (usefulMachines n m_dim E Mbar j i) j i ≤
      fmaOpt n m_dim E Mbar m j i := by
  rw [fmaOpt_usefulMachines_eq_infty n m_dim E Mbar hij]
  exact fmaInftyLimitedMemory_le_fmaOpt n m_dim E Mbar hij hm

/-- Saturation at `usefulMachines`: for every $m \ge m^*$ ($i \le j$),
$\mathrm{fma}_{\mathrm{opt}}^{(m)} = \mathrm{fma}_{\mathrm{opt}}^{(m^*)}$. -/
theorem obs4_fmaOpt_eq_usefulMachines (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {m j i : ℕ}
    (hij : i ≤ j) (hm : usefulMachines n m_dim E Mbar j i ≤ m) :
    fmaOpt n m_dim E Mbar m j i =
      fmaOpt n m_dim E Mbar (usefulMachines n m_dim E Mbar j i) j i := by
  have hmstar := one_le_usefulMachines n m_dim E Mbar hij
  refine le_antisymm (fmaOpt_anti_machines n m_dim E Mbar hij hmstar hm) ?_
  exact fmaOpt_usefulMachines_le n m_dim E Mbar hij (hmstar.trans hm)

/-- For $m \ge m^*$ ($i \le j$), no additional improvement is obtained beyond $m^*$ machines:
$\mathrm{fma}_{\mathrm{opt}}^{(m^*)} \le \mathrm{fma}_{\mathrm{opt}}^{(m)}$. -/
theorem obs4_fmaOpt_usefulMachines_le (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {m j i : ℕ}
    (hij : i ≤ j) (hm : usefulMachines n m_dim E Mbar j i ≤ m) :
    fmaOpt n m_dim E Mbar (usefulMachines n m_dim E Mbar j i) j i ≤
      fmaOpt n m_dim E Mbar m j i :=
  (obs4_fmaOpt_eq_usefulMachines n m_dim E Mbar hij hm).ge

/-- Minimality of `usefulMachines`: any positive machine count $k < m^*$ has strictly larger
optimal makespan than `fmaInftyLimitedMemory`. -/
theorem usefulMachines_minimal (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {k j i : ℕ}
    (hij : i ≤ j) (hk_pos : 1 ≤ k) (hk_lt : k < usefulMachines n m_dim E Mbar j i) :
    fmaInftyLimitedMemory n m_dim E Mbar j i < fmaOpt n m_dim E Mbar k j i := by
  rw [usefulMachines_def, dite_eq_left_of_eq_true (eq_true hij)] at hk_lt
  refine lt_of_le_of_ne (fmaInftyLimitedMemory_le_fmaOpt n m_dim E Mbar hij hk_pos) ?_
  intro heq
  exact @Nat.find_min _ (Classical.decPred _)
    (exists_machines_achieving_fmaInfty hij n m_dim E Mbar) _ hk_lt ⟨hk_pos, heq.symm⟩

/-- Whenever unlimited parallelism strictly beats the sequential optimum on $[i, j]$ ($i \le j$),
the useful-machine threshold satisfies $1 < m^*$. -/
theorem one_lt_usefulMachines_of_infty_lt_serial (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {j i : ℕ}
    (hij : i ≤ j)
    (hlt : fmaInftyLimitedMemory n m_dim E Mbar j i < fmaLimitedMemory n m_dim E Mbar j i) :
    1 < usefulMachines n m_dim E Mbar j i := by
  have h1 := one_le_usefulMachines n m_dim E Mbar hij
  by_contra hnot
  have heq1 : usefulMachines n m_dim E Mbar j i = 1 := by omega
  have hopt := fmaOpt_usefulMachines_eq_infty n m_dim E Mbar hij
  rw [heq1, obs3_fmaOpt_one_eq n m_dim E Mbar hij] at hopt
  omega

/-- For $i \le j$, `usefulMachines` equals `1` if and only if the sequential optimum already
equals the unlimited-parallelism optimum. -/
theorem usefulMachines_eq_one_iff (n m_dim E : ℕ → ℕ) (Mbar : ℕ) {j i : ℕ} (hij : i ≤ j) :
    usefulMachines n m_dim E Mbar j i = 1 ↔
      fmaLimitedMemory n m_dim E Mbar j i = fmaInftyLimitedMemory n m_dim E Mbar j i := by
  constructor
  · intro heq1
    rw [← obs3_fmaOpt_one_eq n m_dim E Mbar hij, ← heq1,
      fmaOpt_usefulMachines_eq_infty n m_dim E Mbar hij]
  · intro heq
    have h1 := one_le_usefulMachines n m_dim E Mbar hij
    have hle : usefulMachines n m_dim E Mbar j i ≤ 1 := by
      rw [usefulMachines_def, dite_eq_left_of_eq_true (eq_true hij)]
      exact @Nat.find_min' _ (Classical.decPred _)
        (exists_machines_achieving_fmaInfty hij n m_dim E Mbar) _
        ⟨le_rfl, (obs3_fmaOpt_one_eq n m_dim E Mbar hij).trans heq⟩
    omega

/-! ### 4. Complete Scheduled Correctness and Determinism (Theorem 2.2) -/

/-- Every scheduled elimination tree `S : ScheduledElimTree i j t` ($1 \le t$) deterministically
computes the exact sub-chain Jacobian matrix (invariant across schedules and thread counts,
matching the Fréchet Jacobian of the composed map), assigns only valid non-empty machine pools in
`S.toPooledSteps (MachinePool.full t)`, yields a strict rooted in-tree and directed-acyclic task
dependency graph (deadlock freedom), and admits a terminating valid $t$-machine schedule with
makespan at most `S.scheduledCost n m_dim E`. -/
theorem theorem_2_2_scheduled_correctness_and_determinism (n m_dim E : ℕ → ℕ)
    {i j t : ℕ} (ht : 1 ≤ t) (S : ScheduledElimTree i j t) :
    (∀ {d : ℕ → ℕ} (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ),
      S.toElimTree.evalMatrix F' = subchainMatrix F' i j S.le) ∧
    (∀ {d : ℕ → ℕ} {t₂ : ℕ} (S₂ : ScheduledElimTree i j t₂)
      (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ),
      S.toElimTree.evalMatrix F' = S₂.toElimTree.evalMatrix F') ∧
    (∀ {d : ℕ → ℕ}
      (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
      (z₀ : EuclideanSpace ℝ (Fin (d 0))),
      (∀ ν ∈ Finset.Icc i j, DifferentiableAt ℝ (F ν) (primalTrajectory F z₀ ν)) →
      S.toElimTree.evalMatrix (fun ν ↦ jacobianMatrix (F ν) (primalTrajectory F z₀ ν)) =
        jacobianMatrix (subchainMap F i j S.le) (primalTrajectory F z₀ i)) ∧
    (∀ {step : ElimStep} {q : MachinePool},
      (step, q) ∈ S.toPooledSteps (MachinePool.full t) → q.IsValid ∧ 1 ≤ q.size) ∧
    (S.toElimTree.depDigraph.IsStrictRootedInTree S.toElimTree.rootIdx ∧
      S.toElimTree.depDigraph.IsAcyclic) ∧
    (∃ (start : Fin S.toElimTree.numSteps → ℕ) (mach : Fin S.toElimTree.numSteps → Fin t),
      IsValidTreeSchedule S.toElimTree n m_dim E start mach ∧
        treeScheduleMakespan S.toElimTree n m_dim E start ≤ S.scheduledCost n m_dim E) := by
  refine ⟨fun F' ↦ ScheduledElimTree.evalMatrix_eq_subchainMatrix F' S,
    fun S₂ F' ↦ ScheduledElimTree.evalMatrix_eq F' S S₂,
    fun F z₀ hdiff ↦ ScheduledElimTree.evalMatrix_jacobianMatrix_eq_subchainMap F z₀ S hdiff,
    fun hmem ↦ S.size_pos_of_mem_toPooledSteps_full ht hmem,
    ⟨S.toElimTree.depDigraph_isStrictRootedInTree,
      S.toElimTree.depDigraph_isStrictRootedInTree.isAcyclic⟩,
    S.exists_isValidTreeSchedule n m_dim E ht⟩

/-- For any $i \le j$ and $1 \le t$, the scheduled limited-memory DP produces a memory-feasible
`ScheduledElimTree i j t` attaining `fmaScheduledLimitedMemory n m_dim E Mbar t j i` and
satisfying all four correctness, pool-validity, deadlock-freedom, and termination properties. -/
theorem theorem_2_2_dp_correctness_and_determinism (n m_dim E : ℕ → ℕ) (Mbar : ℕ)
    {i j t : ℕ} (hij : i ≤ j) (ht : 1 ≤ t) :
    ∃ S : ScheduledElimTree i j t,
      S.toElimTree.IsMemoryFeasible E Mbar ∧
      S.scheduledCost n m_dim E = fmaScheduledLimitedMemory n m_dim E Mbar t j i ∧
      (∀ {d : ℕ → ℕ} (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ),
        S.toElimTree.evalMatrix F' = subchainMatrix F' i j S.le) ∧
      (∀ {d : ℕ → ℕ} {t₂ : ℕ} (S₂ : ScheduledElimTree i j t₂)
        (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ),
        S.toElimTree.evalMatrix F' = S₂.toElimTree.evalMatrix F') ∧
      (∀ {d : ℕ → ℕ}
        (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
        (z₀ : EuclideanSpace ℝ (Fin (d 0))),
        (∀ ν ∈ Finset.Icc i j, DifferentiableAt ℝ (F ν) (primalTrajectory F z₀ ν)) →
        S.toElimTree.evalMatrix (fun ν ↦ jacobianMatrix (F ν) (primalTrajectory F z₀ ν)) =
          jacobianMatrix (subchainMap F i j S.le) (primalTrajectory F z₀ i)) ∧
      (∀ {step : ElimStep} {q : MachinePool},
        (step, q) ∈ S.toPooledSteps (MachinePool.full t) → q.IsValid ∧ 1 ≤ q.size) ∧
      (S.toElimTree.depDigraph.IsStrictRootedInTree S.toElimTree.rootIdx ∧
        S.toElimTree.depDigraph.IsAcyclic) ∧
      (∃ (start : Fin S.toElimTree.numSteps → ℕ) (mach : Fin S.toElimTree.numSteps → Fin t),
        IsValidTreeSchedule S.toElimTree n m_dim E start mach ∧
          treeScheduleMakespan S.toElimTree n m_dim E start ≤ S.scheduledCost n m_dim E) := by
  obtain ⟨S, hfeas, hcost⟩ :=
    exists_scheduledElimTree_scheduledCost_eq_fmaScheduledLimitedMemory n m_dim E Mbar hij t
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    theorem_2_2_scheduled_correctness_and_determinism n m_dim E ht S
  exact ⟨S, hfeas, hcost, h1, h2, h3, h4, h5, h6⟩

/-- When $j - i + 1 \le t$ ($i \le j$), the scheduled DP produces a memory-feasible
`ScheduledElimTree i j t` achieving both `fmaOpt n m_dim E Mbar t j i` and
`fmaInftyLimitedMemory n m_dim E Mbar j i`, while satisfying all matrix correctness,
pool-validity, deadlock-freedom, and schedule realizability properties. -/
theorem theorem_2_2_dp_optimal_of_chainLength_le (n m_dim E : ℕ → ℕ) (Mbar : ℕ)
    {i j t : ℕ} (hij : i ≤ j) (ht : j - i + 1 ≤ t) :
    ∃ S : ScheduledElimTree i j t,
      S.toElimTree.IsMemoryFeasible E Mbar ∧
      S.scheduledCost n m_dim E = fmaOpt n m_dim E Mbar t j i ∧
      S.scheduledCost n m_dim E = fmaInftyLimitedMemory n m_dim E Mbar j i ∧
      (∀ {d : ℕ → ℕ} (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ),
        S.toElimTree.evalMatrix F' = subchainMatrix F' i j S.le) ∧
      (∀ {step : ElimStep} {q : MachinePool},
        (step, q) ∈ S.toPooledSteps (MachinePool.full t) → q.IsValid ∧ 1 ≤ q.size) ∧
      (S.toElimTree.depDigraph.IsStrictRootedInTree S.toElimTree.rootIdx ∧
        S.toElimTree.depDigraph.IsAcyclic) ∧
      (∃ (start : Fin S.toElimTree.numSteps → ℕ) (mach : Fin S.toElimTree.numSteps → Fin t),
        IsValidTreeSchedule S.toElimTree n m_dim E start mach ∧
          treeScheduleMakespan S.toElimTree n m_dim E start ≤ S.scheduledCost n m_dim E) := by
  have ht_pos : 1 ≤ t := by omega
  obtain ⟨S, hfeas, hcost, h1, _, _, h4, h5, h6⟩ :=
    theorem_2_2_dp_correctness_and_determinism n m_dim E Mbar hij ht_pos
  have hopt : S.scheduledCost n m_dim E = fmaOpt n m_dim E Mbar t j i :=
    hcost.trans (fmaOpt_eq_fmaDP_of_ge n m_dim E Mbar hij ht).symm
  have hinf : S.scheduledCost n m_dim E = fmaInftyLimitedMemory n m_dim E Mbar j i :=
    hopt.trans (fmaOpt_eq_fmaInftyLimitedMemory_of_ge n m_dim E Mbar hij ht)
  exact ⟨S, hfeas, hopt, hinf, h1, h4, h5, h6⟩

end Papers.arxiv_2505_06056
