module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Han Hsieh, Ya-Chun Liang,
   "Asymptotically Robust Learning-Augmented Algorithms for Preemptive FIFO Buffer Management",
   arXiv:2604.26349, https://arxiv.org/abs/2604.26349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26349.Defs
public import Papers.arxiv_2604_26349.Algorithms
public import Papers.arxiv_2604_26349.BufferClearing
public import Papers.arxiv_2604_26349.OnlineBaselines
public import Papers.arxiv_2604_26349.IntuitiveAlg
public import Papers.arxiv_2604_26349.MainAnalysis

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Refutations of Section 4 Headline Claims and Joint Non-Vacuity Witnesses

Provides unconditional, `0`-`sorry` disproofs under standard Lean axioms for the four headline
Section 4 claims of Wen-Han Hsieh and Ya-Chun Liang,
*Asymptotically Robust Learning-Augmented Algorithms for Preemptive FIFO Buffer Management*
(`arXiv:2604.26349`), holding universally for every buffer capacity `cap ≥ 2`, every optimal
schedule oracle `opt : OptOracle cap`, and all claimed parameter ranges:

- **Refutation of Theorem 3 (`thm:main consistency`, `main.tex:1218-1243`)**:
  - `pg_prefix_exceeds_opt_prefix`: refutes the prefix claim `v(PG_{≤ i}(σ)) ≤ v(OPT_{≤ i}(σ))`
    at `main.tex:1230`.
  - `mainAlg_not_one_consistent`: `¬ IsConsistent cap (mainAlg cap opt ρ) 1`.
- **Refutation of Theorem 4 (`thm:main smoothness`, `main.tex:1245-1310`)**:
  - `mainAlg_not_smooth_sqrt3` and `mainAlg_violates_paper_smoothness_formula`: refutes both
    `IsSmooth cap opt (mainAlg cap opt ρ) 1 (Real.sqrt 3)` and the explicit paper bound
    `min (ρ + η / v(ALG)) √3` even on bounded-value instances (`v(p) ∈ [1, 7/2]`).
- **Refutation of Theorem 5 (`thm:main robustness`, `main.tex:1405-1474`)**:
  - `opt_prefix_exceeds_sqrt3_pg_prefix`: refutes the unflushed prefix inequality at
    `main.tex:1416`.
  - `mainAlg_not_asymptotically_sqrt3_robust_limsup` and
    `mainAlg_not_asymptotically_sqrt3_robust_liminf`: refutes asymptotic `√3`-robustness in both
    `limsup` and `liminf` formulations.
- **Refutation of Corollary 1 (`cor:generalized framework`, `main.tex:1498-1540`)**:
  - `generalizedFramework_not_one_consistent`, `generalizedFramework_not_smooth`, and
    `generalizedFramework_greedy_unbounded_asymptotic_robustness`: refutes `1`-consistency,
    `η`-smoothness, and (for `A = Greedy`) every finite asymptotic robustness bound `c : ℝ`.
- **Joint non-vacuity (`standing_hypotheses_nonvacuous`)**: exhibits a concrete intended-domain
  instance satisfying all standing hypotheses jointly.
-/

public section

namespace Papers.arxiv_2604_26349

open scoped NNReal

/-! ### Auxiliary Exact-Evaluation Helpers -/

private theorem sublist_pair_cases {α : Type*} {l : List α} {a b : α}
    (h : List.Sublist l [a, b]) :
    l = [] ∨ l = [a] ∨ l = [b] ∨ l = [a, b] := by
  cases h with
  | cons _ hrest =>
      rcases List.sublist_singleton.mp hrest with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
  | cons_cons _ hrest =>
      rcases List.sublist_singleton.mp hrest with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))

/-- Every optimal schedule on `[p₀, p₁] :: replicate cap []` when `cap ≥ 2`, `p₀.val > 0`, and
`p₁.val > 0` must retain `[p₀, p₁]` at step 1, `[p₁]` at step 2, and `[]` thereafter. -/
theorem optSchedule_two_packets {cap : ℕ} (hcap : 2 ≤ cap) (opt : OptOracle cap)
    (p₀ p₁ : Packet) (hp₀ : 0 < (p₀.val : ℝ)) (hp₁ : 0 < (p₁.val : ℝ)) :
    let σ : ArrivalSeq := [p₀, p₁] :: List.replicate cap []
    opt.schedule σ = [p₀, p₁] :: [p₁] :: List.replicate (cap - 1) [] ∧
      optVal cap [] σ = (p₀.val : ℝ) + (p₁.val : ℝ) := by
  intro σ
  have hrep_split : List.replicate cap ([] : List Packet) = [] :: List.replicate (cap - 1) [] := by
    cases cap with
    | zero => omega
    | succ k => simp [List.replicate_succ]
  have hcand_v :
      ValidSchedule cap [] σ ([p₀, p₁] :: [p₁] :: List.replicate (cap - 1) []) := by
    dsimp only [σ]
    rw [hrep_split, validSchedule_cons_iff]
    refine ⟨List.Sublist.refl _, by simpa using hcap, ?_⟩
    rw [transmit_cons, validSchedule_cons_iff]
    refine ⟨List.Sublist.refl _, by simp; omega, ?_⟩
    rw [transmit_cons]
    exact validSchedule_replicate_nil cap (cap - 1)
  have hcand_val :
      scheduleVal ([p₀, p₁] :: [p₁] :: List.replicate (cap - 1) []) =
        (p₀.val : ℝ) + (p₁.val : ℝ) := by
    rw [scheduleVal_cons, scheduleVal_cons, transmit_cons, transmit_cons, optionVal_some,
      optionVal_some, scheduleVal_replicate_nil, add_zero]
  have hopt_ge : (p₀.val : ℝ) + (p₁.val : ℝ) ≤ optVal cap [] σ := by
    rw [← hcand_val]
    exact scheduleVal_le_optVal hcand_v
  have hopt_v : ValidSchedule cap [] σ (opt.schedule σ) := opt.valid σ
  cases hsch : opt.schedule σ with
  | nil =>
      rw [hsch] at hopt_v
      exact absurd hopt_v (not_validSchedule_cons_nil cap [] [p₀, p₁] _)
  | cons post₀ rest =>
      rw [hsch] at hopt_v
      rw [validSchedule_cons_iff] at hopt_v
      rcases hopt_v with ⟨hsub₀, _, htail₀⟩
      simp only [List.nil_append] at hsub₀
      rcases sublist_pair_cases hsub₀ with rfl | rfl | rfl | rfl
      · simp only [transmit_nil] at htail₀
        have hrest := validSchedule_nil_replicate_nil htail₀
        have hv0 : scheduleVal (opt.schedule σ) = 0 := by
          rw [hsch, hrest, scheduleVal_cons, transmit_nil, optionVal_none,
            scheduleVal_replicate_nil, zero_add]
        rw [opt.optimal σ] at hv0
        linarith
      · simp only [transmit_cons] at htail₀
        have hrest := validSchedule_nil_replicate_nil htail₀
        have hv0 : scheduleVal (opt.schedule σ) = (p₀.val : ℝ) := by
          rw [hsch, hrest, scheduleVal_cons, transmit_cons, optionVal_some,
            scheduleVal_replicate_nil, add_zero]
        rw [opt.optimal σ] at hv0
        linarith
      · simp only [transmit_cons] at htail₀
        have hrest := validSchedule_nil_replicate_nil htail₀
        have hv0 : scheduleVal (opt.schedule σ) = (p₁.val : ℝ) := by
          rw [hsch, hrest, scheduleVal_cons, transmit_cons, optionVal_some,
            scheduleVal_replicate_nil, add_zero]
        rw [opt.optimal σ] at hv0
        linarith
      · simp only [transmit_cons] at htail₀
        rw [hrep_split] at htail₀
        cases rest with
        | nil => exact absurd htail₀ (not_validSchedule_cons_nil cap [p₁] [] _)
        | cons post₁ rest₂ =>
            rw [validSchedule_cons_iff] at htail₀
            rcases htail₀ with ⟨hsub₁, _, htail₁⟩
            simp only [List.append_nil] at hsub₁
            rcases List.sublist_singleton.mp hsub₁ with rfl | rfl
            · simp only [transmit_nil] at htail₁
              have hrest₂ := validSchedule_nil_replicate_nil htail₁
              have hv0 : scheduleVal (opt.schedule σ) = (p₀.val : ℝ) := by
                rw [hsch, hrest₂, scheduleVal_cons, scheduleVal_cons, transmit_cons, transmit_nil,
                  optionVal_some, optionVal_none, scheduleVal_replicate_nil, zero_add, add_zero]
              rw [opt.optimal σ] at hv0
              linarith
            · simp only [transmit_cons] at htail₁
              have hrest₂ := validSchedule_nil_replicate_nil htail₁
              have hopt_eq : opt.schedule σ = [p₀, p₁] :: [p₁] :: List.replicate (cap - 1) [] := by
                rw [hsch, hrest₂]
              refine ⟨by rw [hrest₂], ?_⟩
              rw [← opt.optimal σ, hopt_eq, hcand_val]

private theorem pgAlg_runFrom_nil_replicate (cap : ℕ) (β : ℝ) (m : (pgAlg cap β).Mem) (n : ℕ) :
    (pgAlg cap β).runFrom m [] (List.replicate n []) = List.replicate n [] := by
  induction n generalizing m with
  | zero => exact OnlineAlg.runFrom_nil _ _ _
  | succ k ih =>
      rw [List.replicate_succ, OnlineAlg.runFrom_cons]
      have hsnd : ((pgAlg cap β).step m [] []).2 = [] := by
        rw [pgAlg_step_snd]
        rfl
      rw [hsnd, transmit_nil, ih]

private theorem greedyAlg_runFrom_nil_replicate (cap : ℕ) (m : (greedyAlg cap).Mem) (n : ℕ) :
    (greedyAlg cap).runFrom m [] (List.replicate n []) = List.replicate n [] := by
  induction n generalizing m with
  | zero => exact OnlineAlg.runFrom_nil _ _ _
  | succ k ih =>
      rw [List.replicate_succ, OnlineAlg.runFrom_cons]
      have hsnd : ((greedyAlg cap).step m [] []).2 = [] := by
        rw [greedyAlg_step_snd]
        rfl
      rw [hsnd, transmit_nil, ih]

private theorem pgInsert_nil_singleton {cap : ℕ} (hcap : 1 ≤ cap) (β : ℝ) (p : Packet) :
    pgInsert cap β [] p = [p] := by
  have hno : ¬ ∃ q ∈ ([] : List Packet), (q.val : ℝ) ≤ (p.val : ℝ) / β ∧ q.val < p.val := by
    rintro ⟨q, hq, _⟩
    cases hq
  rw [pgInsert_of_no_proactive_lt hno (by simp; omega)]
  rfl

/-! ### Refutation of Theorem 3 (`thm:main consistency`, `main.tex:1218-1243`) -/

private theorem pg_step_proactive_pair {cap : ℕ} (hcap : 2 ≤ cap)
    (p₀ p₁ : Packet) (hp₀ : (p₀.val : ℝ) = 1) (hp₁ : (p₁.val : ℝ) = 10)
    (m : (pgAlg cap pgBeta).Mem) :
    ((pgAlg cap pgBeta).step m [] [p₀, p₁]).2 = [p₁] := by
  rw [pgAlg_step_snd]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [pgInsert_nil_singleton (by omega)]
  have hbeta_pos : 0 < pgBeta := by linarith [pgBeta_bounds.1]
  have hle_div : (p₀.val : ℝ) ≤ (p₁.val : ℝ) / pgBeta := by
    rw [hp₀, hp₁, le_div_iff₀ hbeta_pos]
    linarith [pgBeta_bounds.2]
  have hlt_val : p₀.val < p₁.val := by
    change (p₀.val : ℝ) < (p₁.val : ℝ)
    linarith
  have hpro : ∃ q ∈ ([p₀] : List Packet),
      (q.val : ℝ) ≤ (p₁.val : ℝ) / pgBeta ∧ q.val < p₁.val :=
    ⟨p₀, List.mem_cons_self, hle_div, hlt_val⟩
  rw [pgInsert_of_proactive (by omega) hpro]
  have herase :
      eraseFirstPred (fun q ↦ (q.val : ℝ) ≤ (p₁.val : ℝ) / pgBeta ∧ q.val < p₁.val) [p₀] = [] := by
    have hsplit := eraseFirstPred_split hpro
    rcases hsplit with ⟨pre, suf, q, heq, her, _, _⟩
    cases pre with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨_, rfl⟩
        simpa using her
    | cons a as =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨_, hnil⟩
        have hlen := congrArg List.length hnil
        simp at hlen
  rw [herase, List.nil_append]

/-- Disproof of the key prefix claim `v(PG_{≤ i}(σ)) ≤ v(OPT_{≤ i}(σ))` at `main.tex:1230`:
on `σ = [⟨0, 1⟩, ⟨1, 10⟩] :: replicate cap []` (`cap ≥ 2`), `PG(2 + √3)` proactively preempts the
value-`1` packet and achieves prefix value `10 > 1 = v(OPT_{≤ 1}(σ))` at step 1. -/
theorem pg_prefix_exceeds_opt_prefix {cap : ℕ} (hcap : 2 ≤ cap) (opt : OptOracle cap) :
    let p₀ : Packet := ⟨0, ⟨1, by norm_num⟩⟩
    let p₁ : Packet := ⟨1, ⟨10, by norm_num⟩⟩
    let σ : ArrivalSeq := [p₀, p₁] :: List.replicate cap []
    IsFlushed cap σ ∧ HasDistinctPackets σ ∧
      prefixVal (opt.schedule σ) 1 = 1 ∧
      prefixVal ((pgAlg cap pgBeta).run σ) 1 = 10 := by
  intro p₀ p₁ σ
  have hfl : IsFlushed cap σ := isFlushed_iff.mpr ⟨[[p₀, p₁]], rfl⟩
  have hdist : HasDistinctPackets σ := by
    rw [hasDistinctPackets_iff]
    simp [σ, p₀, p₁]
  have hopt := (optSchedule_two_packets hcap opt p₀ p₁
    (by change (0 : ℝ) < 1; norm_num) (by change (0 : ℝ) < 10; norm_num)).1
  have hpre_opt : prefixVal (opt.schedule σ) 1 = 1 := by
    rw [hopt, prefixVal_eq]
    simp only [List.take_succ_cons, List.take_zero, scheduleVal_cons, scheduleVal_nil,
      transmit_cons, optionVal_some, add_zero]
    rfl
  have hstep_pg := pg_step_proactive_pair hcap p₀ p₁ rfl rfl (pgAlg cap pgBeta).initMem
  have hpre_pg : prefixVal ((pgAlg cap pgBeta).run σ) 1 = 10 := by
    rw [OnlineAlg.run_eq_runFrom, OnlineAlg.runFrom_cons, hstep_pg, prefixVal_eq]
    simp only [List.take_succ_cons, List.take_zero, scheduleVal_cons, scheduleVal_nil,
      transmit_cons, optionVal_some, add_zero]
    rfl
  exact ⟨hfl, hdist, hpre_opt, hpre_pg⟩

/-- Refutation of Theorem 3 (`thm:main consistency`, `main.tex:1218-1243`): for every buffer
capacity `cap ≥ 2`, every optimal-schedule oracle `opt`, and every threshold `ρ : ℝ` (in
particular all `ρ ∈ [1, √3]`), Algorithm 2 (`mainAlg`) is NOT `1`-consistent. Even under perfect
predictions `σ̂ = σ`, the `PG`-Robustness Check triggers a false switch at step 1 on
`σ = [⟨0, 1⟩, ⟨1, 10⟩] :: replicate cap []`, yielding `v(ALG) = 10 < 11 = v(OPT)`. -/
theorem mainAlg_not_one_consistent {cap : ℕ} (hcap : 2 ≤ cap) (opt : OptOracle cap) (ρ : ℝ) :
    ¬ IsConsistent cap (mainAlg cap opt ρ) 1 := by
  intro hcons
  rw [isConsistent_iff] at hcons
  let p₀ : Packet := ⟨0, ⟨1, by norm_num⟩⟩
  let p₁ : Packet := ⟨1, ⟨10, by norm_num⟩⟩
  let σ : ArrivalSeq := [p₀, p₁] :: List.replicate cap []
  have hfl : IsFlushed cap σ := isFlushed_iff.mpr ⟨[[p₀, p₁]], rfl⟩
  have hdist : HasDistinctPackets σ := by
    rw [hasDistinctPackets_iff]
    simp [σ, p₀, p₁]
  have hopt := optSchedule_two_packets hcap opt p₀ p₁
    (by change (0 : ℝ) < 1; norm_num) (by change (0 : ℝ) < 10; norm_num)
  have hopt_sch : opt.schedule σ = [p₀, p₁] :: [p₁] :: List.replicate (cap - 1) [] := hopt.1
  have hopt_val : optVal cap [] σ = 11 := by
    rw [hopt.2]
    change (1 : ℝ) + 10 = 11
    norm_num
  have hpg_step := pg_step_proactive_pair hcap p₀ p₁ rfl rfl (pgAlg cap pgBeta).initMem
  have hfollow : followOptPost ((FrameworkState.init (pgAlg cap pgBeta)).algBuf ++ [p₀, p₁])
      [p₀, p₁] = [p₀, p₁] := by
    rw [FrameworkState.init_algBuf, List.nil_append]
    exact followOptPost_eq_of_sublist (List.Sublist.refl _)
  have htrig :
      (FrameworkState.init (pgAlg cap pgBeta)).predOptVal + optionVal (transmit [p₀, p₁]).1 >
        ρ * ((FrameworkState.init (pgAlg cap pgBeta)).algVal +
          optionVal (transmit (followOptPost
            ((FrameworkState.init (pgAlg cap pgBeta)).algBuf ++ [p₀, p₁]) [p₀, p₁])).1) ∨
      (FrameworkState.init (pgAlg cap pgBeta)).baseVal +
          optionVal (transmit ((pgAlg cap pgBeta).step
            (FrameworkState.init (pgAlg cap pgBeta)).baseMem
            (FrameworkState.init (pgAlg cap pgBeta)).baseBuf [p₀, p₁]).2).1 >
        (FrameworkState.init (pgAlg cap pgBeta)).algVal +
          optionVal (transmit (followOptPost
            ((FrameworkState.init (pgAlg cap pgBeta)).algBuf ++ [p₀, p₁]) [p₀, p₁])).1 := by
    right
    rw [hfollow, FrameworkState.init_baseVal, FrameworkState.init_algVal,
      FrameworkState.init_baseMem, FrameworkState.init_baseBuf, hpg_step, transmit_cons,
      transmit_cons, optionVal_some, optionVal_some]
    change (0 : ℝ) + 10 > 0 + 1
    norm_num
  have hstep := frameworkStep_of_trigger (pgAlg cap pgBeta) ρ
    (FrameworkState.init (pgAlg cap pgBeta)) [p₀, p₁] [p₀, p₁] (by simp) htrig
  dsimp only at hstep
  have hrun : (mainAlg cap opt ρ).run σ σ = [p₁] :: List.replicate cap [] := by
    rw [mainAlg_eq_generalized, generalizedFrameworkAlg_run, hopt_sch]
    dsimp only [σ]
    rw [frameworkRunAux_cons]
    simp only [List.headD_cons, List.tail_cons]
    rw [hstep]
    dsimp only
    rw [hpg_step]
    set stSw : FrameworkState (pgAlg cap pgBeta) :=
      { switched := true
        algBuf := (transmit [p₁]).2
        algMem := ((pgAlg cap pgBeta).step (pgAlg cap pgBeta).initMem [] [p₀, p₁]).1
        algVal := (FrameworkState.init (pgAlg cap pgBeta)).algVal + optionVal (transmit [p₁]).1
        baseBuf := (transmit ((pgAlg cap pgBeta).step
          (FrameworkState.init (pgAlg cap pgBeta)).baseMem
          (FrameworkState.init (pgAlg cap pgBeta)).baseBuf [p₀, p₁]).2).2
        baseMem := ((pgAlg cap pgBeta).step
          (FrameworkState.init (pgAlg cap pgBeta)).baseMem
          (FrameworkState.init (pgAlg cap pgBeta)).baseBuf [p₀, p₁]).1
        baseVal := (FrameworkState.init (pgAlg cap pgBeta)).baseVal +
          optionVal (transmit ((pgAlg cap pgBeta).step
            (FrameworkState.init (pgAlg cap pgBeta)).baseMem
            (FrameworkState.init (pgAlg cap pgBeta)).baseBuf [p₀, p₁]).2).1
        predOptVal := (FrameworkState.init (pgAlg cap pgBeta)).predOptVal +
          optionVal (transmit [p₀, p₁]).1 }
    have htail := (frameworkRunAux_of_switched (pgAlg cap pgBeta) ρ stSw (List.replicate cap [])
      ([p₁] :: List.replicate (cap - 1) []) rfl).2
    rw [htail]
    change [p₁] :: (pgAlg cap pgBeta).runFrom _ (transmit [p₁]).2 (List.replicate cap []) = _
    rw [transmit_cons, pgAlg_runFrom_nil_replicate]
  have halg_val : scheduleVal ((mainAlg cap opt ρ).run σ σ) = 10 := by
    rw [hrun, scheduleVal_cons, transmit_cons, optionVal_some, scheduleVal_replicate_nil]
    change (10 : ℝ) + 0 = 10
    norm_num
  have hineq := hcons σ hfl hdist
  rw [hopt_val, halg_val] at hineq
  linarith

/-! ### Delayed-Switch Parametric Family and Refutations of Theorems 4 & 5 -/

private theorem pg_step_no_proactive_pair {cap : ℕ} (hcap : 2 ≤ cap) {M : ℝ} (hM : 0 < M)
    (m : (pgAlg cap pgBeta).Mem) :
    let p₀ : Packet := ⟨0, ⟨M, le_of_lt hM⟩⟩
    let p₁ : Packet := ⟨1, ⟨(7 / 2) * M, le_of_lt (by linarith)⟩⟩
    ((pgAlg cap pgBeta).step m [] [p₀, p₁]).2 = [p₀, p₁] := by
  intro p₀ p₁
  rw [pgAlg_step_snd]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [pgInsert_nil_singleton (by omega)]
  have hno : ¬ ∃ q ∈ ([p₀] : List Packet),
      (q.val : ℝ) ≤ (p₁.val : ℝ) / pgBeta ∧ q.val < p₁.val := by
    rintro ⟨q, hq, hle, _⟩
    simp only [List.mem_singleton] at hq
    subst hq
    have hbeta_pos : 0 < pgBeta := by linarith [pgBeta_bounds.1]
    have hmul : (p₀.val : ℝ) * pgBeta ≤ (p₁.val : ℝ) := (le_div_iff₀ hbeta_pos).mp hle
    have hlo : (37 / 10 : ℝ) < pgBeta := pgBeta_bounds.1
    change M * pgBeta ≤ (7 / 2) * M at hmul
    nlinarith
  rw [pgInsert_of_no_proactive_lt hno (by simp; omega)]
  rfl

/-- Explicit parametric delayed-switch family for Algorithm 2 (`mainAlg`) with `cap ≥ 2`,
`1 ≤ ρ`, and `M > 0`:
`σ = [⟨0, M⟩, ⟨1, (7/2)·M⟩] :: replicate cap []`, `σ̂ = [⟨0, M⟩] :: replicate cap []`.
Because `7/2 < 2 + √3`, `PG(2 + √3)` retains both packets at step 1 and transmits `M`, matching
`ALG` (which follows `OPT(σ̂)` and drops `p₁`); at step 2 `PG` transmits `(7/2)·M` and triggers a
belated switch after `p₁` has been dropped, yielding `v(ALG) = M` while `v(OPT) = (9/2)·M` and
`η(σ, σ̂) = (7/2)·M`. -/
theorem mainAlg_delayed_switch_family {cap : ℕ} (hcap : 2 ≤ cap) (opt : OptOracle cap)
    {ρ M : ℝ} (hρ : 1 ≤ ρ) (hM : 0 < M) :
    let p₀ : Packet := ⟨0, ⟨M, le_of_lt hM⟩⟩
    let p₁ : Packet := ⟨1, ⟨(7 / 2) * M, le_of_lt (by linarith)⟩⟩
    let σ : ArrivalSeq := [p₀, p₁] :: List.replicate cap []
    let σhat : ArrivalSeq := [p₀] :: List.replicate cap []
    IsFlushed cap σ ∧ IsFlushed cap σhat ∧
      HasDistinctPackets σ ∧ HasDistinctPackets σhat ∧
      BoundedValues ((7 / 2) * M) σ ∧
      scheduleVal ((mainAlg cap opt ρ).run σ σhat) = M ∧
      optVal cap [] σ = (9 / 2) * M := by
  intro p₀ p₁ σ σhat
  have hfl_σ : IsFlushed cap σ := isFlushed_iff.mpr ⟨[[p₀, p₁]], rfl⟩
  have hfl_σhat : IsFlushed cap σhat := isFlushed_iff.mpr ⟨[[p₀]], rfl⟩
  have hdist_σ : HasDistinctPackets σ := by
    rw [hasDistinctPackets_iff]
    simp [σ, p₀, p₁]
  have hdist_σhat : HasDistinctPackets σhat := by
    rw [hasDistinctPackets_iff]
    simp [σhat, p₀]
  have hbd : BoundedValues ((7 / 2) * M) σ := by
    rw [boundedValues_iff]
    intro arr harr p hp
    rcases List.mem_cons.mp harr with rfl | hrep
    · rcases List.mem_cons.mp hp with rfl | hp'
      · change M ≤ (7 / 2) * M
        linarith
      · simp only [List.mem_singleton] at hp'
        subst hp'
        exact le_rfl
    · have hnil := List.eq_of_mem_replicate hrep
      subst hnil
      cases hp
  have hopt_σ := optSchedule_two_packets hcap opt p₀ p₁ hM (by change 0 < (7 / 2) * M; linarith)
  have hopt_σhat := optSchedule_single_packet (by omega) opt p₀ hM
  have hopt_val : optVal cap [] σ = (9 / 2) * M := by
    rw [hopt_σ.2]
    change M + (7 / 2) * M = (9 / 2) * M
    ring
  have hrep_split : List.replicate cap ([] : List Packet) = [] :: List.replicate (cap - 1) [] := by
    cases cap with
    | zero => omega
    | succ k => simp [List.replicate_succ]
  -- Step 1: no trigger fires.
  have hpg1 := pg_step_no_proactive_pair hcap hM (pgAlg cap pgBeta).initMem
  have hfollow1 :
      followOptPost ((FrameworkState.init (pgAlg cap pgBeta)).algBuf ++ [p₀, p₁]) [p₀] = [p₀] := by
    rw [FrameworkState.init_algBuf, List.nil_append]
    exact followOptPost_eq_of_sublist (List.Sublist.cons_cons p₀ (List.nil_sublist [p₁]))
  have hpred1 :
      (FrameworkState.init (pgAlg cap pgBeta)).predOptVal + optionVal (transmit [p₀]).1 ≤
        ρ * ((FrameworkState.init (pgAlg cap pgBeta)).algVal +
          optionVal (transmit (followOptPost
            ((FrameworkState.init (pgAlg cap pgBeta)).algBuf ++ [p₀, p₁]) [p₀])).1) := by
    rw [hfollow1, FrameworkState.init_predOptVal, FrameworkState.init_algVal, transmit_cons,
      optionVal_some]
    change (0 : ℝ) + M ≤ ρ * (0 + M)
    nlinarith
  have hbase1 :
      (FrameworkState.init (pgAlg cap pgBeta)).baseVal +
          optionVal (transmit ((pgAlg cap pgBeta).step
            (FrameworkState.init (pgAlg cap pgBeta)).baseMem
            (FrameworkState.init (pgAlg cap pgBeta)).baseBuf [p₀, p₁]).2).1 ≤
        (FrameworkState.init (pgAlg cap pgBeta)).algVal +
          optionVal (transmit (followOptPost
            ((FrameworkState.init (pgAlg cap pgBeta)).algBuf ++ [p₀, p₁]) [p₀])).1 := by
    rw [hfollow1, FrameworkState.init_baseVal, FrameworkState.init_algVal,
      FrameworkState.init_baseMem, FrameworkState.init_baseBuf, hpg1, transmit_cons,
      transmit_cons, optionVal_some]
  have hstep1 := frameworkStep_of_no_trigger (pgAlg cap pgBeta) ρ
    (FrameworkState.init (pgAlg cap pgBeta)) [p₀, p₁] [p₀] (by simp) hpred1 hbase1
  dsimp only at hstep1
  -- Step 2: virtual PG transmits `p₁`, triggering the switch from an empty physical buffer.
  set st₁ : FrameworkState (pgAlg cap pgBeta) :=
    { switched := false
      algBuf := []
      algMem := (FrameworkState.init (pgAlg cap pgBeta)).algMem
      algVal := M
      baseBuf := [p₁]
      baseMem := ((pgAlg cap pgBeta).step (pgAlg cap pgBeta).initMem [] [p₀, p₁]).1
      baseVal := M
      predOptVal := M }
  have hstep1_eq :
      frameworkStep (pgAlg cap pgBeta) ρ (FrameworkState.init (pgAlg cap pgBeta)) [p₀, p₁] [p₀] =
        (st₁, [p₀]) := by
    rw [hstep1, hfollow1, FrameworkState.init_algVal, FrameworkState.init_baseVal,
      FrameworkState.init_predOptVal, FrameworkState.init_baseMem, FrameworkState.init_baseBuf,
      hpg1]
    simp only [transmit_cons, optionVal_some, zero_add]
    rfl
  have hpg2 : ((pgAlg cap pgBeta).step st₁.baseMem st₁.baseBuf []).2 = [p₁] := by
    rw [pgAlg_step_snd]
    rfl
  have hfollow2 : followOptPost (st₁.algBuf ++ []) [] = [] := by
    exact followOptPost_eq_of_sublist (List.nil_sublist _)
  have htrig2 :
      st₁.predOptVal + optionVal (transmit []).1 >
        ρ * (st₁.algVal + optionVal (transmit (followOptPost (st₁.algBuf ++ []) [])).1) ∨
      st₁.baseVal + optionVal (transmit ((pgAlg cap pgBeta).step st₁.baseMem st₁.baseBuf []).2).1 >
        st₁.algVal + optionVal (transmit (followOptPost (st₁.algBuf ++ []) [])).1 := by
    right
    rw [hfollow2, hpg2, transmit_cons, transmit_nil, optionVal_some, optionVal_none]
    change M + (7 / 2) * M > M + 0
    linarith
  have hstep2 := frameworkStep_of_trigger (pgAlg cap pgBeta) ρ st₁ [] [] rfl htrig2
  dsimp only at hstep2
  have hpg_empty : ((pgAlg cap pgBeta).step (pgAlg cap pgBeta).initMem [] []).2 = [] := by
    rw [pgAlg_step_snd]
    rfl
  have hrun : (mainAlg cap opt ρ).run σ σhat = [p₀] :: [] :: List.replicate (cap - 1) [] := by
    rw [mainAlg_eq_generalized, generalizedFrameworkAlg_run, hopt_σhat.1]
    dsimp only [σ]
    rw [frameworkRunAux_cons]
    simp only [List.headD_cons, List.tail_cons]
    rw [hstep1_eq]
    dsimp only
    rw [hrep_split, frameworkRunAux_cons]
    simp only [List.headD_cons, List.tail_cons]
    rw [hstep2]
    dsimp only
    rw [hpg_empty]
    set st₂ : FrameworkState (pgAlg cap pgBeta) :=
      { switched := true
        algBuf := (transmit []).2
        algMem := ((pgAlg cap pgBeta).step (pgAlg cap pgBeta).initMem [] []).1
        algVal := st₁.algVal + optionVal (transmit []).1
        baseBuf := (transmit ((pgAlg cap pgBeta).step st₁.baseMem st₁.baseBuf []).2).2
        baseMem := ((pgAlg cap pgBeta).step st₁.baseMem st₁.baseBuf []).1
        baseVal := st₁.baseVal +
          optionVal (transmit ((pgAlg cap pgBeta).step st₁.baseMem st₁.baseBuf []).2).1
        predOptVal := st₁.predOptVal + optionVal (transmit []).1 }
    have htail := (frameworkRunAux_of_switched (pgAlg cap pgBeta) ρ st₂
      (List.replicate (cap - 1) []) (List.replicate (cap - 1) []) rfl).2
    rw [htail]
    change [p₀] :: [] :: (pgAlg cap pgBeta).runFrom _ (transmit []).2
      (List.replicate (cap - 1) []) = _
    rw [transmit_nil, pgAlg_runFrom_nil_replicate]
  have halg_val : scheduleVal ((mainAlg cap opt ρ).run σ σhat) = M := by
    rw [hrun, scheduleVal_cons, scheduleVal_cons, transmit_cons, transmit_nil, optionVal_some,
      optionVal_none, scheduleVal_replicate_nil]
    change M + (0 + 0) = M
    ring
  exact ⟨hfl_σ, hfl_σhat, hdist_σ, hdist_σhat, hbd, halg_val, hopt_val⟩

/-- General smoothness refutation for Algorithm 2 (`mainAlg`): for every `cap ≥ 2`, every
`opt : OptOracle cap`, every `ρ ≥ 1`, every `α : ℝ`, and every `β < 9 / 2`, Algorithm 2 fails
`IsSmooth cap opt (mainAlg cap opt ρ) α β` even on bounded-value instances. -/
theorem mainAlg_not_smooth_of_lt {cap : ℕ} (hcap : 2 ≤ cap) (opt : OptOracle cap)
    {ρ α β : ℝ} (hρ : 1 ≤ ρ) (hβ : β < 9 / 2) :
    ¬ IsSmooth cap opt (mainAlg cap opt ρ) α β := by
  intro hsm
  rw [isSmooth_iff] at hsm
  rcases hsm with ⟨f, _, _, hf_le, hbound⟩
  let p₀ : Packet := ⟨0, ⟨1, le_of_lt zero_lt_one⟩⟩
  let p₁ : Packet := ⟨1, ⟨(7 / 2) * 1, le_of_lt (by linarith)⟩⟩
  let σ : ArrivalSeq := [p₀, p₁] :: List.replicate cap []
  let σhat : ArrivalSeq := [p₀] :: List.replicate cap []
  have hfam := mainAlg_delayed_switch_family hcap opt hρ zero_lt_one
  rcases hfam with ⟨hfl_σ, hfl_σhat, hdist_σ, hdist_σhat, _, halg, hopt⟩
  have hpos : 0 < scheduleVal ((mainAlg cap opt ρ).run σ σhat) := by
    rw [halg]
    exact zero_lt_one
  have hineq := hbound σ σhat hfl_σ hfl_σhat hdist_σ hdist_σhat hpos
  rw [hopt, halg, mul_one, div_one] at hineq
  have hf_ub : f (predictionError opt σ σhat) ≤ β := hf_le _ (predictionError_nonneg opt σ σhat)
  linarith

/-- Refutation of Theorem 4 (`thm:main smoothness`, `main.tex:1245-1310`): for every `cap ≥ 2`,
every `opt : OptOracle cap`, and every `ρ ≥ 1` (in particular all `ρ ∈ [1, √3]`), Algorithm 2
fails `IsSmooth cap opt (mainAlg cap opt ρ) 1 (Real.sqrt 3)`. -/
theorem mainAlg_not_smooth_sqrt3 {cap : ℕ} (hcap : 2 ≤ cap) (opt : OptOracle cap)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ¬ IsSmooth cap opt (mainAlg cap opt ρ) 1 (Real.sqrt 3) := by
  have hlt : Real.sqrt 3 < 9 / 2 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  exact mainAlg_not_smooth_of_lt hcap opt hρ hlt

/-- Explicit refutation of the smoothness formula `min (ρ + η / v(ALG), √3)` stated in Theorem 4
(`main.tex:1251`) on a bounded-value instance (`BoundedValues (7 / 2) σ`). -/
theorem mainAlg_violates_paper_smoothness_formula {cap : ℕ} (hcap : 2 ≤ cap) (opt : OptOracle cap)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ σ σhat, IsFlushed cap σ ∧ IsFlushed cap σhat ∧
      HasDistinctPackets σ ∧ HasDistinctPackets σhat ∧
      BoundedValues (7 / 2) σ ∧
      0 < scheduleVal ((mainAlg cap opt ρ).run σ σhat) ∧
      min (ρ + predictionError opt σ σhat / scheduleVal ((mainAlg cap opt ρ).run σ σhat))
          (Real.sqrt 3) <
        optVal cap [] σ / scheduleVal ((mainAlg cap opt ρ).run σ σhat) := by
  let p₀ : Packet := ⟨0, ⟨1, le_of_lt zero_lt_one⟩⟩
  let p₁ : Packet := ⟨1, ⟨(7 / 2) * 1, le_of_lt (by linarith)⟩⟩
  let σ : ArrivalSeq := [p₀, p₁] :: List.replicate cap []
  let σhat : ArrivalSeq := [p₀] :: List.replicate cap []
  have hfam := mainAlg_delayed_switch_family hcap opt hρ zero_lt_one
  rcases hfam with ⟨hfl_σ, hfl_σhat, hdist_σ, hdist_σhat, hbd, halg, hopt⟩
  have hbd' : BoundedValues (7 / 2) σ := by
    rw [boundedValues_iff] at hbd ⊢
    intro arr harr p hp
    linarith [hbd arr harr p hp]
  refine ⟨σ, σhat, hfl_σ, hfl_σhat, hdist_σ, hdist_σhat, hbd', ?_, ?_⟩
  · rw [halg]
    exact zero_lt_one
  · rw [hopt, halg, mul_one, div_one, div_one]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hlt : Real.sqrt 3 < 9 / 2 := by nlinarith
    exact lt_of_le_of_lt (min_le_right _ _) hlt

/-! ### Refutation of Theorem 5 (`thm:main robustness`, `main.tex:1405-1474`) -/

private def flushSchedule : List Packet → ℕ → List (List Packet)
  | _, 0 => []
  | buf, k + 1 => buf :: flushSchedule (transmit buf).2 k

private theorem flushSchedule_valid {cap : ℕ} (buf : List Packet) (hbuf : buf.length ≤ cap)
    (k : ℕ) : ValidSchedule cap buf (List.replicate k []) (flushSchedule buf k) := by
  induction k generalizing buf with
  | zero => exact validSchedule_nil cap buf
  | succ m ih =>
      rw [List.replicate_succ, flushSchedule, validSchedule_cons_iff]
      refine ⟨by simp, hbuf, ?_⟩
      exact ih (transmit buf).2 ((transmit_snd_length_le buf).trans hbuf)

private theorem flushSchedule_val (buf : List Packet) (k : ℕ) (hlen : buf.length ≤ k) :
    scheduleVal (flushSchedule buf k) = bufVal buf := by
  induction k generalizing buf with
  | zero =>
      have hnil : buf = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hnil
      simp [flushSchedule]
  | succ m ih =>
      rw [flushSchedule, scheduleVal_cons]
      cases buf with
      | nil =>
          simp only [transmit_nil, optionVal_none, zero_add, bufVal_nil]
          rw [ih [] (Nat.zero_le m), bufVal_nil]
      | cons p rest =>
          simp only [transmit_cons, optionVal_some, bufVal_cons]
          simp only [List.length_cons] at hlen
          rw [ih rest (by omega)]

/-- Disproof of the unflushed prefix inequality `v(OPT_{< t*}(σ)) ≤ √3 · v(PG_{< t*}(σ))`
asserted at `main.tex:1416`: for every `cap ≥ 2` and every `opt : OptOracle cap`, on
`σ = [⟨0, 1⟩, ⟨1, 7/2⟩] :: [⟨2, 7/2⟩, ..., ⟨cap + 1, 7/2⟩] :: replicate cap []`,
`PG(2 + √3)` transmits `1` at step 1 whereas every optimal schedule MUST drop `⟨0, 1⟩` and
transmit `7 / 2 > (1 + √3) · 1 > √3 · 1` at step 1. -/
theorem opt_prefix_exceeds_sqrt3_pg_prefix {cap : ℕ} (hcap : 2 ≤ cap) (opt : OptOracle cap) :
    let p₀ : Packet := ⟨0, ⟨1, by norm_num⟩⟩
    let p₁ : Packet := ⟨1, ⟨7 / 2, by norm_num⟩⟩
    let arr₂ : List Packet := (List.range cap).map (fun i ↦ ⟨i + 2, ⟨7 / 2, by norm_num⟩⟩)
    let σ : ArrivalSeq := [p₀, p₁] :: arr₂ :: List.replicate cap []
    IsFlushed cap σ ∧ HasDistinctPackets σ ∧
      prefixVal ((pgAlg cap pgBeta).run σ) 1 = 1 ∧
      prefixVal (opt.schedule σ) 1 = 7 / 2 ∧
      Real.sqrt 3 * prefixVal ((pgAlg cap pgBeta).run σ) 1 < prefixVal (opt.schedule σ) 1 := by
  intro p₀ p₁ arr₂ σ
  have hfl : IsFlushed cap σ := isFlushed_iff.mpr ⟨[[p₀, p₁], arr₂], rfl⟩
  have hdist : HasDistinctPackets σ := by
    rw [hasDistinctPackets_iff]
    have hflat : σ.flatten = p₀ :: p₁ :: arr₂ := by
      simp [σ]
    rw [hflat, List.map_cons, List.map_cons]
    have hmap : arr₂.map Packet.id = (List.range cap).map (fun i ↦ i + 2) := by
      simp [arr₂]
    rw [hmap, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro hmem
      rcases List.mem_cons.mp hmem with h01 | hrange
      · exact absurd h01 (by decide)
      · rcases List.mem_map.mp hrange with ⟨i, _, hi⟩
        change i + 2 = 0 at hi
        omega
    · intro hrange
      rcases List.mem_map.mp hrange with ⟨i, _, hi⟩
      change i + 2 = 1 at hi
      omega
    · exact List.nodup_range.map (fun _ _ h ↦ by omega)
  have hpg_step :
      ((pgAlg cap pgBeta).step (pgAlg cap pgBeta).initMem [] [p₀, p₁]).2 = [p₀, p₁] := by
    have h := pg_step_no_proactive_pair hcap zero_lt_one (pgAlg cap pgBeta).initMem
    have hp₁_eq : (⟨1, ⟨(7 / 2) * 1, le_of_lt (by linarith)⟩⟩ : Packet) = p₁ := by
      ext
      · rfl
      · change (7 / 2 : ℝ) * 1 = 7 / 2
        ring
    have hp₀_eq : (⟨0, ⟨1, le_of_lt zero_lt_one⟩⟩ : Packet) = p₀ := rfl
    simpa [hp₀_eq, hp₁_eq] using h
  have hpre_pg : prefixVal ((pgAlg cap pgBeta).run σ) 1 = 1 := by
    rw [OnlineAlg.run_eq_runFrom, OnlineAlg.runFrom_cons, hpg_step, prefixVal_eq]
    simp only [List.take_succ_cons, List.take_zero, scheduleVal_cons, scheduleVal_nil,
      transmit_cons, optionVal_some, add_zero]
    rfl
  -- Candidate schedule achieving `(cap + 1) * (7 / 2)`.
  have harr₂_len : arr₂.length = cap := by simp [arr₂]
  have harr₂_val : bufVal arr₂ = (cap : ℝ) * (7 / 2) := by
    have haux : ∀ n : ℕ,
        bufVal ((List.range n).map (fun i ↦ (⟨i + 2, ⟨7 / 2, by norm_num⟩⟩ : Packet))) =
          (n : ℝ) * (7 / 2) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, bufVal_append, ih, bufVal_cons,
            bufVal_nil, add_zero, Nat.cast_add, Nat.cast_one]
          change (k : ℝ) * (7 / 2) + (7 / 2) = ((k : ℝ) + 1) * (7 / 2)
          ring
    exact haux cap
  have hcand_v :
      ValidSchedule cap [] σ ([p₁] :: arr₂ :: flushSchedule (transmit arr₂).2 cap) := by
    rw [validSchedule_cons_iff]
    refine ⟨List.Sublist.cons p₀ (List.Sublist.refl [p₁]), by simp; omega, ?_⟩
    rw [transmit_cons, validSchedule_cons_iff]
    refine ⟨by simp, by rw [harr₂_len], ?_⟩
    exact flushSchedule_valid (transmit arr₂).2
      ((transmit_snd_length_le arr₂).trans (by rw [harr₂_len])) cap
  have hcand_val :
      scheduleVal ([p₁] :: arr₂ :: flushSchedule (transmit arr₂).2 cap) =
        ((cap : ℝ) + 1) * (7 / 2) := by
    rw [scheduleVal_cons, scheduleVal_cons, transmit_cons, optionVal_some,
      flushSchedule_val (transmit arr₂).2 cap
        ((transmit_snd_length_le arr₂).trans (by rw [harr₂_len]))]
    have hbuf_split : optionVal (transmit arr₂).1 + bufVal (transmit arr₂).2 = bufVal arr₂ := by
      cases arr₂ with
      | nil => simp
      | cons q qs => simp
    rw [hbuf_split, harr₂_val]
    change (7 / 2 : ℝ) + (cap : ℝ) * (7 / 2) = ((cap : ℝ) + 1) * (7 / 2)
    ring
  have hopt_ge : ((cap : ℝ) + 1) * (7 / 2) ≤ optVal cap [] σ := by
    rw [← hcand_val]
    exact scheduleVal_le_optVal hcand_v
  -- Prove `opt.schedule σ` MUST have `post₀ = [p₁]`.
  have hopt_v : ValidSchedule cap [] σ (opt.schedule σ) := opt.valid σ
  have hpre_opt : prefixVal (opt.schedule σ) 1 = 7 / 2 := by
    cases hsch : opt.schedule σ with
    | nil =>
        rw [hsch] at hopt_v
        exact absurd hopt_v (not_validSchedule_cons_nil cap [] [p₀, p₁] _)
    | cons post₀ rest =>
        rw [hsch] at hopt_v
        rw [validSchedule_cons_iff] at hopt_v
        rcases hopt_v with ⟨hsub₀, _, htail₀⟩
        simp only [List.nil_append] at hsub₀
        cases rest with
        | nil => exact absurd htail₀ (not_validSchedule_cons_nil cap _ arr₂ _)
        | cons post₁ rest₂ =>
            rw [validSchedule_cons_iff] at htail₀
            rcases htail₀ with ⟨hsub₁, hlen₁, htail₁⟩
            have hrest₂_le : scheduleVal rest₂ ≤ bufVal (transmit post₁).2 :=
              scheduleVal_empty_arrivals_le htail₁
            have hpost₁_val : optionVal (transmit post₁).1 + bufVal (transmit post₁).2 =
                bufVal post₁ := by
              cases post₁ with
              | nil => simp
              | cons q qs => simp
            have hpost₁_le : bufVal post₁ ≤ (cap : ℝ) * (7 / 2) := by
              have hmem : ∀ q ∈ post₁, (q.val : ℝ) ≤ 7 / 2 := by
                intro q hq
                have hq_in : q ∈ (transmit post₀).2 ++ arr₂ := hsub₁.subset hq
                rcases List.mem_append.mp hq_in with hq_buf | hq_arr
                · have hq0 : q ∈ [p₀, p₁] :=
                    hsub₀.subset ((transmit_snd_sublist post₀).subset hq_buf)
                  rcases List.mem_cons.mp hq0 with rfl | hq1
                  · change (1 : ℝ) ≤ 7 / 2; norm_num
                  · simp only [List.mem_singleton] at hq1
                    subst hq1
                    exact le_rfl
                · rcases List.mem_map.mp hq_arr with ⟨_, _, rfl⟩
                  exact le_rfl
              have h1 := bufVal_le_length_mul hmem
              have h2 : (post₁.length : ℝ) * (7 / 2) ≤ (cap : ℝ) * (7 / 2) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen₁) (by norm_num)
              linarith
            have htot_le : scheduleVal (opt.schedule σ) ≤
                optionVal (transmit post₀).1 + (cap : ℝ) * (7 / 2) := by
              rw [hsch, scheduleVal_cons, scheduleVal_cons]
              linarith
            rw [opt.optimal σ] at htot_le
            rcases sublist_pair_cases hsub₀ with rfl | rfl | rfl | rfl
            · simp only [transmit_nil, optionVal_none] at htot_le
              linarith
            · simp only [transmit_cons, optionVal_some] at htot_le
              change optVal cap [] σ ≤ (1 : ℝ) + (cap : ℝ) * (7 / 2) at htot_le
              linarith
            · rw [prefixVal_eq]
              simp only [List.take_succ_cons, List.take_zero, scheduleVal_cons, scheduleVal_nil,
                transmit_cons, optionVal_some, add_zero]
              rfl
            · simp only [transmit_cons, optionVal_some] at htot_le
              change optVal cap [] σ ≤ (1 : ℝ) + (cap : ℝ) * (7 / 2) at htot_le
              linarith
  have hgt : Real.sqrt 3 * prefixVal ((pgAlg cap pgBeta).run σ) 1 < prefixVal (opt.schedule σ) 1 :=
    by
      rw [hpre_pg, hpre_opt, mul_one]
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      nlinarith
  exact ⟨hfl, hdist, hpre_pg, hpre_opt, hgt⟩

/-- General asymptotic robustness refutation for Algorithm 2 (`mainAlg`) on general (unbounded)
packet values: for every `cap ≥ 2`, every `opt : OptOracle cap`, every `ρ ≥ 1`, and every
`β < 9 / 2`, Algorithm 2 fails BOTH `limsup` and `liminf` asymptotic `β`-robustness. -/
theorem mainAlg_not_asymptotically_robust_of_lt {cap : ℕ} (hcap : 2 ≤ cap) (opt : OptOracle cap)
    {ρ β : ℝ} (hρ : 1 ≤ ρ) (hβ : β < 9 / 2) :
    ¬ IsAsymptoticallyRobustLimsup cap (mainAlg cap opt ρ) β ∧
      ¬ IsAsymptoticallyRobustLiminf cap (mainAlg cap opt ρ) β := by
  constructor
  · intro hrob
    rw [isAsymptoticallyRobustLimsup_iff] at hrob
    set ε : ℝ := (9 / 2 - β) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    rcases hrob ε hε with ⟨M, hM_pos, hbound⟩
    have hfam := mainAlg_delayed_switch_family hcap opt hρ hM_pos
    rcases hfam with ⟨hfl_σ, hfl_σhat, hdist_σ, hdist_σhat, _, halg, hopt⟩
    have hineq := hbound _ _ hfl_σ hfl_σhat hdist_σ hdist_σhat (by rw [halg])
    rw [hopt, halg, mul_div_cancel_right₀ _ (ne_of_gt hM_pos)] at hineq
    dsimp only [ε] at hineq
    linarith
  · intro hrob
    rw [isAsymptoticallyRobustLiminf_iff] at hrob
    rcases hrob with ⟨hβ_pos, hbound⟩
    set ε : ℝ := (1 / β - 2 / 9) / 2
    have hinv_gt : (2 / 9 : ℝ) < 1 / β := by
      rw [lt_div_iff₀ hβ_pos]
      linarith
    have hε : 0 < ε := by dsimp only [ε]; linarith
    rcases hbound ε hε with ⟨M, hM⟩
    set M₀ : ℝ := max M 1
    have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    let p₀ : Packet := ⟨0, ⟨M₀, le_of_lt hM₀⟩⟩
    let p₁ : Packet := ⟨1, ⟨(7 / 2) * M₀, le_of_lt (by linarith)⟩⟩
    let σ : ArrivalSeq := [p₀, p₁] :: List.replicate cap []
    let σhat : ArrivalSeq := [p₀] :: List.replicate cap []
    have hfam := mainAlg_delayed_switch_family hcap opt hρ hM₀
    rcases hfam with ⟨hfl_σ, hfl_σhat, hdist_σ, hdist_σhat, _, halg, hopt⟩
    have hopt_ge_M : M ≤ optVal cap [] σ := by
      rw [hopt]
      have h1 : M ≤ M₀ := le_max_left M 1
      linarith
    have hopt_pos : 0 < optVal cap [] σ := by
      rw [hopt]
      linarith
    have hineq := hM σ σhat hfl_σ hfl_σhat hdist_σ hdist_σhat hopt_ge_M hopt_pos
    rw [halg, hopt] at hineq
    have hrat : M₀ / ((9 / 2) * M₀) = 2 / 9 := by
      have hne : M₀ ≠ 0 := ne_of_gt hM₀
      field_simp
    rw [hrat] at hineq
    dsimp only [ε] at hineq
    linarith

/-- Refutation of Theorem 5 (`thm:main robustness`, `main.tex:1405-1474`, `limsup` formulation):
for every `cap ≥ 2`, every `opt : OptOracle cap`, and every `ρ ≥ 1`, Algorithm 2 fails asymptotic
`√3`-robustness (`limsup`) on general packet values. -/
theorem mainAlg_not_asymptotically_sqrt3_robust_limsup {cap : ℕ} (hcap : 2 ≤ cap)
    (opt : OptOracle cap) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ¬ IsAsymptoticallyRobustLimsup cap (mainAlg cap opt ρ) (Real.sqrt 3) := by
  have hlt : Real.sqrt 3 < 9 / 2 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  exact (mainAlg_not_asymptotically_robust_of_lt hcap opt hρ hlt).1

/-- Refutation of Theorem 5 (`thm:main robustness`, `main.tex:1405-1474`, `liminf` formulation):
for every `cap ≥ 2`, every `opt : OptOracle cap`, and every `ρ ≥ 1`, Algorithm 2 fails asymptotic
`√3`-robustness (`liminf`) on general packet values. -/
theorem mainAlg_not_asymptotically_sqrt3_robust_liminf {cap : ℕ} (hcap : 2 ≤ cap)
    (opt : OptOracle cap) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ¬ IsAsymptoticallyRobustLiminf cap (mainAlg cap opt ρ) (Real.sqrt 3) := by
  have hlt : Real.sqrt 3 < 9 / 2 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  exact (mainAlg_not_asymptotically_robust_of_lt hcap opt hρ hlt).2

/-! ### Refutation of Corollary 1 (`cor:generalized framework`, `main.tex:1498-1540`) -/

/-- Refutation of the `1`-consistency claim of Corollary 1 (`cor:generalized framework`,
`main.tex:1498-1540`): for every `cap ≥ 2`, every `opt : OptOracle cap`, and every `ρ : ℝ`, there
exists a verified strictly `β`-competitive online algorithm `A` (`A = PG(2 + √3)`, `β = 1 + √3`)
whose generalized framework `R(A)` is NOT `1`-consistent. -/
theorem generalizedFramework_not_one_consistent {cap : ℕ} (hcap : 2 ≤ cap)
    (opt : OptOracle cap) (ρ : ℝ) :
    ∃ (A : OnlineAlg cap) (β : ℝ),
      1 ≤ β ∧ IsStrictlyCompetitive cap A β ∧
        ¬ IsConsistent cap (generalizedFrameworkAlg cap opt A ρ) 1 := by
  refine ⟨pgAlg cap pgBeta, 1 + Real.sqrt 3, by linarith [Real.sqrt_nonneg 3],
    pg_sqrt3_param_strictly_competitive cap, ?_⟩
  rw [← mainAlg_eq_generalized]
  exact mainAlg_not_one_consistent hcap opt ρ

/-- Refutation of the `η`-smoothness claim of Corollary 1 (`cor:generalized framework`,
`main.tex:1498-1540`): for every `cap ≥ 2`, every `opt : OptOracle cap`, and every `ρ ≥ 1`, there
exists a verified strictly `β`-competitive online algorithm `A` (`A = PG(2 + √3)`, `β = 1 + √3`)
whose generalized framework `R(A)` fails `IsSmooth cap opt (R(A)) 1 β`. -/
theorem generalizedFramework_not_smooth {cap : ℕ} (hcap : 2 ≤ cap) (opt : OptOracle cap)
    {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ (A : OnlineAlg cap) (β : ℝ),
      1 ≤ β ∧ IsStrictlyCompetitive cap A β ∧
        ¬ IsSmooth cap opt (generalizedFrameworkAlg cap opt A ρ) 1 β := by
  refine ⟨pgAlg cap pgBeta, 1 + Real.sqrt 3, by linarith [Real.sqrt_nonneg 3],
    pg_sqrt3_param_strictly_competitive cap, ?_⟩
  rw [← mainAlg_eq_generalized]
  have hlt : 1 + Real.sqrt 3 < 9 / 2 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  exact mainAlg_not_smooth_of_lt hcap opt hρ hlt

/-- Explicit parametric delayed-switch family for `R(Greedy)` with `cap ≥ 2`, `1 ≤ ρ`, `M > 0`,
and `K > 0`: `σ = [⟨0, M⟩, ⟨1, K · M⟩] :: replicate cap []`, `σ̂ = [⟨0, M⟩] :: replicate cap []`,
yielding `v(R(Greedy)(σ, σ̂)) = M` and `v(OPT(σ)) = (1 + K) · M` (unbounded ratio as `K → ∞`). -/
theorem generalizedFramework_greedy_delayed_switch_family {cap : ℕ} (hcap : 2 ≤ cap)
    (opt : OptOracle cap) {ρ M K : ℝ} (hρ : 1 ≤ ρ) (hM : 0 < M) (hK : 0 < K) :
    let p₀ : Packet := ⟨0, ⟨M, le_of_lt hM⟩⟩
    let p₁ : Packet := ⟨1, ⟨K * M, le_of_lt (mul_pos hK hM)⟩⟩
    let σ : ArrivalSeq := [p₀, p₁] :: List.replicate cap []
    let σhat : ArrivalSeq := [p₀] :: List.replicate cap []
    IsFlushed cap σ ∧ IsFlushed cap σhat ∧
      HasDistinctPackets σ ∧ HasDistinctPackets σhat ∧
      scheduleVal ((generalizedFrameworkAlg cap opt (greedyAlg cap) ρ).run σ σhat) = M ∧
      optVal cap [] σ = (1 + K) * M := by
  intro p₀ p₁ σ σhat
  have hfl_σ : IsFlushed cap σ := isFlushed_iff.mpr ⟨[[p₀, p₁]], rfl⟩
  have hfl_σhat : IsFlushed cap σhat := isFlushed_iff.mpr ⟨[[p₀]], rfl⟩
  have hdist_σ : HasDistinctPackets σ := by
    rw [hasDistinctPackets_iff]
    simp [σ, p₀, p₁]
  have hdist_σhat : HasDistinctPackets σhat := by
    rw [hasDistinctPackets_iff]
    simp [σhat, p₀]
  have hopt_σ := optSchedule_two_packets hcap opt p₀ p₁ hM (mul_pos hK hM)
  have hopt_σhat := optSchedule_single_packet (by omega) opt p₀ hM
  have hopt_val : optVal cap [] σ = (1 + K) * M := by
    rw [hopt_σ.2]
    change M + K * M = (1 + K) * M
    ring
  have hrep_split : List.replicate cap ([] : List Packet) = [] :: List.replicate (cap - 1) [] := by
    cases cap with
    | zero => omega
    | succ k => simp [List.replicate_succ]
  have hgr1 : ((greedyAlg cap).step (greedyAlg cap).initMem [] [p₀, p₁]).2 = [p₀, p₁] := by
    rw [greedyAlg_step_snd]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [greedyInsert_of_lt (buf := []) (by simp; omega), List.nil_append,
      greedyInsert_of_lt (by simp; omega)]
    rfl
  have hfollow1 :
      followOptPost ((FrameworkState.init (greedyAlg cap)).algBuf ++ [p₀, p₁]) [p₀] = [p₀] := by
    rw [FrameworkState.init_algBuf, List.nil_append]
    exact followOptPost_eq_of_sublist (List.Sublist.cons_cons p₀ (List.nil_sublist [p₁]))
  have hpred1 :
      (FrameworkState.init (greedyAlg cap)).predOptVal + optionVal (transmit [p₀]).1 ≤
        ρ * ((FrameworkState.init (greedyAlg cap)).algVal +
          optionVal (transmit (followOptPost
            ((FrameworkState.init (greedyAlg cap)).algBuf ++ [p₀, p₁]) [p₀])).1) := by
    rw [hfollow1, FrameworkState.init_predOptVal, FrameworkState.init_algVal, transmit_cons,
      optionVal_some]
    change (0 : ℝ) + M ≤ ρ * (0 + M)
    nlinarith
  have hbase1 :
      (FrameworkState.init (greedyAlg cap)).baseVal +
          optionVal (transmit ((greedyAlg cap).step
            (FrameworkState.init (greedyAlg cap)).baseMem
            (FrameworkState.init (greedyAlg cap)).baseBuf [p₀, p₁]).2).1 ≤
        (FrameworkState.init (greedyAlg cap)).algVal +
          optionVal (transmit (followOptPost
            ((FrameworkState.init (greedyAlg cap)).algBuf ++ [p₀, p₁]) [p₀])).1 := by
    rw [hfollow1, FrameworkState.init_baseVal, FrameworkState.init_algVal,
      FrameworkState.init_baseMem, FrameworkState.init_baseBuf, hgr1, transmit_cons,
      transmit_cons, optionVal_some]
  have hstep1 := frameworkStep_of_no_trigger (greedyAlg cap) ρ
    (FrameworkState.init (greedyAlg cap)) [p₀, p₁] [p₀] (by simp) hpred1 hbase1
  dsimp only at hstep1
  set st₁ : FrameworkState (greedyAlg cap) :=
    { switched := false
      algBuf := []
      algMem := (FrameworkState.init (greedyAlg cap)).algMem
      algVal := M
      baseBuf := [p₁]
      baseMem := ((greedyAlg cap).step (greedyAlg cap).initMem [] [p₀, p₁]).1
      baseVal := M
      predOptVal := M }
  have hstep1_eq :
      frameworkStep (greedyAlg cap) ρ (FrameworkState.init (greedyAlg cap)) [p₀, p₁] [p₀] =
        (st₁, [p₀]) := by
    rw [hstep1, hfollow1, FrameworkState.init_algVal, FrameworkState.init_baseVal,
      FrameworkState.init_predOptVal, FrameworkState.init_baseMem, FrameworkState.init_baseBuf,
      hgr1]
    simp only [transmit_cons, optionVal_some, zero_add]
    rfl
  have hgr2 : ((greedyAlg cap).step st₁.baseMem st₁.baseBuf []).2 = [p₁] := by
    rw [greedyAlg_step_snd]
    rfl
  have hfollow2 : followOptPost (st₁.algBuf ++ []) [] = [] :=
    followOptPost_eq_of_sublist (List.nil_sublist _)
  have htrig2 :
      st₁.predOptVal + optionVal (transmit []).1 >
        ρ * (st₁.algVal + optionVal (transmit (followOptPost (st₁.algBuf ++ []) [])).1) ∨
      st₁.baseVal + optionVal (transmit ((greedyAlg cap).step st₁.baseMem st₁.baseBuf []).2).1 >
        st₁.algVal + optionVal (transmit (followOptPost (st₁.algBuf ++ []) [])).1 := by
    right
    rw [hfollow2, hgr2, transmit_cons, transmit_nil, optionVal_some, optionVal_none]
    change M + K * M > M + 0
    nlinarith
  have hstep2 := frameworkStep_of_trigger (greedyAlg cap) ρ st₁ [] [] rfl htrig2
  dsimp only at hstep2
  have hgr_empty : ((greedyAlg cap).step (greedyAlg cap).initMem [] []).2 = [] := by
    rw [greedyAlg_step_snd]
    rfl
  have hrun :
      (generalizedFrameworkAlg cap opt (greedyAlg cap) ρ).run σ σhat =
        [p₀] :: [] :: List.replicate (cap - 1) [] := by
    rw [generalizedFrameworkAlg_run, hopt_σhat.1]
    dsimp only [σ]
    rw [frameworkRunAux_cons]
    simp only [List.headD_cons, List.tail_cons]
    rw [hstep1_eq]
    dsimp only
    rw [hrep_split, frameworkRunAux_cons]
    simp only [List.headD_cons, List.tail_cons]
    rw [hstep2]
    dsimp only
    rw [hgr_empty]
    set st₂ : FrameworkState (greedyAlg cap) :=
      { switched := true
        algBuf := (transmit []).2
        algMem := ((greedyAlg cap).step (greedyAlg cap).initMem [] []).1
        algVal := st₁.algVal + optionVal (transmit []).1
        baseBuf := (transmit ((greedyAlg cap).step st₁.baseMem st₁.baseBuf []).2).2
        baseMem := ((greedyAlg cap).step st₁.baseMem st₁.baseBuf []).1
        baseVal := st₁.baseVal +
          optionVal (transmit ((greedyAlg cap).step st₁.baseMem st₁.baseBuf []).2).1
        predOptVal := st₁.predOptVal + optionVal (transmit []).1 }
    have htail := (frameworkRunAux_of_switched (greedyAlg cap) ρ st₂
      (List.replicate (cap - 1) []) (List.replicate (cap - 1) []) rfl).2
    rw [htail]
    change [p₀] :: [] :: (greedyAlg cap).runFrom _ (transmit []).2
      (List.replicate (cap - 1) []) = _
    rw [transmit_nil, greedyAlg_runFrom_nil_replicate]
  have halg_val :
      scheduleVal ((generalizedFrameworkAlg cap opt (greedyAlg cap) ρ).run σ σhat) = M := by
    rw [hrun, scheduleVal_cons, scheduleVal_cons, transmit_cons, transmit_nil, optionVal_some,
      optionVal_none, scheduleVal_replicate_nil]
    change M + (0 + 0) = M
    ring
  exact ⟨hfl_σ, hfl_σhat, hdist_σ, hdist_σhat, halg_val, hopt_val⟩

/-- Refutation of the unbounded-value asymptotic robustness claim of Corollary 1
(`cor:generalized framework`, `main.tex:1498-1540`): although `Greedy` is unconditionally strictly
`2`-competitive (`greedy_strictly_two_competitive`), for every `cap ≥ 2`, every `opt`, every
`ρ ≥ 1`, and EVERY finite `c : ℝ`, `R(Greedy)` fails BOTH `limsup` and `liminf` asymptotic
`c`-robustness on general packet values. -/
theorem generalizedFramework_greedy_unbounded_asymptotic_robustness {cap : ℕ} (hcap : 2 ≤ cap)
    (opt : OptOracle cap) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    IsStrictlyCompetitive cap (greedyAlg cap) 2 ∧
      ∀ c : ℝ,
        ¬ IsAsymptoticallyRobustLimsup cap
            (generalizedFrameworkAlg cap opt (greedyAlg cap) ρ) c ∧
        ¬ IsAsymptoticallyRobustLiminf cap
            (generalizedFrameworkAlg cap opt (greedyAlg cap) ρ) c := by
  refine ⟨greedy_strictly_two_competitive cap, ?_⟩
  intro c
  constructor
  · intro hrob
    rw [isAsymptoticallyRobustLimsup_iff] at hrob
    rcases hrob 1 zero_lt_one with ⟨M, hM_pos, hbound⟩
    set K : ℝ := max c 0 + 2
    have hK : 0 < K := by linarith [le_max_right c 0]
    have hfam := generalizedFramework_greedy_delayed_switch_family hcap opt hρ hM_pos hK
    rcases hfam with ⟨hfl_σ, hfl_σhat, hdist_σ, hdist_σhat, halg, hopt⟩
    have hineq := hbound _ _ hfl_σ hfl_σhat hdist_σ hdist_σhat (by rw [halg])
    rw [hopt, halg, mul_div_cancel_right₀ _ (ne_of_gt hM_pos)] at hineq
    have hc : c ≤ max c 0 := le_max_left c 0
    linarith
  · intro hrob
    rw [isAsymptoticallyRobustLiminf_iff] at hrob
    rcases hrob with ⟨hc, hbound⟩
    have hε : 0 < 1 / (2 * c) := div_pos zero_lt_one (by linarith)
    rcases hbound (1 / (2 * c)) hε with ⟨M, hM⟩
    set M₀ : ℝ := max M 1
    have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hK : 0 < 2 * c := by linarith
    let p₀ : Packet := ⟨0, ⟨M₀, le_of_lt hM₀⟩⟩
    let p₁ : Packet := ⟨1, ⟨2 * c * M₀, le_of_lt (mul_pos hK hM₀)⟩⟩
    let σ : ArrivalSeq := [p₀, p₁] :: List.replicate cap []
    let σhat : ArrivalSeq := [p₀] :: List.replicate cap []
    have hfam := generalizedFramework_greedy_delayed_switch_family hcap opt hρ hM₀ hK
    rcases hfam with ⟨hfl_σ, hfl_σhat, hdist_σ, hdist_σhat, halg, hopt⟩
    have hopt_ge_M : M ≤ optVal cap [] σ := by
      rw [hopt]
      have h1 : M ≤ M₀ := le_max_left M 1
      nlinarith
    have hopt_pos : 0 < optVal cap [] σ := by
      rw [hopt]
      nlinarith
    have hineq := hM σ σhat hfl_σ hfl_σhat hdist_σ hdist_σhat hopt_ge_M hopt_pos
    rw [halg, hopt] at hineq
    have hhalf : 1 / c - 1 / (2 * c) = 1 / (2 * c) := by
      field_simp
      ring
    rw [hhalf, div_le_div_iff₀ (by linarith) (by nlinarith)] at hineq
    nlinarith

/-! ### Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness on intended-domain objects (`cap = 2`, `ρ = 3 / 2 ∈ [1, √3]`,
`canonicalOptOracle 2`, `V = 4`, concrete flushed distinct-packet instance with positive value,
and verified baseline algorithms `Greedy` and `PG(2 + √3)`). -/
theorem standing_hypotheses_nonvacuous :
    ∃ (cap : ℕ) (ρ V : ℝ) (opt : OptOracle cap) (σ : ArrivalSeq),
      2 ≤ cap ∧ 1 ≤ ρ ∧ ρ ≤ Real.sqrt 3 ∧ 0 ≤ V ∧
      IsFlushed cap σ ∧ HasDistinctPackets σ ∧ BoundedValues V σ ∧
      0 < scheduleVal (opt.schedule σ) ∧
      IsStrictlyCompetitive cap (greedyAlg cap) 2 ∧
      IsStrictlyCompetitive cap (pgAlg cap pgBeta) (1 + Real.sqrt 3) := by
  let p₀ : Packet := ⟨0, ⟨1, by norm_num⟩⟩
  let p₁ : Packet := ⟨1, ⟨4, by norm_num⟩⟩
  let σ : ArrivalSeq := [p₀, p₁] :: List.replicate 2 []
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hρ_le : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by nlinarith
  have hopt := optSchedule_two_packets (le_rfl : 2 ≤ 2) (canonicalOptOracle 2) p₀ p₁
    (by change (0 : ℝ) < 1; norm_num) (by change (0 : ℝ) < 4; norm_num)
  refine ⟨2, 3 / 2, 4, canonicalOptOracle 2, σ, le_rfl, by norm_num, hρ_le, by norm_num,
    isFlushed_iff.mpr ⟨[[p₀, p₁]], rfl⟩, ?_, ?_, ?_,
    greedy_strictly_two_competitive 2, pg_sqrt3_param_strictly_competitive 2⟩
  · rw [hasDistinctPackets_iff]
    simp [σ, p₀, p₁]
  · rw [boundedValues_iff]
    intro arr harr p hp
    rcases List.mem_cons.mp harr with rfl | hrep
    · rcases List.mem_cons.mp hp with rfl | hp'
      · change (1 : ℝ) ≤ 4; norm_num
      · simp only [List.mem_singleton] at hp'
        subst hp'
        exact le_rfl
    · have hnil := List.eq_of_mem_replicate hrep
      subst hnil
      cases hp
  · rw [(canonicalOptOracle 2).optimal σ, hopt.2]
    change (0 : ℝ) < 1 + 4
    norm_num

end Papers.arxiv_2604_26349

end
