module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Fu, Yumei Huo, Hairong Zhao, "Streaming
   Algorithms for Multitasking Scheduling with Shared Processing", arXiv:2204.01970,
   https://arxiv.org/abs/2204.01970. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01970.SmallSched
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1: Linear-Time Approximation Scheme (Section 2.1)

Formalizes Algorithm 1 (`main.tex:199-233`) and its analysis in `arXiv:2204.01970`:

* **Lemma 1** (`lemma_approx_scheme_error_ratio`, `main.tex:236-238`): Algorithm 1 outputs a
  $(1+\epsilon)$-approximation for $P_m \mid \text{share}, e_{i,k} \ge e_0 \text{ for } i \le m_1
  \mid C_{\max}$.
* **Lemma 2** (`lemma_approx_scheme_time`, `main.tex:289-296`): Algorithm 1 runs in time
  $O(n + \tilde{n} + t_1(m, m_1, \tilde{n}, \epsilon, e_0))$, which is linear $O(n + \tilde{n})$
  when $m$ (with $m_1, e_0, \epsilon$) is constant.
* **Theorem 3** (`theorem_approx_scheme_linear`, `main.tex:340-344`): $(1+\epsilon)$-approximation
  scheme running in $O(n + \tilde{n})$ time for constant $m$.

Also exports reusable Step 2 / `t1Bound` dominance lemmas shared by the streaming algorithms in
Sections 2.2–2.4.

## Main definitions

* `alg1AssignT`: timed Algorithm 1 returning a machine assignment list in `TimeM ℕ`.
* `alg1Schedule`: valid schedule constructed from `alg1AssignT` via `contiguousSchedule`.

## Main results

* `step2_dfs_correct`: reusable Step 2 soundness and `t ≤ (1 + ε/2) C_max*` theorem.
* `lemma_approx_scheme_error_ratio` (Lemma 1).
* `lemma_approx_scheme_time` (Lemma 2).
* `theorem_approx_scheme_linear` (Theorem 3).
-/

public section

namespace Papers.arxiv_2204_01970

open Finset
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.Scheduling (load)

/-! ### Dominance bounds on `t1Bound` and `largeList` cardinality -/

/-- `n ^ 2 ≤ 2 ^ n` for all `n ≥ 4`. -/
theorem nat_sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 4 ≤ k
    · have hih := ih hk
      rw [pow_succ]
      have h1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
      have h2 : 2 * k + 1 ≤ k * k := by nlinarith
      omega
    · have hk4 : k = 3 := by omega
      subst hk4; decide

/-- When `m ≥ 2`, `4 ≤ N₀ * (γ₀ + 1)`. -/
theorem four_le_nZero_mul_gammaZero_add_one {m m₁ : ℕ} {e₀ ε : ℝ}
    (hm2 : 2 ≤ m) (hm₁ : 0 < m₁)
    (he₀ : 0 < e₀) (he₀1 : e₀ ≤ 1) (hε : 0 < ε) (hε1 : ε < 1) :
    4 ≤ nZero m m₁ e₀ ε * (gammaZero m m₁ e₀ ε + 1) := by
  have hN0 : 4 ≤ nZero m m₁ e₀ ε := by
    have hdiv := div_le_nZero m m₁ e₀ ε
    have hge : (4 : ℝ) ≤ ((m : ℝ) * ((m + m₁ - 1 : ℕ) : ℝ)) / ((ε / 4) * e₀ * (m₁ : ℝ)) := by
      have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm₁
      rw [le_div_iff₀ (by positivity)]
      have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hsum : (m₁ : ℝ) ≤ ((m + m₁ - 1 : ℕ) : ℝ) := by
        have : m₁ ≤ m + m₁ - 1 := by omega
        exact_mod_cast this
      have hεe : ε * e₀ ≤ 1 := by nlinarith
      nlinarith
    have h4 : (4 : ℝ) ≤ (nZero m m₁ e₀ ε : ℝ) := hge.trans hdiv
    exact_mod_cast h4
  have hG1 : 1 ≤ gammaZero m m₁ e₀ ε + 1 := Nat.succ_le_succ (Nat.zero_le _)
  nlinarith

/-- Lower bound `24 * m * m ^ exp ≤ t1Bound` valid for all `m ≥ 1`. -/
theorem t1Bound_lower {m : ℕ} (cfg : MachineConfig m) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    24 * (m : ℝ) *
      (m : ℝ) ^ (36 * (m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
        Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀ * (cfg.m₁ : ℝ)))) ≤
    t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ := by
  rw [t1Bound_eq]
  have hm_pos : 0 < m := cfg.m_pos
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hme_ge1 : (1 : ℝ) ≤ (m : ℝ) / cfg.e₀ := by
    rw [one_le_div cfg.e₀_pos]; linarith [cfg.e₀_le_one]
  have hL_ge : (4 : ℝ) ≤ Real.logb 2 (3 / ε * Real.log ((m : ℝ) / cfg.e₀) + 4) + 4 := by
    have hlog1 : 0 ≤ Real.log ((m : ℝ) / cfg.e₀) := Real.log_nonneg hme_ge1
    have harg : (1 : ℝ) ≤ 3 / ε * Real.log ((m : ℝ) / cfg.e₀) + 4 := by
      have : 0 ≤ 3 / ε * Real.log ((m : ℝ) / cfg.e₀) := by positivity
      linarith
    linarith [Real.logb_nonneg (b := 2) (by norm_num) harg]
  have hS_ge : 6 * (m : ℝ) ≤
      ∑ i : Fin m, (Real.logb 2 (((cfg.machines i).segments.length : ℝ) + 2) + 6) := by
    have hterm : ∀ i : Fin m,
        (6 : ℝ) ≤ Real.logb 2 (((cfg.machines i).segments.length : ℝ) + 2) + 6 := fun i => by
      have harg : (1 : ℝ) ≤ ((cfg.machines i).segments.length : ℝ) + 2 := by
        linarith [Nat.cast_nonneg (α := ℝ) (cfg.machines i).segments.length]
      linarith [Real.logb_nonneg (b := 2) (by norm_num) harg]
    calc 6 * (m : ℝ) = ∑ _i : Fin m, (6 : ℝ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i
  have hpow_nn : (0 : ℝ) ≤
      (m : ℝ) ^ (36 * (m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
        Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀ * (cfg.m₁ : ℝ)))) := by
    exact Real.rpow_nonneg (by positivity) _
  have hprod : 4 * (6 * (m : ℝ)) ≤
      (Real.logb 2 (3 / ε * Real.log ((m : ℝ) / cfg.e₀) + 4) + 4) *
        (∑ i : Fin m, (Real.logb 2 (((cfg.machines i).segments.length : ℝ) + 2) + 6)) :=
    mul_le_mul hL_ge hS_ge (by positivity) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hprod hpow_nn
  linarith

/-- Lower bound `24 * m ≤ t1Bound` valid for all `m ≥ 1`. -/
theorem mul_m_le_t1Bound {m : ℕ} (cfg : MachineConfig m) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    24 * (m : ℝ) ≤
      t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast cfg.m_pos
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast cfg.m_pos
  have he₀ : 0 < cfg.e₀ := cfg.e₀_pos
  have hexp_nn : 0 ≤ 36 * (m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
      Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀ * (cfg.m₁ : ℝ))) := by
    have hm₁_pos : (0 : ℝ) < (cfg.m₁ : ℝ) := by exact_mod_cast cfg.m₁_pos
    have hm₁_le : (cfg.m₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast cfg.m₁_le
    have hεe : ε * cfg.e₀ ≤ 1 := by nlinarith [cfg.e₀_le_one]
    have harg : (1 : ℝ) ≤ 2 * (m : ℝ) / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) := by
      rw [one_le_div (by positivity)]; nlinarith
    have hlog : 0 ≤ Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀ * (cfg.m₁ : ℝ))) :=
      Real.logb_nonneg (by norm_num) harg
    positivity
  have hpow_ge1 : (1 : ℝ) ≤
      (m : ℝ) ^ (36 * (m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
        Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀ * (cfg.m₁ : ℝ)))) :=
    Real.one_le_rpow hm_ge1 hexp_nn
  have hlow := t1Bound_lower cfg hε hε1
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- For `m ≥ 2`, `((N₀ * (γ₀ + 1)) : ℝ) ^ 2 ≤ m ^ exp`, so both `N₀ * (γ₀ + 1)` and its square
are absorbed into `t1Bound`. -/
theorem nZero_gammaZero_sq_le_t1Bound {m : ℕ} (cfg : MachineConfig m) (hm2 : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ((nZero m cfg.m₁ cfg.e₀ ε * (gammaZero m cfg.m₁ cfg.e₀ ε + 1) : ℕ) : ℝ) ^ 2 ≤
      t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ := by
  set r : ℕ := nZero m cfg.m₁ cfg.e₀ ε * (gammaZero m cfg.m₁ cfg.e₀ ε + 1)
  have hr4 : 4 ≤ r := four_le_nZero_mul_gammaZero_add_one hm2 cfg.m₁_pos
    cfg.e₀_pos cfg.e₀_le_one hε hε1
  have hsq : r * r ≤ 2 ^ r := nat_sq_le_two_pow hr4
  have h2m : (2 : ℝ) ^ r ≤ (m : ℝ) ^ r := by
    have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    exact pow_le_pow_left₀ (by norm_num) hm2R r
  have hpow_exp : (m : ℝ) ^ r ≤
      (m : ℝ) ^ (36 * (m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
        Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀ * (cfg.m₁ : ℝ)))) := by
    rw [← Real.rpow_natCast]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast cfg.m_pos
    refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
    have hrR : (r : ℝ) =
        (nZero m cfg.m₁ cfg.e₀ ε : ℝ) * ((gammaZero m cfg.m₁ cfg.e₀ ε : ℝ) + 1) := by
      dsimp only [r]; push_cast; ring
    rw [hrR]
    exact nZero_mul_gammaZero_add_one_le cfg.m₁_pos cfg.m₁_le cfg.e₀_pos cfg.e₀_le_one hε hε1
  have hsqR : ((r : ℝ) ^ 2) ≤ (2 : ℝ) ^ r := by
    rw [sq]; exact_mod_cast hsq
  have hlow := t1Bound_lower cfg hε hε1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast cfg.m_pos
  have hpow_nn : (0 : ℝ) ≤ (m : ℝ) ^ r := by positivity
  nlinarith

/-- For `m ≥ 2`, `(N₀ * (γ₀ + 1) : ℝ) ≤ t1Bound` and `(γ₀ + 1 : ℝ) ≤ t1Bound`. -/
theorem nZero_gammaZero_le_t1Bound {m : ℕ} (cfg : MachineConfig m) (hm2 : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ((nZero m cfg.m₁ cfg.e₀ ε * (gammaZero m cfg.m₁ cfg.e₀ ε + 1) : ℕ) : ℝ) ≤
      t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ := by
  have hsq := nZero_gammaZero_sq_le_t1Bound cfg hm2 hε hε1
  have hr4 : 4 ≤ nZero m cfg.m₁ cfg.e₀ ε * (gammaZero m cfg.m₁ cfg.e₀ ε + 1) :=
    four_le_nZero_mul_gammaZero_add_one hm2 cfg.m₁_pos cfg.e₀_pos cfg.e₀_le_one hε hε1
  have hr1 : (1 : ℝ) ≤ ((nZero m cfg.m₁ cfg.e₀ ε * (gammaZero m cfg.m₁ cfg.e₀ ε + 1) : ℕ) : ℝ) := by
    have : 1 ≤ nZero m cfg.m₁ cfg.e₀ ε * (gammaZero m cfg.m₁ cfg.e₀ ε + 1) := by omega
    exact_mod_cast this
  nlinarith

/-- Any list of positive jobs bounded by `2^(q₀ + γ₀ + 1)` has at most `N₀ * (γ₀ + 1)` large jobs
above threshold `2^(q₀ + k_L + 1)` where `k_L = findLargestIdx N₀ counts γ₀`. -/
theorem largeJobs_filter_length_le (N₀ γ₀ : ℕ) (q₀ : ℤ) (jobs : List ℝ)
    (hpos : ∀ x ∈ jobs, 0 < x)
    (hhi : ∀ x ∈ jobs, x ≤ (2 : ℝ) ^ (q₀ + (γ₀ : ℤ) + 1)) :
    let counts : ℕ → ℕ := fun k => (jobs.filter fun x => groupIndex q₀ x == (k : ℤ)).length
    let kL := findLargestIdx N₀ counts γ₀
    (jobs.filter fun x => decide ((2 : ℝ) ^ (q₀ + kL + 1) < x)).length ≤ N₀ * (γ₀ + 1) := by
  intro counts kL
  have hspec := findLargestIdx_spec N₀ counts γ₀
  rcases hspec with ⟨hkL_ge, _, _, hlt_N0⟩
  have hdecomp : ∀ (l : List ℝ),
      (∀ x ∈ l, 0 < x) → (∀ x ∈ l, x ≤ (2 : ℝ) ^ (q₀ + (γ₀ : ℤ) + 1)) →
      (l.filter fun x => decide ((2 : ℝ) ^ (q₀ + kL + 1) < x)).length =
      ∑ k ∈ (Finset.range (γ₀ + 1)).filter (fun k : ℕ => kL < (k : ℤ)),
        (l.filter fun x => groupIndex q₀ x == (k : ℤ)).length := by
    intro l hlpos hlhi
    induction l with
    | nil => simp
    | cons a tl ihl =>
      have hapos : 0 < a := hlpos a (by simp)
      have hahi : a ≤ (2 : ℝ) ^ (q₀ + (γ₀ : ℤ) + 1) := hlhi a (by simp)
      have hrec := ihl (fun x hx => hlpos x (by simp [hx])) (fun x hx => hlhi x (by simp [hx]))
      simp only [List.filter_cons]
      by_cases hgt : (2 : ℝ) ^ (q₀ + kL + 1) < a
      · have hdec : decide ((2 : ℝ) ^ (q₀ + kL + 1) < a) = true := decide_eq_true hgt
        simp only [hdec, ↓reduceIte, List.length_cons, hrec]
        have hgi_gt : kL < groupIndex q₀ a := (lt_groupIndex_iff hkL_ge hapos).2 hgt
        have hgi_bounds := groupIndex_bounds hapos hahi
        have hgi_nn : 0 ≤ groupIndex q₀ a := by omega
        set ka : ℕ := (groupIndex q₀ a).toNat
        have hka_eq : (ka : ℤ) = groupIndex q₀ a := Int.toNat_of_nonneg hgi_nn
        have hka_mem : ka ∈ (Finset.range (γ₀ + 1)).filter (fun k : ℕ => kL < (k : ℤ)) := by
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        have hstep : ∀ k ∈ (Finset.range (γ₀ + 1)).filter (fun k : ℕ => kL < (k : ℤ)),
            (if (groupIndex q₀ a == (k : ℤ)) = true then
              a :: tl.filter fun x => groupIndex q₀ x == (k : ℤ)
            else tl.filter fun x => groupIndex q₀ x == (k : ℤ)).length =
            (tl.filter fun x => groupIndex q₀ x == (k : ℤ)).length +
              if k = ka then 1 else 0 := by
          intro k _
          by_cases hk : k = ka
          · subst hk
            have heq : (groupIndex q₀ a == (ka : ℤ)) = true := beq_iff_eq.2 hka_eq.symm
            simp [heq]
          · have hne : (groupIndex q₀ a == (k : ℤ)) = false :=
              beq_eq_false_iff_ne.2 (fun h => hk (by omega))
            simp [hne, hk]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq' _ ka]
        simp [hka_mem]
      · have hdec : decide ((2 : ℝ) ^ (q₀ + kL + 1) < a) = false := decide_eq_false hgt
        simp only [hdec, Bool.false_eq_true, ↓reduceIte, hrec]
        have hgi_le : groupIndex q₀ a ≤ kL := by
          by_contra hc
          push Not at hc
          exact hgt ((lt_groupIndex_iff hkL_ge hapos).1 hc)
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkl : kL < (k : ℤ) := (Finset.mem_filter.1 hk).2
        have hne : (groupIndex q₀ a == (k : ℤ)) = false :=
          beq_eq_false_iff_ne.2 (by omega)
        simp [hne]
  rw [hdecomp jobs hpos hhi]
  calc ∑ k ∈ (Finset.range (γ₀ + 1)).filter (fun k : ℕ => kL < (k : ℤ)), counts k
      ≤ ∑ _k ∈ (Finset.range (γ₀ + 1)).filter (fun k : ℕ => kL < (k : ℤ)), N₀ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hmem := Finset.mem_filter.1 hk
        have hk_le : k ≤ γ₀ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hmem.1)
        exact le_of_lt (hlt_N0 k hmem.2 hk_le)
    _ = ((Finset.range (γ₀ + 1)).filter (fun k : ℕ => kL < (k : ℤ))).card * N₀ := by
        simp [smul_eq_mul]
    _ ≤ (Finset.range (γ₀ + 1)).card * N₀ :=
        Nat.mul_le_mul_right N₀ (Finset.card_filter_le _ _)
    _ = N₀ * (γ₀ + 1) := by rw [Finset.card_range, Nat.mul_comm]

/-! ### Reusable Step 2 soundness and approximation theorem -/

/-- Exact load identity: when `largeAssign` aligns with a strictly sorted `largeList` of valid
job entries `(j, p j)`, `largeListLoad largeList largeAssign i` equals the sum of `p j` over
`j` with `(j, i) ∈ largeAssign`. -/
theorem largeListLoad_eq_filter_sum {m n : ℕ} (p : Fin n → ℝ)
    (largeList : List (ℕ × ℝ)) (largeAssign : List (ℕ × Fin m))
    (hids : largeAssign.map Prod.fst = largeList.map Prod.fst)
    (hsorted : (largeList.map Prod.fst).Pairwise (· < ·))
    (hmemL : ∀ x ∈ largeList, ∃ h : x.1 < n, x.2 = p ⟨x.1, h⟩) (i : Fin m) :
    largeListLoad largeList largeAssign i =
      ∑ j : Fin n with (j.val, i) ∈ largeAssign, p j := by
  induction largeList generalizing largeAssign with
  | nil =>
    cases largeAssign with
    | nil => simp [largeListLoad_nil]
    | cons _ _ => simp at hids
  | cons hdL tlL ih =>
    cases largeAssign with
    | nil => simp at hids
    | cons hdA tlA =>
      rcases hdL with ⟨jL, pj⟩
      rcases hdA with ⟨jA, mi⟩
      simp only [List.map_cons, List.cons.injEq] at hids
      rcases hids with ⟨rfl, hids_tl⟩
      have hcons := hsorted
      rw [List.map_cons, List.pairwise_cons] at hcons
      have hrec := ih tlA hids_tl hcons.2 (fun x hx => hmemL x (by simp [hx]))
      obtain ⟨hjL_lt, hpj_eq⟩ := hmemL (jA, pj) (by simp)
      dsimp only at hpj_eq
      let jFin : Fin n := ⟨jA, hjL_lt⟩
      have hnot_tlA : ∀ k : Fin m, (jA, k) ∉ tlA := by
        intro k hk
        have hmem_fst : jA ∈ tlA.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hk
        rw [hids_tl] at hmem_fst
        have hlt := hcons.1 jA hmem_fst
        omega
      rw [largeListLoad_cons, hrec]
      by_cases hmi : mi = i
      · subst hmi
        have hfilt : (univ.filter fun j : Fin n => (j.val, mi) ∈ (jA, mi) :: tlA) =
            insert jFin (univ.filter fun j : Fin n => (j.val, mi) ∈ tlA) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            List.mem_cons, Prod.mk.injEq, and_true, jFin, Fin.ext_iff]
        rw [ite_eq_left rfl, hfilt, Finset.sum_insert, hpj_eq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, jFin]
        exact hnot_tlA mi
      · have hfilt : (univ.filter fun j : Fin n => (j.val, i) ∈ (jA, mi) :: tlA) =
            (univ.filter fun j : Fin n => (j.val, i) ∈ tlA) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, Prod.mk.injEq]
          exact ⟨fun h => h.resolve_left (fun h' => hmi h'.2.symm), Or.inr⟩
        rw [ite_eq_right hmi, zero_add, hfilt]

/-- On any schedule `σ : Fin n → Fin m`, `largeListLoad` of `largeList` under `σ` is bounded by
total machine load `load p σ i`. -/
theorem largeListLoad_le_load {m n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (largeList : List (ℕ × ℝ))
    (hsorted : (largeList.map Prod.fst).Pairwise (· < ·))
    (hmemL : ∀ x ∈ largeList, ∃ h : x.1 < n, x.2 = p ⟨x.1, h⟩)
    (σ : Fin n → Fin m) (i : Fin m) :
    let σNat : ℕ → Fin m := fun j => if h : j < n then σ ⟨j, h⟩ else i
    largeListLoad largeList (largeList.map fun x => (x.1, σNat x.1)) i ≤ load p σ i := by
  intro σNat
  have hids : (largeList.map fun x => (x.1, σNat x.1)).map Prod.fst = largeList.map Prod.fst := by
    simp [List.map_map]
  rw [largeListLoad_eq_filter_sum p largeList _ hids hsorted hmemL i,
    Cslib.Algorithms.Lean.Scheduling.load_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hp j)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map] at hj ⊢
  obtain ⟨x, _, hx⟩ := hj
  have hx1 : x.1 = j.val := (Prod.mk.inj hx).1
  have hx2 : σNat x.1 = i := (Prod.mk.inj hx).2
  rw [hx1] at hx2
  simpa [σNat, j.isLt] using hx2

/-- Reusable Step 2 theorem (shared by Algorithms 1, 2, Corollary 6, and Algorithm 3):
given any strictly sorted list `largeList` of valid entries from `p : Fin n → ℝ`, Step 2 DFS
returns `some (asgn, t)` satisfying conditions (a), (b) and `t ≤ (1 + ε/2) * optMakespan cfg p`. -/
theorem step2_dfs_correct {m n : ℕ} [NeZero n] (cfg : MachineConfig m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) {ε : ℝ} (hε : 0 < ε)
    (largeList : List (ℕ × ℝ))
    (hsorted : (largeList.map Prod.fst).Pairwise (· < ·))
    (hmemL : ∀ x ∈ largeList, ∃ h : x.1 < n, x.2 = p ⟨x.1, h⟩) :
    let totalP : ℝ := ∑ j : Fin n, p j
    let lb : ℝ := totalP / (m : ℝ)
    let X : ℕ := gridMax m cfg.e₀ ε
    ∃ (asgn : List (ℕ × Fin m)) (t : ℝ),
      (searchLargeAssignmentsDFST (buildConfigTablesT cfg).ret
        totalP lb ε X largeList (fun _ => 0)).ret = some (asgn, t) ∧
      asgn.map Prod.fst = largeList.map Prod.fst ∧
      0 ≤ t ∧
      totalP ≤ cfg.totalCapacity t ∧
      (∀ i : Fin m, largeListLoad largeList asgn i ≤ (cfg.machines i).capacity t) ∧
      t ≤ (1 + ε / 2) * optMakespan cfg p := by
  intro totalP lb X
  have hp_nn : ∀ j, 0 ≤ p j := fun j => le_of_lt (hp j)
  have htotalP_nn : 0 ≤ totalP := Finset.sum_nonneg fun j _ => hp_nn j
  have hlb_nn : 0 ≤ lb := div_nonneg htotalP_nn (Nat.cast_nonneg _)
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast cfg.m_pos
  have hopt_ge_lb : lb ≤ optMakespan cfg p := by
    rw [div_le_iff₀ hm_posR]
    have hsum := sum_le_mul_optMakespan cfg hp_nn
    linarith
  have hopt_le_ub : optMakespan cfg p ≤ gridTime lb ε X := by
    have h1 := optMakespan_le_div_e₀ cfg hp_nn
    have h2 := div_e₀_le_gridTime_gridMax cfg.m_pos cfg.e₀_pos hε htotalP_nn
    exact h1.trans h2
  obtain ⟨Sopt, hSopt_mk⟩ := exists_validSchedule_optMakespan cfg hp_nn
  let i0 : Fin m := ⟨0, cfg.m_pos⟩
  let σNat : ℕ → Fin m := fun j => if h : j < n then Sopt.assign ⟨j, h⟩ else i0
  have hA_opt : totalP ≤ cfg.totalCapacity (optMakespan cfg p) := by
    rw [cfg.totalCapacity_eq]
    calc ∑ j : Fin n, p j
        = ∑ i : Fin m, load p Sopt.assign i :=
          (Cslib.Algorithms.Lean.Scheduling.sum_load p Sopt.assign).symm
      _ ≤ ∑ i : Fin m, (cfg.machines i).capacity Sopt.makespan :=
          Finset.sum_le_sum fun i _ => Sopt.load_le_capacity_makespan i
      _ = ∑ i : Fin m, (cfg.machines i).capacity (optMakespan cfg p) := by rw [hSopt_mk]
  have hAi_opt : ∀ i : Fin m,
      (0 : ℝ) + largeListLoad largeList (largeList.map fun x => (x.1, σNat x.1)) i ≤
        (cfg.machines i).capacity (optMakespan cfg p) := by
    intro i
    rw [zero_add]
    have h1 : largeListLoad largeList (largeList.map fun x => (x.1, σNat x.1)) i ≤
        load p Sopt.assign i := by
      have hcongr : (largeList.map fun x => (x.1, σNat x.1)) =
          (largeList.map fun x => (x.1, if h : x.1 < n then Sopt.assign ⟨x.1, h⟩ else i)) := by
        refine List.map_congr_left fun x hx => ?_
        obtain ⟨hxlt, _⟩ := hmemL x hx
        simp [σNat, hxlt]
      rw [hcongr]
      exact largeListLoad_le_load p hp_nn largeList hsorted hmemL Sopt.assign i
    have h2 : load p Sopt.assign i ≤ (cfg.machines i).capacity (optMakespan cfg p) := by
      rw [← hSopt_mk]; exact Sopt.load_le_capacity_makespan i
    exact h1.trans h2
  have hspec := searchLargeAssignmentsDFST_spec cfg totalP hlb_nn hε X largeList (fun _ => 0)
  obtain ⟨asgn, t, hret, htle⟩ := hspec.2.1 σNat (optMakespan cfg p) hopt_ge_lb hopt_le_ub
    hA_opt hAi_opt
  rcases hspec.1 asgn t hret with ⟨hids, ht0, hAt, hAit⟩
  exact ⟨asgn, t, hret, hids, ht0, hAt, fun i => by simpa using hAit i, htle⟩

/-! ### Timed Step 1 and Step 3 helpers -/

/-- Scan a list of processing times to compute `(sum, max)` in `≤ 2 * n + 1` time. -/
noncomputable def scanSumMaxT : List ℝ → TimeM ℕ (ℝ × ℝ)
  | [] => ⟨(0, 0), 1⟩
  | pj :: rest => do
    let r ← scanSumMaxT rest
    ⟨(pj + r.1, max pj r.2), 2⟩

private theorem scanSumMaxT_ret (jobs : List ℝ) :
    (scanSumMaxT jobs).ret = (jobs.sum, jobs.foldr max 0) := by
  induction jobs with
  | nil => rfl
  | cons pj rest ih =>
    simp [scanSumMaxT, ih]

private theorem scanSumMaxT_time_le (jobs : List ℝ) :
    (scanSumMaxT jobs).time ≤ 2 * jobs.length + 1 := by
  induction jobs with
  | nil => simp [scanSumMaxT]
  | cons pj rest ih =>
    simp only [scanSumMaxT, TimeM.time_bind, List.length_cons]
    omega

/-- For `p : Fin n → ℝ` with `n > 0` and `p > 0`, `List.foldr max 0 (List.ofFn p)` equals
`Finset.univ.sup' univ_nonempty p`. -/
theorem foldr_max_ofFn_eq_sup' {n : ℕ} [NeZero n] (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) :
    (List.ofFn p).foldr max 0 = univ.sup' univ_nonempty p := by
  apply le_antisymm
  · suffices ∀ (l : List ℝ), (∀ x ∈ l, x ≤ univ.sup' univ_nonempty p) →
        l.foldr max 0 ≤ univ.sup' univ_nonempty p by
      refine this (List.ofFn p) fun x hx => ?_
      rw [List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      exact le_sup' p (mem_univ j)
    intro l hl
    induction l with
    | nil =>
      exact le_of_lt (lt_of_lt_of_le (hp ⟨0, NeZero.pos n⟩) (le_sup' p (mem_univ _)))
    | cons a tl ihl =>
      simp only [List.foldr_cons]
      exact max_le (hl a (by simp)) (ihl fun x hx => hl x (by simp [hx]))
  · refine Finset.sup'_le _ _ fun j _ => ?_
    have hmem : p j ∈ List.ofFn p := List.mem_ofFn.2 ⟨j, rfl⟩
    suffices ∀ (l : List ℝ) (x : ℝ), x ∈ l → x ≤ l.foldr max 0 from this _ _ hmem
    intro l x hx
    induction l with
    | nil => cases hx
    | cons a tl ihl =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.1 hx with rfl | htl
      · exact le_max_left _ _
      · exact (ihl htl).trans (le_max_right _ _)

/-- `(List.ofFn p).sum = ∑ j : Fin n, p j`. -/
theorem sum_ofFn_eq {n : ℕ} (p : Fin n → ℝ) :
    (List.ofFn p).sum = ∑ j : Fin n, p j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

/-- Count jobs falling into each group `H_0, ..., H_{γ₀}` in one linear scan (`≤ 2n + 1` ticks). -/
noncomputable def countGroupsAuxT (q₀ : ℤ) (counts : Array ℕ) : List ℝ → TimeM ℕ (Array ℕ)
  | [] => ⟨counts, 1⟩
  | pj :: rest =>
    let k := groupIndex q₀ pj
    let counts' :=
      if 0 ≤ k then
        if hlt : k.toNat < counts.size then
          counts.set k.toNat (counts[k.toNat] + 1) hlt
        else counts
      else counts
    do
      let tail ← countGroupsAuxT q₀ counts' rest
      ⟨tail, 2⟩

private theorem countGroupsAuxT_size (q₀ : ℤ) (counts : Array ℕ) (jobs : List ℝ) :
    (countGroupsAuxT q₀ counts jobs).ret.size = counts.size := by
  induction jobs generalizing counts with
  | nil => rfl
  | cons pj rest ih =>
    simp only [countGroupsAuxT, TimeM.ret_bind]
    rw [ih]
    split_ifs <;> simp

private theorem countGroupsAuxT_spec (q₀ : ℤ) (counts : Array ℕ) (jobs : List ℝ) :
    let r := countGroupsAuxT q₀ counts jobs
    r.time ≤ 2 * jobs.length + 1 ∧
    ∀ (idx : ℕ) (hidx : idx < counts.size),
      r.ret[idx]'(by rw [countGroupsAuxT_size]; exact hidx) =
        counts[idx] + (jobs.filter fun x => groupIndex q₀ x == (idx : ℤ)).length := by
  induction jobs generalizing counts with
  | nil =>
    exact ⟨by simp [countGroupsAuxT], fun idx hidx => by simp [countGroupsAuxT]⟩
  | cons pj rest ih =>
    let k := groupIndex q₀ pj
    let counts' :=
      if 0 ≤ k then
        if hlt : k.toNat < counts.size then
          counts.set k.toNat (counts[k.toNat] + 1) hlt
        else counts
      else counts
    have hsz' : counts'.size = counts.size := by
      dsimp only [counts']
      split_ifs <;> simp
    have hget' : ∀ (idx : ℕ) (hidx : idx < counts.size),
        counts'[idx]'(by omega) =
          counts[idx] + if (k == (idx : ℤ)) = true then 1 else 0 := by
      intro idx hidx
      by_cases h0 : 0 ≤ k
      · by_cases hlt : k.toNat < counts.size
        · by_cases heq : k.toNat = idx
          · have hk_eq : k = (idx : ℤ) := by omega
            have hbeq : (k == (idx : ℤ)) = true := beq_iff_eq.2 hk_eq
            simp only [counts', h0, ↓reduceIte, heq, hidx, ↓reduceDIte,
              Array.getElem_set_self, hbeq]
          · have hne : k ≠ (idx : ℤ) := by omega
            simp only [counts', h0, ↓reduceIte, hlt, ↓reduceDIte, Array.getElem_set, heq,
              beq_eq_false_iff_ne.2 hne, Bool.false_eq_true, add_zero]
        · have hne : k ≠ (idx : ℤ) := by omega
          simp only [counts', h0, ↓reduceIte, hlt, ↓reduceDIte,
            beq_eq_false_iff_ne.2 hne, Bool.false_eq_true, add_zero]
      · have hne : k ≠ (idx : ℤ) := by omega
        simp only [counts', h0, ↓reduceIte,
          beq_eq_false_iff_ne.2 hne, Bool.false_eq_true, add_zero]
    rcases ih counts' with ⟨htime_r, hget_r⟩
    have htime_goal : (countGroupsAuxT q₀ counts (pj :: rest)).time =
        (countGroupsAuxT q₀ counts' rest).time + 2 := rfl
    have hret_goal : (countGroupsAuxT q₀ counts (pj :: rest)).ret =
        (countGroupsAuxT q₀ counts' rest).ret := rfl
    refine ⟨by rw [htime_goal, List.length_cons]; omega, fun idx hidx => ?_⟩
    have hrec := hget_r idx (by omega)
    have hlhs : (countGroupsAuxT q₀ counts (pj :: rest)).ret[idx]'(by
        rw [countGroupsAuxT_size]; exact hidx) =
        (countGroupsAuxT q₀ counts' rest).ret[idx]'(by
          rw [countGroupsAuxT_size]; omega) := by
      simp only [hret_goal]
    have hget_idx := hget' idx hidx
    dsimp only [k] at hget_idx
    rw [hlhs, hrec, hget_idx]
    simp only [List.filter_cons]
    by_cases hbeq : (groupIndex q₀ pj == (idx : ℤ)) = true
    · simp only [hbeq, ↓reduceIte, List.length_cons]
      omega
    · have hbf : (groupIndex q₀ pj == (idx : ℤ)) = false := Bool.eq_false_iff.2 hbeq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, add_zero]

/-- Timed scan of group counts `counts[0..M]` returning `findLargestIdx N₀ (counts.getD · 0) M`
in `≤ M + 2` ticks. -/
def findLargestIdxArrT (N₀ : ℕ) (counts : Array ℕ) : ℕ → TimeM ℕ ℤ
  | 0 => ⟨if N₀ ≤ counts.getD 0 0 then 0 else -1, 1⟩
  | k + 1 =>
    if N₀ ≤ counts.getD (k + 1) 0 then
      ⟨(k + 1 : ℤ), 1⟩
    else do
      let r ← findLargestIdxArrT N₀ counts k
      ⟨r, 1⟩

private theorem findLargestIdxArrT_spec (N₀ : ℕ) (counts : Array ℕ) (M : ℕ) :
    (findLargestIdxArrT N₀ counts M).ret =
      findLargestIdx N₀ (fun k => counts.getD k 0) M ∧
    (findLargestIdxArrT N₀ counts M).time ≤ M + 1 := by
  induction M with
  | zero =>
    rw [findLargestIdx_zero]
    exact ⟨rfl, by simp [findLargestIdxArrT]⟩
  | succ k ih =>
    simp only [findLargestIdxArrT]
    rw [findLargestIdx_succ]
    by_cases h : N₀ ≤ counts.getD (k + 1) 0
    · rw [ite_eq_left h, ite_eq_left h]
      dsimp only
      exact ⟨rfl, by omega⟩
    · rw [ite_eq_right h, ite_eq_right h]
      simp only [TimeM.ret_bind, TimeM.time_bind]
      exact ⟨ih.1, by omega⟩

/-- Extract `(idx, pj)` for all large jobs with `threshold < pj` in strictly increasing index order
in `≤ 2 * n + 1` ticks. -/
noncomputable def extractLargeJobsAuxT (threshold : ℝ) : ℕ → List ℝ → TimeM ℕ (List (ℕ × ℝ))
  | _, [] => ⟨[], 1⟩
  | idx, pj :: rest => do
    let tail ← extractLargeJobsAuxT threshold (idx + 1) rest
    if threshold < pj then
      ⟨(idx, pj) :: tail, 2⟩
    else
      ⟨tail, 2⟩

private theorem extractLargeJobsAuxT_spec (threshold : ℝ) (idx : ℕ) (jobs : List ℝ) :
    let r := extractLargeJobsAuxT threshold idx jobs
    r.time ≤ 2 * jobs.length + 1 ∧
    (r.ret.map Prod.fst).Pairwise (· < ·) ∧
    (∀ x ∈ r.ret, ∃ d : ℕ, ∃ hd : d < jobs.length,
      x.1 = idx + d ∧ x.2 = jobs[d] ∧ threshold < x.2) ∧
    (∀ (d : ℕ) (hd : d < jobs.length), (∀ x ∈ r.ret, x.1 ≠ idx + d) → jobs[d] ≤ threshold) ∧
    r.ret.length = (jobs.filter fun x => decide (threshold < x)).length := by
  induction jobs generalizing idx with
  | nil =>
    exact ⟨by simp [extractLargeJobsAuxT], List.Pairwise.nil, (fun _ h => nomatch h),
      (fun _ hd => nomatch hd), rfl⟩
  | cons pj rest ih =>
    rcases ih (idx + 1) with ⟨htime, hpair, hmem, hsmall, hlen⟩
    simp only [extractLargeJobsAuxT, TimeM.ret_bind, TimeM.time_bind, List.length_cons,
      List.filter_cons]
    by_cases hgt : threshold < pj
    · rw [ite_eq_left hgt]
      dsimp only
      have hdec : decide (threshold < pj) = true := decide_eq_true hgt
      rw [hdec]
      refine ⟨by omega, ?_, ?_, ?_, by simp [hlen]⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun a ha => ?_, hpair⟩
        rw [List.mem_map] at ha
        obtain ⟨x, hx, rfl⟩ := ha
        obtain ⟨d, _, hx1, _, _⟩ := hmem x hx
        omega
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | htl
        · exact ⟨0, by simp, by simp, rfl, hgt⟩
        · obtain ⟨d, hd, hx1, hx2, hxgt⟩ := hmem x htl
          exact ⟨d + 1, by simp; omega, by omega, by simpa using hx2, hxgt⟩
      · intro d hd hne
        cases d with
        | zero => exfalso; exact hne (idx, pj) (by simp) (by simp)
        | succ d' =>
          exact hsmall d' (by simpa using hd) (fun x hx => by
            have := hne x (List.mem_cons_of_mem _ hx); omega)
    · rw [ite_eq_right hgt]
      dsimp only
      have hdec : decide (threshold < pj) = false := decide_eq_false hgt
      rw [hdec]
      refine ⟨by omega, hpair, ?_, ?_, by simp [hlen]⟩
      · intro x hx
        obtain ⟨d, hd, hx1, hx2, hxgt⟩ := hmem x hx
        exact ⟨d + 1, by simp; omega, by omega, by simpa using hx2, hxgt⟩
      · intro d hd hne
        cases d with
        | zero => exact le_of_not_gt hgt
        | succ d' =>
          exact hsmall d' (by simpa using hd) (fun x hx => by
            have := hne x hx; omega)

/-- Timed computation of per-machine large-job loads from `(largeList, largeAssign)` in
`≤ largeList.length + 1` ticks. -/
noncomputable def computeLargeLoadsT {m : ℕ} (largeList : List (ℕ × ℝ))
    (largeAssign : List (ℕ × Fin m)) : TimeM ℕ (Fin m → ℝ) :=
  ⟨largeListLoad largeList largeAssign, largeList.length + 1⟩

/-- Return-value identity for `computeLargeLoadsT`. -/
theorem computeLargeLoadsT_ret {m : ℕ} (largeList : List (ℕ × ℝ))
    (largeAssign : List (ℕ × Fin m)) :
    (computeLargeLoadsT largeList largeAssign).ret = largeListLoad largeList largeAssign := by rfl

/-- Time identity for `computeLargeLoadsT`. -/
theorem computeLargeLoadsT_time {m : ℕ} (largeList : List (ℕ × ℝ))
    (largeAssign : List (ℕ × Fin m)) :
    (computeLargeLoadsT largeList largeAssign).time = largeList.length + 1 := by rfl

/-- Timed initialization of `SmallSchedState` using precomputed capacity tables in
`≤ ∑ i, (Nat.log 2 k_i + 4) + m + 1` ticks. -/
noncomputable def initSmallSchedStateT {m : ℕ} (tbls : Fin m → CapacityTable) (t : ℝ)
    (largeAssign : List (ℕ × Fin m)) (largeLoads : Fin m → ℝ) : TimeM ℕ (SmallSchedState m) := do
  let caps ← evalAllCapacitiesBST tbls t
  let stack := (List.finRange m).filterMap fun i =>
    let rem := caps.1 i - largeLoads i
    if 0 < rem then some (i, rem) else none
  ⟨{ remLarge := largeAssign, openStack := stack, ovfCount := 0 }, m + 1⟩

/-- `initSmallSchedStateT` matches `initSmallSchedState` when given precomputed tables. -/
theorem initSmallSchedStateT_ret {m : ℕ} (cfg : MachineConfig m) (t : ℝ)
    (largeAssign : List (ℕ × Fin m)) (largeLoads : Fin m → ℝ) :
    (initSmallSchedStateT (buildConfigTablesT cfg).ret t largeAssign largeLoads).ret =
      initSmallSchedState cfg t largeAssign largeLoads := by
  simp only [initSmallSchedStateT, TimeM.ret_bind, evalAllCapacitiesBST_ret]
  rw [initSmallSchedState_eq]

/-- `initSmallSchedStateT` runs in `≤ ∑ i, (Nat.log 2 k_i + 4) + m + 1` ticks. -/
theorem initSmallSchedStateT_time_le {m : ℕ} (cfg : MachineConfig m) (t : ℝ)
    (largeAssign : List (ℕ × Fin m)) (largeLoads : Fin m → ℝ) :
    (initSmallSchedStateT (buildConfigTablesT cfg).ret t largeAssign largeLoads).time ≤
      (∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 4)) + m + 1 := by
  simp only [initSmallSchedStateT, TimeM.time_bind]
  have h1 := evalAllCapacitiesBST_time_le cfg t
  omega

/-! ### Algorithm 1 (`main.tex:199-233`) -/

/-- Algorithm 1 (`main.tex:199-233`) modeled in `TimeM ℕ`, returning a machine assignment for each
job in `jobs`. Handles `m = 1` directly in `O(n)` time (where assigning all jobs to machine `0` is
already exact optimal), and executes Steps 1–3 for `m ≥ 2`. -/
noncomputable def alg1AssignT {m : ℕ} (cfg : MachineConfig m) (jobs : List ℝ) (ε : ℝ) :
    TimeM ℕ (List (Fin m)) :=
  if jobs.isEmpty then
    ⟨[], 1⟩
  else if m = 1 then
    ⟨List.replicate jobs.length ⟨0, cfg.m_pos⟩, jobs.length + 1⟩
  else do
    let tbls ← buildConfigTablesT cfg
    let (totalP, pMax) ← scanSumMaxT jobs
    let γ₀ := gammaZero m cfg.m₁ cfg.e₀ ε
    let N₀ := nZero m cfg.m₁ cfg.e₀ ε
    let q₀ := qZero m cfg.m₁ cfg.e₀ ε pMax
    let initCounts ← ⟨Array.replicate (γ₀ + 1) 0, γ₀ + 2⟩
    let counts ← countGroupsAuxT q₀ initCounts jobs
    let kL ← findLargestIdxArrT N₀ counts γ₀
    let largeList ← extractLargeJobsAuxT ((2 : ℝ) ^ (q₀ + kL + 1)) 0 jobs
    let lb := totalP / (m : ℝ)
    let X := gridMax m cfg.e₀ ε
    let best ← searchLargeAssignmentsDFST tbls totalP lb ε X largeList (fun _ => 0)
    match best with
    | some (largeAssign, t) => do
      let largeLoads ← computeLargeLoadsT largeList largeAssign
      let st0 ← initSmallSchedStateT tbls t largeAssign largeLoads
      let res ← runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le st0 0 jobs
      ⟨res.1, 1⟩
    | none =>
      ⟨List.replicate jobs.length ⟨0, cfg.m_pos⟩, jobs.length + 1⟩

/-- Length of the assignment list returned by `alg1AssignT` always equals `jobs.length`. -/
theorem alg1AssignT_length {m : ℕ} (cfg : MachineConfig m) (jobs : List ℝ) (ε : ℝ) :
    (alg1AssignT cfg jobs ε).ret.length = jobs.length := by
  unfold alg1AssignT
  split_ifs with he hm1
  · simp [List.isEmpty_iff.1 he]
  · simp
  · simp only [TimeM.ret_bind]
    cases h : (searchLargeAssignmentsDFST (buildConfigTablesT cfg).ret
        (scanSumMaxT jobs).ret.1 ((scanSumMaxT jobs).ret.1 / (m : ℝ)) ε (gridMax m cfg.e₀ ε)
        (extractLargeJobsAuxT ((2 : ℝ) ^ (qZero m cfg.m₁ cfg.e₀ ε (scanSumMaxT jobs).ret.2 +
          (findLargestIdxArrT (nZero m cfg.m₁ cfg.e₀ ε)
            (countGroupsAuxT (qZero m cfg.m₁ cfg.e₀ ε (scanSumMaxT jobs).ret.2)
              (Array.replicate (gammaZero m cfg.m₁ cfg.e₀ ε + 1) 0) jobs).ret
            (gammaZero m cfg.m₁ cfg.e₀ ε)).ret + 1)) 0 jobs).ret (fun _ => 0)).ret with
    | none => simp
    | some pair =>
      rcases pair with ⟨largeAssign, t⟩
      simp [runSmallSchedAuxT_length]

/-- Valid uninterrupted non-overlapping schedule produced by Algorithm 1 on `p : Fin n → ℝ`. -/
noncomputable def alg1Schedule {m n : ℕ} (cfg : MachineConfig m) (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (ε : ℝ) : ValidSchedule cfg p :=
  contiguousSchedule cfg (fun j => le_of_lt (hp j))
    (fun j => (alg1AssignT cfg (List.ofFn p) ε).ret[j.val]'(by
      rw [alg1AssignT_length, List.length_ofFn]; exact j.isLt))

/-! ### Lemma 1, Lemma 2, and Theorem 3 (`main.tex:236-344`) -/

/-- **Lemma 1** (`main.tex:236-238`):
Algorithm 1 outputs a valid $(1 + \epsilon)$-approximation schedule for
$P_m \mid \text{share}, e_{i,k} \ge e_0 \text{ for } i \le m_1 \mid C_{\max}$. -/
theorem lemma_approx_scheme_error_ratio {m n : ℕ} [NeZero n] (cfg : MachineConfig m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) {ε : ℝ} (hε : 0 < ε) :
    let S := alg1Schedule cfg p hp ε
    optMakespan cfg p ≤ S.makespan ∧ S.makespan ≤ (1 + ε) * optMakespan cfg p := by
  dsimp only
  have hp_nn : ∀ j, 0 ≤ p j := fun j => le_of_lt (hp j)
  refine ⟨optMakespan_le_makespan cfg hp_nn _, ?_⟩
  rw [alg1Schedule, makespan_contiguousSchedule]
  set jobs := List.ofFn p
  have hne : jobs ≠ [] := by
    intro h
    have hlen : jobs.length = 0 := by simp [h]
    rw [List.length_ofFn] at hlen
    exact NeZero.ne n hlen
  have hnot_empty : jobs.isEmpty = false := List.isEmpty_eq_false_iff.2 hne
  have hpos_jobs : ∀ x ∈ jobs, 0 < x := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact hp j
  by_cases hm1 : m = 1
  · have hret : (alg1AssignT cfg jobs ε).ret = List.replicate jobs.length ⟨0, cfg.m_pos⟩ := by
      unfold alg1AssignT
      simp [hnot_empty, hm1]
    have hσ : (fun j : Fin n => (alg1AssignT cfg jobs ε).ret[j.val]'(by
        rw [alg1AssignT_length, List.length_ofFn]; exact j.isLt)) =
        (fun _ : Fin n => ⟨0, cfg.m_pos⟩) := by
      funext j; simp [hret]
    rw [hσ]
    have hle_opt : assignmentMakespan cfg p (fun _ : Fin n => ⟨0, cfg.m_pos⟩) ≤
        optMakespan cfg p := by
      obtain ⟨Sopt, hSopt⟩ := exists_validSchedule_optMakespan cfg hp_nn
      have hassign_eq : Sopt.assign = fun _ : Fin n => ⟨0, cfg.m_pos⟩ := by
        funext j; exact Fin.ext (by have := (Sopt.assign j).isLt; omega)
      rw [← hSopt, ← hassign_eq, assignmentMakespan_le_iff]
      intro i
      have hload := Sopt.load_le_capacity_makespan i
      have hnn : 0 ≤ load p Sopt.assign i := by
        rw [Cslib.Algorithms.Lean.Scheduling.load_def]
        exact Finset.sum_nonneg fun j _ => hp_nn j
      exact ((cfg.machines i).invCapacity_le_iff hnn Sopt.makespan_nonneg).2 hload
    have hopt_nn : 0 ≤ optMakespan cfg p := optMakespan_nonneg cfg p
    nlinarith
  · set γ₀ := gammaZero m cfg.m₁ cfg.e₀ ε
    set N₀ := nZero m cfg.m₁ cfg.e₀ ε
    have hscan := scanSumMaxT_ret jobs
    have hsum_eq : jobs.sum = ∑ j : Fin n, p j := sum_ofFn_eq p
    have hmax_eq : jobs.foldr max 0 = univ.sup' univ_nonempty p := foldr_max_ofFn_eq_sup' p hp
    set q₀ := qZero m cfg.m₁ cfg.e₀ ε (univ.sup' univ_nonempty p)
    set countsArr := (countGroupsAuxT q₀ (Array.replicate (γ₀ + 1) 0) jobs).ret
    have hcnt_spec := countGroupsAuxT_spec q₀ (Array.replicate (γ₀ + 1) 0) jobs
    have hcnt_sz : countsArr.size = γ₀ + 1 := by
      simpa [countsArr] using countGroupsAuxT_size q₀ (Array.replicate (γ₀ + 1) 0) jobs
    set kL := (findLargestIdxArrT N₀ countsArr γ₀).ret
    have hkL_arr := findLargestIdxArrT_spec N₀ countsArr γ₀
    have hkL_eq : kL = findLargestIdx N₀
        (fun k => (jobs.filter fun x => groupIndex q₀ x == (k : ℤ)).length) γ₀ := by
      have hcongr : ∀ M ≤ γ₀,
          findLargestIdx N₀ (fun k => countsArr.getD k 0) M =
          findLargestIdx N₀
            (fun k => (jobs.filter fun x => groupIndex q₀ x == (k : ℤ)).length) M := by
        intro M hM
        induction M with
        | zero =>
          have h0 : 0 < (Array.replicate (γ₀ + 1) 0).size := by simp
          have hget := hcnt_spec.2 0 h0
          have hgetD : countsArr.getD 0 0 =
              (jobs.filter fun x => groupIndex q₀ x == ((0 : ℕ) : ℤ)).length := by
            simp only [Array.getD, show 0 < countsArr.size by omega, ↓reduceDIte]
            simpa [countsArr] using hget
          rw [findLargestIdx_zero, findLargestIdx_zero, hgetD]
        | succ k ihk =>
          have hklt : k + 1 < (Array.replicate (γ₀ + 1) 0).size := by simp; omega
          have hget := hcnt_spec.2 (k + 1) hklt
          have hgetD : countsArr.getD (k + 1) 0 =
              (jobs.filter fun x => groupIndex q₀ x == ((k + 1 : ℕ) : ℤ)).length := by
            simp only [Array.getD, show k + 1 < countsArr.size by omega, ↓reduceDIte]
            simpa [countsArr] using hget
          rw [findLargestIdx_succ, findLargestIdx_succ, hgetD, ihk (by omega)]
      exact hkL_arr.1.trans (hcongr γ₀ le_rfl)
    set sBound : ℝ := (2 : ℝ) ^ (q₀ + kL + 1)
    set largeList := (extractLargeJobsAuxT sBound 0 jobs).ret
    have hext := extractLargeJobsAuxT_spec sBound 0 jobs
    have hsortedL : (largeList.map Prod.fst).Pairwise (· < ·) := hext.2.1
    have hmemL : ∀ x ∈ largeList, ∃ h : x.1 < n, x.2 = p ⟨x.1, h⟩ := by
      intro x hx
      obtain ⟨d, hd, hx1, hx2, _⟩ := hext.2.2.1 x hx
      have hd_n : d < n := by rwa [List.length_ofFn] at hd
      have hxd : x.1 = d := by omega
      refine ⟨hxd ▸ hd_n, ?_⟩
      rw [hx2]
      have hget : jobs[d]'hd = p ⟨d, hd_n⟩ := List.getElem_ofFn hd
      simpa [hxd] using hget
    obtain ⟨largeAssign, t, hdfs, hids, ht0, hAt, hAit, htle⟩ :=
      step2_dfs_correct cfg p hp hε largeList hsortedL hmemL
    have halg_ret : (alg1AssignT cfg jobs ε).ret =
        (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le
          (initSmallSchedState cfg t largeAssign (largeListLoad largeList largeAssign))
          0 jobs).ret.1 := by
      unfold alg1AssignT
      simp only [hnot_empty, hm1, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, hscan,
        hsum_eq, hmax_eq]
      have hdfs' :
          (searchLargeAssignmentsDFST (buildConfigTablesT cfg).ret (∑ j, p j)
            ((∑ j, p j) / (m : ℝ)) ε (gridMax m cfg.e₀ ε)
            (extractLargeJobsAuxT ((2 : ℝ) ^ (q₀ + kL + 1)) 0 jobs).ret
            (fun _ => 0)).ret = some (largeAssign, t) := hdfs
      dsimp only [γ₀, N₀, q₀, countsArr, kL, sBound, largeList] at hdfs'
      rw [hdfs']
      simp only [TimeM.ret_bind, computeLargeLoadsT, initSmallSchedStateT_ret]
      rfl
    have hassign_eq :
        (fun j : Fin n => (alg1AssignT cfg jobs ε).ret[j.val]'(by
          rw [alg1AssignT_length, List.length_ofFn]; exact j.isLt)) =
        (fun j : Fin n =>
          (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le
            (initSmallSchedState cfg t largeAssign (largeListLoad largeList largeAssign))
            0 jobs).ret.1[j.val]'(by
              rw [runSmallSchedAuxT_length, List.length_ofFn]; exact j.isLt)) := by
      funext j; simp [halg_ret]
    rw [hassign_eq]
    have hsortedLA : (largeAssign.map Prod.fst).Pairwise (· < ·) := by
      rwa [hids]
    have hltLA : ∀ x ∈ largeAssign, x.1 < jobs.length := by
      intro x hx
      have hmem_fst : x.1 ∈ largeAssign.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hx
      rw [hids, List.mem_map] at hmem_fst
      obtain ⟨y, hy, hy1⟩ := hmem_fst
      obtain ⟨hylt, _⟩ := hmemL y hy
      rw [List.length_ofFn]; omega
    have hsmallB : ∀ (j : ℕ) (hj : j < jobs.length),
        (∀ x ∈ largeAssign, x.1 ≠ j) → jobs[j] ≤ sBound := by
      intro j hj hne
      refine hext.2.2.2.1 j hj fun y hy => ?_
      have hy_fst : y.1 ∈ largeAssign.map Prod.fst := by
        rw [hids]; exact List.mem_map_of_mem (f := Prod.fst) hy
      rw [List.mem_map] at hy_fst
      obtain ⟨x, hx, hxy⟩ := hy_fst
      have := hne x hx
      omega
    have hlargeLoads_eq : ∀ i : Fin m,
        largeListLoad largeList largeAssign i =
          ∑ j : Fin jobs.length with (j.val, i) ∈ largeAssign, jobs[j.val] := by
      intro i
      rw [largeListLoad_eq_filter_sum p largeList largeAssign hids hsortedL hmemL i]
      have hlen : jobs.length = n := List.length_ofFn
      refine Finset.sum_bij (fun j _ => ⟨j.val, hlen.symm ▸ j.isLt⟩)
        (fun j hj => by simpa using hj)
        (fun _ _ _ _ h => Fin.ext (by simpa using h))
        (fun b hb => ⟨⟨b.val, hlen ▸ b.isLt⟩, by simpa using hb, rfl⟩)
        (fun j _ => by simp [jobs])
    have hrun := runSmallSched_makespan_le cfg jobs hpos_jobs ht0 (by positivity)
      largeAssign hsortedLA hltLA hsmallB (largeListLoad largeList largeAssign) hlargeLoads_eq
      (by rwa [hsum_eq]) hAit
    have hmk_eq : assignmentMakespan cfg p
        (fun j : Fin n =>
          (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le
            (initSmallSchedState cfg t largeAssign (largeListLoad largeList largeAssign))
            0 jobs).ret.1[j.val]'(by
              rw [runSmallSchedAuxT_length, List.length_ofFn]; exact j.isLt)) =
      assignmentMakespan cfg (fun j : Fin jobs.length => jobs[j.val])
        (fun j : Fin jobs.length =>
          (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le
            (initSmallSchedState cfg t largeAssign (largeListLoad largeList largeAssign))
            0 jobs).ret.1[j.val]'(by
              rw [runSmallSchedAuxT_length]; exact j.isLt)) := by
      have hlen : jobs.length = n := List.length_ofFn
      have hload_eq : ∀ i : Fin m,
          load p (fun j : Fin n =>
            (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le
              (initSmallSchedState cfg t largeAssign (largeListLoad largeList largeAssign))
              0 jobs).ret.1[j.val]'(by
                rw [runSmallSchedAuxT_length, List.length_ofFn]; exact j.isLt)) i =
          load (fun j : Fin jobs.length => jobs[j.val])
            (fun j : Fin jobs.length =>
              (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le
                (initSmallSchedState cfg t largeAssign (largeListLoad largeList largeAssign))
                0 jobs).ret.1[j.val]'(by
                  rw [runSmallSchedAuxT_length]; exact j.isLt)) i := by
        intro i
        rw [Cslib.Algorithms.Lean.Scheduling.load_def, Cslib.Algorithms.Lean.Scheduling.load_def]
        refine Finset.sum_bij (fun j _ => ⟨j.val, hlen.symm ▸ j.isLt⟩)
          (fun j hj => by simpa using hj)
          (fun _ _ _ _ h => Fin.ext (by simpa using h))
          (fun b hb => ⟨⟨b.val, hlen ▸ b.isLt⟩, by simpa using hb, rfl⟩)
          (fun j _ => by simp [jobs])
      apply le_antisymm
      · rw [assignmentMakespan_le_iff]
        intro i
        rw [hload_eq i]
        exact invCapacity_load_le_assignmentMakespan cfg _ _ i
      · rw [assignmentMakespan_le_iff]
        intro i
        rw [← hload_eq i]
        exact invCapacity_load_le_assignmentMakespan cfg _ _ i
    rw [hmk_eq]
    have hspec_kL := findLargestIdx_spec N₀
      (fun k => (jobs.filter fun x => groupIndex q₀ x == (k : ℤ)).length) γ₀
    rw [← hkL_eq] at hspec_kL
    have hkL_pos_card : 0 ≤ kL →
        N₀ ≤ (univ.filter fun j : Fin n => groupIndex q₀ (p j) = kL).card := by
      intro h0
      have h1 := hspec_kL.2.2.1 h0
      have hcard_eq : (jobs.filter fun x => groupIndex q₀ x == (kL.toNat : ℤ)).length =
          (univ.filter fun j : Fin n => groupIndex q₀ (p j) = kL).card := by
        have hkn : (kL.toNat : ℤ) = kL := Int.toNat_of_nonneg h0
        rw [hkn]
        clear h1 h0 hkn hmk_eq hrun hlargeLoads_eq hsmallB hltLA hsortedLA hassign_eq halg_ret
          hdfs hids ht0 hAt hAit htle hmemL hsortedL hext hkL_eq hkL_arr hcnt_sz hcnt_spec
          hsum_eq hmax_eq hscan hpos_jobs hnot_empty hne hm1 hspec_kL
        have haux : ∀ (k : ℕ) (f : Fin k → ℝ),
            ((List.ofFn f).filter fun x => groupIndex q₀ x == kL).length =
            (univ.filter fun j : Fin k => groupIndex q₀ (f j) = kL).card := by
          intro k f
          induction k with
          | zero => simp
          | succ k' ihk =>
            rw [List.ofFn_succ, List.filter_cons]
            have hcard_succ : (univ.filter fun j : Fin (k' + 1) =>
                groupIndex q₀ (f j) = kL).card =
              (if groupIndex q₀ (f 0) = kL then 1 else 0) +
              (univ.filter fun j : Fin k' => groupIndex q₀ (f j.succ) = kL).card := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            rw [hcard_succ, ← ihk (fun j => f j.succ)]
            by_cases hc : groupIndex q₀ (f 0) = kL
            · simp [hc, add_comm]
            · simp [hc]
        exact haux n p
      omega
    have happrox := approxFormula_le_one_add_eps cfg hp hε htle rfl hspec_kL.1 hkL_pos_card
    rw [approxFormula_eq] at happrox
    exact hrun.trans happrox

/-- **Lemma 2** (`main.tex:289-296`):
Algorithm 1 runs in time `O(n + ñ + t₁(m, m₁, ñ, ε, e₀))` with explicit universal constant `32`,
which specializes to linear `O(n + ñ)` time when `m` (with `m₁, e₀, ε`) is constant. -/
theorem lemma_approx_scheme_time {m n : ℕ} [NeZero n] (cfg : MachineConfig m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ((alg1AssignT cfg (List.ofFn p) ε).time : ℝ) ≤
      32 * ((n : ℝ) + (cfg.totalIntervals : ℝ) +
        t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ + 1) := by
  set jobs := List.ofFn p
  have hlen : jobs.length = n := List.length_ofFn
  have hne : jobs ≠ [] := by
    intro h
    have : jobs.length = 0 := by simp [h]
    exact NeZero.ne n (hlen.symm.trans this)
  have hnot_empty : jobs.isEmpty = false := List.isEmpty_eq_false_iff.2 hne
  have ht1_nn : 0 ≤ t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ := by
    have := mul_m_le_t1Bound cfg hε hε1
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    linarith
  by_cases hm1 : m = 1
  · have htime : (alg1AssignT cfg jobs ε).time = n + 1 := by
      unfold alg1AssignT; simp [hnot_empty, hm1, hlen]
    rw [htime]
    have hI_nn : (0 : ℝ) ≤ (cfg.totalIntervals : ℝ) := Nat.cast_nonneg _
    push_cast
    linarith
  · have hm2 : 2 ≤ m := by have := cfg.m_pos; omega
    set γ₀ := gammaZero m cfg.m₁ cfg.e₀ ε
    set N₀ := nZero m cfg.m₁ cfg.e₀ ε
    have hscan_ret := scanSumMaxT_ret jobs
    have hscan_t := scanSumMaxT_time_le jobs
    have hsum_eq : jobs.sum = ∑ j : Fin n, p j := sum_ofFn_eq p
    have hmax_eq : jobs.foldr max 0 = univ.sup' univ_nonempty p := foldr_max_ofFn_eq_sup' p hp
    set q₀ := qZero m cfg.m₁ cfg.e₀ ε (univ.sup' univ_nonempty p)
    have hcnt_spec := countGroupsAuxT_spec q₀ (Array.replicate (γ₀ + 1) 0) jobs
    set countsArr := (countGroupsAuxT q₀ (Array.replicate (γ₀ + 1) 0) jobs).ret
    have hcnt_sz : countsArr.size = γ₀ + 1 := by
      simpa [countsArr] using countGroupsAuxT_size q₀ (Array.replicate (γ₀ + 1) 0) jobs
    set kL := (findLargestIdxArrT N₀ countsArr γ₀).ret
    have hkL_arr := findLargestIdxArrT_spec N₀ countsArr γ₀
    have hkL_eq : kL = findLargestIdx N₀
        (fun k => (jobs.filter fun x => groupIndex q₀ x == (k : ℤ)).length) γ₀ := by
      have hcongr : ∀ M ≤ γ₀,
          findLargestIdx N₀ (fun k => countsArr.getD k 0) M =
          findLargestIdx N₀
            (fun k => (jobs.filter fun x => groupIndex q₀ x == (k : ℤ)).length) M := by
        intro M hM
        induction M with
        | zero =>
          have h0 : 0 < (Array.replicate (γ₀ + 1) 0).size := by simp
          have hget := hcnt_spec.2 0 h0
          have hgetD : countsArr.getD 0 0 =
              (jobs.filter fun x => groupIndex q₀ x == ((0 : ℕ) : ℤ)).length := by
            simp only [Array.getD, show 0 < countsArr.size by omega, ↓reduceDIte]
            simpa [countsArr] using hget
          rw [findLargestIdx_zero, findLargestIdx_zero, hgetD]
        | succ k ihk =>
          have hklt : k + 1 < (Array.replicate (γ₀ + 1) 0).size := by simp; omega
          have hget := hcnt_spec.2 (k + 1) hklt
          have hgetD : countsArr.getD (k + 1) 0 =
              (jobs.filter fun x => groupIndex q₀ x == ((k + 1 : ℕ) : ℤ)).length := by
            simp only [Array.getD, show k + 1 < countsArr.size by omega, ↓reduceDIte]
            simpa [countsArr] using hget
          rw [findLargestIdx_succ, findLargestIdx_succ, hgetD, ihk (by omega)]
      exact hkL_arr.1.trans (hcongr γ₀ le_rfl)
    set sBound : ℝ := (2 : ℝ) ^ (q₀ + kL + 1)
    set largeList := (extractLargeJobsAuxT sBound 0 jobs).ret
    have hext := extractLargeJobsAuxT_spec sBound 0 jobs
    have hpos_jobs : ∀ x ∈ jobs, 0 < x := by
      intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; exact hp j
    have hpMax_pos : 0 < univ.sup' univ_nonempty p :=
      lt_of_lt_of_le (hp ⟨0, NeZero.pos n⟩) (le_sup' p (mem_univ _))
    have hhi_jobs : ∀ x ∈ jobs, x ≤ (2 : ℝ) ^ (q₀ + (γ₀ : ℤ) + 1) := by
      intro x hx
      rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx
      exact (le_sup' p (mem_univ j)).trans (zpow_qZero_bounds m cfg.m₁ cfg.e₀ ε hpMax_pos).2
    have hcard_le : largeList.length ≤ N₀ * (γ₀ + 1) := by
      rw [hext.2.2.2.2]
      simp only [sBound, hkL_eq]
      exact largeJobs_filter_length_le N₀ γ₀ q₀ jobs hpos_jobs hhi_jobs
    have hlb_nn : 0 ≤ (∑ j : Fin n, p j) / (m : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun j _ => le_of_lt (hp j)) (Nat.cast_nonneg m)
    have hdfs_spec := searchLargeAssignmentsDFST_spec cfg (∑ j : Fin n, p j)
      hlb_nn hε (gridMax m cfg.e₀ ε) largeList (fun _ => 0)
    set dfsRes := searchLargeAssignmentsDFST (buildConfigTablesT cfg).ret (∑ j : Fin n, p j)
      ((∑ j : Fin n, p j) / (m : ℝ)) ε (gridMax m cfg.e₀ ε) largeList (fun _ => 0)
    have hstep2_t : (dfsRes.time : ℝ) ≤
        7 * t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ +
          3 * (largeList.length : ℝ) :=
      step2_time_le_t1Bound cfg hε hε1 hcard_le hdfs_spec.2.2
    have htime_nat :
        (alg1AssignT cfg jobs ε).time ≤
          (cfg.totalIntervals + 2 * m) + (2 * n + 1) + (γ₀ + 2) + (2 * n + 1) + (γ₀ + 1) +
            (2 * n + 1) + dfsRes.time +
            ((largeList.length + 1) +
              ((∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 4)) + m + 1) +
              (5 * n + 1) + 1) := by
      have hstep3_time :
          (match dfsRes.ret with
            | some (largeAssign, t) =>
              (do
                let largeLoads ← computeLargeLoadsT largeList largeAssign
                let st0 ← initSmallSchedStateT (buildConfigTablesT cfg).ret t largeAssign largeLoads
                let res ← runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le st0 0 jobs
                ⟨res.1, 1⟩ : TimeM ℕ (List (Fin m)))
            | none => ⟨List.replicate jobs.length ⟨0, cfg.m_pos⟩, jobs.length + 1⟩).time ≤
          (largeList.length + 1) +
            ((∑ i : Fin m, (Nat.log 2 (cfg.machines i).segments.length + 4)) + m + 1) +
            (5 * n + 1) + 1 := by
        cases hopt : dfsRes.ret with
        | none => simp only [hlen]; omega
        | some pair =>
          rcases pair with ⟨largeAssign, t⟩
          simp only [TimeM.time_bind, computeLargeLoadsT]
          have hinit_t := initSmallSchedStateT_time_le cfg t largeAssign
            (largeListLoad largeList largeAssign)
          have hrun_t := runSmallSchedAuxT_time_le cfg.m₁ cfg.m₁_pos cfg.m₁_le
            (initSmallSchedStateT (buildConfigTablesT cfg).ret t largeAssign
              (largeListLoad largeList largeAssign)).ret 0 jobs
          rw [hlen] at hrun_t
          omega
      have h1 : (scanSumMaxT jobs).time ≤ 2 * n + 1 := by rwa [hlen] at hscan_t
      have h2 : (countGroupsAuxT q₀ (Array.replicate (γ₀ + 1) 0) jobs).time ≤ 2 * n + 1 := by
        simpa [hlen] using hcnt_spec.1
      have h3 : (findLargestIdxArrT N₀ countsArr γ₀).time ≤ γ₀ + 1 := hkL_arr.2
      have h4 : (extractLargeJobsAuxT sBound 0 jobs).time ≤ 2 * n + 1 := by
        simpa [hlen] using hext.1
      have halg_t : (alg1AssignT cfg jobs ε).time =
          (cfg.totalIntervals + 2 * m) +
          ((scanSumMaxT jobs).time +
            ((γ₀ + 2) +
              ((countGroupsAuxT q₀ (Array.replicate (γ₀ + 1) 0) jobs).time +
                ((findLargestIdxArrT N₀ countsArr γ₀).time +
                  ((extractLargeJobsAuxT sBound 0 jobs).time +
                    (dfsRes.time +
                      (match dfsRes.ret with
                        | some (largeAssign, t) =>
                          (do
                            let largeLoads ← computeLargeLoadsT largeList largeAssign
                            let st0 ← initSmallSchedStateT (buildConfigTablesT cfg).ret
                              t largeAssign largeLoads
                            let res ← runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le st0 0 jobs
                            ⟨res.1, 1⟩ : TimeM ℕ (List (Fin m)))
                        | none =>
                          ⟨List.replicate jobs.length ⟨0, cfg.m_pos⟩,
                            jobs.length + 1⟩).time)))))) := by
        unfold alg1AssignT
        simp only [hnot_empty, hm1, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind,
          buildConfigTablesT_time, hscan_ret, hsum_eq, hmax_eq]
        rfl
      rw [halg_t]
      omega
    have htime_R : ((alg1AssignT cfg jobs ε).time : ℝ) ≤
        ((cfg.totalIntervals : ℝ) + 2 * (m : ℝ)) + (2 * (n : ℝ) + 1) + ((γ₀ : ℝ) + 2) +
          (2 * (n : ℝ) + 1) + ((γ₀ : ℝ) + 1) + (2 * (n : ℝ) + 1) + (dfsRes.time : ℝ) +
          (((largeList.length : ℝ) + 1) +
            ((∑ i : Fin m, ((Nat.log 2 (cfg.machines i).segments.length : ℝ) + 4)) + (m : ℝ) + 1) +
            (5 * (n : ℝ) + 1) + 1) := by
      exact_mod_cast htime_nat
    have hlog_sum_le :
        ∑ i : Fin m, ((Nat.log 2 (cfg.machines i).segments.length : ℝ) + 4) ≤
          (cfg.totalIntervals : ℝ) + 7 * (m : ℝ) := by
      have h1 : ∑ i : Fin m, ((Nat.log 2 (cfg.machines i).segments.length : ℝ) + 4) ≤
          ∑ i : Fin m, (Real.logb 2 ((cfg.machines i).segments.length + 2 : ℝ) + 6) :=
        Finset.sum_le_sum fun i _ => by
          have h2 := natLog2_le_realLogb2_add_two (cfg.machines i).segments.length
          linarith
      exact h1.trans (sum_logb_le_totalIntervals cfg)
    have hNG_le := nZero_gammaZero_le_t1Bound cfg hm2 hε hε1
    have hcard_R : (largeList.length : ℝ) ≤
        t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ := by
      have h1 : (largeList.length : ℝ) ≤ ((N₀ * (γ₀ + 1) : ℕ) : ℝ) := by exact_mod_cast hcard_le
      exact h1.trans hNG_le
    have hγ_le : ((γ₀ : ℝ) + 1) ≤
        t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ := by
      have hN0_pos : 1 ≤ N₀ := by
        have h4 := four_le_nZero_mul_gammaZero_add_one hm2 cfg.m₁_pos
          cfg.e₀_pos cfg.e₀_le_one hε hε1
        by_contra hc; push Not at hc
        have h0 : N₀ = 0 := by omega
        simp [N₀, h0] at h4
      have h1 : γ₀ + 1 ≤ N₀ * (γ₀ + 1) := Nat.le_mul_of_pos_left _ hN0_pos
      have h1R : ((γ₀ : ℝ) + 1) ≤ ((N₀ * (γ₀ + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      exact h1R.trans hNG_le
    have hm_le := mul_m_le_t1Bound cfg hε hε1
    have hI_nn : (0 : ℝ) ≤ (cfg.totalIntervals : ℝ) := Nat.cast_nonneg _
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith

/-- Linear-time upper bound on `t1Bound` for fixed `(m, m₁, e₀, ε)` (`main.tex:295`). -/
theorem t1Bound_linear_in_intervals (m m₁ : ℕ) (hm₁ : 0 < m₁) (hle : m₁ ≤ m)
    (e₀ ε : ℝ) (he₀ : 0 < e₀) (he₀1 : e₀ ≤ 1) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ C > 0, ∀ (cfg : MachineConfig m), cfg.m₁ = m₁ → cfg.e₀ = e₀ →
      t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ ≤
        C * ((cfg.totalIntervals : ℝ) + 1) := by
  let coeff : ℝ :=
    (m : ℝ) ^ (36 * (m : ℝ) ^ 2 / (ε * e₀ * (m₁ : ℝ)) *
        Real.logb 2 (2 * (m : ℝ) / (ε * e₀ * (m₁ : ℝ)))) *
      (Real.logb 2 (3 / ε * Real.log ((m : ℝ) / e₀) + 4) + 4)
  have hm_pos : 0 < m := lt_of_lt_of_le hm₁ hle
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hme_ge1 : (1 : ℝ) ≤ (m : ℝ) / e₀ := by rw [one_le_div he₀]; linarith
  have hL_pos : 0 < Real.logb 2 (3 / ε * Real.log ((m : ℝ) / e₀) + 4) + 4 := by
    have h1 : 0 ≤ Real.log ((m : ℝ) / e₀) := Real.log_nonneg hme_ge1
    have h2 : (1 : ℝ) ≤ 3 / ε * Real.log ((m : ℝ) / e₀) + 4 := by
      have : 0 ≤ 3 / ε * Real.log ((m : ℝ) / e₀) := by positivity
      linarith
    linarith [Real.logb_nonneg (b := 2) (by norm_num) h2]
  have hcoeff_pos : 0 < coeff := mul_pos (Real.rpow_pos_of_pos hm_posR _) hL_pos
  refine ⟨coeff * (7 * (m : ℝ) + 1), by positivity, fun cfg hm₁_eq he₀_eq => ?_⟩
  have hsum := sum_logb_le_totalIntervals cfg
  have hbound : t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ =
      coeff * ∑ i : Fin m, (Real.logb 2 ((cfg.machines i).segments.length + 2 : ℝ) + 6) := by
    rw [hm₁_eq, he₀_eq, t1Bound_eq]
  rw [hbound]
  have h1 : coeff * ∑ i : Fin m, (Real.logb 2 ((cfg.machines i).segments.length + 2 : ℝ) + 6) ≤
      coeff * ((cfg.totalIntervals : ℝ) + 7 * (m : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum (le_of_lt hcoeff_pos)
  have h2 : (cfg.totalIntervals : ℝ) + 7 * (m : ℝ) ≤
      (7 * (m : ℝ) + 1) * ((cfg.totalIntervals : ℝ) + 1) := by
    have hI_nn : (0 : ℝ) ≤ (cfg.totalIntervals : ℝ) := Nat.cast_nonneg _
    nlinarith
  calc coeff * ∑ i : Fin m, (Real.logb 2 ((cfg.machines i).segments.length + 2 : ℝ) + 6)
      ≤ coeff * ((cfg.totalIntervals : ℝ) + 7 * (m : ℝ)) := h1
    _ ≤ coeff * ((7 * (m : ℝ) + 1) * ((cfg.totalIntervals : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h2 (le_of_lt hcoeff_pos)
    _ = coeff * (7 * (m : ℝ) + 1) * ((cfg.totalIntervals : ℝ) + 1) := by ring

/-- **Theorem 3** (`main.tex:340-344`):
For any $\epsilon \in (0, 1)$ and constant $(m, m_1, e_0)$, Algorithm 1 is a
$(1 + \epsilon)$-approximation scheme for
$P_m \mid \text{share}, e_{i,k} \ge e_0 \text{ for } i \le m_1 \mid C_{\max}$ running in linear
time $O(n + \tilde{n})$. -/
theorem theorem_approx_scheme_linear (m m₁ : ℕ) (hm₁ : 0 < m₁) (hle : m₁ ≤ m)
    (e₀ ε : ℝ) (he₀ : 0 < e₀) (he₀1 : e₀ ≤ 1) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ C > 0, ∀ (n : ℕ) [NeZero n] (cfg : MachineConfig m),
      cfg.m₁ = m₁ → cfg.e₀ = e₀ →
      ∀ (p : Fin n → ℝ) (hp : ∀ j, 0 < p j),
        let S := alg1Schedule cfg p hp ε
        optMakespan cfg p ≤ S.makespan ∧
        S.makespan ≤ (1 + ε) * optMakespan cfg p ∧
        ((alg1AssignT cfg (List.ofFn p) ε).time : ℝ) ≤
          C * ((n : ℝ) + (cfg.totalIntervals : ℝ) + 1) := by
  obtain ⟨Ct1, hCt1_pos, hCt1⟩ := t1Bound_linear_in_intervals m m₁ hm₁ hle e₀ ε he₀ he₀1 hε hε1
  refine ⟨32 * (Ct1 + 1), by positivity, fun n _ cfg hm₁_eq he₀_eq p hp => ?_⟩
  rcases lemma_approx_scheme_error_ratio cfg p hp hε with ⟨hlb, hub⟩
  have ht := lemma_approx_scheme_time cfg p hp hε hε1
  have ht1 := hCt1 cfg hm₁_eq he₀_eq
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hI_nn : (0 : ℝ) ≤ (cfg.totalIntervals : ℝ) := Nat.cast_nonneg _
  refine ⟨hlb, hub, ?_⟩
  nlinarith

end Papers.arxiv_2204_01970
