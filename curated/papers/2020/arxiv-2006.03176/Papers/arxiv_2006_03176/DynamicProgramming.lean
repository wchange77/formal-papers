module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kapil Vaidya, Eric Knorr, Tim Kraska,
   Michael Mitzenmacher, "Partitioned Learned Bloom Filter", arXiv:2006.03176,
   https://arxiv.org/abs/2006.03176. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_03176.RegionMonotonicity
public import Papers.arxiv_2006_03176.RelaxedKKT

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming for Threshold Selection and Algorithm 2

This module formalizes Section 3.3.2 (`main.tex:407–431`, Eq. `eq:recur`) and Algorithm 2
(`appendix:alg:sol_relaxed`, `main.tex:683–727`) of Vaidya, Knorr, Kraska, and Mitzenmacher,
*Partitioned Learned Bloom Filters* (`arXiv:2006.03176`):

- Discretized contiguous partitions (`DiscretePartition m k`) of `{0, ..., m - 1}` into `k`
  nonempty regions, region density aggregation (`CalcDensity`, `regionSumOn` / `regionSum`),
  prefix/suffix decomposition (`prefixPart`, `snoc`), partition refinement, and mediant bounds
  under monotone likelihood ratio.
- The repaired dynamic programming recurrence `dpKL` and argmax reconstruction `dpPartition`
  (`ThresMaxDivDP`), proving exact optimality over all `k`-region partitions
  (`klDivBits_le_dpKL`, `partitionKL_dpPartition`), monotonicity in the number of regions
  (`dpKL_mono_k`), and the `O(N^2 k)` transition count (`dpTransitionCount_le`).
- Formalization note & compiling counterexample (`eq_recur_literal_counterexample`):
  Eq. `eq:recur` (`main.tex:426`) writes `DP_KL(n - i, j - 1)` alongside the suffix sum over
  `r = i..n`, which does not partition `[1, n]` whenever `n - i ≠ i - 1`. On the concrete
  3-segment, 2-region distribution `g = ![1/6, 1/6, 2/3]`, `h = ![1/3, 1/3, 1/3]`, the true
  maximum KL divergence is `1/3`, whereas the literal recurrence strictly underestimates on
  `i ∈ {1, 2}` (missing the optimal partition) and strictly overestimates (`2/3 > 1/3`) at
  `i = 3` (dropping segments `1, 2`).
- Algorithm 2 (`algSolRelaxed`, `appendix:alg:sol_relaxed`, `main.tex:683–727`): feasibility
  and global optimality whenever the relaxed FPRs at the DP thresholds satisfy `f_i ≤ 1`.

## Main definitions

- `DiscretePartition`: contiguous `k`-region partition of `{0, ..., m - 1}`.
- `intervalSum`, `intervalKL`, `DiscretePartition.regionSumOn`, `DiscretePartition.regionSum`,
  `partitionKL`: region density aggregation and partition KL divergence.
- `dpKL`, `dpPartition`, `dpTransitionCount`: repaired DP table, threshold reconstruction
  (`ThresMaxDivDP`), and exact transition count.
- `literalRecurTerm`: literal transition term of Eq. `eq:recur` (`main.tex:426`).
- `algSolRelaxedPartition`, `algSolRelaxedFPR`: Algorithm 2 (`appendix:alg:sol_relaxed`).

## Main results

- `partitionKL_le_dpKL`, `partitionKL_dpPartition`, `klDivBits_le_dpKL`:
  exact optimality of the repaired dynamic program.
- `dpKL_mono_k`: `dpKL g h n k ≤ dpKL g h n (k + 1)`.
- `dpTransitionCount_le`: `dpTransitionCount N k ≤ N ^ 2 * k` (`main.tex:430`).
- `eq_recur_literal_counterexample`: counterexample to literal Eq. `eq:recur` (`main.tex:426`).
- `algSolRelaxed_feasible`, `algSolRelaxed_optimal_of_le_one`: feasibility and conditional
  global optimality of Algorithm 2 (`main.tex:440–442, 683–727`).
-/

public section

namespace Papers.arxiv_2006_03176

open scoped BigOperators

/-! ### Discrete Contiguous Partitions and Region Densities (`CalcDensity`) -/

/-- A contiguous partition of the `m` discretized score segments `{0, ..., m - 1}` into `k`
nonempty regions `[cut 0, cut 1), [cut 1, cut 2), ..., [cut (k - 1), cut k)` (`main.tex:417`). -/
@[ext]
structure DiscretePartition (m k : ℕ) where
  /-- Strictly increasing boundary indices `0 = cut 0 < cut 1 < ... < cut k = m`. -/
  cut : Fin (k + 1) → ℕ
  /-- Left boundary is `0`. -/
  cut_zero : cut 0 = 0
  /-- Right boundary is `m`. -/
  cut_last : cut (Fin.last k) = m
  /-- Region boundaries are strictly increasing (every region is nonempty). -/
  strictMono : StrictMono cut

namespace DiscretePartition

/-- Every boundary index satisfies `j.val ≤ P.cut j`. -/
theorem val_le_cut {m k : ℕ} (P : DiscretePartition m k) (j : Fin (k + 1)) :
    j.val ≤ P.cut j := by
  induction j using Fin.induction with
  | zero => simp [P.cut_zero]
  | succ i ih =>
    have hlt : P.cut i.castSucc < P.cut i.succ := P.strictMono Fin.castSucc_lt_succ
    simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
    omega

/-- Every boundary index satisfies `P.cut j + (k - j.val) ≤ m`. -/
theorem cut_add_sub_le {m k : ℕ} (P : DiscretePartition m k) (j : Fin (k + 1)) :
    P.cut j + (k - j.val) ≤ m := by
  induction j using Fin.reverseInduction with
  | last => simp [P.cut_last]
  | cast i ih =>
    have hlt : P.cut i.castSucc < P.cut i.succ := P.strictMono Fin.castSucc_lt_succ
    simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
    omega

/-- Every boundary index satisfies `P.cut j ≤ m`. -/
theorem cut_le {m k : ℕ} (P : DiscretePartition m k) (j : Fin (k + 1)) :
    P.cut j ≤ m := by
  have := P.cut_add_sub_le j
  omega

/-- The unique 1-region partition of `{0, ..., m - 1}` for `0 < m`. -/
def single {m : ℕ} (hm : 0 < m) : DiscretePartition m 1 where
  cut j := if j.val = 0 then 0 else m
  cut_zero := rfl
  cut_last := rfl
  strictMono := by
    intro a b hab
    have ha : a.val = 0 := by omega
    have hb : b.val = 1 := by omega
    simp only [ha, hb, ↓reduceIte, Nat.one_ne_zero]
    exact hm

/-- Drop the last region from a `(k + 1)`-region partition of `m`, obtaining a `k`-region
partition of `P.cut (Fin.last k).castSucc`. -/
def prefixPart {m k : ℕ} (P : DiscretePartition m (k + 1)) :
    DiscretePartition (P.cut (Fin.last k).castSucc) k where
  cut j := P.cut j.castSucc
  cut_zero := P.cut_zero
  cut_last := rfl
  strictMono := fun _ _ h ↦ P.strictMono (Fin.castSucc_lt_castSucc_iff.mpr h)

/-- Append a final nonempty region `[m, n)` (with `m < n`) to a `k`-region partition of `m`. -/
def snoc {m n k : ℕ} (Q : DiscretePartition m k) (hmn : m < n) :
    DiscretePartition n (k + 1) where
  cut j := if hj : j.val ≤ k then Q.cut ⟨j.val, Nat.lt_succ_of_le hj⟩ else n
  cut_zero := by simp [Q.cut_zero]
  cut_last := by
    have hnot : ¬ (k + 1 ≤ k) := by omega
    simp only [Fin.val_last, hnot, ↓reduceDIte]
  strictMono := by
    intro a b hab
    by_cases hb : b.val ≤ k
    · have ha : a.val ≤ k := le_trans (le_of_lt hab) hb
      simp only [ha, hb, ↓reduceDIte]
      exact Q.strictMono hab
    · have ha : a.val ≤ k := by omega
      simp only [ha, hb, ↓reduceDIte]
      exact lt_of_le_of_lt (Q.cut_le _) hmn

/-- For `j : Fin (k + 1)`, `(Q.snoc hmn).cut j.castSucc = Q.cut j`. -/
theorem snoc_cut_castSucc {m n k : ℕ} (Q : DiscretePartition m k) (hmn : m < n)
    (j : Fin (k + 1)) : (Q.snoc hmn).cut j.castSucc = Q.cut j := by
  have hj : j.val ≤ k := Nat.le_of_lt_succ j.isLt
  simp only [snoc, Fin.val_castSucc, hj, ↓reduceDIte]

/-- For `i : Fin k`, the `i`-th region of `Q.snoc hmn` has the same endpoints as in `Q`. -/
theorem snoc_cut_succ_castSucc {m n k : ℕ} (Q : DiscretePartition m k) (hmn : m < n)
    (i : Fin k) : (Q.snoc hmn).cut i.castSucc.succ = Q.cut i.succ := by
  have h : i.castSucc.succ = i.succ.castSucc := by ext; simp
  rw [h, Q.snoc_cut_castSucc hmn i.succ]

/-- The singleton-prefix partition `{0}, {1}, ..., {k - 2}, [k - 1, N)` for `1 ≤ k ≤ N`. -/
def singletonPrefix {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) : DiscretePartition N k where
  cut j := if j.val < k then j.val else N
  cut_zero := by
    have hk0 : 0 < k := by omega
    simp only [Fin.val_zero, hk0, ↓reduceIte]
  cut_last := by simp
  strictMono := by
    intro a b hab
    by_cases hb : b.val < k
    · have ha : a.val < k := lt_trans hab hb
      simp only [ha, hb, ↓reduceIte]
      exact hab
    · have ha : a.val < k := by omega
      simp only [ha, hb, ↓reduceIte]
      omega

/-- Insert an extra interior boundary `s` inside region `i₀` (`cut i₀ < s < cut (i₀ + 1)`),
refining a `k`-region partition into a `(k + 1)`-region partition. -/
def insertCut {m k : ℕ} (P : DiscretePartition m k) (i₀ : Fin k) (s : ℕ)
    (hs1 : P.cut i₀.castSucc < s) (hs2 : s < P.cut i₀.succ) :
    DiscretePartition m (k + 1) where
  cut j :=
    if hj : j.val ≤ i₀.val then P.cut ⟨j.val, by omega⟩
    else if j.val = i₀.val + 1 then s
    else P.cut ⟨j.val - 1, by omega⟩
  cut_zero := by simp [P.cut_zero]
  cut_last := by
    have h1 : ¬ (k + 1 ≤ i₀.val) := by omega
    have h2 : ¬ (k + 1 = i₀.val + 1) := by omega
    simp only [Fin.val_last, h1, h2, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]
    exact P.cut_last
  strictMono := by
    intro a b hab
    have hlt_ab : a.val < b.val := hab
    have hsucc_not : ¬ (i₀.val + 1 ≤ i₀.val) := by omega
    by_cases hb1 : b.val ≤ i₀.val
    · have ha1 : a.val ≤ i₀.val := by omega
      simp only [ha1, hb1, ↓reduceDIte]
      exact P.strictMono hlt_ab
    · by_cases hb2 : b.val = i₀.val + 1
      · have ha1 : a.val ≤ i₀.val := by omega
        simp only [ha1, hb2, hsucc_not, ↓reduceDIte, ↓reduceIte]
        have hle : P.cut ⟨a.val, by omega⟩ ≤ P.cut i₀.castSucc :=
          P.strictMono.monotone (by change a.val ≤ i₀.val; omega)
        exact lt_of_le_of_lt hle hs1
      · by_cases ha1 : a.val ≤ i₀.val
        · simp only [ha1, hb1, hb2, ↓reduceDIte, ↓reduceIte]
          have h1 : P.cut ⟨a.val, by omega⟩ ≤ P.cut i₀.castSucc :=
            P.strictMono.monotone (by change a.val ≤ i₀.val; omega)
          have h2 : P.cut i₀.succ ≤ P.cut ⟨b.val - 1, by omega⟩ :=
            P.strictMono.monotone (by change i₀.val + 1 ≤ b.val - 1; omega)
          omega
        · by_cases ha2 : a.val = i₀.val + 1
          · simp only [ha2, hsucc_not, hb1, hb2, ↓reduceDIte, ↓reduceIte]
            have h2 : P.cut i₀.succ ≤ P.cut ⟨b.val - 1, by omega⟩ :=
              P.strictMono.monotone (by change i₀.val + 1 ≤ b.val - 1; omega)
            omega
          · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte, ↓reduceIte]
            exact P.strictMono (by change a.val - 1 < b.val - 1; omega)

end DiscretePartition

/-- Sum of segment weights `w` over the half-open index interval `[a, b)` inside `Fin N`. -/
def intervalSum {N : ℕ} (w : Fin N → ℝ) (a b : ℕ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ a ≤ r.val ∧ r.val < b), w r

/-- Explicit filtered-sum formula for `intervalSum`. -/
theorem intervalSum_eq_sum {N : ℕ} (w : Fin N → ℝ) (a b : ℕ) :
    intervalSum w a b =
      ∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ a ≤ r.val ∧ r.val < b), w r := by rfl

/-- Additivity of `intervalSum` on adjacent intervals `[a, m)` and `[m, b)`. -/
theorem intervalSum_add {N : ℕ} (w : Fin N → ℝ) {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    intervalSum w a m + intervalSum w m b = intervalSum w a b := by
  unfold intervalSum
  rw [← Finset.sum_union]
  · congr 1
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · rw [Finset.disjoint_filter]
    intro r _ h1 h2
    omega

/-- `intervalSum w 0 N` equals the total sum `∑ r : Fin N, w r`. -/
theorem intervalSum_zero_N {N : ℕ} (w : Fin N → ℝ) :
    intervalSum w 0 N = ∑ r : Fin N, w r := by
  unfold intervalSum
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact ⟨Nat.zero_le _, r.isLt⟩

/-- `intervalSum w a b` is strictly positive whenever `a < b ≤ N` and all segment weights `w r > 0`.
-/
theorem intervalSum_pos {N : ℕ} {w : Fin N → ℝ} (hw : ∀ r, 0 < w r) {a b : ℕ}
    (hab : a < b) (hbN : b ≤ N) : 0 < intervalSum w a b := by
  unfold intervalSum
  refine Finset.sum_pos (fun r _ ↦ hw r) ⟨⟨a, lt_of_lt_of_le hab hbN⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨le_refl a, hab⟩

/-- `intervalSum` of a single segment `[a, a + 1)` equals `w ⟨a, ha⟩`. -/
theorem intervalSum_singleton {N : ℕ} (w : Fin N → ℝ) {a : ℕ} (ha : a < N) :
    intervalSum w a (a + 1) = w ⟨a, ha⟩ := by
  unfold intervalSum
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · intro r hr hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact absurd (Fin.ext (by change r.val = a; omega)) hne
  · intro hnot
    exfalso
    apply hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- KL divergence contribution `(∑_{r ∈ [a, b)} g_r) · log₂((∑ g_r) / (∑ h_r))` of a contiguous
region `[a, b)` (`main.tex:413, 426`). -/
noncomputable def intervalKL {N : ℕ} (g h : Fin N → ℝ) (a b : ℕ) : ℝ :=
  intervalSum g a b * Real.logb 2 (intervalSum g a b / intervalSum h a b)

/-- Explicit formula for `intervalKL`. -/
theorem intervalKL_eq {N : ℕ} (g h : Fin N → ℝ) (a b : ℕ) :
    intervalKL g h a b =
      intervalSum g a b * Real.logb 2 (intervalSum g a b / intervalSum h a b) := by rfl

/-- Region density vector (`CalcDensity`, `main.tex:694, 755`) induced by a partition `P` of
`{0, ..., m - 1}` on segment weights `w : Fin N → ℝ`. -/
def DiscretePartition.regionSumOn {N m k : ℕ} (P : DiscretePartition m k)
    (w : Fin N → ℝ) (i : Fin k) : ℝ :=
  intervalSum w (P.cut i.castSucc) (P.cut i.succ)

/-- Interval-sum formula for `DiscretePartition.regionSumOn`. -/
theorem DiscretePartition.regionSumOn_eq {N m k : ℕ} (P : DiscretePartition m k)
    (w : Fin N → ℝ) (i : Fin k) :
    P.regionSumOn w i = intervalSum w (P.cut i.castSucc) (P.cut i.succ) := by rfl

/-- Region density vector for a full partition `P : DiscretePartition N k`. -/
def DiscretePartition.regionSum {N k : ℕ} (P : DiscretePartition N k)
    (w : Fin N → ℝ) (i : Fin k) : ℝ :=
  P.regionSumOn w i

/-- Interval-sum formula for `DiscretePartition.regionSum`. -/
theorem DiscretePartition.regionSum_eq {N k : ℕ} (P : DiscretePartition N k)
    (w : Fin N → ℝ) (i : Fin k) :
    P.regionSum w i = intervalSum w (P.cut i.castSucc) (P.cut i.succ) := by rfl

/-- Prefix sum of `P.regionSumOn w` over all `k` regions equals `intervalSum w 0 m`. -/
theorem DiscretePartition.sum_regionSumOn {N m k : ℕ} (P : DiscretePartition m k)
    (w : Fin N → ℝ) :
    ∑ i : Fin k, P.regionSumOn w i = intervalSum w 0 m := by
  have haux : ∀ (j : ℕ) (hj : j ≤ k),
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j), P.regionSumOn w i =
        intervalSum w 0 (P.cut ⟨j, Nat.lt_succ_of_le hj⟩) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : Finset.univ.filter (fun i : Fin k ↦ i.val < 0) = ∅ := by
        ext i; simp
      rw [h0, Finset.sum_empty]
      have hcz : P.cut ⟨0, Nat.succ_pos k⟩ = 0 := P.cut_zero
      rw [hcz]
      unfold intervalSum
      have hempty : Finset.univ.filter (fun r : Fin N ↦ 0 ≤ r.val ∧ r.val < 0) = ∅ := by
        ext r; simp
      rw [hempty, Finset.sum_empty]
    | succ j ih =>
      intro hj
      let idx : Fin k := ⟨j, hj⟩
      have hfilter : Finset.univ.filter (fun i : Fin k ↦ i.val < j + 1) =
          insert idx (Finset.univ.filter (fun i : Fin k ↦ i.val < j)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, idx]
        constructor
        · intro hlt
          by_cases heq : i.val = j
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (by omega)
        · rintro (rfl | hlt)
          · change j < j + 1; omega
          · omega
      have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin k ↦ i.val < j) := by
        simp [idx]
      rw [hfilter, Finset.sum_insert hnotmem, ih (Nat.le_of_succ_le hj), add_comm]
      have hle : P.cut idx.castSucc ≤ P.cut idx.succ :=
        le_of_lt (P.strictMono Fin.castSucc_lt_succ)
      exact intervalSum_add w (Nat.zero_le _) hle
  have hall : Finset.univ.filter (fun i : Fin k ↦ i.val < k) = Finset.univ := by
    ext i; simp
  have h := haux k (le_refl k)
  rw [hall] at h
  have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
  rw [hlast, P.cut_last] at h
  exact h

/-- For a full partition `P : DiscretePartition N k`, region sums sum to `∑ r, w r`. -/
theorem DiscretePartition.sum_regionSum {N k : ℕ} (P : DiscretePartition N k) (w : Fin N → ℝ) :
    ∑ i : Fin k, P.regionSum w i = ∑ r : Fin N, w r := by
  unfold DiscretePartition.regionSum
  rw [P.sum_regionSumOn w, intervalSum_zero_N]

/-- Every region of a partition `P : DiscretePartition m k` (`m ≤ N`) has positive mass when all
segment weights are positive. -/
theorem DiscretePartition.regionSumOn_pos {N m k : ℕ} (P : DiscretePartition m k)
    (hmN : m ≤ N) {w : Fin N → ℝ} (hw : ∀ r, 0 < w r) (i : Fin k) :
    0 < P.regionSumOn w i := by
  unfold DiscretePartition.regionSumOn
  exact intervalSum_pos hw (P.strictMono Fin.castSucc_lt_succ)
    (le_trans (P.cut_le _) hmN)

/-- Every region of a full partition `P : DiscretePartition N k` has positive mass when all
segment weights are positive. -/
theorem DiscretePartition.regionSum_pos {N k : ℕ} (P : DiscretePartition N k)
    {w : Fin N → ℝ} (hw : ∀ r, 0 < w r) (i : Fin k) :
    0 < P.regionSum w i :=
  P.regionSumOn_pos (le_refl N) hw i

/-- KL divergence `∑_{i=1}^k g_i log₂(g_i / h_i)` of a partition `P : DiscretePartition m k`
evaluated on segment weights `g, h : Fin N → ℝ`. -/
noncomputable def partitionKL {N m k : ℕ} (g h : Fin N → ℝ) (P : DiscretePartition m k) : ℝ :=
  ∑ i : Fin k, intervalKL g h (P.cut i.castSucc) (P.cut i.succ)

/-- Sum formula for `partitionKL`. -/
theorem partitionKL_eq_sum {N m k : ℕ} (g h : Fin N → ℝ) (P : DiscretePartition m k) :
    partitionKL g h P = ∑ i : Fin k, intervalKL g h (P.cut i.castSucc) (P.cut i.succ) := by rfl

/-- For a full partition `P : DiscretePartition N k`, `partitionKL g h P` coincides with
`klDivBits (P.regionSum g) (P.regionSum h)`. -/
theorem partitionKL_eq_klDivBits {N k : ℕ} (g h : Fin N → ℝ) (P : DiscretePartition N k) :
    partitionKL g h P = klDivBits (P.regionSum g) (P.regionSum h) := by
  rw [klDivBits_eq_sum]
  rfl

/-- Splitting a `(k + 1)`-region partition into its prefix `k` regions and its final region splits
`partitionKL` additively. -/
theorem partitionKL_eq_prefix_add_last {N m k : ℕ} (g h : Fin N → ℝ)
    (P : DiscretePartition m (k + 1)) :
    partitionKL g h P =
      partitionKL g h P.prefixPart + intervalKL g h (P.cut (Fin.last k).castSucc) m := by
  unfold partitionKL
  rw [Fin.sum_univ_castSucc (M := ℝ) (n := k)
    (f := fun i : Fin (k + 1) ↦ intervalKL g h (P.cut i.castSucc) (P.cut i.succ))]
  have h2 : (Fin.last k).succ = Fin.last (k + 1) := rfl
  rw [h2, P.cut_last]
  rfl

/-- `partitionKL` of `Q.snoc hmn` equals `partitionKL g h Q + intervalKL g h m n`. -/
theorem partitionKL_snoc {N m n k : ℕ} (g h : Fin N → ℝ)
    (Q : DiscretePartition m k) (hmn : m < n) :
    partitionKL g h (Q.snoc hmn) = partitionKL g h Q + intervalKL g h m n := by
  rw [partitionKL_eq_prefix_add_last]
  congr 1
  · unfold partitionKL
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [DiscretePartition.prefixPart, Q.snoc_cut_castSucc hmn]
  · rw [Q.snoc_cut_castSucc hmn (Fin.last k), Q.cut_last]

private theorem insertCut_cut_of_le {m k : ℕ} (P : DiscretePartition m k) (i₀ : Fin k)
    (s : ℕ) (hs1 : P.cut i₀.castSucc < s) (hs2 : s < P.cut i₀.succ)
    {j : Fin (k + 2)} (hj : j.val ≤ i₀.val) :
    (P.insertCut i₀ s hs1 hs2).cut j = P.cut ⟨j.val, by omega⟩ := by
  unfold DiscretePartition.insertCut
  simp only [hj, ↓reduceDIte]

private theorem insertCut_cut_of_eq_succ {m k : ℕ} (P : DiscretePartition m k) (i₀ : Fin k)
    (s : ℕ) (hs1 : P.cut i₀.castSucc < s) (hs2 : s < P.cut i₀.succ)
    {j : Fin (k + 2)} (hj : j.val = i₀.val + 1) :
    (P.insertCut i₀ s hs1 hs2).cut j = s := by
  unfold DiscretePartition.insertCut
  have hnotle : ¬ (j.val ≤ i₀.val) := by omega
  simp only [hnotle, ↓reduceDIte]
  simp only [hj, ↓reduceIte]

private theorem insertCut_cut_of_gt_succ {m k : ℕ} (P : DiscretePartition m k) (i₀ : Fin k)
    (s : ℕ) (hs1 : P.cut i₀.castSucc < s) (hs2 : s < P.cut i₀.succ)
    {j : Fin (k + 2)} (hj : i₀.val + 1 < j.val) :
    (P.insertCut i₀ s hs1 hs2).cut j = P.cut ⟨j.val - 1, by omega⟩ := by
  unfold DiscretePartition.insertCut
  have hnotle : ¬ (j.val ≤ i₀.val) := by omega
  have hnoteq : ¬ (j.val = i₀.val + 1) := by omega
  simp only [hnotle, ↓reduceDIte]
  simp only [hnoteq, ↓reduceIte]

/-- Inserting an interior cut into a partition never decreases `partitionKL` (log-sum inequality,
Appendix D.2). -/
theorem partitionKL_le_insertCut {N m k : ℕ} {g h : Fin N → ℝ}
    (hmN : m ≤ N) (hg : ∀ r, 0 ≤ g r) (hh : ∀ r, 0 < h r)
    (P : DiscretePartition m k) (i₀ : Fin k) (s : ℕ)
    (hs1 : P.cut i₀.castSucc < s) (hs2 : s < P.cut i₀.succ) :
    partitionKL g h P ≤ partitionKL g h (P.insertCut i₀ s hs1 hs2) := by
  unfold partitionKL
  let term : Fin k → ℝ := fun i ↦ intervalKL g h (P.cut i.castSucc) (P.cut i.succ)
  have hpoint : ∀ j : Fin (k + 1),
      intervalKL g h ((P.insertCut i₀ s hs1 hs2).cut j.castSucc)
          ((P.insertCut i₀ s hs1 hs2).cut j.succ) =
        splitRegionVec term i₀
          (intervalKL g h (P.cut i₀.castSucc) s)
          (intervalKL g h s (P.cut i₀.succ)) j := by
    intro j
    by_cases hlt : j.val < i₀.val
    · rw [splitRegionVec_of_lt term i₀ _ _ hlt,
        insertCut_cut_of_le P i₀ s hs1 hs2 (by simp; omega),
        insertCut_cut_of_le P i₀ s hs1 hs2 (by simp; omega)]
      dsimp only [term]
      rfl
    · by_cases heq : j.val = i₀.val
      · rw [splitRegionVec_of_eq term i₀ _ _ heq,
          insertCut_cut_of_le P i₀ s hs1 hs2 (by simp; omega),
          insertCut_cut_of_eq_succ P i₀ s hs1 hs2 (by simp; omega)]
        congr 2
        exact Fin.ext (by simpa using heq)
      · by_cases heq1 : j.val = i₀.val + 1
        · rw [splitRegionVec_of_eq_succ term i₀ _ _ heq1,
            insertCut_cut_of_eq_succ P i₀ s hs1 hs2 (by simp; omega),
            insertCut_cut_of_gt_succ P i₀ s hs1 hs2 (by simp; omega)]
          congr 2
          exact Fin.ext (by simp [heq1])
        · have hgt : i₀.val + 1 < j.val := by omega
          rw [splitRegionVec_of_gt_succ term i₀ _ _ hgt,
            insertCut_cut_of_gt_succ P i₀ s hs1 hs2 (by simp; omega),
            insertCut_cut_of_gt_succ P i₀ s hs1 hs2 (by simp; omega)]
          dsimp only [term]
          congr 2
          exact Fin.ext (by simp; omega)
  simp_rw [hpoint, sum_splitRegionVec]
  have hsN : s ≤ N := le_trans (le_of_lt hs2) (le_trans (P.cut_le _) hmN)
  have hcutN : P.cut i₀.succ ≤ N := le_trans (P.cut_le _) hmN
  have hg1 : 0 ≤ intervalSum g (P.cut i₀.castSucc) s :=
    Finset.sum_nonneg fun r _ ↦ hg r
  have hg2 : 0 ≤ intervalSum g s (P.cut i₀.succ) :=
    Finset.sum_nonneg fun r _ ↦ hg r
  have hh1 : 0 < intervalSum h (P.cut i₀.castSucc) s := intervalSum_pos hh hs1 hsN
  have hh2 : 0 < intervalSum h s (P.cut i₀.succ) := intervalSum_pos hh hs2 hcutN
  have hineq := logb_two_sum_le hg1 hg2 hh1 hh2
  rw [intervalSum_add g (le_of_lt hs1) (le_of_lt hs2),
    intervalSum_add h (le_of_lt hs1) (le_of_lt hs2)] at hineq
  change ∑ i : Fin k, term i ≤
    (∑ i : Fin k, term i) - term i₀ + intervalKL g h (P.cut i₀.castSucc) s +
      intervalKL g h s (P.cut i₀.succ)
  dsimp only [term, intervalKL] at hineq ⊢
  linarith

/-- Any `j`-region partition of `{0, ..., m - 1}` with `j ≤ k ≤ m` admits a `k`-region refinement
with at least as large KL divergence. -/
theorem exists_refinement_ge_kl {N m : ℕ} {g h : Fin N → ℝ}
    (hmN : m ≤ N) (hg : ∀ r, 0 ≤ g r) (hh : ∀ r, 0 < h r) :
    ∀ {j k : ℕ}, j ≤ k → k ≤ m → ∀ P : DiscretePartition m j,
      ∃ Q : DiscretePartition m k, partitionKL g h P ≤ partitionKL g h Q := by
  intro j k hjk hkm P
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  revert hkm
  induction d with
  | zero => intro _; exact ⟨P, le_refl _⟩
  | succ d ih =>
    intro hkm
    obtain ⟨Q, hPQ⟩ := ih (by omega)
    have hlt : j + d < m := by omega
    have hex : ∃ i₀ : Fin (j + d), Q.cut i₀.castSucc + 1 < Q.cut i₀.succ := by
      by_contra hall
      push Not at hall
      have hbound : ∀ t : Fin (j + d + 1), Q.cut t ≤ t.val := by
        intro t
        induction t using Fin.induction with
        | zero => simp [Q.cut_zero]
        | succ i ihi =>
          have hstep := hall i
          simp only [Fin.val_castSucc, Fin.val_succ] at ihi ⊢
          omega
      have hlast := hbound (Fin.last (j + d))
      rw [Q.cut_last, Fin.val_last] at hlast
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨Q.insertCut i₀ (Q.cut i₀.castSucc + 1) (Nat.lt_succ_self _) hi₀, ?_⟩
    exact le_trans hPQ (partitionKL_le_insertCut hmN hg hh Q i₀ _ (Nat.lt_succ_self _) hi₀)

/-! ### Mediant Bounds Under Monotone Likelihood Ratio -/

/-- Under monotone likelihood ratio `g r₁ / h r₁ ≤ g r₂ / h r₂` for `r₁ ≤ r₂`, the ratio of
sums on any interval `[a, b)` is bounded above by the ratio at any segment `u` with `b - 1 ≤ u`.
-/
theorem intervalSum_ratio_le_of_mlr {N : ℕ} {g h : Fin N → ℝ}
    (hh : ∀ r, 0 < h r)
    (hmlr : ∀ r₁ r₂ : Fin N, r₁ ≤ r₂ → g r₁ / h r₁ ≤ g r₂ / h r₂)
    {a b : ℕ} (hab : a < b) (hbN : b ≤ N) (u : Fin N)
    (hu : ∀ r : Fin N, a ≤ r.val ∧ r.val < b → r ≤ u) :
    intervalSum g a b / intervalSum h a b ≤ g u / h u := by
  have hH : 0 < intervalSum h a b := intervalSum_pos hh hab hbN
  rw [div_le_iff₀ hH]
  unfold intervalSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  have hru : r ≤ u := hu r (Finset.mem_filter.mp hr).2
  have hle := hmlr r u hru
  have h1 := (div_le_iff₀ (hh r)).mp hle
  linarith

/-- Under monotone likelihood ratio, the ratio of sums on `[a, b)` is bounded below by the ratio
at any segment `u` with `u ≤ a`. -/
theorem ratio_le_intervalSum_ratio_of_mlr {N : ℕ} {g h : Fin N → ℝ}
    (hh : ∀ r, 0 < h r)
    (hmlr : ∀ r₁ r₂ : Fin N, r₁ ≤ r₂ → g r₁ / h r₁ ≤ g r₂ / h r₂)
    {a b : ℕ} (hab : a < b) (hbN : b ≤ N) (u : Fin N)
    (hu : ∀ r : Fin N, a ≤ r.val ∧ r.val < b → u ≤ r) :
    g u / h u ≤ intervalSum g a b / intervalSum h a b := by
  have hH : 0 < intervalSum h a b := intervalSum_pos hh hab hbN
  rw [le_div_iff₀ hH]
  unfold intervalSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  have hur : u ≤ r := hu r (Finset.mem_filter.mp hr).2
  have hle := hmlr u r hur
  have h1 := (le_div_iff₀ (hh r)).mp hle
  linarith

/-- Under monotone likelihood ratio, earlier intervals have smaller or equal likelihood ratio than
later intervals. -/
theorem intervalSum_ratio_mono_of_mlr {N : ℕ} {g h : Fin N → ℝ}
    (hh : ∀ r, 0 < h r)
    (hmlr : ∀ r₁ r₂ : Fin N, r₁ ≤ r₂ → g r₁ / h r₁ ≤ g r₂ / h r₂)
    {a b c d : ℕ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hdN : d ≤ N) :
    intervalSum g a b / intervalSum h a b ≤ intervalSum g c d / intervalSum h c d := by
  let u : Fin N := ⟨c, lt_of_lt_of_le hcd hdN⟩
  have h1 : intervalSum g a b / intervalSum h a b ≤ g u / h u :=
    intervalSum_ratio_le_of_mlr hh hmlr hab (le_trans hbc (le_trans (le_of_lt hcd) hdN)) u
      fun r hr ↦ by change r.val ≤ c; omega
  have h2 : g u / h u ≤ intervalSum g c d / intervalSum h c d :=
    ratio_le_intervalSum_ratio_of_mlr hh hmlr hcd hdN u
      fun r hr ↦ by change c ≤ r.val; omega
  exact le_trans h1 h2

/-! ### Repaired Dynamic Programming Recurrence (`dpKL`, `ThresMaxDivDP`) -/

/-- Repaired dynamic programming table `DP_KL(n, j)` (Section 3.3.2, Eq. `eq:recur`,
`main.tex:417–428`): maximum KL divergence obtainable by partitioning the first `n` segments
into `j` nonempty contiguous regions.
For `j ≥ 2`, `dpKL g h n j = max_{j - 1 ≤ m ≤ n - 1} (dpKL g h m (j - 1) + intervalKL g h m n)`.
-/
noncomputable def dpKL {N : ℕ} (g h : Fin N → ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | n, 1 => intervalKL g h 0 n
  | n, j + 2 =>
    if hne : (Finset.Icc (j + 1) (n - 1)).Nonempty then
      (Finset.Icc (j + 1) (n - 1)).sup' hne fun m ↦ dpKL g h m (j + 1) + intervalKL g h m n
    else
      0

/-- Exact number of inner transition evaluations performed to fill the DP table `dpKL` for `N`
segments and `k` regions (`main.tex:430`). -/
def dpTransitionCount (N k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 2 k, ∑ n ∈ Finset.Icc j N, (n - j + 1)

/-- `O(N^2 k)` complexity bound for computing `DP_KL(N, k)` (`main.tex:430`). -/
theorem dpTransitionCount_le (N k : ℕ) :
    dpTransitionCount N k ≤ N ^ 2 * k := by
  unfold dpTransitionCount
  have hinner : ∀ j ∈ Finset.Icc 2 k,
      ∑ n ∈ Finset.Icc j N, (n - j + 1) ≤ N * N := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    calc
      ∑ n ∈ Finset.Icc j N, (n - j + 1) ≤ ∑ _n ∈ Finset.Icc j N, N := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hjn : j ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        omega
      _ = (Finset.Icc j N).card * N := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N * N := by
        refine Nat.mul_le_mul_right N ?_
        rw [Nat.card_Icc]
        omega
  calc
    ∑ j ∈ Finset.Icc 2 k, ∑ n ∈ Finset.Icc j N, (n - j + 1) ≤
        ∑ _j ∈ Finset.Icc 2 k, (N * N) := Finset.sum_le_sum hinner
    _ = (Finset.Icc 2 k).card * (N * N) := by
      rw [Finset.sum_const, smul_eq_mul]
    _ ≤ k * (N * N) := by
      refine Nat.mul_le_mul_right _ ?_
      rw [Nat.card_Icc]
      omega
    _ = N ^ 2 * k := by ring

/-- Upper bound: every `j`-region partition of `{0, ..., n - 1}` has KL divergence at most
`dpKL g h n j`. -/
theorem partitionKL_le_dpKL {N : ℕ} (g h : Fin N → ℝ) :
    ∀ {j n : ℕ}, 1 ≤ j → ∀ P : DiscretePartition n j, partitionKL g h P ≤ dpKL g h n j
  | 0, _, hj, _ => absurd hj (by omega)
  | 1, n, _, P => by
    unfold dpKL partitionKL
    simp only [Fin.sum_univ_one]
    have h0 : P.cut (0 : Fin 1).castSucc = 0 := P.cut_zero
    have h1 : P.cut (0 : Fin 1).succ = n := P.cut_last
    rw [h0, h1]
  | j + 2, n, _, P => by
    rw [partitionKL_eq_prefix_add_last]
    let m := P.cut (Fin.last (j + 1)).castSucc
    have hm1 : j + 1 ≤ m := P.val_le_cut (Fin.last (j + 1)).castSucc
    have hm2 : m < n := by
      have hlt := P.strictMono (Fin.castSucc_lt_succ (i := Fin.last (j + 1)))
      have hlast : (Fin.last (j + 1)).succ = Fin.last (j + 2) := rfl
      rw [hlast, P.cut_last] at hlt
      exact hlt
    have hm_mem : m ∈ Finset.Icc (j + 1) (n - 1) := Finset.mem_Icc.mpr ⟨hm1, by omega⟩
    have hne : (Finset.Icc (j + 1) (n - 1)).Nonempty := ⟨m, hm_mem⟩
    have ih := partitionKL_le_dpKL g h (j := j + 1) (n := m) (Nat.succ_pos j) P.prefixPart
    have hsup : dpKL g h m (j + 1) + intervalKL g h m n ≤ dpKL g h n (j + 2) := by
      rw [dpKL]
      simp only [hne, ↓reduceDIte]
      exact Finset.le_sup' (fun r ↦ dpKL g h r (j + 1) + intervalKL g h r n) hm_mem
    linarith

/-- Achievability: for `1 ≤ j ≤ n`, there exists a `j`-region partition of `{0, ..., n - 1}`
achieving `partitionKL g h P = dpKL g h n j`. -/
theorem exists_partition_eq_dpKL {N : ℕ} (g h : Fin N → ℝ) :
    ∀ {j n : ℕ}, 1 ≤ j → j ≤ n →
      ∃ P : DiscretePartition n j, partitionKL g h P = dpKL g h n j
  | 0, _, hj, _ => absurd hj (by omega)
  | 1, n, _, h1n => by
    refine ⟨DiscretePartition.single (by omega), ?_⟩
    unfold dpKL partitionKL DiscretePartition.single
    simp only [Fin.sum_univ_one]
    rfl
  | j + 2, n, _, hjn => by
    have hne : (Finset.Icc (j + 1) (n - 1)).Nonempty :=
      ⟨j + 1, Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩⟩
    obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_sup' hne
      (fun r ↦ dpKL g h r (j + 1) + intervalKL g h r n)
    have hm1 : j + 1 ≤ m := (Finset.mem_Icc.mp hm_mem).1
    have hm2 : m ≤ n - 1 := (Finset.mem_Icc.mp hm_mem).2
    have hmn : m < n := by omega
    obtain ⟨Q, hQ⟩ := exists_partition_eq_dpKL g h (j := j + 1) (n := m) (Nat.succ_pos j) hm1
    refine ⟨Q.snoc hmn, ?_⟩
    rw [partitionKL_snoc, hQ, dpKL]
    simp only [hne, ↓reduceDIte]
    exact hm_eq.symm

/-- `ThresMaxDivDP` (`main.tex:417–431, 693, 754`): reconstructs a `j`-region partition of the
first `n` segments achieving the exact maximum KL divergence `dpKL g h n j`. -/
noncomputable def dpPartition {N : ℕ} (g h : Fin N → ℝ) (n j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    DiscretePartition n j :=
  Classical.choose (exists_partition_eq_dpKL g h hj hjn)

/-- `dpPartition` achieves `dpKL g h n j` exactly. -/
theorem partitionKL_dpPartition {N : ℕ} (g h : Fin N → ℝ) (n j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    partitionKL g h (dpPartition g h n j hj hjn) = dpKL g h n j :=
  Classical.choose_spec (exists_partition_eq_dpKL g h hj hjn)

/-- Exact optimality of `dpPartition` (`ThresMaxDivDP`) over all `k`-region partitions of all `N`
segments (`main.tex:417–428`). -/
theorem klDivBits_le_dpKL {N k : ℕ} (g h : Fin N → ℝ) (hk : 1 ≤ k) (P : DiscretePartition N k) :
    klDivBits (P.regionSum g) (P.regionSum h) ≤ dpKL g h N k := by
  rw [← partitionKL_eq_klDivBits]
  exact partitionKL_le_dpKL g h hk P

/-- `dpKL` is nondecreasing in the number of regions `k` (`main.tex:533, 832`). -/
theorem dpKL_mono_k {N n k : ℕ} {g h : Fin N → ℝ}
    (hnN : n ≤ N) (hg : ∀ r, 0 ≤ g r) (hh : ∀ r, 0 < h r) (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    dpKL g h n k ≤ dpKL g h n (k + 1) := by
  let P := dpPartition g h n k hk (by omega)
  obtain ⟨Q, hPQ⟩ := exists_refinement_ge_kl hnN hg hh (Nat.le_succ k) hkn P
  calc
    dpKL g h n k = partitionKL g h P := (partitionKL_dpPartition g h n k hk (by omega)).symm
    _ ≤ partitionKL g h Q := hPQ
    _ ≤ dpKL g h n (k + 1) := partitionKL_le_dpKL g h (by omega) Q

/-! ### Compiling Counterexample to Literal Eq. `eq:recur` (`main.tex:426`) -/

/-- Literal transition term written in Eq. `eq:recur` (`main.tex:426`), in 1-indexed segment
coordinates `i ∈ {1, ..., n}`: `DP_KL(n - i, j - 1) + intervalKL([i..n])`. -/
noncomputable def literalRecurTerm {N : ℕ} (g h : Fin N → ℝ) (n j i : ℕ) : ℝ :=
  dpKL g h (n - i) (j - 1) + intervalKL g h (i - 1) n

/-- Compiling counterexample to literal Eq. `eq:recur` (`main.tex:426`):
for `N = 3`, `k = 2`, `g = ![1/6, 1/6, 2/3]`, `h = ![1/3, 1/3, 1/3]`:
1. Both `g` and `h` are strictly positive discrete distributions summing to `1`.
2. The true maximum 2-region KL divergence is `dpKL g h 3 2 = 1 / 3` (achieved by `{0, 1} ∪ {2}`).
3. For `i = 1` and `i = 2` (the indices with nonempty prefix `n - i ≥ 1`), the literal recurrence
   term is strictly smaller than `1 / 3` (missing the optimal split completely).
4. For `i = 3` (`n - i = 0`, empty prefix), the literal recurrence term equals `2 / 3 > 1 / 3`
   (inflating the value above the true maximum by dropping segments `0` and `1`). -/
theorem eq_recur_literal_counterexample :
    let g : Fin 3 → ℝ := ![1 / 6, 1 / 6, 2 / 3]
    let h : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    (∀ r, 0 < g r) ∧ (∀ r, 0 < h r) ∧ (∑ r, g r = 1) ∧ (∑ r, h r = 1) ∧
    dpKL g h 3 2 = 1 / 3 ∧
    literalRecurTerm g h 3 2 1 < 1 / 3 ∧
    literalRecurTerm g h 3 2 2 < 1 / 3 ∧
    literalRecurTerm g h 3 2 3 = 2 / 3 ∧
    1 / 3 < literalRecurTerm g h 3 2 3 := by
  intro g h
  have hg_pos : ∀ r : Fin 3, 0 < g r := by
    intro r; fin_cases r <;> norm_num [g]
  have hh_pos : ∀ r : Fin 3, 0 < h r := by
    intro r; fin_cases r <;> norm_num [h]
  have hsumg : ∑ r : Fin 3, g r = 1 := by
    simp only [Fin.sum_univ_three, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hsumh : ∑ r : Fin 3, h r = 1 := by
    simp only [Fin.sum_univ_three, h, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have h01g : intervalSum g 0 1 = 1 / 6 := by
    rw [intervalSum_singleton g (by omega)]; rfl
  have h01h : intervalSum h 0 1 = 1 / 3 := by
    rw [intervalSum_singleton h (by omega)]; rfl
  have h12g : intervalSum g 1 2 = 1 / 6 := by
    rw [intervalSum_singleton g (by omega)]; rfl
  have h12h : intervalSum h 1 2 = 1 / 3 := by
    rw [intervalSum_singleton h (by omega)]; rfl
  have h23g : intervalSum g 2 3 = 2 / 3 := by
    rw [intervalSum_singleton g (by omega)]; rfl
  have h23h : intervalSum h 2 3 = 1 / 3 := by
    rw [intervalSum_singleton h (by omega)]; rfl
  have h02g : intervalSum g 0 2 = 1 / 3 := by
    rw [← intervalSum_add g (by omega : 0 ≤ 1) (by omega : 1 ≤ 2), h01g, h12g]; norm_num
  have h02h : intervalSum h 0 2 = 2 / 3 := by
    rw [← intervalSum_add h (by omega : 0 ≤ 1) (by omega : 1 ≤ 2), h01h, h12h]; norm_num
  have h13g : intervalSum g 1 3 = 5 / 6 := by
    rw [← intervalSum_add g (by omega : 1 ≤ 2) (by omega : 2 ≤ 3), h12g, h23g]; norm_num
  have h13h : intervalSum h 1 3 = 2 / 3 := by
    rw [← intervalSum_add h (by omega : 1 ≤ 2) (by omega : 2 ≤ 3), h12h, h23h]; norm_num
  have h03g : intervalSum g 0 3 = 1 := by rw [intervalSum_zero_N, hsumg]
  have h03h : intervalSum h 0 3 = 1 := by rw [intervalSum_zero_N, hsumh]
  have h00g : intervalSum g 0 0 = 0 := by
    unfold intervalSum
    have : Finset.univ.filter (fun r : Fin 3 ↦ 0 ≤ r.val ∧ r.val < 0) = ∅ := by ext r; simp
    rw [this, Finset.sum_empty]
  have hkl00 : intervalKL g h 0 0 = 0 := by unfold intervalKL; rw [h00g, zero_mul]
  have hkl01 : intervalKL g h 0 1 = -1 / 6 := by
    unfold intervalKL
    rw [h01g, h01h, show (1 / 6 : ℝ) / (1 / 3) = (2 : ℝ)⁻¹ by norm_num,
      Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
    ring
  have hkl02 : intervalKL g h 0 2 = -1 / 3 := by
    unfold intervalKL
    rw [h02g, h02h, show (1 / 3 : ℝ) / (2 / 3) = (2 : ℝ)⁻¹ by norm_num,
      Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
    ring
  have hkl23 : intervalKL g h 2 3 = 2 / 3 := by
    unfold intervalKL
    rw [h23g, h23h, show (2 / 3 : ℝ) / (1 / 3) = 2 by norm_num,
      Real.logb_self_eq_one (by norm_num)]
    ring
  have hkl03 : intervalKL g h 0 3 = 0 := by
    unfold intervalKL
    rw [h03g, h03h, div_one, Real.logb_one, mul_zero]
  have hkl13_lt : intervalKL g h 1 3 < 1 / 3 := by
    unfold intervalKL
    rw [h13g, h13h, show (5 / 6 : ℝ) / (2 / 3) = 5 / 4 by norm_num]
    have hlog_lt : Real.logb 2 (5 / 4) < 2 / 5 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
      have hpow : ((5 / 4 : ℝ) ^ (5 : ℕ)) < ((2 : ℝ) ^ (2 / 5 : ℝ)) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 / 5 : ℝ)) 5,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 5 (by positivity) hpow
    linarith
  have hsplit1_lt : intervalKL g h 0 1 + intervalKL g h 1 3 < 1 / 3 := by linarith
  have hsplit2_eq : intervalKL g h 0 2 + intervalKL g h 2 3 = 1 / 3 := by linarith
  have hdp32 : dpKL g h 3 2 = 1 / 3 := by
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    have hne : (Finset.Icc 1 2).Nonempty := ⟨1, by decide⟩
    change (if hne' : (Finset.Icc 1 2).Nonempty then
      (Finset.Icc 1 2).sup' hne' (fun m ↦ dpKL g h m 1 + intervalKL g h m 3) else 0) = 1 / 3
    simp only [hne, ↓reduceDIte]
    have hsup : (Finset.Icc 1 2).sup' hne (fun m ↦ dpKL g h m 1 + intervalKL g h m 3) =
        max (intervalKL g h 0 1 + intervalKL g h 1 3)
          (intervalKL g h 0 2 + intervalKL g h 2 3) := by
      have heq : (Finset.Icc 1 2).sup' hne (fun m ↦ dpKL g h m 1 + intervalKL g h m 3) =
          ({1, 2} : Finset ℕ).sup' (by rw [← hIcc]; exact hne)
            (fun m ↦ dpKL g h m 1 + intervalKL g h m 3) := by
        congr 1
      rw [heq, Finset.sup'_insert (Finset.singleton_nonempty 2), Finset.sup'_singleton]
      rfl
    rw [hsup, hsplit2_eq, max_eq_right (le_of_lt hsplit1_lt)]
  refine ⟨hg_pos, hh_pos, hsumg, hsumh, hdp32, ?_, ?_, ?_, ?_⟩
  · unfold literalRecurTerm
    change dpKL g h 2 1 + intervalKL g h 0 3 < 1 / 3
    change intervalKL g h 0 2 + intervalKL g h 0 3 < 1 / 3
    linarith
  · unfold literalRecurTerm
    change dpKL g h 1 1 + intervalKL g h 1 3 < 1 / 3
    change intervalKL g h 0 1 + intervalKL g h 1 3 < 1 / 3
    exact hsplit1_lt
  · unfold literalRecurTerm
    change dpKL g h 0 1 + intervalKL g h 2 3 = 2 / 3
    change intervalKL g h 0 0 + intervalKL g h 2 3 = 2 / 3
    linarith
  · unfold literalRecurTerm
    change 1 / 3 < dpKL g h 0 1 + intervalKL g h 2 3
    change 1 / 3 < intervalKL g h 0 0 + intervalKL g h 2 3
    linarith

/-! ### Algorithm 2 (`appendix:alg:sol_relaxed`, `main.tex:683–727`) -/

/-- Threshold partition produced by Algorithm 2 (`appendix:alg:sol_relaxed`, `main.tex:719`):
uses `ThresMaxDivDP` (`dpPartition`) on the full discretized array. -/
noncomputable def algSolRelaxedPartition {N : ℕ} (g h : Fin N → ℝ) (k : ℕ)
    (hk : 1 ≤ k) (hkN : k ≤ N) : DiscretePartition N k :=
  dpPartition g h N k hk hkN

/-- False positive rate vector produced by Algorithm 2 (`appendix:alg:sol_relaxed`,
`main.tex:721–722`): runs Algorithm 1 (`optimalFPR`) on the DP region densities. -/
noncomputable def algSolRelaxedFPR {N : ℕ} (g h : Fin N → ℝ) (F : ℝ) (k : ℕ)
    (hk : 1 ≤ k) (hkN : k ≤ N) : Fin k → ℝ :=
  let P := algSolRelaxedPartition g h k hk hkN
  optimalFPR (P.regionSum g) (P.regionSum h) F

/-- Algorithm 2 always outputs a general-feasible FPR vector achieving exact overall FPR `F`
(`main.tex:449, 683–727`). -/
theorem algSolRelaxed_feasible {N k : ℕ} {g h : Fin N → ℝ} {F : ℝ}
    (hk : 1 ≤ k) (hkN : k ≤ N) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hg : ∀ r, 0 < g r) (hh : ∀ r, 0 < h r)
    (hsumg : ∑ r : Fin N, g r = 1) (hsumh : ∑ r : Fin N, h r = 1) :
    let P := algSolRelaxedPartition g h k hk hkN
    let f := algSolRelaxedFPR g h F k hk hkN
    IsGeneralFeasible (P.regionSum h) F f ∧ overallFPR (P.regionSum h) f = F := by
  intro P f
  have hPg : ∀ i, 0 < P.regionSum g i := P.regionSum_pos hg
  have hPh : ∀ i, 0 < P.regionSum h i := P.regionSum_pos hh
  have hPg_sum : ∑ i, P.regionSum g i = 1 := by rw [P.sum_regionSum, hsumg]
  have hPh_sum : ∑ i, P.regionSum h i = 1 := by rw [P.sum_regionSum, hsumh]
  obtain ⟨_, _, _, _, hbudget⟩ := optimalFPR_spec hF0 hF1 hPg hPh hPg_sum hPh_sum
  exact ⟨optimalFPR_feasible hF0 hF1 hPg hPh hPg_sum hPh_sum, hbudget⟩

/-- When the relaxed FPRs at the DP thresholds all satisfy `F · g_i / h_i ≤ 1`, Algorithm 2
is globally optimal for the discrete general optimization problem over ALL `k`-region partitions
`Q : DiscretePartition N k` and ALL general-feasible FPR vectors `f` (`main.tex:440–442`). -/
theorem algSolRelaxed_optimal_of_le_one {N k : ℕ} {S_size c F : ℝ} {g h : Fin N → ℝ}
    (hk : 1 ≤ k) (hkN : k ≤ N) (hS : 0 ≤ S_size) (hc : 0 < c) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hg : ∀ r, 0 < g r) (hh : ∀ r, 0 < h r)
    (hsumg : ∑ r : Fin N, g r = 1) (hsumh : ∑ r : Fin N, h r = 1)
    (hle1 : ∀ i : Fin k,
      relaxedOptimalFPR F ((algSolRelaxedPartition g h k hk hkN).regionSum g)
        ((algSolRelaxedPartition g h k hk hkN).regionSum h) i ≤ 1)
    (Q : DiscretePartition N k) (f : Fin k → ℝ)
    (hf : IsGeneralFeasible (Q.regionSum h) F f) :
    let P := algSolRelaxedPartition g h k hk hkN
    backupSpace S_size c (P.regionSum g) (algSolRelaxedFPR g h F k hk hkN) ≤
      backupSpace S_size c (Q.regionSum g) f := by
  intro P
  have hPg : ∀ i, 0 < P.regionSum g i := P.regionSum_pos hg
  have hPh : ∀ i, 0 < P.regionSum h i := P.regionSum_pos hh
  have hPg_sum : ∑ i, P.regionSum g i = 1 := by rw [P.sum_regionSum, hsumg]
  have hPh_sum : ∑ i, P.regionSum h i = 1 := by rw [P.sum_regionSum, hsumh]
  have hQg : ∀ i, 0 < Q.regionSum g i := Q.regionSum_pos hg
  have hQh : ∀ i, 0 < Q.regionSum h i := Q.regionSum_pos hh
  have hQg_sum : ∑ i, Q.regionSum g i = 1 := by rw [Q.sum_regionSum, hsumg]
  have hP_rel_feas :
      IsGeneralFeasible (P.regionSum h) F
        (relaxedOptimalFPR F (P.regionSum g) (P.regionSum h)) :=
    (relaxedOptimalFPR_general_optimal_of_le_one hS hc hF0 hPg hPh hPg_sum hle1).1
  have hkl_le : klDivBits (Q.regionSum g) (Q.regionSum h) ≤
      klDivBits (P.regionSum g) (P.regionSum h) := by
    rw [← partitionKL_eq_klDivBits, ← partitionKL_eq_klDivBits]
    calc
      partitionKL g h Q ≤ dpKL g h N k := partitionKL_le_dpKL g h hk Q
      _ = partitionKL g h P := (partitionKL_dpPartition g h N k hk hkN).symm
  calc
    backupSpace S_size c (P.regionSum g) (algSolRelaxedFPR g h F k hk hkN)
        ≤ backupSpace S_size c (P.regionSum g)
            (relaxedOptimalFPR F (P.regionSum g) (P.regionSum h)) :=
      backupSpace_optimalFPR_le hS hc hF0 hF1 hPg hPh hPg_sum hPh_sum hP_rel_feas
    _ = c * (S_size * Real.logb 2 (1 / F) -
          S_size * klDivBits (P.regionSum g) (P.regionSum h)) :=
      backupSpace_relaxedOptimalFPR_eq hF0 hPg hPh hPg_sum
    _ ≤ c * (S_size * Real.logb 2 (1 / F) -
          S_size * klDivBits (Q.regionSum g) (Q.regionSum h)) := by
      have hcS : 0 ≤ c * S_size := mul_nonneg (le_of_lt hc) hS
      have hmul := mul_le_mul_of_nonneg_left hkl_le hcS
      linarith
    _ = backupSpace S_size c (Q.regionSum g)
          (relaxedOptimalFPR F (Q.regionSum g) (Q.regionSum h)) :=
      (backupSpace_relaxedOptimalFPR_eq hF0 hQg hQh hQg_sum).symm
    _ ≤ backupSpace S_size c (Q.regionSum g) f :=
      backupSpace_relaxedOptimalFPR_le hS hc hF0 hQg hQh hQg_sum hf.toRelaxed

end Papers.arxiv_2006_03176
