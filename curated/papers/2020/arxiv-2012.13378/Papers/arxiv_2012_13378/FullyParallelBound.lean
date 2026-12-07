module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Seyyed Ali Hashemi, Marco Mondelli, Arman
Fazeli, Alexander Vardy, John Cioffi, and Andrea Goldsmith, "Parallelism versus Latency in
Simplified Successive-Cancellation Decoding of Polar Codes", arXiv:2012.13378 (v1),
https://arxiv.org/abs/2012.13378v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2012_13378.UnpolarizedChannels
public import Papers.arxiv_2012_13378.PrunedTree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polar Butterfly Rate-0 Rule, Unpruned-Node Bridge, and Fully-Parallel Latency

This module connects `polarInfoSet` and `polarButterfly` to the pruned SSC decoding tree
(`unprunedNodesAtDepth`, `sscTreeLatency`) and proves the uniform $O(M^{1 - 1/\mu})$ subtree
pruning bound together with the fully-parallel $O(N^{1 - 1/\mu})$ SSC latency bound (Theorem 1 of
Mondelli et al., 2020) from Sections II-C and III of Hashemi, Mondelli, Fazeli, Vardy, Cioffi,
and Goldsmith, *Parallelism versus Latency in Simplified Successive-Cancellation Decoding of Polar
Codes* (`arXiv:2012.13378v1`), strictly under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_13378.polarButterfly_eq_false_of_forall_eq_false`,
  `Papers.arxiv_2012_13378.polarButterfly_subtree_eq_false_of_isRateZeroNode`: algebraic
  justification of the Rate-0 one-shot bit rule (Equation (14)).
- `Papers.arxiv_2012_13378.subtreeInfoSet_polarInfoSet`,
  `Papers.arxiv_2012_13378.exists_nat_unprunedNodesAtDepth_polarBhattacharyya_mem_Icc`,
  `Papers.arxiv_2012_13378.unpruned_root_polarBhattacharyya_mem_Icc`: bridge from `polarInfoSet`
  to `unprunedNodesAtDepth` and Lemma 2.
- `Papers.arxiv_2012_13378.exists_subtree_sscTreeLatency_le`,
  `Papers.arxiv_2012_13378.exists_fullyParallel_sscTreeLatency_le`: uniform $O(M^{1 - 1/\mu})$
  subtree pruning bound and fully-parallel SSC decoding latency $O(N^{1 - 1/\mu})$.

## Source correspondence

- `Papers.arxiv_2012_13378.polarButterfly_subtree_eq_false_of_isRateZeroNode` ↔ Equation (14)
  (Section II-C).
- `Papers.arxiv_2012_13378.exists_nat_unprunedNodesAtDepth_polarBhattacharyya_mem_Icc` ↔
   (Lemma 2, Section III).
- `Papers.arxiv_2012_13378.exists_subtree_sscTreeLatency_le`,
  `Papers.arxiv_2012_13378.exists_fullyParallel_sscTreeLatency_le` ↔ Theorem 1 of Mondelli et al.
  2020 (Sections I and III).
-/

public section

namespace Papers.arxiv_2012_13378

open scoped BigOperators
open Filter Finset Set InformationTheory MeasureTheory ProbabilityTheory

universe u

noncomputable section

/-! ### Part 1: Polar Butterfly Rate-0 Property and Unpruned-Node Bridge -/

/-- If an input vector `u : (Fin m → Bool) → Bool` vanishes identically, then its polar butterfly
transform `polarButterfly u` vanishes identically. -/
theorem polarButterfly_eq_false_of_forall_eq_false :
    ∀ {m : ℕ} {u : (Fin m → Bool) → Bool}, (∀ t, u t = false) → ∀ b, polarButterfly u b = false
  | 0, u, hu, b => by rw [polarButterfly_zero]; exact hu b
  | m + 1, u, hu, b => by
      rw [polarButterfly_succ]
      have h₀ := polarButterfly_eq_false_of_forall_eq_false
        (fun t ↦ hu (@Fin.cons m (fun _ ↦ Bool) false t)) (Fin.tail b)
      have h₁ := polarButterfly_eq_false_of_forall_eq_false
        (fun t ↦ hu (@Fin.cons m (fun _ ↦ Bool) true t)) (Fin.tail b)
      cases b 0 <;> simp [h₀, h₁]

/-- Algebraic justification of the SSC Rate-0 bit rule (Equation (14)): at any Rate-0 node
$v$ at depth $d \le n$, freezing all leaf bits outside $A$ forces the induced subtree butterfly
transform to vanish identically on `Fin (n - d) → Bool`. -/
theorem polarButterfly_subtree_eq_false_of_isRateZeroNode {n d : ℕ} (hd : d ≤ n)
    {A : Finset (Fin n → Bool)} {v : Fin d → Bool} (hv : IsRateZeroNode A v)
    {u : (Fin n → Bool) → Bool} (hfrz : ∀ b ∉ A, u b = false) (b : Fin (n - d) → Bool) :
    polarButterfly (fun t : Fin (n - d) → Bool ↦ u (treeNodeLeaf hd v t)) b = false := by
  refine polarButterfly_eq_false_of_forall_eq_false (fun t ↦ hfrz _ ?_) b
  exact (isRateZeroNode_iff A v).mp hv _ (image_treeNodeLeaf hd v ▸ Finset.mem_image_of_mem _
    (Finset.mem_univ t))

private lemma treeNodeLeaf_eq_appendBits {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool)
    (u : Fin (n - k) → Bool) :
    treeNodeLeaf hk v u = appendBits hk v u := by
  funext i
  by_cases h : (i : ℕ) < k
  · simp [appendBits_apply, h]
  · have hge : k ≤ (i : ℕ) := Nat.le_of_not_lt h
    simp [treeNodeLeaf_apply_ge hk v u hge, appendBits_apply, h]

/-- Exact subtree restriction identity for `polarInfoSet`: the induced information set below a
depth-$k$ node $v$ ($k \le n$) is the polar information set of the synthetic channel $W_k^{(v)}$
with scaled error budget $p_e / 2^k$. -/
theorem subtreeInfoSet_polarInfoSet {Y : Type u} [MeasurableSpace Y] (p_e : ℝ)
    (W : Kernel Bool Y) [IsMarkovKernel W] {n k : ℕ} (hk : k ≤ n) (v : Fin k → Bool) :
    subtreeInfoSet hk (polarInfoSet p_e W n) v =
      polarInfoSet (p_e / (2 : ℝ) ^ k) (polarSyntheticChannel W v) (n - k) := by
  ext u
  rw [mem_subtreeInfoSet, treeNodeLeaf_eq_appendBits]
  exact appendBits_mem_polarInfoSet_iff hk v u

private lemma polarInfoSet_zero_prefix_eq {Y : Type u} [MeasurableSpace Y] (p_e : ℝ)
    (W : Kernel Bool Y) (n : ℕ) :
    polarInfoSet (p_e / (2 : ℝ) ^ 0) (polarSyntheticChannel W Fin.elim0) (n - 0) =
      polarInfoSet p_e W n := by
  simp only [pow_zero, div_one, Nat.sub_zero, polarSyntheticChannel_zero]
  rfl

private lemma polarInfoSet_cast {p : ℝ} {Y : Type u} [MeasurableSpace Y] {W : Kernel Bool Y}
    {a b : ℕ} (hab : a = b) :
    (polarInfoSet p W b = Finset.univ → polarInfoSet p W a = Finset.univ) ∧
      (polarInfoSet p W b = ∅ → polarInfoSet p W a = ∅) := by
  subst hab
  exact ⟨id, id⟩

/-- **Polar-construction to SSC-pruning bridge**: for $p_e \in (0, 1)$, there exists $n_0$
(depending only on $p_e$) such that for all $n \ge n_0$, any binary-input Markov channel
`W : Kernel Bool Y`, and any unpruned node $u$ at depth $k$ inside a depth-$d$ subtree
($d + k < n$), the synthetic Bhattacharyya parameter $Z((W_d^{(v)})_k^{(u)})$ lies in
$[1/(2^n)^3, 1 - 1/(2^n)^3]$. -/
theorem exists_nat_unprunedNodesAtDepth_polarBhattacharyya_mem_Icc
    {p_e : ℝ} (hpe0 : 0 < p_e) (hpe1 : p_e < 1) :
    ∃ n₀ : ℕ, ∀ {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) [IsMarkovKernel W]
      {n d k : ℕ}, n₀ ≤ n → d + k < n → ∀ (v : Fin d → Bool) (u : Fin k → Bool),
        u ∈ unprunedNodesAtDepth
          (polarInfoSet (p_e / (2 : ℝ) ^ d) (polarSyntheticChannel W v) (n - d)) k →
        polarBhattacharyya (polarSyntheticChannel W v) u ∈
          Set.Icc (1 / ((2 : ℝ) ^ n) ^ 3) (1 - 1 / ((2 : ℝ) ^ n) ^ 3) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_polarCodeRate_eq_one_and_eq_zero hpe0 hpe1
  refine ⟨n₀, fun {Y} _ W _ {n d k} hn hdk v u hu ↦ ?_⟩
  set W' := polarSyntheticChannel W v
  have hk_le : k ≤ n - d := by omega
  rw [mem_unprunedNodesAtDepth, isUnprunedSSCNode_iff,
    isRateZeroNode_iff_subtreeInfoSet_eq_empty hk_le,
    isRateOneNode_iff_subtreeInfoSet_eq_univ hk_le, subtreeInfoSet_polarInfoSet] at hu
  have hdiv : (p_e / (2 : ℝ) ^ d) / (2 : ℝ) ^ k = p_e / (2 : ℝ) ^ (d + k) := by
    rw [div_div, ← pow_add]
  have hsub : n - d - k = n - (d + k) := Nat.sub_sub n d k
  have hrate := hn₀ (Y := PolarOutput (PolarOutput Y v) u) hn hdk (polarSyntheticChannel W' u)
  rw [← polarBhattacharyya_def W' u] at hrate
  have hnot_lo : ¬(polarBhattacharyya W' u ≤ 1 / ((2 : ℝ) ^ n) ^ 3) := by
    intro hle
    have h1 := (hrate.1 hle).1
    rw [← hdiv] at h1
    exact hu.2 ((polarInfoSet_cast hsub).1 h1)
  have hnot_hi : ¬(1 - 1 / ((2 : ℝ) ^ n) ^ 3 ≤ polarBhattacharyya W' u) := by
    intro hge
    have h0 := (hrate.2 hge).1
    rw [← hdiv] at h0
    exact hu.1 ((polarInfoSet_cast hsub).2 h0)
  exact ⟨(not_le.mp hnot_lo).le, (not_le.mp hnot_hi).le⟩

/-- Specialization of the subtree unpruned Bhattacharyya interval property to depth $d = 0$
at the root channel `W`. -/
theorem unpruned_root_polarBhattacharyya_mem_Icc {p_e : ℝ}
    {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) {n k : ℕ} (hk : k < n)
    (hspec : ∀ {d j : ℕ}, d + j < n → ∀ (v : Fin d → Bool) (u : Fin j → Bool),
      u ∈ unprunedNodesAtDepth
        (polarInfoSet (p_e / (2 : ℝ) ^ d) (polarSyntheticChannel W v) (n - d)) j →
      polarBhattacharyya (polarSyntheticChannel W v) u ∈
        Set.Icc (1 / ((2 : ℝ) ^ n) ^ 3) (1 - 1 / ((2 : ℝ) ^ n) ^ 3))
    {v : Fin k → Bool} (hv : v ∈ unprunedNodesAtDepth (polarInfoSet p_e W n) k) :
    polarBhattacharyya W v ∈ Set.Icc (1 / ((2 : ℝ) ^ n) ^ 3) (1 - 1 / ((2 : ℝ) ^ n) ^ 3) := by
  rw [← polarInfoSet_zero_prefix_eq p_e W n] at hv
  have hres := hspec (d := 0) (j := k) (by omega) Fin.elim0 v hv
  rw [polarBhattacharyya_def, polarSyntheticChannel_zero] at hres
  rw [polarBhattacharyya_def]
  exact hres

/-! ### Part 2: Uniform Subtree Pruning Bound and Fully-Parallel $O(N^{1 - 1/\mu})$ Latency -/

private lemma sum_Icc_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    (∑ t ∈ Finset.Icc a b, r ^ t) ≤ r ^ a / (1 - r) := by
  have hrange : ∀ m : ℕ, (∑ i ∈ Finset.range m, r ^ i) ≤ 1 / (1 - r) := fun m ↦ by
    rw [geom_sum_eq hr1.ne, show (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) by
      have : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne; field_simp; ring]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 m)) (sub_pos.mpr hr1).le
  have hsub : Finset.Icc a b ⊆ (Finset.range (b + 1)).image (fun i ↦ a + i) := fun t ht ↦ by
    have ht' := Finset.mem_Icc.mp ht
    exact Finset.mem_image.mpr ⟨t - a, Finset.mem_range.mpr (by omega), by omega⟩
  calc (∑ t ∈ Finset.Icc a b, r ^ t)
    _ ≤ ∑ t ∈ (Finset.range (b + 1)).image (fun i ↦ a + i), r ^ t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr0 _
    _ = r ^ a * ∑ i ∈ Finset.range (b + 1), r ^ i := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.add_left_cancel h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ pow_add r a _
    _ ≤ r ^ a * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (hrange _) (pow_nonneg hr0 a)
    _ = r ^ a / (1 - r) := mul_one_div _ _

private lemma inv_two_pow_cube_eq (n : ℕ) :
    1 / ((2 : ℝ) ^ n) ^ 3 = (2 : ℝ) ^ (-3 * (n : ℝ)) := by
  have hexp : -3 * (n : ℝ) = -(((3 * n : ℕ) : ℝ)) := by push_cast; ring
  rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, mul_comm 3 n, pow_mul]

/-- **Uniform unit-weight subtree pruning bound**: for any scaling-exponent upper bound $\mu$,
there exists $C > 0$ depending only on $\mu$ such that whenever $m \ge \frac{1}{4\mu} n$ and all
unpruned nodes at depths $j < m$ in subtree $B$ satisfy $Z((W')_j^{(u)}) \in [2^{-3n},
1 - 2^{-3n}]$, the fully-parallel SSC latency of $B$ is at most $C\,(2^m)^{1 - 1/\mu}$. -/
theorem exists_subtree_sscTreeLatency_le {μ : ℝ} (hμ : IsScalingExponentUpperBound μ) :
    ∃ C > 0, ∀ {Y' : Type u} [MeasurableSpace Y'] (W' : Kernel Bool Y') [IsMarkovKernel W']
      {n m : ℕ}, (1 / (4 * μ)) * (n : ℝ) ≤ (m : ℝ) → ∀ (B : Finset (Fin m → Bool)),
        (∀ j < m, ∀ u ∈ unprunedNodesAtDepth B j,
          polarBhattacharyya W' u ∈
            Set.Icc (1 / ((2 : ℝ) ^ n) ^ 3) (1 - 1 / ((2 : ℝ) ^ n) ^ 3)) →
        (sscTreeLatency B (2 ^ (m - 1)) : ℝ) ≤ C * ((2 : ℝ) ^ m) ^ (1 - 1 / μ) := by
  have hμ2 : 2 < μ := hμ.two_lt; have hμ_pos : 0 < μ := hμ.pos
  obtain ⟨c_lin, hc_lin_pos, hc_lin⟩ :=
    exists_card_unpolarized_linearExp_le hμ (ν := 24 * μ) (by positivity)
  set r : ℝ := (2 : ℝ) ^ (-(1 - 1 / μ))
  have hr_pos : 0 < r := by positivity
  have h1μ_pos : 0 < 1 - 1 / μ := by
    have : 1 / μ < 1 / 2 := one_div_lt_one_div_of_lt two_pos hμ2
    linarith
  have hr_lt : r < 1 :=
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr h1μ_pos)).trans_eq
      (Real.rpow_zero 2)
  set C : ℝ := 4 + (2 * c_lin) / (1 - r)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  refine ⟨C, by positivity, fun {Y'} _ W' _ {n m} hm_ge B hunp ↦ ?_⟩
  rw [sscTreeLatency_two_pow_pred B, Nat.cast_sum]
  simp_rw [Nat.cast_mul, Nat.cast_ofNat]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun j ↦ j ≤ m / 2)]
  have hpow_m : (2 : ℝ) ^ ((m : ℝ) * (1 - 1 / μ)) = ((2 : ℝ) ^ m) ^ (1 - 1 / μ) := by
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num)]
  have hhalf :
      (∑ j ∈ (Finset.range m).filter (fun j ↦ j ≤ m / 2),
          2 * ((unprunedNodesAtDepth B j).card : ℝ)) ≤
        4 * ((2 : ℝ) ^ m) ^ (1 - 1 / μ) := by
    have hsub : (Finset.range m).filter (fun j ↦ j ≤ m / 2) ⊆ Finset.range (m / 2 + 1) :=
      fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
    have hsum_pow : ∀ k : ℕ, (∑ j ∈ Finset.range k, (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, pow_succ]; linarith
    have hle_mhalf : (2 : ℝ) ^ (m / 2 + 1) ≤ 2 * ((2 : ℝ) ^ m) ^ (1 - 1 / μ) := by
      rw [pow_succ']
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← Real.rpow_natCast (2 : ℝ) (m / 2), ← hpow_m]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hm2 : ((m / 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ) := by
        have hnat : (2 * (m / 2) : ℕ) ≤ m := by omega
        linarith [show (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) by exact_mod_cast hnat]
      have h12 : (1 / 2 : ℝ) ≤ 1 - 1 / μ := by
        have : 1 / μ < 1 / 2 := one_div_lt_one_div_of_lt two_pos hμ2
        linarith
      rw [mul_comm (m : ℝ) (1 - 1 / μ)]
      exact hm2.trans (mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg m))
    calc (∑ j ∈ (Finset.range m).filter (fun j ↦ j ≤ m / 2),
            2 * ((unprunedNodesAtDepth B j).card : ℝ))
      _ ≤ ∑ j ∈ (Finset.range m).filter (fun j ↦ j ≤ m / 2), 2 * (2 : ℝ) ^ j := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact_mod_cast card_unprunedNodesAtDepth_le B j
      _ ≤ ∑ j ∈ Finset.range (m / 2 + 1), 2 * (2 : ℝ) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = 2 * ∑ j ∈ Finset.range (m / 2 + 1), (2 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (2 : ℝ) ^ (m / 2 + 1) := mul_le_mul_of_nonneg_left (hsum_pow _) (by norm_num)
      _ ≤ 2 * (2 * ((2 : ℝ) ^ m) ^ (1 - 1 / μ)) := mul_le_mul_of_nonneg_left hle_mhalf (by norm_num)
      _ = 4 * ((2 : ℝ) ^ m) ^ (1 - 1 / μ) := by ring
  have htop :
      (∑ j ∈ (Finset.range m).filter (fun j ↦ ¬(j ≤ m / 2)),
          2 * ((unprunedNodesAtDepth B j).card : ℝ)) ≤
        ((2 * c_lin) / (1 - r)) * ((2 : ℝ) ^ m) ^ (1 - 1 / μ) := by
    have hterm : ∀ j ∈ (Finset.range m).filter (fun j ↦ ¬(j ≤ m / 2)),
        2 * ((unprunedNodesAtDepth B j).card : ℝ) ≤
          2 * c_lin * ((2 : ℝ) ^ m) ^ (1 - 1 / μ) * r ^ (m - j) := fun j hj ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have hjm : m ≤ 2 * j := by omega
      have h3n : 3 * (n : ℝ) ≤ (24 * μ) * (j : ℝ) := by
        have hn_le_m : (n : ℝ) ≤ 4 * μ * (m : ℝ) := by
          have := mul_le_mul_of_nonneg_left hm_ge (by positivity : 0 ≤ 4 * μ)
          have hid : 4 * μ * ((1 / (4 * μ)) * (n : ℝ)) = (n : ℝ) := by
            have := hμ_pos.ne'; field_simp
          linarith
        have hm_le_j : (m : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast hjm
        nlinarith [mul_nonneg hμ_pos.le (Nat.cast_nonneg j)]
      have hthr : (2 : ℝ) ^ (-(24 * μ) * (j : ℝ)) ≤ 1 / ((2 : ℝ) ^ n) ^ 3 := by
        rw [inv_two_pow_cube_eq n]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hsub_u : unprunedNodesAtDepth B j ⊆ Finset.univ.filter fun u : Fin j → Bool ↦
          polarBhattacharyya W' u ∈
            Set.Icc ((2 : ℝ) ^ (-(24 * μ) * (j : ℝ)))
              (1 - (2 : ℝ) ^ (-(24 * μ) * (j : ℝ))) := fun u hu ↦ by
        have hmem := hunp j hj.1 u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hthr.trans hmem.1, by linarith [hmem.2]⟩
      have hcard_j : ((unprunedNodesAtDepth B j).card : ℝ) ≤
          c_lin * (2 : ℝ) ^ ((j : ℝ) * (1 - 1 / μ)) :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub_u)).trans (hc_lin W' j)
      have hpow_j : (2 : ℝ) ^ ((j : ℝ) * (1 - 1 / μ)) =
          ((2 : ℝ) ^ m) ^ (1 - 1 / μ) * r ^ (m - j) := by
        rw [← hpow_m, show r ^ (m - j) = (2 : ℝ) ^ (-(((m - j : ℕ) : ℝ) * (1 - 1 / μ))) by
          dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring,
          ← Real.rpow_add (by norm_num)]
        congr 1; rw [Nat.cast_sub hj.1.le]; ring
      rw [hpow_j] at hcard_j
      linarith
    have hsum_r : (∑ j ∈ Finset.range m, r ^ (m - j)) ≤ 1 / (1 - r) := by
      have hinj : Set.InjOn (fun j ↦ m - j) ↑(Finset.range m) :=
        fun j₁ hj₁ j₂ hj₂ (heq : m - j₁ = m - j₂) ↦ by
          simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂; omega
      have himg_sub : (Finset.range m).image (fun j ↦ m - j) ⊆ Finset.Icc 0 m := fun _ hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le m j⟩
      exact (Finset.sum_image hinj).symm.trans_le
        ((Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity).trans
          ((sum_Icc_pow_le hr_pos.le hr_lt 0 m).trans_eq (by simp)))
    have hsub_sum :
        (∑ j ∈ (Finset.range m).filter (fun j ↦ ¬(j ≤ m / 2)), r ^ (m - j)) ≤
          ∑ j ∈ Finset.range m, r ^ (m - j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    calc (∑ j ∈ (Finset.range m).filter (fun j ↦ ¬(j ≤ m / 2)),
            2 * ((unprunedNodesAtDepth B j).card : ℝ))
      _ ≤ ∑ j ∈ (Finset.range m).filter (fun j ↦ ¬(j ≤ m / 2)),
            2 * c_lin * ((2 : ℝ) ^ m) ^ (1 - 1 / μ) * r ^ (m - j) :=
          Finset.sum_le_sum hterm
      _ = (2 * c_lin * ((2 : ℝ) ^ m) ^ (1 - 1 / μ)) *
            ∑ j ∈ (Finset.range m).filter (fun j ↦ ¬(j ≤ m / 2)), r ^ (m - j) := by
          rw [Finset.mul_sum]
      _ ≤ (2 * c_lin * ((2 : ℝ) ^ m) ^ (1 - 1 / μ)) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left (hsub_sum.trans hsum_r) (by positivity)
      _ = ((2 * c_lin) / (1 - r)) * ((2 : ℝ) ^ m) ^ (1 - 1 / μ) := by ring
  dsimp [C]; linarith

/-- **Fully-parallel SSC decoding latency (Theorem 1 of Mondelli et al., 2020)**:
for any scaling-exponent upper bound $\mu$, there exists $C > 0$ depending only on $\mu$ such that
for any $p_e \in (0, 1)$, all sufficiently large $n$, any channel $W$, and any $P \ge 2^{n - 1}$,
the SSC decoding tree latency is at most $C\,(2^n)^{1 - 1/\mu}$. -/
theorem exists_fullyParallel_sscTreeLatency_le {μ : ℝ} (hμ : IsScalingExponentUpperBound μ) :
    ∃ C > 0, ∀ {p_e : ℝ}, 0 < p_e → p_e < 1 → ∃ n₀ : ℕ,
      ∀ {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) [IsMarkovKernel W] {n P : ℕ},
        n₀ ≤ n → 2 ^ (n - 1) ≤ P →
        (sscTreeLatency (polarInfoSet p_e W n) P : ℝ) ≤ C * ((2 : ℝ) ^ n) ^ (1 - 1 / μ) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_subtree_sscTreeLatency_le hμ
  refine ⟨C, hC_pos, fun {p_e} hpe0 hpe1 ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := exists_nat_unprunedNodesAtDepth_polarBhattacharyya_mem_Icc hpe0 hpe1
  refine ⟨n₀, fun {Y} _ W _ {n P} hn hP ↦ ?_⟩
  rw [sscTreeLatency_eq_of_two_pow_pred_le hP]
  have hm_ge : (1 / (4 * μ)) * (n : ℝ) ≤ (n : ℝ) := by
    have h4μ : 1 / (4 * μ) ≤ 1 := (div_le_one (by linarith [hμ.pos])).mpr (by linarith [hμ.two_lt])
    exact mul_le_of_le_one_left (Nat.cast_nonneg n) h4μ
  exact hC W hm_ge (polarInfoSet p_e W n) fun j hj u hu ↦
    unpruned_root_polarBhattacharyya_mem_Icc W hj (hn₀ W hn) hu

end

end Papers.arxiv_2012_13378
