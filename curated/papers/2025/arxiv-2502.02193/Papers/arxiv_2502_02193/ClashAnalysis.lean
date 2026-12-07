module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Walther, Wejdene Mansour, Johann
   Maximilian Zollner, Martin Werner, "Extending the Applicability of Bloom Filters by Relaxing
   their Parameter Constraints", arXiv:2502.02193, https://arxiv.org/abs/2502.02193, DOI:
   https://doi.org/10.1007/978-3-032-05727-3_2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02193.BlockBloom

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hash Clash Reduction in Variably-Sized Block Bloom Filters (`arXiv:2502.02193`, Theorem 3)

Formalization of Theorem 3 (Section 4, Equations (8)–(13)) of
*"Extending the Applicability of Bloom Filters by Relaxing their Parameter Constraints"*
(`arXiv:2502.02193`), showing that blocking strictly reduces hash clashes compared to a single
Bloom filter of equal total size `m = ∑_j m_j` for every `J > 1`.

## Main results

* `fpRate_half_clash_gt`, `fpRate_half_clash_gt_nat`: Equations (8)–(9) — hash clashes strictly
  increase the false positive probability at `foz = 0.5`.
* `sum_optimalK_eq`, `vsbbf_sum_optimalK_eq`: Equation (10) — the sum of optimal per-block hash
  counts equals `k* = (m / n) ln 2`.
* `clashSum_eq_clashApprox`, `clashApprox_sub_blockClashApprox`, `blockClashApprox_lt_clashApprox`,
  `vsbbf_blockClashApprox_lt_clashApprox`: Equations (11)–(13) (Theorem 3) — exact difference
  `p_clash - p_clash^Block = (J - 1) * α / 2 > 0` for all `J > 1`.
* `expectedCollidingPairs_eq_clashSum`, `exactClashProb_three_lt_clashSum`: exact probabilistic
  derivation showing `∑_{i=1}^{k-1} i / m` equals the expected number of colliding hash pairs
  (strictly exceeding the exact birthday clash probability at `k = 3, m ≥ 2`).
* `rbfBlockClash_lt_rbfClash`: strict clash reduction for the actual probabilistically activated
  RBF expected colliding-pair count for all `J > 1` and all real `α > 1 / m`.
* `exactNoClashProb_eq_injective_prob`, `exactBlockClashProb_lt_exactClashProb`: strict reduction
  of the exact birthday-problem clash probability `1 - ∏_j ∏_{i < k_j} (1 - i / m_j) < 1 - ∏_{i < k}
  (1 - i / m)` for all `J > 1` and proportional positive integer hash counts.
* `vsbbf_joint_nonvacuity_m11`: intended-domain non-vacuity witness on `m = 11` (`[8, 2, 1]`).
-/

public section

namespace Papers.arxiv_2502_02193

/-! ### Equations (8)–(10): Effect of hash clashes and sum of optimal hash counts -/

/-- Equations (8)–(9) (real exponents): at fraction of zeros `foz = 1 / 2`, having `o > 0`
clashing hash values strictly increases the false positive rate from `0.5 ^ k` to
`0.5 ^ (k - o)`. -/
theorem fpRate_half_clash_gt {k o : ℝ} (ho : 0 < o) :
    (1 / 2 : ℝ) ^ k < (1 / 2 : ℝ) ^ (k - o) := by
  exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by linarith)

/-- Equations (8)–(9) (natural exponents): for `0 < o ≤ k`, `(1 / 2) ^ k < (1 / 2) ^ (k - o)`. -/
theorem fpRate_half_clash_gt_nat {k o : ℕ} (ho : 0 < o) (hok : o ≤ k) :
    (1 / 2 : ℝ) ^ k < (1 / 2 : ℝ) ^ (k - o) := by
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)

/-- Equation (10) specialized to the binary block decomposition `binaryBlocks m`. -/
theorem vsbbf_sum_optimalK_eq (m : ℕ) (n : ℝ) :
    ∑ j : Fin (binaryBlocks m).length, optimalK ((binaryBlocks m).get j : ℝ) n =
      optimalK (m : ℝ) n := by
  rw [sum_optimalK_eq]
  have hsum : (∑ j : Fin (binaryBlocks m).length, ((binaryBlocks m).get j : ℝ)) = (m : ℝ) := by
    have hnat : (∑ j : Fin (binaryBlocks m).length, (binaryBlocks m).get j) = m := by
      rw [← List.sum_ofFn, List.ofFn_get, binaryBlocks_sum]
    exact_mod_cast hnat
  rw [hsum]

/-! ### Theorem 3, Equations (11)–(13): Clash comparison for single vs. Block Bloom filter -/

/-- Equation (11): the discrete clash sum `∑_{i=1}^{k-1} i / m`. -/
@[expose] noncomputable def clashSum (m : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 k, (i : ℝ) / m

/-- Closed-form quadratic clash expression `k * (k - 1) / (2 * m)` extending `clashSum` to real
hash counts `k : ℝ`. -/
@[expose] noncomputable def clashApprox (m k : ℝ) : ℝ :=
  k * (k - 1) / (2 * m)

/-- Equation (12): sum of per-block clash measures `∑ j, k_j * (k_j - 1) / (2 * m_j)`. -/
@[expose] noncomputable def blockClashApprox {J : ℕ} (ms ks : Fin J → ℝ) : ℝ :=
  ∑ j : Fin J, clashApprox (ms j) (ks j)

/-- For every natural number `k` and real `m`, `∑_{i=1}^{k-1} i / m = k * (k - 1) / (2 * m)`. -/
theorem clashSum_eq_clashApprox (m : ℝ) (k : ℕ) :
    clashSum m k = clashApprox m (k : ℝ) := by
  unfold clashSum clashApprox
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k' + 1), ih]
      push_cast
      ring

/-- Exact algebraic difference between single-filter and blocked clash measures under proportional
hash counts `k_j = α * m_j` and `k = α * ∑_j m_j`:
`p_clash - p_clash^Block = (J - 1) * α / 2`. -/
theorem clashApprox_sub_blockClashApprox {J : ℕ} {ms : Fin J → ℝ} (α : ℝ)
    (hms : ∀ j, ms j ≠ 0) (hsum : ∑ j, ms j ≠ 0) :
    clashApprox (∑ j, ms j) (α * ∑ j, ms j) - blockClashApprox ms (fun j ↦ α * ms j) =
      ((J : ℝ) - 1) * α / 2 := by
  unfold blockClashApprox clashApprox
  have hsingle :
      α * (∑ j, ms j) * (α * (∑ j, ms j) - 1) / (2 * ∑ j, ms j) =
        α ^ 2 * (∑ j, ms j) / 2 - α / 2 := by
    field_simp [hsum]
  have hblock :
      ∀ j : Fin J,
        α * ms j * (α * ms j - 1) / (2 * ms j) = α ^ 2 * ms j / 2 - α / 2 := by
    intro j
    field_simp [hms j]
  rw [hsingle, Finset.sum_congr rfl (fun j _ ↦ hblock j), Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_term :
      (∑ j : Fin J, α ^ 2 * ms j / 2) = α ^ 2 * (∑ j : Fin J, ms j) / 2 := by
    simp_rw [div_eq_mul_inv, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum_term]
  ring

/-- Theorem 3 (Equation (13)): for any `J > 1` blocks of positive lengths `ms : Fin J → ℝ` and
any positive hash density `α > 0`, the blocked clash measure is strictly smaller than the
single-filter clash measure. -/
theorem blockClashApprox_lt_clashApprox {J : ℕ} (hJ : 1 < J) {ms : Fin J → ℝ}
    (hms : ∀ j, 0 < ms j) {α : ℝ} (hα : 0 < α) :
    blockClashApprox ms (fun j ↦ α * ms j) < clashApprox (∑ j, ms j) (α * ∑ j, ms j) := by
  have hne : ∀ j, ms j ≠ 0 := fun j ↦ (hms j).ne'
  have hsum_pos : 0 < ∑ j, ms j := by
    have : Nonempty (Fin J) := ⟨⟨0, by omega⟩⟩
    exact Finset.sum_pos (fun j _ ↦ hms j) Finset.univ_nonempty
  have hdiff := clashApprox_sub_blockClashApprox α hne hsum_pos.ne'
  have hJ_real : (1 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hpos : 0 < ((J : ℝ) - 1) * α / 2 := by
    have : 0 < (J : ℝ) - 1 := by linarith
    positivity
  linarith

/-- Theorem 3 specialized directly to a Variably-Sized Block Bloom Filter (`IsVariableSized m`)
with optimal hash counts `k_j* = optimalK m_j n` and `k* = optimalK m n`. -/
theorem vsbbf_blockClashApprox_lt_clashApprox {m : ℕ} (hm : IsVariableSized m) {n : ℝ}
    (hn : 0 < n) :
    blockClashApprox (fun j : Fin (binaryBlocks m).length ↦ ((binaryBlocks m).get j : ℝ))
      (fun j ↦ optimalK ((binaryBlocks m).get j : ℝ) n) <
    clashApprox (m : ℝ) (optimalK (m : ℝ) n) := by
  have hJ : 1 < (binaryBlocks m).length := by
    rw [binaryBlocks_length]
    have := (isVariableSized_iff_two_le_hammingWeight m).mp hm
    omega
  have hms : ∀ j : Fin (binaryBlocks m).length, (0 : ℝ) < ((binaryBlocks m).get j : ℝ) :=
    fun j ↦ Nat.cast_pos.mpr (binaryBlocks_pos m _ (List.get_mem _ _))
  have hα : 0 < Real.log 2 / n := div_pos (Real.log_pos (by norm_num)) hn
  have hsum : (∑ j : Fin (binaryBlocks m).length, ((binaryBlocks m).get j : ℝ)) = (m : ℝ) := by
    have hnat : (∑ j : Fin (binaryBlocks m).length, (binaryBlocks m).get j) = m := by
      rw [← List.sum_ofFn, List.ofFn_get, binaryBlocks_sum]
    exact_mod_cast hnat
  have hlt := blockClashApprox_lt_clashApprox hJ hms hα
  have hopt_eq : ∀ x : ℝ, Real.log 2 / n * x = optimalK x n :=
    fun x ↦ (optimalK_eq_density_mul x n).symm
  simpa only [hsum, hopt_eq] using hlt

/-! ### Exact probabilistic derivation of Equation (11) as expected colliding hash pairs -/

/-- Number of ordered pairs `(a, b)` with `a < b` of hash indices colliding under
`h : Fin k → Fin m`. -/
def collidingPairCount {m k : ℕ} (h : Fin k → Fin m) : ℕ :=
  (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2 ∧ h p.1 = h p.2)).card

/-- Uniform expected number of colliding hash pairs across all `h : Fin k → Fin m`. -/
noncomputable def expectedCollidingPairs (m k : ℕ) : ℝ :=
  (∑ h : Fin k → Fin m, (collidingPairCount h : ℝ)) / (Fintype.card (Fin k → Fin m) : ℝ)

private theorem card_fun_eq_at_pair {m k : ℕ} {a b : Fin k} (hne : a ≠ b) :
    (Finset.univ.filter (fun h : Fin k → Fin m ↦ h a = h b)).card = m ^ (k - 1) := by
  have hbij :
      (Finset.univ.filter (fun h : Fin k → Fin m ↦ h a = h b)).card =
        (Finset.univ : Finset ({i : Fin k // i ≠ b} → Fin m)).card := by
    refine Finset.card_bij (fun h _ i ↦ h i.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro h₁ hh₁ h₂ hh₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh₁ hh₂
      funext i
      by_cases hi : i = b
      · subst hi
        rw [← hh₁, ← hh₂]
        exact congrFun heq ⟨a, hne⟩
      · exact congrFun heq ⟨i, hi⟩
    · intro f _
      refine ⟨fun i ↦ if hi : i = b then f ⟨a, hne⟩ else f ⟨i, hi⟩, ?_, ?_⟩
      · simp [hne]
      · funext ⟨i, hi⟩
        simp [hi]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hsub : Fintype.card {i : Fin k // i ≠ b} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  rw [hsub]

private theorem card_lt_pairs (k : ℕ) :
    (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)).card = k * (k - 1) / 2 := by
  have hsum :
      (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)).card =
        ∑ j : Fin k, j.val := by
    have hcard :
        (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)).card =
          ∑ j : Fin k, (Finset.univ.filter (fun i : Fin k ↦ i < j)).card := by
      have h1 :
          (Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)).card =
            ∑ p : Fin k × Fin k, if p.1 < p.2 then 1 else 0 := by
        rw [Finset.card_filter]
      rw [h1, Fintype.sum_prod_type_right]
      congr 1
      ext j
      rw [Finset.card_filter]
    rw [hcard]
    congr 1
    ext j
    rw [← Finset.card_range j.val]
    refine Finset.card_bij (fun (i : Fin k) _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro n hn
      rw [Finset.mem_range] at hn
      exact ⟨⟨n, lt_trans hn j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
  rw [hsum, Fin.sum_univ_eq_sum_range (fun n ↦ n)]
  exact Finset.sum_range_id k

/-- Exact probabilistic meaning of Equation (11): over uniform independent hash functions
`Fin k → Fin m` (`m > 0`), the expected number of colliding hash pairs equals
`clashSum m k = ∑_{i=1}^{k-1} i / m = k * (k - 1) / (2 * m)`. -/
theorem expectedCollidingPairs_eq_clashSum {m : ℕ} (hm : 0 < m) (k : ℕ) :
    expectedCollidingPairs m k = clashSum (m : ℝ) k := by
  rw [clashSum_eq_clashApprox]
  unfold expectedCollidingPairs clashApprox collidingPairCount
  cases k with
  | zero => simp
  | succ k' =>
    have hswap :
        (∑ h : Fin (k' + 1) → Fin m,
          ((Finset.univ.filter
            (fun p : Fin (k' + 1) × Fin (k' + 1) ↦ p.1 < p.2 ∧ h p.1 = h p.2)).card : ℝ)) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin (k' + 1) × Fin (k' + 1) ↦ p.1 < p.2),
          ((Finset.univ.filter (fun h : Fin (k' + 1) → Fin m ↦ h p.1 = h p.2)).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro p _
      by_cases hp : p.1 < p.2
      · simp [hp]
      · simp [hp]
    rw [hswap]
    have hterm :
        ∀ p ∈ Finset.univ.filter (fun p : Fin (k' + 1) × Fin (k' + 1) ↦ p.1 < p.2),
          ((Finset.univ.filter (fun h : Fin (k' + 1) → Fin m ↦ h p.1 = h p.2)).card : ℝ) =
            (m : ℝ) ^ k' := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hc := card_fun_eq_at_pair (m := m) (ne_of_lt hp)
      simp only [Nat.add_sub_cancel] at hc
      rw [hc]
      norm_cast
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_lt_pairs]
    have heven : 2 ∣ (k' + 1) * k' := Nat.even_mul_pred_self (k' + 1) |>.two_dvd
    have hpair_cast : (((k' + 1) * k' / 2 : ℕ) : ℝ) = ((k' + 1 : ℝ) * (k' : ℝ)) / 2 := by
      rw [Nat.cast_div heven (by norm_num)]
      push_cast
      ring
    simp only [Nat.add_sub_cancel, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [hpair_cast, pow_succ]
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    have hpow_ne : (m : ℝ) ^ k' ≠ 0 := pow_ne_zero k' hm_ne
    push_cast
    field_simp [hm_ne, hpow_ne]
    ring

/-! ### Strict clash reduction for actual operational RBFs (arbitrary real `α > 1 / m`) -/

/-- Actual operational RBF expected number of colliding hash pairs for block size `m` and real
hash parameter `k`: since `K = ⌊k⌋₊` with probability `1 - p` and `K = ⌊k⌋₊ + 1` with
probability `p = k - ⌊k⌋₊`, `E[K(K - 1)] / (2 * m) = ⌊k⌋₊ * (⌊k⌋₊ - 1 + 2 * p) / (2 * m)`. -/
@[expose] noncomputable def rbfExpectedPairs (m k : ℝ) : ℝ :=
  (⌊k⌋₊ : ℝ) * ((⌊k⌋₊ : ℝ) - 1 + 2 * (k - (⌊k⌋₊ : ℝ))) / (2 * m)

private noncomputable def rbfPairRatio (x : ℝ) : ℝ :=
  (⌊x⌋₊ : ℝ) * ((⌊x⌋₊ : ℝ) - 1 + 2 * (x - (⌊x⌋₊ : ℝ))) / (2 * x)

private theorem rbfExpectedPairs_eq_mul_ratio {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    rbfExpectedPairs m (α * m) = α * rbfPairRatio (α * m) := by
  unfold rbfExpectedPairs rbfPairRatio
  field_simp [hm.ne', hα.ne']

private theorem rbfPairRatio_zero_of_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    rbfPairRatio x = 0 := by
  unfold rbfPairRatio
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · simp
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt
    rw [hfl]
    simp

private theorem rbfPairRatio_pos_of_one_lt {x : ℝ} (hx : 1 < x) :
    0 < rbfPairRatio x := by
  unfold rbfPairRatio
  have hx0 : 0 < x := by linarith
  have hfl : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx.le
  have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
  rcases eq_or_lt_of_le hfl with h1 | hgt
  · rw [← h1]
    have : 0 < 2 * (x - 1) := by linarith
    have : (1 : ℝ) * ((1 : ℝ) - 1 + 2 * (x - (1 : ℝ))) = 2 * (x - 1) := by ring
    simp only [Nat.cast_one]
    positivity
  · have hge2 : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hgt
    have hterm : 0 < (⌊x⌋₊ : ℝ) - 1 + 2 * (x - (⌊x⌋₊ : ℝ)) := by linarith
    positivity

private theorem rbfPairRatio_strictMonoOn_Ici_one :
    StrictMonoOn rbfPairRatio (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := hx
  have hy1 : 1 ≤ y := hy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hflx_le_y : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy.le
  have hflx_pos : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx1
  have hfly_pos : 1 ≤ ⌊y⌋₊ := Nat.floor_pos.mpr hy1
  have hform : ∀ z : ℝ, 1 ≤ z →
      rbfPairRatio z = (⌊z⌋₊ : ℝ) - (⌊z⌋₊ : ℝ) * ((⌊z⌋₊ : ℝ) + 1) / (2 * z) := by
    intro z hz
    unfold rbfPairRatio
    have hz0 : z ≠ 0 := by linarith
    field_simp [hz0]
    ring
  rcases eq_or_lt_of_le hflx_le_y with heq | hlt
  · rw [hform x hx1, hform y hy1, heq]
    have hnum_pos : 0 < (⌊y⌋₊ : ℝ) * ((⌊y⌋₊ : ℝ) + 1) := by
      have : (0 : ℝ) < (⌊y⌋₊ : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hdiv : (⌊y⌋₊ : ℝ) * ((⌊y⌋₊ : ℝ) + 1) / (2 * y) <
        (⌊y⌋₊ : ℝ) * ((⌊y⌋₊ : ℝ) + 1) / (2 * x) :=
      div_lt_div_of_pos_left hnum_pos (by linarith) (by linarith)
    linarith
  · have hx_lt_succ : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one x
    have hsucc_le_fly : ⌊x⌋₊ + 1 ≤ ⌊y⌋₊ := hlt
    have hfly_le_y : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
    have hstep1 : rbfPairRatio x < ((⌊x⌋₊ : ℝ)) / 2 := by
      rw [hform x hx1]
      have hnum_pos : 0 < (⌊x⌋₊ : ℝ) * ((⌊x⌋₊ : ℝ) + 1) := by
        have : (0 : ℝ) < (⌊x⌋₊ : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      have hdiv : (⌊x⌋₊ : ℝ) * ((⌊x⌋₊ : ℝ) + 1) / (2 * ((⌊x⌋₊ : ℝ) + 1)) <
          (⌊x⌋₊ : ℝ) * ((⌊x⌋₊ : ℝ) + 1) / (2 * x) :=
        div_lt_div_of_pos_left hnum_pos (by linarith) (by push_cast at hx_lt_succ; linarith)
      have hsimp : (⌊x⌋₊ : ℝ) * ((⌊x⌋₊ : ℝ) + 1) / (2 * ((⌊x⌋₊ : ℝ) + 1)) = (⌊x⌋₊ : ℝ) / 2 := by
        have hpos : (⌊x⌋₊ : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hpos]
      linarith
    have hstep2 : ((⌊y⌋₊ : ℝ) - 1) / 2 ≤ rbfPairRatio y := by
      rw [hform y hy1]
      have hnum_pos : 0 < (⌊y⌋₊ : ℝ) * ((⌊y⌋₊ : ℝ) + 1) := by
        have : (0 : ℝ) < (⌊y⌋₊ : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      have hdiv : (⌊y⌋₊ : ℝ) * ((⌊y⌋₊ : ℝ) + 1) / (2 * y) ≤
          (⌊y⌋₊ : ℝ) * ((⌊y⌋₊ : ℝ) + 1) / (2 * (⌊y⌋₊ : ℝ)) :=
        div_le_div_of_nonneg_left hnum_pos.le (by positivity) (by linarith)
      have hsimp : (⌊y⌋₊ : ℝ) * ((⌊y⌋₊ : ℝ) + 1) / (2 * (⌊y⌋₊ : ℝ)) = ((⌊y⌋₊ : ℝ) + 1) / 2 := by
        have hpos : (⌊y⌋₊ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
        field_simp [hpos]
      linarith
    have hmid : (⌊x⌋₊ : ℝ) / 2 ≤ ((⌊y⌋₊ : ℝ) - 1) / 2 := by
      have : (⌊x⌋₊ : ℝ) + 1 ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hsucc_le_fly
      linarith
    linarith

private theorem rbfPairRatio_bounds_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    x / 2 - 1 / 2 ≤ rbfPairRatio x ∧ rbfPairRatio x ≤ x / 2 - 3 / 8 := by
  unfold rbfPairRatio
  set n : ℝ := (⌊x⌋₊ : ℝ)
  set p : ℝ := x - n
  have hn1 : (1 : ℝ) ≤ n := by
    have h1 : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
    change (1 : ℝ) ≤ (⌊x⌋₊ : ℝ)
    exact_mod_cast h1
  have hp0 : 0 ≤ p := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hp1 : p < 1 := by
    have : x < n + 1 := Nat.lt_floor_add_one x
    linarith
  have hx_eq : x = n + p := by ring
  have h2x_pos : 0 < 2 * x := by linarith
  have hdiff : x / 2 - n * (n - 1 + 2 * p) / (2 * x) = (n + p ^ 2) / (2 * x) := by
    field_simp [h2x_pos.ne']
    rw [hx_eq]
    ring
  constructor
  · have hle : (n + p ^ 2) / (2 * x) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h2x_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hx_eq]
    linarith
  · have hge : 3 / 8 ≤ (n + p ^ 2) / (2 * x) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) h2x_pos]
      have hsq : 0 ≤ (2 * p - 3 / 4 : ℝ) ^ 2 := sq_nonneg _
      nlinarith [hx_eq]
    linarith

private theorem rbfPairRatio_add_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : 1 < x + y) :
    rbfPairRatio x + rbfPairRatio y < rbfPairRatio (x + y) := by
  by_cases hx1 : x ≤ 1
  · rw [rbfPairRatio_zero_of_le_one hx hx1, zero_add]
    by_cases hy1 : y ≤ 1
    · rw [rbfPairRatio_zero_of_le_one hy hy1]
      exact rbfPairRatio_pos_of_one_lt hxy
    · push Not at hy1
      exact rbfPairRatio_strictMonoOn_Ici_one
        (Set.mem_Ici.mpr hy1.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  · push Not at hx1
    by_cases hy1 : y ≤ 1
    · rw [rbfPairRatio_zero_of_le_one hy hy1, add_zero]
      exact rbfPairRatio_strictMonoOn_Ici_one
        (Set.mem_Ici.mpr hx1.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    · push Not at hy1
      have hbx := rbfPairRatio_bounds_of_one_le hx1.le
      have hby := rbfPairRatio_bounds_of_one_le hy1.le
      have hbxy := rbfPairRatio_bounds_of_one_le (by linarith : 1 ≤ x + y)
      linarith

private theorem rbfPairRatio_add_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    rbfPairRatio x + rbfPairRatio y ≤ rbfPairRatio (x + y) := by
  by_cases hxy : 1 < x + y
  · exact (rbfPairRatio_add_lt hx hy hxy).le
  · push Not at hxy
    rw [rbfPairRatio_zero_of_le_one hx (by linarith),
      rbfPairRatio_zero_of_le_one hy (by linarith),
      rbfPairRatio_zero_of_le_one (by linarith) hxy, add_zero]

private theorem sum_rbfPairRatio_le {J : ℕ} (hJ : 0 < J) {xs : Fin J → ℝ} (hxs : ∀ j, 0 < xs j) :
    ∑ j : Fin J, rbfPairRatio (xs j) ≤ rbfPairRatio (∑ j : Fin J, xs j) := by
  induction J with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp
    | succ m =>
      conv_lhs => rw [Fin.sum_univ_castSucc]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      have hih := ih (by omega) (fun j ↦ hxs j.castSucc)
      have hsum_pos : 0 < ∑ j : Fin (m + 1), xs j.castSucc :=
        Finset.sum_pos (fun j _ ↦ hxs j.castSucc) Finset.univ_nonempty
      have hadd := rbfPairRatio_add_le hsum_pos (hxs (Fin.last (m + 1)))
      linarith

/-- Theorem 3 strengthened to actual operational Rational Bloom Filters: for ANY `J > 1` blocks of
positive lengths `ms : Fin J → ℝ` summing to `m` and ANY real hash density `α > 0` with
`α * m > 1` (so the single RBF has positive expected clashes), the blocked expected colliding-pair
count is strictly smaller than that of a single RBF of size `m`. -/
theorem rbfBlockClash_lt_rbfClash {J : ℕ} (hJ : 1 < J) {ms : Fin J → ℝ}
    (hms : ∀ j, 0 < ms j) {α : ℝ} (hα : 0 < α) (hk : 1 < α * ∑ j, ms j) :
    ∑ j : Fin J, rbfExpectedPairs (ms j) (α * ms j) <
      rbfExpectedPairs (∑ j, ms j) (α * ∑ j, ms j) := by
  cases J with
  | zero => omega
  | succ n =>
    have hn : 0 < n := by omega
    have hsum_pos : 0 < ∑ j : Fin (n + 1), ms j :=
      Finset.sum_pos (fun j _ ↦ hms j) Finset.univ_nonempty
    rw [rbfExpectedPairs_eq_mul_ratio hsum_pos hα]
    have hlhs :
        (∑ j : Fin (n + 1), rbfExpectedPairs (ms j) (α * ms j)) =
          α * ∑ j : Fin (n + 1), rbfPairRatio (α * ms j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      exact rbfExpectedPairs_eq_mul_ratio (hms j) hα
    rw [hlhs]
    refine mul_lt_mul_of_pos_left ?_ hα
    rw [Fin.sum_univ_castSucc, Finset.mul_sum, Fin.sum_univ_castSucc]
    have hprefix_le := sum_rbfPairRatio_le hn (fun j ↦ mul_pos hα (hms j.castSucc))
    have hprefix_pos : 0 < ∑ j : Fin n, α * ms j.castSucc := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact Finset.sum_pos (fun j _ ↦ mul_pos hα (hms j.castSucc)) Finset.univ_nonempty
    have hlast_pos : 0 < α * ms (Fin.last n) := mul_pos hα (hms (Fin.last n))
    have htot_eq :
        (∑ j : Fin n, α * ms j.castSucc) + α * ms (Fin.last n) = α * ∑ j : Fin (n + 1), ms j := by
      rw [← Fin.sum_univ_castSucc (f := fun j : Fin (n + 1) ↦ α * ms j), ← Finset.mul_sum]
    have htot_gt : 1 < (∑ j : Fin n, α * ms j.castSucc) + α * ms (Fin.last n) := by
      rw [htot_eq]
      exact hk
    have hstep :
        (∑ j : Fin n, rbfPairRatio (α * ms j.castSucc)) + rbfPairRatio (α * ms (Fin.last n)) ≤
          rbfPairRatio (∑ j : Fin n, α * ms j.castSucc) + rbfPairRatio (α * ms (Fin.last n)) :=
      add_le_add hprefix_le le_rfl
    exact lt_of_le_of_lt hstep (rbfPairRatio_add_lt hprefix_pos hlast_pos htot_gt)

/-! ### Exact birthday-problem clash probability: strict reduction under blocking -/

/-- Exact probability that `k` uniform independent hashes into `m` slots are all distinct
(zero clashes): `∏_{i=0}^{k-1} (1 - i / m)`. -/
@[expose] noncomputable def exactNoClashProb (m : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (1 - (i : ℝ) / m)

/-- Exact birthday-problem probability that at least two of `k` uniform independent hashes into
`m` slots clash: `1 - ∏_{i=0}^{k-1} (1 - i / m)`. -/
@[expose] noncomputable def exactClashProb (m : ℝ) (k : ℕ) : ℝ :=
  1 - exactNoClashProb m k

/-- Exact probabilistic derivation: for `m > 0`, `exactNoClashProb m k` equals the fraction of
injective hash tuples `Fin k → Fin m`. -/
theorem exactNoClashProb_eq_injective_prob {m : ℕ} (hm : 0 < m) (k : ℕ) :
    exactNoClashProb (m : ℝ) k =
      ((Finset.univ.filter (fun h : Fin k → Fin m ↦ Function.Injective h)).card : ℝ) /
        (Fintype.card (Fin k → Fin m) : ℝ) := by
  have hbij :
      (Finset.univ.filter (fun h : Fin k → Fin m ↦ Function.Injective h)).card =
        Fintype.card (Fin k ↪ Fin m) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun h hh ↦ ⟨h, (Finset.mem_filter.mp hh).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro h₁ _ h₂ _ heq
      exact congrArg DFunLike.coe heq
    · intro e _
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, by ext x; rfl⟩
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]
  clear hbij
  unfold exactNoClashProb
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, pow_succ]
    by_cases hkm : k ≤ m
    · rw [Nat.cast_mul, Nat.cast_sub hkm]
      push_cast
      field_simp [hm_ne, pow_ne_zero k hm_ne]
    · have hzero : m.descFactorial k = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [hzero]
      simp

/-- Clarification for Equation (11) at `k = 3, m ≥ 2`: the exact clash probability
`3 / m - 2 / m ^ 2` is strictly smaller than the union bound / expected colliding-pair count
`clashSum m 3 = 1 / m + 2 / m = 3 / m`. -/
theorem exactClashProb_three_lt_clashSum {m : ℝ} (hm : 2 ≤ m) :
    exactClashProb m 3 < clashSum m 3 := by
  rw [clashSum_eq_clashApprox]
  unfold exactClashProb exactNoClashProb clashApprox
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]
  have hm0 : 0 < m := by linarith
  have hdiff :
      (3 : ℝ) * ((3 : ℝ) - 1) / (2 * m) -
        (1 - 1 * (1 - (0 : ℕ) / m) * (1 - (1 : ℕ) / m) * (1 - (2 : ℕ) / m)) =
      2 / m ^ 2 := by
    push_cast
    field_simp [hm0.ne']
    ring
  have hpos : 0 < 2 / m ^ 2 := by positivity
  linarith

private theorem getElem_le_of_countP_le_ge {S : List ℝ} (hS : S.Pairwise (· ≤ ·))
    {t : ℝ} {r : ℕ} (hr : r < S.length) (hcnt : r + 1 ≤ S.countP (fun x ↦ decide (x ≤ t))) :
    S[r] ≤ t := by
  by_contra hgt
  push Not at hgt
  have htake : S.countP (fun x ↦ decide (x ≤ t)) =
      (S.take r).countP (fun x ↦ decide (x ≤ t)) +
        (S.drop r).countP (fun x ↦ decide (x ≤ t)) := by
    conv_lhs => rw [← List.take_append_drop r S]
    rw [List.countP_append]
  have hdrop0 : (S.drop r).countP (fun x ↦ decide (x ≤ t)) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    rw [decide_eq_true_eq]
    push Not
    have hx_ge : S[r] ≤ x := by
      have hdrop_eq : S.drop r = S[r] :: S.drop (r + 1) := List.drop_eq_getElem_cons hr
      have hpw_drop : (S.drop r).Pairwise (· ≤ ·) := hS.sublist (List.drop_sublist r S)
      rw [hdrop_eq] at hx hpw_drop
      rcases List.mem_cons.mp hx with rfl | htail
      · exact le_rfl
      · exact (List.pairwise_cons.mp hpw_drop).1 x htail
    exact lt_of_lt_of_le hgt hx_ge
  have htake_le : (S.take r).countP (fun x ↦ decide (x ≤ t)) ≤ r := by
    calc
      (S.take r).countP (fun x ↦ decide (x ≤ t)) ≤ (S.take r).length := List.countP_le_length
      _ = r := by simp [hr.le]
  omega

private theorem list_sum_map_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ j : Fin n, f j := by
  have hof : (List.finRange n).map f = List.ofFn f := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  rw [hof, List.sum_ofFn]

private theorem list_prod_map_finRange {n : ℕ} (f : Fin n → ℝ) :
    ((List.finRange n).map f).prod = ∏ j : Fin n, f j := by
  have hof : (List.finRange n).map f = List.ofFn f := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  rw [hof, List.prod_ofFn]

private theorem list_prod_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).prod = (l.map (fun a ↦ (f a).prod)).prod := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.prod_append, ih]

private theorem list_prod_map_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      ih, Finset.prod_range_succ]

/-- Theorem 3 strengthened to exact birthday-problem clash probability: for `J > 1` blocks of
positive integer sizes `ms : Fin J → ℕ` summing to `m`, and proportional positive integer hash
counts `ks : Fin J → ℕ` (`ks j * m = k * ms j`, `k = ∑ j, ks j ≤ m`), the exact probability of
at least one hash clash in the Block Bloom Filter is strictly less than in a single Bloom filter
of length `m` with `k` hash functions. -/
theorem exactBlockClashProb_lt_exactClashProb {J : ℕ} (hJ : 1 < J)
    {ms ks : Fin J → ℕ} (hms : ∀ j, 0 < ms j) (hks : ∀ j, 0 < ks j)
    (hkm : (∑ j, ks j) ≤ ∑ j, ms j)
    (hprop : ∀ j, ks j * (∑ i, ms i) = (∑ i, ks i) * ms j) :
    1 - ∏ j : Fin J, exactNoClashProb (ms j : ℝ) (ks j) <
      exactClashProb ((∑ j, ms j : ℕ) : ℝ) (∑ j, ks j) := by
  set m : ℕ := ∑ j, ms j
  set k : ℕ := ∑ j, ks j
  have hm_pos : 0 < m := by
    have : Nonempty (Fin J) := ⟨⟨0, by omega⟩⟩
    exact Finset.sum_pos (fun j _ ↦ hms j) Finset.univ_nonempty
  have hk_ge2 : 2 ≤ k := by
    calc
      2 ≤ J := hJ
      _ = ∑ _j : Fin J, 1 := by simp
      _ ≤ ∑ j : Fin J, ks j := Finset.sum_le_sum (fun j _ ↦ hks j)
  set L : List ℝ :=
    (List.finRange J).flatMap
      (fun j ↦ (List.range (ks j)).map (fun (i : ℕ) ↦ (i : ℝ) / (ms j : ℝ)))
  set S : List ℝ := L.mergeSort (fun a b ↦ decide (a ≤ b))
  have hperm : S.Perm L := List.mergeSort_perm L _
  have hL_len : L.length = k := by
    simp only [L, List.length_flatMap, List.length_map, List.length_range]
    exact list_sum_map_finRange ks
  have hS_len : S.length = k := by rw [hperm.length_eq, hL_len]
  have hS_sorted : S.Pairwise (· ≤ ·) := by
    have hp := List.pairwise_mergeSort (le := fun a b : ℝ ↦ decide (a ≤ b))
      (fun a b c hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hab hbc)
      (fun a b ↦ by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total a b)
      L
    exact hp.imp (fun h ↦ by simpa using h)
  have hS_prod :
      (∏ r : Fin k, (1 - S[r.val]'(by omega))) =
        ∏ j : Fin J, exactNoClashProb (ms j : ℝ) (ks j) := by
    have h1 : (∏ r : Fin k, (1 - S[r.val]'(by omega))) = (S.map (fun x ↦ 1 - x)).prod := by
      have hof : S.map (fun x ↦ 1 - x) = List.ofFn (fun r : Fin k ↦ 1 - S[r.val]'(by omega)) := by
        apply List.ext_getElem (by simp [hS_len])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_ofFn]
      rw [hof, List.prod_ofFn]
    rw [h1, (hperm.map (fun x ↦ 1 - x)).prod_eq]
    simp only [L, List.map_flatMap, List.map_map]
    rw [list_prod_flatMap, list_prod_map_finRange]
    refine Finset.prod_congr rfl ?_
    intro j _
    unfold exactNoClashProb
    rw [list_prod_map_range]
    rfl
  have hcount_ge : ∀ r : ℕ, r < k →
      r + 1 ≤ S.countP (fun x ↦ decide (x ≤ (r : ℝ) / (m : ℝ))) := by
    intro r hr
    rw [hperm.countP_eq]
    have hflat :
        L.countP (fun x ↦ decide (x ≤ (r : ℝ) / (m : ℝ))) =
          ∑ j : Fin J,
            ((List.range (ks j)).map (fun (i : ℕ) ↦ (i : ℝ) / (ms j : ℝ))).countP
              (fun x ↦ decide (x ≤ (r : ℝ) / (m : ℝ))) := by
      simp only [L, List.countP_flatMap]
      exact list_sum_map_finRange _
    rw [hflat]
    have hblock_ge : ∀ j : Fin J,
        r * ms j / m + 1 ≤
          ((List.range (ks j)).map (fun (i : ℕ) ↦ (i : ℝ) / (ms j : ℝ))).countP
            (fun x ↦ decide (x ≤ (r : ℝ) / (m : ℝ))) := by
      intro j
      rw [List.countP_map]
      set q : ℕ := r * ms j / m
      have hq_lt : q < ks j := by
        have h1 : r * ms j < ks j * m := by
          rw [hprop j]
          exact Nat.mul_lt_mul_of_pos_right hr (hms j)
        exact (Nat.div_lt_iff_lt_mul hm_pos).mpr h1
      have hsub : (List.range (q + 1)).Sublist (List.range (ks j)) :=
        List.range_sublist.mpr hq_lt
      have hall : ∀ i ∈ List.range (q + 1),
          decide ((i : ℝ) / (ms j : ℝ) ≤ (r : ℝ) / (m : ℝ)) = true := by
        intro i hi
        rw [List.mem_range] at hi
        rw [decide_eq_true_eq, div_le_div_iff₀ (Nat.cast_pos.mpr (hms j)) (Nat.cast_pos.mpr hm_pos)]
        have hi_le : i * m ≤ r * ms j := by
          calc
            i * m ≤ q * m := Nat.mul_le_mul_right m (Nat.le_of_lt_succ hi)
            _ ≤ r * ms j := Nat.div_mul_le_self (r * ms j) m
        exact_mod_cast hi_le
      calc
        q + 1 = (List.range (q + 1)).length := (List.length_range).symm
        _ = (List.range (q + 1)).countP
              ((fun x ↦ decide (x ≤ (r : ℝ) / (m : ℝ))) ∘
                fun (i : ℕ) ↦ (i : ℝ) / (ms j : ℝ)) := by
            symm
            exact List.countP_eq_length.mpr (fun i hi ↦ hall i hi)
        _ ≤ (List.range (ks j)).countP
              ((fun x ↦ decide (x ≤ (r : ℝ) / (m : ℝ))) ∘
                fun (i : ℕ) ↦ (i : ℝ) / (ms j : ℝ)) :=
            hsub.countP_le
    have hsum_gt : r < ∑ j : Fin J, (r * ms j / m + 1) := by
      have hmul : m * r < m * ∑ j : Fin J, (r * ms j / m + 1) := by
        calc
          m * r = ∑ j : Fin J, r * ms j := by rw [← Finset.mul_sum, mul_comm]
          _ < ∑ j : Fin J, m * (r * ms j / m + 1) := by
              refine Finset.sum_lt_sum_of_nonempty (⟨⟨0, by omega⟩, Finset.mem_univ _⟩) ?_
              intro j _
              exact Nat.lt_mul_div_succ (r * ms j) hm_pos
          _ = m * ∑ j : Fin J, (r * ms j / m + 1) := (Finset.mul_sum _ _ _).symm
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hle_sum : ∑ j : Fin J, (r * ms j / m + 1) ≤
        ∑ j : Fin J,
          ((List.range (ks j)).map (fun (i : ℕ) ↦ (i : ℝ) / (ms j : ℝ))).countP
            (fun x ↦ decide (x ≤ (r : ℝ) / (m : ℝ))) :=
      Finset.sum_le_sum (fun j _ ↦ hblock_ge j)
    omega
  have hle_all : ∀ r : Fin k, 1 - (r.val : ℝ) / (m : ℝ) ≤ 1 - S[r.val]'(by omega) := by
    intro r
    have hSr : S[r.val]'(by omega) ≤ (r.val : ℝ) / (m : ℝ) :=
      getElem_le_of_countP_le_ge hS_sorted (by omega) (hcount_ge r.val r.isLt)
    linarith
  have hstrict1 : 1 - (1 : ℝ) / (m : ℝ) < 1 - S[1]'(by omega) := by
    have hcnt0 : 2 ≤ S.countP (fun x ↦ decide (x ≤ (0 : ℝ))) := by
      rw [hperm.countP_eq]
      have hflat :
          L.countP (fun x ↦ decide (x ≤ (0 : ℝ))) =
            ∑ j : Fin J,
              ((List.range (ks j)).map (fun (i : ℕ) ↦ (i : ℝ) / (ms j : ℝ))).countP
                (fun x ↦ decide (x ≤ (0 : ℝ))) := by
        simp only [L, List.countP_flatMap]
        exact list_sum_map_finRange _
      rw [hflat]
      calc
        2 ≤ J := hJ
        _ = ∑ _j : Fin J, 1 := by simp
        _ ≤ ∑ j : Fin J,
              ((List.range (ks j)).map (fun (i : ℕ) ↦ (i : ℝ) / (ms j : ℝ))).countP
                (fun x ↦ decide (x ≤ (0 : ℝ))) := by
          refine Finset.sum_le_sum ?_
          intro j _
          have hmem : (0 : ℝ) ∈
              (List.range (ks j)).map (fun (i : ℕ) ↦ (i : ℝ) / (ms j : ℝ)) := by
            refine List.mem_map.mpr ⟨0, List.mem_range.mpr (hks j), by simp⟩
          exact List.countP_pos_iff.mpr ⟨0, hmem, by simp⟩
    have hS1 : S[1]'(by omega) ≤ 0 :=
      getElem_le_of_countP_le_ge hS_sorted (by omega) hcnt0
    have hpos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    linarith
  have hprod_lt :
      exactNoClashProb (m : ℝ) k < ∏ j : Fin J, exactNoClashProb (ms j : ℝ) (ks j) := by
    rw [← hS_prod]
    unfold exactNoClashProb
    rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ 1 - (i : ℝ) / (m : ℝ)) k]
    have hpos_all : ∀ r : Fin k, 0 < 1 - (r.val : ℝ) / (m : ℝ) := by
      intro r
      have hrm : (r.val : ℝ) < (m : ℝ) := by
        exact_mod_cast lt_of_lt_of_le r.isLt hkm
      have hdiv : (r.val : ℝ) / (m : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hm_pos)).mpr hrm
      linarith
    set r1 : Fin k := ⟨1, by omega⟩
    have h1_mem : r1 ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
    have hrest_pos :
        0 < ∏ r ∈ (Finset.univ : Finset (Fin k)).erase r1,
          (1 - (r.val : ℝ) / (m : ℝ)) :=
      Finset.prod_pos (fun r _ ↦ hpos_all r)
    have hrest_le :
        (∏ r ∈ (Finset.univ : Finset (Fin k)).erase r1,
          (1 - (r.val : ℝ) / (m : ℝ))) ≤
        ∏ r ∈ (Finset.univ : Finset (Fin k)).erase r1,
          (1 - S[r.val]'(by omega)) :=
      Finset.prod_le_prod₀ (fun r _ ↦ (hpos_all r).le) (fun r _ ↦ hle_all r)
    rw [← Finset.mul_prod_erase _ _ h1_mem, ← Finset.mul_prod_erase _ _ h1_mem]
    have hstrict1' : 1 - (r1.val : ℝ) / (m : ℝ) < 1 - S[r1.val]'(by omega) := by
      have hv : r1.val = 1 := rfl
      simpa only [hv, Nat.cast_one] using hstrict1
    have h1_pos : (0 : ℝ) < 1 - S[r1.val]'(by omega) := lt_trans (hpos_all r1) hstrict1'
    calc
      (1 - (r1.val : ℝ) / (m : ℝ)) *
          ∏ r ∈ (Finset.univ : Finset (Fin k)).erase r1,
            (1 - (r.val : ℝ) / (m : ℝ))
          < (1 - S[r1.val]'(by omega)) *
              ∏ r ∈ (Finset.univ : Finset (Fin k)).erase r1,
                (1 - (r.val : ℝ) / (m : ℝ)) :=
        mul_lt_mul_of_pos_right hstrict1' hrest_pos
      _ ≤ (1 - S[r1.val]'(by omega)) *
            ∏ r ∈ (Finset.univ : Finset (Fin k)).erase r1,
              (1 - S[r.val]'(by omega)) :=
        mul_le_mul_of_nonneg_left hrest_le h1_pos.le
  unfold exactClashProb
  linarith

/-! ### Intended-domain joint non-vacuity witness (`m = 11`, Figure 4) -/

/-- Concrete intended-domain joint non-vacuity witness on `m = 11` (`[8, 2, 1]`, Figure 4) and
`n = 5`: simultaneously inhabits `IsVariableSized 11`, verifies Algorithm 2 (`doubleHashVSBBF`)
has zero false negatives on a 5-element set, preserves the optimal exponential false positive rate
(Corollary 1), and strictly reduces hash clashes (Theorem 3). -/
theorem vsbbf_joint_nonvacuity_m11 :
    IsVariableSized 11 ∧
    binaryBlocks 11 = [8, 2, 1] ∧
    (let v := doubleHashVSBBF (α := ℕ) 11 (fun _ ↦ 2) (fun _ ↦ by norm_num)
        (fun x ↦ 3 * x + 1) (fun x ↦ 5 * x + 7)
     let S : Finset ℕ := {10, 20, 30, 40, 50}
     ∀ x ∈ S, v.query (v.insertSet S) x = true) ∧
    vsbbfFpRateExp (binaryBlocks 11) 5
      (fun j ↦ optimalK ((binaryBlocks 11).get j : ℝ) 5) =
      fpRateExp 11 5 (optimalK 11 5) ∧
    blockClashApprox (fun j : Fin (binaryBlocks 11).length ↦ ((binaryBlocks 11).get j : ℝ))
      (fun j ↦ optimalK ((binaryBlocks 11).get j : ℝ) 5) <
      clashApprox 11 (optimalK 11 5) := by
  refine ⟨isVariableSized_11, binaryBlocks_11, ?_, ?_, ?_⟩
  · dsimp only
    intro x hx
    exact doubleHashVSBBF_no_false_negatives 11 (fun _ ↦ 2) (fun _ ↦ by norm_num)
      (fun x ↦ 3 * x + 1) (fun x ↦ 5 * x + 7) {10, 20, 30, 40, 50} hx
  · exact vsbbf_binaryBlocks_fpRateExp_eq (by norm_num) (by norm_num)
  · exact vsbbf_blockClashApprox_lt_clashApprox isVariableSized_11 (by norm_num)

end Papers.arxiv_2502_02193
