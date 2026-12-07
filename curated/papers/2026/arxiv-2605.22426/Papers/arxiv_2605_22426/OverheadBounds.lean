module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Bammert, Annalisa Cimatti, Orestis
   Alpos, Giuliano Losa, Christian Cachin, "Monotone Erasure Codes", arXiv:2605.22426 (v1),
   https://arxiv.org/abs/2605.22426v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Papers.arxiv_2605_22426.ThresholdConstruction

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fragment-Count and Storage-Overhead Bounds (Section 6.2)

This module formalizes Section 6.2 of Vivien Bammert, Annalisa Cimatti, Orestis Alpos,
Giuliano Losa, and Christian Cachin, *"Monotone Erasure Codes"*, `arXiv:2605.22426v1`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_22426.minAccessSize`, `Papers.arxiv_2605_22426.uniformCeilingCode`,
  `Papers.arxiv_2605_22426.lppTotalFrags_bounds_of_isLppOptimal`,
  `Papers.arxiv_2605_22426.exists_complete_code_totalFrags_bounds`,
  `Papers.arxiv_2605_22426.exists_mem_minAccessSize_and_ceil_le_fragSize`: Theorem 7 bounds
  `k ≤ m ≤ ⌈k / τ⌉ · n` and minimal-access-set pigeonhole lower bound.
* `Papers.arxiv_2605_22426.lppOptimal_overhead_le_threshold_bound`,
  `Papers.arxiv_2605_22426.exists_complete_code_overhead_lt_threshold_bound_add`,
  `Papers.arxiv_2605_22426.exists_complete_code_overhead_lt_threshold_bound_add_eps`,
  `Papers.arxiv_2605_22426.odd_k_overhead_gt_threshold_bound`,
  `Papers.arxiv_2605_22426.exists_odd_k_sharp_threshold_code`: Corollary 8 global `(LPP)`-optimal
  bound `(n - τ) / τ`, fixed-`k` bound `(n - τ) / τ + n / k`, and odd-`k` counterexample with
  matching attainment.

## Source correspondence

* Section 6.2, Theorem 7:
  `minAccessSize`, `uniformCeilingCode`, `uniformCeilingCode_isSufficient_of_minAccessSize_le`,
  `lppTotalFrags_bounds_of_isLppOptimal`, `exists_complete_code_totalFrags_bounds`,
  `exists_mem_minAccessSize_and_ceil_le_fragSize`.
* Section 6.2, Corollary 8:
  `lppOptimal_overhead_le_threshold_bound`, `exists_complete_code_overhead_lt_threshold_bound_add`,
  `exists_complete_code_overhead_lt_threshold_bound_add_eps`, `odd_k_overhead_gt_threshold_bound`,
  `exists_odd_k_sharp_threshold_code`.

## Formalization Notes

* **Section 6.2, Corollary 8 (`\label{Corollary: Upper bound on overhead}`, `arXiv:2605.22426v1`,
  lines 1128–1135)**: Corollary 8 writes that for large `k ∈ ℕ` the overhead `β` of an
  `[m, k]`-linear monotone erasure code for `𝒜` satisfies `β ≤ (n - τ) / τ`, derived from
  `β < (n - τ) / τ + n / k` as `k → ∞`. While the global `(LPP)`-optimal overhead across variable
  `k` satisfies `β_opt ≤ (n - τ) / τ` (`lppOptimal_overhead_le_threshold_bound`), at fixed finite
  dimension `k` the un-slackened bound `(n - τ) / τ` need not hold for arbitrarily large `k`: for
  `𝒜 = thresholdAccessStructure (Fin 3) 2` (`n = 3`, `τ = 2`), every complete `[m, k]`-linear
  monotone erasure code at any odd `k` satisfies `β ≥ 1 / 2 + 1 / (2k) > 1 / 2 = (n - τ) / τ`
  (`odd_k_overhead_gt_threshold_bound`). At fixed `k ≥ 1`, the minimal overhead satisfies the
  asymptotic upper bound `β_min(k) ≤ (⌈k / τ⌉ · n - k) / k < (n - τ) / τ + n / k`
  (`exists_complete_code_overhead_lt_threshold_bound_add`).
-/

public section

namespace Papers.arxiv_2605_22426

open scoped Matrix

/-! ### Section 6.2: Bounds on total fragments and overhead (Theorem 7 & Corollary 8) -/

/-- Minimum access-set cardinality `τ = min_{A ∈ 𝒜} |A|`. -/
@[expose] noncomputable def minAccessSize {P : Type*} (𝒜 : Set (Set P)) : ℕ :=
  sInf (Set.ncard '' 𝒜)

theorem minAccessSize_def {P : Type*} (𝒜 : Set (Set P)) :
    minAccessSize 𝒜 = sInf (Set.ncard '' 𝒜) := rfl

/-- Every access set `A ∈ 𝒜` has cardinality at least `minAccessSize 𝒜`. -/
theorem minAccessSize_le_ncard {P : Type*} {𝒜 : Set (Set P)} {A : Set P} (hA : A ∈ 𝒜) :
    minAccessSize 𝒜 ≤ A.ncard :=
  Nat.sInf_le ⟨A, hA, rfl⟩

/-- Whenever `𝒜` is nonempty, some `A ∈ 𝒜` attains `A.ncard = minAccessSize 𝒜`. -/
theorem exists_mem_ncard_eq_minAccessSize {P : Type*} {𝒜 : Set (Set P)} (hne : 𝒜.Nonempty) :
    ∃ A ∈ 𝒜, A.ncard = minAccessSize 𝒜 :=
  (Set.mem_image _ _ _).mp (Nat.sInf_mem (hne.image Set.ncard))

/-- Over a finite node set, every nontrivial access structure has `0 < minAccessSize 𝒜`. -/
theorem minAccessSize_pos {P : Type*} [Finite P] {𝒜 : Set (Set P)}
    (h𝒜 : IsNontrivialAccessStructure 𝒜) : 0 < minAccessSize 𝒜 := by
  obtain ⟨A, hA, hEq⟩ := exists_mem_ncard_eq_minAccessSize h𝒜.nonempty
  rw [← hEq]
  exact (h𝒜.nonempty_of_mem hA).ncard_pos (Set.toFinite A)

/-- Over `Fintype P`, `minAccessSize 𝒜 ≤ Fintype.card P` for any nonempty `𝒜`. -/
theorem minAccessSize_le_card {P : Type*} [Fintype P] {𝒜 : Set (Set P)} (hne : 𝒜.Nonempty) :
    minAccessSize 𝒜 ≤ Fintype.card P := by
  obtain ⟨A, hA, hEq⟩ := exists_mem_ncard_eq_minAccessSize hne
  rw [← hEq]
  exact (Set.ncard_le_ncard (Set.subset_univ A) Set.finite_univ).trans_eq
    (Set.ncard_univ P ▸ Nat.card_eq_fintype_card)

/-- For finite `P` and `w ≤ Nat.card P`, `minAccessSize (thresholdAccessStructure P w) = w`. -/
@[simp] theorem minAccessSize_thresholdAccessStructure {P : Type*} [Finite P] {w : ℕ}
    (hwn : w ≤ Nat.card P) :
    minAccessSize (thresholdAccessStructure P w) = w := by
  obtain ⟨A₀, _, hA₀c⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set P)) (by simpa using hwn)
  have hmem : A₀ ∈ thresholdAccessStructure P w := mem_thresholdAccessStructure_of_finite.mpr hA₀c
  refine le_antisymm ?_ (le_csInf ⟨w, A₀, hmem, hA₀c⟩ ?_)
  · exact (minAccessSize_le_ncard hmem).trans_eq hA₀c
  · rintro _ ⟨A, hA, rfl⟩; exact (mem_thresholdAccessStructure_of_finite.mp hA).ge

private lemma ceil_div_rat_eq_real (k τ : ℕ) :
    Nat.ceil ((k : ℝ) / (τ : ℝ)) = Nat.ceil ((k : ℚ) / (τ : ℚ)) := by
  have hcast : ((k : ℝ) / (τ : ℝ)) = (((k : ℚ) / (τ : ℚ) : ℚ) : ℝ) := by push_cast; rfl
  rw [hcast]
  refine le_antisymm (Nat.ceil_le.mpr ?_) (Nat.ceil_le.mpr ?_)
  · exact_mod_cast Nat.le_ceil ((k : ℚ) / (τ : ℚ))
  · exact_mod_cast Nat.le_ceil ((((k : ℚ) / (τ : ℚ) : ℚ) : ℝ))

private lemma k_le_mul_ceil_div {k τ s : ℕ} (hτ : 0 < τ) (hs : τ ≤ s) :
    k ≤ s * Nat.ceil ((k : ℚ) / (τ : ℚ)) := by
  have hτQ : (0 : ℚ) < (τ : ℚ) := Nat.cast_pos.mpr hτ
  have hleQ : (k : ℚ) ≤ (s : ℚ) * (Nat.ceil ((k : ℚ) / (τ : ℚ)) : ℚ) :=
    calc (k : ℚ) = (τ : ℚ) * ((k : ℚ) / (τ : ℚ)) := (mul_div_cancel₀ _ hτQ.ne').symm
      _ ≤ (s : ℚ) * ((k : ℚ) / (τ : ℚ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (div_nonneg (Nat.cast_nonneg k) hτQ.le)
      _ ≤ (s : ℚ) * (Nat.ceil ((k : ℚ) / (τ : ℚ)) : ℚ) :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg s)
  exact_mod_cast hleQ

private noncomputable def uniformCeilingColAssign {P : Type*} [Fintype P] (q : ℕ) :
    Fin (q * Fintype.card P) → P :=
  fun j ↦ (Fintype.equivFin P).symm (finProdFinEquiv.symm j).2

private lemma ncard_uniformCeilingColAssign {P : Type*} [Fintype P] (q : ℕ) (B : Set P) :
    {j : Fin (q * Fintype.card P) | uniformCeilingColAssign q j ∈ B}.ncard = B.ncard * q := by
  classical
  let SB : Finset P := Finset.univ.filter (· ∈ B)
  have hSB : (SB : Set P) = B := by ext p; simp [SB]
  let e : {j : Fin (q * Fintype.card P) // uniformCeilingColAssign q j ∈ B} ≃ Fin q × SB :=
    { toFun := fun j ↦
        let pair := finProdFinEquiv.symm j.1
        ⟨pair.1, ⟨(Fintype.equivFin P).symm pair.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩⟩
      invFun := fun ⟨i, p⟩ ↦
        ⟨finProdFinEquiv (i, Fintype.equivFin P p.1), by
          simp [uniformCeilingColAssign, (Finset.mem_filter.mp p.2).2]⟩
      left_inv := fun ⟨j, hj⟩ ↦ Subtype.ext <| by
        dsimp only
        rw [Equiv.apply_symm_apply]
        exact finProdFinEquiv.apply_symm_apply j
      right_inv := fun ⟨i, ⟨p, hp⟩⟩ ↦ by
        refine Prod.ext ?_ (Subtype.ext ?_) <;> simp }
  rw [← Nat.card_coe_set_eq]
  change Nat.card {j : Fin (q * Fintype.card P) // uniformCeilingColAssign q j ∈ B} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, ← Set.ncard_coe_finset, hSB,
    Nat.mul_comm]

/-- Uniform ceiling Reed–Solomon MDS block code assigning `⌈k / minAccessSize 𝒜⌉` base fragments to
every node in `P`. -/
noncomputable def uniformCeilingCode {P : Type*} [Fintype P] {𝒜 : Set (Set P)}
    (h𝒜 : IsNontrivialAccessStructure 𝒜) (k : ℕ) :
    LinearMonotoneErasureCode
      (GaloisField 2 (max 1 (Nat.ceil ((k : ℚ) / (minAccessSize 𝒜 : ℚ)) * Fintype.card P)))
      P k (Nat.ceil ((k : ℚ) / (minAccessSize 𝒜 : ℚ)) * Fintype.card P) :=
  let q := Nat.ceil ((k : ℚ) / (minAccessSize 𝒜 : ℚ))
  have hk : k ≤ q * Fintype.card P := by
    rw [Nat.mul_comm]
    exact k_le_mul_ceil_div (minAccessSize_pos h𝒜) (minAccessSize_le_card h𝒜.nonempty)
  reedSolomonLinearCode hk (galoisFieldEmb (q * Fintype.card P)) (uniformCeilingColAssign q)

/-- Any node subset `B ⊆ P` with `minAccessSize 𝒜 ≤ B.ncard` is sufficient for
`uniformCeilingCode h𝒜 k`. -/
theorem uniformCeilingCode_isSufficient_of_minAccessSize_le {P : Type*} [Fintype P]
    {𝒜 : Set (Set P)} (h𝒜 : IsNontrivialAccessStructure 𝒜) (k : ℕ) {B : Set P}
    (hB : minAccessSize 𝒜 ≤ B.ncard) :
    (uniformCeilingCode h𝒜 k).IsSufficient B := by
  let q := Nat.ceil ((k : ℚ) / (minAccessSize 𝒜 : ℚ))
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [(uniformCeilingCode h𝒜 0).isSufficient_iff_rank_setSubmatrix_eq]
    have hrk : ((uniformCeilingCode h𝒜 0).setSubmatrix B).rank ≤ 0 :=
      ((uniformCeilingCode h𝒜 0).setSubmatrix B).rank_transpose ▸
        ((uniformCeilingCode h𝒜 0).setSubmatrix B)ᵀ.rank_le_card_width.trans_eq
          (Fintype.card_fin 0)
    exact Nat.eq_zero_of_le_zero hrk
  · dsimp [uniformCeilingCode]
    rw [isSufficient_reedSolomonLinearCode_iff hk1, ncard_uniformCeilingColAssign]
    exact k_le_mul_ceil_div (minAccessSize_pos h𝒜) hB

/-- `uniformCeilingCode h𝒜 k` is complete for `𝒜` for every `k : ℕ`. -/
theorem uniformCeilingCode_isComplete {P : Type*} [Fintype P] {𝒜 : Set (Set P)}
    (h𝒜 : IsNontrivialAccessStructure 𝒜) (k : ℕ) :
    (uniformCeilingCode h𝒜 k).IsComplete 𝒜 :=
  (uniformCeilingCode h𝒜 k).isComplete_iff_forall_isSufficient 𝒜 |>.mpr fun _ hA ↦
    uniformCeilingCode_isSufficient_of_minAccessSize_le h𝒜 k (minAccessSize_le_ncard hA)

/-- Constant vector `fun _ ↦ 1 / minAccessSize 𝒜` satisfies `IsLppFeasible 𝒜` over any linearly
ordered field `K`. -/
theorem isLppFeasible_inv_minAccessSize {P K : Type*} [Fintype P] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {𝒜 : Set (Set P)} (h𝒜 : IsNontrivialAccessStructure 𝒜) :
    IsLppFeasible 𝒜 (fun _ : P ↦ (1 : K) / (minAccessSize 𝒜 : K)) := by
  have hτ : (0 : K) < (minAccessSize 𝒜 : K) := Nat.cast_pos.mpr (minAccessSize_pos h𝒜)
  rw [isLppFeasible_iff]
  refine ⟨fun A hA ↦ ?_, fun _ ↦ div_nonneg zero_le_one hτ.le⟩
  classical
  let SA : Finset P := Finset.univ.filter (· ∈ A)
  have hSA : (SA : Set P) = A := by ext p; simp [SA]
  have hsumA : (∑ p : P, if p ∈ A then (1 : K) / (minAccessSize 𝒜 : K) else 0) =
      (A.ncard : K) / (minAccessSize 𝒜 : K) := by
    rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ A) = SA from rfl,
      Finset.sum_const, nsmul_eq_mul, mul_one_div, ← Set.ncard_coe_finset, hSA]
  rw [hsumA, one_le_div hτ]
  exact Nat.cast_le.mpr (minAccessSize_le_ncard hA)

/-- Total-fragment bounds at incidence-LP optimality: for any rational vector `y : P → ℚ`
satisfying `IsLppOptimal 𝒜 y` on a nontrivial access structure `𝒜`,
`lppDim y ≤ lppTotalFrags y ≤ ⌈lppDim y / minAccessSize 𝒜⌉ · |P|`. -/
theorem lppTotalFrags_bounds_of_isLppOptimal {P : Type*} [Fintype P] {𝒜 : Set (Set P)}
    (h𝒜 : IsNontrivialAccessStructure 𝒜) {y : P → ℚ} (hy : IsLppOptimal 𝒜 y) :
    lppDim y ≤ lppTotalFrags y ∧
      lppTotalFrags y ≤
        Nat.ceil ((lppDim y : ℚ) / (minAccessSize 𝒜 : ℚ)) * Fintype.card P := by
  refine ⟨lppDim_le_lppTotalFrags hy.isLppFeasible h𝒜.nonempty, ?_⟩
  have hle := hy.sum_le (isLppFeasible_inv_minAccessSize (K := ℚ) h𝒜)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div] at hle
  have htot : (lppTotalFrags y : ℚ) ≤
      (Nat.ceil ((lppDim y : ℚ) / (minAccessSize 𝒜 : ℚ)) : ℚ) * (Fintype.card P : ℚ) :=
    calc (lppTotalFrags y : ℚ) = (∑ p : P, y p) * (lppDim y : ℚ) :=
          cast_lppTotalFrags_rat hy.isLppFeasible.nonneg
      _ ≤ ((Fintype.card P : ℚ) / (minAccessSize 𝒜 : ℚ)) * (lppDim y : ℚ) :=
          mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
      _ = ((lppDim y : ℚ) / (minAccessSize 𝒜 : ℚ)) * (Fintype.card P : ℚ) := by ring
      _ ≤ (Nat.ceil ((lppDim y : ℚ) / (minAccessSize 𝒜 : ℚ)) : ℚ) * (Fintype.card P : ℚ) :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  exact_mod_cast htot

/-- Fixed-dimension total-fragment bounds: for every nontrivial access structure `𝒜` on finite `P`
and every `k : ℕ`, (1) every `[m', k]`-linear monotone erasure code satisfies `k ≤ m'`, and
(2) there exists a finite field `F` and a complete `[m, k]`-linear monotone erasure code `C` for
`𝒜` with `k ≤ m ∧ m ≤ ⌈k / minAccessSize 𝒜⌉ · |P|`. -/
theorem exists_complete_code_totalFrags_bounds {P : Type*} [Fintype P] {𝒜 : Set (Set P)}
    (h𝒜 : IsNontrivialAccessStructure 𝒜) (k : ℕ) :
    (∀ {F' : Type*} [Field F'] {m' : ℕ} (C' : LinearMonotoneErasureCode F' P k m'),
        C'.IsComplete 𝒜 → k ≤ m') ∧
      ∃ (F : Type) (_ : Field F) (_ : Finite F) (m : ℕ)
          (C : LinearMonotoneErasureCode F P k m),
        C.IsComplete 𝒜 ∧
          k ≤ m ∧ m ≤ Nat.ceil ((k : ℚ) / (minAccessSize 𝒜 : ℚ)) * Fintype.card P := by
  refine ⟨fun C' _ ↦ C'.k_le_m, ?_⟩
  let C := uniformCeilingCode h𝒜 k
  exact ⟨_, inferInstance, inferInstance, _, C, uniformCeilingCode_isComplete h𝒜 k, C.k_le_m,
    le_rfl⟩

/-- Pigeonhole per-node fragment lower bound: in any complete `[m, k]`-linear monotone erasure code
`C` for a nontrivial access structure `𝒜`, some minimal-cardinality access set `A ∈ 𝒜`
(`A.ncard = minAccessSize 𝒜`) contains a node `p ∈ A` storing at least
`⌈k / minAccessSize 𝒜⌉` base fragments. -/
theorem exists_mem_minAccessSize_and_ceil_le_fragSize {F P : Type*} [Field F] [Finite P]
    {k m : ℕ} {𝒜 : Set (Set P)} (h𝒜 : IsNontrivialAccessStructure 𝒜)
    (C : LinearMonotoneErasureCode F P k m) (hcomp : C.IsComplete 𝒜) :
    ∃ A ∈ 𝒜, A.ncard = minAccessSize 𝒜 ∧
      ∃ p ∈ A, Nat.ceil ((k : ℚ) / (minAccessSize 𝒜 : ℚ)) ≤ C.fragSize p := by
  classical
  cases nonempty_fintype P
  obtain ⟨A, hA, hAc⟩ := exists_mem_ncard_eq_minAccessSize h𝒜.nonempty
  refine ⟨A, hA, hAc, ?_⟩
  by_contra hnone
  push Not at hnone
  have hltQ : ∀ p ∈ A, (C.fragSize p : ℚ) < (k : ℚ) / (minAccessSize 𝒜 : ℚ) :=
    fun p hp ↦ Nat.lt_ceil.mp (hnone p hp)
  let SA : Finset P := Finset.univ.filter (· ∈ A)
  have hSA_coe : (SA : Set P) = A := by ext p; simp [SA]
  have hSA_card : SA.card = minAccessSize 𝒜 := by
    rw [← Set.ncard_coe_finset, hSA_coe, hAc]
  have hSA_ne : SA.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := h𝒜.nonempty_of_mem hA
    exact ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀⟩⟩
  have hsum_lt : (∑ p ∈ SA, (C.fragSize p : ℚ)) <
      ∑ _ ∈ SA, (k : ℚ) / (minAccessSize 𝒜 : ℚ) :=
    Finset.sum_lt_sum_of_nonempty hSA_ne fun p hp ↦ hltQ p (Finset.mem_filter.mp hp).2
  have hτ0 : (minAccessSize 𝒜 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (minAccessSize_pos h𝒜).ne'
  rw [Finset.sum_const, hSA_card, nsmul_eq_mul, mul_div_cancel₀ _ hτ0] at hsum_lt
  have hge := C.k_le_sum_fragSize_of_isSufficient
    ((C.isComplete_iff_forall_isSufficient 𝒜).mp hcomp A hA)
  have hsum_eq : ((∑ p : P, if p ∈ A then C.fragSize p else 0 : ℕ) : ℚ) =
      ∑ p ∈ SA, (C.fragSize p : ℚ) := by
    rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ A) = SA from rfl, Nat.cast_sum]
  have hgeQ : (k : ℚ) ≤ ∑ p ∈ SA, (C.fragSize p : ℚ) := by
    rw [← hsum_eq]
    exact_mod_cast hge
  exact not_lt_of_ge hgeQ hsum_lt

/-- Global incidence-LP-optimal overhead upper bound: for any `y : P → ℝ` satisfying
`IsLppOptimal 𝒜 y` on a nontrivial access structure `𝒜`,
`(∑ p, y p) - 1 ≤ (|P| - minAccessSize 𝒜) / minAccessSize 𝒜`. -/
theorem lppOptimal_overhead_le_threshold_bound {P : Type*} [Fintype P] {𝒜 : Set (Set P)}
    (h𝒜 : IsNontrivialAccessStructure 𝒜) {y : P → ℝ} (hy : IsLppOptimal 𝒜 y) :
    (∑ p : P, y p) - 1 ≤
      ((Fintype.card P : ℝ) - (minAccessSize 𝒜 : ℝ)) / (minAccessSize 𝒜 : ℝ) := by
  have hτ0 : (minAccessSize 𝒜 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (minAccessSize_pos h𝒜).ne'
  have hle := hy.sum_le (isLppFeasible_inv_minAccessSize (K := ℝ) h𝒜)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div] at hle
  have h1 : ((Fintype.card P : ℝ) - (minAccessSize 𝒜 : ℝ)) / (minAccessSize 𝒜 : ℝ) =
      (Fintype.card P : ℝ) / (minAccessSize 𝒜 : ℝ) - 1 := by
    rw [sub_div, div_self hτ0]
  linarith

/-- Fixed-dimension overhead upper bound: for every nontrivial access structure `𝒜` on finite `P`
and every `k ≥ 1`, there exists a complete `[m, k]`-linear monotone erasure code `C` for `𝒜` over a
finite field with overhead `(⌈k / τ⌉ · n - k) / k < (n - τ) / τ + n / k` (where `n = |P|` and
`τ = minAccessSize 𝒜`). -/
theorem exists_complete_code_overhead_lt_threshold_bound_add {P : Type*} [Fintype P]
    {𝒜 : Set (Set P)} (h𝒜 : IsNontrivialAccessStructure 𝒜) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (m : ℕ)
        (C : LinearMonotoneErasureCode F P k m),
      C.IsComplete 𝒜 ∧
        C.overhead =
          ((Nat.ceil ((k : ℝ) / (minAccessSize 𝒜 : ℝ)) : ℝ) * (Fintype.card P : ℝ) - (k : ℝ)) /
            (k : ℝ) ∧
        C.overhead <
          ((Fintype.card P : ℝ) - (minAccessSize 𝒜 : ℝ)) / (minAccessSize 𝒜 : ℝ) +
            (Fintype.card P : ℝ) / (k : ℝ) := by
  let C := uniformCeilingCode h𝒜 k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ_pos : (0 : ℝ) < (minAccessSize 𝒜 : ℝ) := Nat.cast_pos.mpr (minAccessSize_pos h𝒜)
  obtain ⟨A₀, hA₀⟩ := h𝒜.nonempty
  obtain ⟨p₀, _⟩ := h𝒜.nonempty_of_mem hA₀
  have hn_pos : (0 : ℝ) < (Fintype.card P : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p₀⟩)
  have hov : C.overhead =
      ((Nat.ceil ((k : ℝ) / (minAccessSize 𝒜 : ℝ)) : ℝ) * (Fintype.card P : ℝ) - (k : ℝ)) /
        (k : ℝ) := by
    simp [LinearMonotoneErasureCode.overhead_def, ceil_div_rat_eq_real]
  have hceil_lt : (Nat.ceil ((k : ℝ) / (minAccessSize 𝒜 : ℝ)) : ℝ) <
      (k : ℝ) / (minAccessSize 𝒜 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hk_pos.le hτ_pos.le)
  have hstrict :
      ((Nat.ceil ((k : ℝ) / (minAccessSize 𝒜 : ℝ)) : ℝ) * (Fintype.card P : ℝ) - (k : ℝ)) /
          (k : ℝ) <
        ((Fintype.card P : ℝ) - (minAccessSize 𝒜 : ℝ)) / (minAccessSize 𝒜 : ℝ) +
          (Fintype.card P : ℝ) / (k : ℝ) := by
    have hmul : (Nat.ceil ((k : ℝ) / (minAccessSize 𝒜 : ℝ)) : ℝ) * (Fintype.card P : ℝ) <
        ((k : ℝ) / (minAccessSize 𝒜 : ℝ) + 1) * (Fintype.card P : ℝ) :=
      mul_lt_mul_of_pos_right hceil_lt hn_pos
    have hdiv : ((Nat.ceil ((k : ℝ) / (minAccessSize 𝒜 : ℝ)) : ℝ) * (Fintype.card P : ℝ) -
        (k : ℝ)) / (k : ℝ) <
        (((k : ℝ) / (minAccessSize 𝒜 : ℝ) + 1) * (Fintype.card P : ℝ) - (k : ℝ)) / (k : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hk_pos
    refine hdiv.trans_eq ?_
    have hk0 := hk_pos.ne'
    have hτ0 := hτ_pos.ne'
    field_simp
    ring
  exact ⟨_, inferInstance, inferInstance, _, C, uniformCeilingCode_isComplete h𝒜 k, hov,
    hov ▸ hstrict⟩

/-- Asymptotic `ε`-slack overhead upper bound: for every `ε > 0` and every `k : ℕ` with
`|P| / ε < k`, there exists a complete `[m, k]`-linear monotone erasure code `C` for `𝒜` over a
finite field with `C.overhead < (|P| - minAccessSize 𝒜) / minAccessSize 𝒜 + ε`. -/
theorem exists_complete_code_overhead_lt_threshold_bound_add_eps {P : Type*} [Fintype P]
    {𝒜 : Set (Set P)} (h𝒜 : IsNontrivialAccessStructure 𝒜) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : (Fintype.card P : ℝ) / ε < (k : ℝ)) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (m : ℕ)
        (C : LinearMonotoneErasureCode F P k m),
      C.IsComplete 𝒜 ∧
        C.overhead <
          ((Fintype.card P : ℝ) - (minAccessSize 𝒜 : ℝ)) / (minAccessSize 𝒜 : ℝ) + ε := by
  have hk_pos_real : (0 : ℝ) < (k : ℝ) :=
    (div_nonneg (Nat.cast_nonneg (Fintype.card P)) hε.le).trans_lt hk
  have hk1 : 1 ≤ k := by
    have : 0 < k := Nat.cast_pos.mp hk_pos_real
    omega
  obtain ⟨F, instF, instFin, m, C, hcomp, _, hlt⟩ :=
    exists_complete_code_overhead_lt_threshold_bound_add h𝒜 hk1
  have hnk : (Fintype.card P : ℝ) / (k : ℝ) < ε := by
    rwa [div_lt_iff₀ hk_pos_real, mul_comm, ← div_lt_iff₀ hε]
  exact ⟨F, instF, instFin, m, C, hcomp, by linarith⟩

/-- Odd-dimension strict overhead lower bound on `𝒜 = thresholdAccessStructure (Fin 3) 2` (`n = 3`,
`minAccessSize 𝒜 = 2`): for **every** odd `k : ℕ` and **every** field `F` and complete
`[m, k]`-linear monotone erasure code `C : LinearMonotoneErasureCode F (Fin 3) k m`,
`C.overhead ≥ 1 / 2 + 1 / (2 * k) > (n - minAccessSize 𝒜) / minAccessSize 𝒜`. -/
theorem odd_k_overhead_gt_threshold_bound :
    let 𝒜 := thresholdAccessStructure (Fin 3) 2
    IsNontrivialAccessStructure 𝒜 ∧
      minAccessSize 𝒜 = 2 ∧
      ∀ {k : ℕ}, Odd k →
        ∀ {F : Type*} [Field F] {m : ℕ} (C : LinearMonotoneErasureCode F (Fin 3) k m),
          C.IsComplete 𝒜 →
            1 / 2 + 1 / (2 * (k : ℝ)) ≤ C.overhead ∧
              ((Fintype.card (Fin 3) : ℝ) - (minAccessSize 𝒜 : ℝ)) / (minAccessSize 𝒜 : ℝ) <
                C.overhead := by
  dsimp only
  have hcard3 : (2 : ℕ) ≤ Nat.card (Fin 3) := by simp
  have h𝒜 : IsNontrivialAccessStructure (thresholdAccessStructure (Fin 3) 2) :=
    isNontrivialAccessStructure_thresholdAccessStructure (by omega) hcard3
  have hτ : minAccessSize (thresholdAccessStructure (Fin 3) 2) = 2 :=
    minAccessSize_thresholdAccessStructure hcard3
  refine ⟨h𝒜, hτ, fun {k} hk_odd {F} _ {m} C hcomp ↦ ?_⟩
  have hpair : ∀ (i j : Fin 3), i ≠ j → k ≤ C.fragSize i + C.fragSize j := fun i j hij ↦ by
    have hnc : ({i, j} : Set (Fin 3)).ncard = 2 := Set.ncard_pair hij
    have hmem : ({i, j} : Set (Fin 3)) ∈ thresholdAccessStructure (Fin 3) 2 :=
      mem_thresholdAccessStructure_of_finite.mpr hnc
    have hle := C.k_le_sum_fragSize_of_isSufficient
      ((C.isComplete_iff_forall_isSufficient _).mp hcomp _ hmem)
    refine hle.trans_eq ?_
    trans (∑ p : Fin 3, if p ∈ ({i, j} : Set (Fin 3)) then C.fragSize p else 0)
    · exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> rfl
    · rw [← Finset.sum_filter]
      have hflt : Finset.univ.filter (· ∈ ({i, j} : Set (Fin 3))) = ({i, j} : Finset (Fin 3)) := by
        ext x; simp
      rw [hflt, Finset.sum_pair hij]
  have h01 := hpair 0 1 (by decide)
  have h02 := hpair 0 2 (by decide)
  have h12 := hpair 1 2 (by decide)
  have hsum : C.fragSize 0 + C.fragSize 1 + C.fragSize 2 = m := by
    have hs := C.sum_fragSize
    rwa [Fin.sum_univ_three] at hs
  rcases hk_odd with ⟨r, rfl⟩
  have hparity : 3 * (2 * r + 1) + 1 ≤ 2 * m := by omega
  have hk_pos : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k_pos : (0 : ℝ) < 2 * ((2 * r + 1 : ℕ) : ℝ) := by positivity
  have hreal : (3 : ℝ) * ((2 * r + 1 : ℕ) : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast hparity
  have hov1 := C.overhead_add_one (by omega : 0 < 2 * r + 1)
  have hlb : 1 / 2 + 1 / (2 * ((2 * r + 1 : ℕ) : ℝ)) ≤ C.overhead := by
    have hdiv : (3 * ((2 * r + 1 : ℕ) : ℝ) + 1) / (2 * ((2 * r + 1 : ℕ) : ℝ)) ≤
        (m : ℝ) / ((2 * r + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ h2k_pos hk_pos]
      have hm_mul := mul_le_mul_of_nonneg_right hreal hk_pos.le
      linarith
    have hsplit : (3 * ((2 * r + 1 : ℕ) : ℝ) + 1) / (2 * ((2 * r + 1 : ℕ) : ℝ)) =
        3 / 2 + 1 / (2 * ((2 * r + 1 : ℕ) : ℝ)) := by
      field_simp [hk_pos.ne']
    linarith
  refine ⟨hlb, ?_⟩
  rw [hτ]; simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hpos_term : (0 : ℝ) < 1 / (2 * ((2 * r + 1 : ℕ) : ℝ)) := one_div_pos.mpr h2k_pos
  linarith

/-- Non-vacuity and sharpness companion to `odd_k_overhead_gt_threshold_bound`: for every odd
`k = 2 * r + 1`, the MDS block code with fragment counts `(r + 1, r + 1, r)` realizes a complete
`[3 * r + 2, 2 * r + 1]`-code attaining the exact odd-`k` minimum overhead `1 / 2 + 1 / (2 * k)`. -/
theorem exists_odd_k_sharp_threshold_code {k : ℕ} (hk_odd : Odd k) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (m : ℕ)
        (C : LinearMonotoneErasureCode F (Fin 3) k m),
      C.IsComplete (thresholdAccessStructure (Fin 3) 2) ∧
        C.overhead = 1 / 2 + 1 / (2 * (k : ℝ)) := by
  rcases hk_odd with ⟨r, rfl⟩
  let h : Fin 3 → ℕ := ![r + 1, r + 1, r]
  have hsum : ∑ i : Fin 3, h i = 3 * r + 2 := by
    rw [Fin.sum_univ_three]
    dsimp [h]
    omega
  have hk_le : 2 * r + 1 ≤ ∑ i : Fin 3, h i := by omega
  let C := galoisMdsBlockCode h hk_le
  have hcomp : C.IsComplete (thresholdAccessStructure (Fin 3) 2) := by
    rw [galoisMdsBlockCode_isComplete_iff]
    intro A hA
    rw [mem_thresholdAccessStructure_of_finite] at hA
    let SA : Finset (Fin 3) := Finset.univ.filter (· ∈ A)
    have hSA_coe : (SA : Set (Fin 3)) = A := by ext x; simp [SA]
    have hSA_card : SA.card = 2 := by rw [← Set.ncard_coe_finset, hSA_coe, hA]
    obtain ⟨i, j, hij, hSA_eq⟩ := Finset.card_eq_two.mp hSA_card
    have hsumA : (∑ p : Fin 3, if p ∈ A then h p else 0) = h i + h j := by
      rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ A) = SA from rfl,
        hSA_eq, Finset.sum_pair hij]
    rw [hsumA]
    fin_cases i <;> fin_cases j <;> simp [h] at hij ⊢ <;> omega
  refine ⟨_, inferInstance, inferInstance, _, C, hcomp, ?_⟩
  simp only [LinearMonotoneErasureCode.overhead_def, hsum]
  have hk0 : (((2 * r + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at hk0 ⊢
  field_simp [hk0]
  ring

end Papers.arxiv_2605_22426

end
