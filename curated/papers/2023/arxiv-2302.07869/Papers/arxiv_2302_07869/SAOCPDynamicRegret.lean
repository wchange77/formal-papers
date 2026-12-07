module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadyot Bhatnagar, Huan Wang, Caiming Xiong,
   Yu Bai, "Improved Online Conformal Prediction via Strongly Adaptive Online Learning",
   arXiv:2302.07869 (v1), https://arxiv.org/abs/2302.07869. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07869.Defs
public import Papers.arxiv_2302_07869.SFOGD
public import Papers.arxiv_2302_07869.SAOCPCoverage
public import Papers.arxiv_2302_07869.SAOCPRegret
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dynamic Regret and Coverage Instantiation for SAOCP (`arXiv:2302.07869v1`, Appendix B.2 & B.4)

Formalizes the dynamic regret guarantee (`prop:cbce_dynamic_regret`, `eqn:cbce_dynamic_regret`,
`proofs.tex:23-66`) and the concrete distribution-free randomized coverage instantiation
(`thm_cbce_coverage_nonexp_saocpNorm`, `proofs.tex:151-199`) of normalized SAOCP (`saocpNormPred`):

1. **Dynamic regret (`prop:cbce_dynamic_regret`)**:
   - `dynamicRegret` (`eqn:cbce_dynamic_regret` LHS against arbitrary comparator sequence
     `sStar : ℕ → ℝ`), `dynamicRegret_eq_sum_sub_self` (exact equality with
     `∑_{t = τ}^{τ + k - 1} (ℓ^{(t)}(ŝ_t) - ℓ^{(t)}(S_t))` in `eqn:cbce_dynamic_regret`),
     `totalVariation_step_le` and `totalVariation_le_pathLength` (`eq:total_variation`), and
     `prop_cbce_dynamic_regret` / `prop_cbce_dynamic_regret_full`:
     `dynamicRegret α S (saocpNormPred α D g S) τ k ≤
       23 * D * ((pathLength S τ k / D)^(1/3) * k^(2/3) + √k) * √(log T + 1)`.
2. **Distribution-free coverage instantiation on `saocpNormPred`**:
   - `saocpNormExpertPred`, `saocpNormExpertPred_eq_before`, and
     `thm_cbce_coverage_nonexp_saocpNorm` with explicit constant `2 + √3` (`proofs.tex:189`).

All declarations live strictly in `namespace Papers.arxiv_2302_07869`.
-/

namespace Papers.arxiv_2302_07869

public section

open scoped BigOperators

/-! ### 1. Dynamic Regret (`prop:cbce_dynamic_regret`, `proofs.tex:23-66`) -/

section DynamicRegret

private lemma saocpNormPred_eq (α D : ℝ) (g : ℕ) (S : ℕ → ℝ) (t : ℕ) :
    saocpNormPred α D g S t =
      saocpPred α D (D / Real.sqrt 3) ((1 + 1 / Real.sqrt 3) * D) 1 g S t := rfl

private lemma Icc_eq_map_range (i m : ℕ) (hm : 1 ≤ m) :
    Finset.Icc i (i + m - 1) = (Finset.range m).map ⟨(i + ·), add_right_injective i⟩ := by
  ext t
  simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨t - i, by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega⟩

/-- Dynamic regret on interval `[τ, τ + k - 1]` against an arbitrary sequence of comparators
`sStar : ℕ → ℝ` (`eqn:cbce_dynamic_regret`, `proofs.tex:28`). -/
noncomputable def dynamicRegret (α : ℝ) (S sHat : ℕ → ℝ) (τ k : ℕ) : ℝ :=
  (∑ t ∈ Finset.Icc τ (τ + k - 1), pinballLoss α (S t) (sHat t)) -
    ⨅ sStar : ℕ → ℝ, ∑ t ∈ Finset.Icc τ (τ + k - 1), pinballLoss α (S t) (sStar t)

/-- Unfolding lemma for `dynamicRegret`. -/
theorem dynamicRegret_def (α : ℝ) (S sHat : ℕ → ℝ) (τ k : ℕ) :
    dynamicRegret α S sHat τ k =
      (∑ t ∈ Finset.Icc τ (τ + k - 1), pinballLoss α (S t) (sHat t)) -
        ⨅ sStar : ℕ → ℝ, ∑ t ∈ Finset.Icc τ (τ + k - 1), pinballLoss α (S t) (sStar t) := by
  rfl

/-- Exact comparator-minimization identity in `eqn:cbce_dynamic_regret` (`proofs.tex:28-29`):
for `α ∈ [0, 1]`, `min_{s*_{τ:τ+k-1}} ∑_{t=τ}^{τ+k-1} ℓ^{(t)}(s*_t) = 0 = ∑ ℓ^{(t)}(S_t)`, hence
`dynamicRegret α S sHat τ k = ∑_{t=τ}^{τ+k-1} (ℓ^{(t)}(ŝ_t) - ℓ^{(t)}(S_t))`. -/
theorem dynamicRegret_eq_sum_sub_self {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (S sHat : ℕ → ℝ) (τ k : ℕ) :
    dynamicRegret α S sHat τ k =
      ∑ t ∈ Finset.Icc τ (τ + k - 1),
        (pinballLoss α (S t) (sHat t) - pinballLoss α (S t) (S t)) := by
  rw [dynamicRegret_def]
  have hinf :
      (⨅ sStar : ℕ → ℝ, ∑ t ∈ Finset.Icc τ (τ + k - 1), pinballLoss α (S t) (sStar t)) = 0 := by
    refine le_antisymm ?_ ?_
    · have hbdd : BddBelow (Set.range fun sStar : ℕ → ℝ ↦
          ∑ t ∈ Finset.Icc τ (τ + k - 1), pinballLoss α (S t) (sStar t)) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨sStar, rfl⟩
        exact Finset.sum_nonneg fun t _ ↦ pinballLoss_nonneg hα0 hα1 (S t) (sStar t)
      calc (⨅ sStar : ℕ → ℝ, ∑ t ∈ Finset.Icc τ (τ + k - 1), pinballLoss α (S t) (sStar t))
          ≤ ∑ t ∈ Finset.Icc τ (τ + k - 1), pinballLoss α (S t) (S t) := ciInf_le hbdd S
        _ = 0 := Finset.sum_eq_zero fun t _ ↦ pinballLoss_self α (S t)
    · exact le_ciInf fun sStar ↦
        Finset.sum_nonneg fun t _ ↦ pinballLoss_nonneg hα0 hα1 (S t) (sStar t)
  rw [hinf, sub_zero]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [pinballLoss_self, sub_zero]

/-- **Total variation bound (`eq:total_variation`, `proofs.tex:63-65`)**:
For `α ∈ [0, 1]` and any `s' : ℝ` (in particular `s' ∈ [0, D]`),
`|ℓ^{(t)}(s') - ℓ^{(t - 1)}(s')| ≤ |S t - S (t - 1)|`. -/
theorem totalVariation_step_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (S : ℕ → ℝ) (t : ℕ)
    (s' : ℝ) :
    |pinballLoss α (S t) s' - pinballLoss α (S (t - 1)) s'| ≤ |S t - S (t - 1)| :=
  abs_pinballLoss_sub_le_of_radius hα0 hα1 (S t) (S (t - 1)) s'

/-- Cumulative total variation bound (`eq:total_variation`):
the sum of `⨆ s' ∈ [0, D], |ℓ^{(t)}(s') - ℓ^{(t - 1)}(s')|` over `t ∈ [τ+1, τ+k-1]`
is at most `pathLength S τ k`. -/
theorem totalVariation_le_pathLength {α D : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hD : 0 ≤ D)
    (S : ℕ → ℝ) (τ k : ℕ) :
    ∑ t ∈ Finset.Icc (τ + 1) (τ + k - 1),
      (⨆ s' : Set.Icc (0 : ℝ) D, |pinballLoss α (S t) s' - pinballLoss α (S (t - 1)) s'|) ≤
    pathLength S τ k := by
  have : Nonempty (Set.Icc (0 : ℝ) D) := ⟨⟨0, le_rfl, hD⟩⟩
  rw [pathLength_def]
  exact Finset.sum_le_sum fun t _ ↦ ciSup_le fun s' ↦ totalVariation_step_le hα0 hα1 S t s'

private lemma pathLength_nonneg (S : ℕ → ℝ) (τ k : ℕ) : 0 ≤ pathLength S τ k := by
  rw [pathLength_def]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma telescope_sub_Icc (S : ℕ → ℝ) {a t : ℕ} (hat : a ≤ t) :
    S t - S a = ∑ r ∈ Finset.Icc (a + 1) t, (S r - S (r - 1)) := by
  induction t, hat using Nat.le_induction with
  | base => simp
  | succ u hu ih =>
    have hIcc : Finset.Icc (a + 1) (u + 1) = insert (u + 1) (Finset.Icc (a + 1) u) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel, ← ih]; ring

/-- Within a single block `[a, b]` of length `b + 1 - a`, the loss of constant comparator `S a`
is at most `(b + 1 - a) * ∑_{r = a + 1}^b |S r - S (r - 1)|`. -/
private lemma block_comparator_variation_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (S : ℕ → ℝ)
    (a b : ℕ) :
    ∑ t ∈ Finset.Icc a b, pinballLoss α (S t) (S a) ≤
      ((b + 1 - a : ℕ) : ℝ) * ∑ r ∈ Finset.Icc (a + 1) b, |S r - S (r - 1)| := by
  have hpoint : ∀ t ∈ Finset.Icc a b,
      pinballLoss α (S t) (S a) ≤ ∑ r ∈ Finset.Icc (a + 1) b, |S r - S (r - 1)| := by
    intro t ht
    have htm := Finset.mem_Icc.mp ht
    have hlip : pinballLoss α (S t) (S a) ≤ |S t - S a| := by
      have h1 := abs_pinballLoss_sub_le_of_radius hα0 hα1 (S t) (S a) (S a)
      rwa [pinballLoss_self, sub_zero, abs_of_nonneg (pinballLoss_nonneg hα0 hα1 _ _)] at h1
    have htel : |S t - S a| ≤ ∑ r ∈ Finset.Icc (a + 1) t, |S r - S (r - 1)| := by
      rw [telescope_sub_Icc S htm.1]; exact Finset.abs_sum_le_sum_abs _ _
    have hsub : ∑ r ∈ Finset.Icc (a + 1) t, |S r - S (r - 1)| ≤
        ∑ r ∈ Finset.Icc (a + 1) b, |S r - S (r - 1)| :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right htm.2) (fun _ _ _ ↦ abs_nonneg _)
    exact hlip.trans (htel.trans hsub)
  calc ∑ t ∈ Finset.Icc a b, pinballLoss α (S t) (S a)
      ≤ ∑ _t ∈ Finset.Icc a b, ∑ r ∈ Finset.Icc (a + 1) b, |S r - S (r - 1)| :=
        Finset.sum_le_sum hpoint
    _ = ((b + 1 - a : ℕ) : ℝ) * ∑ r ∈ Finset.Icc (a + 1) b, |S r - S (r - 1)| := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]

/-- Even block partition of `[τ, τ + k - 1]` into `K = (k + L - 1) / L` blocks of size `≤ L`
(`1 ≤ L`), bounding dynamic regret by `L * pathLength + 15 * D * √(log T + 1) * K * √L`. -/
private lemma dynamicRegret_block_partition_le {α D : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hD : 0 < D) {g : ℕ} (hg : 1 ≤ g) {S : ℕ → ℝ} {T τ k L : ℕ}
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D)
    (hτ : 1 ≤ τ) (hk : 1 ≤ k) (hend : τ + k - 1 ≤ T) (hL1 : 1 ≤ L) :
    let K : ℕ := (k + L - 1) / L
    ∑ t ∈ Finset.Icc τ (τ + k - 1),
      (pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) (S t)) ≤
    (L : ℝ) * pathLength S τ k +
      15 * D * Real.sqrt (Real.log (T : ℝ) + 1) * ((K : ℝ) * Real.sqrt (L : ℝ)) := by
  intro K
  have hk_le_KL : k ≤ K * L := by
    have hdiv : L * K + (k + L - 1) % L = k + L - 1 := Nat.div_add_mod (k + L - 1) L
    have hmod : (k + L - 1) % L < L := Nat.mod_lt _ (by omega)
    rw [Nat.mul_comm] at hdiv
    omega
  let bStart : ℕ → ℕ := fun j ↦ τ + min (j * L) k
  let bEnd : ℕ → ℕ := fun j ↦ τ + min ((j + 1) * L) k - 1
  have hpart : ∀ f : ℕ → ℝ,
      ∑ t ∈ Finset.Icc τ (τ + k - 1), f t =
        ∑ j ∈ Finset.range K, ∑ t ∈ Finset.Icc (bStart j) (bEnd j), f t := by
    intro f
    have hstep : ∀ n : ℕ,
        ∑ t ∈ Finset.Icc τ (τ + min (n * L) k - 1), f t =
          ∑ j ∈ Finset.range n, ∑ t ∈ Finset.Icc (bStart j) (bEnd j), f t := by
      intro n
      induction n with
      | zero =>
        rw [zero_mul, Nat.zero_min, add_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty,
          Finset.range_zero, Finset.sum_empty]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        by_cases hfull : m * L < k
        · have hIcc : Finset.Icc τ (τ + min ((m + 1) * L) k - 1) =
              Finset.Icc τ (τ + min (m * L) k - 1) ∪ Finset.Icc (bStart m) (bEnd m) := by
            ext t; simp only [Finset.mem_Icc, Finset.mem_union, bStart, bEnd]
            have hle : m * L ≤ (m + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ m)
            omega
          have hdisj : Disjoint (Finset.Icc τ (τ + min (m * L) k - 1))
              (Finset.Icc (bStart m) (bEnd m)) := by
            rw [Finset.disjoint_iff_ne]
            intro x hx y hy; simp only [Finset.mem_Icc, bStart, bEnd] at hx hy; omega
          rw [hIcc, Finset.sum_union hdisj]
        · have hge : k ≤ m * L := Nat.le_of_not_lt hfull
          have hge2 : k ≤ (m + 1) * L := hge.trans (Nat.mul_le_mul_right L (Nat.le_succ m))
          rw [min_eq_right hge, min_eq_right hge2]
          have hempty : Finset.Icc (bStart m) (bEnd m) = ∅ := by
            simp only [bStart, bEnd, min_eq_right hge, min_eq_right hge2]
            exact Finset.Icc_eq_empty (by omega)
          rw [hempty, Finset.sum_empty, add_zero]
    have hK_eq := hstep K
    rwa [min_eq_right hk_le_KL] at hK_eq
  have hpath_blocks :
      ∑ j ∈ Finset.range K, ∑ r ∈ Finset.Icc (bStart j + 1) (bEnd j), |S r - S (r - 1)| ≤
      pathLength S τ k := by
    rw [pathLength_def]
    have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint
        (fun j ↦ Finset.Icc (bStart j + 1) (bEnd j)) := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_iff_ne]
      intro x hx y hy; simp only [Finset.mem_Icc, bStart, bEnd] at hx hy
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : (j₁ + 1) * L ≤ j₂ * L := Nat.mul_le_mul_right L (by omega)
        omega
      · have hle : (j₂ + 1) * L ≤ j₁ * L := Nat.mul_le_mul_right L (by omega)
        omega
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
    intro r hr
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc, bStart, bEnd] at hr ⊢
    rcases hr with ⟨j, _, h1, h2⟩; exact ⟨by omega, by omega⟩
  have hblock : ∀ j ∈ Finset.range K,
      ∑ t ∈ Finset.Icc (bStart j) (bEnd j),
        (pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) (S t)) ≤
      (L : ℝ) * ∑ r ∈ Finset.Icc (bStart j + 1) (bEnd j), |S r - S (r - 1)| +
        15 * D * Real.sqrt (Real.log (T : ℝ) + 1) * Real.sqrt (L : ℝ) := by
    intro j _
    by_cases hne : bStart j ≤ bEnd j
    · set m := bEnd j + 1 - bStart j
      have hm1 : 1 ≤ m := by omega
      have hmL : m ≤ L := by
        have h1 : min ((j + 1) * L) k ≤ min (j * L) k + L := by
          rcases le_total (j * L) k with hjk | hjk
          · rw [min_eq_left hjk]
            exact (min_le_left _ _).trans_eq (by rw [Nat.succ_mul])
          · rw [min_eq_right hjk, min_eq_right (hjk.trans (Nat.mul_le_mul_right L (Nat.le_succ j)))]
            omega
        dsimp only [m, bStart, bEnd]; omega
      have hbEnd_eq : bEnd j = bStart j + m - 1 := by omega
      have hbStart_ge1 : 1 ≤ bStart j := by dsimp only [bStart]; omega
      have hbEnd_leT : bStart j + m - 1 ≤ T := by
        rw [← hbEnd_eq]; dsimp only [bEnd]; omega
      have hsplit :
          ∑ t ∈ Finset.Icc (bStart j) (bEnd j),
            (pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) (S t)) =
          intervalRegret α S (saocpNormPred α D g S) (bStart j) m (S (bStart j)) +
            ∑ t ∈ Finset.Icc (bStart j) (bEnd j), pinballLoss α (S t) (S (bStart j)) := by
        rw [intervalRegret_def, ← hbEnd_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [pinballLoss_self]; ring
      rw [hsplit]
      have hsa := intervalRegret_saocpNorm_le hα0 hα1 hD hg hS hbStart_ge1 hm1 hbEnd_leT
        (S (bStart j))
      have hsa_L : 15 * D * Real.sqrt ((m : ℝ) * (Real.log (T : ℝ) + 1)) ≤
          15 * D * Real.sqrt (Real.log (T : ℝ) + 1) * Real.sqrt (L : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg m)]
        have hle : Real.sqrt (m : ℝ) ≤ Real.sqrt (L : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hmL)
        have hnn : 0 ≤ 15 * D * Real.sqrt (Real.log (T : ℝ) + 1) := by positivity
        nlinarith
      have hvar := block_comparator_variation_le hα0 hα1 S (bStart j) (bEnd j)
      have hvar_L : (m : ℝ) * ∑ r ∈ Finset.Icc (bStart j + 1) (bEnd j), |S r - S (r - 1)| ≤
          (L : ℝ) * ∑ r ∈ Finset.Icc (bStart j + 1) (bEnd j), |S r - S (r - 1)| :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmL)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      linarith
    · rw [Finset.Icc_eq_empty hne, Finset.sum_empty]
      have hnn1 : 0 ≤ (L : ℝ) * ∑ r ∈ Finset.Icc (bStart j + 1) (bEnd j), |S r - S (r - 1)| :=
        mul_nonneg (Nat.cast_nonneg L) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have hnn2 : 0 ≤ 15 * D * Real.sqrt (Real.log (T : ℝ) + 1) * Real.sqrt (L : ℝ) := by
        positivity
      linarith
  rw [hpart]
  calc ∑ j ∈ Finset.range K, ∑ t ∈ Finset.Icc (bStart j) (bEnd j),
        (pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) (S t))
      ≤ ∑ j ∈ Finset.range K,
          ((L : ℝ) * ∑ r ∈ Finset.Icc (bStart j + 1) (bEnd j), |S r - S (r - 1)| +
            15 * D * Real.sqrt (Real.log (T : ℝ) + 1) * Real.sqrt (L : ℝ)) :=
        Finset.sum_le_sum hblock
    _ = (L : ℝ) * (∑ j ∈ Finset.range K,
          ∑ r ∈ Finset.Icc (bStart j + 1) (bEnd j), |S r - S (r - 1)|) +
        15 * D * Real.sqrt (Real.log (T : ℝ) + 1) * ((K : ℝ) * Real.sqrt (L : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]; ring
    _ ≤ (L : ℝ) * pathLength S τ k +
        15 * D * Real.sqrt (Real.log (T : ℝ) + 1) * ((K : ℝ) * Real.sqrt (L : ℝ)) := by gcongr

/-- **Proposition (`prop:cbce_dynamic_regret`, `eqn:cbce_dynamic_regret`, `proofs.tex:23-66`)**:
For any `1 ≤ g`, `α ∈ [0, 1]`, `0 < D`, `S t ∈ [0, D]` on `[1, T]`, and interval
`[τ, τ + k - 1] ⊆ [1, T]` (`k ≥ 1`), normalized SAOCP achieves dynamic regret
`≤ 23 * D * ((V / D)^(1/3) * k^(2/3) + √k) * √(log T + 1)`. -/
theorem prop_cbce_dynamic_regret {α D : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hD : 0 < D)
    {g : ℕ} (hg : 1 ≤ g) {S : ℕ → ℝ} {T τ k : ℕ}
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D)
    (hτ : 1 ≤ τ) (hk : 1 ≤ k) (hend : τ + k - 1 ≤ T) :
    ∑ t ∈ Finset.Icc τ (τ + k - 1),
      (pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) (S t)) ≤
    23 * D * ((pathLength S τ k / D) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) + Real.sqrt (k : ℝ)) *
      Real.sqrt (Real.log (T : ℝ) + 1) := by
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (T : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T) : (1 : ℝ) ≤ (T : ℝ))]
  have hsqrt_log_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (T : ℝ) + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (Real.log (T : ℝ) + 1) := Real.sqrt_le_sqrt hlog_ge1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set V : ℝ := pathLength S τ k
  set v : ℝ := V / D
  have hV_nn : 0 ≤ V := pathLength_nonneg S τ k
  have hv_nn : 0 ≤ v := div_nonneg hV_nn hD.le
  have hV_eq : V = D * v := by dsimp [v]; field_simp [hD.ne']
  have hvk_nn : 0 ≤ v ^ (1 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) := by positivity
  by_cases hv_small : v * Real.sqrt (k : ℝ) ≤ 1
  · have hpart := dynamicRegret_block_partition_le hα0 hα1 hD hg hS hτ hk hend hk
    have hK_eq : (k + k - 1) / k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    dsimp only at hpart
    rw [hK_eq, Nat.cast_one, one_mul] at hpart
    have hvar_le : (k : ℝ) * V ≤ D * Real.sqrt (k : ℝ) := by
      have hk_sq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
      have h1 : D * Real.sqrt (k : ℝ) * (v * Real.sqrt (k : ℝ)) ≤ D * Real.sqrt (k : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hv_small (by positivity)
      have h2 : (k : ℝ) * V = D * Real.sqrt (k : ℝ) * (v * Real.sqrt (k : ℝ)) := by
        rw [hV_eq]; nlinarith [hk_sq]
      linarith
    have hvar_log : (k : ℝ) * V ≤ D * Real.sqrt (k : ℝ) * Real.sqrt (Real.log (T : ℝ) + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_log_ge1 (by positivity : 0 ≤ D * Real.sqrt (k : ℝ))
      linarith
    have hnn : 0 ≤ D * Real.sqrt (Real.log (T : ℝ) + 1) := by positivity
    have hsk_nn : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
    nlinarith
  · have hv_gt : 1 < v * Real.sqrt (k : ℝ) := lt_of_not_ge hv_small
    have hv_pos : 0 < v := by
      by_contra hv0
      have hv_eq0 : v = 0 := le_antisymm (not_lt.mp hv0) hv_nn
      rw [hv_eq0, zero_mul] at hv_gt; linarith
    by_cases hv_big : (k : ℝ) ≤ v
    · have hsum_single :
          ∑ t ∈ Finset.Icc τ (τ + k - 1),
            (pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) (S t)) ≤
          15 * D * (k : ℝ) * Real.sqrt (Real.log (T : ℝ) + 1) := by
        have hpt : ∀ t ∈ Finset.Icc τ (τ + k - 1),
            pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) (S t) ≤
            15 * D * Real.sqrt (Real.log (T : ℝ) + 1) := by
          intro t ht
          have htm := Finset.mem_Icc.mp ht
          have h1 := intervalRegret_saocpNorm_le hα0 hα1 hD hg hS (by omega : 1 ≤ t) le_rfl
            (by omega) (S t)
          rwa [intervalRegret_def, show t + 1 - 1 = t by omega, Finset.Icc_self,
            Finset.sum_singleton, Nat.cast_one, one_mul] at h1
        calc ∑ t ∈ Finset.Icc τ (τ + k - 1),
              (pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) (S t))
            ≤ ∑ _t ∈ Finset.Icc τ (τ + k - 1),
                (15 * D * Real.sqrt (Real.log (T : ℝ) + 1)) := Finset.sum_le_sum hpt
          _ = 15 * D * (k : ℝ) * Real.sqrt (Real.log (T : ℝ) + 1) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
                show τ + k - 1 + 1 - τ = k by omega]; ring
      have hk_le_vk : (k : ℝ) ≤ v ^ (1 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) := by
        calc (k : ℝ) = (k : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_add hk_pos]; norm_num
          _ ≤ v ^ (1 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hk_pos.le hv_big (by norm_num))
                (by positivity)
      have hnn : 0 ≤ D * Real.sqrt (Real.log (T : ℝ) + 1) := by positivity
      have hsk_nn : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
      nlinarith
    · have hv_lt_k : v < (k : ℝ) := lt_of_not_ge hv_big
      set x : ℝ := ((k : ℝ) / v) ^ (2 / 3 : ℝ)
      have hkv_gt1 : 1 < (k : ℝ) / v := (one_lt_div hv_pos).mpr hv_lt_k
      have hx_gt1 : 1 < x := Real.one_lt_rpow hkv_gt1 (by norm_num)
      have hkv_lt_k32 : (k : ℝ) / v < (k : ℝ) ^ (3 / 2 : ℝ) := by
        rw [div_lt_iff₀ hv_pos]
        have hk32 : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * Real.sqrt (k : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk_pos.le (by norm_num)]; norm_num
        rw [hk32]; nlinarith [hk_pos]
      have hx_lt_k : x < (k : ℝ) := by
        calc x < ((k : ℝ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
              Real.rpow_lt_rpow (by positivity) hkv_lt_k32 (by norm_num)
          _ = (k : ℝ) := by rw [← Real.rpow_mul hk_pos.le]; norm_num
      set L : ℕ := Nat.floor x
      have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx_gt1.le).ne'
      have hL_le_x : (L : ℝ) ≤ x := Nat.floor_le (by positivity)
      have hx_le_2L : x ≤ 2 * (L : ℝ) := by
        have hlt : x < (L : ℝ) + 1 := Nat.lt_floor_add_one x
        have hL1_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
        linarith
      have hpart := dynamicRegret_block_partition_le hα0 hα1 hD hg hS hτ hk hend hL1
      dsimp only at hpart
      set K : ℕ := (k + L - 1) / L
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
      have hK_le : (K : ℝ) ≤ (k : ℝ) / (L : ℝ) + 1 := by
        have hnat : K * L ≤ k + L :=
          (Nat.div_mul_le_self (k + L - 1) L).trans (by omega)
        have hreal : (K : ℝ) * (L : ℝ) ≤ (k : ℝ) + (L : ℝ) := by exact_mod_cast hnat
        rw [← div_add_same hL_pos.ne']
        exact (le_div_iff₀ hL_pos).mpr hreal
      set M : ℝ := v ^ (1 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ)
      set W : ℝ := D * Real.sqrt (Real.log (T : ℝ) + 1)
      have hW_nn : 0 ≤ W := by dsimp [W]; positivity
      have hxv : x * v = M := by
        dsimp [x, M]
        rw [Real.div_rpow hk_pos.le hv_pos.le, div_mul_eq_mul_div,
          show (k : ℝ) ^ (2 / 3 : ℝ) * v / v ^ (2 / 3 : ℝ) =
            (v / v ^ (2 / 3 : ℝ)) * (k : ℝ) ^ (2 / 3 : ℝ) by ring]
        congr 1
        rw [show v / v ^ (2 / 3 : ℝ) = v ^ (1 - 2 / 3 : ℝ) by
          rw [Real.rpow_sub hv_pos, Real.rpow_one]]; norm_num
      have hk_div_sx : (k : ℝ) / Real.sqrt x = M := by
        have hsx : Real.sqrt x = (k : ℝ) ^ (1 / 3 : ℝ) / v ^ (1 / 3 : ℝ) := by
          dsimp [x]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
            show (2 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 3 by norm_num,
            Real.div_rpow hk_pos.le hv_pos.le]
        dsimp [M]; rw [hsx, div_div_eq_mul_div, mul_comm, mul_div_assoc]; congr 1
        rw [show (k : ℝ) / (k : ℝ) ^ (1 / 3 : ℝ) = (k : ℝ) ^ (1 - 1 / 3 : ℝ) by
          rw [Real.rpow_sub hk_pos, Real.rpow_one]]; norm_num
      have hLV_le : (L : ℝ) * V ≤ M * W := by
        have h1 : (L : ℝ) * V ≤ D * M := by
          rw [hV_eq, ← hxv]; have := mul_le_mul_of_nonneg_right hL_le_x hv_nn; nlinarith
        have h2 := mul_le_mul_of_nonneg_left hsqrt_log_ge1 (mul_nonneg hD.le hvk_nn)
        dsimp [W]; linarith
      have hKsL_le : (K : ℝ) * Real.sqrt (L : ℝ) ≤ Real.sqrt 2 * M + Real.sqrt (k : ℝ) := by
        have hsL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
        have h1 : (K : ℝ) * Real.sqrt (L : ℝ) ≤
            (k : ℝ) / Real.sqrt (L : ℝ) + Real.sqrt (L : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_right hK_le hsL_pos.le
          have hsimp : ((k : ℝ) / (L : ℝ) + 1) * Real.sqrt (L : ℝ) =
              (k : ℝ) / Real.sqrt (L : ℝ) + Real.sqrt (L : ℝ) := by
            have hLsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) :=
              Real.mul_self_sqrt hL_pos.le
            field_simp [hL_pos.ne', hsL_pos.ne']; nlinarith [hLsq]
          linarith
        have h2 : Real.sqrt x ≤ Real.sqrt 2 * Real.sqrt (L : ℝ) := by
          rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt hx_le_2L
        have h3 : (k : ℝ) / Real.sqrt (L : ℝ) ≤ Real.sqrt 2 * ((k : ℝ) / Real.sqrt x) := by
          have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by positivity)
          rw [mul_div_assoc', div_le_div_iff₀ hsL_pos hsx_pos]; nlinarith [hk_pos]
        have h4 : Real.sqrt (L : ℝ) ≤ Real.sqrt (k : ℝ) :=
          Real.sqrt_le_sqrt (hL_le_x.trans hx_lt_k.le)
        rw [hk_div_sx] at h3; linarith
      have hs2_lt : Real.sqrt 2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h15_s2 : 15 * Real.sqrt 2 ≤ 22 := by linarith
      have hterm2 : 15 * W * ((K : ℝ) * Real.sqrt (L : ℝ)) ≤
          22 * M * W + 15 * Real.sqrt (k : ℝ) * W := by
        have hA := mul_le_mul_of_nonneg_left hKsL_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) hW_nn)
        have hB := mul_le_mul_of_nonneg_right h15_s2 (mul_nonneg hvk_nn hW_nn)
        linarith
      have hpartW : ∑ t ∈ Finset.Icc τ (τ + k - 1),
            (pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) (S t)) ≤
          (L : ℝ) * V + 15 * W * ((K : ℝ) * Real.sqrt (L : ℝ)) := by
        convert hpart using 1; dsimp [V, W]; ring
      have hsk_W_nn : 0 ≤ Real.sqrt (k : ℝ) * W := mul_nonneg (Real.sqrt_nonneg _) hW_nn
      calc ∑ t ∈ Finset.Icc τ (τ + k - 1),
            (pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) (S t))
          ≤ (L : ℝ) * V + 15 * W * ((K : ℝ) * Real.sqrt (L : ℝ)) := hpartW
        _ ≤ M * W + (22 * M * W + 15 * Real.sqrt (k : ℝ) * W) := add_le_add hLV_le hterm2
        _ ≤ 23 * (M + Real.sqrt (k : ℝ)) * W := by linarith
        _ = 23 * D * (M + Real.sqrt (k : ℝ)) * Real.sqrt (Real.log (T : ℝ) + 1) := by
            dsimp [W]; ring

/-- Full comparator-sequence statement of `prop:cbce_dynamic_regret` (`eqn:cbce_dynamic_regret`,
`proofs.tex:28-29`), combining the exact comparator-minimization equality with the path-length
bound. -/
theorem prop_cbce_dynamic_regret_full {α D : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hD : 0 < D)
    {g : ℕ} (hg : 1 ≤ g) {S : ℕ → ℝ} {T τ k : ℕ}
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D)
    (hτ : 1 ≤ τ) (hk : 1 ≤ k) (hend : τ + k - 1 ≤ T) :
    dynamicRegret α S (saocpNormPred α D g S) τ k =
        ∑ t ∈ Finset.Icc τ (τ + k - 1),
          (pinballLoss α (S t) (saocpNormPred α D g S t) - pinballLoss α (S t) (S t)) ∧
      dynamicRegret α S (saocpNormPred α D g S) τ k ≤
        23 * D * ((pathLength S τ k / D) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) +
          Real.sqrt (k : ℝ)) * Real.sqrt (Real.log (T : ℝ) + 1) := by
  have heq := dynamicRegret_eq_sum_sub_self hα0 hα1 S (saocpNormPred α D g S) τ k
  exact ⟨heq, heq.trans_le (prop_cbce_dynamic_regret hα0 hα1 hD hg hS hτ hk hend)⟩

/-- Specialization of `prop_cbce_dynamic_regret` at `D = 1` (`eqn:cbce_dynamic_regret`). -/
theorem prop_cbce_dynamic_regret_unit {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {g : ℕ} (hg : 1 ≤ g) {S : ℕ → ℝ} {T τ k : ℕ}
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc (0 : ℝ) 1)
    (hτ : 1 ≤ τ) (hk : 1 ≤ k) (hend : τ + k - 1 ≤ T) :
    ∑ t ∈ Finset.Icc τ (τ + k - 1),
      (pinballLoss α (S t) (saocpNormPred α 1 g S t) - pinballLoss α (S t) (S t)) ≤
    23 * (pathLength S τ k ^ (1 / 3 : ℝ) * (k : ℝ) ^ (2 / 3 : ℝ) + Real.sqrt (k : ℝ)) *
      Real.sqrt (Real.log (T : ℝ) + 1) := by
  simpa using prop_cbce_dynamic_regret hα0 hα1 one_pos hg hS hτ hk hend

end DynamicRegret

/-! ### 2. Instantiation of `thm_cbce_coverage_nonexp_saocpProb` on `saocpNormPred` -/

section CoverageInstantiation

/-- Extended SF-OGD trajectory of expert `i` initialized at `saocpNormPred α D g S (i - 1)`
and continued through horizon `T` (`proofs.tex:166`). -/
noncomputable def saocpNormExpertPred (α D : ℝ) (g : ℕ) (S : ℕ → ℝ) (i t : ℕ) : ℝ :=
  sfogdExpertPred α (D / Real.sqrt 3) (saocpNormPred α D g S (i - 1)) S i t

theorem saocpNormExpertPred_def (α D : ℝ) (g : ℕ) (S : ℕ → ℝ) (i t : ℕ) :
    saocpNormExpertPred α D g S i t =
      sfogdExpertPred α (D / Real.sqrt 3) (saocpNormPred α D g S (i - 1)) S i t := by rfl

/-- On every round `t` where expert `i` is active, `saocpNormExpertPred` equals the actual
online expert prediction `saocpExpertPredBefore` used inside `saocpNormPred`. -/
theorem saocpNormExpertPred_eq_before {α D : ℝ} {g : ℕ} {S : ℕ → ℝ} {i t : ℕ}
    (hi : i ∈ activeExperts g t) :
    saocpNormExpertPred α D g S i t =
      saocpExpertPredBefore α D (D / Real.sqrt 3) ((1 + 1 / Real.sqrt 3) * D) 1 g S t i := by
  have hm := mem_activeExperts_iff.mp hi
  have hrew : t = i + (t - i) := by omega
  have hact' : i ∈ activeExperts g (i + (t - i)) := hrew ▸ hi
  rw [saocpNormExpertPred_def, sfogdExpertPred_def, saocpNormPred_eq]
  have heq := (saocpExpertPredBefore_eq_sfogdPredRel α D (D / Real.sqrt 3)
    ((1 + 1 / Real.sqrt 3) * D) 1 g S hact').1
  rw [← hrew] at heq; exact heq.symm

/-- **Coverage instantiation for `saocpNormPred` (`thm:cbce_coverage_nonexp_full`)**:
Instantiates `SAOCPCoverage.thm_cbce_coverage_nonexp_saocpProb` on the concrete normalized
SAOCP weights and expert predictions (`η = D / √3`, `lossScale = (1 + 1 / √3) * D`,
`ktShift = 1`), yielding explicit constant `(D + 2 * η) / η = 2 + √3` (`proofs.tex:189`). -/
theorem thm_cbce_coverage_nonexp_saocpNorm {α D : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D)
    {g : ℕ} (hg : 1 ≤ g) {S : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hS : ∀ t ∈ Finset.Icc 1 T, S t ∈ Set.Icc 0 D)
    {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    let p := saocpProb α D (D / Real.sqrt 3) ((1 + 1 / Real.sqrt 3) * D) 1 g S
    let sExp := saocpNormExpertPred α D g S
    expectedCoverageError α S p sExp T ≤
      (2 + Real.sqrt 3) * (T : ℝ) ^ (1 / 2 - β) +
        2 * (T : ℝ) ^ (β - 1) * weightSmoothness α S p sExp T β := by
  set η : ℝ := D / Real.sqrt 3
  set B : ℝ := (1 + 1 / Real.sqrt 3) * D
  have hη : 0 < η := div_pos hD (Real.sqrt_pos.mpr (by norm_num))
  have hsExp_mem : ∀ i t, 1 ≤ i → i ≤ t → t ≤ T + 1 →
      saocpNormExpertPred α D g S i t ∈ Set.Icc (-η) (D + η) := by
    intro i t hi1 hit htT1
    rw [saocpNormExpertPred_def, sfogdExpertPred_def, saocpNormPred_eq]
    refine sfogdPredRel_mem_Icc hα0.le hα1.le hη (fun j hj ↦ hS (i + j) ?_) ?_
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · exact saocpPred_mem_Icc_general hα0.le hα1.le hD.le hη hg hS (i - 1) (by omega)
  have hsExp_step : ∀ i t, 1 ≤ i → i ≤ t → t ≤ T →
      saocpNormExpertPred α D g S i (t + 1) - saocpNormExpertPred α D g S i t =
        if expertGradNorm α S (saocpNormExpertPred α D g S) i t = 0 then 0
        else -η * pinballGrad α (S t) (saocpNormExpertPred α D g S i t) /
          expertGradNorm α S (saocpNormExpertPred α D g S) i t := by
    intro i t _ hit _
    have hgn : expertGradNorm α S (saocpNormExpertPred α D g S) i t =
        Real.sqrt (sfogdGradSqRel α η (saocpNormPred α D g S (i - 1)) S i (t - i + 1)) := by
      rw [expertGradNorm_def, sfogdGradSqRel_eq_sum]
      congr 1
      have hIcc : Finset.Icc i t =
          (Finset.range (t - i + 1)).map ⟨(i + ·), add_right_injective i⟩ := by
        simpa [show i + (t - i + 1) - 1 = t by omega] using
          Icc_eq_map_range i (t - i + 1) (by omega)
      rw [hIcc, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [saocpNormExpertPred_def, sfogdExpertPred_def, η]
    have hsucc := sfogdExpertPred_succ (α := α) (η := η)
      (sInit := saocpNormPred α D g S (i - 1)) (S := S) hit
    rw [saocpNormExpertPred_def, saocpNormExpertPred_def, hsucc, hgn]
    dsimp only
    have hgsq_nn := sfogdGradSqRel_nonneg α η (saocpNormPred α D g S (i - 1)) S i (t - i + 1)
    by_cases h0 : sfogdGradSqRel α η (saocpNormPred α D g S (i - 1)) S i (t - i + 1) = 0
    · rw [ite_eq_left h0, h0, Real.sqrt_zero, ite_eq_left rfl, sub_self]
    · have hsq_ne : Real.sqrt (sfogdGradSqRel α η (saocpNormPred α D g S (i - 1)) S i
          (t - i + 1)) ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne hgsq_nn (Ne.symm h0))).ne'
      rw [ite_eq_right h0, ite_eq_right hsq_ne]; ring
  have hcov := thm_cbce_coverage_nonexp_saocpProb (α := α) (D := D) (η := η) (lossScale := B)
    hα0 hα1 hD.le hη (ktShift := 1) hg hT hsExp_mem hsExp_step hβ
  have hconst : (D + 2 * η) / η = 2 + Real.sqrt 3 := by
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    dsimp [η]; field_simp [hD.ne', hs3]; ring
  rw [hconst] at hcov; exact hcov

end CoverageInstantiation

end

end Papers.arxiv_2302_07869
