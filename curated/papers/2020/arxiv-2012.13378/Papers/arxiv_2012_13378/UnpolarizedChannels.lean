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

public import Papers.arxiv_2012_13378.LinearPolarizationBound
import Papers.arxiv_2012_13378.HauProcess
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refined Bounds on Unpolarized Synthetic Channels and Capacity-Approaching Polar Code Rates

Formalization of the refined double-exponential unpolarized-channel bound uniformly across
$\gamma \in (1/(1+\mu), 1)$ and quantitative $O(2^{-n/\mu})$
convergence of `polarCodeRate` to `symmetricCapacity` from Hashemi et al. (`arXiv:2012.13378v1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_13378.exists_card_unpolarized_doubleExp_le`,
  `Papers.arxiv_2012_13378.exists_polarBhattacharyyaProb_unpolarized_le`,
  `Papers.arxiv_2012_13378.IsBMSChannel.exists_polarBhattacharyyaProb_unpolarized_le`.
- `Papers.arxiv_2012_13378.exists_abs_symmetricCapacity_sub_polarCodeRate_le`,
  `Papers.arxiv_2012_13378.tendsto_polarCodeRate_symmetricCapacity`.

## Source correspondence

In `main.tex`:
- , `\eqref{eq:nummid}`: `exists_card_unpolarized_doubleExp_le`,
  `exists_polarBhattacharyyaProb_unpolarized_le`,
  `IsBMSChannel.exists_polarBhattacharyyaProb_unpolarized_le`.
- , :
  `exists_abs_symmetricCapacity_sub_polarCodeRate_le`, `tendsto_polarCodeRate_symmetricCapacity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13378

open scoped BigOperators Topology
open Filter Finset Set InformationTheory MeasureTheory ProbabilityTheory

universe u

noncomputable section

private abbrev symIcc (x : ℝ) : Set ℝ := Set.Icc x (1 - x)

private def flipBitsEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  ⟨flipBits, flipBits, flipBits_involutive, flipBits_involutive⟩

@[simp]
private lemma flipBitsEquiv_apply {n : ℕ} (b : Fin n → Bool) : flipBitsEquiv n b = flipBits b := rfl

private def prefixBits {n k : ℕ} (hk : k ≤ n) (b : Fin n → Bool) : Fin k → Bool :=
  fun i ↦ b ⟨i, Nat.lt_of_lt_of_le i.isLt hk⟩

private def suffixBits {n k : ℕ} (_hk : k ≤ n) (b : Fin n → Bool) : Fin (n - k) → Bool :=
  fun i ↦ b ⟨k + i, by have := i.isLt; omega⟩

private def splitBitsEquiv {n k : ℕ} (hk : k ≤ n) :
    ((Fin k → Bool) × (Fin (n - k) → Bool)) ≃ (Fin n → Bool) where
  toFun p := appendBits hk p.1 p.2
  invFun b := (prefixBits hk b, suffixBits hk b)
  left_inv := fun ⟨v, u⟩ ↦ by
    ext i
    · dsimp [prefixBits]; rw [appendBits_apply]; simp [i.isLt]
    · dsimp [suffixBits]; rw [appendBits_apply]
      have hnot : ¬(k + (i : ℕ) < k) := by omega
      simp only [hnot, ↓reduceDIte]; exact congrArg u (Fin.ext (by simp))
  right_inv b := by
    funext i; dsimp only [prefixBits, suffixBits]; rw [appendBits_apply]
    split_ifs with h
    · rfl
    · exact congrArg b (Fin.ext (by have := i.isLt; dsimp; omega))

private lemma card_filter_splitBits {n r : ℕ} (hr : r ≤ n)
    (P : (Fin n → Bool) → Prop) {inst₁ : DecidablePred P}
    [inst₂ : ∀ v, DecidablePred fun u : Fin (n - r) → Bool ↦ P (appendBits hr v u)] :
    (@Finset.filter _ P inst₁ Finset.univ).card =
      ∑ v : Fin r → Bool,
        (@Finset.filter _ (fun u : Fin (n - r) → Bool ↦ P (appendBits hr v u))
          (inst₂ v) Finset.univ).card := by
  simp_rw [Finset.card_filter]
  rw [← Equiv.sum_comp (splitBitsEquiv hr), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : P (appendBits hr v u) <;> simp [splitBitsEquiv, h]

private lemma two_mul_two_rpow (e : ℝ) : 2 * (2 : ℝ) ^ e = (2 : ℝ) ^ (1 + e) := by
  rw [Real.rpow_add two_pos, Real.rpow_one]

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s₁ ∪ s₂, f x) ≤ (∑ x ∈ s₁, f x) + (∑ x ∈ s₂, f x) := by
  linarith [Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f),
    Finset.sum_nonneg fun x (_ : x ∈ s₁ ∩ s₂) ↦ hf x]

/-! ### Part 1: Refined Double-Exponential Unpolarized-Channel Bound -/

private lemma card_not_lt_hauProcess_le {n₀ m : ℕ} {μ ε x : ℝ}
    (hμ : 2 ≤ μ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hx0 : 0 ≤ x) (hxn₀ : x ≤ (2 : ℝ) ^ (-((n₀ : ℝ) + 1))) :
    ((Finset.univ.filter fun u : Fin m → Bool ↦
        ¬(hauProcess x u < (2 : ℝ) ^ (-(2 : ℝ) ^ ((m : ℝ) * ε)))).card : ℝ) ≤
      (hauConst * (Real.sqrt 2 / Real.log 2) * (2 : ℝ) ^ (-(n₀ : ℝ) / μ) +
        (2 : ℝ) ^ (-(m : ℝ) * (1 - binEntropyBaseTwo ε))) * (2 : ℝ) ^ m := by
  have hnat := Finset.card_filter_add_card_filter_not
    (fun u : Fin m → Bool ↦ hauProcess x u < (2 : ℝ) ^ (-(2 : ℝ) ^ ((m : ℝ) * ε)))
    (s := Finset.univ)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hnat
  have hsum : ((Finset.univ.filter fun u : Fin m → Bool ↦
      hauProcess x u < (2 : ℝ) ^ (-(2 : ℝ) ^ ((m : ℝ) * ε))).card : ℝ) +
    ((Finset.univ.filter fun u : Fin m → Bool ↦
      ¬(hauProcess x u < (2 : ℝ) ^ (-(2 : ℝ) ^ ((m : ℝ) * ε)))).card : ℝ) = (2 : ℝ) ^ m := by
    exact_mod_cast hnat
  linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp
    (hau_combined_strict_tail_bound hμ hε0 hε1 hx0 hxn₀)]

/-- **Refined double-exponential cardinality bound on unpolarized synthetic channels**:
for any scaling-exponent upper bound $\mu$, there exists $c > 0$ depending only on $\mu$ such that
for every binary-input Markov channel `W : Kernel Bool Y`, $\gamma \in (1 / (1 + \mu), 1)$, and
$n \ge 1$, at most $c\,2^{n(1 - (1 - \gamma)/\mu)}$ bit-paths lie in the double-exponential middle
interval. -/
theorem exists_card_unpolarized_doubleExp_le {μ : ℝ}
    (hμ : IsScalingExponentUpperBound μ) :
    ∃ c > 0, ∀ {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) [IsMarkovKernel W]
      {γ : ℝ}, γ ∈ Set.Ioo (1 / (1 + μ)) 1 → ∀ {n : ℕ}, 1 ≤ n →
        ((Finset.univ.filter fun b : Fin n → Bool ↦
            polarBhattacharyya W b ∈
              Set.Icc ((2 : ℝ) ^ (-(2 : ℝ) ^ ((n : ℝ) * unpolarizedExpFactor μ γ)))
                (1 - (2 : ℝ) ^ (-(2 : ℝ) ^ ((n : ℝ) * unpolarizedExpFactor μ γ)))).card : ℝ) ≤
          c * (2 : ℝ) ^ ((n : ℝ) * (1 - (1 - γ) / μ)) := by
  have hμ2 : 2 < μ := hμ.two_lt; have hμ_pos : 0 < μ := hμ.pos
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_card_unpolarized_linearExp_le hμ (ν := 2) two_pos
  set c_hau : ℝ := hauConst * (Real.sqrt 2 / Real.log 2)
  have hc_hau_nn : 0 ≤ c_hau :=
    mul_nonneg hauConst_pos.le (div_nonneg (Real.sqrt_nonneg 2) (Real.log_pos (by norm_num)).le)
  set c : ℝ := max 2 ((c₁ + 2 * c_hau) * (2 : ℝ) ^ (1 / μ) + 2)
  refine ⟨c, lt_of_lt_of_le two_pos (le_max_left _ _),
    fun {Y} _ W _ {γ} hγ {n} _hn ↦ ?_⟩
  set T_n : ℝ := (2 : ℝ) ^ (-(2 : ℝ) ^ ((n : ℝ) * unpolarizedExpFactor μ γ))
  have hrpow_comb : (2 : ℝ) ^ (-(n : ℝ) * (1 - γ) / μ) * (2 : ℝ) ^ n =
      (2 : ℝ) ^ ((n : ℝ) * (1 - (1 - γ) / μ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add two_pos]; congr 1; ring
  by_cases hsmall_gap : (n : ℝ) * (1 - γ) ≤ 2
  · have hcard : ((Finset.univ.filter fun b : Fin n → Bool ↦
        polarBhattacharyya W b ∈ symIcc T_n).card : ℝ) ≤ 1 * (2 : ℝ) ^ n := by
      rw [one_mul]; exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    have hhalf_le : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * (1 - γ) / μ) := by
      have hdiv : (n : ℝ) * (1 - γ) / μ ≤ 1 := (div_le_one hμ_pos).mpr (by linarith)
      refine (by norm_num : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ)).trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      linarith [show -(n : ℝ) * (1 - γ) / μ = -((n : ℝ) * (1 - γ) / μ) by ring]
    refine (hcard.trans (mul_le_mul_of_nonneg_right
      (by linarith : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (-(n : ℝ) * (1 - γ) / μ)) (by positivity))).trans ?_
    rw [mul_assoc, hrpow_comb]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hsmall_gap
    have hγ_pos : 0 < γ := lt_trans (by positivity) hγ.1
    have hn_ge3 : 3 ≤ n := by
      have : 2 < n := Nat.cast_lt.mp (by nlinarith [hγ.2] : (2 : ℝ) < (n : ℝ)); omega
    set n₁ : ℕ := ⌈γ * (n : ℝ)⌉₊
    have hn₁_le_n2 : n₁ ≤ n - 2 := Nat.ceil_le.mpr
      (by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]; linarith)
    have hn₁_le : n₁ ≤ n := by omega
    set n₀ : ℕ := n - n₁
    have hn₀_le : n₀ ≤ n := Nat.sub_le n n₁
    have hn₀_ge2 : 2 ≤ n₀ := by omega
    have hsub_n : n - n₀ = n₁ := Nat.sub_sub_self hn₁_le
    have hn₀_gt : (n : ℝ) * (1 - γ) - 1 < (n₀ : ℝ) := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ γ * (n : ℝ)),
        show (n₀ : ℝ) = (n : ℝ) - (n₁ : ℝ) from Nat.cast_sub hn₁_le]
    have h2n₀_le : (2 : ℝ) ^ (-(n₀ : ℝ) / μ) ≤
        (2 : ℝ) ^ (1 / μ) * (2 : ℝ) ^ (-(n : ℝ) * (1 - γ) / μ) := by
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hdiv := div_le_div_of_nonneg_right hn₀_gt.le hμ_pos.le
      linarith [show -(n₀ : ℝ) / μ = -((n₀ : ℝ) / μ) by ring,
        show 1 / μ + -(n : ℝ) * (1 - γ) / μ = -(((n : ℝ) * (1 - γ) - 1) / μ) by ring]
    set ε : ℝ := binEntropyInv ((γ * (μ + 1) - 1) / (γ * μ))
    have hε := binEntropyInv_arg_mem_Ioo hμ_pos hγ
    set T₁ : ℝ := (2 : ℝ) ^ (-(2 : ℝ) ^ (((n - n₀ : ℕ) : ℝ) * ε))
    have hT₁_le : T₁ ≤ T_n := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_))
      rw [hsub_n, unpolarizedExpFactor_def, ← mul_assoc, mul_comm (n : ℝ) γ]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hε.1.le
    have h2n₁_ent_le : (2 : ℝ) ^ (-((n - n₀ : ℕ) : ℝ) * (1 - binEntropyBaseTwo ε)) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (1 - γ) / μ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [hsub_n, one_sub_binEntropyBaseTwo_binEntropyInv hμ_pos hγ]
      have h1γ_pos : 0 < (1 - γ) / (γ * μ) := div_pos (sub_pos.mpr hγ.2) (mul_pos hγ_pos hμ_pos)
      have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil (γ * (n : ℝ))) h1γ_pos.le
      have hid : (γ * (n : ℝ)) * ((1 - γ) / (γ * μ)) = (n : ℝ) * (1 - γ) / μ := by
        have := hγ_pos.ne'; have := hμ_pos.ne'; field_simp
      rw [neg_mul, neg_mul, neg_div]; linarith
    let V_small := Finset.univ.filter fun v : Fin n₀ → Bool ↦
      polarBhattacharyya W v ≤ (2 : ℝ) ^ (-((n₀ : ℝ) + 1))
    let V_large := Finset.univ.filter fun v : Fin n₀ → Bool ↦
      1 - (2 : ℝ) ^ (-((n₀ : ℝ) + 2)) ≤ polarBhattacharyya W v
    let V_mid := Finset.univ.filter fun v : Fin n₀ → Bool ↦
      polarBhattacharyya W v ∈ symIcc ((2 : ℝ) ^ (-2 * (n₀ : ℝ)))
    let U_bad : (Fin n₀ → Bool) → Finset (Fin (n - n₀) → Bool) := fun v ↦
      Finset.univ.filter fun u ↦ polarBhattacharyya (polarSyntheticChannel W v) u ∈ symIcc T_n
    have hV_cov : (Finset.univ : Finset (Fin n₀ → Bool)) ⊆ (V_small ∪ V_large) ∪ V_mid := by
      intro v _
      by_cases hs : polarBhattacharyya W v ≤ (2 : ℝ) ^ (-((n₀ : ℝ) + 1))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hs⟩))
      · by_cases hl : 1 - (2 : ℝ) ^ (-((n₀ : ℝ) + 2)) ≤ polarBhattacharyya W v
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hl⟩))
        · have hn₀_2 : (2 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀_ge2
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v,
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (le_of_not_ge hs),
            ?_⟩)
          linarith [lt_of_not_ge hl, Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by linarith : -2 * (n₀ : ℝ) ≤ -((n₀ : ℝ) + 2))]
    set K_tail : ℝ := (c_hau * (2 : ℝ) ^ (1 / μ) + 1) * (2 : ℝ) ^ (-(n : ℝ) * (1 - γ) / μ)
    have htail_bound_of : ∀ {xv : ℝ}, 0 ≤ xv → xv ≤ (2 : ℝ) ^ (-((n₀ : ℝ) + 1)) →
        ((Finset.univ.filter fun u : Fin (n - n₀) → Bool ↦
            ¬(hauProcess xv u < T₁)).card : ℝ) ≤ K_tail * (2 : ℝ) ^ (n - n₀) :=
      fun hxv0 hxv1 ↦ (card_not_lt_hauProcess_le hμ2.le hε.1 hε.2 hxv0 hxv1).trans
        (mul_le_mul_of_nonneg_right
          (by dsimp [K_tail, c_hau]; linarith [mul_le_mul_of_nonneg_left h2n₀_le hc_hau_nn])
          (by positivity))
    have hsmall_u : ∀ v ∈ V_small, ((U_bad v).card : ℝ) ≤ K_tail * (2 : ℝ) ^ (n - n₀) :=
      fun v hv ↦ by
        have hsub_u : U_bad v ⊆ Finset.univ.filter fun u ↦
            ¬(hauProcess (polarBhattacharyya W v) u < T₁) := fun u hu ↦ by
          have hhau := polarBhattacharyya_le_hauProcess (polarSyntheticChannel W v) u
          rw [← polarBhattacharyya_def W v] at hhau
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u,
            not_lt.mpr (hT₁_le.trans ((Finset.mem_filter.mp hu).2.1.trans hhau))⟩
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub_u)).trans
          (htail_bound_of (polarBhattacharyya_nonneg W v) (Finset.mem_filter.mp hv).2)
    have hlarge_u : ∀ v ∈ V_large, ((U_bad v).card : ℝ) ≤ K_tail * (2 : ℝ) ^ (n - n₀) :=
      fun v hv ↦ by
        set xv : ℝ := 2 * (1 - polarBhattacharyya W v)
        have hxv_le : xv ≤ (2 : ℝ) ^ (-((n₀ : ℝ) + 1)) := by
          have h1Z : 1 - polarBhattacharyya W v ≤ (2 : ℝ) ^ (-((n₀ : ℝ) + 2)) := by
            linarith [(Finset.mem_filter.mp hv).2]
          refine (by dsimp [xv]; linarith : xv ≤ 2 * (2 : ℝ) ^ (-((n₀ : ℝ) + 2))).trans_eq ?_
          rw [two_mul_two_rpow]; congr 1; ring
        have hmap_sub : Finset.map (flipBitsEquiv (n - n₀)).toEmbedding (U_bad v) ⊆
            Finset.univ.filter fun u' ↦ ¬(hauProcess xv u' < T₁) := by
          intro u' hu'; rcases Finset.mem_map.mp hu' with ⟨u, hu, rfl⟩
          have hhau := two_mul_one_sub_polarBhattacharyya_le_hauProcess
            (polarSyntheticChannel W v) u
          rw [← polarBhattacharyya_def W v] at hhau
          simp only [Equiv.coe_toEmbedding, flipBitsEquiv_apply]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr
            (by linarith [hT₁_le, (Finset.mem_filter.mp hu).2.2,
              polarBhattacharyya_le_one (polarSyntheticChannel W v) u])⟩
        rw [← Finset.card_map (flipBitsEquiv (n - n₀)).toEmbedding]
        exact (Nat.cast_le.mpr (Finset.card_le_card hmap_sub)).trans
          (htail_bound_of (by dsimp [xv]; linarith [polarBhattacharyya_le_one W v]) hxv_le)
    have hsum_V : ∀ (V : Finset (Fin n₀ → Bool)),
        (∀ v ∈ V, ((U_bad v).card : ℝ) ≤ K_tail * (2 : ℝ) ^ (n - n₀)) →
        (∑ v ∈ V, ((U_bad v).card : ℝ)) ≤
          (c_hau * (2 : ℝ) ^ (1 / μ) + 1) * (2 : ℝ) ^ ((n : ℝ) * (1 - (1 - γ) / μ)) :=
      fun V hV ↦ by
        have hV_card : (V.card : ℝ) ≤ (2 : ℝ) ^ n₀ := by
          exact_mod_cast V.card_le_univ.trans_eq (by simp)
        calc (∑ v ∈ V, ((U_bad v).card : ℝ))
          _ ≤ (V.card : ℝ) * (K_tail * (2 : ℝ) ^ (n - n₀)) :=
              (Finset.sum_le_sum hV).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ (2 : ℝ) ^ n₀ * (K_tail * (2 : ℝ) ^ (n - n₀)) :=
              mul_le_mul_of_nonneg_right hV_card (by positivity)
          _ = K_tail * ((2 : ℝ) ^ n₀ * (2 : ℝ) ^ (n - n₀)) := by ring
          _ = (c_hau * (2 : ℝ) ^ (1 / μ) + 1) * (2 : ℝ) ^ ((n : ℝ) * (1 - (1 - γ) / μ)) := by
              rw [← pow_add, Nat.add_sub_of_le hn₀_le]; dsimp [K_tail]; rw [mul_assoc, hrpow_comb]
    have hmid_tot : (∑ v ∈ V_mid, ((U_bad v).card : ℝ)) ≤
        (c₁ * (2 : ℝ) ^ (1 / μ)) * (2 : ℝ) ^ ((n : ℝ) * (1 - (1 - γ) / μ)) := by
      have hU_triv : ∀ v ∈ V_mid, ((U_bad v).card : ℝ) ≤ (2 : ℝ) ^ (n - n₀) := fun _ _ ↦ by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
      have hsplit_n₀ : (2 : ℝ) ^ ((n₀ : ℝ) * (1 - 1 / μ)) =
          (2 : ℝ) ^ (-(n₀ : ℝ) / μ) * (2 : ℝ) ^ n₀ := by
        rw [← Real.rpow_natCast (2 : ℝ) n₀, ← Real.rpow_add two_pos]; congr 1; ring
      calc (∑ v ∈ V_mid, ((U_bad v).card : ℝ))
        _ ≤ (V_mid.card : ℝ) * (2 : ℝ) ^ (n - n₀) :=
            (Finset.sum_le_sum hU_triv).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (c₁ * (2 : ℝ) ^ ((n₀ : ℝ) * (1 - 1 / μ))) * (2 : ℝ) ^ (n - n₀) :=
            mul_le_mul_of_nonneg_right (hc₁ W n₀) (by positivity)
        _ = c₁ * (2 : ℝ) ^ (-(n₀ : ℝ) / μ) * (2 : ℝ) ^ n := by
            rw [hsplit_n₀, mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le hn₀_le]; ring
        _ ≤ c₁ * ((2 : ℝ) ^ (1 / μ) * (2 : ℝ) ^ (-(n : ℝ) * (1 - γ) / μ)) * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2n₀_le hc₁_pos.le) (by positivity)
        _ = (c₁ * (2 : ℝ) ^ (1 / μ)) * (2 : ℝ) ^ ((n : ℝ) * (1 - (1 - γ) / μ)) := by
            rw [← hrpow_comb]; ring
    rw [card_filter_splitBits hn₀_le, Nat.cast_sum]
    simp_rw [polarBhattacharyya_appendBits]
    have hcov_sum := Finset.sum_le_sum_of_subset_of_nonneg hV_cov fun v _ _ ↦
      Nat.cast_nonneg (α := ℝ) (U_bad v).card
    have hu1 := sum_union_le_of_nonneg (s₁ := V_small ∪ V_large) (s₂ := V_mid)
      fun v ↦ Nat.cast_nonneg (α := ℝ) (U_bad v).card
    have hu2 := sum_union_le_of_nonneg (s₁ := V_small) (s₂ := V_large)
      fun v ↦ Nat.cast_nonneg (α := ℝ) (U_bad v).card
    have htot_bd : (∑ v : Fin n₀ → Bool, ((U_bad v).card : ℝ)) ≤
        ((c₁ + 2 * c_hau) * (2 : ℝ) ^ (1 / μ) + 2) *
          (2 : ℝ) ^ ((n : ℝ) * (1 - (1 - γ) / μ)) := by
      linarith [hsum_V V_small hsmall_u, hsum_V V_large hlarge_u]
    exact htot_bd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Refined double-exponential probability bound on unpolarized synthetic channels**:
for any scaling-exponent upper bound $\mu$, there exists $c > 0$ depending only on $\mu$
(independent of $n$, $W$, $Y$, and $\gamma$) bounding the double-exponential unpolarized
fraction by $c\,2^{-n(1 - \gamma)/\mu}$ across all $\gamma \in (1 / (1 + \mu), 1)$ and $n \ge 1$. -/
theorem exists_polarBhattacharyyaProb_unpolarized_le {μ : ℝ}
    (hμ : IsScalingExponentUpperBound μ) :
    ∃ c > 0, ∀ {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) [IsMarkovKernel W]
      {γ : ℝ}, γ ∈ Set.Ioo (1 / (1 + μ)) 1 → ∀ {n : ℕ}, 1 ≤ n →
        polarBhattacharyyaProb W n
          (Set.Icc ((2 : ℝ) ^ (-(2 : ℝ) ^ ((n : ℝ) * unpolarizedExpFactor μ γ)))
            (1 - (2 : ℝ) ^ (-(2 : ℝ) ^ ((n : ℝ) * unpolarizedExpFactor μ γ)))) ≤
          c * (2 : ℝ) ^ (-(n : ℝ) * (1 - γ) / μ) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_card_unpolarized_doubleExp_le hμ
  refine ⟨c, hc_pos, fun {Y} _ W _ {γ} hγ {n} hn ↦ ?_⟩
  rw [polarBhattacharyyaProb_eq_card_div, div_le_iff₀ (by positivity)]
  refine (hc W hγ hn).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add two_pos]; congr 2; ring

/-- BMS-channel specialization of `exists_polarBhattacharyyaProb_unpolarized_le`. -/
theorem IsBMSChannel.exists_polarBhattacharyyaProb_unpolarized_le {μ : ℝ}
    (hμ : IsScalingExponentUpperBound μ) :
    ∃ c > 0, ∀ {Y : Type u} [MeasurableSpace Y] {W : Kernel Bool Y} [IsMarkovKernel W],
      IsBMSChannel W → ∀ {γ : ℝ}, γ ∈ Set.Ioo (1 / (1 + μ)) 1 → ∀ {n : ℕ}, 1 ≤ n →
        polarBhattacharyyaProb W n
          (Set.Icc ((2 : ℝ) ^ (-(2 : ℝ) ^ ((n : ℝ) * unpolarizedExpFactor μ γ)))
            (1 - (2 : ℝ) ^ (-(2 : ℝ) ^ ((n : ℝ) * unpolarizedExpFactor μ γ)))) ≤
          c * (2 : ℝ) ^ (-(n : ℝ) * (1 - γ) / μ) := by
  obtain ⟨c, hc_pos, hc⟩ :=
    Papers.arxiv_2012_13378.exists_polarBhattacharyyaProb_unpolarized_le hμ
  exact ⟨c, hc_pos, fun {Y} _ {W} _ _ {γ} hγ {n} hn ↦ hc W hγ hn⟩

/-! ### Part 2: Capacity-Approaching Polar Code Rate ($|I(W) - R_n| = O(2^{-n/\mu})$) -/

/-- **Quantitative rate-to-capacity convergence for polar codes**:
for any scaling-exponent upper bound $\mu$ and target error probability $p_e \in (0, 1)$, there
exists $C > 0$ depending only on $(\mu, p_e)$ such that for every binary-input Markov channel
`W : Kernel Bool Y` and depth $n \in \mathbb{N}$, $|I(W) - R(p_e, W, 2^n)| \le C\,2^{-n/\mu}$. -/
theorem exists_abs_symmetricCapacity_sub_polarCodeRate_le {μ : ℝ}
    (hμ : IsScalingExponentUpperBound μ) {p_e : ℝ} (hpe0 : 0 < p_e) (hpe1 : p_e < 1) :
    ∃ C > 0, ∀ {Y : Type u} [MeasurableSpace Y] (W : Kernel Bool Y) [IsMarkovKernel W] (n : ℕ),
      |symmetricCapacity W - polarCodeRate p_e W n| ≤ C * (2 : ℝ) ^ (-(n : ℝ) / μ) := by
  have hμ2 : 2 < μ := hμ.two_lt; have hμ_pos : 0 < μ := hμ.pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_card_unpolarized_linearExp_le hμ (ν := 2) two_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / p_e)
  set C : ℝ := max ((2 : ℝ) ^ ((N₀ : ℝ) / μ)) (c₁ + 4 / Real.log 2)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {Y} _ W _ n ↦ ?_⟩
  by_cases hn : n < N₀
  · have habs_le_one : |symmetricCapacity W - polarCodeRate p_e W n| ≤ 1 := abs_le.mpr
      ⟨by linarith [symmetricCapacity_nonneg W, polarCodeRate_le_one p_e W n],
       by linarith [symmetricCapacity_le_one W, polarCodeRate_nonneg p_e W n]⟩
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ ((N₀ : ℝ) / μ) * (2 : ℝ) ^ (-(n : ℝ) / μ) := by
      rw [← Real.rpow_add two_pos, neg_div, ← sub_eq_add_neg]
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn.le) hμ_pos.le))
    exact (habs_le_one.trans h1_le).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hn
    have hpe_gt : 1 / (2 : ℝ) ^ n < p_e := by
      have h1pe : 1 / p_e < (2 : ℝ) ^ n :=
        hN₀.trans (by exact_mod_cast hn.trans_lt Nat.lt_two_pow_self)
      rw [div_lt_iff₀ (by positivity)]; rwa [div_lt_iff₀ hpe0, mul_comm] at h1pe
    set I := polarInfoSet p_e W n
    set A : ℝ := ∑ b ∈ Finset.univ \ I, symmetricCapacity (polarSyntheticChannel W b)
    set B : ℝ := ∑ b ∈ I, (1 - symmetricCapacity (polarSyntheticChannel W b))
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ symmetricCapacity_nonneg _
    have hB_nn : 0 ≤ B :=
      Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr (symmetricCapacity_le_one _)
    have hdiff_eq : (2 : ℝ) ^ n * (symmetricCapacity W - polarCodeRate p_e W n) = A - B := by
      have hcap := (sum_symmetricCapacity_polarSyntheticChannel W n).symm
      have hsplit := (Finset.sum_sdiff (Finset.subset_univ I)
        (f := fun b ↦ symmetricCapacity (polarSyntheticChannel W b))).symm
      have hrate : (2 : ℝ) ^ n * polarCodeRate p_e W n = ∑ _b ∈ I, (1 : ℝ) := by
        rw [polarCodeRate_def, mul_div_cancel₀ _ (by positivity), Finset.sum_const,
          nsmul_eq_mul, mul_one]
      linarith [Finset.sum_sub_distrib (s := I) (fun _ ↦ (1 : ℝ))
        (fun b ↦ symmetricCapacity (polarSyntheticChannel W b))]
    have h1μ_nn : 0 ≤ 1 - 1 / μ := sub_nonneg.mpr ((div_le_one hμ_pos).mpr (by linarith))
    have hB_le : B ≤ (2 / Real.log 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / μ)) := by
      have hpt : ∀ b ∈ I, 1 - symmetricCapacity (polarSyntheticChannel W b) ≤
          (2 / Real.log 2) * polarBhattacharyya W b := fun b _ ↦ by
        rw [polarBhattacharyya_def]
        exact one_sub_symmetricCapacity_le_two_div_log_two_mul (polarSyntheticChannel W b)
      have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / μ)) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (mul_nonneg (Nat.cast_nonneg n) h1μ_nn)
      calc B ≤ (2 / Real.log 2) * ∑ b ∈ I, polarBhattacharyya W b :=
            (Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ (2 / Real.log 2) * 1 := mul_le_mul_of_nonneg_left
            ((sum_polarBhattacharyya_polarInfoSet_le hpe0.le W n).trans hpe1.le) (by positivity)
        _ ≤ (2 / Real.log 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / μ)) :=
            mul_le_mul_of_nonneg_left h1_le_pow (by positivity)
    have hA_le : A ≤ (c₁ + 2 / Real.log 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / μ)) := by
      let M_mid := Finset.univ.filter fun b : Fin n → Bool ↦
        polarBhattacharyya W b ∈ symIcc ((2 : ℝ) ^ (-2 * (n : ℝ)))
      let M_hi := Finset.univ.filter fun b : Fin n → Bool ↦
        1 - (2 : ℝ) ^ (-2 * (n : ℝ)) < polarBhattacharyya W b
      have hcov_froz : Finset.univ \ I ⊆ M_mid ∪ M_hi := fun b hb ↦ by
        rw [Finset.mem_sdiff, mem_polarInfoSet_iff, not_lt] at hb
        have h1 : (2 : ℝ) ^ (-2 * (n : ℝ)) = (1 / (2 : ℝ) ^ n) / (2 : ℝ) ^ n := by
          rw [one_div, div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_neg two_pos.le,
            ← Real.rpow_add two_pos]; congr 1; ring
        have hlo_2n := (h1.trans_lt (div_lt_div_of_pos_right hpe_gt (by positivity))).le.trans hb.2
        by_cases hhi : polarBhattacharyya W b ≤ 1 - (2 : ℝ) ^ (-2 * (n : ℝ))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlo_2n, hhi⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b,
            lt_of_not_ge hhi⟩)
      have hsum_mid : (∑ b ∈ M_mid, symmetricCapacity (polarSyntheticChannel W b)) ≤
          c₁ * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / μ)) :=
        (Finset.sum_le_sum fun _ _ ↦ symmetricCapacity_le_one _).trans
          ((by simp : (∑ _b ∈ M_mid, (1 : ℝ)) = (M_mid.card : ℝ)).trans_le (hc₁ W n))
      have hsum_hi : (∑ b ∈ M_hi, symmetricCapacity (polarSyntheticChannel W b)) ≤
          (2 / Real.log 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / μ)) := by
        have hpt : ∀ b ∈ M_hi, symmetricCapacity (polarSyntheticChannel W b) ≤
            (2 / Real.log 2) * (2 : ℝ) ^ (-2 * (n : ℝ)) := fun b hb ↦ by
          have hcap := symmetricCapacity_le_two_div_log_two_mul_one_sub (polarSyntheticChannel W b)
          rw [← polarBhattacharyya_def W b] at hcap
          exact hcap.trans (mul_le_mul_of_nonneg_left
            (by linarith [(Finset.mem_filter.mp hb).2]) (by positivity))
        have hcard_hi : (M_hi.card : ℝ) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
        calc (∑ b ∈ M_hi, symmetricCapacity (polarSyntheticChannel W b))
          _ ≤ (M_hi.card : ℝ) * ((2 / Real.log 2) * (2 : ℝ) ^ (-2 * (n : ℝ))) :=
              (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ (2 : ℝ) ^ n * ((2 / Real.log 2) * (2 : ℝ) ^ (-2 * (n : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard_hi (by positivity)
          _ = (2 / Real.log 2) * (2 : ℝ) ^ (-(n : ℝ)) := by
              rw [← Real.rpow_natCast (2 : ℝ) n, mul_left_comm, ← Real.rpow_add two_pos]
              congr 2; ring
          _ ≤ (2 / Real.log 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / μ)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by nlinarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)
      calc A ≤ ∑ b ∈ M_mid ∪ M_hi, symmetricCapacity (polarSyntheticChannel W b) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov_froz fun _ _ _ ↦ symmetricCapacity_nonneg _
        _ ≤ (∑ b ∈ M_mid, symmetricCapacity (polarSyntheticChannel W b)) +
              (∑ b ∈ M_hi, symmetricCapacity (polarSyntheticChannel W b)) :=
            sum_union_le_of_nonneg fun _ ↦ symmetricCapacity_nonneg _
        _ ≤ (c₁ + 2 / Real.log 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / μ)) := by linarith
    have habs_mul : (2 : ℝ) ^ n * |symmetricCapacity W - polarCodeRate p_e W n| ≤
        (2 : ℝ) ^ n * ((c₁ + 4 / Real.log 2) * (2 : ℝ) ^ (-(n : ℝ) / μ)) := by
      have h1 : (2 : ℝ) ^ n * |symmetricCapacity W - polarCodeRate p_e W n| = |A - B| := by
        rw [← abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n), ← abs_mul, hdiff_eq]
      have hsum_nn : 0 ≤ (c₁ + 2 / Real.log 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / μ)) := by
        positivity
      have h2_nn : 0 ≤ (2 / Real.log 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / μ)) := by positivity
      have habs_AB : |A - B| ≤ (c₁ + 4 / Real.log 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / μ)) := by
        rw [abs_le]; constructor
        · linarith [show (c₁ + 4 / Real.log 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / μ)) =
            (c₁ + 2 / Real.log 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / μ)) +
              (2 / Real.log 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / μ)) by ring]
        · linarith [show (c₁ + 4 / Real.log 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / μ)) =
            (c₁ + 2 / Real.log 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / μ)) +
              (2 / Real.log 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / μ)) by ring]
      refine (h1.trans_le habs_AB).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add two_pos]; congr 2; ring
    exact (le_of_mul_le_mul_left habs_mul (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Capacity-approaching polar code rate theorem**:
for any scaling-exponent upper bound $\mu$, binary-input Markov channel `W : Kernel Bool Y`, and
target error probability $p_e \in (0, 1)$, `polarCodeRate p_e W n` converges to
`symmetricCapacity W`. -/
theorem tendsto_polarCodeRate_symmetricCapacity {μ : ℝ}
    (hμ : IsScalingExponentUpperBound μ) {Y : Type u} [MeasurableSpace Y]
    (W : Kernel Bool Y) [IsMarkovKernel W] {p_e : ℝ} (hpe0 : 0 < p_e) (hpe1 : p_e < 1) :
    Filter.Tendsto (fun n : ℕ ↦ polarCodeRate p_e W n)
      Filter.atTop (nhds (symmetricCapacity W)) := by
  obtain ⟨C, _, hC⟩ := exists_abs_symmetricCapacity_sub_polarCodeRate_le hμ hpe0 hpe1
  rw [tendsto_iff_dist_tendsto_zero]
  have hlt1 : (2 : ℝ) ^ (-1 / μ) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (div_neg_of_neg_of_pos (by norm_num) hμ.pos)
  have hzero : Filter.Tendsto (fun n : ℕ ↦ C * ((2 : ℝ) ^ (-1 / μ)) ^ n)
      Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hzero
  rw [Real.dist_eq, abs_sub_comm]
  refine (hC W n).trans_eq ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-1 / μ)) n, ← Real.rpow_mul two_pos.le]; congr 2; ring

end

end Papers.arxiv_2012_13378
