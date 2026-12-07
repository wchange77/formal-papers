module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shobhit Bhatnagar, Biswadip Chakraborty, and P. Vijay Kumar, "On Streaming Codes for
Simultaneously Correcting Burst and Random Erasures", arXiv:2405.06621 (v1),
https://arxiv.org/abs/2405.06621v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2405_06621.SparsityMatrix

/-!
# Sparsity Optimality and Near-Optimal Field Size (`arXiv:2405.06621`)

Formalization of Section IV Theorem 5 of Shobhit Bhatnagar, Biswadip Chakraborty, and
P. Vijay Kumar, *On Streaming Codes for Simultaneously Correcting Burst and Random Erasures*,
`extended_v1.tex` (`arXiv:2405.06621v1`, lines 440–458).

## Main declarations

* `Papers.arxiv_2405_06621.colWeight_constructionOneSystematicMatrix_of_lt`,
  `Papers.arxiv_2405_06621.matrixNnz_constructionOneSystematicMatrix`:
  exact column Hamming weight and total nonzero entry count
  $(b + 1) + 3(n - (b + 1)) - (l_{(n, b)} - 2)$ of the systematic parity-check matrix $H'$
  obtained from Construction I.
* `Papers.arxiv_2405_06621.min_matrixNnz_le_of_inSystematicTwoBurstPCMFamily`:
  lower bound proving no matrix in $\mathcal{H}(n, b)$ over any field has fewer nonzero entries
  than $H'$.
* `Papers.arxiv_2405_06621.ceilDiv_sub_one_le_card_of_matrixNnz_eq`,
  `Papers.arxiv_2405_06621.constructionOne_sparsest_and_near_optimal_field_size`:
  Theorem 5 proving $H'$ is sparsest in $\mathcal{H}(n, b)$ and any finite field $\mathbb{F}_{q^*}$
  admitting a member of $\mathcal{H}(n, b)$ with the same minimum nonzero count satisfies
  $q^* \ge l_{(n, b)} - 1$.

## Source correspondence

* `extended_v1.tex` (`arXiv:2405.06621v1`, lines 440–458):
  * Theorem 5 (lines 443–458): `colWeight_constructionOneSystematicMatrix_of_lt`,
    `matrixNnz_constructionOneSystematicMatrix`,
    `min_matrixNnz_le_of_inSystematicTwoBurstPCMFamily`,
    `ceilDiv_sub_one_le_card_of_matrixNnz_eq`,
    `constructionOne_sparsest_and_near_optimal_field_size`.

## Formalization Notes

* In the proof of Theorem 5 (lines 454–455), the row operation $H(0, :) \mapsto H(0, :) - H(b, :)$
  places $I_{b+1}$ in the first $b + 1$ columns (requiring column/row reversal to enter
  $\mathcal{H}(n, b)$), whereas direct row elimination on the last $b + 1$ columns
  (`constructionOneRowOp`) produces the systematic matrix $H' \in \mathcal{H}(n, b)$ attaining
  the exact same minimum nonzero count $(b + 1) + 3(n - (b + 1)) - (l_{(n, b)} - 2)$.
-/

@[expose] public section

namespace Papers.arxiv_2405_06621

open PaperLib.InformationTheory
open scoped Matrix

/-! ### 1. Exact nonzero entry count of `constructionOneSystematicMatrix` -/

section SparsityOptimality

private lemma card_mod_eq_range (b c₀ : ℕ) (hb : 0 < b) :
    (Finset.filter (fun c ↦ c % b = c₀ % b) (Finset.range c₀)).card = c₀ / b := by
  symm
  rw [← Finset.card_range (c₀ / b)]
  refine Finset.card_bij (fun (q : ℕ) _ ↦ q * b + c₀ % b) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_range] at hq
    simp only [Finset.mem_filter, Finset.mem_range]
    have hmod_lt : c₀ % b < b := Nat.mod_lt c₀ hb
    have hdiv_mod := Nat.div_add_mod c₀ b
    refine ⟨by nlinarith, ?_⟩
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmod_lt]
  · intro q₁ _ q₂ _ h
    exact Nat.mul_right_cancel hb (Nat.add_right_cancel h)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_range] at hc
    refine ⟨c / b, Finset.mem_range.mpr ?_, ?_⟩
    · have h1 := Nat.div_add_mod c b
      have h2 := Nat.div_add_mod c₀ b
      rw [hc.2] at h1
      nlinarith
    · have h1 := Nat.div_add_mod c b
      rw [hc.2, Nat.mul_comm] at h1
      omega

/-- Column Hamming weight of `constructionOneSystematicMatrix b n α` on the first `n - (b + 1)`
columns (`c.1 < n - (b + 1)`): weight `2` when `c.1 % b = (n - (b + 1)) % b`, and weight `3`
otherwise (`extended_v1.tex`, lines 454–455). -/
theorem colWeight_constructionOneSystematicMatrix_of_lt {F : Type*} [Field F] [DecidableEq F]
    {b n : ℕ} (hb : 1 ≤ b) (hbn : b + 1 ≤ n) {α : F} (hα0 : α ≠ 0)
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b - 1)))
    {c : Fin n} (hc : c.1 < n - (b + 1)) :
    colWeight (constructionOneSystematicMatrix b n α) c =
      if c.1 % b = (n - (b + 1)) % b then 2 else 3 := by
  have hb_pos : 0 < b := by omega
  have hd_ne := constructionOne_bottom_diff_ne_zero hb hbn hαinj
  dsimp only at hd_ne
  set H := constructionOneParityCheck b 1 n α
  set c₀ := n - (b + 1)
  set r₀ : Fin (b + 1) := ⟨c₀ % b, lt_of_lt_of_le (Nat.mod_lt c₀ hb_pos) (Nat.le_succ b)⟩
  set rBot : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
  set β₀ : F := H rBot ⟨c₀, by omega⟩
  set β₁ : F := H rBot ⟨c₀ + b, by omega⟩
  set dInv : F := (β₁ - β₀)⁻¹
  set rMod : Fin b → Fin (b + 1) := fun k ↦
    ⟨(c₀ + k.1) % b, lt_of_lt_of_le (Nat.mod_lt _ hb_pos) (Nat.le_succ b)⟩
  set γ : Fin b → F := fun k ↦ H rBot ⟨c₀ + k.1, by have := k.2; omega⟩
  have hdInv_ne : dInv ≠ 0 := inv_ne_zero hd_ne
  have h0_ne_rBot : (0 : Fin (b + 1)) ≠ rBot := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [rBot] at hv; simp only [Fin.val_zero] at hv; omega
  have hrBot_ne0 : rBot.1 ≠ 0 := by dsimp only [rBot]; omega
  have hrBot_not_lt : ¬ rBot.1 < b := by dsimp only [rBot]; omega
  have hHrMod : ∀ k : Fin b, H (rMod k) c = if (c₀ + k.1) % b = c.1 % b then 1 else 0 := by
    intro k
    dsimp only [H]
    exact constructionOneParityCheck_apply_lt b 1 n α (Nat.mod_lt _ hb_pos) c
  have hβ₁_ne : H rBot c ≠ β₁ := by
    have h1_ge : b ≤ c₀ + b := by omega
    have hβ₁_eq : β₁ = α ^ ((c₀ + b) / b - 1) := by
      dsimp only [β₁, H]
      rw [constructionOneParityCheck_apply_ge_ge b 1 n α le_rfl h1_ge]
      simp [rBot, Nat.mod_one]
    dsimp only [H]
    by_cases hcb : c.1 < b
    · rw [constructionOneParityCheck_apply_ge_lt b 1 n α le_rfl hcb, hβ₁_eq]
      exact Ne.symm (pow_ne_zero _ hα0)
    · have hcb_ge : b ≤ c.1 := by omega
      rw [constructionOneParityCheck_apply_ge_ge b 1 n α le_rfl hcb_ge, hβ₁_eq]
      simp only [rBot, Nat.sub_self, Nat.mod_one, ↓reduceIte]
      have hdiv_lt : c.1 / b < (c₀ + b) / b := by
        have hle : c.1 + b ≤ c₀ + b := by omega
        have hd := Nat.div_le_div_right (c := b) hle
        rwa [Nat.add_div_right c.1 hb_pos] at hd
      have hdiv_lt_ceil : (c₀ + b) / b < ceilDiv n b := lt_ceilDiv_of_lt (by omega) hb_pos
      have hpos_c : 1 ≤ c.1 / b := (Nat.le_div_iff_mul_le hb_pos).mpr (by simpa using hcb_ge)
      have hi1 : c.1 / b - 1 ∈ Set.Iio (ceilDiv n b - 1) := by simp only [Set.mem_Iio]; omega
      have hi2 : (c₀ + b) / b - 1 ∈ Set.Iio (ceilDiv n b - 1) := by simp only [Set.mem_Iio]; omega
      exact fun heq ↦ by have := hαinj hi1 hi2 heq; omega
  have hsys_eq : ∀ r : Fin (b + 1),
      constructionOneSystematicMatrix b n α r c =
        if r.1 = 0 then
          (β₁ * dInv) * H r₀ c + (-dInv) * H rBot c +
            ∑ k ∈ Finset.univ.filter (fun k : Fin b ↦ 0 < k.1), (dInv * γ k) * H (rMod k) c
        else if hr : r.1 < b then
          H (rMod ⟨r.1, hr⟩) c
        else
          (-β₀ * dInv) * H r₀ c + dInv * H rBot c -
            ∑ k ∈ Finset.univ.filter (fun k : Fin b ↦ 0 < k.1), (dInv * γ k) * H (rMod k) c :=
    fun r ↦ constructionOneSystematicMatrix_apply_eq hb hbn α r c
  by_cases hmod : c.1 % b = c₀ % b
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]
    have hβ₀_ne : H rBot c ≠ β₀ := by
      have hstep : c.1 + b ≤ c₀ := by
        by_contra hgt
        have hlt : c₀ - c.1 < b := by omega
        have hdvd : b ∣ c₀ - c.1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod
        have h0 : c₀ - c.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
      have hc₀_ge : b ≤ c₀ := by omega
      have hβ₀_eq : β₀ = α ^ (c₀ / b - 1) := by
        dsimp only [β₀, H]
        rw [constructionOneParityCheck_apply_ge_ge b 1 n α le_rfl hc₀_ge]
        simp [rBot, Nat.mod_one]
      dsimp only [H]
      by_cases hcb : c.1 < b
      · rw [constructionOneParityCheck_apply_ge_lt b 1 n α le_rfl hcb, hβ₀_eq]
        exact Ne.symm (pow_ne_zero _ hα0)
      · have hcb_ge : b ≤ c.1 := by omega
        rw [constructionOneParityCheck_apply_ge_ge b 1 n α le_rfl hcb_ge, hβ₀_eq]
        simp only [rBot, Nat.sub_self, Nat.mod_one, ↓reduceIte]
        have hdiv_lt : c.1 / b < c₀ / b := by
          have hd := Nat.div_le_div_right (c := b) hstep
          rwa [Nat.add_div_right c.1 hb_pos] at hd
        have hdiv_lt_ceil : c₀ / b < ceilDiv n b := lt_ceilDiv_of_lt (by omega) hb_pos
        have hpos_c : 1 ≤ c.1 / b := (Nat.le_div_iff_mul_le hb_pos).mpr (by simpa using hcb_ge)
        have hi1 : c.1 / b - 1 ∈ Set.Iio (ceilDiv n b - 1) := by simp only [Set.mem_Iio]; omega
        have hi2 : c₀ / b - 1 ∈ Set.Iio (ceilDiv n b - 1) := by simp only [Set.mem_Iio]; omega
        exact fun heq ↦ by have := hαinj hi1 hi2 heq; omega
    have hsum0 : ∑ k ∈ Finset.univ.filter (fun k : Fin b ↦ 0 < k.1),
        (dInv * γ k) * H (rMod k) c = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [hHrMod k]
      have hne_mod : (c₀ + k.1) % b ≠ c.1 % b := by
        rw [hmod]
        intro heq
        have hz : ((c₀ + k.1 : ℕ) : ZMod b) = (c₀ : ZMod b) :=
          (ZMod.natCast_eq_natCast_iff' _ _ b).mpr heq
        push_cast at hz
        have hzk : (k.1 : ZMod b) = 0 :=
          add_left_cancel (a := (c₀ : ZMod b)) (by simpa using hz)
        have hm := (ZMod.natCast_eq_natCast_iff' k.1 0 b).mp (by simpa using hzk)
        rw [Nat.mod_eq_of_lt k.2, Nat.zero_mod] at hm
        omega
      simp [hne_mod]
    have hHr₀ : H r₀ c = 1 := by
      dsimp only [H]
      rw [constructionOneParityCheck_apply_lt b 1 n α (Nat.mod_lt c₀ hb_pos) c]
      dsimp only [r₀]
      simp [hmod]
    have hsupp : (Finset.univ.filter fun r : Fin (b + 1) ↦
        constructionOneSystematicMatrix b n α r c ≠ 0) = {0, rBot} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hsys_eq]
      by_cases hr0 : r.1 = 0
      · obtain rfl : r = 0 := Fin.ext hr0
        simp only [Fin.val_zero, ↓reduceIte, true_or, iff_true, hHr₀, mul_one, hsum0, add_zero]
        have hval : β₁ * dInv + -dInv * H rBot c = dInv * (β₁ - H rBot c) := by ring
        rw [hval]
        exact mul_ne_zero hdInv_ne (sub_ne_zero.mpr hβ₁_ne.symm)
      · by_cases hrb : r.1 < b
        · have hr_ne0 : r ≠ 0 := fun h ↦ hr0 (congrArg Fin.val h)
          have hr_neb : r ≠ rBot := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp only [rBot] at hv; omega
          simp only [hr0, ↓reduceIte, dite_eq_left hrb, hr_ne0, hr_neb, or_self, iff_false, not_not]
          rw [hHrMod ⟨r.1, hrb⟩]
          have hne_mod : (c₀ + r.1) % b ≠ c.1 % b := by
            rw [hmod]
            intro heq
            have hz : ((c₀ + r.1 : ℕ) : ZMod b) = (c₀ : ZMod b) :=
              (ZMod.natCast_eq_natCast_iff' _ _ b).mpr heq
            push_cast at hz
            have hzr : (r.1 : ZMod b) = 0 :=
              add_left_cancel (a := (c₀ : ZMod b)) (by simpa using hz)
            have hm := (ZMod.natCast_eq_natCast_iff' r.1 0 b).mp (by simpa using hzr)
            rw [Nat.mod_eq_of_lt hrb, Nat.zero_mod] at hm
            omega
          simp [hne_mod]
        · obtain rfl : r = rBot := Fin.ext (by dsimp only [rBot]; have := r.2; omega)
          simp only [hrBot_ne0, hrBot_not_lt, ↓reduceIte, or_true, iff_true, hHr₀, mul_one, hsum0,
            sub_zero]
          have hval : -β₀ * dInv + dInv * H rBot c = dInv * (H rBot c - β₀) := by ring
          rw [hval]
          exact mul_ne_zero hdInv_ne (sub_ne_zero.mpr hβ₀_ne)
    rw [colWeight_def, hsupp, Finset.card_pair h0_ne_rBot]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod]
    let k₀ : Fin b := ⟨(c.1 + b - c₀ % b) % b, Nat.mod_lt _ hb_pos⟩
    have hk₀_mod : (c₀ + k₀.1) % b = c.1 % b := by
      have hc₀_lt_b : c₀ % b < b := Nat.mod_lt c₀ hb_pos
      have h1 : (c₀ + k₀.1) % b = (c₀ % b + (c.1 + b - c₀ % b)) % b := by
        dsimp only [k₀]
        rw [Nat.add_mod c₀, Nat.mod_mod]
        exact Nat.add_mod_mod (c₀ % b) (c.1 + b - c₀ % b) b
      rw [h1, show c₀ % b + (c.1 + b - c₀ % b) = c.1 + b by omega, Nat.add_mod_right]
    have hk₀_pos : 0 < k₀.1 := by
      by_contra h0
      have hk0 : k₀.1 = 0 := by omega
      rw [hk0, Nat.add_zero] at hk₀_mod
      exact hmod hk₀_mod.symm
    have hHr₀ : H r₀ c = 0 := by
      dsimp only [H]
      rw [constructionOneParityCheck_apply_lt b 1 n α (Nat.mod_lt c₀ hb_pos) c]
      dsimp only [r₀]
      simp [Ne.symm hmod]
    have hsum_k₀ : ∑ k ∈ Finset.univ.filter (fun k : Fin b ↦ 0 < k.1),
        (dInv * γ k) * H (rMod k) c = dInv * γ k₀ := by
      rw [Finset.sum_eq_single k₀]
      · rw [hHrMod k₀]; simp [hk₀_mod]
      · intro k _ hkne
        rw [hHrMod k]
        have hne_mod : (c₀ + k.1) % b ≠ c.1 % b := by
          rw [← hk₀_mod]
          intro heq
          have hz : ((c₀ + k.1 : ℕ) : ZMod b) = ((c₀ + k₀.1 : ℕ) : ZMod b) :=
            (ZMod.natCast_eq_natCast_iff' _ _ b).mpr heq
          push_cast at hz
          have hzk : (k.1 : ZMod b) = (k₀.1 : ZMod b) := add_left_cancel hz
          have hm := (ZMod.natCast_eq_natCast_iff' _ _ b).mp hzk
          rw [Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt k₀.2] at hm
          exact hkne (Fin.ext hm)
        simp [hne_mod]
      · intro hnot
        exfalso
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact hnot hk₀_pos
    have hγ_ne : γ k₀ ≠ H rBot c := by
      have hk₀_ge_b : b ≤ c₀ + k₀.1 := by
        by_cases hc₀_b : b ≤ c₀
        · omega
        · have hc₀_lt_b : c₀ < b := by omega
          have hmod_eq : (c₀ + k₀.1) % b = c.1 := by
            rw [hk₀_mod, Nat.mod_eq_of_lt (by omega : c.1 < b)]
          by_contra hlt_b
          have hlt' : c₀ + k₀.1 < b := by omega
          rw [Nat.mod_eq_of_lt hlt'] at hmod_eq
          omega
      have hγ_eq : γ k₀ = α ^ ((c₀ + k₀.1) / b - 1) := by
        dsimp only [γ, H]
        rw [constructionOneParityCheck_apply_ge_ge b 1 n α le_rfl hk₀_ge_b]
        simp [rBot, Nat.mod_one]
      dsimp only [H]
      by_cases hcb : c.1 < b
      · rw [constructionOneParityCheck_apply_ge_lt b 1 n α le_rfl hcb, hγ_eq]
        exact pow_ne_zero _ hα0
      · have hcb_ge : b ≤ c.1 := by omega
        rw [constructionOneParityCheck_apply_ge_ge b 1 n α le_rfl hcb_ge, hγ_eq]
        simp only [rBot, Nat.sub_self, Nat.mod_one, ↓reduceIte]
        have hlt_col : c.1 < c₀ + k₀.1 := by omega
        have hdiv_lt : c.1 / b < (c₀ + k₀.1) / b := by
          have hstep : c.1 + b ≤ c₀ + k₀.1 := by
            by_contra hgt
            have hlt : (c₀ + k₀.1) - c.1 < b := by omega
            have hdvd : b ∣ (c₀ + k₀.1) - c.1 := (Nat.modEq_iff_dvd' hlt_col.le).mp hk₀_mod.symm
            have h0 : (c₀ + k₀.1) - c.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
            omega
          have hd := Nat.div_le_div_right (c := b) hstep
          rwa [Nat.add_div_right c.1 hb_pos] at hd
        have hdiv_lt_ceil : (c₀ + k₀.1) / b < ceilDiv n b :=
          lt_ceilDiv_of_lt (by have := k₀.2; omega) hb_pos
        have hpos_c : 1 ≤ c.1 / b := (Nat.le_div_iff_mul_le hb_pos).mpr (by simpa using hcb_ge)
        have hi1 : c.1 / b - 1 ∈ Set.Iio (ceilDiv n b - 1) := by simp only [Set.mem_Iio]; omega
        have hi2 : (c₀ + k₀.1) / b - 1 ∈ Set.Iio (ceilDiv n b - 1) := by
          simp only [Set.mem_Iio]; omega
        exact fun heq ↦ by have := hαinj hi1 hi2 heq.symm; omega
    let rMid : Fin (b + 1) := ⟨k₀.1, by have := k₀.2; omega⟩
    have hrMid_ne_rBot : rMid ≠ rBot := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [rMid, rBot] at hv; have := k₀.2; omega
    have hrMid_ne_0 : rMid ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [rMid] at hv; simp only [Fin.val_zero] at hv; omega
    have hsupp : (Finset.univ.filter fun r : Fin (b + 1) ↦
        constructionOneSystematicMatrix b n α r c ≠ 0) = {0, rMid, rBot} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hsys_eq]
      by_cases hr0 : r.1 = 0
      · obtain rfl : r = 0 := Fin.ext hr0
        simp only [Fin.val_zero, ↓reduceIte, true_or, iff_true, hHr₀, mul_zero, zero_add, hsum_k₀]
        have hval : -dInv * H rBot c + dInv * γ k₀ = dInv * (γ k₀ - H rBot c) := by ring
        rw [hval]
        exact mul_ne_zero hdInv_ne (sub_ne_zero.mpr hγ_ne)
      · by_cases hrb : r.1 < b
        · have hr_ne0 : r ≠ 0 := fun h ↦ hr0 (congrArg Fin.val h)
          have hr_neb : r ≠ rBot := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp only [rBot] at hv; omega
          simp only [hr0, ↓reduceIte, dite_eq_left hrb, hr_ne0, hr_neb, or_false, false_or]
          rw [hHrMod ⟨r.1, hrb⟩]
          have hiff : ((c₀ + r.1) % b = c.1 % b) ↔ r = rMid := by
            rw [← hk₀_mod]
            constructor
            · intro heq
              have hz : ((c₀ + r.1 : ℕ) : ZMod b) = ((c₀ + k₀.1 : ℕ) : ZMod b) :=
                (ZMod.natCast_eq_natCast_iff' _ _ b).mpr heq
              push_cast at hz
              have hzr : (r.1 : ZMod b) = (k₀.1 : ZMod b) := add_left_cancel hz
              have hm := (ZMod.natCast_eq_natCast_iff' _ _ b).mp hzr
              rw [Nat.mod_eq_of_lt hrb, Nat.mod_eq_of_lt k₀.2] at hm
              exact Fin.ext hm
            · intro heq; rw [heq]
          by_cases h : r = rMid
          · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mpr h) hn]; simp [h]
          · rw [ite_eq_right_iff.mpr fun hp ↦ absurd (hiff.mp hp) h]; simp [h]
        · obtain rfl : r = rBot := Fin.ext (by dsimp only [rBot]; have := r.2; omega)
          simp only [hrBot_ne0, hrBot_not_lt, ↓reduceIte, or_true, iff_true, hHr₀, mul_zero,
            zero_add, hsum_k₀]
          have hval : dInv * H rBot c - dInv * γ k₀ = dInv * (H rBot c - γ k₀) := by ring
          rw [hval]
          exact mul_ne_zero hdInv_ne (sub_ne_zero.mpr hγ_ne.symm)
    rw [colWeight_def, hsupp, Finset.card_insert_of_notMem, Finset.card_pair hrMid_ne_rBot]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hrMid_ne_0, h0_ne_rBot⟩

/-- Exact nonzero entry count of `constructionOneSystematicMatrix b n α`:
`(b + 1) + 3 * (n - (b + 1)) - (ceilDiv n b - 2)` (`extended_v1.tex`, lines 454–455). -/
theorem matrixNnz_constructionOneSystematicMatrix {F : Type*} [Field F] [DecidableEq F]
    {b n : ℕ} (hb : 1 ≤ b) (hbn : b + 1 ≤ n) {α : F} (hα0 : α ≠ 0)
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b - 1))) :
    matrixNnz (constructionOneSystematicMatrix b n α) =
      (b + 1) + 3 * (n - (b + 1)) - (ceilDiv n b - 2) := by
  rw [matrixNnz_def]
  set H' := constructionOneSystematicMatrix b n α
  set c₀ := n - (b + 1)
  have hsplit : ∑ j : Fin n, colWeight H' j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < c₀), colWeight H' j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < c₀), colWeight H' j) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  rw [hsplit]
  have hlast : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < c₀), colWeight H' j = b + 1 := by
    have h1 : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < c₀), colWeight H' j = 1 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      let cj : Fin (b + 1) := ⟨j.1 - c₀, by have := j.2; omega⟩
      have hsupp : (Finset.univ.filter fun r : Fin (b + 1) ↦ H' r j ≠ 0) = {cj} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hj_eq : j = ⟨c₀ + cj.1, by dsimp only [cj]; omega⟩ :=
          Fin.ext (by dsimp only [cj]; omega)
        dsimp only [H']
        rw [hj_eq, constructionOneSystematicMatrix_apply_last hb hbn hαinj r cj]
        simp
      rw [colWeight_def, hsupp, Finset.card_singleton]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    symm
    rw [← Finset.card_fin (b + 1)]
    refine Finset.card_bij (fun (c : Fin (b + 1)) _ ↦ (⟨c₀ + c.1, by have := c.2; omega⟩ : Fin n))
      (fun c _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
      fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    exact ⟨⟨j.1 - c₀, by have := j.2; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  have hfirst : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < c₀), colWeight H' j =
      3 * c₀ - (ceilDiv n b - 2) := by
    have hrewrite :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < c₀), colWeight H' j =
          ∑ c ∈ Finset.range c₀, if c % b = c₀ % b then 2 else 3 := by
      refine Finset.sum_bij (fun (j : Fin n) _ ↦ j.1)
        (fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun c hc ↦ ⟨⟨c, by have := Finset.mem_range.mp hc; omega⟩,
          by simp [Finset.mem_range.mp hc], rfl⟩)
        (fun j hj ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact colWeight_constructionOneSystematicMatrix_of_lt hb hbn hα0 hαinj hj
    rw [hrewrite, ← Finset.sum_filter_add_sum_filter_not (Finset.range c₀) (fun c ↦ c % b = c₀ % b)]
    have hs1 : ∑ c ∈ Finset.filter (fun c ↦ c % b = c₀ % b) (Finset.range c₀),
        (if c % b = c₀ % b then 2 else 3) = 2 * (c₀ / b) := by
      rw [Finset.sum_congr rfl (fun c hc ↦
          ite_eq_left_iff.mpr fun hn ↦ absurd (Finset.mem_filter.mp hc).2 hn),
        Finset.sum_const, card_mod_eq_range b c₀ (by omega), smul_eq_mul, mul_comm]
    have hs2 : ∑ c ∈ Finset.filter (fun c ↦ ¬ c % b = c₀ % b) (Finset.range c₀),
        (if c % b = c₀ % b then 2 else 3) = 3 * (c₀ - c₀ / b) := by
      rw [Finset.sum_congr rfl (fun c hc ↦
          ite_eq_right_iff.mpr fun hp ↦ absurd hp (Finset.mem_filter.mp hc).2),
        Finset.sum_const, smul_eq_mul, mul_comm]
      congr 1
      have hpart := Finset.card_filter_add_card_filter_not
        (fun c ↦ c % b = c₀ % b) (s := Finset.range c₀)
      rw [card_mod_eq_range b c₀ (by omega), Finset.card_range] at hpart
      omega
    have hdiv_eq : c₀ / b = ceilDiv n b - 2 := sub_div_eq_ceilDiv_sub hb hbn
    have hdiv_le : c₀ / b ≤ c₀ := Nat.div_le_self c₀ b
    rw [hs1, hs2, hdiv_eq]
    omega
  rw [hfirst, hlast]
  have hdiv_eq : c₀ / b = ceilDiv n b - 2 := sub_div_eq_ceilDiv_sub hb hbn
  have hdiv_le : c₀ / b ≤ c₀ := Nat.div_le_self c₀ b
  omega

end SparsityOptimality

/-! ### 2. Minimum nonzero entry count and field-size lower bound (Theorem 5) -/

section TheoremFiveLowerBounds

private lemma two_le_colWeight_of_left_systematic {F : Type*} [Field F] [DecidableEq F]
    {b n : ℕ} (hb : 1 ≤ b) (hbn : b + 1 < n) {H : Matrix (Fin (b + 1)) (Fin n) F}
    (hrec : IsTwoBurstRecoverable b 1 H.checkedBy)
    (hI : ∀ r c : Fin (b + 1), H r (Fin.castLE hbn.le c) = if r = c then 1 else 0)
    {j : Fin n} (hj : b + 1 ≤ j.1) :
    2 ≤ colWeight H j := by
  obtain ⟨h0, hb_ne⟩ := left_systematic_top_bot_ne_zero hb hbn hrec hI hj
  let rBot : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
  have h0_ne_rBot : (0 : Fin (b + 1)) ≠ rBot := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [rBot] at hv; simp only [Fin.val_zero] at hv; omega
  have hsub : ({0, rBot} : Finset (Fin (b + 1))) ⊆
      Finset.univ.filter fun r : Fin (b + 1) ↦ H r j ≠ 0 := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hr with rfl | rfl
    · exact h0
    · exact hb_ne
  calc 2 = ({0, rBot} : Finset (Fin (b + 1))).card := (Finset.card_pair h0_ne_rBot).symm
    _ ≤ colWeight H j := Finset.card_le_card hsub

private lemma eq_zero_of_colWeight_eq_two {F : Type*} [Field F] [DecidableEq F]
    {b n : ℕ} (hb : 1 ≤ b) (hbn : b + 1 < n) {H : Matrix (Fin (b + 1)) (Fin n) F}
    (hrec : IsTwoBurstRecoverable b 1 H.checkedBy)
    (hI : ∀ r c : Fin (b + 1), H r (Fin.castLE hbn.le c) = if r = c then 1 else 0)
    {j : Fin n} (hj : b + 1 ≤ j.1) (hw : colWeight H j = 2)
    (r : Fin (b + 1)) (hr0 : r ≠ 0) (hrb : r ≠ ⟨b, Nat.lt_succ_self b⟩) :
    H r j = 0 := by
  obtain ⟨h0j, hbj⟩ := left_systematic_top_bot_ne_zero hb hbn hrec hI hj
  let rBot : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
  have h0_ne_rBot : (0 : Fin (b + 1)) ≠ rBot := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [rBot] at hv; simp only [Fin.val_zero] at hv; omega
  have hsub : ({0, rBot} : Finset (Fin (b + 1))) ⊆
      Finset.univ.filter fun x : Fin (b + 1) ↦ H x j ≠ 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl <;> assumption
  have hsupp_eq : (Finset.univ.filter fun x : Fin (b + 1) ↦ H x j ≠ 0) = {0, rBot} := by
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_pair h0_ne_rBot, colWeight_def] at *
    omega
  by_contra hne
  have hmem : r ∈ ({0, rBot} : Finset (Fin (b + 1))) := by
    rw [← hsupp_eq]; simp [hne]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact hr0 rfl
  · exact hrb rfl

private lemma three_le_colWeight_of_lt_two_mul {F : Type*} [Field F] [DecidableEq F]
    {b n : ℕ} (hb : 1 ≤ b) (hbn : b + 1 < n) {H : Matrix (Fin (b + 1)) (Fin n) F}
    (hrec : IsTwoBurstRecoverable b 1 H.checkedBy)
    (hI : ∀ r c : Fin (b + 1), H r (Fin.castLE hbn.le c) = if r = c then 1 else 0)
    {j : Fin n} (hj_lo : b + 1 ≤ j.1) (hj_hi : j.1 < 2 * b) :
    3 ≤ colWeight H j := by
  by_contra hlt
  have hge2 := two_le_colWeight_of_left_systematic hb hbn hrec hI hj_lo
  have hwt2 : colWeight H j = 2 := by omega
  let rBot : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
  let c0 : Fin n := Fin.castLE hbn.le 0
  let cb : Fin n := Fin.castLE hbn.le rBot
  let E : Set (Fin n) := {c0, cb, j}
  have hpat : IsTwoBurstPattern n b 1 E := by
    refine ⟨b, 0, fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, E] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inr ⟨le_rfl, Nat.lt_succ_self _⟩
    · exact Or.inl ⟨le_rfl, by dsimp only [cb, rBot]; simp only [Fin.val_castLE]; omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
  have hli : LinearIndepOn F H.col E := hrec.linearIndepOn_col hpat
  rw [linearIndepOn_iff'] at hli
  let t : Finset (Fin n) := {c0, cb, j}
  have hts : (t : Set (Fin n)) ⊆ E := by simp [t, E]
  let g : Fin n → F := fun i ↦
    if i = j then 1 else if i = c0 then -H 0 j else if i = cb then -H rBot j else 0
  have hc0_ne_j : c0 ≠ j := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [c0] at hv
    simp only [Fin.val_castLE, Fin.val_zero] at hv; omega
  have hcb_ne_j : cb ≠ j := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [cb, rBot] at hv; simp only [Fin.val_castLE] at hv
    omega
  have hc0_ne_cb : c0 ≠ cb := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [c0, cb, rBot] at hv
    simp only [Fin.val_castLE, Fin.val_zero] at hv; omega
  have hsum : ∑ i ∈ t, g i • H.col i = 0 := by
    rw [Finset.sum_insert (by simp [hc0_ne_cb, hc0_ne_j]),
      Finset.sum_insert (by simp [hcb_ne_j]), Finset.sum_singleton]
    ext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply, g,
      ↓reduceIte, hc0_ne_j, hcb_ne_j]
    have hc0_col : H r c0 = if r = 0 then 1 else 0 := hI r 0
    have hcb_col : H r cb = if r = rBot then 1 else 0 := hI r rBot
    rw [hc0_col, hcb_col]
    have h0b : (0 : Fin (b + 1)) ≠ rBot := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [rBot] at hv; simp only [Fin.val_zero] at hv; omega
    by_cases hr0 : r = 0
    · simp [hr0, h0b]
    · by_cases hrb : r = rBot
      · simp [hrb, Ne.symm h0b, Ne.symm hc0_ne_cb]
      · simp [hr0, hrb, eq_zero_of_colWeight_eq_two hb hbn hrec hI hj_lo hwt2 r hr0 hrb]
  have hgj : g j = 0 := hli t g hts hsum j (by simp [t])
  simp [g] at hgj

private lemma not_both_colWeight_two_of_sub_lt {F : Type*} [Field F] [DecidableEq F]
    {b n : ℕ} (hb : 1 ≤ b) (hbn : b + 1 < n) {H : Matrix (Fin (b + 1)) (Fin n) F}
    (hrec : IsTwoBurstRecoverable b 1 H.checkedBy)
    (hI : ∀ r c : Fin (b + 1), H r (Fin.castLE hbn.le c) = if r = c then 1 else 0)
    {j₁ j₂ : Fin n} (hj₁ : b + 1 ≤ j₁.1) (hlt : j₁.1 < j₂.1) (hdiff : j₂.1 - j₁.1 < b)
    (hw₁ : colWeight H j₁ = 2) (hw₂ : colWeight H j₂ = 2) : False := by
  obtain ⟨_, hb₂⟩ := left_systematic_top_bot_ne_zero hb hbn hrec hI (by omega : b + 1 ≤ j₂.1)
  let rBot : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
  let c0 : Fin n := Fin.castLE hbn.le 0
  let E : Set (Fin n) := {c0, j₁, j₂}
  have hpat : IsTwoBurstPattern n b 1 E := by
    refine ⟨j₁.1, 0, fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, E] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inr ⟨le_rfl, Nat.lt_succ_self _⟩
    · exact Or.inl ⟨le_rfl, by omega⟩
    · exact Or.inl ⟨hlt.le, by omega⟩
  have hli : LinearIndepOn F H.col E := hrec.linearIndepOn_col hpat
  rw [linearIndepOn_iff'] at hli
  let t : Finset (Fin n) := {c0, j₁, j₂}
  have hts : (t : Set (Fin n)) ⊆ E := by simp [t, E]
  let g : Fin n → F := fun i ↦
    if i = j₁ then H rBot j₂
    else if i = j₂ then -H rBot j₁
    else if i = c0 then H 0 j₂ * H rBot j₁ - H 0 j₁ * H rBot j₂
    else 0
  have hc0_ne_j1 : c0 ≠ j₁ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [c0] at hv
    simp only [Fin.val_castLE, Fin.val_zero] at hv; omega
  have hc0_ne_j2 : c0 ≠ j₂ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [c0] at hv
    simp only [Fin.val_castLE, Fin.val_zero] at hv; omega
  have hj1_ne_j2 : j₁ ≠ j₂ := fun h ↦ by have hv := congrArg Fin.val h; omega
  have hsum : ∑ i ∈ t, g i • H.col i = 0 := by
    rw [Finset.sum_insert (by simp [hc0_ne_j1, hc0_ne_j2]),
      Finset.sum_insert (by simp [hj1_ne_j2]), Finset.sum_singleton]
    ext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply, g,
      ↓reduceIte, hc0_ne_j1, hc0_ne_j2, Ne.symm hj1_ne_j2]
    have hc0_col : H r c0 = if r = 0 then 1 else 0 := hI r 0
    rw [hc0_col]
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte, mul_one]; ring
    · by_cases hrb : r = rBot
      · have hrBot_ne0 : rBot ≠ 0 := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only [rBot] at hv
          simp only [Fin.val_zero] at hv; omega
        rw [hrb]
        simp only [hrBot_ne0, ↓reduceIte, mul_zero, zero_add]
        ring
      · simp [hr0, eq_zero_of_colWeight_eq_two hb hbn hrec hI hj₁ hw₁ r hr0 hrb,
          eq_zero_of_colWeight_eq_two hb hbn hrec hI (by omega) hw₂ r hr0 hrb]
  have hgj1 : g j₁ = 0 := hli t g hts hsum j₁ (by simp [t])
  simp only [g, ↓reduceIte] at hgj1
  exact hb₂ hgj1

private lemma sum_colWeight_left_systematic {F : Type*} [Field F] [DecidableEq F]
    {b n : ℕ} (hbn : b + 1 ≤ n) {H : Matrix (Fin (b + 1)) (Fin n) F}
    (hI : ∀ r c : Fin (b + 1), H r (Fin.castLE hbn c) = if r = c then 1 else 0) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < b + 1), colWeight H j = b + 1 := by
  have h1 : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < b + 1), colWeight H j = 1 := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    let cj : Fin (b + 1) := ⟨j.1, hj⟩
    have hsupp : (Finset.univ.filter fun r : Fin (b + 1) ↦ H r j ≠ 0) = {cj} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hj_eq : j = Fin.castLE hbn cj := Fin.ext rfl
      rw [hj_eq, hI r cj]
      simp
    rw [colWeight_def, hsupp, Finset.card_singleton]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  conv_rhs => rw [← @Finset.card_fin (b + 1)]
  refine Finset.card_bij
    (fun (j : Fin n) hj ↦
      (⟨j.1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj⟩ :
        Fin (b + 1)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; exact hv))
    fun c _ ↦ ⟨Fin.castLE hbn c,
      by simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_castLE, true_and]; exact c.2,
      Fin.ext rfl⟩

private lemma card_filter_not_lt_left {b n : ℕ} (hbn : b + 1 ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < b + 1)).card = n - (b + 1) := by
  symm
  rw [← @Finset.card_fin (n - (b + 1))]
  refine Finset.card_bij (fun (k : Fin (n - (b + 1))) _ ↦
      (⟨b + 1 + k.1, by have := k.2; omega⟩ : Fin n))
    (fun _ _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega)
    (fun _ _ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
    fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
  exact ⟨⟨j.1 - (b + 1), by have := j.2; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩

/-- **Minimum nonzero count in `H(n, b)` (Theorem 5 sparsity lower bound, lines 444, 448–455)**:
every systematic parity-check matrix `H'' ∈ InSystematicTwoBurstPCMFamily b n` over any field `F`
has at least `(b + 1) + 3 * (n - (b + 1)) - (ceilDiv n b - 2)` nonzero entries. -/
theorem min_matrixNnz_le_of_inSystematicTwoBurstPCMFamily {F : Type*} [Field F] [DecidableEq F]
    {b n : ℕ} (hb : 1 ≤ b) (hbn : b + 1 < n) {H'' : Matrix (Fin (b + 1)) (Fin n) F}
    (hH : InSystematicTwoBurstPCMFamily b n H'') :
    (b + 1) + 3 * (n - (b + 1)) - (ceilDiv n b - 2) ≤ matrixNnz H'' := by
  set Hrev := revMatrix H''
  have hrev_rec : IsTwoBurstRecoverable b 1 Hrev.checkedBy :=
    isTwoBurstRecoverable_revMatrix hH.2.1
  have hrev_I : ∀ r c : Fin (b + 1), Hrev r (Fin.castLE hbn.le c) = if r = c then 1 else 0 :=
    revMatrix_left_systematic hbn.le hH.2.2
  rw [← matrixNnz_revMatrix H'', matrixNnz_def]
  have hsplit : ∑ j : Fin n, colWeight Hrev j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < b + 1), colWeight Hrev j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < b + 1), colWeight Hrev j) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  rw [hsplit, sum_colWeight_left_systematic hbn.le hrev_I]
  by_cases hn_le : n ≤ 2 * b
  · have hceil2 : ceilDiv n b = 2 := ceilDiv_eq_two (by omega) hn_le
    rw [hceil2, Nat.sub_self, Nat.sub_zero]
    have hall3 : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < b + 1),
        3 ≤ colWeight Hrev j := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact three_le_colWeight_of_lt_two_mul hb hbn hrev_rec hrev_I hj (by have := j.2; omega)
    calc (b + 1) + 3 * (n - (b + 1)) =
        (b + 1) + ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < b + 1), 3 := by
          rw [Finset.sum_const, card_filter_not_lt_left hbn.le, smul_eq_mul, mul_comm]
      _ ≤ (b + 1) + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < b + 1), colWeight Hrev j :=
          Nat.add_le_add_left (Finset.sum_le_sum hall3) _
  · have hn_gt : 2 * b < n := by omega
    let tail := Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < b + 1)
    let firstBlock := tail.filter (fun j : Fin n ↦ j.1 < 2 * b)
    let remTail := tail.filter (fun j : Fin n ↦ ¬ j.1 < 2 * b)
    have htail_split : ∑ j ∈ tail, colWeight Hrev j =
        (∑ j ∈ firstBlock, colWeight Hrev j) + (∑ j ∈ remTail, colWeight Hrev j) :=
      (Finset.sum_filter_add_sum_filter_not tail (fun j : Fin n ↦ j.1 < 2 * b) _).symm
    have hfb_ge : 3 * firstBlock.card ≤ ∑ j ∈ firstBlock, colWeight Hrev j := by
      calc 3 * firstBlock.card = ∑ _j ∈ firstBlock, 3 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ firstBlock, colWeight Hrev j := Finset.sum_le_sum fun j hj ↦ by
            simp only [firstBlock, tail, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
            exact three_le_colWeight_of_lt_two_mul hb hbn hrev_rec hrev_I hj.1 hj.2
    let L := ceilDiv n b
    let blk : ℕ → Finset (Fin n) := fun m ↦
      remTail.filter (fun j : Fin n ↦ m * b ≤ j.1 ∧ j.1 < (m + 1) * b)
    have hblk_disj : Set.PairwiseDisjoint (Finset.Ico 2 L : Set ℕ) blk := by
      intro m₁ _ m₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [blk, Finset.mem_filter] at hj₁ hj₂
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · have : (m₁ + 1) * b ≤ m₂ * b := Nat.mul_le_mul_right b (by omega)
        omega
      · exact hne rfl
      · have : (m₂ + 1) * b ≤ m₁ * b := Nat.mul_le_mul_right b (by omega)
        omega
    have hrem_eq : remTail = (Finset.Ico 2 L).biUnion blk := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_Ico, blk, remTail, tail, Finset.mem_filter,
        Finset.mem_univ, true_and, not_lt]
      constructor
      · intro hj
        refine ⟨j.1 / b, ⟨?_, lt_ceilDiv_of_lt j.2 (by omega)⟩, hj,
          Nat.div_mul_le_self j.1 b, ?_⟩
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hj.2)
        · have h := Nat.lt_div_mul_add (by omega : 0 < b) (a := j.1)
          have hmul : (j.1 / b + 1) * b = j.1 / b * b + b := by ring
          omega
      · rintro ⟨m, _, hj, _, _⟩
        exact hj
    have hblk_bound : ∀ m ∈ Finset.Ico 2 L,
        3 * (blk m).card ≤ ∑ j ∈ blk m, colWeight Hrev j + 1 := by
      intro m hm
      let w2 := (blk m).filter (fun j : Fin n ↦ colWeight Hrev j = 2)
      let w3 := (blk m).filter (fun j : Fin n ↦ ¬ colWeight Hrev j = 2)
      have hw2_le1 : w2.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro j₁ hj₁ j₂ hj₂
        simp only [w2, blk, remTail, tail, Finset.mem_filter, Finset.mem_univ, true_and,
          not_lt] at hj₁ hj₂
        by_contra hne
        have hval_ne : j₁.1 ≠ j₂.1 := fun hv ↦ hne (Fin.ext hv)
        have hj₁_lo : b + 1 ≤ j₁.1 := hj₁.1.1.1
        have hj₂_lo : b + 1 ≤ j₂.1 := hj₂.1.1.1
        have hj₁_rng : m * b ≤ j₁.1 ∧ j₁.1 < (m + 1) * b := hj₁.1.2
        have hj₂_rng : m * b ≤ j₂.1 ∧ j₂.1 < (m + 1) * b := hj₂.1.2
        have hmb : (m + 1) * b = m * b + b := by ring
        rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
        · exact not_both_colWeight_two_of_sub_lt hb hbn hrev_rec hrev_I hj₁_lo hlt
            (by omega) hj₁.2 hj₂.2
        · exact hval_ne heq
        · exact not_both_colWeight_two_of_sub_lt hb hbn hrev_rec hrev_I hj₂_lo hgt
            (by omega) hj₂.2 hj₁.2
      have hsplit_m : ∑ j ∈ blk m, colWeight Hrev j =
          (∑ j ∈ w2, colWeight Hrev j) + (∑ j ∈ w3, colWeight Hrev j) :=
        (Finset.sum_filter_add_sum_filter_not (blk m) (fun j : Fin n ↦ colWeight Hrev j = 2) _).symm
      have hw2_sum : ∑ j ∈ w2, colWeight Hrev j = 2 * w2.card := by
        rw [Finset.sum_congr rfl (fun j hj ↦ (Finset.mem_filter.mp hj).2),
          Finset.sum_const, smul_eq_mul, mul_comm]
      have hw3_sum : 3 * w3.card ≤ ∑ j ∈ w3, colWeight Hrev j := by
        calc 3 * w3.card = ∑ _j ∈ w3, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ j ∈ w3, colWeight Hrev j := Finset.sum_le_sum fun j hj ↦ by
              simp only [w3, blk, remTail, tail, Finset.mem_filter, Finset.mem_univ, true_and,
                not_lt] at hj
              have hge2 := two_le_colWeight_of_left_systematic hb hbn hrev_rec hrev_I hj.1.1.1
              have hne2 := hj.2
              omega
      have hcard_m := Finset.card_filter_add_card_filter_not
        (fun j : Fin n ↦ colWeight Hrev j = 2) (s := blk m)
      change w2.card + w3.card = (blk m).card at hcard_m
      omega
    have hrem_sum : ∑ j ∈ remTail, colWeight Hrev j =
        ∑ m ∈ Finset.Ico 2 L, ∑ j ∈ blk m, colWeight Hrev j := by
      rw [hrem_eq, Finset.sum_biUnion hblk_disj]
    have hrem_card : remTail.card = ∑ m ∈ Finset.Ico 2 L, (blk m).card := by
      rw [hrem_eq, Finset.card_biUnion hblk_disj]
    have hL_ge3 : 3 ≤ L := by
      have hlt := lt_ceilDiv_of_lt hn_gt (by omega : 0 < b)
      have hdiv2 : (2 * b) / b = 2 := Nat.mul_div_left 2 (by omega)
      rw [hdiv2] at hlt
      exact hlt
    have hrem_ge : 3 * remTail.card ≤ (∑ j ∈ remTail, colWeight Hrev j) + (L - 2) := by
      rw [hrem_card, hrem_sum, Finset.mul_sum]
      calc ∑ m ∈ Finset.Ico 2 L, 3 * (blk m).card ≤
          ∑ m ∈ Finset.Ico 2 L, ((∑ j ∈ blk m, colWeight Hrev j) + 1) :=
            Finset.sum_le_sum hblk_bound
        _ = (∑ m ∈ Finset.Ico 2 L, ∑ j ∈ blk m, colWeight Hrev j) + (L - 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    have htail_card_split := Finset.card_filter_add_card_filter_not
      (fun j : Fin n ↦ j.1 < 2 * b) (s := tail)
    change firstBlock.card + remTail.card = tail.card at htail_card_split
    have htail_card : tail.card = n - (b + 1) := card_filter_not_lt_left hbn.le
    rw [htail_split]
    omega

/-- **Near-optimal field size under minimum nonzero count (Theorem 5 second claim,
lines 444–445, 457)**: any finite field `F` admitting a systematic parity-check matrix
`H'' ∈ InSystematicTwoBurstPCMFamily b n` with the minimum nonzero count
`(b + 1) + 3 * (n - (b + 1)) - (ceilDiv n b - 2)` satisfies `ceilDiv n b - 1 ≤ Fintype.card F`. -/
theorem ceilDiv_sub_one_le_card_of_matrixNnz_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b n : ℕ} (hb : 1 ≤ b) (hbn : b + 1 < n) {H'' : Matrix (Fin (b + 1)) (Fin n) F}
    (hH : InSystematicTwoBurstPCMFamily b n H'')
    (hnnz : matrixNnz H'' = (b + 1) + 3 * (n - (b + 1)) - (ceilDiv n b - 2)) :
    ceilDiv n b - 1 ≤ Fintype.card F := by
  by_cases hn_le : n ≤ 3 * b
  · have hceil_le3 : ceilDiv n b ≤ 3 := by
      rw [ceilDiv_def]
      have hlt : (n + b - 1) / b < 4 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      omega
    have hcard2 : 2 ≤ Fintype.card F := Fintype.one_lt_card.nat_succ_le
    omega
  · have hn_gt : 3 * b < n := by omega
    have hceil_ge4 : 4 ≤ ceilDiv n b := by
      have hlt := lt_ceilDiv_of_lt hn_gt (by omega : 0 < b)
      have hdiv3 : (3 * b) / b = 3 := Nat.mul_div_left 3 (by omega)
      rw [hdiv3] at hlt
      exact hlt
    set Hrev := revMatrix H''
    have hrev_rec : IsTwoBurstRecoverable b 1 Hrev.checkedBy :=
      isTwoBurstRecoverable_revMatrix hH.2.1
    have hrev_I : ∀ r c : Fin (b + 1), Hrev r (Fin.castLE hbn.le c) = if r = c then 1 else 0 :=
      revMatrix_left_systematic hbn.le hH.2.2
    have hrev_nnz : matrixNnz Hrev = (b + 1) + 3 * (n - (b + 1)) - (ceilDiv n b - 2) := by
      rw [matrixNnz_revMatrix H'', hnnz]
    rw [matrixNnz_def] at hrev_nnz
    let tail := Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < b + 1)
    have hsplit : ∑ j : Fin n, colWeight Hrev j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < b + 1), colWeight Hrev j) +
          (∑ j ∈ tail, colWeight Hrev j) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    have hfirst := sum_colWeight_left_systematic hbn.le hrev_I
    have htail_card : tail.card = n - (b + 1) := card_filter_not_lt_left hbn.le
    let w2 := tail.filter (fun j : Fin n ↦ colWeight Hrev j = 2)
    let w3 := tail.filter (fun j : Fin n ↦ ¬ colWeight Hrev j = 2)
    have htail_sum_split : ∑ j ∈ tail, colWeight Hrev j =
        (∑ j ∈ w2, colWeight Hrev j) + (∑ j ∈ w3, colWeight Hrev j) :=
      (Finset.sum_filter_add_sum_filter_not tail (fun j : Fin n ↦ colWeight Hrev j = 2) _).symm
    have hw2_sum : ∑ j ∈ w2, colWeight Hrev j = 2 * w2.card := by
      rw [Finset.sum_congr rfl (fun j hj ↦ (Finset.mem_filter.mp hj).2),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hw3_sum : 3 * w3.card ≤ ∑ j ∈ w3, colWeight Hrev j := by
      calc 3 * w3.card = ∑ _j ∈ w3, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ w3, colWeight Hrev j := Finset.sum_le_sum fun j hj ↦ by
            simp only [w3, tail, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
            have hge2 := two_le_colWeight_of_left_systematic hb hbn hrev_rec hrev_I hj.1
            have hne2 := hj.2
            omega
    have hw_card := Finset.card_filter_add_card_filter_not
      (fun j : Fin n ↦ colWeight Hrev j = 2) (s := tail)
    change w2.card + w3.card = tail.card at hw_card
    have hw2_ge : ceilDiv n b - 2 ≤ w2.card := by
      rw [hsplit, hfirst, htail_sum_split, hw2_sum] at hrev_nnz
      omega
    let rBot : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
    have hzero_other : ∀ {j : Fin n}, j ∈ w2 →
        ∀ r : Fin (b + 1), r ≠ 0 → r ≠ rBot → Hrev r j = 0 := by
      intro j hj r hr0 hrb
      simp only [w2, tail, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact eq_zero_of_colWeight_eq_two hb hbn hrev_rec hrev_I hj.1 hj.2 r hr0 hrb
    let ratio : Fin n → F := fun j ↦ Hrev rBot j * (Hrev 0 j)⁻¹
    have hratio_ne : ∀ j ∈ w2, ratio j ≠ 0 := by
      intro j hj
      simp only [w2, tail, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      obtain ⟨h0j, hbj⟩ := left_systematic_top_bot_ne_zero hb hbn hrev_rec hrev_I hj.1
      exact mul_ne_zero hbj (inv_ne_zero h0j)
    have hratio_inj : Set.InjOn ratio w2 := by
      intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      have hj₁' := hj₁
      have hj₂' := hj₂
      simp only [Finset.mem_coe, w2, tail, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] at hj₁' hj₂'
      obtain ⟨h0₁, _⟩ := left_systematic_top_bot_ne_zero hb hbn hrev_rec hrev_I hj₁'.1
      obtain ⟨h0₂, _⟩ := left_systematic_top_bot_ne_zero hb hbn hrev_rec hrev_I hj₂'.1
      have hpat : IsTwoBurstPattern n b 1 {j₁, j₂} := by
        refine ⟨j₁.1, j₂.1, fun x hx ↦ ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact Or.inl ⟨le_rfl, by omega⟩
        · exact Or.inr ⟨le_rfl, Nat.lt_succ_self _⟩
      have hli : LinearIndepOn F Hrev.col {j₁, j₂} := hrev_rec.linearIndepOn_col hpat
      rw [linearIndepOn_iff'] at hli
      let g : Fin n → F := fun i ↦
        if i = j₁ then (Hrev 0 j₁)⁻¹ else if i = j₂ then -(Hrev 0 j₂)⁻¹ else 0
      have hsum : ∑ i ∈ ({j₁, j₂} : Finset (Fin n)), g i • Hrev.col i = 0 := by
        rw [Finset.sum_pair hne]
        ext r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply, g,
          ↓reduceIte, Ne.symm hne]
        by_cases hr0 : r = 0
        · rw [hr0, neg_mul, inv_mul_cancel₀ h0₁, inv_mul_cancel₀ h0₂]; ring
        · by_cases hrb : r = rBot
          · rw [hrb]
            have h1 : (Hrev 0 j₁)⁻¹ * Hrev rBot j₁ = ratio j₁ := mul_comm _ _
            have h2 : -(Hrev 0 j₂)⁻¹ * Hrev rBot j₂ = -ratio j₂ := by dsimp only [ratio]; ring
            rw [h1, h2, heq, add_neg_cancel]
          · rw [hzero_other hj₁ r hr0 hrb, hzero_other hj₂ r hr0 hrb, mul_zero, mul_zero, add_zero]
      have hgj1 : g j₁ = 0 := hli {j₁, j₂} g (by simp) hsum j₁ (by simp)
      simp only [g, ↓reduceIte] at hgj1
      exact inv_ne_zero h0₁ hgj1
    have hcard_le_units : w2.card ≤ Fintype.card Fˣ := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card_of_injOn
        (fun j ↦ if hj : j ∈ w2 then Units.mk0 (ratio j) (hratio_ne j hj) else 1)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          dsimp only at h
          split_ifs at h with h1 h2
          · exact hratio_inj hj₁ hj₂ (congrArg Units.val h)
          · exact absurd (Finset.mem_coe.mp hj₂) h2
          · exact absurd (Finset.mem_coe.mp hj₁) h1
          · exact absurd (Finset.mem_coe.mp hj₁) h1)
    have hunits : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
    omega

/-- **Theorem 5 (`extended_v1.tex`, lines 443–446)**:
1. Performing invertible row operations on Construction I's parity-check matrix `H` yields a
   systematic parity-check matrix `H' ∈ InSystematicTwoBurstPCMFamily b n` with
   `matrixNnz H' = (b + 1) + 3 * (n - (b + 1)) - (ceilDiv n b - 2)`, and no member of
   `InSystematicTwoBurstPCMFamily b n` over any field has fewer nonzero entries than `H'`.
2. Over any finite field `F'` (in particular any `GaloisField p k`), any matrix in
   `InSystematicTwoBurstPCMFamily b n` achieving the minimum nonzero count `matrixNnz H'` satisfies
   `ceilDiv n b - 1 ≤ Fintype.card F'`. -/
theorem constructionOne_sparsest_and_near_optimal_field_size {F : Type*} [Field F] [DecidableEq F]
    {b n : ℕ} (hb : 1 ≤ b) (hbn : b + 1 < n) {α : F} (hα0 : α ≠ 0)
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b - 1))) :
    ∃ P : Matrix (Fin (b + 1)) (Fin (b + 1)) F,
      IsUnit P ∧
      let H' := P * constructionOneParityCheck b 1 n α
      InSystematicTwoBurstPCMFamily b n H' ∧
      matrixNnz H' = (b + 1) + 3 * (n - (b + 1)) - (ceilDiv n b - 2) ∧
      (∀ (F' : Type*) [Field F'] [DecidableEq F'] (H'' : Matrix (Fin (b + 1)) (Fin n) F'),
        InSystematicTwoBurstPCMFamily b n H'' → matrixNnz H' ≤ matrixNnz H'') ∧
      (∀ (F' : Type*) [Field F'] [Fintype F'] [DecidableEq F']
        (Htilde : Matrix (Fin (b + 1)) (Fin n) F'),
        InSystematicTwoBurstPCMFamily b n Htilde →
        matrixNnz Htilde = matrixNnz H' →
        ceilDiv n b - 1 ≤ Fintype.card F') ∧
      (∀ (p k : ℕ) [Fact (Nat.Prime p)] [NeZero k] [DecidableEq (GaloisField p k)]
        (Htilde : Matrix (Fin (b + 1)) (Fin n) (GaloisField p k)),
        InSystematicTwoBurstPCMFamily b n Htilde →
        matrixNnz Htilde = matrixNnz H' →
        ceilDiv n b - 1 ≤ Nat.card (GaloisField p k)) := by
  obtain ⟨P, hunit, hPH, hfam⟩ := constructionOneSystematicMatrix_in_family hb hbn.le hα0 hαinj
  have hnnz := matrixNnz_constructionOneSystematicMatrix hb hbn.le hα0 hαinj
  refine ⟨P, hunit, ?_⟩
  dsimp only
  rw [hPH]
  refine ⟨hfam, hnnz, fun F' _ _ H'' hH'' ↦ ?_,
    fun F' _ _ _ Htilde hHtilde htilde_nnz ↦ ?_,
    fun p k _ _ _ Htilde hHtilde htilde_nnz ↦ ?_⟩
  · rw [hnnz]; exact min_matrixNnz_le_of_inSystematicTwoBurstPCMFamily hb hbn hH''
  · rw [hnnz] at htilde_nnz
    exact ceilDiv_sub_one_le_card_of_matrixNnz_eq hb hbn hHtilde htilde_nnz
  · have : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
    rw [hnnz] at htilde_nnz
    rw [Nat.card_eq_fintype_card]
    exact ceilDiv_sub_one_le_card_of_matrixNnz_eq hb hbn hHtilde htilde_nnz

/-- **Theorem 5 Smallest-Prime-Power Instantiation (lines 362, 443–446)**: over the smallest prime
power `q' = smallestPrimePowGe (ceilDiv n b) ≥ ceilDiv n b`, Construction I row-reduces to a
sparsest member `H' ∈ InSystematicTwoBurstPCMFamily b n`, while every finite field `F'` admitting
an equally sparse member satisfies `ceilDiv n b - 1 ≤ Fintype.card F'`. -/
theorem exists_constructionOne_sparsest_smallestPrimePow {b n : ℕ} (hb : 1 ≤ b) (hbn : b + 1 < n) :
    let q' := smallestPrimePowGe (ceilDiv n b)
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (α : F)
      (P : Matrix (Fin (b + 1)) (Fin (b + 1)) F),
      Fintype.card F = q' ∧
      IsUnit P ∧
      let H' := P * constructionOneParityCheck b 1 n α
      InSystematicTwoBurstPCMFamily b n H' ∧
      matrixNnz H' = (b + 1) + 3 * (n - (b + 1)) - (ceilDiv n b - 2) ∧
      (∀ (F' : Type*) [Field F'] [DecidableEq F'] (H'' : Matrix (Fin (b + 1)) (Fin n) F'),
        InSystematicTwoBurstPCMFamily b n H'' → matrixNnz H' ≤ matrixNnz H'') ∧
      (∀ (F' : Type*) [Field F'] [Fintype F'] [DecidableEq F']
        (Htilde : Matrix (Fin (b + 1)) (Fin n) F'),
        InSystematicTwoBurstPCMFamily b n Htilde →
        matrixNnz Htilde = matrixNnz H' →
        ceilDiv n b - 1 ≤ Fintype.card F') := by
  obtain ⟨_, _, _, F, _, _, _, α, hcard, hα0, hord, -⟩ :=
    exists_constructionOneCode_smallestPrimePow (b₁ := b) (b₂ := 1) (n := n) le_rfl hb
      (one_dvd b) hbn
  have hαinj := injOn_pow_Iio_of_lt_orderOf hord
  obtain ⟨P, hunit, hfam, hnnz, hmin, hq_all, -⟩ :=
    constructionOne_sparsest_and_near_optimal_field_size hb hbn hα0 hαinj
  exact ⟨F, inferInstance, inferInstance, inferInstance, α, P, hcard, hunit, hfam, hnnz,
    hmin, hq_all⟩

end TheoremFiveLowerBounds

end Papers.arxiv_2405_06621
