module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shobhit Bhatnagar, Biswadip Chakraborty, and P. Vijay Kumar, "On Streaming Codes for
Simultaneously Correcting Burst and Random Erasures", arXiv:2405.06621 (v1),
https://arxiv.org/abs/2405.06621v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Coding.StreamingCode.DiagonalEmbedding
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2405_06621.TwoBurstBasic

import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Bertrand
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Sub-Linear Field-Size Two-Burst and Burst-Plus-Random Block Codes (`arXiv:2405.06621`)

Formalization of Section IV Construction I, Theorem 3 (`\label{thm:sub-linear_field_size}` over
the smallest prime power $q' \ge l_{(n, b_1)}$), and Appendix A of Shobhit Bhatnagar, Biswadip
Chakraborty, and P. Vijay Kumar, *On Streaming Codes for Simultaneously Correcting Burst and Random
Erasures*, `extended_v1.tex` (`arXiv:2405.06621v1`, lines
360–410 and 502–520). Predicate definitions (`ceilDiv`, `burstSet`, `cyclicBurstSet`,
`IsTwoBurstRecoverable`, `IsBurstPlusRandomRecoverable`) live in
`Papers.arxiv_2405_06621.TwoBurstBasic`.

## Main declarations

* `Papers.arxiv_2405_06621.constructionOneParityCheck`,
  `Papers.arxiv_2405_06621.constructionOneCode`,
  `Papers.arxiv_2405_06621.constructionOneParityCheck_example`.
* `Papers.arxiv_2405_06621.smallestPrimePowGe`,
  `Papers.arxiv_2405_06621.isPrimePow_smallestPrimePowGe`,
  `Papers.arxiv_2405_06621.le_smallestPrimePowGe`,
  `Papers.arxiv_2405_06621.smallestPrimePowGe_le_of_isPrimePow`,
  `Papers.arxiv_2405_06621.smallestPrimePowGe_le_two_mul`,
  `Papers.arxiv_2405_06621.exists_constructionOneCode_smallestPrimePow`.
* `Papers.arxiv_2405_06621.linearIndepOn_col_constructionOneParityCheck_union`,
  `Papers.arxiv_2405_06621.isTwoBurstRecoverable_constructionOneCode`,
  `Papers.arxiv_2405_06621.isCyclicTwoBurstRecoverable_constructionOneCode`,
  `Papers.arxiv_2405_06621.isOneOrOtherCyclicTwoBurstRecoverable_constructionOneCode`,
  `Papers.arxiv_2405_06621.rank_constructionOneParityCheck`,
  `Papers.arxiv_2405_06621.finrank_constructionOneCode`,
  `Papers.arxiv_2405_06621.isInformationSet_constructionOneCode`,
  `Papers.arxiv_2405_06621.exists_rowReduce_systematic_constructionOneParityCheck`,
  `Papers.arxiv_2405_06621.three_le_hammingMinDist_constructionOneCode`,
  `Papers.arxiv_2405_06621.hammingMinDist_constructionOneCode_of_two_mul_lt`,
  `Papers.arxiv_2405_06621.hammingMinDist_constructionOneCode_of_le_two_mul`.

## Source correspondence

* `extended_v1.tex` (`arXiv:2405.06621v1`):
  * Section IV, Construction I (lines 361–373): `constructionOneParityCheck`,
    `constructionOneCode`, `smallestPrimePowGe`, `exists_constructionOneCode_smallestPrimePow`.
  * Equation `\label{eq:sublin_example}` (lines 375–384):
    `constructionOneParityCheck_example`.
  * Theorem `\label{thm:sub-linear_field_size}` and Appendix A (lines 388–406, 504–520):
    `linearIndepOn_col_constructionOneParityCheck_union`,
    `isTwoBurstRecoverable_constructionOneCode`, `rank_constructionOneParityCheck`,
    `finrank_constructionOneCode`, `isInformationSet_constructionOneCode`,
    `three_le_hammingMinDist_constructionOneCode`,
    `hammingMinDist_constructionOneCode_of_two_mul_lt`,
    `hammingMinDist_constructionOneCode_of_le_two_mul`,
    `exists_constructionOneCode_smallestPrimePow`.
  * Remark 1 (lines 407–410): `isCyclicTwoBurstRecoverable_constructionOneCode`,
    `isOneOrOtherCyclicTwoBurstRecoverable_constructionOneCode`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_06621

open PaperLib.InformationTheory
open scoped Matrix

/-! ### 2. Construction I parity-check matrix and concrete ternary example -/

section ConstructionOne

/-- Parity-check matrix of Construction I over a semiring `F` for parameters `b₁`, `b₂`, `n`, and
element `α : F`. -/
def constructionOneParityCheck {F : Type*} [Semiring F] (b₁ b₂ n : ℕ) (α : F) :
    Matrix (Fin (b₁ + b₂)) (Fin n) F :=
  Matrix.of fun r c ↦
    if r.1 < b₁ then
      if r.1 = c.1 % b₁ then 1 else 0
    else
      if c.1 < b₁ then 0
      else if r.1 - b₁ = (c.1 % b₁) % b₂ then α ^ (c.1 / b₁ - 1) else 0

/-- Explicit unfolding equation for `constructionOneParityCheck`. -/
theorem constructionOneParityCheck_def {F : Type*} [Semiring F] (b₁ b₂ n : ℕ) (α : F) :
    constructionOneParityCheck b₁ b₂ n α =
      Matrix.of fun r c ↦
        if r.1 < b₁ then
          if r.1 = c.1 % b₁ then 1 else 0
        else
          if c.1 < b₁ then 0
          else if r.1 - b₁ = (c.1 % b₁) % b₂ then α ^ (c.1 / b₁ - 1) else 0 := rfl

@[simp, grind =]
theorem constructionOneParityCheck_apply_lt {F : Type*} [Semiring F] (b₁ b₂ n : ℕ) (α : F)
    {r : Fin (b₁ + b₂)} (hr : r.1 < b₁) (c : Fin n) :
    constructionOneParityCheck b₁ b₂ n α r c = if r.1 = c.1 % b₁ then 1 else 0 := by
  simp [constructionOneParityCheck, hr]

@[simp, grind =]
theorem constructionOneParityCheck_apply_ge_lt {F : Type*} [Semiring F] (b₁ b₂ n : ℕ) (α : F)
    {r : Fin (b₁ + b₂)} (hr : b₁ ≤ r.1) {c : Fin n} (hc : c.1 < b₁) :
    constructionOneParityCheck b₁ b₂ n α r c = 0 := by
  simp [constructionOneParityCheck, show ¬ r.1 < b₁ by omega, hc]

@[simp, grind =]
theorem constructionOneParityCheck_apply_ge_ge {F : Type*} [Semiring F] (b₁ b₂ n : ℕ) (α : F)
    {r : Fin (b₁ + b₂)} (hr : b₁ ≤ r.1) {c : Fin n} (hc : b₁ ≤ c.1) :
    constructionOneParityCheck b₁ b₂ n α r c =
      if r.1 - b₁ = (c.1 % b₁) % b₂ then α ^ (c.1 / b₁ - 1) else 0 := by
  simp [constructionOneParityCheck, show ¬ r.1 < b₁ by omega, show ¬ c.1 < b₁ by omega]

/-- The linear block code checked by Construction I's parity-check matrix. -/
def constructionOneCode {F : Type*} [Field F] (b₁ b₂ n : ℕ) (α : F) :
    TauCeti.LinearCode F (Fin n) :=
  (constructionOneParityCheck b₁ b₂ n α).checkedBy

/-- Explicit unfolding equation for `constructionOneCode`. -/
theorem constructionOneCode_def {F : Type*} [Field F] (b₁ b₂ n : ℕ) (α : F) :
    constructionOneCode b₁ b₂ n α = (constructionOneParityCheck b₁ b₂ n α).checkedBy := rfl

/-- Verification of the concrete ternary `[8, 4]` example (`b₁ = 3, b₂ = 1, n = 8, α = 2` over
`ZMod 3`). -/
theorem constructionOneParityCheck_example :
    constructionOneParityCheck 3 1 8 (2 : ZMod 3) =
      Matrix.of
        ![![1, 0, 0, 1, 0, 0, 1, 0],
          ![0, 1, 0, 0, 1, 0, 0, 1],
          ![0, 0, 1, 0, 0, 1, 0, 0],
          ![0, 0, 0, 1, 1, 1, 2, 2]] := by
  ext r c
  fin_cases r <;> fin_cases c <;> decide

end ConstructionOne

/-! ### 3. Two-burst recoverability, cyclic recoverability, rank, and minimum distance -/

section TheoremThree

/-- Any element `α` of a field with `k < orderOf α` is nonzero. -/
theorem ne_zero_of_lt_orderOf {F : Type*} [Field F] {α : F} {k : ℕ}
    (hk : k < orderOf α) : α ≠ 0 := by
  have hpos : 0 < orderOf α := lt_of_le_of_lt (Nat.zero_le k) hk
  intro h0
  rw [h0, orderOf_zero] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- If `m - 2 < orderOf α` in a field `F`, then `j ↦ α ^ j` is injective on `Set.Iio (m - 1)`. -/
theorem injOn_pow_Iio_of_lt_orderOf {F : Type*} [Field F] {α : F} {m : ℕ}
    (hord : m - 2 < orderOf α) : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (m - 1)) := by
  have hα0 : α ≠ 0 := ne_zero_of_lt_orderOf hord
  have hlt_ne : ∀ {a b : ℕ}, a < m - 1 → b < m - 1 → a < b → α ^ a ≠ α ^ b := by
    intro a b ha hb hlt heq
    have hpow : α ^ a * α ^ (b - a) = α ^ a * 1 := by
      rw [← pow_add, show a + (b - a) = b by omega, heq, mul_one]
    have h1 : α ^ (b - a) = 1 := mul_left_cancel₀ (pow_ne_zero a hα0) hpow
    have hdvd : orderOf α ∣ b - a := orderOf_dvd_of_pow_eq_one h1
    have hpos : 0 < b - a := by omega
    have hle : orderOf α ≤ b - a := Nat.le_of_dvd hpos hdvd
    omega
  intro j₁ hj₁ j₂ hj₂ heq
  dsimp only at heq
  simp only [Set.mem_Iio] at hj₁ hj₂
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hlt
  · exact (hlt_ne hj₁ hj₂ hlt heq).elim
  · rfl
  · exact (hlt_ne hj₂ hj₁ hlt heq.symm).elim

/-- Over a finite field `F` with `m ≤ Nat.card F`, there exists `α ≠ 0` with `m - 2 < orderOf α`. -/
theorem exists_lt_orderOf_of_le_natCard {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : m ≤ Nat.card F) : ∃ α : F, α ≠ 0 ∧ m - 2 < orderOf α := by
  classical
  cases nonempty_fintype F
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_g : orderOf g = Fintype.card Fˣ := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (fun x ↦ hg x), Nat.card_eq_fintype_card]
  have hcard_units : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have hord_coe : orderOf (g : F) = Fintype.card F - 1 := by
    have hcoe : orderOf (g : F) = orderOf g :=
      orderOf_injective (Units.coeHom F) Units.val_injective g
    rw [hcoe, hord_g, hcard_units]
  have hcard_pos : 2 ≤ Fintype.card F := by
    rw [← Nat.card_eq_fintype_card]
    exact Finite.one_lt_card.nat_succ_le
  rw [Nat.card_eq_fintype_card] at hm
  refine ⟨(g : F), g.ne_zero, ?_⟩
  rw [hord_coe]
  omega

section ConstructionOneMaster

private lemma constructionOne_col_eq_single_of_lt {F : Type*} [Field F] {b₁ b₂ n : ℕ}
    {α : F} {c : Fin n} (hc : c.1 < b₁) :
    (constructionOneParityCheck b₁ b₂ n α).col c =
      Pi.single (⟨c.1, by omega⟩ : Fin (b₁ + b₂)) (1 : F) := by
  ext r
  rw [Matrix.col_apply, Pi.single_apply]
  by_cases hr : r.1 < b₁
  · rw [constructionOneParityCheck_apply_lt b₁ b₂ n α hr c, Nat.mod_eq_of_lt hc]
    simp only [Fin.ext_iff]
  · have hr_ge : b₁ ≤ r.1 := by omega
    rw [constructionOneParityCheck_apply_ge_lt b₁ b₂ n α hr_ge hc]
    have hne : r ≠ ⟨c.1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    simp [hne]

private lemma constructionOne_col_apply_eq_zero_of_ne {F : Type*} [Field F] {b₁ b₂ n : ℕ}
    {α : F} {c : Fin n} {r : Fin (b₁ + b₂)}
    (h1 : r.1 ≠ c.1 % b₁) (h2 : r.1 ≠ b₁ + (c.1 % b₁) % b₂) :
    (constructionOneParityCheck b₁ b₂ n α).col c r = 0 := by
  rw [Matrix.col_apply]
  by_cases hr : r.1 < b₁
  · rw [constructionOneParityCheck_apply_lt b₁ b₂ n α hr c]
    simp [h1]
  · have hr_ge : b₁ ≤ r.1 := by omega
    by_cases hc : c.1 < b₁
    · exact constructionOneParityCheck_apply_ge_lt b₁ b₂ n α hr_ge hc
    · have hc_ge : b₁ ≤ c.1 := by omega
      rw [constructionOneParityCheck_apply_ge_ge b₁ b₂ n α hr_ge hc_ge]
      have hne : r.1 - b₁ ≠ (c.1 % b₁) % b₂ := by omega
      simp [hne]

private lemma constructionOne_linearIndepOn_pair_same_mod {F : Type*} [Field F] {b₁ b₂ n : ℕ}
    (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) {α : F} (hα0 : α ≠ 0)
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b₁ - 1)))
    {c₁ c₂ : Fin n} (hne : c₁ ≠ c₂) (hmod : c₁.1 % b₁ = c₂.1 % b₁) :
    LinearIndepOn F (constructionOneParityCheck b₁ b₂ n α).col {c₁, c₂} := by
  have hb₁ : 0 < b₁ := lt_of_lt_of_le hb₂ hb₂₁
  let s : ℕ := c₁.1 % b₁
  have hs_lt : s < b₁ := Nat.mod_lt c₁.1 hb₁
  have hs_mod2 : c₂.1 % b₁ = s := hmod.symm
  let r₁ : Fin (b₁ + b₂) := ⟨s, by omega⟩
  let r₂ : Fin (b₁ + b₂) := ⟨b₁ + s % b₂, by have := Nat.mod_lt s hb₂; omega⟩
  have hr₁_lt : r₁.1 < b₁ := hs_lt
  have hr₂_ge : b₁ ≤ r₂.1 := Nat.le_add_right b₁ _
  have hr₁_c1 : constructionOneParityCheck b₁ b₂ n α r₁ c₁ = 1 := by
    rw [constructionOneParityCheck_apply_lt b₁ b₂ n α hr₁_lt c₁]
    simp [r₁, s]
  have hr₁_c2 : constructionOneParityCheck b₁ b₂ n α r₁ c₂ = 1 := by
    rw [constructionOneParityCheck_apply_lt b₁ b₂ n α hr₁_lt c₂]
    simp [r₁, hs_mod2]
  have hdiv_ne : c₁.1 / b₁ ≠ c₂.1 / b₁ := by
    intro hd
    apply hne
    apply Fin.ext
    calc c₁.1 = b₁ * (c₁.1 / b₁) + c₁.1 % b₁ := (Nat.div_add_mod c₁.1 b₁).symm
      _ = b₁ * (c₂.1 / b₁) + c₂.1 % b₁ := by rw [hd, hmod]
      _ = c₂.1 := Nat.div_add_mod c₂.1 b₁
  have hentry_r2_ne :
      constructionOneParityCheck b₁ b₂ n α r₂ c₁ ≠
        constructionOneParityCheck b₁ b₂ n α r₂ c₂ := by
    have hr2_eq1 : r₂.1 - b₁ = (c₁.1 % b₁) % b₂ := by simp [r₂, s]
    have hr2_eq2 : r₂.1 - b₁ = (c₂.1 % b₁) % b₂ := by simp [r₂, hs_mod2]
    by_cases hc₁ : c₁.1 < b₁
    · have hc₂ : b₁ ≤ c₂.1 := by
        by_contra hc₂'
        have hd1 : c₁.1 / b₁ = 0 := Nat.div_eq_of_lt hc₁
        have hd2 : c₂.1 / b₁ = 0 := Nat.div_eq_of_lt (by omega)
        exact hdiv_ne (hd1.trans hd2.symm)
      rw [constructionOneParityCheck_apply_ge_lt b₁ b₂ n α hr₂_ge hc₁,
        constructionOneParityCheck_apply_ge_ge b₁ b₂ n α hr₂_ge hc₂]
      simp only [hr2_eq2, ↓reduceIte]
      exact (pow_ne_zero _ hα0).symm
    · by_cases hc₂ : c₂.1 < b₁
      · have hc₁_ge : b₁ ≤ c₁.1 := by omega
        rw [constructionOneParityCheck_apply_ge_ge b₁ b₂ n α hr₂_ge hc₁_ge,
          constructionOneParityCheck_apply_ge_lt b₁ b₂ n α hr₂_ge hc₂]
        simp only [hr2_eq1, ↓reduceIte]
        exact pow_ne_zero _ hα0
      · have hc₁_ge : b₁ ≤ c₁.1 := by omega
        have hc₂_ge : b₁ ≤ c₂.1 := by omega
        rw [constructionOneParityCheck_apply_ge_ge b₁ b₂ n α hr₂_ge hc₁_ge,
          constructionOneParityCheck_apply_ge_ge b₁ b₂ n α hr₂_ge hc₂_ge]
        simp only [hr2_eq1, hmod, ↓reduceIte]
        have h1_lt : c₁.1 / b₁ - 1 ∈ Set.Iio (ceilDiv n b₁ - 1) := by
          have := lt_ceilDiv_of_lt c₁.2 hb₁
          have hpos : 1 ≤ c₁.1 / b₁ := (Nat.le_div_iff_mul_le hb₁).mpr (by simpa using hc₁_ge)
          simp only [Set.mem_Iio]
          omega
        have h2_lt : c₂.1 / b₁ - 1 ∈ Set.Iio (ceilDiv n b₁ - 1) := by
          have := lt_ceilDiv_of_lt c₂.2 hb₁
          have hpos : 1 ≤ c₂.1 / b₁ := (Nat.le_div_iff_mul_le hb₁).mpr (by simpa using hc₂_ge)
          simp only [Set.mem_Iio]
          omega
        intro heq
        apply hdiv_ne
        have hpos1 : 1 ≤ c₁.1 / b₁ := (Nat.le_div_iff_mul_le hb₁).mpr (by simpa using hc₁_ge)
        have hpos2 : 1 ≤ c₂.1 / b₁ := (Nat.le_div_iff_mul_le hb₁).mpr (by simpa using hc₂_ge)
        have hsub : c₁.1 / b₁ - 1 = c₂.1 / b₁ - 1 := hαinj h1_lt h2_lt heq
        omega
  rw [linearIndepOn_iff']
  intro t g hts hsum k hkt
  classical
  let g' : Fin n → F := fun x ↦ if x ∈ t then g x else 0
  have hsub : t ⊆ ({c₁, c₂} : Finset (Fin n)) := fun x hx ↦ by simpa using hts hx
  have hsum' :
      g' c₁ • (constructionOneParityCheck b₁ b₂ n α).col c₁ +
        g' c₂ • (constructionOneParityCheck b₁ b₂ n α).col c₂ = 0 := by
    calc g' c₁ • (constructionOneParityCheck b₁ b₂ n α).col c₁ +
          g' c₂ • (constructionOneParityCheck b₁ b₂ n α).col c₂
        = ∑ x ∈ ({c₁, c₂} : Finset (Fin n)), g' x • (constructionOneParityCheck b₁ b₂ n α).col x :=
          (Finset.sum_pair
            (f := fun x ↦ g' x • (constructionOneParityCheck b₁ b₂ n α).col x) hne).symm
      _ = ∑ x ∈ t, g' x • (constructionOneParityCheck b₁ b₂ n α).col x :=
          (Finset.sum_subset hsub fun x _ hxt ↦ by simp [g', hxt]).symm
      _ = ∑ x ∈ t, g x • (constructionOneParityCheck b₁ b₂ n α).col x :=
          Finset.sum_congr rfl fun x hx ↦ by simp [g', hx]
      _ = 0 := hsum
  have heq_r1 : g' c₁ + g' c₂ = 0 := by
    have h0 := congrFun hsum' r₁
    simpa [hr₁_c1, hr₁_c2] using h0
  have heq_r2 :
      g' c₁ * (constructionOneParityCheck b₁ b₂ n α r₂ c₁ -
        constructionOneParityCheck b₁ b₂ n α r₂ c₂) = 0 := by
    have h0 := congrFun hsum' r₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply] at h0
    linear_combination h0 - constructionOneParityCheck b₁ b₂ n α r₂ c₂ * heq_r1
  have hc2_eq : g' c₂ = -g' c₁ := eq_neg_of_add_eq_zero_right heq_r1
  have hg1 : g' c₁ = 0 := (mul_eq_zero.mp heq_r2).resolve_right (sub_ne_zero.mpr hentry_r2_ne)
  have hg2 : g' c₂ = 0 := by rw [hc2_eq, hg1, neg_zero]
  have hmem : k = c₁ ∨ k = c₂ := by simpa using hts hkt
  rcases hmem with rfl | rfl
  · simpa [g', hkt] using hg1
  · simpa [g', hkt] using hg2

/-- **Master column linear-independence lemma for Construction I** (Appendix A): if `I` has
pairwise distinct residues modulo `b₁` and `J` has pairwise distinct residues modulo `b₂`, with
`1 ≤ b₂ ≤ b₁`, `b₂ ∣ b₁`, `α ≠ 0`, and `j ↦ α ^ j` injective on `Set.Iio (ceilDiv n b₁ - 1)`, then
the columns of `constructionOneParityCheck b₁ b₂ n α` indexed by `I ∪ J` are linearly
independent. -/
theorem linearIndepOn_col_constructionOneParityCheck_union {F : Type*} [Field F]
    {b₁ b₂ n : ℕ} {α : F} (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) (hdvd : b₂ ∣ b₁)
    (hα0 : α ≠ 0) (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b₁ - 1)))
    {I J : Set (Fin n)} (hI : Set.InjOn (fun c : Fin n ↦ c.1 % b₁) I)
    (hJ : Set.InjOn (fun c : Fin n ↦ c.1 % b₂) J) :
    LinearIndepOn F (constructionOneParityCheck b₁ b₂ n α).col (I ∪ J) := by
  classical
  have hb₁ : 0 < b₁ := lt_of_lt_of_le hb₂ hb₂₁
  rw [linearIndepOn_iff']
  intro t g hts hsum k hkt
  let ts : ℕ → Finset (Fin n) := fun s ↦ t.filter fun u ↦ u.1 % b₁ = s
  let vs : ℕ → Fin (b₁ + b₂) → F :=
    fun s ↦ ∑ u ∈ ts s, g u • (constructionOneParityCheck b₁ b₂ n α).col u
  have hpart : ∑ s ∈ Finset.range b₁, vs s = 0 := by
    rw [← hsum]
    have hdisj : (Finset.range b₁ : Set ℕ).PairwiseDisjoint ts := fun s₁ _ s₂ _ hne ↦
      Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
        hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, ts]
    exact ⟨fun ⟨_, _, hu, _⟩ ↦ hu, fun hu ↦ ⟨u.1 % b₁, Nat.mod_lt u.1 hb₁, hu, rfl⟩⟩
  have hvs_r1 : ∀ (s : ℕ) (hs : s < b₁), vs s ⟨s, by omega⟩ = 0 := by
    intro s hs
    let r₁ : Fin (b₁ + b₂) := ⟨s, by omega⟩
    have h0 : (∑ s' ∈ Finset.range b₁, vs s') r₁ = 0 := by rw [hpart]; rfl
    rw [Finset.sum_apply, Finset.sum_eq_single s] at h0
    · exact h0
    · intro s' _ hs'
      dsimp only [vs]
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hu_mod : u.1 % b₁ = s' := (Finset.mem_filter.mp hu).2
      have hlt : r₁.1 < b₁ := hs
      rw [Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
        constructionOneParityCheck_apply_lt b₁ b₂ n α hlt u]
      have hne : r₁.1 ≠ u.1 % b₁ := by simp [r₁, hu_mod, Ne.symm hs']
      simp [hne]
    · intro hns; exfalso; exact hns (Finset.mem_range.mpr hs)
  have hmod_b2 : ∀ {u₁ u₂ : Fin n}, u₁.1 % b₁ = u₂.1 % b₁ → u₁.1 % b₂ = u₂.1 % b₂ := by
    intro u₁ u₂ heq
    rw [← Nat.mod_mod_of_dvd u₁.1 hdvd, heq, Nat.mod_mod_of_dvd u₂.1 hdvd]
  have hts_no_J : ∀ (s : ℕ) (hs : s < b₁), (∀ u ∈ ts s, u ∉ J) →
      (∀ u ∈ ts s, g u = 0) ∧ vs s = 0 := by
    intro s hs hnoJ
    have hsub_I : ∀ u ∈ ts s, u ∈ I := fun u hu ↦
      (hts (Finset.mem_filter.mp hu).1).resolve_right (hnoJ u hu)
    have hle1 : (ts s).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
      exact hI (hsub_I u₁ hu₁) (hsub_I u₂ hu₂)
        ((Finset.mem_filter.mp hu₁).2.trans (Finset.mem_filter.mp hu₂).2.symm)
    have hgu : ∀ u ∈ ts s, g u = 0 := fun u hu ↦ by
      have hts_eq : ts s = {u} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun x hx ↦ Finset.card_le_one.mp hle1 x hx u hu⟩
      have hr1 := hvs_r1 s hs
      dsimp only [vs] at hr1
      have hlt : (⟨s, by omega⟩ : Fin (b₁ + b₂)).1 < b₁ := hs
      rw [hts_eq, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
        constructionOneParityCheck_apply_lt b₁ b₂ n α hlt u] at hr1
      have hu_mod : u.1 % b₁ = s := (Finset.mem_filter.mp hu).2
      simpa [hu_mod] using hr1
    refine ⟨hgu, ?_⟩
    simp only [vs]
    exact Finset.sum_eq_zero fun u hu ↦ by rw [hgu u hu, zero_smul]
  have hts_all_zero : ∀ (s : ℕ) (hs : s < b₁), ∀ u ∈ ts s, g u = 0 := by
    intro s hs
    by_cases hexJ : ∃ u₂ ∈ ts s, u₂ ∈ J
    · obtain ⟨u₂, hu₂_ts, hu₂_J⟩ := hexJ
      have hu₂_mod : u₂.1 % b₁ = s := (Finset.mem_filter.mp hu₂_ts).2
      let r₂ : Fin (b₁ + b₂) := ⟨b₁ + s % b₂, by have := Nat.mod_lt s hb₂; omega⟩
      have hvs_r2 : vs s r₂ = 0 := by
        have h0 : (∑ s' ∈ Finset.range b₁, vs s') r₂ = 0 := by rw [hpart]; rfl
        rw [Finset.sum_apply, Finset.sum_eq_single s] at h0
        · exact h0
        · intro s' hs'_range hs'
          have hs'_lt : s' < b₁ := Finset.mem_range.mp hs'_range
          by_cases hmod_s : s' % b₂ = s % b₂
          · have hnoJ' : ∀ u ∈ ts s', u ∉ J := fun u hu huJ ↦ by
              have hu_mod : u.1 % b₁ = s' := (Finset.mem_filter.mp hu).2
              have hmod2 : u.1 % b₂ = u₂.1 % b₂ := by
                rw [← Nat.mod_mod_of_dvd u.1 hdvd, ← Nat.mod_mod_of_dvd u₂.1 hdvd,
                  hu_mod, hu₂_mod, hmod_s]
              have heq := hJ huJ hu₂_J hmod2
              exact hs' (hu_mod.symm.trans (heq ▸ hu₂_mod))
            rw [(hts_no_J s' hs'_lt hnoJ').2, Pi.zero_apply]
          · dsimp only [vs]
            rw [Finset.sum_apply]
            refine Finset.sum_eq_zero fun u hu ↦ ?_
            have hu_mod : u.1 % b₁ = s' := (Finset.mem_filter.mp hu).2
            have hne2 : r₂.1 ≠ b₁ + (u.1 % b₁) % b₂ := by simp [r₂, hu_mod, Ne.symm hmod_s]
            have hne1 : r₂.1 ≠ u.1 % b₁ := by
              have := Nat.mod_lt u.1 hb₁
              dsimp only [r₂]
              omega
            rw [Pi.smul_apply, smul_eq_mul,
              constructionOne_col_apply_eq_zero_of_ne hne1 hne2, mul_zero]
        · intro hns; exfalso; exact hns (Finset.mem_range.mpr hs)
      by_cases hsubJ : ∀ u ∈ ts s, u = u₂
      · intro u hu
        rw [hsubJ u hu]
        have hts_eq : ts s = {u₂} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hu₂_ts, hsubJ⟩
        have hr1 := hvs_r1 s hs
        dsimp only [vs] at hr1
        have hlt : (⟨s, by omega⟩ : Fin (b₁ + b₂)).1 < b₁ := hs
        rw [hts_eq, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
          constructionOneParityCheck_apply_lt b₁ b₂ n α hlt u₂] at hr1
        simpa [hu₂_mod] using hr1
      · push Not at hsubJ
        obtain ⟨u₁, hu₁_ts, hu₁_ne⟩ := hsubJ
        have hu₁_mod : u₁.1 % b₁ = s := (Finset.mem_filter.mp hu₁_ts).2
        have hu₁_notJ : u₁ ∉ J := fun h1J ↦ hu₁_ne <|
          hJ h1J hu₂_J (hmod_b2 (hu₁_mod.trans hu₂_mod.symm))
        have hu₁_I : u₁ ∈ I := (hts (Finset.mem_filter.mp hu₁_ts).1).resolve_right hu₁_notJ
        have hts_eq : ts s = {u₁, u₂} := by
          ext u
          refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
          · have hu_mod : u.1 % b₁ = s := (Finset.mem_filter.mp hu).2
            rcases hts (Finset.mem_filter.mp hu).1 with huI | huJ
            · rw [hI huI hu₁_I (hu_mod.trans hu₁_mod.symm)]
              exact Finset.mem_insert_self u₁ {u₂}
            · rw [hJ huJ hu₂_J (hmod_b2 (hu_mod.trans hu₂_mod.symm))]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
          · rcases Finset.mem_insert.mp hu with rfl | hu2
            · exact hu₁_ts
            · rw [Finset.mem_singleton.mp hu2]; exact hu₂_ts
        have hpair :
            g u₁ • (constructionOneParityCheck b₁ b₂ n α).col u₁ +
              g u₂ • (constructionOneParityCheck b₁ b₂ n α).col u₂ = 0 := by
          ext r
          by_cases hr1 : r.1 = s
          · have hr_eq : r = ⟨s, by omega⟩ := Fin.ext hr1
            have hr1' := hvs_r1 s hs
            simp only [vs, hts_eq, Finset.sum_pair hu₁_ne] at hr1'
            simpa [hr_eq] using hr1'
          · by_cases hr2 : r.1 = b₁ + s % b₂
            · have hr_eq : r = r₂ := Fin.ext hr2
              have hr2' := hvs_r2
              simp only [vs, hts_eq, Finset.sum_pair hu₁_ne] at hr2'
              simpa [hr_eq] using hr2'
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              rw [constructionOne_col_apply_eq_zero_of_ne
                  (by rw [hu₁_mod]; exact hr1) (by rw [hu₁_mod]; exact hr2),
                constructionOne_col_apply_eq_zero_of_ne
                  (by rw [hu₂_mod]; exact hr1) (by rw [hu₂_mod]; exact hr2),
                mul_zero, mul_zero, add_zero]
        have hli := constructionOne_linearIndepOn_pair_same_mod hb₂ hb₂₁ hα0 hαinj
          hu₁_ne (hu₁_mod.trans hu₂_mod.symm)
        rw [linearIndepOn_iff'] at hli
        have h0 : ∀ u ∈ ({u₁, u₂} : Finset (Fin n)), g u = 0 := fun u hu ↦
          hli {u₁, u₂} g (by simp) (by rwa [Finset.sum_pair hu₁_ne]) u hu
        intro u hu
        rw [hts_eq] at hu
        exact h0 u hu
    · push Not at hexJ
      exact (hts_no_J s hs hexJ).1
  exact hts_all_zero (k.1 % b₁) (Nat.mod_lt k.1 hb₁) k (Finset.mem_filter.mpr ⟨hkt, rfl⟩)

end ConstructionOneMaster

/-- **Construction I two-burst recoverability**: under `1 ≤ b₂ ≤ b₁`, `b₂ ∣ b₁`, `α ≠ 0`, and
injectivity of `j ↦ α ^ j` on `Set.Iio (ceilDiv n b₁ - 1)`, `constructionOneCode b₁ b₂ n α` is a
`(b₁, b₂)`-code. -/
theorem isTwoBurstRecoverable_constructionOneCode {F : Type*} [Field F] {b₁ b₂ n : ℕ}
    {α : F} (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) (hdvd : b₂ ∣ b₁) (hα0 : α ≠ 0)
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b₁ - 1))) :
    IsTwoBurstRecoverable b₁ b₂ (constructionOneCode b₁ b₂ n α) := by
  rintro E ⟨i₁, i₂, hsub⟩
  rw [constructionOneCode_def, isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col]
  exact (linearIndepOn_col_constructionOneParityCheck_union hb₂ hb₂₁ hdvd hα0 hαinj
    (injOn_mod_burstSet (n := n) (i₀ := i₁) (b := b₁))
    (injOn_mod_burstSet (n := n) (i₀ := i₂) (b := b₂))).mono hsub

/-- **Construction I cyclic two-burst recoverability**: when additionally `b₁ ∣ n`,
`constructionOneCode b₁ b₂ n α` recovers from every cyclic `(b₁, b₂)` two-burst pattern. -/
theorem isCyclicTwoBurstRecoverable_constructionOneCode {F : Type*} [Field F] {b₁ b₂ n : ℕ}
    {α : F} (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) (hdvd : b₂ ∣ b₁) (hb₁n : b₁ ∣ n)
    (hα0 : α ≠ 0) (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b₁ - 1))) :
    IsCyclicTwoBurstRecoverable b₁ b₂ (constructionOneCode b₁ b₂ n α) := by
  rintro E ⟨i₁, i₂, hsub⟩
  rw [constructionOneCode_def, isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col]
  exact (linearIndepOn_col_constructionOneParityCheck_union hb₂ hb₂₁ hdvd hα0 hαinj
    (injOn_mod_cyclicBurstSet hb₁n)
    (injOn_mod_cyclicBurstSet (dvd_trans hdvd hb₁n))).mono hsub

/-- **Construction I one-or-other cyclic two-burst recoverability** (Section IV Remark 1,
lines 407–410): when `b₁ ∣ n`, `constructionOneCode b₁ b₂ n α` recovers whenever either burst
wraps around modulo `n`. -/
theorem isOneOrOtherCyclicTwoBurstRecoverable_constructionOneCode {F : Type*} [Field F]
    {b₁ b₂ n : ℕ} {α : F} (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) (hdvd : b₂ ∣ b₁) (hb₁n : b₁ ∣ n)
    (hα0 : α ≠ 0) (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b₁ - 1))) :
    IsOneOrOtherCyclicTwoBurstRecoverable b₁ b₂ (constructionOneCode b₁ b₂ n α) :=
  (isCyclicTwoBurstRecoverable_constructionOneCode hb₂ hb₂₁ hdvd hb₁n hα0
    hαinj).to_isOneOrOtherCyclicTwoBurstRecoverable

/-- The first `b₁ + b₂` columns of `constructionOneParityCheck b₁ b₂ n α` are linearly
independent. -/
theorem linearIndepOn_col_constructionOneParityCheck_first {F : Type*} [Field F] {b₁ b₂ n : ℕ}
    {α : F} (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) (hdvd : b₂ ∣ b₁) (hα0 : α ≠ 0)
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b₁ - 1))) :
    LinearIndepOn F (constructionOneParityCheck b₁ b₂ n α).col {i : Fin n | i.1 < b₁ + b₂} := by
  have hrec := isTwoBurstRecoverable_constructionOneCode hb₂ hb₂₁ hdvd hα0 hαinj
  refine hrec.linearIndepOn_col ⟨0, b₁, fun i hi ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hi
  by_cases hi1 : i.1 < b₁
  · exact Or.inl ⟨Nat.zero_le _, by simpa using hi1⟩
  · exact Or.inr ⟨by omega, hi⟩

/-- When `b₁ + b₂ ≤ n`, the last `b₁ + b₂` columns of `constructionOneParityCheck b₁ b₂ n α` are
linearly independent. -/
theorem linearIndepOn_col_constructionOneParityCheck_last {F : Type*} [Field F] {b₁ b₂ n : ℕ}
    {α : F} (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) (hdvd : b₂ ∣ b₁) (hα0 : α ≠ 0)
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b₁ - 1))) :
    LinearIndepOn F (constructionOneParityCheck b₁ b₂ n α).col
      {i : Fin n | n - (b₁ + b₂) ≤ i.1} := by
  have hrec := isTwoBurstRecoverable_constructionOneCode hb₂ hb₂₁ hdvd hα0 hαinj
  refine hrec.linearIndepOn_col ⟨n - (b₁ + b₂), n - b₂, fun i hi ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hi
  by_cases hi1 : i.1 < n - b₂
  · exact Or.inl ⟨hi, by omega⟩
  · exact Or.inr ⟨by omega, by have := i.2; omega⟩

/-- When `b₁ + b₂ ≤ n`, `constructionOneParityCheck b₁ b₂ n α` has full row rank `b₁ + b₂`. -/
theorem rank_constructionOneParityCheck {F : Type*} [Field F] {b₁ b₂ n : ℕ} {α : F}
    (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) (hdvd : b₂ ∣ b₁) (hn : b₁ + b₂ ≤ n)
    (hα0 : α ≠ 0) (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b₁ - 1))) :
    (constructionOneParityCheck b₁ b₂ n α).rank = b₁ + b₂ := by
  have hle : (constructionOneParityCheck b₁ b₂ n α).rank ≤ b₁ + b₂ := by
    simpa using (constructionOneParityCheck b₁ b₂ n α).rank_le_height
  have hli := linearIndepOn_col_constructionOneParityCheck_first hb₂ hb₂₁ hdvd hα0 hαinj
  let f : Fin (b₁ + b₂) → Fin n := Fin.castLE hn
  have hf_inj : Function.Injective f := Fin.castLE_injective hn
  have hsub : Set.range f = {i : Fin n | i.1 < b₁ + b₂} := by
    ext i
    simp only [Set.mem_range, Set.mem_ofPred_eq, f]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩⟩
  have hli_f :
      LinearIndependent F (fun r : Fin (b₁ + b₂) ↦
        (constructionOneParityCheck b₁ b₂ n α).col (f r)) :=
    (linearIndepOn_range_iff hf_inj (constructionOneParityCheck b₁ b₂ n α).col).mp (hsub ▸ hli)
  have hge : b₁ + b₂ ≤ (constructionOneParityCheck b₁ b₂ n α).rank := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row]
    have hspan_le :
        Submodule.span F
            (Set.range fun r : Fin (b₁ + b₂) ↦ (constructionOneParityCheck b₁ b₂ n α).col (f r)) ≤
          Submodule.span F (Set.range (constructionOneParityCheck b₁ b₂ n α)ᵀ.row) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨r, rfl⟩
      exact ⟨f r, rfl⟩
    calc b₁ + b₂ = Fintype.card (Fin (b₁ + b₂)) := (Fintype.card_fin _).symm
      _ = Module.finrank F (Submodule.span F
            (Set.range fun r : Fin (b₁ + b₂) ↦ (constructionOneParityCheck b₁ b₂ n α).col (f r))) :=
          (finrank_span_eq_card hli_f).symm
      _ ≤ Module.finrank F
            (Submodule.span F (Set.range (constructionOneParityCheck b₁ b₂ n α)ᵀ.row)) :=
          Submodule.finrank_mono hspan_le
  exact le_antisymm hle hge

/-- When `b₁ + b₂ ≤ n`, `constructionOneCode b₁ b₂ n α` has dimension `n - (b₁ + b₂)`. -/
theorem finrank_constructionOneCode {F : Type*} [Field F] {b₁ b₂ n : ℕ} {α : F}
    (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) (hdvd : b₂ ∣ b₁) (hn : b₁ + b₂ ≤ n)
    (hα0 : α ≠ 0) (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b₁ - 1))) :
    Module.finrank F (constructionOneCode b₁ b₂ n α) = n - (b₁ + b₂) := by
  rw [constructionOneCode_def, Matrix.finrank_checkedBy, Fintype.card_fin,
    rank_constructionOneParityCheck hb₂ hb₂₁ hdvd hn hα0 hαinj]

/-- When `b₁ + b₂ ≤ n`, the first `n - (b₁ + b₂)` coordinates form an information set of
`constructionOneCode b₁ b₂ n α`. -/
theorem isInformationSet_constructionOneCode {F : Type*} [Field F] {b₁ b₂ n : ℕ} {α : F}
    (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) (hdvd : b₂ ∣ b₁) (hn : b₁ + b₂ ≤ n)
    (hα0 : α ≠ 0) (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b₁ - 1))) :
    TauCeti.IsInformationSet (constructionOneCode b₁ b₂ n α)
      {i : Fin n | i.1 < n - (b₁ + b₂)} := by
  have hdim : n - (b₁ + b₂) ≤ Module.finrank F (constructionOneCode b₁ b₂ n α) :=
    (finrank_constructionOneCode hb₂ hb₂₁ hdvd hn hα0 hαinj).ge
  have hrec : IsSubsetRecoverableFromCompl (constructionOneCode b₁ b₂ n α)
      {i : Fin n | n - (b₁ + b₂) ≤ i.1} := by
    rw [constructionOneCode_def, isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col]
    exact linearIndepOn_col_constructionOneParityCheck_last hb₂ hb₂₁ hdvd hα0 hαinj
  exact isInformationSet_lt_of_isSubsetRecoverableFromCompl (Nat.sub_le n (b₁ + b₂)) hdim hrec

/-- When `b₁ + b₂ ≤ n`, invertible row operations bring `constructionOneParityCheck b₁ b₂ n α`
into systematic form `[P' | I_{b₁ + b₂}]`. -/
theorem exists_rowReduce_systematic_constructionOneParityCheck {F : Type*} [Field F]
    {b₁ b₂ n : ℕ} {α : F} (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) (hdvd : b₂ ∣ b₁) (hn : b₁ + b₂ ≤ n)
    (hα0 : α ≠ 0) (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b₁ - 1))) :
    ∃ P : Matrix (Fin (b₁ + b₂)) (Fin (b₁ + b₂)) F, IsUnit P ∧
      (∀ r c : Fin (b₁ + b₂),
        (P * constructionOneParityCheck b₁ b₂ n α) r ⟨n - (b₁ + b₂) + c.1, by omega⟩ =
          if r = c then 1 else 0) ∧
      (P * constructionOneParityCheck b₁ b₂ n α).checkedBy = constructionOneCode b₁ b₂ n α := by
  let f : Fin (b₁ + b₂) → Fin n := fun c ↦ ⟨n - (b₁ + b₂) + c.1, by omega⟩
  have hf_inj : Function.Injective f := fun c₁ c₂ h ↦ Fin.ext (by
    have hv := congrArg (Fin.val (n := n)) h
    dsimp only [f] at hv
    omega)
  have hrange : Set.range f = {i : Fin n | n - (b₁ + b₂) ≤ i.1} := by
    ext i
    simp only [Set.mem_range, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨c, rfl⟩; dsimp only; omega
    · intro hi; exact ⟨⟨i.1 - (n - (b₁ + b₂)), by have := i.2; omega⟩, Fin.ext (by
        dsimp only; omega)⟩
  have hli : LinearIndependent F ((constructionOneParityCheck b₁ b₂ n α).submatrix id f).col := by
    have hli_set := linearIndepOn_col_constructionOneParityCheck_last hb₂ hb₂₁ hdvd hα0 hαinj
    rw [← hrange] at hli_set
    exact (linearIndepOn_range_iff hf_inj (constructionOneParityCheck b₁ b₂ n α).col).mp hli_set
  have hunit : IsUnit ((constructionOneParityCheck b₁ b₂ n α).submatrix id f) :=
    Matrix.linearIndependent_col_iff_isUnit.mp hli
  have hdet : IsUnit ((constructionOneParityCheck b₁ b₂ n α).submatrix id f).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hinv_unit : IsUnit ((constructionOneParityCheck b₁ b₂ n α).submatrix id f)⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
    exact IsUnit.ringInverse hdet
  refine ⟨((constructionOneParityCheck b₁ b₂ n α).submatrix id f)⁻¹, hinv_unit, fun r c ↦ ?_,
    Matrix.checkedBy_mul_of_isUnit hinv_unit (constructionOneParityCheck b₁ b₂ n α)⟩
  have hsub :
      (((constructionOneParityCheck b₁ b₂ n α).submatrix id f)⁻¹ *
        constructionOneParityCheck b₁ b₂ n α).submatrix id f = 1 := by
    rw [Matrix.submatrix_mul _ _ id id f Function.bijective_id, Matrix.submatrix_id_id]
    exact Matrix.nonsing_inv_mul _ hdet
  simpa [Matrix.submatrix_apply, Matrix.one_apply, f] using congrFun (congrFun hsub r) c

/-- When `b₁ + b₂ < n`, `constructionOneCode b₁ b₂ n α` has minimum distance at least `3`. -/
theorem three_le_hammingMinDist_constructionOneCode {F : Type*} [Field F] [DecidableEq F]
    {b₁ b₂ n : ℕ} {α : F} (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) (hdvd : b₂ ∣ b₁) (hn : b₁ + b₂ < n)
    (hα0 : α ≠ 0) (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b₁ - 1))) :
    3 ≤ (constructionOneCode b₁ b₂ n α : Set (Fin n → F)).hammingMinDist := by
  have hC : constructionOneCode b₁ b₂ n α ≠ ⊥ := by
    intro hbot
    have hdim := finrank_constructionOneCode hb₂ hb₂₁ hdvd hn.le hα0 hαinj
    rw [hbot, finrank_bot] at hdim
    omega
  rw [TauCeti.LinearCode.le_hammingMinDist_iff_linearIndepOn_col hC
    (Matrix.isParityCheckMatrix_checkedBy _) (by omega)]
  intro s hs
  by_cases h0 : s.ncard = 0
  · rw [(Set.ncard_eq_zero (s := s)).mp h0]
    exact linearIndepOn_empty F _
  · by_cases h1 : s.ncard = 1
    · obtain ⟨c, rfl⟩ := Set.ncard_eq_one.mp h1
      simpa using linearIndepOn_col_constructionOneParityCheck_union hb₂ hb₂₁ hdvd hα0 hαinj
        (I := {c}) (J := ∅) (Set.injOn_singleton _ c) (Set.injOn_empty _)
    · have h2 : s.ncard = 2 := by omega
      obtain ⟨c₁, c₂, -, rfl⟩ := Set.ncard_eq_two.mp h2
      rw [← Set.singleton_union]
      exact linearIndepOn_col_constructionOneParityCheck_union hb₂ hb₂₁ hdvd hα0 hαinj
        (Set.injOn_singleton _ c₁) (Set.injOn_singleton _ c₂)

/-- When `2 * b₁ < n`, `constructionOneCode b₁ b₂ n α` has minimum distance equal to `3`. -/
theorem hammingMinDist_constructionOneCode_of_two_mul_lt {F : Type*} [Field F] [DecidableEq F]
    {b₁ b₂ n : ℕ} {α : F} (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) (hdvd : b₂ ∣ b₁) (hn : 2 * b₁ < n)
    (hα0 : α ≠ 0) (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b₁ - 1))) :
    (constructionOneCode b₁ b₂ n α : Set (Fin n → F)).hammingMinDist = 3 := by
  have hb₁ : 0 < b₁ := lt_of_lt_of_le hb₂ hb₂₁
  have hbn : b₁ + b₂ < n := by omega
  have hge := three_le_hammingMinDist_constructionOneCode hb₂ hb₂₁ hdvd hbn hα0 hαinj
  let c₀ : Fin n := ⟨0, by omega⟩
  let c₁ : Fin n := ⟨b₁, by omega⟩
  let c₂ : Fin n := ⟨2 * b₁, by omega⟩
  let x : Fin n → F := fun i ↦
    if i = c₀ then α - 1 else if i = c₁ then -α else if i = c₂ then 1 else 0
  have hc01 : c₀ ≠ c₁ := by simp [Fin.ext_iff, c₀, c₁]; omega
  have hc02 : c₀ ≠ c₂ := by simp [Fin.ext_iff, c₀, c₂]; omega
  have hc12 : c₁ ≠ c₂ := by simp [Fin.ext_iff, c₁, c₂]; omega
  have hx_mem : x ∈ constructionOneCode b₁ b₂ n α := by
    rw [constructionOneCode_def, Matrix.mem_checkedBy_iff]
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsplit : ∑ i : Fin n, constructionOneParityCheck b₁ b₂ n α r i * x i =
        constructionOneParityCheck b₁ b₂ n α r c₀ * (α - 1) +
        constructionOneParityCheck b₁ b₂ n α r c₁ * (-α) +
        constructionOneParityCheck b₁ b₂ n α r c₂ * 1 := by
      have hc0_in : c₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hc0_in]
      have hc1_in : c₁ ∈ Finset.univ.erase c₀ :=
        Finset.mem_erase.mpr ⟨hc01.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hc1_in]
      have hc2_in : c₂ ∈ ((Finset.univ.erase c₀).erase c₁) :=
        Finset.mem_erase.mpr ⟨hc12.symm, Finset.mem_erase.mpr ⟨hc02.symm, Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ hc2_in]
      have hrest : ∑ i ∈ (((Finset.univ.erase c₀).erase c₁).erase c₂),
          constructionOneParityCheck b₁ b₂ n α r i * x i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne2 : i ≠ c₂ := (Finset.mem_erase.mp hi).1
        have hi1 := (Finset.mem_erase.mp hi).2
        have hne1 : i ≠ c₁ := (Finset.mem_erase.mp hi1).1
        have hne0 : i ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi1).2).1
        simp [x, hne0, hne1, hne2]
      rw [hrest, add_zero]
      simp only [x, ↓reduceIte, hc01.symm, hc02.symm, hc12.symm]
      ring
    rw [hsplit]
    by_cases hr : r.1 < b₁
    · rw [constructionOneParityCheck_apply_lt b₁ b₂ n α hr c₀,
        constructionOneParityCheck_apply_lt b₁ b₂ n α hr c₁,
        constructionOneParityCheck_apply_lt b₁ b₂ n α hr c₂]
      have hm0 : c₀.1 % b₁ = 0 := by simp [c₀]
      have hm1 : c₁.1 % b₁ = 0 := by simp [c₁]
      have hm2 : c₂.1 % b₁ = 0 := Nat.mul_mod_left 2 b₁
      rw [hm0, hm1, hm2]
      split_ifs <;> ring
    · have hr_ge : b₁ ≤ r.1 := by omega
      rw [constructionOneParityCheck_apply_ge_lt b₁ b₂ n α hr_ge (by simp [c₀, hb₁]),
        constructionOneParityCheck_apply_ge_ge b₁ b₂ n α hr_ge (by simp [c₁]),
        constructionOneParityCheck_apply_ge_ge b₁ b₂ n α hr_ge (by simp [c₂]; omega)]
      have hm1 : c₁.1 % b₁ = 0 := by simp [c₁]
      have hd1 : c₁.1 / b₁ = 1 := by simp [c₁, Nat.div_self hb₁]
      have hm2 : c₂.1 % b₁ = 0 := Nat.mul_mod_left 2 b₁
      have hd2 : c₂.1 / b₁ = 2 := Nat.mul_div_left 2 hb₁
      rw [hm1, hm2, hd1, hd2]
      simp only [Nat.zero_mod, Nat.sub_self, pow_zero, Nat.add_one_sub_one, pow_one, zero_mul,
        zero_add]
      split_ifs <;> ring
  have hx_ne : x ≠ 0 := by
    intro h0
    have h2 : x c₂ = 1 := by simp [x, hc02.symm, hc12.symm]
    rw [h0, Pi.zero_apply] at h2
    exact zero_ne_one h2
  have hsupp : Function.support x ⊆ {c₀, c₁, c₂} := by
    intro i hi
    rw [Function.mem_support] at hi
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    exact hi (by simp [x, hnot.1, hnot.2.1, hnot.2.2])
  have hwt : hammingNorm x ≤ 3 := by
    rw [TauCeti.hammingNorm_eq_ncard_support]
    calc (Function.support x).ncard ≤ ({c₀, c₁, c₂} : Set (Fin n)).ncard :=
          Set.ncard_le_ncard hsupp (Set.toFinite _)
      _ ≤ 3 := by
          have h1 := Set.ncard_insert_le c₀ {c₁, c₂}
          have h2 := Set.ncard_insert_le c₁ {c₂}
          rw [Set.ncard_singleton] at h2
          omega
  have hle : (constructionOneCode b₁ b₂ n α : Set (Fin n → F)).hammingMinDist ≤ 3 :=
    (Set.hammingMinDist_le_hammingNorm (constructionOneCode b₁ b₂ n α).zero_mem hx_mem hx_ne).trans
      hwt
  omega

/-- When `b₁ + b₂ < n ≤ 2 * b₁`, `constructionOneCode b₁ b₂ n α` has minimum distance equal to
`4`. -/
theorem hammingMinDist_constructionOneCode_of_le_two_mul {F : Type*} [Field F] [DecidableEq F]
    {b₁ b₂ n : ℕ} {α : F} (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) (hdvd : b₂ ∣ b₁) (hbn : b₁ + b₂ < n)
    (hn : n ≤ 2 * b₁) (hα0 : α ≠ 0)
    (hαinj : Set.InjOn (fun j : ℕ ↦ α ^ j) (Set.Iio (ceilDiv n b₁ - 1))) :
    (constructionOneCode b₁ b₂ n α : Set (Fin n → F)).hammingMinDist = 4 := by
  have hb₁ : 0 < b₁ := lt_of_lt_of_le hb₂ hb₂₁
  have hC : constructionOneCode b₁ b₂ n α ≠ ⊥ := by
    intro hbot
    have hdim := finrank_constructionOneCode hb₂ hb₂₁ hdvd hbn.le hα0 hαinj
    rw [hbot, finrank_bot] at hdim
    omega
  have hge : 4 ≤ (constructionOneCode b₁ b₂ n α : Set (Fin n → F)).hammingMinDist := by
    rw [TauCeti.LinearCode.le_hammingMinDist_iff_linearIndepOn_col hC
      (Matrix.isParityCheckMatrix_checkedBy _) (by omega)]
    intro s hs
    by_cases hinj : Set.InjOn (fun c : Fin n ↦ c.1 % b₁) s
    · simpa using linearIndepOn_col_constructionOneParityCheck_union hb₂ hb₂₁ hdvd hα0 hαinj
        hinj (Set.injOn_empty _)
    · rw [Set.InjOn] at hinj
      push Not at hinj
      obtain ⟨c₁, hc₁, c₂, hc₂, hmod, hcne⟩ := hinj
      have hother : ∀ c ∈ s, c ≠ c₁ → c ≠ c₂ → c.1 % b₁ ≠ c₁.1 % b₁ := by
        intro c _ hnc1 hnc2 hmc
        have hlt1 : c₁.1 < 2 * b₁ := lt_of_lt_of_le c₁.2 hn
        have hlt2 : c₂.1 < 2 * b₁ := lt_of_lt_of_le c₂.2 hn
        have hltc : c.1 < 2 * b₁ := lt_of_lt_of_le c.2 hn
        have hd_lt1 : c₁.1 / b₁ < 2 := (Nat.div_lt_iff_lt_mul hb₁).mpr (by omega)
        have hd_lt2 : c₂.1 / b₁ < 2 := (Nat.div_lt_iff_lt_mul hb₁).mpr (by omega)
        have hd_ltc : c.1 / b₁ < 2 := (Nat.div_lt_iff_lt_mul hb₁).mpr (by omega)
        have hdv12 : c₁.1 / b₁ ≠ c₂.1 / b₁ := by
          intro hd
          apply hcne
          apply Fin.ext
          calc c₁.1 = b₁ * (c₁.1 / b₁) + c₁.1 % b₁ := (Nat.div_add_mod c₁.1 b₁).symm
            _ = b₁ * (c₂.1 / b₁) + c₂.1 % b₁ := by rw [hd, hmod]
            _ = c₂.1 := Nat.div_add_mod c₂.1 b₁
        have hdv_eq : c.1 / b₁ = c₁.1 / b₁ ∨ c.1 / b₁ = c₂.1 / b₁ := by
          revert hd_lt1 hd_lt2 hd_ltc hdv12
          generalize c₁.1 / b₁ = q₁, c₂.1 / b₁ = q₂, c.1 / b₁ = q
          omega
        rcases hdv_eq with hd | hd
        · apply hnc1
          apply Fin.ext
          calc c.1 = b₁ * (c.1 / b₁) + c.1 % b₁ := (Nat.div_add_mod c.1 b₁).symm
            _ = b₁ * (c₁.1 / b₁) + c₁.1 % b₁ := by rw [hd, hmc]
            _ = c₁.1 := Nat.div_add_mod c₁.1 b₁
        · apply hnc2
          apply Fin.ext
          calc c.1 = b₁ * (c.1 / b₁) + c.1 % b₁ := (Nat.div_add_mod c.1 b₁).symm
            _ = b₁ * (c₂.1 / b₁) + c₂.1 % b₁ := by rw [hd, hmc, hmod]
            _ = c₂.1 := Nat.div_add_mod c₂.1 b₁
      have hcard_le1 : (s \ {c₁, c₂}).ncard ≤ 1 := by
        have hpair_card : ({c₁, c₂} : Set (Fin n)).ncard = 2 := Set.ncard_pair hcne
        have hsub_pair : ({c₁, c₂} : Set (Fin n)) ⊆ s := by
          intro x hx
          rcases hx with rfl | rfl <;> assumption
        have hdiff := Set.ncard_sdiff hsub_pair
        omega
      let I : Set (Fin n) := s \ {c₂}
      let J : Set (Fin n) := {c₂}
      have hIJ : I ∪ J = s := by
        ext x
        simp only [I, J, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.symm ▸ hc₂), fun h ↦ ?_⟩
        by_cases h2 : x = c₂
        · exact Or.inr h2
        · exact Or.inl ⟨h, h2⟩
      have hI_inj : Set.InjOn (fun c : Fin n ↦ c.1 % b₁) I := by
        intro x hx y hy hxy
        by_contra hne_xy
        have hx_ne2 : x ≠ c₂ := fun h ↦ hx.2 (Set.mem_singleton_iff.mpr h)
        have hy_ne2 : y ≠ c₂ := fun h ↦ hy.2 (Set.mem_singleton_iff.mpr h)
        by_cases hx1 : x = c₁
        · subst hx1
          exact hother y hy.1 (Ne.symm hne_xy) hy_ne2 hxy.symm
        · by_cases hy1 : y = c₁
          · subst hy1
            exact hother x hx.1 hx1 hx_ne2 hxy
          · have hx_diff : x ∈ s \ {c₁, c₂} := ⟨hx.1, by simp [hx1, hx_ne2]⟩
            have hy_diff : y ∈ s \ {c₁, c₂} := ⟨hy.1, by simp [hy1, hy_ne2]⟩
            exact hne_xy ((Set.ncard_le_one_iff (Set.toFinite _)).mp hcard_le1 hx_diff hy_diff)
      rw [← hIJ]
      exact linearIndepOn_col_constructionOneParityCheck_union hb₂ hb₂₁ hdvd hα0 hαinj
        hI_inj (Set.injOn_singleton _ c₂)
  have hb₂_lt : b₂ < b₁ := lt_of_le_of_ne hb₂₁ (by
    intro heq
    subst heq
    omega)
  let c₀ : Fin n := ⟨0, by omega⟩
  let c₁ : Fin n := ⟨b₂, by omega⟩
  let c₂ : Fin n := ⟨b₁, by omega⟩
  let c₃ : Fin n := ⟨b₁ + b₂, by omega⟩
  have hc01 : c₀ ≠ c₁ := by simp [Fin.ext_iff, c₀, c₁]; omega
  have hc02 : c₀ ≠ c₂ := by simp [Fin.ext_iff, c₀, c₂]; omega
  have hc03 : c₀ ≠ c₃ := by simp [Fin.ext_iff, c₀, c₃]; omega
  have hc12 : c₁ ≠ c₂ := by simp [Fin.ext_iff, c₁, c₂]; omega
  have hc13 : c₁ ≠ c₃ := by simp [Fin.ext_iff, c₁, c₃]; omega
  have hc23 : c₂ ≠ c₃ := by simp [Fin.ext_iff, c₂, c₃]; omega
  let x : Fin n → F := fun i ↦
    if i = c₀ then 1 else if i = c₁ then -1 else if i = c₂ then -1 else if i = c₃ then 1 else 0
  have hx_mem : x ∈ constructionOneCode b₁ b₂ n α := by
    rw [constructionOneCode_def, Matrix.mem_checkedBy_iff]
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsplit : ∑ i : Fin n, constructionOneParityCheck b₁ b₂ n α r i * x i =
        constructionOneParityCheck b₁ b₂ n α r c₀ * 1 +
        constructionOneParityCheck b₁ b₂ n α r c₁ * (-1) +
        constructionOneParityCheck b₁ b₂ n α r c₂ * (-1) +
        constructionOneParityCheck b₁ b₂ n α r c₃ * 1 := by
      have hc0_in : c₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hc0_in]
      have hc1_in : c₁ ∈ Finset.univ.erase c₀ :=
        Finset.mem_erase.mpr ⟨hc01.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hc1_in]
      have hc2_in : c₂ ∈ ((Finset.univ.erase c₀).erase c₁) :=
        Finset.mem_erase.mpr ⟨hc12.symm, Finset.mem_erase.mpr ⟨hc02.symm, Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ hc2_in]
      have hc3_in : c₃ ∈ (((Finset.univ.erase c₀).erase c₁).erase c₂) :=
        Finset.mem_erase.mpr ⟨hc23.symm, Finset.mem_erase.mpr ⟨hc13.symm,
          Finset.mem_erase.mpr ⟨hc03.symm, Finset.mem_univ _⟩⟩⟩
      rw [← Finset.add_sum_erase _ _ hc3_in]
      have hrest : ∑ i ∈ ((((Finset.univ.erase c₀).erase c₁).erase c₂).erase c₃),
          constructionOneParityCheck b₁ b₂ n α r i * x i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne3 : i ≠ c₃ := (Finset.mem_erase.mp hi).1
        have hi2 := (Finset.mem_erase.mp hi).2
        have hne2 : i ≠ c₂ := (Finset.mem_erase.mp hi2).1
        have hi1 := (Finset.mem_erase.mp hi2).2
        have hne1 : i ≠ c₁ := (Finset.mem_erase.mp hi1).1
        have hne0 : i ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi1).2).1
        simp [x, hne0, hne1, hne2, hne3]
      rw [hrest, add_zero]
      simp only [x, ↓reduceIte, hc01.symm, hc02.symm, hc03.symm, hc12.symm, hc13.symm, hc23.symm]
      ring
    rw [hsplit]
    by_cases hr : r.1 < b₁
    · rw [constructionOneParityCheck_apply_lt b₁ b₂ n α hr c₀,
        constructionOneParityCheck_apply_lt b₁ b₂ n α hr c₁,
        constructionOneParityCheck_apply_lt b₁ b₂ n α hr c₂,
        constructionOneParityCheck_apply_lt b₁ b₂ n α hr c₃]
      have hm0 : c₀.1 % b₁ = 0 := by simp [c₀]
      have hm1 : c₁.1 % b₁ = b₂ := Nat.mod_eq_of_lt hb₂_lt
      have hm2 : c₂.1 % b₁ = 0 := by simp [c₂]
      have hm3 : c₃.1 % b₁ = b₂ := by
        change (b₁ + b₂) % b₁ = b₂
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hb₂_lt]
      rw [hm0, hm1, hm2, hm3]
      split_ifs <;> ring
    · have hr_ge : b₁ ≤ r.1 := by omega
      rw [constructionOneParityCheck_apply_ge_lt b₁ b₂ n α hr_ge (by simp [c₀, hb₁]),
        constructionOneParityCheck_apply_ge_lt b₁ b₂ n α hr_ge (by simp [c₁, hb₂_lt]),
        constructionOneParityCheck_apply_ge_ge b₁ b₂ n α hr_ge (by simp [c₂]),
        constructionOneParityCheck_apply_ge_ge b₁ b₂ n α hr_ge (by simp [c₃])]
      have hm2 : (c₂.1 % b₁) % b₂ = 0 := by simp [c₂]
      have hd2 : c₂.1 / b₁ = 1 := by simp [c₂, Nat.div_self hb₁]
      have hm3 : (c₃.1 % b₁) % b₂ = 0 := by
        change ((b₁ + b₂) % b₁) % b₂ = 0
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hb₂_lt, Nat.mod_self]
      have hd3 : c₃.1 / b₁ = 1 := by
        change (b₁ + b₂) / b₁ = 1
        rw [Nat.add_comm, Nat.add_div_right b₂ hb₁, Nat.div_eq_of_lt hb₂_lt]
      rw [hm2, hm3, hd2, hd3]
      simp only [Nat.sub_self, pow_zero, zero_mul, zero_add]
      split_ifs <;> ring
  have hx_ne : x ≠ 0 := by
    intro h0
    have hval : x c₀ = 1 := by simp [x]
    rw [h0, Pi.zero_apply] at hval
    exact zero_ne_one hval
  have hsupp : Function.support x ⊆ {c₀, c₁, c₂, c₃} := by
    intro i hi
    rw [Function.mem_support] at hi
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    exact hi (by simp [x, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2])
  have hwt : hammingNorm x ≤ 4 := by
    rw [TauCeti.hammingNorm_eq_ncard_support]
    calc (Function.support x).ncard ≤ ({c₀, c₁, c₂, c₃} : Set (Fin n)).ncard :=
          Set.ncard_le_ncard hsupp (Set.toFinite _)
      _ ≤ 4 := by
          have h1 := Set.ncard_insert_le c₀ {c₁, c₂, c₃}
          have h2 := Set.ncard_insert_le c₁ {c₂, c₃}
          have h3 := Set.ncard_insert_le c₂ {c₃}
          rw [Set.ncard_singleton] at h3
          omega
  have hle : (constructionOneCode b₁ b₂ n α : Set (Fin n → F)).hammingMinDist ≤ 4 :=
    (Set.hammingMinDist_le_hammingNorm (constructionOneCode b₁ b₂ n α).zero_mem hx_mem hx_ne).trans
      hwt
  omega

/-- Existence of a prime power `q ≥ m` via Bertrand's postulate. -/
theorem exists_primePow_ge (m : ℕ) : ∃ q : ℕ, IsPrimePow q ∧ m ≤ q := by
  rcases le_or_gt m 2 with hm2 | hm3
  · exact ⟨2, Nat.prime_two.isPrimePow, hm2⟩
  · obtain ⟨p, hp_prime, _, _⟩ := Nat.exists_prime_lt_and_le_two_mul (m - 1) (by omega)
    exact ⟨p, hp_prime.isPrimePow, by omega⟩

/-- Smallest prime power `q' ≥ m` (`extended_v1.tex`, Section IV line 362). -/
noncomputable def smallestPrimePowGe (m : ℕ) : ℕ :=
  @Nat.find (fun q : ℕ ↦ IsPrimePow q ∧ m ≤ q) (Classical.decPred _) (exists_primePow_ge m)

/-- Explicit unfolding equation for `smallestPrimePowGe`. -/
theorem smallestPrimePowGe_def (m : ℕ) :
    smallestPrimePowGe m =
      @Nat.find (fun q : ℕ ↦ IsPrimePow q ∧ m ≤ q) (Classical.decPred _)
        (exists_primePow_ge m) := rfl

/-- `smallestPrimePowGe m` is a prime power. -/
theorem isPrimePow_smallestPrimePowGe (m : ℕ) : IsPrimePow (smallestPrimePowGe m) :=
  (@Nat.find_spec (fun q : ℕ ↦ IsPrimePow q ∧ m ≤ q) (Classical.decPred _)
    (exists_primePow_ge m)).1

/-- `m ≤ smallestPrimePowGe m`. -/
theorem le_smallestPrimePowGe (m : ℕ) : m ≤ smallestPrimePowGe m :=
  (@Nat.find_spec (fun q : ℕ ↦ IsPrimePow q ∧ m ≤ q) (Classical.decPred _)
    (exists_primePow_ge m)).2

/-- Minimality of `smallestPrimePowGe m` among prime powers `q ≥ m`. -/
theorem smallestPrimePowGe_le_of_isPrimePow {m q : ℕ} (hq : IsPrimePow q) (hmq : m ≤ q) :
    smallestPrimePowGe m ≤ q :=
  @Nat.find_min' (fun q : ℕ ↦ IsPrimePow q ∧ m ≤ q) (Classical.decPred _)
    (exists_primePow_ge m) q ⟨hq, hmq⟩

/-- Bertrand upper bound: for `2 ≤ m`, `smallestPrimePowGe m ≤ 2 * (m - 1)`. -/
theorem smallestPrimePowGe_le_two_mul_sub_one {m : ℕ} (hm : 2 ≤ m) :
    smallestPrimePowGe m ≤ 2 * (m - 1) := by
  obtain ⟨p, hp_prime, _, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (m - 1) (by omega)
  exact (smallestPrimePowGe_le_of_isPrimePow hp_prime.isPrimePow (by omega)).trans hle

/-- **Theorem 3 Smallest-Prime-Power Realization (`\label{thm:sub-linear_field_size}`,
lines 362–391 & 407–410)**: for `1 ≤ b₂ ≤ b₁`, `b₂ ∣ b₁`, and `b₁ + b₂ < n`, letting
`q' = smallestPrimePowGe (ceilDiv n b₁)` be the smallest prime power `≥ ceilDiv n b₁` (so
`q' ≤ 2 * (ceilDiv n b₁ - 1)`), there exists a finite field `F` of cardinality `q'` and an element
`α : F` of multiplicative order `> ceilDiv n b₁ - 2` such that `constructionOneCode b₁ b₂ n α` is
an `[n, n - (b₁ + b₂)]` `(b₁, b₂)`-code satisfying cyclic recoverability when `b₁ ∣ n` and exact
minimum distance `3` (`2 * b₁ < n`) or `4` (`n ≤ 2 * b₁`). -/
theorem exists_constructionOneCode_smallestPrimePow {b₁ b₂ n : ℕ}
    (hb₂ : 1 ≤ b₂) (hb₂₁ : b₂ ≤ b₁) (hdvd : b₂ ∣ b₁) (hn : b₁ + b₂ < n) :
    let q' := smallestPrimePowGe (ceilDiv n b₁)
    IsPrimePow q' ∧
    ceilDiv n b₁ ≤ q' ∧
    q' ≤ 2 * (ceilDiv n b₁ - 1) ∧
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (α : F),
      Fintype.card F = q' ∧
      α ≠ 0 ∧
      ceilDiv n b₁ - 2 < orderOf α ∧
      Module.finrank F (constructionOneCode b₁ b₂ n α) = n - (b₁ + b₂) ∧
      IsTwoBurstRecoverable b₁ b₂ (constructionOneCode b₁ b₂ n α) ∧
      (b₁ ∣ n → IsOneOrOtherCyclicTwoBurstRecoverable b₁ b₂ (constructionOneCode b₁ b₂ n α)) ∧
      (2 * b₁ < n → (constructionOneCode b₁ b₂ n α : Set (Fin n → F)).hammingMinDist = 3) ∧
      (n ≤ 2 * b₁ → (constructionOneCode b₁ b₂ n α : Set (Fin n → F)).hammingMinDist = 4) := by
  classical
  dsimp only
  have hb₁ : 0 < b₁ := lt_of_lt_of_le hb₂ hb₂₁
  have hceil2 : 2 ≤ ceilDiv n b₁ := by
    have hlt := lt_ceilDiv_of_lt (show b₁ < n by omega) hb₁
    rw [Nat.div_self hb₁] at hlt
    exact hlt
  have hpp := isPrimePow_smallestPrimePowGe (ceilDiv n b₁)
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff (smallestPrimePowGe (ceilDiv n b₁))).mp hpp
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hcard : Fintype.card (GaloisField p k) = smallestPrimePowGe (ceilDiv n b₁) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne', hpk]
  have hle_card : ceilDiv n b₁ ≤ Nat.card (GaloisField p k) := by
    rw [Nat.card_eq_fintype_card, hcard]
    exact le_smallestPrimePowGe (ceilDiv n b₁)
  obtain ⟨α, hα0, hord⟩ := exists_lt_orderOf_of_le_natCard (F := GaloisField p k) hle_card
  have hαinj := injOn_pow_Iio_of_lt_orderOf hord
  refine ⟨hpp, le_smallestPrimePowGe (ceilDiv n b₁), smallestPrimePowGe_le_two_mul_sub_one hceil2,
    GaloisField p k, inferInstance, inferInstance, inferInstance, α, hcard, hα0, hord,
    finrank_constructionOneCode hb₂ hb₂₁ hdvd hn.le hα0 hαinj,
    isTwoBurstRecoverable_constructionOneCode hb₂ hb₂₁ hdvd hα0 hαinj,
    fun hb₁n ↦ isOneOrOtherCyclicTwoBurstRecoverable_constructionOneCode hb₂ hb₂₁ hdvd hb₁n hα0
      hαinj,
    fun h2 ↦ hammingMinDist_constructionOneCode_of_two_mul_lt hb₂ hb₂₁ hdvd h2 hα0 hαinj,
    fun hle2 ↦ hammingMinDist_constructionOneCode_of_le_two_mul hb₂ hb₂₁ hdvd hn hle2 hα0 hαinj⟩

end TheoremThree

end Papers.arxiv_2405_06621

