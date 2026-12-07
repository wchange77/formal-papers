module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelaziz Bounhar, Mireille Sarkiss,
   Michèle Wigger, "Distributed Detection under Stringent Resource Constraints",
   arXiv:2601.07989 (v1), https://arxiv.org/abs/2601.07989. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07989.SublinearUses

import PaperLib.InformationTheory.Entropy.StrongTypicality
import PaperLib.Statistics.HypothesisTesting.SteinLemma
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Optimal Stein Exponents under Almost-Sure Sublinear Block Cost (Theorem 2)

Formalization of Section III (`\label{thm:resources}`, `\eqref{th3}`), Appendix C, and Figure 3
of Bounhar–Sarkiss–Wigger (`arXiv:2601.07989v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Zero-padding schemes (`padDetectionScheme`)**: Extends any `m`-use scheme (`m ≤ n`) to an
   `n`-use scheme by transmitting `0` on coordinates `≥ m` while preserving both error
   probabilities (`jointErrorProb_padDetectionScheme`) and block cost
   (`blockCost_padDetectionScheme`).
2. **Case 1 (`HasZeroErrorInputPair Γ`)**: Achievability via `k_use n = min ⌊C n / c_max⌋₊ n`
   (`strCost_case1_achievable`, repairing the paper's `c_min` bound) and converse via
   Hamming-ball subexponential cardinality (`card_hammingNorm_le_exp_qaryEntropy`) and
   `subexp_factor_converse` (`strCost_case1_converse`), yielding `thm_resources_case1`.
3. **Case 2 (`¬ HasZeroErrorInputPair Γ`)**: Achievability via `k = 0` padding
   (`strCost_case2_achievable_general`) and converse (`strCost_case2_converse`) handling both
   `Subsingleton X` and `Nontrivial X` via the derived channel `K_H0` (`P_{Y^n | V^n, H = 0}`)
   and `Statistics.stein_randomized_converse_exponent`, yielding `thm_resources_case2`.
4. **Theorem 2 (`thm_resources`)**:
   `steinExponentStrCost P Q Γ c C ε = steinExponentSublin P Q Γ k ε` for every `ε ∈ [0, 1)`.

## Source correspondence

In `ResourceLimited_Detection_v5.tex` (`arXiv:2601.07989v1`):
- Section III (`\label{thm:resources}`, `\eqref{th3}`): `padDetectionScheme`,
  `strCost_case1_achievable`, `strCost_case2_achievable_general`, `thm_resources`.
- Appendix C and Figure 3:
  `strCost_case1_converse`, `strCost_case2_converse`, `thm_resources_case1`,
  `thm_resources_case2`.

## Formalization Notes

In Section III (`\label{thm:resources}` proof), the paper defines `k'(n) = C_n / c_min` for
achievability; `strCost_case1_achievable` uses `k_use n = min ⌊C n / maxCost c⌋₊ n` so that
every padded codeword satisfies `blockCost c ≤ C n` and `k_use n ≤ n`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Statistics
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2601_07989

/-! ### 1. Zero-padding construction and maximum input cost -/

section PaddingAndCost

private def finSumSplitEquiv {n m : ℕ} (hm : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n where
  toFun
    | Sum.inl j => ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩
    | Sum.inr k => ⟨m + k.1, by omega⟩
  invFun i := if hi : (i : ℕ) < m then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - m, by omega⟩
  left_inv
    | Sum.inl j => by simp [j.2]
    | Sum.inr k => by
        have hk : ¬ m + k.1 < m := by omega
        simp [hk]
  right_inv i := by
    by_cases hi : (i : ℕ) < m
    · simp [hi]
    · simp only [hi, ↓reduceDIte]; ext; dsimp; omega

private def piSplitEquiv {α : Type*} {n m : ℕ} (hm : m ≤ n) :
    (Fin n → α) ≃ (Fin m → α) × (Fin (n - m) → α) where
  toFun y := (fun j ↦ y ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩, fun k ↦ y ⟨m + k.1, by omega⟩)
  invFun y₁₂ i := if hi : (i : ℕ) < m then y₁₂.1 ⟨i.1, hi⟩ else y₁₂.2 ⟨i.1 - m, by omega⟩
  left_inv y := by
    ext i
    by_cases hi : (i : ℕ) < m
    · simp [hi]
    · simp only [hi, ↓reduceDIte]; exact congrArg y (Fin.ext (by dsimp; omega))
  right_inv y₁₂ := by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun k ↦ ?_)
    · simp [j.2]
    · have hk : ¬ m + k.1 < m := by omega
      simp only [hk, ↓reduceDIte]; exact congrArg y₁₂.2 (Fin.ext (by dsimp; omega))

/-- Pad an `m`-use detection scheme (`m ≤ n`) to an `n`-use scheme by sending `0` on all channel
uses from `m` onward and ignoring outputs at coordinates `≥ m`. -/
def padDetectionScheme {U V X Y : Type*} [Zero X] {n m : ℕ} (hm : m ≤ n)
    (S : DetectionScheme U V X Y n m) : DetectionScheme U V X Y n n where
  encode u i := if hi : (i : ℕ) < m then S.encode u ⟨i, hi⟩ else 0
  decode v y := S.decode v (fun j : Fin m ↦ y ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)

/-- Definitional unfolding of `(padDetectionScheme hm S).encode`. -/
@[simp, grind =]
theorem padDetectionScheme_encode {U V X Y : Type*} [Zero X] {n m : ℕ} (hm : m ≤ n)
    (S : DetectionScheme U V X Y n m) (u : Fin n → U) (i : Fin n) :
    (padDetectionScheme hm S).encode u i = if hi : (i : ℕ) < m then S.encode u ⟨i, hi⟩ else 0 :=
  by rfl

/-- Definitional unfolding of `(padDetectionScheme hm S).decode`. -/
@[simp, grind =]
theorem padDetectionScheme_decode {U V X Y : Type*} [Zero X] {n m : ℕ} (hm : m ≤ n)
    (S : DetectionScheme U V X Y n m) (v : Fin n → V) (y : Fin n → Y) :
    (padDetectionScheme hm S).decode v y =
      S.decode v (fun j : Fin m ↦ y ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩) := by rfl

/-- Zero-padding preserves `jointErrorProb` for both hypotheses and both decision outcomes. -/
theorem jointErrorProb_padDetectionScheme {U V X Y : Type*} [Fintype U] [Fintype V] [Zero X]
    [Fintype Y] (R : PMF (U × V)) (Γ : DiscreteChannel X Y) {n m : ℕ} (hm : m ≤ n)
    (S : DetectionScheme U V X Y n m) (target : Fin 2) :
    jointErrorProb R Γ (padDetectionScheme hm S) target = jointErrorProb R Γ S target := by
  rw [jointErrorProb_def, jointErrorProb_def]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← (piSplitEquiv (α := Y) hm).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
  have hdec : ∀ y₂ : Fin (n - m) → Y,
      (padDetectionScheme hm S).decode v ((piSplitEquiv hm).symm (y₁, y₂)) = S.decode v y₁ :=
    fun y₂ ↦ by
      rw [padDetectionScheme_decode]
      congr 1
      ext j
      simp [piSplitEquiv, j.2]
  have hdmc : ∀ y₂ : Fin (n - m) → Y,
      (dmcExtend n Γ ((padDetectionScheme hm S).encode u)
        ((piSplitEquiv hm).symm (y₁, y₂))).toReal =
      (dmcExtend m Γ (S.encode u) y₁).toReal *
        (dmcExtend (n - m) Γ (fun _ ↦ 0) y₂).toReal := fun y₂ ↦ by
    simp only [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
    rw [← (finSumSplitEquiv hm).prod_comp fun i ↦
      (Γ ((padDetectionScheme hm S).encode u i) (((piSplitEquiv hm).symm (y₁, y₂)) i)).toReal,
      Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [finSumSplitEquiv, piSplitEquiv, j.2]
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk : ¬ m + k.1 < m := by omega
      simp [finSumSplitEquiv, piSplitEquiv, hk, show m + k.1 - m = k.1 by omega]
  simp_rw [hdec, hdmc]
  by_cases ht : S.decode v y₁ = target
  · simp only [ht, ↓reduceIte, ← mul_assoc, ← Finset.mul_sum]
    rw [(dmcExtend (n - m) Γ (fun _ ↦ 0)).sum_toReal_eq_one, mul_one]
  · simp [ht]

/-- Zero-padding preserves `blockCost` whenever `c 0 = 0`. -/
theorem blockCost_padDetectionScheme {U V X Y : Type*} [Zero X] {c : X → ℝ} (hc0 : c 0 = 0)
    {n m : ℕ} (hm : m ≤ n) (S : DetectionScheme U V X Y n m) (u : Fin n → U) :
    blockCost c ((padDetectionScheme hm S).encode u) = blockCost c (S.encode u) := by
  rw [blockCost_def, blockCost_def,
    ← (finSumSplitEquiv hm).sum_comp fun i ↦ c ((padDetectionScheme hm S).encode u i),
    Fintype.sum_sum_type]
  have h1 : (∑ j : Fin m, c ((padDetectionScheme hm S).encode u
      (finSumSplitEquiv hm (Sum.inl j)))) = ∑ j : Fin m, c (S.encode u j) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [finSumSplitEquiv, j.2]
  have h2 : (∑ k : Fin (n - m), c ((padDetectionScheme hm S).encode u
      (finSumSplitEquiv hm (Sum.inr k)))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      have hk : ¬ m + k.1 < m := by omega
      simp [finSumSplitEquiv, hk, hc0]
  rw [h1, h2, add_zero]

/-- Maximum input cost `max_{x ∈ X} c(x)` over a finite inhabited input alphabet `X`. -/
noncomputable def maxCost {X : Type*} [Finite X] [Zero X] (c : X → ℝ) : ℝ :=
  let _ := Fintype.ofFinite X
  Finset.univ.sup' Finset.univ_nonempty c

/-- Upper bound `c x ≤ maxCost c` for every input symbol `x : X`. -/
theorem le_maxCost {X : Type*} [Finite X] [Zero X] (c : X → ℝ) (x : X) : c x ≤ maxCost c := by
  let _ := Fintype.ofFinite X
  exact Finset.le_sup' c (Finset.mem_univ x)

/-- Nonnegativity of `maxCost c` when `c` is nonnegative. -/
theorem maxCost_nonneg {X : Type*} [Finite X] [Zero X] {c : X → ℝ} (hc : ∀ x, 0 ≤ c x) :
    0 ≤ maxCost c :=
  (hc 0).trans (le_maxCost c 0)

/-- Strict positivity of `maxCost c` whenever `X` is nontrivial and `IsZeroCostFn c`. -/
theorem maxCost_pos {X : Type*} [Finite X] [Zero X] [Nontrivial X] {c : X → ℝ}
    (hc : IsZeroCostFn c) : 0 < maxCost c := by
  rw [isZeroCostFn_def] at hc
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hcx : 0 < c x := lt_of_le_of_ne (hc.1 x) (Ne.symm (mt (hc.2 x).mp hx))
  exact hcx.trans_le (le_maxCost c x)

end PaddingAndCost

/-! ### 2. Shared helpers for cost converses -/

section Helpers

private lemma sum_pi_prod_snd_cost {U V : Type*} [Fintype U] (μ : PMF (U × V)) (n : ℕ)
    (v : Fin n → V) :
    ∑ u : Fin n → U, (PMF.pi (fun _ : Fin n ↦ μ) fun i ↦ (u i, v i)).toReal =
      (PMF.pi (fun _ : Fin n ↦ μ.map Prod.snd) v).toReal := by
  simp_rw [PMF.pi_apply, ENNReal.toReal_prod, ← Fintype.prod_sum fun i a ↦ (μ (a, v i)).toReal,
    PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ μ.apply_ne_top _]

private lemma pi_fst_ne_zero_of_pi_prod_ne_zero {U V : Type*} [Finite V] (R : PMF (U × V))
    {n : ℕ} {u : Fin n → U} {v : Fin n → V}
    (h : PMF.pi (fun _ : Fin n ↦ R) (fun i ↦ (u i, v i)) ≠ 0) :
    PMF.pi (fun _ : Fin n ↦ R.map Prod.fst) u ≠ 0 := by
  have _ := Fintype.ofFinite V
  intro hz
  rw [PMF.pi_apply] at h hz
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  rw [PMF.map_fst_apply_fintype] at hi
  have hvi : R (u i, v i) = 0 :=
    Finset.sum_eq_zero_iff.mp hi (v i) (Finset.mem_univ (v i))
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) hvi)

private lemma exists_min_nonzero_cost {X : Type*} [Finite X] [Zero X] [Nontrivial X]
    {c : X → ℝ} (hc : IsZeroCostFn c) :
    ∃ c_min : ℝ, 0 < c_min ∧ ∀ x : X, x ≠ 0 → c_min ≤ c x := by
  classical
  have _ := Fintype.ofFinite X
  rw [isZeroCostFn_def] at hc
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hS : (Finset.univ.erase (0 : X)).Nonempty := ⟨x₀, Finset.mem_erase.mpr ⟨hx₀, by simp⟩⟩
  obtain ⟨x, hxS, hxeq⟩ := Finset.exists_mem_eq_inf' hS c
  exact ⟨_, hxeq ▸ lt_of_le_of_ne (hc.1 x) (Ne.symm (mt (hc.2 x).mp (Finset.mem_erase.mp hxS).1)),
    fun _ hy ↦ Finset.inf'_le c (Finset.mem_erase.mpr ⟨hy, by simp⟩)⟩

private lemma mul_hammingNorm_le_blockCost {X : Type*} [DecidableEq X] [Zero X]
    {c : X → ℝ} (hc : IsZeroCostFn c) {c_min : ℝ} (hcmin : ∀ x : X, x ≠ 0 → c_min ≤ c x)
    {n : ℕ} (x : Fin n → X) : c_min * (hammingNorm x : ℝ) ≤ blockCost c x := by
  rw [isZeroCostFn_def] at hc
  rw [blockCost_def]
  exact ((show c_min * (hammingNorm x : ℝ) = ∑ _i ∈ Finset.univ.filter (fun i ↦ x i ≠ 0), c_min
      by simp [hammingNorm, mul_comm]).trans_le
    (Finset.sum_le_sum fun i hi ↦ hcmin (x i) (Finset.mem_filter.mp hi).2)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ hc.1 _)

private lemma hammingNorm_le_of_satisfiesASCost {U V X : Type*} [Finite X] [DecidableEq X]
    [Zero X] {P Q : PMF (U × V)} {c : X → ℝ} (hc : IsZeroCostFn c) {c_min : ℝ}
    (hcmin0 : 0 < c_min) (hcmin : ∀ x : X, x ≠ 0 → c_min ≤ c x) {n : ℕ} {C : ℝ}
    {enc : (Fin n → U) → (Fin n → X)} (hAS : SatisfiesASCost P Q c C enc)
    {u : Fin n → U} (hu : PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) u ≠ 0 ∨
      PMF.pi (fun _ : Fin n ↦ Q.map Prod.fst) u ≠ 0) :
    hammingNorm (enc u) ≤ min ⌊C / c_min⌋₊ n := by
  have _ := Fintype.ofFinite X
  refine le_min (Nat.le_floor ?_) (by simpa using hammingNorm_le_card_fintype (x := enc u))
  exact (le_div_iff₀ hcmin0).mpr ((mul_comm (hammingNorm (enc u) : ℝ) c_min).symm ▸
    (mul_hammingNorm_le_blockCost hc hcmin (enc u)).trans
      ((satisfiesASCost_def P Q c C enc).mp hAS u hu))

private lemma tendsto_min_floor_div {C : ℕ → ℝ} (hC : IsSublinearCostSeq C) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ ((min ⌊C n / a⌋₊ n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  rw [isSublinearCostSeq_def] at hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_div] using hC.2.2.div_const a)
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hle : ((min ⌊C n / a⌋₊ n : ℕ) : ℝ) ≤ C n / a := by
    refine le_trans ?_ (Nat.floor_le (div_nonneg (hC.1 n) ha.le))
    exact_mod_cast Nat.min_le_left _ _
  exact (div_le_div_of_nonneg_right hle hn.le).trans_eq (div_right_comm _ _ _)

private lemma le_ofReal_of_forall_ofReal_lt {θ : ℝ≥0∞} {D : ℝ}
    (h : ∀ θ' : ℝ, ENNReal.ofReal θ' < θ → θ' ≤ D) : θ ≤ ENNReal.ofReal D := by
  by_contra hnot
  push Not at hnot
  by_cases hθ_top : θ = ⊤
  · exact (not_le_of_gt (by linarith : D < D + 1)) (h (D + 1) (hθ_top ▸ ENNReal.ofReal_lt_top))
  have hθ_pos := ENNReal.toReal_pos (zero_le.trans_lt hnot).ne' hθ_top
  have hθ_eq := ENNReal.ofReal_toReal hθ_top
  have hD_lt : D < θ.toReal := (ENNReal.ofReal_lt_ofReal_iff hθ_pos).mp (by rwa [hθ_eq])
  linarith [h ((D + θ.toReal) / 2)
    (((ENNReal.ofReal_lt_ofReal_iff hθ_pos).mpr (by linarith)).trans_eq hθ_eq)]

private lemma pmf_measureReal_eq_sum_filter {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (s : Finset α) :
    p.toMeasure.real (s : Set α) = ∑ a ∈ s, (p a).toReal := by
  rw [measureReal_def, ← MeasureTheory.sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

end Helpers

/-! ### 3. Case 1: Partially-connected channels (`HasZeroErrorInputPair`) -/

section Case1

/-- **Theorem 2, Case 1 achievability**: for a partially-connected DMC
(`HasZeroErrorInputPair Γ`), full-support `Q`, zero-cost function `c`, and sublinear block-cost
sequence `C`, `exponentE1 P Q` is achievable under almost-sure cost constraints `{C n}` for
every `ε ≥ 0`, via zero-padding Han's scheme over the first `min ⌊C n / maxCost c⌋₊ n` channel
uses. -/
theorem strCost_case1_achievable {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Zero X]
    [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    (hconn : HasZeroErrorInputPair Γ) {c : X → ℝ} (hc : IsZeroCostFn c) {C : ℕ → ℝ}
    (hC : IsSublinearCostSeq C) {ε : ℝ} (hε : 0 ≤ ε) :
    exponentE1 P Q ≤ steinExponentStrCost P Q Γ c C ε := by
  rw [hasZeroErrorInputPair_def] at hconn
  obtain ⟨x₀, x₁, yStar, hx₀, hx₁⟩ := hconn
  have hne : x₀ ≠ x₁ := fun heq ↦ hx₀.ne' (heq ▸ hx₁)
  have _ : Nontrivial X := ⟨⟨x₀, x₁, hne⟩⟩
  have hcmax_pos : 0 < maxCost c := maxCost_pos hc
  have hC_sub := (isSublinearCostSeq_def C).mp hC
  let k_use : ℕ → ℕ := fun n ↦ min ⌊C n / maxCost c⌋₊ n
  have hk_tend : Tendsto k_use atTop atTop := Filter.tendsto_atTop.mpr fun M ↦ by
    filter_upwards [eventually_ge_atTop M,
      hC_sub.2.1.eventually (Ici_mem_atTop ((M : ℝ) * maxCost c))] with n hnM hCn
    exact le_min (Nat.le_floor ((le_div_iff₀ hcmax_pos).mpr hCn)) hnM
  by_contra hlt
  push Not at hlt
  obtain ⟨θ, hs, hE⟩ := exists_between hlt
  have hθ0 : 0 < θ := lt_of_le_of_lt zero_le hs
  obtain ⟨_, S, hrate⟩ := (isSublinAchievable_def P Q Γ k_use ε θ).mp
    (sublin_case1_achievable P Q hQ Γ x₀ x₁ yStar hx₀ hx₁ k_use hk_tend hε hθ0 hE)
  let S' : ∀ n : ℕ, DetectionScheme U V X Y n n :=
    fun n ↦ padDetectionScheme (Nat.min_le_right _ _) (S n)
  have hAS : ∀ n : ℕ, SatisfiesASCost P Q c (C n) (S' n).encode := fun n ↦
    (satisfiesASCost_def P Q c (C n) (S' n).encode).mpr fun u _ ↦ by
      rw [blockCost_padDetectionScheme ((((isZeroCostFn_def c).mp hc).2 0).mpr rfl),
        blockCost_def]
      calc
        ∑ j : Fin (k_use n), c ((S n).encode u j)
          ≤ ∑ _j : Fin (k_use n), maxCost c := Finset.sum_le_sum fun j _ ↦ le_maxCost c _
        _ = (k_use n : ℝ) * maxCost c := by simp
        _ ≤ (⌊C n / maxCost c⌋₊ : ℝ) * maxCost c := mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.min_le_left _ _) hcmax_pos.le
        _ ≤ (C n / maxCost c) * maxCost c := mul_le_mul_of_nonneg_right
              (Nat.floor_le (div_nonneg (hC_sub.1 n) hcmax_pos.le)) hcmax_pos.le
        _ = C n := div_mul_cancel₀ _ hcmax_pos.ne'
  have hrate' : IsRateAchieved (fun n ↦ typeIError P Γ (S' n))
      (fun n ↦ typeIIError Q Γ (S' n)) ε θ := by
    simpa only [S', typeIError_def, typeIIError_def, jointErrorProb_padDetectionScheme]
      using hrate
  exact not_le_of_gt hs (by
    rw [steinExponentStrCost_def]
    exact le_sSup ((isStrCostAchievable_def P Q Γ c C ε θ).mpr ⟨hθ0, S', hAS, hrate'⟩))

/-- **Theorem 2, Case 1 converse** (Appendix C): for a partially-connected DMC
(`HasZeroErrorInputPair Γ`), full-support `Q`, zero-cost function `c`, and sublinear block-cost
sequence `C`, `steinExponentStrCost P Q Γ c C ε ≤ exponentE1 P Q` for every `ε < 1`. -/
theorem strCost_case1_converse {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Zero X]
    [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    (hconn : HasZeroErrorInputPair Γ) {c : X → ℝ} (hc : IsZeroCostFn c) {C : ℕ → ℝ}
    (hC : IsSublinearCostSeq C) {ε : ℝ} (hε : ε < 1) :
    steinExponentStrCost P Q Γ c C ε ≤ exponentE1 P Q := by
  classical
  have _ := Fintype.ofFinite X
  rw [hasZeroErrorInputPair_def] at hconn
  obtain ⟨x₀, x₁, yStar, hx₀, hx₁⟩ := hconn
  have hne : x₀ ≠ x₁ := fun heq ↦ hx₀.ne' (heq ▸ hx₁)
  have _ : Nontrivial X := ⟨⟨x₀, x₁, hne⟩⟩
  have hX2 : 2 ≤ Fintype.card X := by have := Fintype.one_lt_card (α := X); omega
  obtain ⟨c_min, hcmin0, hcmin⟩ := exists_min_nonzero_cost hc
  let r : ℕ → ℕ := fun n ↦ min ⌊C n / c_min⌋₊ n
  let C_set : ∀ n : ℕ, Finset (Fin n → X) :=
    fun n ↦ Finset.univ.filter fun x : Fin n → X ↦ hammingNorm x ≤ r n
  have hC_ne : ∀ n : ℕ, (C_set n).Nonempty := fun n ↦
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hr_tend : Tendsto (fun n : ℕ ↦ (r n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    dsimp only [r]; exact tendsto_min_floor_div hC hcmin0
  have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by positivity
  have hbound_pos : 0 < 1 - 1 / (Fintype.card X : ℝ) := by
    have hle : 1 / (Fintype.card X : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hX2)
    linarith
  have hqary_tend : Tendsto (fun n : ℕ ↦ Real.qaryEntropy (Fintype.card X) ((r n : ℝ) / n))
      atTop (𝓝 0) := by
    rw [← Real.qaryEntropy_zero (Fintype.card X)]
    exact (Real.qaryEntropy_continuous.tendsto 0).comp hr_tend
  have hC_growth : Tendsto (fun n : ℕ ↦ Real.log ((C_set n).card : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hqary_tend
      (Eventually.of_forall fun n ↦ ?_) ?_
    · have h1 : (1 : ℝ) ≤ ((C_set n).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (hC_ne n)
      exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 1, hr_tend.eventually (ge_mem_nhds hbound_pos)] with
        n hn1 hr_le
      have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hcard_le := card_hammingNorm_le_exp_qaryEntropy X hX2 hn1 hr_le
      have hlog_le : Real.log ((C_set n).card : ℝ) ≤
          (n : ℝ) * Real.qaryEntropy (Fintype.card X) ((r n : ℝ) / n) := by
        have hpos : (0 : ℝ) < ((C_set n).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (hC_ne n)
        exact (Real.log_le_log hpos hcard_le).trans_eq (Real.log_exp _)
      exact (div_le_iff₀ hn).mpr (by linarith)
  rw [steinExponentStrCost_def]
  refine sSup_le fun θ hθ ↦ ?_
  obtain ⟨_, S, hAS, hrate⟩ := (isStrCostAchievable_def P Q Γ c C ε θ).mp hθ
  refine subexp_factor_converse P Q hQ Γ (fun n ↦ n) C_set hC_ne hC_growth S
    (fun n u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hammingNorm_le_of_satisfiesASCost hc hcmin0 hcmin (hAS n) hu⟩)
    hε hrate

/-- **Theorem 2, Case 1** (`\label{thm:resources}`, `\eqref{th3}`): for a partially-connected DMC
(`HasZeroErrorInputPair Γ`), full-support `Q`, zero-cost function `c`, and sublinear block-cost
sequence `C`, `steinExponentStrCost P Q Γ c C ε = exponentE1 P Q` for every `ε ∈ [0, 1)`. -/
theorem thm_resources_case1 {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Zero X]
    [Fintype Y] (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    (hconn : HasZeroErrorInputPair Γ) {c : X → ℝ} (hc : IsZeroCostFn c) {C : ℕ → ℝ}
    (hC : IsSublinearCostSeq C) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    steinExponentStrCost P Q Γ c C ε = exponentE1 P Q :=
  le_antisymm (strCost_case1_converse P Q hQ Γ hconn hc hC hε1)
    (strCost_case1_achievable P Q hQ Γ hconn hc hC hε0)

end Case1

/-! ### 4. Case 2: Fully-connected channels (`¬ HasZeroErrorInputPair`) -/

section Case2

/-- **Theorem 2, Case 2 general achievability**: for any `P, Q : PMF (U × V)` (even without
support inclusion), any DMC `Γ`, zero-cost function `c`, and nonnegative cost sequence `C`,
`D(P_V ‖ Q_V) ≤ steinExponentStrCost P Q Γ c C ε` for every `ε ≥ 0`, via `k = 0` padding of the
local `V`-marginal test. -/
theorem strCost_case2_achievable_general {U V X Y : Type*} [Fintype U] [Fintype V] [Zero X]
    [Fintype Y] (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y) {c : X → ℝ} (hc : IsZeroCostFn c)
    {C : ℕ → ℝ} (hC : ∀ n : ℕ, 0 ≤ C n) {ε : ℝ} (hε : 0 ≤ ε) :
    (let _ : MeasurableSpace V := ⊤
     InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure) ≤
      steinExponentStrCost P Q Γ c C ε := by
  let _ : MeasurableSpace V := ⊤
  dsimp only
  by_contra hlt
  push Not at hlt
  obtain ⟨θ, hs, hkl⟩ := exists_between hlt
  have hθ0 : 0 < θ := lt_of_le_of_lt zero_le hs
  obtain ⟨_, S, hrate⟩ := (isSublinAchievable_def P Q Γ (fun _ ↦ 0) ε θ).mp
    (sublin_case2_achievable_general P Q Γ (fun _ ↦ 0) hε hθ0 hkl)
  let S' : ∀ n : ℕ, DetectionScheme U V X Y n n :=
    fun n ↦ padDetectionScheme (Nat.zero_le n) (S n)
  have hAS : ∀ n : ℕ, SatisfiesASCost P Q c (C n) (S' n).encode := fun n ↦
    (satisfiesASCost_def P Q c (C n) (S' n).encode).mpr fun u _ ↦ by
      rw [blockCost_padDetectionScheme ((((isZeroCostFn_def c).mp hc).2 0).mpr rfl),
        blockCost_def]
      simpa using hC n
  have hrate' : IsRateAchieved (fun n ↦ typeIError P Γ (S' n))
      (fun n ↦ typeIIError Q Γ (S' n)) ε θ := by
    simpa only [S', typeIError_def, typeIIError_def, jointErrorProb_padDetectionScheme]
      using hrate
  exact not_le_of_gt hs (by
    rw [steinExponentStrCost_def]
    exact le_sSup ((isStrCostAchievable_def P Q Γ c C ε θ).mpr ⟨hθ0, S', hAS, hrate'⟩))

private lemma subsingleton_strCost_case2_converse {U V X Y : Type*} [Fintype U] [Fintype V]
    [Zero X] [Subsingleton X] [Fintype Y] (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y)
    (S : ∀ n : ℕ, DetectionScheme U V X Y n n) {ε : ℝ} (hε : ε < 1) {θ : ℝ≥0∞}
    (hach : IsRateAchieved (fun n ↦ typeIError P Γ (S n))
      (fun n ↦ typeIIError Q Γ (S n)) ε θ) :
    (let _ : MeasurableSpace V := ⊤
     θ ≤ InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure) := by
  classical
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let _ : ∀ n : ℕ, MeasurableSpace (Fin n → Y) := fun _ ↦ ⊤
  let _ : ∀ n : ℕ, MeasurableSingletonClass (Fin n → Y) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  dsimp only
  by_cases hkl_top :
      InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure = ⊤
  · rw [hkl_top]; exact le_top
  let K0 (n : ℕ) : DiscreteChannel (Fin n → V) (Fin n → Y) :=
    fun _ ↦ dmcExtend n Γ (fun _ ↦ 0)
  let A (n : ℕ) : Set ((Fin n → V) × (Fin n → Y)) := {zy | (S n).decode zy.1 zy.2 = 0}
  have hA : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦ (Set.toFinite (A n)).measurableSet
  have hjoint (R : PMF (U × V)) (n : ℕ) (t : Fin 2) :
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ R.map Prod.snd) (K0 n)).toMeasure.real
          {zy | (S n).decode zy.1 zy.2 = t} = jointErrorProb R Γ (S n) t := by
    rw [show {zy : (Fin n → V) × (Fin n → Y) | (S n).decode zy.1 zy.2 = t} =
        ((Finset.univ.filter fun zy : (Fin n → V) × (Fin n → Y) ↦
          (S n).decode zy.1 zy.2 = t : Finset _) : Set _) from by ext ⟨_, _⟩; simp,
      pmf_measureReal_eq_sum_filter, Finset.sum_filter, Fintype.sum_prod_type, jointErrorProb_def]
    conv_rhs => rw [Finset.sum_comm]; arg 2; ext v; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases ht : (S n).decode v y = t
    · simp only [ht, ↓reduceIte, channelJointPMF_apply, ENNReal.toReal_mul,
        ← sum_pi_prod_snd_cost R n v, Finset.sum_mul, K0]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [Subsingleton.elim ((S n).encode u) (fun _ ↦ 0)]
    · simp [ht]
  have hlevel : Filter.limsup (fun n : ℕ ↦
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ P.map Prod.snd) (K0 n)).toMeasure.real (A n)ᶜ)
      atTop ≤ ε := by
    have hα : ∀ n : ℕ,
        (channelJointPMF (PMF.pi fun _ : Fin n ↦ P.map Prod.snd) (K0 n)).toMeasure.real (A n)ᶜ =
          typeIError P Γ (S n) := fun n ↦ by
      have hcompl : (A n)ᶜ = {zy : (Fin n → V) × (Fin n → Y) | (S n).decode zy.1 zy.2 = 1} := by
        ext ⟨v, y⟩
        simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq]
        generalize (S n).decode v y = d
        fin_cases d <;> simp
      rw [hcompl, hjoint P n 1, typeIError_def]
    simp_rw [hα]
    exact ((isRateAchieved_def _ _ _ _).mp hach).1
  have hach_iff := (isRateAchieved_iff (fun n ↦ typeIIError_nonneg Q Γ (S n))
    (fun n ↦ typeIIError_le_one Q Γ (S n))).mp hach
  have hθ_le : ∀ θ' : ℝ, ENNReal.ofReal θ' < θ →
      θ' ≤ (InformationTheory.klDiv (P.map Prod.snd).toMeasure
        (Q.map Prod.snd).toMeasure).toReal := fun θ' hθ' ↦ by
    refine Statistics.stein_randomized_converse_exponent (P.map Prod.snd) (Q.map Prod.snd) K0
      hkl_top A hA hε hlevel ?_
    filter_upwards [hach_iff.2 θ' hθ'] with n hnβ
    rw [hjoint Q n 0, ← typeIIError_def]
    exact hnβ
  rw [← ENNReal.ofReal_toReal hkl_top]
  exact le_ofReal_of_forall_ofReal_lt hθ_le

private lemma nontrivial_strCost_case2_converse {U V X Y : Type*} [Fintype U] [Fintype V]
    [Finite X] [Zero X] [Nontrivial X] [Fintype Y] (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y)
    (hconn : ¬ HasZeroErrorInputPair Γ) {c : X → ℝ} (hc : IsZeroCostFn c) {C : ℕ → ℝ}
    (hC : IsSublinearCostSeq C) (S : ∀ n : ℕ, DetectionScheme U V X Y n n)
    (hAS : ∀ n : ℕ, SatisfiesASCost P Q c (C n) (S n).encode) {ε : ℝ} (hε : ε < 1) {θ : ℝ≥0∞}
    (hach : IsRateAchieved (fun n ↦ typeIError P Γ (S n))
      (fun n ↦ typeIIError Q Γ (S n)) ε θ) :
    (let _ : MeasurableSpace V := ⊤
     θ ≤ InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure) := by
  classical
  have _ := Fintype.ofFinite X
  let _ : MeasurableSpace V := ⊤
  let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let _ : ∀ n : ℕ, MeasurableSpace (Fin n → Y) := fun _ ↦ ⊤
  let _ : ∀ n : ℕ, MeasurableSingletonClass (Fin n → Y) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  dsimp only
  by_cases hkl_top :
      InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure = ⊤
  · rw [hkl_top]; exact le_top
  obtain ⟨c_min, hcmin0, hcmin⟩ := exists_min_nonzero_cost hc
  let k' : ℕ → ℕ := fun n ↦ min ⌊C n / c_min⌋₊ n
  have hk'_div : Tendsto (fun n : ℕ ↦ (k' n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    dsimp only [k']; exact tendsto_min_floor_div hC hcmin0
  obtain ⟨y0, hy0⟩ := (Γ 0).support_nonempty
  have hy0_pos : 0 < Γ 0 y0 := pos_iff_ne_zero.mpr (((Γ 0).mem_support_iff y0).mp hy0)
  let Y_reach : Finset Y := Finset.univ.filter fun y : Y ↦ ∀ x : X, 0 < Γ x y
  have hy0_mem : y0 ∈ Y_reach :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ y0,
      ((not_hasZeroErrorInputPair_iff Γ).mp hconn y0).resolve_right fun hz ↦ hy0_pos.ne' (hz 0)⟩
  let T : Finset (X × X × Y) := Finset.univ ×ˢ (Finset.univ ×ˢ Y_reach)
  have hT_ne : T.Nonempty := ⟨(0, 0, y0), Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_product.mpr ⟨Finset.mem_univ _, hy0_mem⟩⟩⟩
  let γ_Q : ℝ := T.inf' hT_ne fun t ↦ (Γ t.1 t.2.2).toReal / (Γ t.2.1 t.2.2).toReal
  have hγ_pos : 0 < γ_Q := by
    obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_inf' hT_ne fun t : X × X × Y ↦
      (Γ t.1 t.2.2).toReal / (Γ t.2.1 t.2.2).toReal
    dsimp only [γ_Q]
    rw [heq]
    have hy_mem : t.2.2 ∈ Y_reach := (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2
    have hy_all := (Finset.mem_filter.mp hy_mem).2
    exact div_pos (ENNReal.toReal_pos (hy_all t.1).ne' ((Γ t.1).apply_ne_top t.2.2))
      (ENNReal.toReal_pos (hy_all t.2.1).ne' ((Γ t.2.1).apply_ne_top t.2.2))
  have hγ_le_one : γ_Q ≤ 1 := by
    have h00 : (0, 0, y0) ∈ T := Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, hy0_mem⟩⟩
    have hle := Finset.inf'_le (fun t : X × X × Y ↦ (Γ t.1 t.2.2).toReal / (Γ t.2.1 t.2.2).toReal)
      h00
    have hy0_ne : (Γ 0 y0).toReal ≠ 0 :=
      (ENNReal.toReal_pos hy0_pos.ne' ((Γ 0).apply_ne_top y0)).ne'
    simpa [div_self hy0_ne] using hle
  have hγ_mul : ∀ (x₁ x₂ : X) {y : Y}, y ∈ Y_reach →
      γ_Q * (Γ x₂ y).toReal ≤ (Γ x₁ y).toReal := fun x₁ x₂ y hy ↦ by
    have hmem : (x₁, x₂, y) ∈ T := Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, hy⟩⟩
    have hle := Finset.inf'_le (fun t : X × X × Y ↦ (Γ t.1 t.2.2).toReal / (Γ t.2.1 t.2.2).toReal)
      hmem
    have hy_pos : 0 < (Γ x₂ y).toReal :=
      ENNReal.toReal_pos ((Finset.mem_filter.mp hy).2 x₂).ne' ((Γ x₂).apply_ne_top y)
    exact (le_div_iff₀ hy_pos).mp hle
  have hy_not_reach : ∀ {y : Y}, y ∉ Y_reach → ∀ x : X, Γ x y = 0 := fun {y} hy ↦ by
    rcases (not_hasZeroErrorInputPair_iff Γ).mp hconn y with hpos | hzero
    · exact False.elim (hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hpos⟩))
    · exact hzero
  have hdmc_ratio : ∀ {n : ℕ} {x₁ x₂ : Fin n → X} (hx₁ : hammingNorm x₁ ≤ k' n)
      (hx₂ : hammingNorm x₂ ≤ k' n) (y : Fin n → Y),
      γ_Q ^ (2 * k' n) * (dmcExtend n Γ x₂ y).toReal ≤ (dmcExtend n Γ x₁ y).toReal := by
    intro n x₁ x₂ hx₁ hx₂ y
    by_cases hy_all : ∀ i : Fin n, y i ∈ Y_reach
    · let S_diff : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x₁ i ≠ x₂ i
      have hS_sub : S_diff ⊆
          (Finset.univ.filter fun i : Fin n ↦ x₁ i ≠ 0) ∪
          (Finset.univ.filter fun i : Fin n ↦ x₂ i ≠ 0) := by
        intro i hi
        simp only [S_diff, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hi
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
        by_cases h1 : x₁ i = 0
        · exact Or.inr (fun h2 ↦ hi (h1.trans h2.symm))
        · exact Or.inl h1
      have hS_card : S_diff.card ≤ 2 * k' n := by
        have h1 := (Finset.card_le_card hS_sub).trans (Finset.card_union_le _ _)
        change S_diff.card ≤ hammingNorm x₁ + hammingNorm x₂ at h1
        omega
      have hpow : γ_Q ^ (2 * k' n) ≤ γ_Q ^ S_diff.card :=
        pow_le_pow_of_le_one hγ_pos.le hγ_le_one hS_card
      have hsplit1 : (dmcExtend n Γ x₁ y).toReal =
          (∏ i ∈ S_diff, (Γ (x₁ i) (y i)).toReal) *
          (∏ i ∈ S_diffᶜ, (Γ (x₁ i) (y i)).toReal) := by
        rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod,
          ← Finset.prod_mul_prod_compl S_diff]
      have hsplit2 : (dmcExtend n Γ x₂ y).toReal =
          (∏ i ∈ S_diff, (Γ (x₂ i) (y i)).toReal) *
          (∏ i ∈ S_diffᶜ, (Γ (x₂ i) (y i)).toReal) := by
        rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod,
          ← Finset.prod_mul_prod_compl S_diff]
      have hcompl_eq :
          (∏ i ∈ S_diffᶜ, (Γ (x₂ i) (y i)).toReal) =
            ∏ i ∈ S_diffᶜ, (Γ (x₁ i) (y i)).toReal :=
        Finset.prod_congr rfl fun i hi ↦ by
          simp only [S_diff, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            not_not] at hi
          rw [hi]
      have hprod_diff :
          γ_Q ^ S_diff.card * (∏ i ∈ S_diff, (Γ (x₂ i) (y i)).toReal) ≤
            ∏ i ∈ S_diff, (Γ (x₁ i) (y i)).toReal := by
        calc
          γ_Q ^ S_diff.card * (∏ i ∈ S_diff, (Γ (x₂ i) (y i)).toReal)
            = (∏ _i ∈ S_diff, γ_Q) * (∏ i ∈ S_diff, (Γ (x₂ i) (y i)).toReal) := by simp
          _ = ∏ i ∈ S_diff, (γ_Q * (Γ (x₂ i) (y i)).toReal) := by
              rw [← Finset.prod_mul_distrib]
          _ ≤ ∏ i ∈ S_diff, (Γ (x₁ i) (y i)).toReal :=
              Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg hγ_pos.le ENNReal.toReal_nonneg)
                fun i _ ↦ hγ_mul (x₁ i) (x₂ i) (hy_all i)
      have hcompl_nn : 0 ≤ ∏ i ∈ S_diffᶜ, (Γ (x₁ i) (y i)).toReal :=
        Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      have hdiff2_nn : 0 ≤ ∏ i ∈ S_diff, (Γ (x₂ i) (y i)).toReal :=
        Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      rw [hsplit1, hsplit2, hcompl_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hpow hdiff2_nn).trans hprod_diff) hcompl_nn
    · push Not at hy_all
      obtain ⟨i, hi⟩ := hy_all
      have hz1 : (dmcExtend n Γ x₁ y).toReal = 0 := by
        rw [dmcExtend_apply, PMF.pi_apply,
          Finset.prod_eq_zero (Finset.mem_univ i) (hy_not_reach hi (x₁ i)), ENNReal.toReal_zero]
      have hz2 : (dmcExtend n Γ x₂ y).toReal = 0 := by
        rw [dmcExtend_apply, PMF.pi_apply,
          Finset.prod_eq_zero (Finset.mem_univ i) (hy_not_reach hi (x₂ i)), ENNReal.toReal_zero]
      rw [hz1, hz2, mul_zero]
  let P_V : PMF V := P.map Prod.snd
  let Q_V : PMF V := Q.map Prod.snd
  let condU (n : ℕ) (v : Fin n → V) (hv : PMF.pi (fun _ : Fin n ↦ P_V) v ≠ 0) :
      PMF (Fin n → U) :=
    let pV : ℝ := (PMF.pi (fun _ : Fin n ↦ P_V) v).toReal
    have hpV_pos : 0 < pV := ENNReal.toReal_pos hv ((PMF.pi _).apply_ne_top v)
    let condDist : (Fin n → U) → ℝ :=
      fun u ↦ (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal / pV
    have hcond_prob : IsProbDist condDist :=
      ⟨fun _ ↦ div_nonneg ENNReal.toReal_nonneg hpV_pos.le, by
        dsimp only [condDist]
        rw [← Finset.sum_div, sum_pi_prod_snd_cost P n v, div_self hpV_pos.ne']⟩
    hcond_prob.toPMF
  have hcondU_toReal : ∀ (n : ℕ) (v : Fin n → V)
      (hv : PMF.pi (fun _ : Fin n ↦ P_V) v ≠ 0) (u : Fin n → U),
      (condU n v hv u).toReal =
        (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal /
          (PMF.pi (fun _ : Fin n ↦ P_V) v).toReal := fun n v hv u ↦
    IsProbDist.toReal_toPMF_apply _ u
  let K_H0 (n : ℕ) : DiscreteChannel (Fin n → V) (Fin n → Y) := fun v ↦
    if hv : PMF.pi (fun _ : Fin n ↦ P_V) v ≠ 0 then
      (condU n v hv).bind fun u ↦ dmcExtend n Γ ((S n).encode u)
    else dmcExtend n Γ (fun _ ↦ 0)
  have hK_H0_P : ∀ (n : ℕ) (v : Fin n → V) (y : Fin n → Y),
      (PMF.pi (fun _ : Fin n ↦ P_V) v).toReal * (K_H0 n v y).toReal =
        ∑ u : Fin n → U,
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal *
            (dmcExtend n Γ ((S n).encode u) y).toReal := fun n v y ↦ by
    by_cases hv : PMF.pi (fun _ : Fin n ↦ P_V) v ≠ 0
    · have hpV_ne : (PMF.pi (fun _ : Fin n ↦ P_V) v).toReal ≠ 0 :=
        (ENNReal.toReal_pos hv ((PMF.pi _).apply_ne_top v)).ne'
      have hbind : (K_H0 n v y).toReal =
          ∑ u : Fin n → U,
            ((PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal /
              (PMF.pi (fun _ : Fin n ↦ P_V) v).toReal) *
            (dmcExtend n Γ ((S n).encode u) y).toReal := by
        dsimp only [K_H0]
        split_ifs
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun u _ ↦
          ENNReal.mul_ne_top ((condU n v hv).apply_ne_top u) ((dmcExtend n Γ _).apply_ne_top y)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [ENNReal.toReal_mul, hcondU_toReal n v hv u]
      rw [hbind, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← mul_assoc, mul_div_cancel₀ _ hpV_ne]
    · push Not at hv
      have hpV0 : (PMF.pi (fun _ : Fin n ↦ P_V) v).toReal = 0 := by simp [hv]
      have hsum0 : ∑ u : Fin n → U,
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal = 0 := by
        rw [sum_pi_prod_snd_cost P n v, hpV0]
      have hu0 : ∀ u : Fin n → U,
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u i, v i)).toReal = 0 := fun u ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hsum0 u
          (Finset.mem_univ u)
      rw [hpV0, zero_mul]
      exact (Finset.sum_eq_zero fun u _ ↦ by rw [hu0 u, zero_mul]).symm
  have hK_H0_Q : ∀ (n : ℕ) (v : Fin n → V) (y : Fin n → Y),
      γ_Q ^ (2 * k' n) * ((PMF.pi (fun _ : Fin n ↦ Q_V) v).toReal * (K_H0 n v y).toReal) ≤
        ∑ u : Fin n → U,
          (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u i, v i)).toReal *
            (dmcExtend n Γ ((S n).encode u) y).toReal := fun n v y ↦ by
    have hnorm_Q : ∀ {u₁ : Fin n → U},
        (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u₁ i, v i)).toReal ≠ 0 →
        hammingNorm ((S n).encode u₁) ≤ k' n := fun {u₁} hne ↦ by
      have hne_enn : PMF.pi (fun _ : Fin n ↦ Q) (fun i ↦ (u₁ i, v i)) ≠ 0 := fun hz ↦
        hne (by simp [hz])
      exact hammingNorm_le_of_satisfiesASCost hc hcmin0 hcmin (hAS n)
        (Or.inr (pi_fst_ne_zero_of_pi_prod_ne_zero Q hne_enn))
    by_cases hv : PMF.pi (fun _ : Fin n ↦ P_V) v ≠ 0
    · have hnorm_P : ∀ {u₂ : Fin n → U},
          (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u₂ i, v i)).toReal ≠ 0 →
          hammingNorm ((S n).encode u₂) ≤ k' n := fun {u₂} hne ↦ by
        have hne_enn : PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (u₂ i, v i)) ≠ 0 := fun hz ↦
          hne (by simp [hz])
        exact hammingNorm_le_of_satisfiesASCost hc hcmin0 hcmin (hAS n)
          (Or.inl (pi_fst_ne_zero_of_pi_prod_ne_zero P hne_enn))
      have hbind : (K_H0 n v y).toReal =
          ∑ u₂ : Fin n → U, (condU n v hv u₂).toReal *
            (dmcExtend n Γ ((S n).encode u₂) y).toReal := by
        dsimp only [K_H0]
        split_ifs
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun u _ ↦
          ENNReal.mul_ne_top ((condU n v hv).apply_ne_top u) ((dmcExtend n Γ _).apply_ne_top y)]
        exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
      rw [← sum_pi_prod_snd_cost Q n v, hbind, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun u₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      have hsum_cond : (∑ u₂ : Fin n → U, (condU n v hv u₂).toReal) = 1 :=
        (condU n v hv).sum_toReal_eq_one
      calc
        ∑ u₂ : Fin n → U, γ_Q ^ (2 * k' n) *
            ((PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u₁ i, v i)).toReal *
              ((condU n v hv u₂).toReal * (dmcExtend n Γ ((S n).encode u₂) y).toReal))
          ≤ ∑ u₂ : Fin n → U,
              (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u₁ i, v i)).toReal *
                ((condU n v hv u₂).toReal * (dmcExtend n Γ ((S n).encode u₁) y).toReal) := by
            refine Finset.sum_le_sum fun u₂ _ ↦ ?_
            by_cases hq1 : (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u₁ i, v i)).toReal = 0
            · rw [hq1, zero_mul, zero_mul, mul_zero]
            · by_cases hp2 : (PMF.pi (fun _ : Fin n ↦ P) fun i ↦ (u₂ i, v i)).toReal = 0
              · have hc0 : (condU n v hv u₂).toReal = 0 := by
                  rw [hcondU_toReal n v hv u₂, hp2, zero_div]
                rw [hc0, zero_mul, mul_zero, mul_zero]
                positivity
              · have hrat := hdmc_ratio (hnorm_Q hq1) (hnorm_P hp2) y
                have hfac_nn : 0 ≤ (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u₁ i, v i)).toReal *
                    (condU n v hv u₂).toReal :=
                  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
                calc
                  γ_Q ^ (2 * k' n) *
                      ((PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u₁ i, v i)).toReal *
                        ((condU n v hv u₂).toReal * (dmcExtend n Γ ((S n).encode u₂) y).toReal))
                    = ((PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u₁ i, v i)).toReal *
                        (condU n v hv u₂).toReal) *
                        (γ_Q ^ (2 * k' n) * (dmcExtend n Γ ((S n).encode u₂) y).toReal) := by
                      ring
                  _ ≤ ((PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u₁ i, v i)).toReal *
                        (condU n v hv u₂).toReal) *
                        (dmcExtend n Γ ((S n).encode u₁) y).toReal :=
                      mul_le_mul_of_nonneg_left hrat hfac_nn
                  _ = (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u₁ i, v i)).toReal *
                        ((condU n v hv u₂).toReal * (dmcExtend n Γ ((S n).encode u₁) y).toReal) :=
                      by ring
        _ = (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u₁ i, v i)).toReal *
              (dmcExtend n Γ ((S n).encode u₁) y).toReal := by
            simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, hsum_cond, mul_one]
    · have hK0 : K_H0 n v y = dmcExtend n Γ (fun _ ↦ 0) y := by
        dsimp only [K_H0]
        split_ifs
        rfl
      rw [hK0, ← sum_pi_prod_snd_cost Q n v, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun u₁ _ ↦ ?_
      by_cases hq1 : (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u₁ i, v i)).toReal = 0
      · rw [hq1, zero_mul, mul_zero]
        positivity
      · have hrat := hdmc_ratio (hnorm_Q hq1)
          (by simp [hammingNorm] : hammingNorm (fun _ : Fin n ↦ (0 : X)) ≤ k' n) y
        calc
          γ_Q ^ (2 * k' n) *
              ((PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u₁ i, v i)).toReal *
                (dmcExtend n Γ (fun _ ↦ 0) y).toReal)
            = (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u₁ i, v i)).toReal *
                (γ_Q ^ (2 * k' n) * (dmcExtend n Γ (fun _ ↦ 0) y).toReal) := by ring
          _ ≤ (PMF.pi (fun _ : Fin n ↦ Q) fun i ↦ (u₁ i, v i)).toReal *
                (dmcExtend n Γ ((S n).encode u₁) y).toReal :=
              mul_le_mul_of_nonneg_left hrat ENNReal.toReal_nonneg
  let A (n : ℕ) : Set ((Fin n → V) × (Fin n → Y)) := {zy | (S n).decode zy.1 zy.2 = 0}
  have hA : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦ (Set.toFinite (A n)).measurableSet
  have hjoint_eq : ∀ (R : PMF (U × V)) (n : ℕ) (t : Fin 2),
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ R.map Prod.snd) (K_H0 n)).toMeasure.real
          {zy | (S n).decode zy.1 zy.2 = t} =
        ∑ v : Fin n → V, ∑ y : Fin n → Y,
          if (S n).decode v y = t then
            (PMF.pi (fun _ : Fin n ↦ R.map Prod.snd) v).toReal * (K_H0 n v y).toReal
          else 0 := fun R n t ↦ by
    rw [show {zy : (Fin n → V) × (Fin n → Y) | (S n).decode zy.1 zy.2 = t} =
        ((Finset.univ.filter fun zy : (Fin n → V) × (Fin n → Y) ↦
          (S n).decode zy.1 zy.2 = t : Finset _) : Set _) from by ext ⟨_, _⟩; simp,
      pmf_measureReal_eq_sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp [channelJointPMF_apply, ENNReal.toReal_mul]
  have hP_level : ∀ n : ℕ,
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_V) (K_H0 n)).toMeasure.real (A n)ᶜ =
        typeIError P Γ (S n) := fun n ↦ by
    have hcompl : (A n)ᶜ = {zy : (Fin n → V) × (Fin n → Y) | (S n).decode zy.1 zy.2 = 1} := by
      ext ⟨v, y⟩
      simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq]
      generalize (S n).decode v y = d
      fin_cases d <;> simp
    rw [hcompl, hjoint_eq P n 1, typeIError_def, jointErrorProb_def]
    conv_rhs => rw [Finset.sum_comm]; arg 2; ext v; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases ht : (S n).decode v y = 1
    · simp only [ht, ↓reduceIte]; exact hK_H0_P n v y
    · simp [ht]
  have hlevel : Filter.limsup (fun n : ℕ ↦
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_V) (K_H0 n)).toMeasure.real (A n)ᶜ)
      atTop ≤ ε := by
    simp_rw [hP_level]
    exact ((isRateAchieved_def _ _ _ _).mp hach).1
  have hQ_bound : ∀ n : ℕ,
      γ_Q ^ (2 * k' n) *
        (channelJointPMF (PMF.pi fun _ : Fin n ↦ Q_V) (K_H0 n)).toMeasure.real (A n) ≤
        typeIIError Q Γ (S n) := fun n ↦ by
    rw [show A n = {zy : (Fin n → V) × (Fin n → Y) | (S n).decode zy.1 zy.2 = 0} from rfl,
      hjoint_eq Q n 0, typeIIError_def, jointErrorProb_def, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]; arg 2; ext v; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases ht : (S n).decode v y = 0
    · simp only [ht, ↓reduceIte]; exact hK_H0_Q n v y
    · simp [ht]
  have hach_iff := (isRateAchieved_iff (fun n ↦ typeIIError_nonneg Q Γ (S n))
    (fun n ↦ typeIIError_le_one Q Γ (S n))).mp hach
  have hθ_le : ∀ θ' : ℝ, ENNReal.ofReal θ' < θ →
      θ' ≤ (InformationTheory.klDiv P_V.toMeasure Q_V.toMeasure).toReal := fun θ' hθ' ↦ by
    have hδ_bound : ∀ δ₀ : ℝ, 0 < δ₀ →
        θ' - δ₀ ≤ (InformationTheory.klDiv P_V.toMeasure Q_V.toMeasure).toReal :=
      fun δ₀ hδ₀ ↦ by
      have hk_err : Tendsto (fun n : ℕ ↦ ((2 * k' n : ℝ) * (-Real.log γ_Q)) / (n : ℝ))
          atTop (𝓝 0) := by
        have h0 := ((tendsto_const_nhds (x := (2 : ℝ))).mul hk'_div).mul_const (-Real.log γ_Q)
        rw [mul_zero, zero_mul] at h0
        exact h0.congr fun n ↦ by ring
      have hev_err : ∀ᶠ n : ℕ in atTop,
          (2 * k' n : ℝ) * (-Real.log γ_Q) ≤ (n : ℝ) * δ₀ := by
        filter_upwards [eventually_ge_atTop 1, hk_err.eventually (gt_mem_nhds hδ₀)]
          with n hn1 hn_div
        linarith [(div_lt_iff₀ (Nat.cast_pos.mpr hn1 : (0 : ℝ) < n)).mp hn_div]
      have hev_Q : ∀ᶠ n : ℕ in atTop,
          (channelJointPMF (PMF.pi fun _ : Fin n ↦ Q_V) (K_H0 n)).toMeasure.real (A n) ≤
            Real.exp (-(n : ℝ) * (θ' - δ₀)) := by
        filter_upwards [hach_iff.2 θ' hθ', hev_err] with n hnβ hnerr
        have hpow_pos : 0 < γ_Q ^ (2 * k' n) := pow_pos hγ_pos _
        have hQ_le :
            (channelJointPMF (PMF.pi fun _ : Fin n ↦ Q_V) (K_H0 n)).toMeasure.real (A n) ≤
              (γ_Q ^ (2 * k' n))⁻¹ * typeIIError Q Γ (S n) := by
          rw [inv_mul_eq_div]
          exact (le_div_iff₀ hpow_pos).mpr (by linarith [hQ_bound n])
        have hpow_exp : (γ_Q ^ (2 * k' n))⁻¹ = Real.exp ((2 * k' n : ℝ) * (-Real.log γ_Q)) := by
          rw [← Real.exp_log hpow_pos, Real.log_pow, ← Real.exp_neg]
          congr 1; push_cast; ring
        calc
          (channelJointPMF (PMF.pi fun _ : Fin n ↦ Q_V) (K_H0 n)).toMeasure.real (A n)
            ≤ Real.exp ((2 * k' n : ℝ) * (-Real.log γ_Q)) * typeIIError Q Γ (S n) :=
              hpow_exp ▸ hQ_le
          _ ≤ Real.exp ((2 * k' n : ℝ) * (-Real.log γ_Q)) * Real.exp (-(n : ℝ) * θ') :=
              mul_le_mul_of_nonneg_left hnβ (Real.exp_pos _).le
          _ = Real.exp ((2 * k' n : ℝ) * (-Real.log γ_Q) + -(n : ℝ) * θ') :=
              (Real.exp_add _ _).symm
          _ ≤ Real.exp (-(n : ℝ) * (θ' - δ₀)) := Real.exp_le_exp.mpr (by linarith)
      exact Statistics.stein_randomized_converse_exponent P_V Q_V K_H0 hkl_top A hA hε hlevel
        hev_Q
    by_contra hnot
    push Not at hnot
    have hbad := hδ_bound
      ((θ' - (InformationTheory.klDiv P_V.toMeasure Q_V.toMeasure).toReal) / 2) (by linarith)
    linarith
  rw [← ENNReal.ofReal_toReal hkl_top]
  exact le_ofReal_of_forall_ofReal_lt hθ_le

/-- **Theorem 2, Case 2 converse** (Appendix C,
Figure 3 `\label{fig:HT_derived}`):
for ANY `P, Q : PMF (U × V)` (no support assumption), if `¬ HasZeroErrorInputPair Γ`,
`IsZeroCostFn c`, and `IsSublinearCostSeq C`, then
`steinExponentStrCost P Q Γ c C ε ≤ D(P_V ‖ Q_V)` for every `ε < 1`. -/
theorem strCost_case2_converse {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Zero X]
    [Fintype Y] (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y)
    (hconn : ¬ HasZeroErrorInputPair Γ) {c : X → ℝ} (hc : IsZeroCostFn c) {C : ℕ → ℝ}
    (hC : IsSublinearCostSeq C) {ε : ℝ} (hε : ε < 1) :
    (let _ : MeasurableSpace V := ⊤
     steinExponentStrCost P Q Γ c C ε ≤
       InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure) := by
  let _ : MeasurableSpace V := ⊤
  dsimp only
  rw [steinExponentStrCost_def]
  refine sSup_le fun θ hθ ↦ ?_
  obtain ⟨_, S, hAS, hrate⟩ := (isStrCostAchievable_def P Q Γ c C ε θ).mp hθ
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · exact subsingleton_strCost_case2_converse P Q Γ S hε hrate
  · exact nontrivial_strCost_case2_converse P Q Γ hconn hc hC S hAS hε hrate

/-- **Theorem 2, Case 2** (`\label{thm:resources}`, `\eqref{th3}`): for a fully-connected DMC
(`¬ HasZeroErrorInputPair Γ`), zero-cost function `c`, and sublinear block-cost sequence `C`,
`steinExponentStrCost P Q Γ c C ε = D(P_V ‖ Q_V)` for every `ε ∈ [0, 1)` (without support
assumptions on `P` and `Q`). -/
theorem thm_resources_case2 {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Zero X]
    [Fintype Y] (P Q : PMF (U × V)) (Γ : DiscreteChannel X Y)
    (hconn : ¬ HasZeroErrorInputPair Γ) {c : X → ℝ} (hc : IsZeroCostFn c) {C : ℕ → ℝ}
    (hC : IsSublinearCostSeq C) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (let _ : MeasurableSpace V := ⊤
     steinExponentStrCost P Q Γ c C ε =
       InformationTheory.klDiv (P.map Prod.snd).toMeasure (Q.map Prod.snd).toMeasure) := by
  let _ : MeasurableSpace V := ⊤
  exact le_antisymm (strCost_case2_converse P Q Γ hconn hc hC hε1)
    (strCost_case2_achievable_general P Q Γ hc ((isSublinearCostSeq_def C).mp hC).1 hε0)

end Case2

/-! ### 5. Main equivalence: Theorem 2 (`\label{thm:resources}`, `\eqref{th3}`) -/

section MainTheorem

/-- **Theorem 2** (`\label{thm:resources}`, `\eqref{th3}`): for any DMC `Γ`, full-support `Q`,
zero-cost function `c`, sublinear block-cost sequence `C`, sublinear channel-use sequence `k`, and
Type-I error threshold `ε ∈ [0, 1)`, the optimal Stein exponent under almost-sure sublinear block
cost coincides with the optimal Stein exponent under sublinear channel uses:
`steinExponentStrCost P Q Γ c C ε = steinExponentSublin P Q Γ k ε`. -/
theorem thm_resources {U V X Y : Type*} [Fintype U] [Fintype V] [Finite X] [Zero X] [Fintype Y]
    (P Q : PMF (U × V)) (hQ : ∀ uv : U × V, 0 < Q uv) (Γ : DiscreteChannel X Y)
    {c : X → ℝ} (hc : IsZeroCostFn c) {C : ℕ → ℝ} (hC : IsSublinearCostSeq C)
    (k : ℕ → ℕ) (hk : IsSublinearSeq k) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    steinExponentStrCost P Q Γ c C ε = steinExponentSublin P Q Γ k ε := by
  by_cases hconn : HasZeroErrorInputPair Γ
  · rw [thm_resources_case1 P Q hQ Γ hconn hc hC hε0 hε1,
      thm_sublinear_case1 P Q hQ Γ hconn k hk hε0 hε1]
  · rw [thm_resources_case2 P Q Γ hconn hc hC hε0 hε1,
      thm_sublinear_case2 P Q Γ hconn k hk hε0 hε1]

end MainTheorem

end Papers.arxiv_2601_07989

end
