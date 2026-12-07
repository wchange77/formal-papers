module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyu Hu, Xiaoming Yuan, "SPAP: Structured
   Pruning via Alternating Optimization and Penalty Methods", arXiv:2505.03373 (v1),
   https://arxiv.org/abs/2505.03373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03373.PenaltyMethod

/-!
# Penalty Exactness Analysis, Algorithm 1 Errata, and Convergence Rates (SPAP Section 3.2)

This module formalizes the global optimality theory, finite-`ρ` exactness counterexample,
Algorithm 1 inner-loop threshold witness, zero-loss exactness equivalence, explicit `O(1/ρ)`
feasibility and value-gap rates, finite-threshold exact optimal-solution recovery via hard
rounding, and asymptotic convergence as `ρ → ∞` for Section 3.2 (`\label{sec:penalty}`,
`\eqref{eq:structured-penalty}`, Algorithm 1 `\label{alg:penalty}`) of Hanyu Hu and Xiaoming Yuan,
*"SPAP: Structured Pruning via Alternating Optimization and Penalty Methods"*
(`arXiv:2505.03373v1`).

## Main declarations

- **Penalty optimality and existence**:
  `Papers.arxiv_2505_03373.IsPenaltyOptimal`,
  `Papers.arxiv_2505_03373.isPenaltyOptimal_iff`,
  `Papers.arxiv_2505_03373.exists_isPenaltyOptimal`,
  `Papers.arxiv_2505_03373.penaltyObj_le_relaxed`,
  `Papers.arxiv_2505_03373.penaltyObj_mono`.
- **Counterexamples and source discrepancy witnesses**:
  `Papers.arxiv_2505_03373.penalty_not_exact_counterexample`,
  `Papers.arxiv_2505_03373.sublevelIndices`,
  `Papers.arxiv_2505_03373.penaltyAlg1_top_complement_bug_witness`.
- **Repaired exactness and convergence theorems**:
  `Papers.arxiv_2505_03373.penalty_exact_of_zero_relaxed_value`,
  `Papers.arxiv_2505_03373.penalty_feasibility_violation_bound`,
  `Papers.arxiv_2505_03373.penalty_value_gap_bound`,
  `Papers.arxiv_2505_03373.exists_penalty_threshold_exact_recovery`,
  `Papers.arxiv_2505_03373.tendsto_penaltyValue_atTop`.

## Source correspondence

From `SPAP.tex` (`arXiv:2505.03373v1`):
- Section 3.2 `\eqref{eq:structured-penalty}` & line 261: `IsPenaltyOptimal`,
  `exists_isPenaltyOptimal`, `penalty_not_exact_counterexample`,
  `penalty_exact_of_zero_relaxed_value`, `penalty_feasibility_violation_bound`,
  `penalty_value_gap_bound`, `exists_penalty_threshold_exact_recovery`,
  `tendsto_penaltyValue_atTop`.
- Section 3.2 Algorithm 1 (`\label{alg:penalty}`, lines 330–334): `sublevelIndices`,
  `penaltyAlg1_top_complement_bug_witness`.

## Formalization Notes

1. **`SPAP.tex` line 261 (finite-`ρ` exact penalty claim)**: The text states that for
   sufficiently large `ρ`, `\eqref{eq:structured-penalty}` yields the same optimal solutions as
   `\eqref{eq:structured-relaxed}`. When the relaxed optimal value `v_rel` is strictly positive,
   unrounded `(W_ρ, s_ρ)` violates feasibility for every finite `ρ > 0`
   (`penalty_not_exact_counterexample`); exact unrounded finite-`ρ` equivalence holds for all
   `ρ > 0` whenever `v_rel = 0` (`penalty_exact_of_zero_relaxed_value`), while for general
   `v_rel ≥ 0` any penalty minimizer satisfies explicit `O(1/ρ)` feasibility, hard-rounding, and
   value-gap bounds (`penalty_feasibility_violation_bound`, `penalty_value_gap_bound`,
   `tendsto_penaltyValue_atTop`) and recovers exact optimal solutions of `(3)` and `(4)` after
   hard-rounding and refitting for all `ρ ≥ ρ₀` (`exists_penalty_threshold_exact_recovery`).
2. **`SPAP.tex` lines 330–334 (Algorithm 1 inner loop)**: The pseudocode loops over index `l`
   while testing `score(s_j^{(k)}) ≤ Top_{n-λ}(score(s_j^{(k-1)}))`, which uses out-of-scope
   index `j`, references iteration `k - 1` (undefined at `k = 0`), and tests against the
   `(n - λ)`-th largest value `Top_{n-λ}` (selecting `n - λ` smallest scores—or `λ + 1` scores
   under order-statistic indexing—rather than the `λ` smallest scores of iteration `k`;
   `penaltyAlg1_top_complement_bug_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2505_03373

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace
open PaperLib

section PenaltyOptimalityAndErrata

/-- Global optimality predicate for the penalized optimization problem
`\eqref{eq:structured-penalty}`. -/
def IsPenaltyOptimal {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (lam : ℕ) (ρ : ℝ)
    (W : Matrix m n ℝ) (s : n → ℝ) : Prop :=
  IsRelaxedMask s lam ∧
    ∀ W' : Matrix m n ℝ, ∀ s' : n → ℝ, IsRelaxedMask s' lam →
      penaltyObj X Y ρ W s ≤ penaltyObj X Y ρ W' s'

/-- Unfolded equivalence for `Papers.arxiv_2505_03373.IsPenaltyOptimal`. -/
theorem isPenaltyOptimal_iff {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (lam : ℕ) (ρ : ℝ)
    (W : Matrix m n ℝ) (s : n → ℝ) :
    IsPenaltyOptimal X Y lam ρ W s ↔
      IsRelaxedMask s lam ∧
        ∀ W' : Matrix m n ℝ, ∀ s' : n → ℝ, IsRelaxedMask s' lam →
          penaltyObj X Y ρ W s ≤ penaltyObj X Y ρ W' s' := Iff.rfl

/-- **Unconditional existence of global minimizers for `\eqref{eq:structured-penalty}`**:
for any `X, Y`, `lam ≤ Fintype.card n`, and `ρ ≥ 0`, there exists a binary-mask global minimizer
`(W_ρ, s_ρ)` of `penaltyObj X Y ρ`. -/
theorem exists_isPenaltyOptimal {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) {lam : ℕ} (hlam : lam ≤ Fintype.card n)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ W_ρ : Matrix m n ℝ, ∃ s_ρ : n → ℝ,
      IsPenaltyOptimal X Y lam ρ W_ρ s_ρ ∧ IsBinaryMask s_ρ lam := by
  classical
  let S : Finset (Finset n) := Finset.univ.powersetCard lam
  have hSne : S.Nonempty := by
    obtain ⟨J, _, hJ⟩ := Finset.exists_subset_card_eq (by simpa using hlam : lam ≤ Finset.univ.card)
    exact ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJ⟩⟩
  let Wof : Finset n → Matrix m n ℝ :=
    fun J ↦ penaltyWPinv X Y ρ (maskOfSubset J)
  obtain ⟨J₀, hJ₀mem, hJ₀min⟩ :=
    Finset.exists_min_image S (fun J ↦ penaltyObj X Y ρ (Wof J) (maskOfSubset J)) hSne
  have hJ₀card : J₀.card = lam := (Finset.mem_powersetCard.mp hJ₀mem).2
  refine ⟨Wof J₀, maskOfSubset J₀, ⟨isRelaxedMask_maskOfSubset hJ₀card, ?_⟩,
    isBinaryMask_maskOfSubset hJ₀card⟩
  intro W' s' hs'
  obtain ⟨J', hJ'small⟩ := exists_isSmallestSubset (Optimization.matrixColNormSq W') hlam
  have hJ'mem : J' ∈ S := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J', hJ'small.1⟩
  have hs'_step : penaltyObj X Y ρ W' (maskOfSubset J') ≤ penaltyObj X Y ρ W' s' :=
    isMinOn_penaltyObj_s X Y hρ W' hJ'small hs'
  have hW'_step :
      penaltyObj X Y ρ (Wof J') (maskOfSubset J') ≤
        penaltyObj X Y ρ W' (maskOfSubset J') :=
    isMinOn_penaltyWPinv X Y hρ (fun i ↦ ((isRelaxedMask_maskOfSubset hJ'small.1).1 i).1)
      (Set.mem_univ W')
  exact le_trans (hJ₀min J' hJ'mem) (le_trans hW'_step hs'_step)

/-- Penalty lower bound: for any `ρ`-optimal pair `(W_ρ, s_ρ)` and any relaxed-feasible pair
`(W_hat, s_hat)`, `penaltyObj X Y ρ W_ρ s_ρ ≤ pruneObj X Y W_hat`. -/
theorem penaltyObj_le_relaxed {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    {X : Matrix n p ℝ} {Y : Matrix m p ℝ} {lam : ℕ} {ρ : ℝ}
    {W_ρ : Matrix m n ℝ} {s_ρ : n → ℝ}
    (hpen : IsPenaltyOptimal X Y lam ρ W_ρ s_ρ)
    {W_hat : Matrix m n ℝ} {s_hat : n → ℝ}
    (hrel : IsRelaxedFeasible lam W_hat s_hat) :
    penaltyObj X Y ρ W_ρ s_ρ ≤ pruneObj X Y W_hat := by
  calc
    penaltyObj X Y ρ W_ρ s_ρ ≤ penaltyObj X Y ρ W_hat s_hat :=
      hpen.2 W_hat s_hat hrel.2
    _ = pruneObj X Y W_hat :=
      penaltyObj_eq_pruneObj_of_mul_diagonal_eq_zero X Y ρ hrel.1

/-- Monotonicity of the optimal penalty value in `ρ`: if `ρ₁ ≤ ρ₂`, then
`penaltyObj X Y ρ₁ W₁ s₁ ≤ penaltyObj X Y ρ₂ W₂ s₂`. -/
theorem penaltyObj_mono {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {X : Matrix n p ℝ} {Y : Matrix m p ℝ} {lam : ℕ} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    {W₁ W₂ : Matrix m n ℝ} {s₁ s₂ : n → ℝ}
    (h₁ : IsPenaltyOptimal X Y lam ρ₁ W₁ s₁)
    (h₂ : IsPenaltyOptimal X Y lam ρ₂ W₂ s₂) :
    penaltyObj X Y ρ₁ W₁ s₁ ≤ penaltyObj X Y ρ₂ W₂ s₂ := by
  have hle1 : penaltyObj X Y ρ₁ W₁ s₁ ≤ penaltyObj X Y ρ₁ W₂ s₂ :=
    h₁.2 W₂ s₂ h₂.1
  have hsum : 0 ≤ ∑ i : n, s₂ i * Optimization.matrixColNormSq W₂ i :=
    Optimization.sum_mul_matrixColNormSq_nonneg W₂ (fun i ↦ (h₂.1.1 i).1)
  have hle2 : penaltyObj X Y ρ₁ W₂ s₂ ≤ penaltyObj X Y ρ₂ W₂ s₂ := by
    rw [penaltyObj_def, penaltyObj_def]
    nlinarith
  exact le_trans hle1 hle2

/-- **Compiling counterexample to `SPAP.tex` line 261 (non-exactness of quadratic penalty for
positive `v_rel`)**: on `(m, n, p) = (1, 2, 2)`, `lam = 1`, `X = 1`, and `Y = (1, 1)`, the
continuous relaxation `\eqref{eq:structured-relaxed}` has optimal value `1/2`, whereas for **every**
finite `ρ > 0` the penalized objective `\eqref{eq:structured-penalty}` attains
`ρ / (2 * (1 + ρ)) < 1/2` at `W_witness = (1 / (1 + ρ), 1)`, `s_witness = (1, 0)`.
Consequently, for every finite `ρ > 0`:
1. No relaxed optimal solution minimizes `penaltyObj X Y ρ`.
2. No `penaltyObj X Y ρ` minimizer is feasible (hence none is optimal) for
   `\eqref{eq:structured-relaxed}`. -/
theorem penalty_not_exact_counterexample :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let W_rel : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = (0 : Fin 2) then 0 else 1
    let s_rel : Fin 2 → ℝ := maskOfSubset ({(0 : Fin 2)} : Finset (Fin 2))
    IsRelaxedOptimal X Y 1 W_rel s_rel ∧
    pruneObj X Y W_rel = 1 / 2 ∧
    ∀ ρ : ℝ, 0 < ρ →
      (∃ W' : Matrix (Fin 1) (Fin 2) ℝ, ∃ s' : Fin 2 → ℝ,
        IsRelaxedMask s' 1 ∧
        penaltyObj X Y ρ W' s' = ρ / (2 * (1 + ρ)) ∧
        penaltyObj X Y ρ W' s' < 1 / 2) ∧
      (∀ W_hat : Matrix (Fin 1) (Fin 2) ℝ, ∀ s_hat : Fin 2 → ℝ,
        IsRelaxedOptimal X Y 1 W_hat s_hat → ¬ IsPenaltyOptimal X Y 1 ρ W_hat s_hat) ∧
      (∀ W_ρ : Matrix (Fin 1) (Fin 2) ℝ, ∀ s_ρ : Fin 2 → ℝ,
        IsPenaltyOptimal X Y 1 ρ W_ρ s_ρ → ¬ IsRelaxedFeasible 1 W_ρ s_ρ) := by
  intro X Y W_rel s_rel
  have hrel_lower : ∀ W : Matrix (Fin 1) (Fin 2) ℝ, ∀ s : Fin 2 → ℝ,
      IsRelaxedFeasible 1 W s → (1 / 2 : ℝ) ≤ pruneObj X Y W := by
    intro W s hs
    have hdiag := (mul_diagonal_eq_zero_iff W s).mp hs.1
    have hsum : s 0 + s 1 = 1 := by simpa [Fin.sum_univ_two] using hs.2.2
    have hmul : W * X = W := Matrix.mul_one W
    rw [pruneObj_def, hmul, Matrix.frobenius_norm_def, ← Real.rpow_natCast,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    norm_num
    simp only [Matrix.of_apply, Y]
    by_cases hs0 : s 0 = 0
    · have hs1 : s 1 = 1 := by linarith
      have hW01 : W 0 1 = 0 := hdiag 1 (by simp [hs1]) 0
      rw [hW01]
      nlinarith [sq_nonneg (W 0 0 - 1)]
    · have hW00 : W 0 0 = 0 := hdiag 0 hs0 0
      rw [hW00]
      nlinarith [sq_nonneg (W 0 1 - 1)]
  have hrel_val : pruneObj X Y W_rel = 1 / 2 := by
    have hmul : W_rel * X = W_rel := Matrix.mul_one W_rel
    rw [pruneObj_def, hmul, Matrix.frobenius_norm_def, ← Real.rpow_natCast,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    norm_num
    simp [W_rel, Y]
  have hrel_opt : IsRelaxedOptimal X Y 1 W_rel s_rel := by
    refine ⟨⟨?_, isRelaxedMask_maskOfSubset (Finset.card_singleton (0 : Fin 2))⟩, ?_⟩
    · rw [mul_diagonal_eq_zero_iff]
      intro i hi a
      fin_cases i
      · simp [W_rel]
      · simp [s_rel] at hi
    · intro W' s' h'
      rw [hrel_val]
      exact hrel_lower W' s' h'
  refine ⟨hrel_opt, hrel_val, fun ρ hρ ↦ ?_⟩
  let W_wit : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if j = (0 : Fin 2) then 1 / (1 + ρ) else 1
  have hwit_val : penaltyObj X Y ρ W_wit s_rel = ρ / (2 * (1 + ρ)) := by
    have hmul : W_wit * X = W_wit := Matrix.mul_one W_wit
    rw [penaltyObj_def, pruneObj_def, hmul, Matrix.frobenius_norm_def, ← Real.rpow_natCast,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    norm_num
    have hs0 : s_rel 0 = 1 := by simp [s_rel]
    have hs1 : s_rel 1 = 0 := by simp [s_rel]
    simp [Optimization.matrixColNormSq_def, W_wit, Y, hs0, hs1]
    have h1ρ : (1 + ρ) ≠ 0 := by linarith
    field_simp
    ring
  have hwit_lt : penaltyObj X Y ρ W_wit s_rel < 1 / 2 := by
    rw [hwit_val, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  refine ⟨⟨W_wit, s_rel, isRelaxedMask_maskOfSubset (Finset.card_singleton 0), hwit_val, hwit_lt⟩,
    ?_, ?_⟩
  · intro W_hat s_hat hhat hpen
    have hle := hpen.2 W_wit s_rel (isRelaxedMask_maskOfSubset (Finset.card_singleton 0))
    rw [penaltyObj_eq_pruneObj_of_mul_diagonal_eq_zero X Y ρ hhat.1.1] at hle
    have hge := hrel_lower W_hat s_hat hhat.1
    linarith
  · intro W_ρ s_ρ hpen hfeas
    have hle := hpen.2 W_wit s_rel (isRelaxedMask_maskOfSubset (Finset.card_singleton 0))
    rw [penaltyObj_eq_pruneObj_of_mul_diagonal_eq_zero X Y ρ hfeas.1] at hle
    have hge := hrel_lower W_ρ s_ρ hfeas
    linarith

/-- Sublevel index set `{i | c i ≤ thresh}` selected by a scalar threshold test `c i ≤ thresh`. -/
noncomputable def sublevelIndices {n : Type*} [Fintype n] (c : n → ℝ) (thresh : ℝ) : Finset n := by
  classical
  exact Finset.univ.filter (fun i ↦ c i ≤ thresh)

/-- **Witness to the Algorithm 1 inner-loop threshold/complement bug** (`SPAP.tex` lines 330–334):
on `m = 1`, `n = 4`, `λ = 1`, and `W = (1, 2, 3, 4)` (with column squared norms
`c = (1, 4, 9, 16)`), the `λ = 1` smallest score set is `Jsmall = {0}` of size `1` and cost `1`,
whereas testing `c l ≤ Top_{n-λ}(c) = Top_3(c) = 4` selects `sublevelIndices c 4 = {0, 1}` of
cardinality `λ + 1 = 2 ≠ 1` (violating `IsRelaxedMask _ 1` and `IsBinaryMask _ 1`) and strictly
larger `s`-subproblem objective `5 > 1` (and selecting the `n - λ = 3` smallest entries `{0, 1, 2}`
yields cardinality `3 ≠ 1` and cost `14 > 1`). -/
theorem penaltyAlg1_top_complement_bug_witness :
    let W : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ j ↦ (j.1 : ℝ) + 1
    let c : Fin 4 → ℝ := Optimization.matrixColNormSq W
    let Jsmall : Finset (Fin 4) := {0}
    let Jsub : Finset (Fin 4) := sublevelIndices c 4
    IsSmallestSubset c 1 Jsmall ∧
    Jsub = {0, 1} ∧
    (∑ i : Fin 4, maskOfSubset Jsub i) = 2 ∧
    ¬ IsRelaxedMask (maskOfSubset Jsub) 1 ∧
    (∑ i : Fin 4, maskOfSubset Jsmall i * c i) < ∑ i : Fin 4, maskOfSubset Jsub i * c i := by
  intro W c Jsmall Jsub
  have hc : ∀ j : Fin 4, c j = ((j.1 : ℝ) + 1) ^ 2 := by
    intro j
    simp [c, Optimization.matrixColNormSq_def, W]
  have hsub : Jsub = {0, 1} := by
    ext j
    simp only [Jsub, sublevelIndices, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, hc]
    fin_cases j <;> norm_num
  have hsum_sub : (∑ i : Fin 4, maskOfSubset Jsub i) = 2 := by
    rw [hsub, sum_maskOfSubset]
    simp
  refine ⟨⟨Finset.card_singleton 0, fun i hi j hj ↦ ?_⟩, hsub, hsum_sub, ?_, ?_⟩
  · simp only [Finset.mem_singleton, Jsmall] at hi hj
    subst hi
    rw [hc 0, hc j]
    fin_cases j
    · exact False.elim (hj rfl)
    · norm_num
    · norm_num
    · norm_num
  · intro hrel
    have h2 := hrel.2
    rw [hsub] at h2
    simp at h2
  · rw [hsub]
    simp [Jsmall, hc]

/-- **Repaired exact penalty theorem when `v_rel = 0`**: when the relaxed model
`\eqref{eq:structured-relaxed}` attains zero reconstruction error (`pruneObj X Y W_hat = 0`), then
for **every** `ρ > 0`:
1. `(W_hat, s_hat)` is globally optimal for `\eqref{eq:structured-penalty}`, and
2. Every global minimizer `(W_ρ, s_ρ)` of `\eqref{eq:structured-penalty}` satisfies
   `IsRelaxedOptimal X Y lam W_ρ s_ρ` and `penaltyObj X Y ρ W_ρ s_ρ = 0`. -/
theorem penalty_exact_of_zero_relaxed_value {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    {X : Matrix n p ℝ} {Y : Matrix m p ℝ} {lam : ℕ}
    {W_hat : Matrix m n ℝ} {s_hat : n → ℝ}
    (hrel : IsRelaxedOptimal X Y lam W_hat s_hat) (hzero : pruneObj X Y W_hat = 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    IsPenaltyOptimal X Y lam ρ W_hat s_hat ∧
      ∀ W_ρ : Matrix m n ℝ, ∀ s_ρ : n → ℝ,
        IsPenaltyOptimal X Y lam ρ W_ρ s_ρ →
        IsRelaxedOptimal X Y lam W_ρ s_ρ ∧ penaltyObj X Y ρ W_ρ s_ρ = 0 := by
  have hpen_hat : IsPenaltyOptimal X Y lam ρ W_hat s_hat := by
    refine ⟨hrel.1.2, fun W' s' hs' ↦ ?_⟩
    rw [penaltyObj_eq_pruneObj_of_mul_diagonal_eq_zero X Y ρ hrel.1.1, hzero]
    exact penaltyObj_nonneg X Y hρ.le W' (fun i ↦ (hs'.1 i).1)
  refine ⟨hpen_hat, fun W_ρ s_ρ hpen ↦ ?_⟩
  have hval_eq : penaltyObj X Y ρ W_ρ s_ρ = 0 := by
    have h1 : penaltyObj X Y ρ W_ρ s_ρ ≤ 0 := by
      calc
        penaltyObj X Y ρ W_ρ s_ρ ≤ penaltyObj X Y ρ W_hat s_hat :=
          hpen.2 W_hat s_hat hrel.1.2
        _ = 0 := by
          rw [penaltyObj_eq_pruneObj_of_mul_diagonal_eq_zero X Y ρ hrel.1.1, hzero]
    exact le_antisymm h1 (penaltyObj_nonneg X Y hρ.le W_ρ (fun i ↦ (hpen.1.1 i).1))
  have hprune0 : pruneObj X Y W_ρ = 0 := by
    have h0 := hval_eq
    rw [penaltyObj_def] at h0
    have hp1 := pruneObj_nonneg X Y W_ρ
    have hp2 : 0 ≤ (ρ / 2 : ℝ) * ∑ i : n, s_ρ i * Optimization.matrixColNormSq W_ρ i :=
      mul_nonneg (by positivity)
        (Optimization.sum_mul_matrixColNormSq_nonneg W_ρ (fun i ↦ (hpen.1.1 i).1))
    linarith
  have hpen_term0 : (∑ i : n, s_ρ i * Optimization.matrixColNormSq W_ρ i) = 0 := by
    have h0 := hval_eq
    rw [penaltyObj_def, hprune0, zero_add, mul_eq_zero] at h0
    rcases h0 with hρ0 | hsum0
    · linarith
    · exact hsum0
  have hdiag : W_ρ * Matrix.diagonal s_ρ = 0 :=
    (Optimization.sum_mul_matrixColNormSq_eq_zero_iff W_ρ
      (fun i ↦ (hpen.1.1 i).1)).mp hpen_term0
  have hopt_rel : IsRelaxedOptimal X Y lam W_ρ s_ρ := by
    refine ⟨⟨hdiag, hpen.1⟩, fun W' s' _ ↦ ?_⟩
    rw [hprune0]
    exact pruneObj_nonneg X Y W'
  exact ⟨hopt_rel, hval_eq⟩

/-- **Explicit `O(1/ρ)` bilinear feasibility violation bound**: for any `ρ > 0`, any
penalty minimizer `(W_ρ, s_ρ)`, and any relaxed minimizer `(W_hat, s_hat)` with optimal value
`v_rel = pruneObj X Y W_hat`: `∑ i, s_ρ i * ‖W_ρ[:, i]‖₂² ≤ 2 * v_rel / ρ` and
`‖W_ρ * Matrix.diagonal s_ρ‖_F^2 ≤ 2 * v_rel / ρ`. -/
theorem penalty_feasibility_violation_bound {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    {X : Matrix n p ℝ} {Y : Matrix m p ℝ} {lam : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {W_ρ : Matrix m n ℝ} {s_ρ : n → ℝ}
    (hpen : IsPenaltyOptimal X Y lam ρ W_ρ s_ρ)
    {W_hat : Matrix m n ℝ} {s_hat : n → ℝ}
    (hrel : IsRelaxedOptimal X Y lam W_hat s_hat) :
    (∑ i : n, s_ρ i * Optimization.matrixColNormSq W_ρ i) ≤
        2 * pruneObj X Y W_hat / ρ ∧
      ‖W_ρ * Matrix.diagonal s_ρ‖ ^ 2 ≤ 2 * pruneObj X Y W_hat / ρ := by
  have hle := penaltyObj_le_relaxed hpen hrel.1
  rw [penaltyObj_def] at hle
  have hsum_le : (∑ i : n, s_ρ i * Optimization.matrixColNormSq W_ρ i) ≤
      2 * pruneObj X Y W_hat / ρ := by
    have hmul : (ρ / 2 : ℝ) * ∑ i : n, s_ρ i * Optimization.matrixColNormSq W_ρ i ≤
        pruneObj X Y W_hat := by
      linarith [pruneObj_nonneg X Y W_ρ]
    rw [le_div_iff₀ hρ]
    linarith
  have hdiag_le : ‖W_ρ * Matrix.diagonal s_ρ‖ ^ 2 ≤
      ∑ i : n, s_ρ i * Optimization.matrixColNormSq W_ρ i := by
    rw [Optimization.frobenius_norm_sq_eq_sum_matrixColNormSq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcol : Optimization.matrixColNormSq (W_ρ * Matrix.diagonal s_ρ) i =
        s_ρ i ^ 2 * Optimization.matrixColNormSq W_ρ i := by
      simp only [Optimization.matrixColNormSq_def, Matrix.mul_diagonal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    rw [hcol]
    have hsq : s_ρ i ^ 2 ≤ s_ρ i := by
      have h0 := (hpen.1.1 i).1
      have h1 := (hpen.1.1 i).2
      nlinarith
    exact mul_le_mul_of_nonneg_right hsq (Optimization.matrixColNormSq_nonneg W_ρ i)
  exact ⟨hsum_le, le_trans hdiag_le hsum_le⟩

private lemma min_largest_subset_ge {n : Type*} [Fintype n]
    {s : n → ℝ} {lam : ℕ} (hs : IsRelaxedMask s lam) (hlam1 : 1 ≤ lam)
    {J : Finset n} (hJcard : J.card = lam) (hJmax : ∀ i ∈ J, ∀ j ∉ J, s j ≤ s i)
    {i₀ : n} (hi₀ : i₀ ∈ J) :
    (1 : ℝ) ≤ ((Fintype.card n - lam + 1 : ℕ) : ℝ) * s i₀ := by
  classical
  have hsplit : (∑ i : n, s i) =
      s i₀ + (∑ i ∈ J.erase i₀, s i) + ∑ j ∈ Finset.univ \ J, s j := by
    have h1 : (∑ i : n, s i) = (∑ i ∈ J, s i) + ∑ j ∈ Finset.univ \ J, s j := by
      rw [← Finset.sum_sdiff (Finset.subset_univ J), add_comm]
    have h2 : (∑ i ∈ J, s i) = s i₀ + ∑ i ∈ J.erase i₀, s i :=
      (Finset.add_sum_erase J s hi₀).symm
    linarith
  have hJerase : (∑ i ∈ J.erase i₀, s i) ≤ ((lam - 1 : ℕ) : ℝ) := by
    calc
      ∑ i ∈ J.erase i₀, s i ≤ ∑ _ ∈ J.erase i₀, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ (hs.1 i).2
      _ = ((lam - 1 : ℕ) : ℝ) := by
        simp [Finset.card_erase_of_mem hi₀, hJcard]
  have hcomp : (∑ j ∈ Finset.univ \ J, s j) ≤
      ((Fintype.card n - lam : ℕ) : ℝ) * s i₀ := by
    calc
      ∑ j ∈ Finset.univ \ J, s j ≤ ∑ _ ∈ Finset.univ \ J, s i₀ :=
        Finset.sum_le_sum fun j hj ↦ hJmax i₀ hi₀ j (Finset.mem_sdiff.mp hj).2
      _ = ((Fintype.card n - lam : ℕ) : ℝ) * s i₀ := by
        simp [Finset.card_sdiff_of_subset (Finset.subset_univ J), hJcard]
  have hcast1 : ((lam - 1 : ℕ) : ℝ) = (lam : ℝ) - 1 := by
    rw [Nat.cast_sub hlam1, Nat.cast_one]
  have hcast2 : (1 : ℝ) + ((Fintype.card n - lam : ℕ) : ℝ) =
      ((Fintype.card n - lam + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  nlinarith [hs.2]

private lemma card_le_of_isRelaxedMask {n : Type*} [Fintype n] {s : n → ℝ} {lam : ℕ}
    (hs : IsRelaxedMask s lam) : lam ≤ Fintype.card n := by
  have hle : (lam : ℝ) ≤ (Fintype.card n : ℝ) := by
    calc
      (lam : ℝ) = ∑ i : n, s i := hs.2.symm
      _ ≤ ∑ _ : n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hs.1 i).2
      _ = (Fintype.card n : ℝ) := by simp
  exact Nat.cast_le.mp hle

/-- **Repaired explicit `O(1/ρ)` value-gap and hard-rounding optimality bound**: for any `ρ > 0`,
any `ρ`-penalty minimizer `(W_ρ, s_ρ)`, any relaxed minimizer `(W_hat, s_hat)` with
`v_rel = pruneObj X Y W_hat`, and **every** `lam`-element subset `J` of largest entries of `s_ρ`,
zeroing the columns `J` of `W_ρ` (`W_round := NeuralNetwork.gluZeroCols W_ρ (maskOfSubset J)`)
yields a binary-feasible pair `(W_round, maskOfSubset J)` satisfying:
1. `0 ≤ v_rel - penaltyObj X Y ρ W_ρ s_ρ ≤ (K^2 * v_rel * ‖X‖^2) / ρ + (K^2 * v_rel * ‖X‖^4) / ρ^2`,
   where `K = (Fintype.card n - lam + 1 : ℝ)`;
2. `IsPruneFeasible lam W_round (maskOfSubset J)`;
3. `v_rel ≤ pruneObj X Y W_round ≤ penaltyObj X Y ρ W_ρ s_ρ + (K^2 * v_rel * ‖X‖^2) / ρ +`
   `(K^2 * v_rel * ‖X‖^4) / ρ^2`. -/
theorem penalty_value_gap_bound {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    {X : Matrix n p ℝ} {Y : Matrix m p ℝ} {lam : ℕ}
    {ρ : ℝ} (hρ : 0 < ρ)
    {W_ρ : Matrix m n ℝ} {s_ρ : n → ℝ}
    (hpen : IsPenaltyOptimal X Y lam ρ W_ρ s_ρ)
    {W_hat : Matrix m n ℝ} {s_hat : n → ℝ}
    (hrel : IsRelaxedOptimal X Y lam W_hat s_hat)
    (J : Finset n) (hJcard : J.card = lam) (hJmax : ∀ i ∈ J, ∀ j ∉ J, s_ρ j ≤ s_ρ i) :
    let K : ℝ := ((Fintype.card n - lam + 1 : ℕ) : ℝ)
    let v_rel : ℝ := pruneObj X Y W_hat
    let W_round : Matrix m n ℝ := NeuralNetwork.gluZeroCols W_ρ (maskOfSubset J)
    0 ≤ v_rel - penaltyObj X Y ρ W_ρ s_ρ ∧
      v_rel - penaltyObj X Y ρ W_ρ s_ρ ≤
        (K ^ 2 * v_rel * ‖X‖ ^ 2) / ρ + (K ^ 2 * v_rel * ‖X‖ ^ 4) / ρ ^ 2 ∧
      IsPruneFeasible lam W_round (maskOfSubset J) ∧
      v_rel ≤ pruneObj X Y W_round ∧
      pruneObj X Y W_round ≤
        penaltyObj X Y ρ W_ρ s_ρ +
          (K ^ 2 * v_rel * ‖X‖ ^ 2) / ρ + (K ^ 2 * v_rel * ‖X‖ ^ 4) / ρ ^ 2 := by
  intro K v_rel W_round
  let s_round : n → ℝ := maskOfSubset J
  have hround_diag : W_round * Matrix.diagonal s_round = 0 := by
    rw [mul_diagonal_eq_zero_iff]
    intro i hiJ a
    have hi : i ∈ J := by
      by_contra hnot
      exact hiJ ((maskOfSubset_eq_zero_iff J i).mpr hnot)
    simp [W_round, NeuralNetwork.gluZeroCols_apply, hi]
  have hround_feas : IsPruneFeasible lam W_round s_round :=
    ⟨hround_diag, isBinaryMask_maskOfSubset hJcard⟩
  have hv_le_round : v_rel ≤ pruneObj X Y W_round :=
    hrel.2 W_round s_round (isPruneFeasible_imp_isRelaxedFeasible hround_feas)
  have hpen_le_v : penaltyObj X Y ρ W_ρ s_ρ ≤ v_rel :=
    penaltyObj_le_relaxed hpen hrel.1
  rcases Nat.eq_zero_or_pos lam with rfl | hlam1
  · have hJempty : J = ∅ := Finset.card_eq_zero.mp hJcard
    have hW_round_eq : W_round = W_ρ := by
      ext a i
      simp [W_round, NeuralNetwork.gluZeroCols_apply, hJempty]
    have hs_ρ0 : ∀ i : n, s_ρ i = 0 := by
      have hsum0 : (∑ i : n, s_ρ i) = 0 := by simpa using hpen.1.2
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hpen.1.1 j).1).mp hsum0 i
        (Finset.mem_univ i)
    have hpen_eq : penaltyObj X Y ρ W_ρ s_ρ = pruneObj X Y W_round := by
      rw [penaltyObj_def, hW_round_eq]
      simp [hs_ρ0]
    have hK_nonneg : 0 ≤ K := by positivity
    have hv_nonneg : 0 ≤ v_rel := pruneObj_nonneg X Y W_hat
    have hC1 : 0 ≤ (K ^ 2 * v_rel * ‖X‖ ^ 2) / ρ := by positivity
    have hC2 : 0 ≤ (K ^ 2 * v_rel * ‖X‖ ^ 4) / ρ ^ 2 := by positivity
    refine ⟨sub_nonneg.mpr hpen_le_v, ?_, hround_feas, hv_le_round, ?_⟩
    · linarith
    · linarith
  have hminW : IsMinOn (fun W : Matrix m n ℝ ↦ penaltyObj X Y ρ W s_ρ) Set.univ W_ρ :=
    fun W _ ↦ hpen.2 W s_ρ hpen.1
  have hgradW : penaltyGradW X Y ρ W_ρ s_ρ = 0 :=
    penaltyGradW_eq_zero_of_isMinOn hρ.le (fun i ↦ (hpen.1.1 i).1) hminW
  set d : n → ℝ := fun i ↦ ρ * s_ρ i
  set H : Matrix m n ℝ := W_round - W_ρ
  have hadd := Optimization.weightedRidgeObj_add_eq X Y d W_ρ H
  have hWH : W_ρ + H = W_round := add_sub_cancel W_ρ W_round
  have hgrad_inner : ⟪Optimization.weightedRidgeGrad X Y d W_ρ, H⟫_ℝ = 0 := by
    have hg : Optimization.weightedRidgeGrad X Y d W_ρ = 0 := hgradW
    rw [hg, inner_zero_left]
  rw [hWH, hgrad_inner, zero_add] at hadd
  have hJ_s_ge : ∀ i ∈ J, 1 ≤ K * s_ρ i :=
    fun i hi ↦ min_largest_subset_ge hpen.1 hlam1 hJcard hJmax hi
  have hK_pos : 0 < K := by positivity
  have hcol_bound : ∀ i ∈ J,
      Optimization.matrixColNormSq W_ρ i ≤
        (K / ρ) ^ 2 * Optimization.matrixColNormSq ((W_ρ * X - Y) * Xᵀ) i := by
    intro i hi
    have hsi_ge : 1 / K ≤ s_ρ i := by
      rw [div_le_iff₀ hK_pos, mul_comm]
      exact hJ_s_ge i hi
    have hρsi_ge : ρ / K ≤ ρ * s_ρ i := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hsi_ge hρ.le
    have hgrad_col : ∀ a : m,
        ((W_ρ * X - Y) * Xᵀ) a i = -((ρ * s_ρ i) * W_ρ a i) := by
      intro a
      have ha : penaltyGradW X Y ρ W_ρ s_ρ a i = 0 := congrArg (fun M ↦ M a i) hgradW
      rw [penaltyGradW_def, Matrix.add_apply, Matrix.mul_diagonal] at ha
      linarith
    have hnorm_eq : Optimization.matrixColNormSq ((W_ρ * X - Y) * Xᵀ) i =
        (ρ * s_ρ i) ^ 2 * Optimization.matrixColNormSq W_ρ i := by
      simp only [Optimization.matrixColNormSq_def, hgrad_col, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    have hsq_ge : (ρ / K) ^ 2 ≤ (ρ * s_ρ i) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hρsi_ge 2
    have hsq_pos : 0 < (ρ / K) ^ 2 := by positivity
    calc
      Optimization.matrixColNormSq W_ρ i
          = ((ρ / K) ^ 2)⁻¹ * ((ρ / K) ^ 2 * Optimization.matrixColNormSq W_ρ i) := by
            field_simp
      _ ≤ ((ρ / K) ^ 2)⁻¹ * ((ρ * s_ρ i) ^ 2 * Optimization.matrixColNormSq W_ρ i) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsq_ge (Optimization.matrixColNormSq_nonneg W_ρ i))
              (inv_nonneg.mpr hsq_pos.le)
      _ = (K / ρ) ^ 2 * Optimization.matrixColNormSq ((W_ρ * X - Y) * Xᵀ) i := by
            rw [← hnorm_eq]
            field_simp
  have hsum_J_W : (∑ i ∈ J, Optimization.matrixColNormSq W_ρ i) ≤
      2 * K ^ 2 * v_rel * ‖X‖ ^ 2 / ρ ^ 2 := by
    have h1 : (∑ i ∈ J, Optimization.matrixColNormSq W_ρ i) ≤
        (K / ρ) ^ 2 * ∑ i : n, Optimization.matrixColNormSq ((W_ρ * X - Y) * Xᵀ) i := by
      calc
        ∑ i ∈ J, Optimization.matrixColNormSq W_ρ i
            ≤ ∑ i ∈ J, (K / ρ) ^ 2 * Optimization.matrixColNormSq ((W_ρ * X - Y) * Xᵀ) i :=
              Finset.sum_le_sum hcol_bound
        _ = (K / ρ) ^ 2 * ∑ i ∈ J, Optimization.matrixColNormSq ((W_ρ * X - Y) * Xᵀ) i :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ (K / ρ) ^ 2 * ∑ i : n, Optimization.matrixColNormSq ((W_ρ * X - Y) * Xᵀ) i := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
                (fun i _ _ ↦ Optimization.matrixColNormSq_nonneg _ i)
    rw [← Optimization.frobenius_norm_sq_eq_sum_matrixColNormSq] at h1
    have hmul_norm : ‖(W_ρ * X - Y) * Xᵀ‖ ^ 2 ≤ ‖W_ρ * X - Y‖ ^ 2 * ‖X‖ ^ 2 := by
      have hfn := Matrix.frobenius_norm_mul (W_ρ * X - Y) Xᵀ
      have htr : ‖Xᵀ‖ = ‖X‖ := by
        rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
        congr 1
        rw [Finset.sum_comm]
        simp
      rw [htr] at hfn
      nlinarith [norm_nonneg ((W_ρ * X - Y) * Xᵀ), norm_nonneg (W_ρ * X - Y), norm_nonneg X]
    have hres_le : ‖W_ρ * X - Y‖ ^ 2 ≤ 2 * v_rel := by
      have hp1 : pruneObj X Y W_ρ ≤ v_rel := by
        have hpen_nonneg : 0 ≤ (ρ / 2 : ℝ) * ∑ i : n, s_ρ i * Optimization.matrixColNormSq W_ρ i :=
          mul_nonneg (by positivity)
            (Optimization.sum_mul_matrixColNormSq_nonneg W_ρ (fun i ↦ (hpen.1.1 i).1))
        rw [penaltyObj_def] at hpen_le_v
        linarith
      rw [pruneObj_def] at hp1
      linarith
    have h2 : (K / ρ) ^ 2 * ‖(W_ρ * X - Y) * Xᵀ‖ ^ 2 ≤
        2 * K ^ 2 * v_rel * ‖X‖ ^ 2 / ρ ^ 2 := by
      have hle_prod : ‖W_ρ * X - Y‖ ^ 2 * ‖X‖ ^ 2 ≤ (2 * v_rel) * ‖X‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hres_le (sq_nonneg ‖X‖)
      have hle_all := mul_le_mul_of_nonneg_left (le_trans hmul_norm hle_prod)
        (sq_nonneg (K / ρ))
      calc
        (K / ρ) ^ 2 * ‖(W_ρ * X - Y) * Xᵀ‖ ^ 2 ≤ (K / ρ) ^ 2 * ((2 * v_rel) * ‖X‖ ^ 2) :=
          hle_all
        _ = 2 * K ^ 2 * v_rel * ‖X‖ ^ 2 / ρ ^ 2 := by ring
    exact le_trans h1 h2
  have hH_col : ∀ i : n,
      Optimization.matrixColNormSq H i =
        if i ∈ J then Optimization.matrixColNormSq W_ρ i else 0 := by
    intro i
    by_cases hi : i ∈ J
    · have hsi1 : maskOfSubset J i = 1 := (maskOfSubset_eq_one_iff J i).mpr hi
      simp only [hi, ↓reduceIte, Optimization.matrixColNormSq_def, H, Matrix.sub_apply, W_round,
        NeuralNetwork.gluZeroCols_apply, hsi1, one_ne_zero, zero_sub, neg_sq]
    · have hsi0 : maskOfSubset J i = 0 := (maskOfSubset_eq_zero_iff J i).mpr hi
      simp only [hi, ↓reduceIte, Optimization.matrixColNormSq_def, H, Matrix.sub_apply, W_round,
        NeuralNetwork.gluZeroCols_apply, hsi0, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero]
  have hH_norm_sq : ‖H‖ ^ 2 = ∑ i ∈ J, Optimization.matrixColNormSq W_ρ i := by
    rw [Optimization.frobenius_norm_sq_eq_sum_matrixColNormSq]
    simp_rw [hH_col, Finset.sum_ite_mem, Finset.univ_inter]
  have hround_le : pruneObj X Y W_round ≤
      penaltyObj X Y ρ W_ρ s_ρ +
        (K ^ 2 * v_rel * ‖X‖ ^ 2) / ρ + (K ^ 2 * v_rel * ‖X‖ ^ 4) / ρ ^ 2 := by
    have hnonneg_round :
        0 ≤ (ρ / 2 : ℝ) * ∑ i : n, s_ρ i * Optimization.matrixColNormSq W_round i :=
      mul_nonneg (by positivity) (Optimization.sum_mul_matrixColNormSq_nonneg W_round
        (fun i ↦ (hpen.1.1 i).1))
    have hHX_bound : (1 / 2 : ℝ) * ‖H * X‖ ^ 2 ≤ (K ^ 2 * v_rel * ‖X‖ ^ 4) / ρ ^ 2 := by
      have hmul := Matrix.frobenius_norm_mul H X
      have hsq : ‖H * X‖ ^ 2 ≤ ‖H‖ ^ 2 * ‖X‖ ^ 2 := by
        nlinarith [norm_nonneg (H * X), norm_nonneg H, norm_nonneg X]
      rw [hH_norm_sq] at hsq
      have hle := mul_le_mul_of_nonneg_right hsum_J_W (sq_nonneg ‖X‖)
      calc
        (1 / 2 : ℝ) * ‖H * X‖ ^ 2
            ≤ (1 / 2 : ℝ) * ((∑ i ∈ J, Optimization.matrixColNormSq W_ρ i) * ‖X‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ (1 / 2 : ℝ) * ((2 * K ^ 2 * v_rel * ‖X‖ ^ 2 / ρ ^ 2) * ‖X‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (K ^ 2 * v_rel * ‖X‖ ^ 4) / ρ ^ 2 := by ring
    have hpenH_bound : (1 / 2 : ℝ) * ∑ i : n, d i * Optimization.matrixColNormSq H i ≤
        (K ^ 2 * v_rel * ‖X‖ ^ 2) / ρ := by
      have hsum_eq : (∑ i : n, d i * Optimization.matrixColNormSq H i) =
          ∑ i ∈ J, ρ * s_ρ i * Optimization.matrixColNormSq W_ρ i := by
        simp_rw [hH_col, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, d]
      have hsum_le : (∑ i ∈ J, ρ * s_ρ i * Optimization.matrixColNormSq W_ρ i) ≤
          ρ * ∑ i ∈ J, Optimization.matrixColNormSq W_ρ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : s_ρ i ≤ 1 := (hpen.1.1 i).2
        have hcol0 := Optimization.matrixColNormSq_nonneg W_ρ i
        have hle1 : s_ρ i * Optimization.matrixColNormSq W_ρ i ≤
            Optimization.matrixColNormSq W_ρ i := by
          simpa using mul_le_mul_of_nonneg_right h1 hcol0
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hle1 hρ.le
      rw [hsum_eq]
      calc
        (1 / 2 : ℝ) * ∑ i ∈ J, ρ * s_ρ i * Optimization.matrixColNormSq W_ρ i
            ≤ (1 / 2 : ℝ) * (ρ * ∑ i ∈ J, Optimization.matrixColNormSq W_ρ i) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ ≤ (1 / 2 : ℝ) * (ρ * (2 * K ^ 2 * v_rel * ‖X‖ ^ 2 / ρ ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum_J_W hρ.le) (by positivity)
        _ = (K ^ 2 * v_rel * ‖X‖ ^ 2) / ρ := by
              field_simp
    rw [← penaltyObj_eq_weightedRidgeObj, ← penaltyObj_eq_weightedRidgeObj] at hadd
    have hprune_le_pen : pruneObj X Y W_round ≤ penaltyObj X Y ρ W_round s_ρ := by
      rw [penaltyObj_def]
      linarith
    linarith
  refine ⟨sub_nonneg.mpr hpen_le_v, ?_, hround_feas, hv_le_round, hround_le⟩
  linarith

/-- **Finite-threshold exact optimal-solution recovery via hard rounding and refitting**:
for any conformable matrices `X, Y` and sparsity target `lam ≤ Fintype.card n`, there exists a
finite threshold `ρ₀ > 0` such that for every `ρ ≥ ρ₀`, every global minimizer `(W_ρ, s_ρ)` of
`\eqref{eq:structured-penalty}`, and every `lam`-element subset `J` of largest entries of `s_ρ`,
the hard-rounded refitted pair `(pruneZeroColsMin X Y J, maskOfSubset J)` is globally optimal for
**both** the discrete structured pruning model `\eqref{eq:structured_prune_model}` and the
continuous relaxation `\eqref{eq:structured-relaxed}`. -/
theorem exists_penalty_threshold_exact_recovery {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) {lam : ℕ} (hlam : lam ≤ Fintype.card n) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ ρ : ℝ, ρ₀ ≤ ρ →
        ∀ W_ρ : Matrix m n ℝ, ∀ s_ρ : n → ℝ,
          IsPenaltyOptimal X Y lam ρ W_ρ s_ρ →
          ∀ J : Finset n, J.card = lam → (∀ i ∈ J, ∀ j ∉ J, s_ρ j ≤ s_ρ i) →
            IsPruneOptimal X Y lam (pruneZeroColsMin X Y J) (maskOfSubset J) ∧
            IsRelaxedOptimal X Y lam (pruneZeroColsMin X Y J) (maskOfSubset J) := by
  classical
  obtain ⟨W_hat, s_hat, hrel⟩ := exists_isRelaxedOptimal X Y hlam
  let v_rel : ℝ := pruneObj X Y W_hat
  have hopt_of_le : ∀ J : Finset n, J.card = lam →
      pruneObj X Y (pruneZeroColsMin X Y J) ≤ v_rel →
      IsPruneOptimal X Y lam (pruneZeroColsMin X Y J) (maskOfSubset J) ∧
        IsRelaxedOptimal X Y lam (pruneZeroColsMin X Y J) (maskOfSubset J) := by
    intro J hJcard hle
    have hfeas : IsPruneFeasible lam (pruneZeroColsMin X Y J) (maskOfSubset J) :=
      ⟨pruneZeroColsMin_mul_diagonal X Y J, isBinaryMask_maskOfSubset hJcard⟩
    have hprune : IsPruneOptimal X Y lam (pruneZeroColsMin X Y J) (maskOfSubset J) := by
      refine ⟨hfeas, fun W' s' hs' ↦ ?_⟩
      exact le_trans hle (hrel.2 W' s' (isPruneFeasible_imp_isRelaxedFeasible hs'))
    exact ⟨hprune,
      (isPruneOptimal_iff_isRelaxedOptimal_of_isBinaryMask (isBinaryMask_maskOfSubset hJcard)).mp
        hprune⟩
  let S_bad : Finset (Finset n) :=
    (Finset.univ.powersetCard lam).filter
      (fun J ↦ v_rel < pruneObj X Y (pruneZeroColsMin X Y J))
  by_cases hS : S_bad.Nonempty
  · obtain ⟨J_min, hJmin_mem, hJmin_le⟩ :=
      Finset.exists_min_image S_bad (fun J ↦ pruneObj X Y (pruneZeroColsMin X Y J)) hS
    have hJmin_lt : v_rel < pruneObj X Y (pruneZeroColsMin X Y J_min) :=
      (Finset.mem_filter.mp hJmin_mem).2
    let Δ : ℝ := pruneObj X Y (pruneZeroColsMin X Y J_min) - v_rel
    have hΔ : 0 < Δ := sub_pos.mpr hJmin_lt
    let K : ℝ := ((Fintype.card n - lam + 1 : ℕ) : ℝ)
    let C₁ : ℝ := K ^ 2 * v_rel * ‖X‖ ^ 2
    let C₂ : ℝ := K ^ 2 * v_rel * ‖X‖ ^ 4
    have hC₁ : 0 ≤ C₁ := mul_nonneg (mul_nonneg (sq_nonneg K) (pruneObj_nonneg X Y W_hat))
      (sq_nonneg ‖X‖)
    have hC₂ : 0 ≤ C₂ := mul_nonneg (mul_nonneg (sq_nonneg K) (pruneObj_nonneg X Y W_hat))
      (by positivity)
    refine ⟨max 1 (2 * (C₁ + C₂) / Δ), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun ρ hρ W_ρ s_ρ hpen J hJcard hJmax ↦ ?_⟩
    have hρ1 : 1 ≤ ρ := le_trans (le_max_left _ _) hρ
    have hρpos : 0 < ρ := by linarith
    have hρbound : 2 * (C₁ + C₂) / Δ ≤ ρ := le_trans (le_max_right _ _) hρ
    obtain ⟨_, _, hround_feas, _, hround_le⟩ :=
      penalty_value_gap_bound hρpos hpen hrel J hJcard hJmax
    have hpen_le_v : penaltyObj X Y ρ W_ρ s_ρ ≤ v_rel := penaltyObj_le_relaxed hpen hrel.1
    have hmin_J : pruneObj X Y (pruneZeroColsMin X Y J) ≤
        pruneObj X Y (NeuralNetwork.gluZeroCols W_ρ (maskOfSubset J)) :=
      isMinOn_pruneZeroColsMin X Y J hround_feas.1
    have hρ2 : ρ ≤ ρ ^ 2 := by nlinarith
    have hdiv2 : C₂ / ρ ^ 2 ≤ C₂ / ρ := div_le_div_of_nonneg_left hC₂ hρpos hρ2
    have hsum_div : C₁ / ρ + C₂ / ρ ^ 2 ≤ (C₁ + C₂) / ρ := by
      rw [add_div]
      linarith
    have hlt_Δ : (C₁ + C₂) / ρ < Δ := by
      rw [div_lt_iff₀ hρpos]
      have hmul : 2 * (C₁ + C₂) ≤ Δ * ρ := by
        have hmul' : 2 * (C₁ + C₂) ≤ ρ * Δ := (div_le_iff₀ hΔ).mp hρbound
        linarith [mul_comm ρ Δ]
      linarith [add_nonneg hC₁ hC₂, mul_pos hΔ hρpos]
    have hlt_vΔ : pruneObj X Y (pruneZeroColsMin X Y J) < v_rel + Δ := by
      have h1 : pruneObj X Y (pruneZeroColsMin X Y J) ≤
          penaltyObj X Y ρ W_ρ s_ρ + C₁ / ρ + C₂ / ρ ^ 2 :=
        le_trans hmin_J hround_le
      linarith
    have hnot_bad : J ∉ S_bad := by
      intro hmem
      have hge := hJmin_le J hmem
      linarith [show v_rel + Δ = pruneObj X Y (pruneZeroColsMin X Y J_min) by dsimp [Δ]; ring]
    have hle_v : pruneObj X Y (pruneZeroColsMin X Y J) ≤ v_rel := by
      by_contra hgt
      push Not at hgt
      exact hnot_bad (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJcard⟩, hgt⟩)
    exact hopt_of_le J hJcard hle_v
  · refine ⟨1, zero_lt_one, fun ρ _ W_ρ s_ρ _ J hJcard _ ↦ ?_⟩
    have hle_v : pruneObj X Y (pruneZeroColsMin X Y J) ≤ v_rel := by
      by_contra hgt
      push Not at hgt
      exact hS ⟨J, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJcard⟩, hgt⟩⟩
    exact hopt_of_le J hJcard hle_v

/-- **Asymptotic exactness of the penalty value as `ρ → ∞`**: if `v_pen : ℝ → ℝ` evaluates the
optimal penalty objective for each `ρ > 0` and `(W_hat, s_hat)` is optimal for the relaxed model
`\eqref{eq:structured-relaxed}`, then `v_pen ρ` converges to `pruneObj X Y W_hat` as
`ρ → Filter.atTop`. -/
theorem tendsto_penaltyValue_atTop {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] {X : Matrix n p ℝ} {Y : Matrix m p ℝ} {lam : ℕ}
    {W_hat : Matrix m n ℝ} {s_hat : n → ℝ}
    (hrel : IsRelaxedOptimal X Y lam W_hat s_hat)
    {v_pen : ℝ → ℝ}
    (hv_pen : ∀ ρ : ℝ, 0 < ρ →
      ∃ W_ρ : Matrix m n ℝ, ∃ s_ρ : n → ℝ,
        IsPenaltyOptimal X Y lam ρ W_ρ s_ρ ∧ v_pen ρ = penaltyObj X Y ρ W_ρ s_ρ) :
    Filter.Tendsto v_pen Filter.atTop (nhds (pruneObj X Y W_hat)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlamn : lam ≤ Fintype.card n := card_le_of_isRelaxedMask hrel.1.2
  let K : ℝ := ((Fintype.card n - lam + 1 : ℕ) : ℝ)
  let v_rel : ℝ := pruneObj X Y W_hat
  let C₁ : ℝ := K ^ 2 * v_rel * ‖X‖ ^ 2
  let C₂ : ℝ := K ^ 2 * v_rel * ‖X‖ ^ 4
  have hC₁ : 0 ≤ C₁ := mul_nonneg (mul_nonneg (sq_nonneg K) (pruneObj_nonneg X Y W_hat))
    (sq_nonneg ‖X‖)
  have hC₂ : 0 ≤ C₂ := mul_nonneg (mul_nonneg (sq_nonneg K) (pruneObj_nonneg X Y W_hat))
    (by positivity)
  refine ⟨max 1 (2 * (C₁ + C₂) / ε), fun ρ hρ ↦ ?_⟩
  have hρ1 : 1 ≤ ρ := le_trans (le_max_left _ _) hρ
  have hρpos : 0 < ρ := by linarith
  have hρbound : 2 * (C₁ + C₂) / ε ≤ ρ := le_trans (le_max_right _ _) hρ
  obtain ⟨W_ρ, s_ρ, hpen, hveq⟩ := hv_pen ρ hρpos
  obtain ⟨J, hJcard, hJmax⟩ := exists_isLargestSubset s_ρ hlamn
  obtain ⟨h0, hgap, _, _, _⟩ := penalty_value_gap_bound hρpos hpen hrel J hJcard hJmax
  have hgap' : v_rel - v_pen ρ ≤ C₁ / ρ + C₂ / ρ ^ 2 := by
    rw [hveq]
    exact hgap
  have h0' : 0 ≤ v_rel - v_pen ρ := by
    rw [hveq]
    exact h0
  have hρ2 : ρ ≤ ρ ^ 2 := by nlinarith
  have hdiv2 : C₂ / ρ ^ 2 ≤ C₂ / ρ :=
    div_le_div_of_nonneg_left hC₂ hρpos hρ2
  have hsum_div : C₁ / ρ + C₂ / ρ ^ 2 ≤ (C₁ + C₂) / ρ := by
    rw [add_div]
    linarith
  have hlt_ε : (C₁ + C₂) / ρ < ε := by
    rw [div_lt_iff₀ hρpos]
    have hmul : 2 * (C₁ + C₂) ≤ ε * ρ := by
      have hmul' : 2 * (C₁ + C₂) ≤ ρ * ε := (div_le_iff₀ hε).mp hρbound
      linarith [mul_comm ρ ε]
    linarith [add_nonneg hC₁ hC₂, mul_pos hε hρpos]
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg h0']
  linarith

end PenaltyOptimalityAndErrata

end Papers.arxiv_2505_03373
