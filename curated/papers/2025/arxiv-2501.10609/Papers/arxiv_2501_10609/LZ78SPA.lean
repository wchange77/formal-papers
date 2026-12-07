module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pumiao Yan, Jiwon Jeong, Naomi Sagan,
   Tsachy Weissman, "Universal Discrete Filtering With Lookahead or Delay", arXiv:2501.10609,
   https://arxiv.org/abs/2501.10609, DOI: https://doi.org/10.1109/tit.2025.3633236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10609.LZ78Tree
public import Papers.arxiv_2501_10609.InducedFilters

/-!
# LZ78 Sequential Probability Assignments, Input Shifting, Pruning, and Universal Filters

Formalizes the naive and Dirichlet-smoothed LZ78 sequential probability assignments (including the
minimax-optimal $\gamma = 1/2$ specialization), input-shifted multi-pass LZ78 dictionary training,
threshold branch pruning on `lz78Dict w`, and the exact SPA-induced causal, delayed, and lookahead
LZ78 discrete filters from Section VI of `main.tex`.

## Main declarations

- **LZ78 naive and Dirichlet SPAs**:
  - `Papers.arxiv_2501_10609.lz78NaiveScore`,
    `Papers.arxiv_2501_10609.lz78NaiveScore_eq_zero_of_notMem`,
    `Papers.arxiv_2501_10609.sum_lz78NaiveScore_le_one`,
  - `Papers.arxiv_2501_10609.lz78DirichletCond`,
    `Papers.arxiv_2501_10609.toReal_lz78DirichletCond`,
    `Papers.arxiv_2501_10609.lz78DirichletCond_pos`,
  - `Papers.arxiv_2501_10609.lz78HalfDirichletCond`,
    `Papers.arxiv_2501_10609.toReal_lz78HalfDirichletCond`,
  - `Papers.arxiv_2501_10609.lz78DirichletSPA`,
    `Papers.arxiv_2501_10609.lz78HalfDirichletSPA`,
    `Papers.arxiv_2501_10609.jointPMF_lz78DirichletSPA_pos`.
- **Input shifting, threshold pruning, and exact SPA-induced LZ78 filters**:
  - `Papers.arxiv_2501_10609.lz78ShiftedSuffixes`,
    `Papers.arxiv_2501_10609.lz78FeedFromRoot`,
    `Papers.arxiv_2501_10609.lz78ShiftedTrain`,
    `Papers.arxiv_2501_10609.lz78Dict_subset_lz78ShiftedTrain_dict`,
  - `Papers.arxiv_2501_10609.lz78PruneDict`,
    `Papers.arxiv_2501_10609.mem_lz78PruneDict_of_append_mem`,
    `Papers.arxiv_2501_10609.lz78PruneDict_one`,
    `Papers.arxiv_2501_10609.lz78PruneDict_antitone`,
  - `Papers.arxiv_2501_10609.lz78CausalFilter`,
    `Papers.arxiv_2501_10609.lz78DelayFilter`,
    `Papers.arxiv_2501_10609.lz78LookaheadFilter`.

## Source correspondence

Corresponds to `main.tex` Section VI.B (lines 900–908),
Section VI.D.1 Input Shifting (lines 915–920), and Section VI.D.2 LZ78 Tree Pruning (lines 921–923).
`lz78CausalFilter`, `lz78DelayFilter`, and `lz78LookaheadFilter` wrap the exact SPA-induced filters
(Eqs. (7), (9), (11), (13), (15), (16)) with `lz78DirichletSPA`, rather than the heuristic
pre-trained/shifted/pruned branch-count approximations of Algorithm 1.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2501_10609

/-! ### 1. Naive and Dirichlet-smoothed LZ78 sequential probability assignments -/

section LZ78SPAs

noncomputable section

/-- Naive LZ78 sequential probability score `(lz78ChildCount w a : ℝ) / (w.length : ℝ)`
for symbol `a : AZ` given history `w : List AZ` (equal to `0` when `w = []`). -/
def lz78NaiveScore {AZ : Type*} [DecidableEq AZ] (w : List AZ) (a : AZ) : ℝ :=
  (lz78ChildCount w a : ℝ) / (w.length : ℝ)

/-- Definitional unfolding of `lz78NaiveScore`. -/
theorem lz78NaiveScore_def {AZ : Type*} [DecidableEq AZ] (w : List AZ) (a : AZ) :
    lz78NaiveScore w a = (lz78ChildCount w a : ℝ) / (w.length : ℝ) := by
  unfold lz78NaiveScore
  rfl

@[simp, grind =]
theorem lz78NaiveScore_nil {AZ : Type*} [DecidableEq AZ] (a : AZ) :
    lz78NaiveScore ([] : List AZ) a = 0 := by
  simp [lz78NaiveScore_def]

/-- The naive LZ78 score is nonnegative. -/
theorem lz78NaiveScore_nonneg {AZ : Type*} [DecidableEq AZ] (w : List AZ) (a : AZ) :
    0 ≤ lz78NaiveScore w a := by
  rw [lz78NaiveScore_def]
  positivity

/-- The naive LZ78 score is bounded above by `1`. -/
theorem lz78NaiveScore_le_one {AZ : Type*} [DecidableEq AZ] (w : List AZ) (a : AZ) :
    lz78NaiveScore w a ≤ 1 := by
  rw [lz78NaiveScore_def]
  rcases Nat.eq_zero_or_pos w.length with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr (lz78ChildCount_le_seq_length w a)

/-- If `a ∉ w`, the naive LZ78 score `lz78NaiveScore w a` vanishes, causing infinite log loss on
unseen symbols. -/
theorem lz78NaiveScore_eq_zero_of_notMem {AZ : Type*} [DecidableEq AZ] {w : List AZ} {a : AZ}
    (ha : a ∉ w) : lz78NaiveScore w a = 0 := by
  rw [lz78NaiveScore_def, lz78ChildCount_eq_zero_of_notMem ha]
  simp

/-- Summing the naive LZ78 scores over a finite alphabet `AZ` yields at most `1`. -/
theorem sum_lz78NaiveScore_le_one {AZ : Type*} [Fintype AZ] [DecidableEq AZ] (w : List AZ) :
    ∑ a : AZ, lz78NaiveScore w a ≤ 1 := by
  simp_rw [lz78NaiveScore_def]
  rw [← Finset.sum_div]
  rcases Nat.eq_zero_or_pos w.length with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    norm_cast
    exact sum_lz78ChildCount_le_length w

/-- Dirichlet-smoothed LZ78 conditional probability mass function on a finite nonempty alphabet
`AZ` given context sequence `w : List AZ` and smoothing parameter `γ > 0`. -/
def lz78DirichletCond {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    {γ : ℝ} (hγ : 0 < γ) (w : List AZ) : PMF AZ :=
  let denom : ℝ := (∑ b : AZ, (lz78ChildCount w b : ℝ)) + γ * (Fintype.card AZ : ℝ)
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (((lz78ChildCount w a : ℝ) + γ) / denom)) (by
    have hcard_pos : (0 : ℝ) < Fintype.card AZ := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_nn : 0 ≤ ∑ b : AZ, (lz78ChildCount w b : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hdenom_pos : 0 < denom := add_pos_of_nonneg_of_pos hsum_nn (mul_pos hγ hcard_pos)
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦
      div_nonneg (add_nonneg (Nat.cast_nonneg _) hγ.le) hdenom_pos.le]
    have hsum1 : ∑ a : AZ, ((lz78ChildCount w a : ℝ) + γ) / denom = 1 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_comm (Fintype.card AZ : ℝ) γ]
      exact div_self hdenom_pos.ne'
    rw [hsum1, ENNReal.ofReal_one])

/-- Pointwise evaluation of `lz78DirichletCond hγ w` in `ℝ≥0∞`. -/
theorem lz78DirichletCond_apply {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    {γ : ℝ} (hγ : 0 < γ) (w : List AZ) (a : AZ) :
    lz78DirichletCond hγ w a =
      ENNReal.ofReal (((lz78ChildCount w a : ℝ) + γ) /
        ((∑ b : AZ, (lz78ChildCount w b : ℝ)) + γ * (Fintype.card AZ : ℝ))) := by
  unfold lz78DirichletCond
  rfl

/-- Real-valued evaluation formula for the Dirichlet LZ78 conditional PMF. -/
@[simp, grind =]
theorem toReal_lz78DirichletCond {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    {γ : ℝ} (hγ : 0 < γ) (w : List AZ) (a : AZ) :
    (lz78DirichletCond hγ w a).toReal =
      ((lz78ChildCount w a : ℝ) + γ) /
        ((∑ b : AZ, (lz78ChildCount w b : ℝ)) + γ * (Fintype.card AZ : ℝ)) := by
  rw [lz78DirichletCond_apply, ENNReal.toReal_ofReal]
  have hcard_pos : (0 : ℝ) < Fintype.card AZ := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_nn : 0 ≤ ∑ b : AZ, (lz78ChildCount w b : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  exact div_nonneg (add_nonneg (Nat.cast_nonneg _) hγ.le)
    (add_pos_of_nonneg_of_pos hsum_nn (mul_pos hγ hcard_pos)).le

/-- Every symbol receives strictly positive real probability under `lz78DirichletCond`. -/
theorem toReal_lz78DirichletCond_pos {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    {γ : ℝ} (hγ : 0 < γ) (w : List AZ) (a : AZ) :
    0 < (lz78DirichletCond hγ w a).toReal := by
  rw [toReal_lz78DirichletCond]
  have hcard_pos : (0 : ℝ) < Fintype.card AZ := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_nn : 0 ≤ ∑ b : AZ, (lz78ChildCount w b : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  exact div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hγ)
    (add_pos_of_nonneg_of_pos hsum_nn (mul_pos hγ hcard_pos))

/-- Every symbol receives strictly positive probability mass under `lz78DirichletCond`. -/
theorem lz78DirichletCond_pos {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    {γ : ℝ} (hγ : 0 < γ) (w : List AZ) (a : AZ) :
    0 < lz78DirichletCond hγ w a := by
  rw [lz78DirichletCond_apply, ENNReal.ofReal_pos]
  have hcard_pos : (0 : ℝ) < Fintype.card AZ := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_nn : 0 ≤ ∑ b : AZ, (lz78ChildCount w b : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  exact div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hγ)
    (add_pos_of_nonneg_of_pos hsum_nn (mul_pos hγ hcard_pos))

/-- Every symbol has nonzero probability mass under `lz78DirichletCond`. -/
@[simp]
theorem lz78DirichletCond_ne_zero {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    {γ : ℝ} (hγ : 0 < γ) (w : List AZ) (a : AZ) :
    lz78DirichletCond hγ w a ≠ 0 :=
  (lz78DirichletCond_pos hγ w a).ne'

/-- The support of `lz78DirichletCond hγ w` is all of `AZ`. -/
@[simp]
theorem support_lz78DirichletCond {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    {γ : ℝ} (hγ : 0 < γ) (w : List AZ) :
    (lz78DirichletCond hγ w).support = Set.univ := by
  ext a
  simp

/-- On the empty context `[]`, `lz78DirichletCond hγ []` reduces to the uniform distribution
with mass `|AZ|⁻¹` on every symbol. -/
theorem toReal_lz78DirichletCond_nil {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    {γ : ℝ} (hγ : 0 < γ) (a : AZ) :
    (lz78DirichletCond hγ [] a).toReal = (Fintype.card AZ : ℝ)⁻¹ := by
  simp only [toReal_lz78DirichletCond, lz78ChildCount_nil, Nat.cast_zero, zero_add,
    Finset.sum_const_zero]
  rw [div_mul_cancel_left₀ hγ.ne']

/-- Minimax-optimal half-Dirichlet LZ78 conditional PMF (`γ = 1 / 2`) over `AZ` given `w`. -/
def lz78HalfDirichletCond {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    (w : List AZ) : PMF AZ :=
  lz78DirichletCond (by norm_num : (0 : ℝ) < 1 / 2) w

/-- Definitional equation for `lz78HalfDirichletCond`. -/
theorem lz78HalfDirichletCond_def {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    (w : List AZ) :
    lz78HalfDirichletCond w = lz78DirichletCond (by norm_num : (0 : ℝ) < 1 / 2) w := by
  unfold lz78HalfDirichletCond
  rfl

/-- Real-valued evaluation formula for `lz78HalfDirichletCond`. -/
@[simp, grind =]
theorem toReal_lz78HalfDirichletCond {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    (w : List AZ) (a : AZ) :
    (lz78HalfDirichletCond w a).toReal =
      ((lz78ChildCount w a : ℝ) + 1 / 2) /
        ((∑ b : AZ, (lz78ChildCount w b : ℝ)) + (1 / 2 : ℝ) * (Fintype.card AZ : ℝ)) := by
  rw [lz78HalfDirichletCond_def]
  exact toReal_lz78DirichletCond (by norm_num) w a

/-- Every symbol receives strictly positive real probability under `lz78HalfDirichletCond`. -/
theorem toReal_lz78HalfDirichletCond_pos {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    (w : List AZ) (a : AZ) :
    0 < (lz78HalfDirichletCond w a).toReal := by
  rw [lz78HalfDirichletCond_def]
  exact toReal_lz78DirichletCond_pos (by norm_num) w a

/-- Every symbol receives strictly positive probability mass under `lz78HalfDirichletCond`. -/
theorem lz78HalfDirichletCond_pos {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    (w : List AZ) (a : AZ) :
    0 < lz78HalfDirichletCond w a := by
  rw [lz78HalfDirichletCond_def]
  exact lz78DirichletCond_pos (by norm_num) w a

/-- Every symbol has nonzero probability mass under `lz78HalfDirichletCond`. -/
@[simp]
theorem lz78HalfDirichletCond_ne_zero {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    (w : List AZ) (a : AZ) :
    lz78HalfDirichletCond w a ≠ 0 :=
  (lz78HalfDirichletCond_pos w a).ne'

/-- The support of `lz78HalfDirichletCond w` is all of `AZ`. -/
@[simp]
theorem support_lz78HalfDirichletCond {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    (w : List AZ) :
    (lz78HalfDirichletCond w).support = Set.univ := by
  ext a
  simp

/-- Dirichlet-smoothed LZ78 `SequentialProbAssignment` mapping history `h : Fin t → AZ` to
`lz78DirichletCond hγ (List.ofFn h)`. -/
def lz78DirichletSPA {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    {γ : ℝ} (hγ : 0 < γ) : SequentialProbAssignment AZ :=
  fun _ h ↦ lz78DirichletCond hγ (List.ofFn h)

/-- Definitional unfolding of `lz78DirichletSPA`. -/
theorem lz78DirichletSPA_def {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    {γ : ℝ} (hγ : 0 < γ) (t : ℕ) (h : Fin t → AZ) :
    lz78DirichletSPA hγ t h = lz78DirichletCond hγ (List.ofFn h) := by
  unfold lz78DirichletSPA
  rfl

@[simp, grind =]
theorem lz78DirichletSPA_apply {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    {γ : ℝ} (hγ : 0 < γ) (t : ℕ) (h : Fin t → AZ) (a : AZ) :
    lz78DirichletSPA hγ t h a = lz78DirichletCond hγ (List.ofFn h) a := by
  unfold lz78DirichletSPA
  rfl

/-- Minimax-optimal half-Dirichlet (`γ = 1 / 2`) LZ78 `SequentialProbAssignment`. -/
def lz78HalfDirichletSPA {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ] :
    SequentialProbAssignment AZ :=
  lz78DirichletSPA (by norm_num : (0 : ℝ) < 1 / 2)

/-- Definitional unfolding of `lz78HalfDirichletSPA`. -/
theorem lz78HalfDirichletSPA_def {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ] :
    (lz78HalfDirichletSPA : SequentialProbAssignment AZ) =
      lz78DirichletSPA (by norm_num : (0 : ℝ) < 1 / 2) := by
  unfold lz78HalfDirichletSPA
  rfl

/-- Every finite-horizon sequence `z : Fin n → AZ` has strictly positive probability under
`jointPMF (lz78DirichletSPA hγ) n`, guaranteeing finite KL divergence against any noisy law. -/
theorem jointPMF_lz78DirichletSPA_pos {AZ : Type*} [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    {γ : ℝ} (hγ : 0 < γ) (n : ℕ) (z : Fin n → AZ) :
    0 < jointPMF (lz78DirichletSPA hγ) n z := by
  induction n with
  | zero =>
    rw [jointPMF_zero_apply]
    exact zero_lt_one
  | succ n ih =>
    rw [jointPMF_succ_apply]
    exact ENNReal.mul_pos (ih (Fin.init z)).ne' (lz78DirichletCond_ne_zero hγ _ _)

/-- Causal discrete filter induced by `spaCausalFilter` with the Dirichlet LZ78 SPA. -/
def lz78CausalFilter {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    {γ : ℝ} (hγ : 0 < γ) (t : ℕ) (w : Fin (t + 1) → AZ) : AHat :=
  spaCausalFilter Λ M (lz78DirichletSPA hγ) t w

lemma lz78CausalFilter_def {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ] [Nonempty AZ]
    [DecidableEq AZ] [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    {γ : ℝ} (hγ : 0 < γ) (t : ℕ) (w : Fin (t + 1) → AZ) :
    lz78CausalFilter Λ M hγ t w = spaCausalFilter Λ M (lz78DirichletSPA hγ) t w := by
  unfold lz78CausalFilter
  rfl

/-- Delayed discrete filter induced by `spaDelayFilter` with the Dirichlet LZ78 SPA. -/
def lz78DelayFilter {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ] [Nonempty AZ] [DecidableEq AZ]
    [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    {γ : ℝ} (hγ : 0 < γ) (d t : ℕ) (h : Fin ((t + 1) - d) → AZ) : AHat :=
  spaDelayFilter Λ M (lz78DirichletSPA hγ) d t h

lemma lz78DelayFilter_def {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ] [Nonempty AZ]
    [DecidableEq AZ] [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    {γ : ℝ} (hγ : 0 < γ) (d t : ℕ) (h : Fin ((t + 1) - d) → AZ) :
    lz78DelayFilter Λ M hγ d t h = spaDelayFilter Λ M (lz78DirichletSPA hγ) d t h := by
  unfold lz78DelayFilter
  rfl

/-- Lookahead discrete filter induced by `spaLookaheadFilter` with the Dirichlet LZ78 SPA. -/
def lz78LookaheadFilter {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ] [Nonempty AZ]
    [DecidableEq AZ] [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    {γ : ℝ} (hγ : 0 < γ) (t l : ℕ) (w : Fin (t + l + 1) → AZ) : AHat :=
  spaLookaheadFilter Λ M (lz78DirichletSPA hγ) t l w

lemma lz78LookaheadFilter_def {AX AZ AHat : Type*} [Fintype AX] [Fintype AZ] [Nonempty AZ]
    [DecidableEq AZ] [Fintype AHat] [Nonempty AHat] (Λ : AX → AHat → ℝ) (M : Matrix AX AZ ℝ)
    {γ : ℝ} (hγ : 0 < γ) (t l : ℕ) (w : Fin (t + l + 1) → AZ) :
    lz78LookaheadFilter Λ M hγ t l w = spaLookaheadFilter Λ M (lz78DirichletSPA hγ) t l w := by
  unfold lz78LookaheadFilter
  rfl

end

end LZ78SPAs

/-! ### 2. Input shifting and threshold pruning -/

section LZ78Modifications

/-- Input-shifted training sequence family obtained by successively advancing `w : List AZ` by one
symbol at a time (`w.drop 0`, `w.drop 1`, ..., `w.drop (w.length - 1)`). -/
def lz78ShiftedSuffixes {AZ : Type*} : List AZ → List (List AZ)
  | [] => []
  | a :: w => (a :: w) :: lz78ShiftedSuffixes w

/-- Definitional equation for `lz78ShiftedSuffixes`. -/
theorem lz78ShiftedSuffixes_def {AZ : Type*} (w : List AZ) :
    lz78ShiftedSuffixes w =
      match w with
      | [] => []
      | a :: w' => (a :: w') :: lz78ShiftedSuffixes w' := by
  cases w <;> conv_lhs => unfold lz78ShiftedSuffixes

@[simp, grind =]
theorem lz78ShiftedSuffixes_nil {AZ : Type*} :
    lz78ShiftedSuffixes ([] : List AZ) = [] := by
  unfold lz78ShiftedSuffixes
  rfl

@[simp, grind =]
theorem lz78ShiftedSuffixes_cons {AZ : Type*} (a : AZ) (w : List AZ) :
    lz78ShiftedSuffixes (a :: w) = (a :: w) :: lz78ShiftedSuffixes w := by
  conv_lhs => unfold lz78ShiftedSuffixes

/-- The number of input-shifted suffixes of `w` equals `w.length`. -/
@[simp, grind =]
theorem length_lz78ShiftedSuffixes {AZ : Type*} (w : List AZ) :
    (lz78ShiftedSuffixes w).length = w.length := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]

/-- Equivalence between `lz78ShiftedSuffixes w` and `(List.range w.length).map w.drop`. -/
theorem lz78ShiftedSuffixes_eq_map_range {AZ : Type*} (w : List AZ) :
    lz78ShiftedSuffixes w = (List.range w.length).map w.drop := by
  induction w with
  | nil => simp
  | cons a w ih =>
      rw [lz78ShiftedSuffixes_cons, List.length_cons, List.range_succ_eq_map,
        List.map_cons, List.drop_zero, List.map_map, ih]
      rfl

/-- Every element of `lz78ShiftedSuffixes w` is nonempty. -/
theorem ne_nil_of_mem_lz78ShiftedSuffixes {AZ : Type*} {w u : List AZ}
    (hu : u ∈ lz78ShiftedSuffixes w) : u ≠ [] := by
  induction w with
  | nil => simp at hu
  | cons a w ih =>
      simp only [lz78ShiftedSuffixes_cons, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact List.cons_ne_nil _ _
      · exact ih hu

/-- The input-shifted suffixes of `w` are precisely the nonempty suffixes of `w`. -/
theorem mem_lz78ShiftedSuffixes_iff {AZ : Type*} {w u : List AZ} :
    u ∈ lz78ShiftedSuffixes w ↔ u ≠ [] ∧ u <:+ w := by
  induction w with
  | nil => simp
  | cons a w ih =>
      simp only [lz78ShiftedSuffixes_cons, List.mem_cons, ih, List.suffix_cons_iff]
      constructor
      · rintro (rfl | ⟨hne, hsuf⟩)
        · exact ⟨List.cons_ne_nil _ _, Or.inl rfl⟩
        · exact ⟨hne, Or.inr hsuf⟩
      · rintro ⟨hne, rfl | hsuf⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, hsuf⟩

/-- The list `lz78ShiftedSuffixes w` has no duplicate sequences. -/
theorem nodup_lz78ShiftedSuffixes {AZ : Type*} (w : List AZ) :
    (lz78ShiftedSuffixes w).Nodup := by
  induction w with
  | nil => simp
  | cons a w ih =>
      rw [lz78ShiftedSuffixes_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih⟩
      have hlen : (a :: w).length ≤ w.length :=
        (mem_lz78ShiftedSuffixes_iff.mp hmem).2.length_le
      simp at hlen

/-- Grow an existing LZ78 parsing state `s` on sequence `u` by resetting `active` to the root `[]`
and stepping through `u` via `lz78Step`. -/
def lz78FeedFromRoot {AZ : Type*} [DecidableEq AZ] (s : LZ78State AZ) (u : List AZ) :
    LZ78State AZ :=
  u.foldl lz78Step { dict := s.dict, phrases := s.phrases, active := [] }

/-- Definitional equation for `lz78FeedFromRoot`. -/
theorem lz78FeedFromRoot_def {AZ : Type*} [DecidableEq AZ] (s : LZ78State AZ) (u : List AZ) :
    lz78FeedFromRoot s u =
      u.foldl lz78Step { dict := s.dict, phrases := s.phrases, active := [] } := by
  unfold lz78FeedFromRoot
  rfl

/-- Input-shifted LZ78 training state obtained by initializing at the root and feeding every
shifted suffix in `lz78ShiftedSuffixes w` starting from the root. -/
def lz78ShiftedTrain {AZ : Type*} [DecidableEq AZ] (w : List AZ) : LZ78State AZ :=
  (lz78ShiftedSuffixes w).foldl lz78FeedFromRoot (LZ78State.init AZ)

/-- Definitional equation for `lz78ShiftedTrain`. -/
theorem lz78ShiftedTrain_def {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    lz78ShiftedTrain w =
      (lz78ShiftedSuffixes w).foldl lz78FeedFromRoot (LZ78State.init AZ) := by
  unfold lz78ShiftedTrain
  rfl

@[simp, grind =]
theorem lz78ShiftedTrain_nil {AZ : Type*} [DecidableEq AZ] :
    lz78ShiftedTrain ([] : List AZ) = LZ78State.init AZ := by
  simp [lz78ShiftedTrain_def]

private lemma dict_subset_step {AZ : Type*} [DecidableEq AZ] (s : LZ78State AZ) (a : AZ) :
    s.dict ⊆ (lz78Step s a).dict := by
  by_cases hmem : s.active ++ [a] ∈ s.dict
  · simp [hmem]
  · rw [lz78Step_of_notMem hmem]
    exact Finset.subset_insert _ _

private lemma dict_subset_foldl_step {AZ : Type*} [DecidableEq AZ] (u : List AZ) :
    ∀ s : LZ78State AZ, s.dict ⊆ (u.foldl lz78Step s).dict := by
  induction u with
  | nil => intro s; simp
  | cons a u ih =>
      intro s
      rw [List.foldl_cons]
      exact (dict_subset_step s a).trans (ih (lz78Step s a))

private lemma dict_subset_feedFromRoot {AZ : Type*} [DecidableEq AZ] (s : LZ78State AZ)
    (u : List AZ) : s.dict ⊆ (lz78FeedFromRoot s u).dict := by
  rw [lz78FeedFromRoot_def]
  exact dict_subset_foldl_step u { dict := s.dict, phrases := s.phrases, active := [] }

private lemma lz78Invariant_feedFromRoot {AZ : Type*} [DecidableEq AZ] {s : LZ78State AZ}
    (hs : LZ78Invariant s) (u : List AZ) : LZ78Invariant (lz78FeedFromRoot s u) := by
  rw [lz78FeedFromRoot_def]
  have hs0 : LZ78Invariant { dict := s.dict, phrases := s.phrases, active := [] } :=
    ⟨hs.nil_mem_dict, hs.prefix_closed, hs.nil_mem_dict, hs.phrases_ne_nil, hs.phrases_nodup,
      hs.mem_dict_iff⟩
  exact (lz78Invariant_foldl u hs0).1

private lemma lz78Invariant_shiftedTrain {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    LZ78Invariant (lz78ShiftedTrain w) := by
  rw [lz78ShiftedTrain_def]
  have hgen : ∀ (seqs : List (List AZ)) {s : LZ78State AZ},
      LZ78Invariant s → LZ78Invariant (seqs.foldl lz78FeedFromRoot s) := by
    intro seqs
    induction seqs with
    | nil => intro s hs; exact hs
    | cons u seqs ih =>
        intro s hs
        rw [List.foldl_cons]
        exact ih (lz78Invariant_feedFromRoot hs u)
  exact hgen (lz78ShiftedSuffixes w) (lz78Invariant_init AZ)

/-- The root `[]` belongs to the input-shifted LZ78 dictionary `(lz78ShiftedTrain w).dict`. -/
theorem nil_mem_lz78ShiftedTrain_dict {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    [] ∈ (lz78ShiftedTrain w).dict :=
  (lz78Invariant_shiftedTrain w).nil_mem_dict

/-- The input-shifted LZ78 dictionary `(lz78ShiftedTrain w).dict` is prefix-closed. -/
theorem mem_lz78ShiftedTrain_dict_of_append_mem {AZ : Type*} [DecidableEq AZ] {w u v : List AZ}
    (huv : u ++ v ∈ (lz78ShiftedTrain w).dict) : u ∈ (lz78ShiftedTrain w).dict :=
  (lz78Invariant_shiftedTrain w).prefix_closed u v huv

/-- Every phrase emitted during input-shifted training is distinct. -/
theorem nodup_lz78ShiftedTrain_phrases {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    (lz78ShiftedTrain w).phrases.Nodup :=
  (lz78Invariant_shiftedTrain w).phrases_nodup

/-- The number of non-root nodes in `(lz78ShiftedTrain w).dict` equals the number of phrases
emitted during input-shifted training. -/
theorem card_lz78ShiftedTrain_dict_sub_one_eq_length_phrases {AZ : Type*} [DecidableEq AZ]
    (w : List AZ) :
    (lz78ShiftedTrain w).dict.card - 1 = (lz78ShiftedTrain w).phrases.length := by
  have hinv := lz78Invariant_shiftedTrain w
  have hnot : ([] : List AZ) ∉ (lz78ShiftedTrain w).phrases.toFinset := by
    rw [List.mem_toFinset]
    exact fun h ↦ hinv.phrases_ne_nil [] h rfl
  have hdict : (lz78ShiftedTrain w).dict = insert [] (lz78ShiftedTrain w).phrases.toFinset := by
    ext u
    simp only [Finset.mem_insert, List.mem_toFinset]
    exact hinv.mem_dict_iff u
  rw [hdict, Finset.card_insert_of_notMem hnot,
    List.toFinset_card_of_nodup hinv.phrases_nodup, Nat.add_sub_cancel]

/-- Input-shifted training extends the standard LZ78 dictionary: `lz78Dict w ⊆
(lz78ShiftedTrain w).dict`. -/
theorem lz78Dict_subset_lz78ShiftedTrain_dict {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    lz78Dict w ⊆ (lz78ShiftedTrain w).dict := by
  cases w with
  | nil => simp
  | cons a w' =>
      rw [lz78ShiftedTrain_def, lz78ShiftedSuffixes_cons, List.foldl_cons]
      have hfirst : lz78FeedFromRoot (LZ78State.init AZ) (a :: w') = lz78Parse (a :: w') := by
        rw [lz78FeedFromRoot_def, lz78Parse_def]
        rfl
      rw [hfirst, lz78Dict_def]
      have hfold : ∀ (seqs : List (List AZ)) (s : LZ78State AZ),
          s.dict ⊆ (seqs.foldl lz78FeedFromRoot s).dict := by
        intro seqs
        induction seqs with
        | nil => intro s; simp
        | cons u seqs ih =>
            intro s
            rw [List.foldl_cons]
            exact (dict_subset_feedFromRoot s u).trans (ih (lz78FeedFromRoot s u))
      exact hfold (lz78ShiftedSuffixes w') (lz78Parse (a :: w'))

/-- Threshold-pruned LZ78 dictionary retaining the root `[]` and every node `u ∈ lz78Dict w` whose
traversal count `lz78NodeCount w u` is at least `nTh`. -/
@[expose] def lz78PruneDict {AZ : Type*} [DecidableEq AZ] (w : List AZ) (nTh : ℕ) :
    Finset (List AZ) :=
  insert [] ((lz78Dict w).filter (fun u ↦ nTh ≤ lz78NodeCount w u))

/-- Definitional equation for `lz78PruneDict`. -/
theorem lz78PruneDict_def {AZ : Type*} [DecidableEq AZ] (w : List AZ) (nTh : ℕ) :
    lz78PruneDict w nTh = insert [] ((lz78Dict w).filter (fun u ↦ nTh ≤ lz78NodeCount w u)) :=
  rfl

@[simp]
theorem nil_mem_lz78PruneDict {AZ : Type*} [DecidableEq AZ] (w : List AZ) (nTh : ℕ) :
    [] ∈ lz78PruneDict w nTh := by
  rw [lz78PruneDict_def]
  exact Finset.mem_insert_self _ _

/-- Membership characterization for `lz78PruneDict`. -/
theorem mem_lz78PruneDict_iff {AZ : Type*} [DecidableEq AZ] {w u : List AZ} {nTh : ℕ} :
    u ∈ lz78PruneDict w nTh ↔ u = [] ∨ (u ∈ lz78Dict w ∧ nTh ≤ lz78NodeCount w u) := by
  rw [lz78PruneDict_def, Finset.mem_insert, Finset.mem_filter]

/-- Every pruned dictionary is a sub-dictionary of `lz78Dict w`. -/
theorem lz78PruneDict_subset {AZ : Type*} [DecidableEq AZ] (w : List AZ) (nTh : ℕ) :
    lz78PruneDict w nTh ⊆ lz78Dict w := by
  intro u hu
  rw [mem_lz78PruneDict_iff] at hu
  rcases hu with rfl | ⟨hu, _⟩
  · exact nil_mem_lz78Dict w
  · exact hu

/-- Pruning at threshold `0` leaves `lz78Dict w` unchanged. -/
@[simp, grind =]
theorem lz78PruneDict_zero {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    lz78PruneDict w 0 = lz78Dict w := by
  ext u
  rw [mem_lz78PruneDict_iff]
  constructor
  · rintro (rfl | ⟨hu, _⟩)
    · exact nil_mem_lz78Dict w
    · exact hu
  · intro hu
    exact Or.inr ⟨hu, Nat.zero_le _⟩

/-- Pruning at threshold `1` leaves `lz78Dict w` unchanged, because every non-root node in
`lz78Dict w` is traversed by at least one completed phrase. -/
theorem lz78PruneDict_one {AZ : Type*} [DecidableEq AZ] (w : List AZ) :
    lz78PruneDict w 1 = lz78Dict w := by
  ext u
  rw [mem_lz78PruneDict_iff]
  constructor
  · rintro (rfl | ⟨hu, _⟩)
    · exact nil_mem_lz78Dict w
    · exact hu
  · intro hu
    by_cases hnil : u = []
    · exact Or.inl hnil
    · exact Or.inr ⟨hu, one_le_lz78NodeCount_of_mem_dict hu hnil⟩

/-- The pruned LZ78 dictionary is antitone in the threshold parameter `nTh`. -/
theorem lz78PruneDict_antitone {AZ : Type*} [DecidableEq AZ] (w : List AZ) {m n : ℕ}
    (hmn : m ≤ n) : lz78PruneDict w n ⊆ lz78PruneDict w m := by
  intro u hu
  rw [mem_lz78PruneDict_iff] at hu ⊢
  rcases hu with rfl | ⟨hu, hn⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hu, hmn.trans hn⟩

/-- Every threshold-pruned LZ78 dictionary remains prefix-closed. -/
theorem mem_lz78PruneDict_of_append_mem {AZ : Type*} [DecidableEq AZ] {w u v : List AZ}
    {nTh : ℕ} (huv : u ++ v ∈ lz78PruneDict w nTh) : u ∈ lz78PruneDict w nTh := by
  rw [mem_lz78PruneDict_iff] at huv ⊢
  rcases huv with heq | ⟨hdict, hcnt⟩
  · exact Or.inl (List.append_eq_nil_iff.mp heq).1
  · exact Or.inr ⟨mem_lz78Dict_of_append_mem hdict,
      hcnt.trans (lz78NodeCount_antitone w ⟨v, rfl⟩)⟩

/-- Above `(lz78CompletedPhrases w).length`, threshold pruning collapses `lz78Dict w` to `{[]}`. -/
theorem lz78PruneDict_eq_singleton_nil_of_lt {AZ : Type*} [DecidableEq AZ] {w : List AZ}
    {nTh : ℕ} (hlt : (lz78CompletedPhrases w).length < nTh) :
    lz78PruneDict w nTh = {[]} := by
  ext u
  rw [mem_lz78PruneDict_iff, Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨_, hcnt⟩)
    · rfl
    · exfalso
      exact absurd (hcnt.trans (lz78NodeCount_le_length w u)) (not_le.mpr hlt)
  · rintro rfl
    exact Or.inl rfl

/-- Cardinality of the pruned dictionary never exceeds `(lz78Dict w).card`. -/
theorem card_lz78PruneDict_le {AZ : Type*} [DecidableEq AZ] (w : List AZ) (nTh : ℕ) :
    (lz78PruneDict w nTh).card ≤ (lz78Dict w).card :=
  Finset.card_le_card (lz78PruneDict_subset w nTh)

end LZ78Modifications

end Papers.arxiv_2501_10609
