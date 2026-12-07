module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjie Fan, Matteo Sesia, "Interpretable
   Multivariate Conformal Prediction with Fast Transductive Standardization", arXiv:2512.15383
   (v1), https://arxiv.org/abs/2512.15383v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.ConformalPrediction
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Empirical Conformal Quantiles and Multivariate Prediction Set Forms

Empirical $(1 - \alpha)$ conformal quantiles on `EReal`, exact order-statistic identification on
$\{s_1, \dots, s_n, +\infty\}$, hyper-rectangular and residual-threshold prediction sets, scalar
dimension-reduction conformal sets, mean and quantile regression residual maps, and Bonferroni and
unscaled $\ell_\infty$ conformal baselines for `arXiv:2512.15383v1` under standard Lean axioms.

## Main declarations

- `uniformCalibWeight`, `uniformTestWeight`, `conformalQuantile`, `conformalRank`: finite-sample
  $(1 - \alpha)$ conformal quantile built on `Statistics.weightedConformalQuantile`.
- `conformalQuantile_le_coe_iff`, `conformalQuantile_eq_orderStatistic`, `conformalQuantile_mono`,
  `conformalQuantile_comp_perm`, `conformalQuantile_lt_top_iff`, `conformalQuantile_eq_top_of_lt`,
  `conformalQuantile_le_sup`, `inf_le_conformalQuantile`: Galois connection, exact identification
  with `TauCeti.orderStatistic`, monotonicity, symmetry, and finiteness criteria.
- `hyperRectSet`, `thresholdPredSet`, `scalarPredSet`, `absMeanResidual`, `signedCqrResidual`,
  `truncatedCqrResidual`, `thresholdPredSet_abs_signedCqrResidual_ne_hyperRectSet`,
  `bonferroniPredSet`, `unscaledMaxScore`, `unscaledMaxPredSet`: multivariate conformal prediction
  set constructions, explicit rectangular forms, and counterexample to `body.tex:208`.

## Source correspondence

- `body.tex:67-69`: `conformalQuantile`, `conformalRank`, `conformalQuantile_eq_orderStatistic`.
- `body.tex:87-100`: `hyperRectSet`, `mem_hyperRectSet_iff`.
- `body.tex:112-131`: `absMeanResidual`, `signedCqrResidual`, `truncatedCqrResidual`.
- `body.tex:137-154`:
  `thresholdPredSet`, `scalarPredSet`, `bonferroniPredSet`, `unscaledMaxScore`,
  `unscaledMaxPredSet`.
- `body.tex:204-212`:
  `thresholdPredSet_absMeanResidual_eq_hyperRectSet`,
  `thresholdPredSet_truncatedCqrResidual_eq_hyperRectSet`,
  `thresholdPredSet_abs_signedCqrResidual_ne_hyperRectSet`.
- `supplementary.tex:21-43`:
  `bonferroniPredSet`, `unscaledMaxPredSet`.

## Formalization Notes

- `body.tex:208-212` writes $|\max\{\hat{f}^{\mathrm{lo}}_j(X) - Y_j,
  Y_j - \hat{f}^{\mathrm{hi}}_j(X)\}|$ with an absolute value rather than zero-truncation
  $\max\{0, \cdot\}$ (`body.tex:128`), under which interior points fail the residual threshold;
  witnessed by `thresholdPredSet_abs_signedCqrResidual_ne_hyperRectSet` and repaired by
  `thresholdPredSet_truncatedCqrResidual_eq_hyperRectSet`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2512_15383

/-! ### Empirical Conformal Quantile and Order-Statistic Characterization -/

section ConformalQuantile

variable {n : ℕ}

/-- Uniform calibration weights $1 / (n + 1)$ on `Fin n`. -/
noncomputable def uniformCalibWeight (n : ℕ) : Fin n → ℝ :=
  Statistics.conformalNormWeight (fun _ : Fin n ↦ (1 : ℝ))

theorem uniformCalibWeight_def (n : ℕ) :
    uniformCalibWeight n = Statistics.conformalNormWeight (fun _ : Fin n ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem uniformCalibWeight_apply (i : Fin n) :
    uniformCalibWeight n i = 1 / ((n : ℝ) + 1) := by
  rw [uniformCalibWeight_def, Statistics.conformalNormWeight_const_one]

/-- Uniform test weight $1 / (n + 1)$ placed at $+\infty$. -/
noncomputable def uniformTestWeight (n : ℕ) : ℝ :=
  Statistics.conformalTestWeight (fun _ : Fin n ↦ (1 : ℝ))

theorem uniformTestWeight_def (n : ℕ) :
    uniformTestWeight n = Statistics.conformalTestWeight (fun _ : Fin n ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem uniformTestWeight_eq (n : ℕ) :
    uniformTestWeight n = 1 / ((n : ℝ) + 1) := by
  rw [uniformTestWeight_def, Statistics.conformalTestWeight_const_one]

/-- Empirical $(1 - \alpha)$ conformal quantile $\hat{Q}_{1-\alpha}(s_1, \dots, s_n) \in
\overline{\mathbb{R}}$, equal to the $\lceil (1 - \alpha)(n + 1) \rceil$-th smallest element of
$\{s_1, \dots, s_n, +\infty\}$. -/
noncomputable def conformalQuantile (α : ℝ) (s : Fin n → ℝ) : EReal :=
  Statistics.weightedConformalQuantile (uniformCalibWeight n) (uniformTestWeight n) s (1 - α)

theorem conformalQuantile_def (α : ℝ) (s : Fin n → ℝ) :
    conformalQuantile α s =
      Statistics.weightedConformalQuantile (uniformCalibWeight n) (uniformTestWeight n) s
        (1 - α) := by rfl

/-- Rank index $\lceil (1 - \alpha)(n + 1) \rceil \in \mathbb{N}$ of the conformal quantile. -/
noncomputable def conformalRank (n : ℕ) (α : ℝ) : ℕ :=
  ⌈(1 - α) * ((n : ℝ) + 1)⌉₊

theorem conformalRank_def (n : ℕ) (α : ℝ) :
    conformalRank n α = ⌈(1 - α) * ((n : ℝ) + 1)⌉₊ := by rfl

theorem conformalRank_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < conformalRank n α := by
  rw [conformalRank_def, Nat.ceil_pos]
  exact mul_pos (sub_pos.mpr hα.2) (by positivity)

theorem conformalRank_le_succ {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    conformalRank n α ≤ n + 1 := by
  rw [conformalRank_def, Nat.ceil_le]
  have h1 : 1 - α ≤ 1 := by linarith [hα.1]
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  calc (1 - α) * ((n : ℝ) + 1) ≤ 1 * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right h1 hn
    _ = ((n + 1 : ℕ) : ℝ) := by push_cast; ring

private lemma uniformCalibWeight_nonneg (i : Fin n) : 0 ≤ uniformCalibWeight n i := by
  rw [uniformCalibWeight_apply]; positivity

private lemma uniformTestWeight_nonneg : 0 ≤ uniformTestWeight n := by
  rw [uniformTestWeight_eq]; positivity

private lemma sum_uniformWeights_eq_one :
    (∑ i : Fin n, uniformCalibWeight n i) + uniformTestWeight n = 1 := by
  rw [uniformCalibWeight_def, uniformTestWeight_def]
  exact Statistics.sum_conformalNormWeight_add_test_eq_one (fun _ : Fin n ↦ zero_le_one)

/-- Galois connection for `conformalQuantile` against real thresholds when $\alpha \in (0, 1)$. -/
theorem conformalQuantile_le_coe_iff {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (s : Fin n → ℝ) (t : ℝ) :
    conformalQuantile α s ≤ (t : EReal) ↔
      conformalRank n α ≤ #{i : Fin n | s i ≤ t} := by
  have hlevel : 1 - α ≤ (∑ i : Fin n, uniformCalibWeight n i) + uniformTestWeight n := by
    rw [sum_uniformWeights_eq_one]; linarith [hα.1]
  rw [conformalQuantile_def,
    Statistics.weightedConformalQuantile_le_iff uniformCalibWeight_nonneg
      uniformTestWeight_nonneg hlevel,
    Statistics.weightedConformalCdf_coe uniformCalibWeight_nonneg, conformalRank_def, Nat.ceil_le]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [uniformCalibWeight_apply, Finset.sum_const, nsmul_eq_mul]
  rw [show (#{i : Fin n | s i ≤ t} : ℝ) * (1 / ((n : ℝ) + 1)) =
      (#{i : Fin n | s i ≤ t} : ℝ) / ((n : ℝ) + 1) by ring, le_div_iff₀ hn_pos]

/-- Exact identification of `conformalQuantile` with the $\lceil (1 - \alpha)(n + 1) \rceil$-th
order statistic (`TauCeti.orderStatistic`) of $\{s_1, \dots, s_n, +\infty\}$. -/
theorem conformalQuantile_eq_orderStatistic {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (s : Fin n → ℝ) :
    conformalQuantile α s =
      TauCeti.orderStatistic
        ⟨conformalRank n α - 1,
          Nat.sub_lt_right_of_lt_add (conformalRank_pos hα)
            (Nat.lt_succ_of_le (conformalRank_le_succ hα))⟩
        (Fin.snoc (fun i ↦ (s i : EReal)) ⊤) := by
  let sExt : Fin (n + 1) → EReal := Fin.snoc (fun i ↦ (s i : EReal)) ⊤
  let idx : Fin (n + 1) :=
    ⟨conformalRank n α - 1,
      Nat.sub_lt_right_of_lt_add (conformalRank_pos hα)
        (Nat.lt_succ_of_le (conformalRank_le_succ hα))⟩
  have hk_pos : 1 ≤ conformalRank n α := conformalRank_pos hα
  have hlevel : 1 - α ≤ (∑ i : Fin n, uniformCalibWeight n i) + uniformTestWeight n := by
    rw [sum_uniformWeights_eq_one]; linarith [hα.1]
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [TauCeti.orderStatistic_le_iff]
  have hidx_lt : ∀ m : ℕ, (idx : ℕ) < m ↔ conformalRank n α ≤ m := fun m ↦ by
    dsimp [idx]; omega
  rw [hidx_lt]
  induction t using EReal.rec with
  | bot =>
    rw [conformalQuantile_def,
      Statistics.weightedConformalQuantile_le_iff uniformCalibWeight_nonneg
        uniformTestWeight_nonneg hlevel,
      Statistics.weightedConformalCdf_bot]
    have hemp : ({j : Fin (n + 1) | sExt j ≤ ⊥} : Finset (Fin (n + 1))) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun j _ ↦ ?_
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [sExt]
      · simp [sExt, EReal.coe_ne_bot]
    rw [hemp, Finset.card_empty]
    exact ⟨fun h ↦ by linarith [hα.2], fun h ↦ by omega⟩
  | coe x =>
    rw [conformalQuantile_le_coe_iff hα]
    have hcard : #{j : Fin (n + 1) | sExt j ≤ (x : EReal)} = #{i : Fin n | s i ≤ x} := by
      have hbij : ({j : Fin (n + 1) | sExt j ≤ (x : EReal)} : Finset (Fin (n + 1))) =
          ({i : Fin n | s i ≤ x} : Finset (Fin n)).map
            ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [sExt, Fin.castSucc_ne_last]
        · simp [sExt, EReal.coe_le_coe_iff]
      rw [hbij, Finset.card_map]
    rw [hcard]
  | top =>
    have hle_top : conformalQuantile α s ≤ ⊤ := le_top
    have huniv : ({j : Fin (n + 1) | sExt j ≤ ⊤} : Finset (Fin (n + 1))) = Finset.univ :=
      Finset.filter_eq_self.mpr fun _ _ ↦ le_top
    rw [huniv, Finset.card_univ, Fintype.card_fin]
    exact ⟨fun _ ↦ conformalRank_le_succ hα, fun _ ↦ hle_top⟩

/-- Pointwise monotonicity of `conformalQuantile` with respect to the score vector. -/
theorem conformalQuantile_mono {α : ℝ} {s₁ s₂ : Fin n → ℝ} (h : ∀ i, s₁ i ≤ s₂ i) :
    conformalQuantile α s₁ ≤ conformalQuantile α s₂ := by
  rw [conformalQuantile_def, conformalQuantile_def, Statistics.weightedConformalQuantile_def,
    Statistics.weightedConformalQuantile_def]
  refine sInf_le_sInf fun t ht ↦ ?_
  rw [Set.mem_ofPred_eq] at ht ⊢
  refine ht.trans ?_
  induction t using EReal.rec with
  | bot => simp
  | coe x =>
    simp only [Statistics.weightedConformalCdf_coe uniformCalibWeight_nonneg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
      (fun i _ _ ↦ uniformCalibWeight_nonneg i)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (h i).trans hi
  | top =>
    rw [Statistics.weightedConformalCdf_top uniformCalibWeight_nonneg uniformTestWeight_nonneg,
      Statistics.weightedConformalCdf_top uniformCalibWeight_nonneg uniformTestWeight_nonneg]

/-- Permutation invariance of `conformalQuantile` in the calibration scores. -/
@[simp, grind =]
theorem conformalQuantile_comp_perm {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (s : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    conformalQuantile α (s ∘ σ) = conformalQuantile α s := by
  refine eq_of_forall_ge_iff fun t ↦ ?_
  induction t using EReal.rec with
  | bot =>
    have hne₁ : conformalQuantile α (s ∘ σ) ≠ ⊥ := by
      rw [conformalQuantile_def]
      exact Statistics.weightedConformalQuantile_ne_bot uniformCalibWeight_nonneg
        (uniformTestWeight n) (s ∘ σ) (sub_pos.mpr hα.2)
    have hne₂ : conformalQuantile α s ≠ ⊥ := by
      rw [conformalQuantile_def]
      exact Statistics.weightedConformalQuantile_ne_bot uniformCalibWeight_nonneg
        (uniformTestWeight n) s (sub_pos.mpr hα.2)
    simp [le_bot_iff, hne₁, hne₂]
  | coe x =>
    rw [conformalQuantile_le_coe_iff hα, conformalQuantile_le_coe_iff hα]
    have hcard : #{i : Fin n | (s ∘ σ) i ≤ x} = #{i : Fin n | s i ≤ x} :=
      Finset.card_equiv σ (by simp)
    rw [hcard]
  | top =>
    simp

/-- Finiteness criterion: for $\alpha \in (0, 1)$, $\hat{Q}_{1-\alpha}(s) < +\infty$ iff
$1 / \alpha - 1 \le n$. -/
theorem conformalQuantile_lt_top_iff {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (s : Fin n → ℝ) :
    conformalQuantile α s < ⊤ ↔ 1 / α - 1 ≤ (n : ℝ) := by
  rw [conformalQuantile_def,
    Statistics.weightedConformalQuantile_lt_top_iff uniformCalibWeight_nonneg]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := hα.1
  have hsum : ∑ i : Fin n, uniformCalibWeight n i = (n : ℝ) / ((n : ℝ) + 1) := by
    simp only [uniformCalibWeight_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hsum, le_div_iff₀ hn_pos]
  constructor
  · intro h
    have h1 : 1 ≤ α * ((n : ℝ) + 1) := by nlinarith
    rw [sub_le_iff_le_add, div_le_iff₀ hα_pos]
    linarith
  · intro h
    have h1 : 1 ≤ α * ((n : ℝ) + 1) := by
      have := (div_le_iff₀ hα_pos).mp (sub_le_iff_le_add.mp h)
      linarith
    nlinarith

/-- When $n < 1 / \alpha - 1$ for $\alpha \in (0, 1)$, `conformalQuantile` evaluates to $\top$. -/
theorem conformalQuantile_eq_top_of_lt {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hn : (n : ℝ) < 1 / α - 1) (s : Fin n → ℝ) :
    conformalQuantile α s = ⊤ := by
  rw [← not_lt_top_iff, conformalQuantile_lt_top_iff hα, not_le]
  exact hn

/-- Upper bound by the maximum calibration score whenever $1 / \alpha - 1 \le n$ and $n > 0$. -/
theorem conformalQuantile_le_sup {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hn : 0 < n) (hfin : 1 / α - 1 ≤ (n : ℝ)) (s : Fin n → ℝ) :
    conformalQuantile α s ≤
      ((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) s : ℝ) : EReal) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  rw [conformalQuantile_le_coe_iff hα]
  have hfilt : ({i : Fin n | s i ≤ Finset.univ.sup' hne s} : Finset (Fin n)) = Finset.univ :=
    Finset.filter_eq_self.mpr fun i hi ↦ Finset.le_sup' s hi
  rw [hfilt, Finset.card_univ, Fintype.card_fin, conformalRank_def, Nat.ceil_le]
  have hα_pos : 0 < α := hα.1
  have h1 : 1 ≤ α * ((n : ℝ) + 1) := by
    have := (div_le_iff₀ hα_pos).mp (sub_le_iff_le_add.mp hfin)
    linarith
  nlinarith

/-- Lower bound by the minimum calibration score whenever $\alpha \in (0, 1)$ and $n > 0$. -/
theorem inf_le_conformalQuantile {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hn : 0 < n) (s : Fin n → ℝ) :
    ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) s : ℝ) : EReal) ≤
      conformalQuantile α s := by
  rw [conformalQuantile_def,
    Statistics.coe_le_weightedConformalQuantile_iff uniformCalibWeight_nonneg (sub_pos.mpr hα.2)]
  intro I hI
  have hIne : I.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hI
    linarith [hα.2]
  obtain ⟨i, hi⟩ := hIne
  exact ⟨i, hi, Finset.inf'_le s (Finset.mem_univ i)⟩

end ConformalQuantile

/-! ### Prediction Set Forms and Residual Constructions -/

section PredictionSets

variable {X : Type*} {d n : ℕ}

/-- Axis-aligned hyper-rectangular prediction set $\prod_{j=1}^d [L_j, U_j] \subseteq
\mathbb{R}^d$. -/
def hyperRectSet (L U : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {y | ∀ j, L j ≤ y j ∧ y j ≤ U j}

theorem hyperRectSet_def (L U : Fin d → ℝ) :
    hyperRectSet L U = {y | ∀ j, L j ≤ y j ∧ y j ≤ U j} := by rfl

@[simp, grind =]
theorem mem_hyperRectSet_iff {L U y : Fin d → ℝ} :
    y ∈ hyperRectSet L U ↔ ∀ j, L j ≤ y j ∧ y j ≤ U j := by rfl

/-- Coordinatewise threshold prediction set
$\{y \in \mathbb{R}^d : \forall j,\; 0 \le E_j(x, y) \le W_j\}$ for $W_j \in \overline{\mathbb{R}}$.
-/
def thresholdPredSet (EFn : X → (Fin d → ℝ) → (Fin d → ℝ)) (W : Fin d → EReal) (x : X) :
    Set (Fin d → ℝ) :=
  {y | ∀ j, 0 ≤ EFn x y j ∧ (EFn x y j : EReal) ≤ W j}

theorem thresholdPredSet_def (EFn : X → (Fin d → ℝ) → (Fin d → ℝ)) (W : Fin d → EReal) (x : X) :
    thresholdPredSet EFn W x = {y | ∀ j, 0 ≤ EFn x y j ∧ (EFn x y j : EReal) ≤ W j} := by rfl

@[simp, grind =]
theorem mem_thresholdPredSet_iff {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {W : Fin d → EReal}
    {x : X} {y : Fin d → ℝ} :
    y ∈ thresholdPredSet EFn W x ↔ ∀ j, 0 ≤ EFn x y j ∧ (EFn x y j : EReal) ≤ W j := by rfl

/-- Coordinatewise monotonicity of `thresholdPredSet` in the upper threshold vector `W`. -/
theorem thresholdPredSet_mono {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)} {W₁ W₂ : Fin d → EReal}
    (hW : ∀ j, W₁ j ≤ W₂ j) (x : X) :
    thresholdPredSet EFn W₁ x ⊆ thresholdPredSet EFn W₂ x :=
  fun _ hy j ↦ ⟨(hy j).1, (hy j).2.trans (hW j)⟩

/-- Scalar dimension-reduction conformal prediction set
$\{y \in \mathbb{R}^d : (\Phi(E(x, y)) : \overline{\mathbb{R}}) \le \hat{Q}_{1-\alpha}(s)\}$ built
directly on `Statistics.conformalPredictionSet`. -/
noncomputable def scalarPredSet (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (Φ : (Fin d → ℝ) → ℝ) (s : Fin n → ℝ) (α : ℝ) (x : X) : Set (Fin d → ℝ) :=
  Statistics.conformalPredictionSet Set.univ (fun x' y ↦ Φ (EFn x' y))
    (conformalQuantile α s) x

theorem scalarPredSet_def (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (Φ : (Fin d → ℝ) → ℝ) (s : Fin n → ℝ) (α : ℝ) (x : X) :
    scalarPredSet EFn Φ s α x =
      Statistics.conformalPredictionSet Set.univ (fun x' y ↦ Φ (EFn x' y))
        (conformalQuantile α s) x := by rfl

@[simp, grind =]
theorem mem_scalarPredSet_iff {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)}
    {Φ : (Fin d → ℝ) → ℝ} {s : Fin n → ℝ} {α : ℝ} {x : X} {y : Fin d → ℝ} :
    y ∈ scalarPredSet EFn Φ s α x ↔
      (Φ (EFn x y) : EReal) ≤ conformalQuantile α s := by
  simp [scalarPredSet_def]

/-- Absolute mean-regression residual $E_j(x, y) = |y_j - \hat{f}_j(x)|$. -/
def absMeanResidual (fHat : X → Fin d → ℝ) (x : X) (y : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ |y j - fHat x j|

theorem absMeanResidual_def (fHat : X → Fin d → ℝ) :
    absMeanResidual fHat = fun x y j ↦ |y j - fHat x j| := by rfl

@[simp, grind =]
theorem absMeanResidual_apply (fHat : X → Fin d → ℝ) (x : X) (y : Fin d → ℝ) (j : Fin d) :
    absMeanResidual fHat x y j = |y j - fHat x j| := by rfl

/-- Explicit hyper-rectangle representation of `thresholdPredSet` for `absMeanResidual` for any
real threshold vector $W \in \mathbb{R}^d$. -/
theorem thresholdPredSet_absMeanResidual_eq_hyperRectSet (fHat : X → Fin d → ℝ)
    (W : Fin d → ℝ) (x : X) :
    thresholdPredSet (absMeanResidual fHat) (fun j ↦ (W j : EReal)) x =
      hyperRectSet (fun j ↦ fHat x j - W j) (fun j ↦ fHat x j + W j) := by
  ext y
  simp only [mem_thresholdPredSet_iff, absMeanResidual_apply, EReal.coe_le_coe_iff,
    mem_hyperRectSet_iff]
  refine forall_congr' fun j ↦ ?_
  rw [abs_sub_le_iff]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨abs_nonneg _, by linarith, by linarith⟩

/-- Signed conformalized quantile-regression residual
$\max\{\hat{f}_j^{\mathrm{lo}}(x) - y_j,\; y_j - \hat{f}_j^{\mathrm{hi}}(x)\}$. -/
def signedCqrResidual (fLo fHi : X → Fin d → ℝ) (x : X) (y : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ max (fLo x j - y j) (y j - fHi x j)

theorem signedCqrResidual_def (fLo fHi : X → Fin d → ℝ) :
    signedCqrResidual fLo fHi = fun x y j ↦ max (fLo x j - y j) (y j - fHi x j) := by rfl

@[simp, grind =]
theorem signedCqrResidual_apply (fLo fHi : X → Fin d → ℝ) (x : X) (y : Fin d → ℝ) (j : Fin d) :
    signedCqrResidual fLo fHi x y j = max (fLo x j - y j) (y j - fHi x j) := by rfl

/-- Zero-truncated non-negative conformalized quantile-regression residual
$\max\{0, \max\{\hat{f}_j^{\mathrm{lo}}(x) - y_j,\; y_j - \hat{f}_j^{\mathrm{hi}}(x)\}\}$. -/
def truncatedCqrResidual (fLo fHi : X → Fin d → ℝ) (x : X) (y : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ max 0 (signedCqrResidual fLo fHi x y j)

theorem truncatedCqrResidual_def (fLo fHi : X → Fin d → ℝ) :
    truncatedCqrResidual fLo fHi =
      fun x y j ↦ max 0 (signedCqrResidual fLo fHi x y j) := by rfl

@[simp, grind =]
theorem truncatedCqrResidual_apply (fLo fHi : X → Fin d → ℝ) (x : X) (y : Fin d → ℝ) (j : Fin d) :
    truncatedCqrResidual fLo fHi x y j = max 0 (max (fLo x j - y j) (y j - fHi x j)) := by rfl

/-- Explicit hyper-rectangle representation of `thresholdPredSet` for `truncatedCqrResidual` when
$W_j \ge 0$. -/
theorem thresholdPredSet_truncatedCqrResidual_eq_hyperRectSet (fLo fHi : X → Fin d → ℝ)
    {W : Fin d → ℝ} (hW : ∀ j, 0 ≤ W j) (x : X) :
    thresholdPredSet (truncatedCqrResidual fLo fHi) (fun j ↦ (W j : EReal)) x =
      hyperRectSet (fun j ↦ fLo x j - W j) (fun j ↦ fHi x j + W j) := by
  ext y
  simp only [mem_thresholdPredSet_iff, truncatedCqrResidual_apply, EReal.coe_le_coe_iff,
    mem_hyperRectSet_iff, max_le_iff]
  refine forall_congr' fun j ↦ ?_
  constructor
  · rintro ⟨_, _, h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨le_max_left _ _, hW j, by linarith, by linarith⟩

/-- Counterexample showing that taking `|signedCqrResidual|` as literally written in
`body.tex:208` fails to recover the hyper-rectangle
$\prod_{j=1}^d [\hat{f}_j^{\mathrm{lo}}(x) - W_j, \hat{f}_j^{\mathrm{hi}}(x) + W_j]$,
unlike the zero-truncated residual `truncatedCqrResidual` from `body.tex:128`. -/
theorem thresholdPredSet_abs_signedCqrResidual_ne_hyperRectSet :
    let fLo : Unit → Fin 1 → ℝ := fun _ _ ↦ -2
    let fHi : Unit → Fin 1 → ℝ := fun _ _ ↦ 2
    let W : Fin 1 → ℝ := fun _ ↦ 1
    thresholdPredSet (fun x y j ↦ |signedCqrResidual fLo fHi x y j|)
        (fun j ↦ (W j : EReal)) () ≠
      hyperRectSet (fun j ↦ fLo () j - W j) (fun j ↦ fHi () j + W j) := by
  intro fLo fHi W hEq
  have hmem : (0 : Fin 1 → ℝ) ∈
      hyperRectSet (fun j ↦ fLo () j - W j) (fun j ↦ fHi () j + W j) := by
    rw [mem_hyperRectSet_iff]
    intro j
    dsimp [fLo, fHi, W]
    constructor <;> norm_num
  rw [← hEq, mem_thresholdPredSet_iff] at hmem
  have hle := EReal.coe_le_coe_iff.mp (hmem 0).2
  dsimp [signedCqrResidual, fLo, fHi, W] at hle
  norm_num at hle

/-- Bonferroni-corrected multivariate conformal prediction set applying separate marginal
quantiles at level $1 - \alpha / d$. -/
noncomputable def bonferroniPredSet (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eCal : Fin n → Fin d → ℝ) (α : ℝ) (x : X) : Set (Fin d → ℝ) :=
  thresholdPredSet EFn (fun j ↦ conformalQuantile (α / (d : ℝ)) (fun i ↦ eCal i j)) x

theorem bonferroniPredSet_def (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eCal : Fin n → Fin d → ℝ) (α : ℝ) (x : X) :
    bonferroniPredSet EFn eCal α x =
      thresholdPredSet EFn (fun j ↦ conformalQuantile (α / (d : ℝ)) (fun i ↦ eCal i j)) x := by
  rfl

@[simp, grind =]
theorem mem_bonferroniPredSet_iff {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)}
    {eCal : Fin n → Fin d → ℝ} {α : ℝ} {x : X} {y : Fin d → ℝ} :
    y ∈ bonferroniPredSet EFn eCal α x ↔
      ∀ j, 0 ≤ EFn x y j ∧
        (EFn x y j : EReal) ≤ conformalQuantile (α / (d : ℝ)) (fun i ↦ eCal i j) := by rfl

/-- Unscaled coordinatewise maximum ($\ell_\infty$ on $\mathbb{R}^d_+$) dimension-reduction score
$\max_{1 \le j \le d} t_j$. -/
def unscaledMaxScore [NeZero d] (t : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty t

theorem unscaledMaxScore_def [NeZero d] (t : Fin d → ℝ) :
    unscaledMaxScore t = Finset.univ.sup' Finset.univ_nonempty t := by rfl

@[simp, grind =]
theorem unscaledMaxScore_le_iff [NeZero d] {t : Fin d → ℝ} {c : ℝ} :
    unscaledMaxScore t ≤ c ↔ ∀ j, t j ≤ c := by
  rw [unscaledMaxScore_def, Finset.sup'_le_iff]
  simp

/-- Unscaled $\ell_\infty$-norm multivariate conformal prediction set. -/
noncomputable def unscaledMaxPredSet [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eCal : Fin n → Fin d → ℝ) (α : ℝ) (x : X) : Set (Fin d → ℝ) :=
  thresholdPredSet EFn (fun _ ↦ conformalQuantile α (fun i ↦ unscaledMaxScore (eCal i))) x

theorem unscaledMaxPredSet_def [NeZero d] (EFn : X → (Fin d → ℝ) → (Fin d → ℝ))
    (eCal : Fin n → Fin d → ℝ) (α : ℝ) (x : X) :
    unscaledMaxPredSet EFn eCal α x =
      thresholdPredSet EFn (fun _ ↦ conformalQuantile α (fun i ↦ unscaledMaxScore (eCal i))) x :=
  by rfl

@[simp, grind =]
theorem mem_unscaledMaxPredSet_iff [NeZero d] {EFn : X → (Fin d → ℝ) → (Fin d → ℝ)}
    {eCal : Fin n → Fin d → ℝ} {α : ℝ} {x : X} {y : Fin d → ℝ} :
    y ∈ unscaledMaxPredSet EFn eCal α x ↔
      ∀ j, 0 ≤ EFn x y j ∧
        (EFn x y j : EReal) ≤ conformalQuantile α (fun i ↦ unscaledMaxScore (eCal i)) := by rfl

end PredictionSets

end Papers.arxiv_2512_15383
