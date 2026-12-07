module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujin Kook, Won-Yong Shin, Seong-Lyun Kim,
   Seung-Woo Ko, "Energy-Efficient Edge Learning via Joint Data Deepening-and-Prefetching",
   arXiv:2402.11925 (v1), https://arxiv.org/abs/2402.11925. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2402_11925.Defs

/-!
# Metrics of Clarity for Binary SVM and Multi-Class Posterior Classifiers

This module formalizes the clarity metrics and decision rules of `arXiv:2402.11925v1`
(`subsection:metric`, `subsec:clarity_of_dnn`), together with their exact geometric and
information-theoretic characterizations:

1. **Binary SVM hyperplane margin and orthogonal projection**: affine decision hyperplane
   `svmHyperplane`, margin clarity `svmClarity`, half-space predictor `svmPredict`, orthogonal
   projection `svmHyperplaneProj`, and proof that `svmClarity w b x` equals the exact minimum
   Euclidean distance from `x` to `svmHyperplane w b` for `w ≠ 0`.
2. **Multi-class negative Shannon entropy clarity**: `negEntropyClarity` over `PMF (Fin C)` with
   sharp bounds `-log C ≤ negEntropyClarity p ≤ 0`, unique minimum at the uniform posterior
   `PMF.uniformFintype (Fin C)`, and unique maximum `0` at Dirac point-mass posteriors `PMF.pure`.
3. **Multi-class posterior argmax prediction and probability gap**: argmax predicates
   `IsPosteriorArgmax` and `IsPosteriorArgmaxPair`, canonical tie-broken argmax predictor
   `dnnPredict`, tie-breaking-invariant `posteriorGapClarity`, bounds in `[0, 1]`, permutation
   invariance, vanishing on uniform posteriors (and iff the maximum probability is tied), and
   characterization of maximal gap `1` iff `p` is a Dirac point-mass posterior.

## Main declarations

- `Papers.«arxiv-2402.11925».svmHyperplane`, `Papers.«arxiv-2402.11925».svmClarity`,
  `Papers.«arxiv-2402.11925».svmPredict`, `Papers.«arxiv-2402.11925».svmHyperplaneProj`,
  `Papers.«arxiv-2402.11925».isLeast_norm_sub_svmHyperplane`,
  `Papers.«arxiv-2402.11925».svmClarity_eq_sInf_dist`
- `Papers.«arxiv-2402.11925».negEntropyClarity`,
  `Papers.«arxiv-2402.11925».neg_log_card_le_negEntropyClarity`,
  `Papers.«arxiv-2402.11925».negEntropyClarity_eq_neg_log_card_iff`,
  `Papers.«arxiv-2402.11925».negEntropyClarity_eq_zero_iff`
- `Papers.«arxiv-2402.11925».IsPosteriorArgmax`,
  `Papers.«arxiv-2402.11925».IsPosteriorArgmaxPair`,
  `Papers.«arxiv-2402.11925».dnnPredict`,
  `Papers.«arxiv-2402.11925».posteriorGapClarity`,
  `Papers.«arxiv-2402.11925».posteriorGapClarity_eq_sub_of_argmaxPair`,
  `Papers.«arxiv-2402.11925».posteriorGapClarity_eq_zero_iff`,
  `Papers.«arxiv-2402.11925».posteriorGapClarity_eq_one_iff`

## Source correspondence

- `arXiv:2402.11925v1`, `subsection:metric` (`Eq: Hyperplane`, `eq:d_m^k`) and
  `subsec:clarity_of_dnn` (`eq:maximum_class`, negative entropy, posterior gap,
  `eq:predict_label_dnn`)
-/

public section

namespace Papers.arxiv_2402_11925

open Finset
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Binary SVM Hyperplane Projection and Exact Euclidean Distance -/

/-- Affine decision hyperplane `{x ∈ ℝ^k | ⟨w, x⟩ + b = 0}` of a `k`-depth binary linear SVM
classifier with normal vector `w` and offset `b`. -/
def svmHyperplane {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin k)) := {x | ⟪w, x⟫ + b = 0}

/-- Distance-based binary SVM clarity metric `|⟨w, x⟩ + b| / ‖w‖`. -/
noncomputable def svmClarity {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : ℝ := |⟪w, x⟫ + b| / ‖w‖

/-- Binary SVM class prediction returning label `0` on `⟨w, x⟩ + b ≥ 0` and `1` on
`⟨w, x⟩ + b < 0`. -/
noncomputable def svmPredict {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : Fin 2 := if 0 ≤ ⟪w, x⟫ + b then 0 else 1

theorem svmHyperplane_def {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) (b : ℝ) :
    svmHyperplane w b = {x | ⟪w, x⟫ + b = 0} := by rfl

theorem svmClarity_def {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : svmClarity w b x = |⟪w, x⟫ + b| / ‖w‖ := by rfl

theorem svmPredict_def {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    svmPredict w b x = if 0 ≤ ⟪w, x⟫ + b then 0 else 1 := by rfl

@[simp, grind =] theorem mem_svmHyperplane {k : ℕ} {w : EuclideanSpace ℝ (Fin k)} {b : ℝ}
    {x : EuclideanSpace ℝ (Fin k)} : x ∈ svmHyperplane w b ↔ ⟪w, x⟫ + b = 0 := by rfl

/-- The binary SVM clarity metric is always nonnegative. -/
theorem svmClarity_nonneg {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : 0 ≤ svmClarity w b x := by
  rw [svmClarity_def]; exact div_nonneg (abs_nonneg _) (norm_nonneg w)

@[simp] theorem svmClarity_of_mem_svmHyperplane {k : ℕ} {w : EuclideanSpace ℝ (Fin k)} {b : ℝ}
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ svmHyperplane w b) : svmClarity w b x = 0 := by
  rw [svmClarity_def, mem_svmHyperplane.mp hx, abs_zero, zero_div]

/-- For nonzero normal vector `w ≠ 0`, `svmClarity w b x = 0` holds if and only if `x` lies on
`svmHyperplane w b`. -/
theorem svmClarity_eq_zero_iff {k : ℕ} {w : EuclideanSpace ℝ (Fin k)} (hw : w ≠ 0) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : svmClarity w b x = 0 ↔ x ∈ svmHyperplane w b := by
  rw [svmClarity_def, mem_svmHyperplane, div_eq_zero_iff, norm_eq_zero]; simp [hw]

/-- `svmClarity w b` is continuous on `EuclideanSpace ℝ (Fin k)`. -/
theorem continuous_svmClarity {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) (b : ℝ) :
    Continuous (svmClarity w b) := by
  have hfun : svmClarity w b = fun x ↦ |⟪w, x⟫ + b| / ‖w‖ := funext (svmClarity_def w b)
  rw [hfun]
  exact ((continuous_const.inner continuous_id).add continuous_const).abs.div_const ‖w‖

/-- Nonzero joint rescaling `(c • w, c * b)` leaves `svmClarity` invariant. -/
theorem svmClarity_smul {k : ℕ} {c : ℝ} (hc : c ≠ 0) (w : EuclideanSpace ℝ (Fin k)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    svmClarity (c • w) (c * b) x = svmClarity w b x := by
  rw [svmClarity_def, svmClarity_def, real_inner_smul_left, ← mul_add, abs_mul, norm_smul,
    Real.norm_eq_abs, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

@[simp, grind =] theorem svmPredict_eq_zero_iff {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : svmPredict w b x = 0 ↔ 0 ≤ ⟪w, x⟫ + b := by
  rw [svmPredict_def]; split_ifs with h <;> simp [h]

@[simp, grind =] theorem svmPredict_eq_one_iff {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : svmPredict w b x = 1 ↔ ⟪w, x⟫ + b < 0 := by
  rw [svmPredict_def]; split_ifs with h
  · simp [not_lt.mpr h]
  · simp [not_le.mp h]

/-- Orthogonal projection of `x ∈ ℝ^k` onto the affine SVM hyperplane `{y | ⟨w, y⟩ + b = 0}`:
`x - ((⟨w, x⟩ + b) / ‖w‖²) • w`. -/
noncomputable def svmHyperplaneProj {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  x - ((⟪w, x⟫ + b) / ‖w‖ ^ 2) • w

theorem svmHyperplaneProj_def {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    svmHyperplaneProj w b x = x - ((⟪w, x⟫ + b) / ‖w‖ ^ 2) • w := by rfl

/-- For `w ≠ 0`, the orthogonal projection `svmHyperplaneProj w b x` lies on `svmHyperplane w b`. -/
theorem svmHyperplaneProj_mem {k : ℕ} {w : EuclideanSpace ℝ (Fin k)} (hw : w ≠ 0) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : svmHyperplaneProj w b x ∈ svmHyperplane w b := by
  rw [mem_svmHyperplane, svmHyperplaneProj_def, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hsq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  field_simp [hsq]; ring

@[simp] theorem svmHyperplaneProj_of_mem {k : ℕ} {w : EuclideanSpace ℝ (Fin k)} {b : ℝ}
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ svmHyperplane w b) :
    svmHyperplaneProj w b x = x := by
  rw [svmHyperplaneProj_def, mem_svmHyperplane.mp hx, zero_div, zero_smul, sub_zero]

/-- For `w ≠ 0`, the Euclidean distance from `x` to `svmHyperplaneProj w b x` equals
`svmClarity w b x`. -/
theorem norm_sub_svmHyperplaneProj {k : ℕ} {w : EuclideanSpace ℝ (Fin k)} (hw : w ≠ 0) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    ‖x - svmHyperplaneProj w b x‖ = svmClarity w b x := by
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [svmHyperplaneProj_def, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (pow_pos hwpos 2), svmClarity_def]
  field_simp [hwpos.ne']

/-- Every point `y` on `svmHyperplane w b` (`w ≠ 0`) lies at Euclidean distance at least
`svmClarity w b x` from `x`. -/
theorem svmClarity_le_norm_sub_of_mem {k : ℕ} {w : EuclideanSpace ℝ (Fin k)} (hw : w ≠ 0) {b : ℝ}
    (x : EuclideanSpace ℝ (Fin k)) {y : EuclideanSpace ℝ (Fin k)} (hy : y ∈ svmHyperplane w b) :
    svmClarity w b x ≤ ‖x - y‖ := by
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hinner : ⟪w, x⟫ + b = ⟪w, x - y⟫ := by
    rw [inner_sub_right]; linarith [mem_svmHyperplane.mp hy]
  rw [svmClarity_def, hinner, div_le_iff₀ hwpos, mul_comm]
  exact abs_real_inner_le_norm w (x - y)

/-- For `w ≠ 0`, `svmClarity w b x` is the least Euclidean distance from `x` to points on
`svmHyperplane w b`, attained at `svmHyperplaneProj w b x`. -/
theorem isLeast_norm_sub_svmHyperplane {k : ℕ} {w : EuclideanSpace ℝ (Fin k)} (hw : w ≠ 0) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    IsLeast ((fun y ↦ ‖x - y‖) '' svmHyperplane w b) (svmClarity w b x) :=
  ⟨⟨svmHyperplaneProj w b x, svmHyperplaneProj_mem hw b x, norm_sub_svmHyperplaneProj hw b x⟩,
    by rintro _ ⟨y, hy, rfl⟩; exact svmClarity_le_norm_sub_of_mem hw x hy⟩

/-- Exact Euclidean distance formula: for `w ≠ 0`, `svmClarity w b x` equals the infimum of
`‖x - y‖` over `y ∈ svmHyperplane w b`. -/
theorem svmClarity_eq_sInf_dist {k : ℕ} {w : EuclideanSpace ℝ (Fin k)} (hw : w ≠ 0) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    svmClarity w b x = sInf ((fun y ↦ ‖x - y‖) '' svmHyperplane w b) :=
  (isLeast_norm_sub_svmHyperplane hw b x).csInf_eq.symm

/-! ### 2. Multi-Class Negative Shannon Entropy Clarity -/

/-- Negative Shannon entropy clarity metric `∑_{c ∈ Fin C} p(c) log p(c)` of a multi-class
posterior distribution `p : PMF (Fin C)` (with Mathlib's `0 * log 0 = 0` convention). -/
noncomputable def negEntropyClarity {C : ℕ} (p : PMF (Fin C)) : ℝ :=
  ∑ c : Fin C, (p c).toReal * Real.log (p c).toReal

theorem negEntropyClarity_def {C : ℕ} (p : PMF (Fin C)) :
    negEntropyClarity p = ∑ c : Fin C, (p c).toReal * Real.log (p c).toReal := by rfl

/-- `negEntropyClarity p` equals minus the real Shannon entropy `pmfShannonEntropyReal p`. -/
@[simp] theorem negEntropyClarity_eq_neg_pmfShannonEntropyReal {C : ℕ} (p : PMF (Fin C)) :
    negEntropyClarity p = -InformationTheory.pmfShannonEntropyReal p := by
  rw [negEntropyClarity_def, InformationTheory.pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by simp [Real.negMulLog]

/-- Negative Shannon entropy clarity is nonpositive for every posterior `PMF (Fin C)`. -/
theorem negEntropyClarity_nonpos {C : ℕ} (p : PMF (Fin C)) : negEntropyClarity p ≤ 0 := by
  rw [negEntropyClarity_eq_neg_pmfShannonEntropyReal]
  exact neg_nonpos.mpr (InformationTheory.pmfShannonEntropyReal_nonneg p)

/-- Negative Shannon entropy clarity is bounded below by `-log C` for every `p : PMF (Fin C)`. -/
theorem neg_log_card_le_negEntropyClarity {C : ℕ} (p : PMF (Fin C)) :
    -Real.log C ≤ negEntropyClarity p := by
  rw [negEntropyClarity_eq_neg_pmfShannonEntropyReal, neg_le_neg_iff]
  simpa using InformationTheory.pmfShannonEntropyReal_le_log_card p

/-- Negative Shannon entropy clarity attains its global minimum `-log C` if and only if `p` is the
uniform distribution `PMF.uniformFintype (Fin C)`. -/
theorem negEntropyClarity_eq_neg_log_card_iff {C : ℕ} [NeZero C] (p : PMF (Fin C)) :
    negEntropyClarity p = -Real.log C ↔ p = PMF.uniformFintype (Fin C) := by
  have : Nonempty (Fin C) := Fin.pos_iff_nonempty.mp (NeZero.pos C)
  rw [negEntropyClarity_eq_neg_pmfShannonEntropyReal, neg_inj]
  simpa using InformationTheory.pmfShannonEntropyReal_eq_log_card_iff p

/-- At the uniform posterior on `Fin C` (`C ≠ 0`), `negEntropyClarity` equals `-log C`. -/
theorem negEntropyClarity_uniform {C : ℕ} [NeZero C] :
    negEntropyClarity (PMF.uniformFintype (Fin C)) = -Real.log C :=
  (negEntropyClarity_eq_neg_log_card_iff (PMF.uniformFintype (Fin C))).mpr rfl

/-- At any Dirac point-mass posterior `PMF.pure c₀`, `negEntropyClarity` equals `0`. -/
theorem negEntropyClarity_pure {C : ℕ} (c₀ : Fin C) :
    negEntropyClarity (PMF.pure c₀) = 0 := by
  rw [negEntropyClarity_eq_neg_pmfShannonEntropyReal, InformationTheory.pmfShannonEntropyReal_pure,
    neg_zero]

/-- Negative Shannon entropy clarity attains its global maximum `0` if and only if `p` is a Dirac
point-mass posterior `PMF.pure c₀`. -/
theorem negEntropyClarity_eq_zero_iff {C : ℕ} (p : PMF (Fin C)) :
    negEntropyClarity p = 0 ↔ ∃ c₀ : Fin C, p = PMF.pure c₀ := by
  rw [negEntropyClarity_eq_neg_pmfShannonEntropyReal, neg_eq_zero]
  exact InformationTheory.pmfShannonEntropyReal_eq_zero_iff p

/-- Relabeling classes by a permutation `σ : Equiv.Perm (Fin C)` leaves `negEntropyClarity`
invariant. -/
theorem negEntropyClarity_perm {C : ℕ} (p : PMF (Fin C)) (σ : Equiv.Perm (Fin C)) :
    negEntropyClarity (p.map σ) = negEntropyClarity p := by
  rw [negEntropyClarity_eq_neg_pmfShannonEntropyReal,
    negEntropyClarity_eq_neg_pmfShannonEntropyReal,
    InformationTheory.pmfShannonEntropyReal_map_of_injective p σ.injective]

/-! ### 3. Multi-Class Posterior Argmax Prediction and Posterior Gap Clarity -/

/-- Class `c₁` maximizes posterior likelihood under `p : PMF (Fin C)`. -/
def IsPosteriorArgmax {C : ℕ} (p : PMF (Fin C)) (c₁ : Fin C) : Prop := ∀ c : Fin C, p c ≤ p c₁

theorem isPosteriorArgmax_def {C : ℕ} (p : PMF (Fin C)) (c₁ : Fin C) :
    IsPosteriorArgmax p c₁ = ∀ c : Fin C, p c ≤ p c₁ := by rfl

@[simp, grind =] theorem isPosteriorArgmax_iff {C : ℕ} (p : PMF (Fin C)) (c₁ : Fin C) :
    IsPosteriorArgmax p c₁ ↔ ∀ c : Fin C, p c ≤ p c₁ := by rfl

/-- Real-probability characterization of `IsPosteriorArgmax`. -/
theorem isPosteriorArgmax_iff_toReal {C : ℕ} (p : PMF (Fin C)) (c₁ : Fin C) :
    IsPosteriorArgmax p c₁ ↔ ∀ c : Fin C, (p c).toReal ≤ (p c₁).toReal :=
  forall_congr' fun c ↦ (ENNReal.toReal_le_toReal (p.apply_ne_top c) (p.apply_ne_top c₁)).symm

/-- Every posterior `p : PMF (Fin C)` on a nonempty class set `[NeZero C]` admits a maximizing
class. -/
theorem exists_isPosteriorArgmax {C : ℕ} [NeZero C] (p : PMF (Fin C)) :
    ∃ c₁ : Fin C, IsPosteriorArgmax p c₁ := by
  obtain ⟨c₁, -, hc₁⟩ :=
    Finset.exists_max_image Finset.univ p ⟨⟨0, NeZero.pos C⟩, Finset.mem_univ _⟩
  exact ⟨c₁, fun c ↦ hc₁ c (Finset.mem_univ c)⟩

/-- Canonical multi-class posterior maximum-likelihood predictor selecting the least class index
`c₁ : Fin C` satisfying `IsPosteriorArgmax p c₁`. -/
noncomputable def dnnPredict {C : ℕ} [NeZero C] (p : PMF (Fin C)) : Fin C :=
  ((Finset.univ : Finset (Fin C)).filter (fun c ↦ ∀ d : Fin C, (p d).toReal ≤ (p c).toReal)).min' <|
    by
      obtain ⟨c₁, hc₁⟩ := exists_isPosteriorArgmax p
      exact ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ c₁,
        (isPosteriorArgmax_iff_toReal p c₁).mp hc₁⟩⟩

theorem dnnPredict_def {C : ℕ} [NeZero C] (p : PMF (Fin C)) :
    dnnPredict p =
      ((Finset.univ : Finset (Fin C)).filter
        (fun c ↦ ∀ d : Fin C, (p d).toReal ≤ (p c).toReal)).min'
        (by
          obtain ⟨c₁, hc₁⟩ := exists_isPosteriorArgmax p
          exact ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ c₁,
            (isPosteriorArgmax_iff_toReal p c₁).mp hc₁⟩⟩) := by rfl

/-- The predicted class `dnnPredict p` always maximizes the posterior probability `p`. -/
theorem dnnPredict_isPosteriorArgmax {C : ℕ} [NeZero C] (p : PMF (Fin C)) :
    IsPosteriorArgmax p (dnnPredict p) := by
  rw [isPosteriorArgmax_iff_toReal, dnnPredict_def]
  exact (Finset.mem_filter.mp (Finset.min'_mem
    ((Finset.univ : Finset (Fin C)).filter (fun c ↦ ∀ d : Fin C, (p d).toReal ≤ (p c).toReal))
    _)).2

/-- Whenever `c₁` is the unique strict posterior maximizer, `dnnPredict p = c₁`. -/
theorem dnnPredict_eq_of_strict_argmax {C : ℕ} [NeZero C] (p : PMF (Fin C)) {c₁ : Fin C}
    (hstrict : ∀ c : Fin C, c ≠ c₁ → p c < p c₁) : dnnPredict p = c₁ := by
  have hmax : IsPosteriorArgmax p (dnnPredict p) := dnnPredict_isPosteriorArgmax p
  by_contra hne
  exact not_lt_of_ge (hmax c₁) (hstrict (dnnPredict p) hne)

@[simp] theorem dnnPredict_pure {C : ℕ} [NeZero C] (c₀ : Fin C) :
    dnnPredict (PMF.pure c₀) = c₀ := by
  apply dnnPredict_eq_of_strict_argmax
  intro c hc
  simp [PMF.pure_apply, hc]

/-- Ordered distinct classes `(c₁, c₂)` realize the first and second largest posterior
probabilities of `p : PMF (Fin C)`. -/
def IsPosteriorArgmaxPair {C : ℕ} (p : PMF (Fin C)) (c₁ c₂ : Fin C) : Prop :=
  c₁ ≠ c₂ ∧ (∀ c : Fin C, p c ≤ p c₁) ∧ (∀ c : Fin C, c ≠ c₁ → p c ≤ p c₂)

theorem isPosteriorArgmaxPair_def {C : ℕ} (p : PMF (Fin C)) (c₁ c₂ : Fin C) :
    IsPosteriorArgmaxPair p c₁ c₂ =
      (c₁ ≠ c₂ ∧ (∀ c : Fin C, p c ≤ p c₁) ∧ (∀ c : Fin C, c ≠ c₁ → p c ≤ p c₂)) := by rfl

@[simp, grind =] theorem isPosteriorArgmaxPair_iff {C : ℕ} (p : PMF (Fin C)) (c₁ c₂ : Fin C) :
    IsPosteriorArgmaxPair p c₁ c₂ ↔
      c₁ ≠ c₂ ∧ (∀ c : Fin C, p c ≤ p c₁) ∧ (∀ c : Fin C, c ≠ c₁ → p c ≤ p c₂) := by rfl

theorem IsPosteriorArgmaxPair.isPosteriorArgmax {C : ℕ} {p : PMF (Fin C)} {c₁ c₂ : Fin C}
    (h : IsPosteriorArgmaxPair p c₁ c₂) : IsPosteriorArgmax p c₁ := h.2.1

/-- Real-probability characterization of `IsPosteriorArgmaxPair`. -/
theorem isPosteriorArgmaxPair_iff_toReal {C : ℕ} (p : PMF (Fin C)) (c₁ c₂ : Fin C) :
    IsPosteriorArgmaxPair p c₁ c₂ ↔
      c₁ ≠ c₂ ∧ (∀ c : Fin C, (p c).toReal ≤ (p c₁).toReal) ∧
        (∀ c : Fin C, c ≠ c₁ → (p c).toReal ≤ (p c₂).toReal) := by
  rw [isPosteriorArgmaxPair_iff]
  exact and_congr_right fun _ ↦ and_congr
    (forall_congr' fun c ↦
      (ENNReal.toReal_le_toReal (p.apply_ne_top c) (p.apply_ne_top c₁)).symm)
    (forall_congr' fun c ↦ imp_congr_right fun _ ↦
      (ENNReal.toReal_le_toReal (p.apply_ne_top c) (p.apply_ne_top c₂)).symm)

/-- Every posterior `p : PMF (Fin C)` with `C ≥ 2` admits a pair `(c₁, c₂)` of first and second
largest posterior classes. -/
theorem exists_isPosteriorArgmaxPair {C : ℕ} (hC : 2 ≤ C) (p : PMF (Fin C)) :
    ∃ c₁ c₂ : Fin C, IsPosteriorArgmaxPair p c₁ c₂ := by
  obtain ⟨c₁, -, hc₁⟩ :=
    Finset.exists_max_image Finset.univ p ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hne₂ : (Finset.univ.erase c₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ c₁), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨c₂, hc₂mem, hc₂⟩ := Finset.exists_max_image (Finset.univ.erase c₁) p hne₂
  exact ⟨c₁, c₂, (Finset.mem_erase.mp hc₂mem).1.symm, fun c ↦ hc₁ c (Finset.mem_univ c),
    fun c hcne ↦ hc₂ c (Finset.mem_erase.mpr ⟨hcne, Finset.mem_univ c⟩)⟩

/-- Posterior gap clarity metric for a multi-class posterior `p : PMF (Fin C)`: the difference
between the largest and second-largest class probabilities when `C ≥ 2` (and `0` if `C < 2`). -/
noncomputable def posteriorGapClarity {C : ℕ} (p : PMF (Fin C)) : ℝ :=
  if hC : 2 ≤ C then
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun c ↦ (p c).toReal) -
      (Finset.univ : Finset (Fin C)).offDiag.sup'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
        (fun ab ↦ min (p ab.1).toReal (p ab.2).toReal)
  else 0

theorem posteriorGapClarity_def {C : ℕ} (p : PMF (Fin C)) :
    posteriorGapClarity p =
      if hC : 2 ≤ C then
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun c ↦ (p c).toReal) -
          (Finset.univ : Finset (Fin C)).offDiag.sup'
            ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
            (fun ab ↦ min (p ab.1).toReal (p ab.2).toReal)
      else 0 := by rfl

/-- Independent of tie-breaking, for any pair `(c₁, c₂)` realizing the first and second largest
posterior probabilities of `p`, `posteriorGapClarity p = (p c₁).toReal - (p c₂).toReal`. -/
theorem posteriorGapClarity_eq_sub_of_argmaxPair {C : ℕ} (p : PMF (Fin C)) {c₁ c₂ : Fin C}
    (hpair : IsPosteriorArgmaxPair p c₁ c₂) :
    posteriorGapClarity p = (p c₁).toReal - (p c₂).toReal := by
  obtain ⟨hne, hmax₁, hmax₂⟩ := (isPosteriorArgmaxPair_iff_toReal p c₁ c₂).mp hpair
  have hC : 2 ≤ C := by have := Fin.val_ne_of_ne hne; omega
  rw [posteriorGapClarity_def]; simp only [hC, ↓reduceDIte]
  have h1 : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun c ↦ (p c).toReal) =
      (p c₁).toReal := le_antisymm (Finset.sup'_le _ _ fun c _ ↦ hmax₁ c)
    (Finset.le_sup' (fun c ↦ (p c).toReal) (Finset.mem_univ c₁))
  have h2 : (Finset.univ : Finset (Fin C)).offDiag.sup'
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
      (fun ab ↦ min (p ab.1).toReal (p ab.2).toReal) = (p c₂).toReal := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun ab hab ↦ ?_
      have habNe : ab.1 ≠ ab.2 := (Finset.mem_offDiag.mp hab).2.2
      by_cases ha : ab.1 = c₁
      · exact (min_le_right _ _).trans (hmax₂ ab.2 (ha ▸ habNe.symm))
      · exact (min_le_left _ _).trans (hmax₂ ab.1 ha)
    · have hmem : (c₁, c₂) ∈ (Finset.univ : Finset (Fin C)).offDiag :=
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ c₁, Finset.mem_univ c₂, hne⟩
      have hmin : min (p c₁).toReal (p c₂).toReal = (p c₂).toReal := min_eq_right (hmax₁ c₂)
      exact hmin ▸ Finset.le_sup'
        (fun ab : Fin C × Fin C ↦ min (p ab.1).toReal (p ab.2).toReal) hmem
  rw [h1, h2]

/-- Any two valid first/second argmax pairs yield identical probability gaps. -/
theorem sub_eq_sub_of_isPosteriorArgmaxPair {C : ℕ} (p : PMF (Fin C)) {c₁ c₂ d₁ d₂ : Fin C}
    (hc : IsPosteriorArgmaxPair p c₁ c₂) (hd : IsPosteriorArgmaxPair p d₁ d₂) :
    (p c₁).toReal - (p c₂).toReal = (p d₁).toReal - (p d₂).toReal := by
  rw [← posteriorGapClarity_eq_sub_of_argmaxPair p hc,
    ← posteriorGapClarity_eq_sub_of_argmaxPair p hd]

/-- The posterior gap clarity metric is nonnegative for every posterior `PMF (Fin C)`. -/
theorem posteriorGapClarity_nonneg {C : ℕ} (p : PMF (Fin C)) : 0 ≤ posteriorGapClarity p := by
  by_cases hC : 2 ≤ C
  · obtain ⟨c₁, c₂, hpair⟩ := exists_isPosteriorArgmaxPair hC p
    rw [posteriorGapClarity_eq_sub_of_argmaxPair p hpair]
    have hle := ((isPosteriorArgmaxPair_iff_toReal p c₁ c₂).mp hpair).2.1 c₂; linarith
  · simp [posteriorGapClarity_def, hC]

/-- The posterior gap clarity metric never exceeds `1`. -/
theorem posteriorGapClarity_le_one {C : ℕ} (p : PMF (Fin C)) : posteriorGapClarity p ≤ 1 := by
  by_cases hC : 2 ≤ C
  · obtain ⟨c₁, c₂, hpair⟩ := exists_isPosteriorArgmaxPair hC p
    rw [posteriorGapClarity_eq_sub_of_argmaxPair p hpair]
    have hc₁ : (p c₁).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one c₁)
    have hc₂ : 0 ≤ (p c₂).toReal := ENNReal.toReal_nonneg; linarith
  · simp [posteriorGapClarity_def, hC]

/-- `posteriorGapClarity p` lies in `[0, 1]` for every posterior `p : PMF (Fin C)`. -/
theorem posteriorGapClarity_mem_Icc {C : ℕ} (p : PMF (Fin C)) :
    posteriorGapClarity p ∈ Set.Icc 0 1 :=
  ⟨posteriorGapClarity_nonneg p, posteriorGapClarity_le_one p⟩

/-- Relabeling classes by a permutation `σ : Equiv.Perm (Fin C)` leaves `posteriorGapClarity`
invariant. -/
theorem posteriorGapClarity_perm {C : ℕ} (p : PMF (Fin C)) (σ : Equiv.Perm (Fin C)) :
    posteriorGapClarity (p.map σ) = posteriorGapClarity p := by
  by_cases hC : 2 ≤ C
  · obtain ⟨c₁, c₂, hpair⟩ := exists_isPosteriorArgmaxPair hC p
    have hmap : ∀ c : Fin C, (p.map σ) c = p (σ.symm c) := fun c ↦ by
      rw [PMF.map_apply]
      refine (tsum_eq_single (σ.symm c) fun a ha ↦ ?_).trans (by simp)
      have hne : c ≠ σ a := fun h ↦ ha (σ.symm_apply_eq.mpr h).symm
      simp [hne]
    have hpair' : IsPosteriorArgmaxPair (p.map σ) (σ c₁) (σ c₂) := by
      rw [isPosteriorArgmaxPair_iff] at hpair ⊢
      refine ⟨σ.injective.ne hpair.1, fun c ↦ ?_, fun c hc ↦ ?_⟩
      · rw [hmap c, hmap (σ c₁), σ.symm_apply_apply]; exact hpair.2.1 _
      · rw [hmap c, hmap (σ c₂), σ.symm_apply_apply]
        exact hpair.2.2 _ fun h ↦ hc (by rw [← h, σ.apply_symm_apply])
    rw [posteriorGapClarity_eq_sub_of_argmaxPair (p.map σ) hpair',
      posteriorGapClarity_eq_sub_of_argmaxPair p hpair, hmap (σ c₁), hmap (σ c₂),
      σ.symm_apply_apply, σ.symm_apply_apply]
  · simp [posteriorGapClarity_def, hC]

/-- For `C ≥ 2`, `posteriorGapClarity p = 0` holds if and only if two distinct classes tie for the
maximum posterior probability. -/
theorem posteriorGapClarity_eq_zero_iff {C : ℕ} (hC : 2 ≤ C) (p : PMF (Fin C)) :
    posteriorGapClarity p = 0 ↔
      ∃ c₁ c₂ : Fin C, c₁ ≠ c₂ ∧ IsPosteriorArgmax p c₁ ∧ IsPosteriorArgmax p c₂ := by
  constructor
  · intro h0
    obtain ⟨c₁, c₂, hpair⟩ := exists_isPosteriorArgmaxPair hC p
    rw [posteriorGapClarity_eq_sub_of_argmaxPair p hpair] at h0
    have htoReal : (p c₁).toReal = (p c₂).toReal := by linarith
    have heq : p c₁ = p c₂ :=
      (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top c₁) (p.apply_ne_top c₂)).mp htoReal
    exact ⟨c₁, c₂, hpair.1, hpair.2.1, fun c ↦ (hpair.2.1 c).trans_eq heq⟩
  · rintro ⟨c₁, c₂, hne, hmax₁, hmax₂⟩
    have hpair : IsPosteriorArgmaxPair p c₁ c₂ := ⟨hne, hmax₁, fun c _ ↦ hmax₂ c⟩
    have heq : p c₁ = p c₂ := le_antisymm (hmax₂ c₁) (hmax₁ c₂)
    rw [posteriorGapClarity_eq_sub_of_argmaxPair p hpair, heq, sub_self]

@[simp] theorem posteriorGapClarity_uniform {C : ℕ} [NeZero C] :
    posteriorGapClarity (PMF.uniformFintype (Fin C)) = 0 := by
  have : Nonempty (Fin C) := Fin.pos_iff_nonempty.mp (NeZero.pos C)
  by_cases hC : 2 ≤ C
  · rw [posteriorGapClarity_eq_zero_iff hC]
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], fun c ↦ ?_, fun c ↦ ?_⟩ <;>
      simp [PMF.uniformFintype_apply]
  · simp [posteriorGapClarity_def, hC]

@[simp] theorem posteriorGapClarity_pure {C : ℕ} (hC : 2 ≤ C) (c₀ : Fin C) :
    posteriorGapClarity (PMF.pure c₀) = 1 := by
  have hne₂ : (Finset.univ.erase c₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨c₂, hc₂⟩ := hne₂
  have hc₂ne : c₀ ≠ c₂ := (Finset.mem_erase.mp hc₂).1.symm
  have hpair : IsPosteriorArgmaxPair (PMF.pure c₀) c₀ c₂ := by
    refine ⟨hc₂ne, fun c ↦ ?_, fun c hc ↦ ?_⟩
    · simp only [PMF.pure_apply]; split_ifs <;> simp
    · simp [PMF.pure_apply, hc, hc₂ne.symm]
  rw [posteriorGapClarity_eq_sub_of_argmaxPair (PMF.pure c₀) hpair]
  simp [PMF.pure_apply, hc₂ne.symm]

/-- For `C ≥ 2`, `posteriorGapClarity p = 1` holds if and only if `p` is a Dirac point-mass
posterior `PMF.pure c₀`. -/
theorem posteriorGapClarity_eq_one_iff {C : ℕ} (hC : 2 ≤ C) (p : PMF (Fin C)) :
    posteriorGapClarity p = 1 ↔ ∃ c₀ : Fin C, p = PMF.pure c₀ := by
  refine ⟨fun h1 ↦ ?_, by rintro ⟨c₀, rfl⟩; exact posteriorGapClarity_pure hC c₀⟩
  obtain ⟨c₁, c₂, hpair⟩ := exists_isPosteriorArgmaxPair hC p
  rw [posteriorGapClarity_eq_sub_of_argmaxPair p hpair] at h1
  have hc₁le : (p c₁).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one c₁)
  have hc₂ge : 0 ≤ (p c₂).toReal := ENNReal.toReal_nonneg
  have hc₁eq1 : (p c₁).toReal = 1 := by linarith
  have hc₂eq0 : (p c₂).toReal = 0 := by linarith
  refine ⟨c₁, ?_⟩
  ext c
  by_cases hc : c = c₁
  · subst hc
    rw [PMF.pure_apply_self, ← ENNReal.ofReal_toReal (p.apply_ne_top c), hc₁eq1, ENNReal.ofReal_one]
  · have hle : (p c).toReal ≤ 0 :=
      (((isPosteriorArgmaxPair_iff_toReal p c₁ c₂).mp hpair).2.2 c hc).trans_eq hc₂eq0
    have h0 : (p c).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
    rw [PMF.pure_apply_of_ne _ _ hc, ← ENNReal.ofReal_toReal (p.apply_ne_top c), h0,
      ENNReal.ofReal_zero]

end Papers.arxiv_2402_11925
