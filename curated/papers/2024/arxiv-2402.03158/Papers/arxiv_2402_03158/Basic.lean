module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Ben-Basat, Yaniv Ben-Itzhak, Michael
   Mitzenmacher, Shay Vargaftik, "Optimal and Near-Optimal Adaptive Vector Quantization",
   arXiv:2402.03158 (v1), https://arxiv.org/abs/2402.03158v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive Stochastic Quantization Foundations and Subset Optimality

This module formalizes the scalar Stochastic Quantization (SQ) probability law, the vector
Adaptive Stochastic Quantization (ASQ) objective and product probability law over
`EuclideanSpace ℝ (Fin d)`, coordinatewise and vector unbiasedness, variance decompositions, and
subset optimality (`Q ⊆ X`) from `neurips_2024.tex`
(`arXiv:2402.03158v1`), under standard Lean axioms.

## Main declarations

* `sqProb`, `sqMeasure`, `sqMeasure_unbiased`, `sqMeasure_mse_eq`, `sqMeasure_variance_eq`:
  scalar SQ law on `[a, b]` using `ProbabilityTheory.bernoulliMeasure`, proving unbiasedness
  `𝔼[x̂] = x` and variance `(b - x)(x - a)`.
* `lowerQuant`, `upperQuant`, `IsCoveringQ`, `asqMSE`, `asqMeasure`:
  coordinatewise quantization bounds, product probability measure `asqMeasure Q X`, coordinatewise
  and vector unbiasedness (`asqMeasure_unbiased`, `asqMeasure_vector_unbiased`), vector MSE
  identity `asqMeasure_mse_eq`, coordinatewise variance sum `asqMeasure_mse_eq_sum_variance`, and
  `ProbabilityTheory.variance` sum decomposition `asqMeasure_variance_sum`.
* `coordSet`, `optMSE`, `exists_subset_covering_le_mse`, `exists_optimal_subset`:
  subset optimality (`Q ⊆ coordSet X`) and attainment of `optMSE X s`.

## Source correspondence

Corresponds to `neurips_2024.tex` (`arXiv:2402.03158v1`),
Introduction (§1, line 240) and Background (§2.2–§2.3, lines 345–381).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_03158

open MeasureTheory ProbabilityTheory

section ScalarSQ

/-- Weight `p_a = (b - x) / (b - a)` in `[0, 1]` assigned to endpoint `a` by Stochastic
Quantization of `x ∈ [a, b]` (totalized to `[0, 1]` outside `a < b`). -/
noncomputable def sqProb (a b x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (if a < b then (b - x) / (b - a) else 1)),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

theorem sqProb_def (a b x : ℝ) :
    sqProb a b x = ⟨max 0 (min 1 (if a < b then (b - x) / (b - a) else 1)),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ := by
  rfl

@[simp]
theorem sqProb_coe_eq_of_lt {a b x : ℝ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    (sqProb a b x : ℝ) = (b - x) / (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h0 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hxb) hba.le
  have h1 : (b - x) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
  simp [sqProb, hab, h0, h1]

/-- Stochastic Quantization probability measure for rounding `x ∈ [a, b]` to `{a, b}`. -/
noncomputable def sqMeasure (a b x : ℝ) : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure a b (sqProb a b x)

theorem sqMeasure_def (a b x : ℝ) :
    sqMeasure a b x = ProbabilityTheory.bernoulliMeasure a b (sqProb a b x) := by
  rfl

instance instIsProbabilityMeasureSqMeasure (a b x : ℝ) :
    IsProbabilityMeasure (sqMeasure a b x) := by
  rw [sqMeasure_def]
  infer_instance

/-- Every sample drawn from `sqMeasure a b x` lies in `{a, b}` almost surely. -/
theorem sqMeasure_ae_mem_pair (a b x : ℝ) :
    ∀ᵐ y ∂sqMeasure a b x, y = a ∨ y = b := by
  rw [sqMeasure_def, ae_iff]
  have hnot : {y : ℝ | ¬ (y = a ∨ y = b)} = ({a, b} : Set ℝ)ᶜ := by
    ext y; simp [not_or]
  rw [hnot]
  exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem (sqProb a b x)
    ((MeasurableSet.singleton a).union (MeasurableSet.singleton b)).compl
    (by simp) (by simp)

/-- Unbiasedness of Stochastic Quantization: `𝔼[x̂] = x` for `x ∈ [a, b]`. -/
theorem sqMeasure_unbiased {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    ∫ y, y ∂sqMeasure a b x = x := by
  rw [sqMeasure_def, ProbabilityTheory.integral_bernoulliMeasure]
  rcases eq_or_lt_of_le (hax.trans hxb) with rfl | hab
  · have hx : x = a := le_antisymm hxb hax
    subst hx
    simp only [smul_eq_mul]
    ring
  · rw [sqProb_coe_eq_of_lt hab hax hxb]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    simp only [smul_eq_mul]
    field_simp [hba]
    ring

/-- The identity random variable has finite second moment under `sqMeasure a b x`. -/
theorem sqMeasure_memLp (a b x : ℝ) : MemLp id 2 (sqMeasure a b x) := by
  rw [sqMeasure_def, memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
  exact ProbabilityTheory.integrable_bernoulliMeasure a b (sqProb a b x) (fun z ↦ z ^ 2)

/-- Expected squared error of Stochastic Quantization: `𝔼[(x - x̂)^2] = (b - x)(x - a)` for
`x ∈ [a, b]`. -/
theorem sqMeasure_mse_eq {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    ∫ y, (x - y) ^ 2 ∂sqMeasure a b x = (b - x) * (x - a) := by
  rw [sqMeasure_def, ProbabilityTheory.integral_bernoulliMeasure]
  rcases eq_or_lt_of_le (hax.trans hxb) with rfl | hab
  · have hx : x = a := le_antisymm hxb hax
    subst hx
    simp only [smul_eq_mul, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
  · rw [sqProb_coe_eq_of_lt hab hax hxb]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    simp only [smul_eq_mul]
    field_simp [hba]
    ring

/-- Variance of Stochastic Quantization: `Var(x̂) = (b - x)(x - a)` for `x ∈ [a, b]`. -/
theorem sqMeasure_variance_eq {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    ProbabilityTheory.variance id (sqMeasure a b x) = (b - x) * (x - a) := by
  rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable]
  have hid : (sqMeasure a b x)[id] = x := sqMeasure_unbiased hax hxb
  calc
    ∫ y, (y - (sqMeasure a b x)[id]) ^ 2 ∂sqMeasure a b x
        = ∫ y, (x - y) ^ 2 ∂sqMeasure a b x := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          rw [hid]
          ring
    _ = (b - x) * (x - a) := sqMeasure_mse_eq hax hxb

end ScalarSQ

section VectorASQ

/-- Lower quantization endpoint `a_x = max {q ∈ Q | q ≤ x}` (defaulting to `x` if empty). -/
noncomputable def lowerQuant (Q : Finset ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : (Q.filter (· ≤ x)).Nonempty then (Q.filter (· ≤ x)).max' h else x

theorem lowerQuant_def (Q : Finset ℝ) (x : ℝ) :
    lowerQuant Q x = by
      classical
      exact if h : (Q.filter (· ≤ x)).Nonempty then (Q.filter (· ≤ x)).max' h else x := by
  rfl

/-- Upper quantization endpoint `b_x = min {q ∈ Q | x ≤ q}` (defaulting to `x` if empty). -/
noncomputable def upperQuant (Q : Finset ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : (Q.filter (x ≤ ·)).Nonempty then (Q.filter (x ≤ ·)).min' h else x

theorem upperQuant_def (Q : Finset ℝ) (x : ℝ) :
    upperQuant Q x = by
      classical
      exact if h : (Q.filter (x ≤ ·)).Nonempty then (Q.filter (x ≤ ·)).min' h else x := by
  rfl

/-- Membership of `lowerQuant Q x` in `Q` whenever `Q` contains an element `≤ x`. -/
theorem lowerQuant_mem {Q : Finset ℝ} {x : ℝ} (h : ∃ q ∈ Q, q ≤ x) :
    lowerQuant Q x ∈ Q := by
  classical
  have hne : (Q.filter (· ≤ x)).Nonempty :=
    let ⟨q, hq, hqx⟩ := h; ⟨q, Finset.mem_filter.mpr ⟨hq, hqx⟩⟩
  rw [lowerQuant_def]
  split_ifs
  exact (Finset.mem_filter.mp (Finset.max'_mem _ _)).1

/-- Upper bound `lowerQuant Q x ≤ x` whenever `Q` contains an element `≤ x`. -/
theorem lowerQuant_le {Q : Finset ℝ} {x : ℝ} (h : ∃ q ∈ Q, q ≤ x) :
    lowerQuant Q x ≤ x := by
  classical
  have hne : (Q.filter (· ≤ x)).Nonempty :=
    let ⟨q, hq, hqx⟩ := h; ⟨q, Finset.mem_filter.mpr ⟨hq, hqx⟩⟩
  rw [lowerQuant_def]
  split_ifs
  exact (Finset.mem_filter.mp (Finset.max'_mem (Q.filter (· ≤ x)) _)).2

/-- Maximality of `lowerQuant Q x` among elements of `Q` at most `x`. -/
theorem le_lowerQuant {Q : Finset ℝ} {x q : ℝ} (hq : q ∈ Q) (hqx : q ≤ x) :
    q ≤ lowerQuant Q x := by
  classical
  have hne : (Q.filter (· ≤ x)).Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hqx⟩⟩
  rw [lowerQuant_def]
  split_ifs
  exact Finset.le_max' _ q (Finset.mem_filter.mpr ⟨hq, hqx⟩)

/-- Membership of `upperQuant Q x` in `Q` whenever `Q` contains an element `≥ x`. -/
theorem upperQuant_mem {Q : Finset ℝ} {x : ℝ} (h : ∃ q ∈ Q, x ≤ q) :
    upperQuant Q x ∈ Q := by
  classical
  have hne : (Q.filter (x ≤ ·)).Nonempty :=
    let ⟨q, hq, hxq⟩ := h; ⟨q, Finset.mem_filter.mpr ⟨hq, hxq⟩⟩
  rw [upperQuant_def]
  split_ifs
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

/-- Lower bound `x ≤ upperQuant Q x` whenever `Q` contains an element `≥ x`. -/
theorem le_upperQuant {Q : Finset ℝ} {x : ℝ} (h : ∃ q ∈ Q, x ≤ q) :
    x ≤ upperQuant Q x := by
  classical
  have hne : (Q.filter (x ≤ ·)).Nonempty :=
    let ⟨q, hq, hxq⟩ := h; ⟨q, Finset.mem_filter.mpr ⟨hq, hxq⟩⟩
  rw [upperQuant_def]
  split_ifs
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

/-- Minimality of `upperQuant Q x` among elements of `Q` at least `x`. -/
theorem upperQuant_le {Q : Finset ℝ} {x q : ℝ} (hq : q ∈ Q) (hxq : x ≤ q) :
    upperQuant Q x ≤ q := by
  classical
  have hne : (Q.filter (x ≤ ·)).Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hxq⟩⟩
  rw [upperQuant_def]
  split_ifs
  exact Finset.min'_le _ q (Finset.mem_filter.mpr ⟨hq, hxq⟩)

@[simp]
theorem lowerQuant_eq_self {Q : Finset ℝ} {x : ℝ} (hx : x ∈ Q) :
    lowerQuant Q x = x :=
  le_antisymm (lowerQuant_le ⟨x, hx, le_rfl⟩) (le_lowerQuant hx le_rfl)

@[simp]
theorem upperQuant_eq_self {Q : Finset ℝ} {x : ℝ} (hx : x ∈ Q) :
    upperQuant Q x = x :=
  le_antisymm (upperQuant_le hx le_rfl) (le_upperQuant ⟨x, hx, le_rfl⟩)

/-- Enlarging `Q₁ ⊆ Q₂` increases `lowerQuant`. -/
theorem lowerQuant_le_lowerQuant_of_subset {Q₁ Q₂ : Finset ℝ} {x : ℝ} (hsub : Q₁ ⊆ Q₂)
    (h1 : ∃ q ∈ Q₁, q ≤ x) :
    lowerQuant Q₁ x ≤ lowerQuant Q₂ x :=
  le_lowerQuant (hsub (lowerQuant_mem h1)) (lowerQuant_le h1)

/-- Enlarging `Q₁ ⊆ Q₂` decreases `upperQuant`. -/
theorem upperQuant_le_upperQuant_of_subset {Q₁ Q₂ : Finset ℝ} {x : ℝ} (hsub : Q₁ ⊆ Q₂)
    (h1 : ∃ q ∈ Q₁, x ≤ q) :
    upperQuant Q₂ x ≤ upperQuant Q₁ x :=
  upperQuant_le (hsub (upperQuant_mem h1)) (le_upperQuant h1)

/-- Predicate stating that quantization set `Q` brackets every coordinate of `X`. -/
def IsCoveringQ {d : ℕ} (Q : Finset ℝ) (X : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin d, (∃ q ∈ Q, q ≤ X i) ∧ (∃ q ∈ Q, X i ≤ q)

@[simp]
theorem isCoveringQ_iff {d : ℕ} {Q : Finset ℝ} {X : EuclideanSpace ℝ (Fin d)} :
    IsCoveringQ Q X ↔ ∀ i : Fin d, (∃ q ∈ Q, q ≤ X i) ∧ (∃ q ∈ Q, X i ≤ q) := Iff.rfl

/-- Covering sets are upward closed under inclusion. -/
theorem IsCoveringQ.mono {d : ℕ} {Q₁ Q₂ : Finset ℝ} {X : EuclideanSpace ℝ (Fin d)}
    (h1 : IsCoveringQ Q₁ X) (hsub : Q₁ ⊆ Q₂) : IsCoveringQ Q₂ X := fun i ↦
  let ⟨⟨q₁, hq₁, hle⟩, ⟨q₂, hq₂, hge⟩⟩ := h1 i
  ⟨⟨q₁, hsub hq₁, hle⟩, ⟨q₂, hsub hq₂, hge⟩⟩

/-- Mean squared error `∑ i, (b_{x_i} - x_i)(x_i - a_{x_i})` of quantizing `X` using `Q`. -/
noncomputable def asqMSE {d : ℕ} (Q : Finset ℝ) (X : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (upperQuant Q (X i) - X i) * (X i - lowerQuant Q (X i))

theorem asqMSE_def {d : ℕ} (Q : Finset ℝ) (X : EuclideanSpace ℝ (Fin d)) :
    asqMSE Q X = ∑ i : Fin d, (upperQuant Q (X i) - X i) * (X i - lowerQuant Q (X i)) := by
  rfl

/-- Nonnegativity of `asqMSE Q X` for any covering quantization set `Q`. -/
theorem asqMSE_nonneg {d : ℕ} {Q : Finset ℝ} {X : EuclideanSpace ℝ (Fin d)}
    (hQ : IsCoveringQ Q X) : 0 ≤ asqMSE Q X := by
  rw [asqMSE_def]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ ?_
  · exact sub_nonneg.mpr (le_upperQuant (hQ i).2)
  · exact sub_nonneg.mpr (lowerQuant_le (hQ i).1)

/-- Monotonicity of `asqMSE` under enlargement `Q₁ ⊆ Q₂`. -/
theorem asqMSE_le_of_subset {d : ℕ} {Q₁ Q₂ : Finset ℝ} {X : EuclideanSpace ℝ (Fin d)}
    (hQ₁ : IsCoveringQ Q₁ X) (hsub : Q₁ ⊆ Q₂) :
    asqMSE Q₂ X ≤ asqMSE Q₁ X := by
  have hQ₂ : IsCoveringQ Q₂ X := hQ₁.mono hsub
  simp only [asqMSE_def]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ ?_ ?_ ?_
  · exact sub_le_sub_right (upperQuant_le_upperQuant_of_subset hsub (hQ₁ i).2) _
  · exact sub_le_sub_left (lowerQuant_le_lowerQuant_of_subset hsub (hQ₁ i).1) _
  · exact sub_nonneg.mpr (lowerQuant_le (hQ₂ i).1)
  · exact sub_nonneg.mpr (le_upperQuant (hQ₁ i).2)

/-- Product probability law of independent coordinatewise Stochastic Quantization of `X`
over `Q`. -/
noncomputable def asqMeasure {d : ℕ} (Q : Finset ℝ) (X : EuclideanSpace ℝ (Fin d)) :
    Measure (Fin d → ℝ) :=
  Measure.pi fun i ↦ sqMeasure (lowerQuant Q (X i)) (upperQuant Q (X i)) (X i)

theorem asqMeasure_def {d : ℕ} (Q : Finset ℝ) (X : EuclideanSpace ℝ (Fin d)) :
    asqMeasure Q X =
      Measure.pi fun i ↦ sqMeasure (lowerQuant Q (X i)) (upperQuant Q (X i)) (X i) := by
  rfl

instance instIsProbabilityMeasureAsqMeasure {d : ℕ} (Q : Finset ℝ)
    (X : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (asqMeasure Q X) := by
  rw [asqMeasure_def]
  infer_instance

/-- Every quantized sample `X̂` from `asqMeasure Q X` takes all coordinates in `Q` almost
surely. -/
theorem asqMeasure_ae_mem {d : ℕ} {Q : Finset ℝ} {X : EuclideanSpace ℝ (Fin d)}
    (hQ : IsCoveringQ Q X) :
    ∀ᵐ ω ∂asqMeasure Q X, ∀ i : Fin d, ω i ∈ Q := by
  rw [asqMeasure_def, ae_all_iff]
  intro i
  have hpair : ∀ᵐ y ∂sqMeasure (lowerQuant Q (X i)) (upperQuant Q (X i)) (X i),
      y = lowerQuant Q (X i) ∨ y = upperQuant Q (X i) :=
    sqMeasure_ae_mem_pair _ _ _
  filter_upwards [(measurePreserving_eval
    (fun j : Fin d ↦ sqMeasure (lowerQuant Q (X j)) (upperQuant Q (X j)) (X j))
    i).quasiMeasurePreserving.ae hpair] with ω hω
  change ω i = lowerQuant Q (X i) ∨ ω i = upperQuant Q (X i) at hω
  rcases hω with hω | hω <;> rw [hω]
  · exact lowerQuant_mem (hQ i).1
  · exact upperQuant_mem (hQ i).2

/-- Coordinatewise unbiasedness of ASQ: `𝔼[X̂_i] = X_i` for every coordinate `i`. -/
theorem asqMeasure_unbiased {d : ℕ} {Q : Finset ℝ} {X : EuclideanSpace ℝ (Fin d)}
    (hQ : IsCoveringQ Q X) (i : Fin d) :
    ∫ ω, ω i ∂asqMeasure Q X = X i := by
  rw [asqMeasure_def]
  have hmp := measurePreserving_eval
    (fun j : Fin d ↦ sqMeasure (lowerQuant Q (X j)) (upperQuant Q (X j)) (X j)) i
  have hint : ∫ ω : Fin d → ℝ, ω i ∂Measure.pi
      (fun j ↦ sqMeasure (lowerQuant Q (X j)) (upperQuant Q (X j)) (X j)) =
      ∫ y : ℝ, y ∂sqMeasure (lowerQuant Q (X i)) (upperQuant Q (X i)) (X i) := by
    have h := integral_map (μ := Measure.pi
      (fun j ↦ sqMeasure (lowerQuant Q (X j)) (upperQuant Q (X j)) (X j)))
      (φ := Function.eval i) (f := fun y : ℝ ↦ y)
      (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable
    rw [hmp.map_eq] at h
    exact h.symm
  rw [hint]
  exact sqMeasure_unbiased (lowerQuant_le (hQ i).1) (le_upperQuant (hQ i).2)

/-- Expected squared Euclidean error identity `𝔼[‖X - X̂‖₂²] = ∑_x (b_x - x)(x - a_x)`. -/
theorem asqMeasure_mse_eq {d : ℕ} {Q : Finset ℝ} {X : EuclideanSpace ℝ (Fin d)}
    (hQ : IsCoveringQ Q X) :
    ∫ ω, ‖X - (WithLp.equiv 2 (Fin d → ℝ)).symm ω‖ ^ 2 ∂asqMeasure Q X = asqMSE Q X := by
  have hnorm : ∀ ω : Fin d → ℝ,
      ‖X - (WithLp.equiv 2 (Fin d → ℝ)).symm ω‖ ^ 2 = ∑ i : Fin d, (X i - ω i) ^ 2 := by
    intro ω
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  rw [MeasureTheory.integral_finsetSum]
  · rw [asqMSE_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [asqMeasure_def]
    have hmp := measurePreserving_eval
      (fun j : Fin d ↦ sqMeasure (lowerQuant Q (X j)) (upperQuant Q (X j)) (X j)) i
    have hint : ∫ ω : Fin d → ℝ, (X i - ω i) ^ 2 ∂Measure.pi
        (fun j ↦ sqMeasure (lowerQuant Q (X j)) (upperQuant Q (X j)) (X j)) =
        ∫ y : ℝ, (X i - y) ^ 2 ∂sqMeasure (lowerQuant Q (X i)) (upperQuant Q (X i)) (X i) := by
      have hm : Measurable (fun y : ℝ ↦ (X i - y) ^ 2) :=
        (measurable_const.sub measurable_id).pow_const 2
      have h := integral_map (μ := Measure.pi
        (fun j ↦ sqMeasure (lowerQuant Q (X j)) (upperQuant Q (X j)) (X j)))
        (φ := Function.eval i) (f := fun y : ℝ ↦ (X i - y) ^ 2)
        (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable
      rw [hmp.map_eq] at h
      exact h.symm
    rw [hint]
    exact sqMeasure_mse_eq (lowerQuant_le (hQ i).1) (le_upperQuant (hQ i).2)
  · intro i _
    rw [asqMeasure_def]
    have hmp := measurePreserving_eval
      (fun j : Fin d ↦ sqMeasure (lowerQuant Q (X j)) (upperQuant Q (X j)) (X j)) i
    have hmem : MemLp (fun y : ℝ ↦ X i - y) 2
        (sqMeasure (lowerQuant Q (X i)) (upperQuant Q (X i)) (X i)) :=
      (memLp_const (X i)).sub (sqMeasure_memLp _ _ _)
    have hmem_pi : MemLp (fun ω : Fin d → ℝ ↦ X i - ω i) 2
        (Measure.pi fun j ↦ sqMeasure (lowerQuant Q (X j)) (upperQuant Q (X j)) (X j)) :=
      hmem.comp_measurePreserving hmp
    exact (memLp_two_iff_integrable_sq hmem_pi.aestronglyMeasurable).mp hmem_pi

/-- Vector-valued unbiasedness of ASQ: `𝔼[X̂] = X` in `EuclideanSpace ℝ (Fin d)`. -/
theorem asqMeasure_vector_unbiased {d : ℕ} {Q : Finset ℝ} {X : EuclideanSpace ℝ (Fin d)}
    (hQ : IsCoveringQ Q X) :
    ∫ ω, (WithLp.equiv 2 (Fin d → ℝ)).symm ω ∂asqMeasure Q X = X := by
  have hdecomp : ∀ v : EuclideanSpace ℝ (Fin d),
      v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := fun v ↦ by
    ext j
    simp [Pi.single_apply]
  have hfun : (fun ω : Fin d → ℝ ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm ω) =
      fun ω ↦ ∑ i : Fin d, ω i • EuclideanSpace.single i (1 : ℝ) := by
    ext ω j
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j)
      (hdecomp ((WithLp.equiv 2 (Fin d → ℝ)).symm ω))
  rw [hfun, MeasureTheory.integral_finsetSum]
  · simp_rw [integral_smul_const, asqMeasure_unbiased hQ]
    exact (hdecomp X).symm
  · intro i _
    have hmem : MemLp (fun ω : Fin d → ℝ ↦ ω i) 2 (asqMeasure Q X) := by
      rw [asqMeasure_def]
      exact (sqMeasure_memLp (lowerQuant Q (X i)) (upperQuant Q (X i)) (X i)).comp_measurePreserving
        (measurePreserving_eval
          (fun j : Fin d ↦ sqMeasure (lowerQuant Q (X j)) (upperQuant Q (X j)) (X j)) i)
    exact (hmem.integrable one_le_two).smul_const _

/-- Coordinatewise variance of ASQ: `Var(X̂_i) = (b_{X_i} - X_i)(X_i - a_{X_i})`. -/
theorem asqMeasure_variance_coord {d : ℕ} {Q : Finset ℝ} {X : EuclideanSpace ℝ (Fin d)}
    (hQ : IsCoveringQ Q X) (i : Fin d) :
    ProbabilityTheory.variance (fun ω ↦ ω i) (asqMeasure Q X) =
      (upperQuant Q (X i) - X i) * (X i - lowerQuant Q (X i)) := by
  rw [ProbabilityTheory.variance_eq_integral (measurable_pi_apply i).aemeasurable]
  have hexp : (asqMeasure Q X)[fun ω ↦ ω i] = X i := asqMeasure_unbiased hQ i
  have hcongr : ∫ ω, (ω i - (asqMeasure Q X)[fun ω ↦ ω i]) ^ 2 ∂asqMeasure Q X =
      ∫ ω, (X i - ω i) ^ 2 ∂asqMeasure Q X := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [hexp]; ring
  rw [hcongr, asqMeasure_def]
  have hmp := measurePreserving_eval
    (fun j : Fin d ↦ sqMeasure (lowerQuant Q (X j)) (upperQuant Q (X j)) (X j)) i
  have hm : Measurable (fun y : ℝ ↦ (X i - y) ^ 2) :=
    (measurable_const.sub measurable_id).pow_const 2
  have hint := integral_map (μ := Measure.pi
    (fun j ↦ sqMeasure (lowerQuant Q (X j)) (upperQuant Q (X j)) (X j)))
    (φ := Function.eval i) (f := fun y : ℝ ↦ (X i - y) ^ 2)
    (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable
  rw [hmp.map_eq] at hint
  rw [← hint]
  exact sqMeasure_mse_eq (lowerQuant_le (hQ i).1) (le_upperQuant (hQ i).2)

/-- Sum-of-variances MSE decomposition: `𝔼[‖X̂ - X‖₂²] = ∑ i, Var(X̂_i)`. -/
theorem asqMeasure_mse_eq_sum_variance {d : ℕ} {Q : Finset ℝ} {X : EuclideanSpace ℝ (Fin d)}
    (hQ : IsCoveringQ Q X) :
    ∫ ω, ‖(WithLp.equiv 2 (Fin d → ℝ)).symm ω - X‖ ^ 2 ∂asqMeasure Q X =
      ∑ i : Fin d, ProbabilityTheory.variance (fun ω ↦ ω i) (asqMeasure Q X) := by
  have hsymm : ∀ ω : Fin d → ℝ,
      ‖(WithLp.equiv 2 (Fin d → ℝ)).symm ω - X‖ ^ 2 =
        ‖X - (WithLp.equiv 2 (Fin d → ℝ)).symm ω‖ ^ 2 := fun ω ↦ by
    rw [norm_sub_rev]
  simp_rw [hsymm, asqMeasure_variance_coord hQ]
  rw [asqMeasure_mse_eq hQ, asqMSE_def]

/-- Variance of the sum of independently quantized coordinates equals `asqMSE Q X`. -/
theorem asqMeasure_variance_sum {d : ℕ} {Q : Finset ℝ} {X : EuclideanSpace ℝ (Fin d)}
    (hQ : IsCoveringQ Q X) :
    ProbabilityTheory.variance (fun ω ↦ ∑ i : Fin d, ω i) (asqMeasure Q X) = asqMSE Q X := by
  rw [asqMeasure_def]
  have hpi := ProbabilityTheory.variance_sum_pi (ι := Fin d) (Ω := fun _ ↦ ℝ)
    (μ := fun i ↦ sqMeasure (lowerQuant Q (X i)) (upperQuant Q (X i)) (X i))
    (X := fun _ y ↦ y) (fun i ↦ sqMeasure_memLp _ _ _)
  have hfun : (∑ i : Fin d, fun ω : Fin d → ℝ ↦ ω i) = (fun ω : Fin d → ℝ ↦ ∑ i : Fin d, ω i) := by
    ext ω; simp
  rw [hfun] at hpi
  rw [hpi, asqMSE_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sqMeasure_variance_eq (lowerQuant_le (hQ i).1) (le_upperQuant (hQ i).2)

end VectorASQ

section SubsetOptimality

/-- Finite set of distinct coordinate values appearing in `X`. -/
noncomputable def coordSet {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) : Finset ℝ := by
  classical
  exact Finset.univ.image fun i : Fin d ↦ X i

theorem coordSet_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) :
    coordSet X = by
      classical
      exact Finset.univ.image fun i : Fin d ↦ X i := by
  rfl

@[simp]
theorem mem_coordSet_iff {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} {x : ℝ} :
    x ∈ coordSet X ↔ ∃ i : Fin d, X i = x := by
  classical
  simp [coordSet_def]

/-- The full coordinate set `coordSet X` always covers `X`. -/
theorem isCoveringQ_coordSet {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) :
    IsCoveringQ (coordSet X) X := fun i ↦
  ⟨⟨X i, mem_coordSet_iff.mpr ⟨i, rfl⟩, le_rfl⟩, ⟨X i, mem_coordSet_iff.mpr ⟨i, rfl⟩, le_rfl⟩⟩

private lemma insert_sdiff_card_lt {Q Q' C : Finset ℝ} {q t : ℝ} (hq : q ∈ Q) (hqC : q ∉ C)
    (hQ' : Q' = Q.erase q) (ht : t ∈ Q' ∪ C) :
    (insert t Q' \ C).card < (Q \ C).card := by
  classical
  have hsub : insert t Q' \ C ⊆ Q' \ C := by
    intro y hy
    rcases Finset.mem_sdiff.mp hy with ⟨hy_ins, hyC⟩
    rcases Finset.mem_insert.mp hy_ins with rfl | hyQ'
    · rcases Finset.mem_union.mp ht with hyQ' | hyC'
      · exact Finset.mem_sdiff.mpr ⟨hyQ', hyC⟩
      · exact False.elim (hyC hyC')
    · exact Finset.mem_sdiff.mpr ⟨hyQ', hyC⟩
  have hlt : Q' \ C ⊂ Q \ C := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqC⟩, fun h ↦ by
        rw [hQ'] at h
        exact (Finset.mem_sdiff.mp h).1 |> Finset.notMem_erase q Q⟩
    · intro y hy
      rw [hQ'] at hy
      exact Finset.mem_sdiff.mpr ⟨Finset.erase_subset q Q (Finset.mem_sdiff.mp hy).1,
        (Finset.mem_sdiff.mp hy).2⟩
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_lt_card hlt)

private lemma exists_subset_step {d : ℕ} (hd : 0 < d) (X : EuclideanSpace ℝ (Fin d))
    {Q : Finset ℝ} (hQ : IsCoveringQ Q X) {q : ℝ} (hq : q ∈ Q) (hqC : q ∉ coordSet X) :
    ∃ Q₁ : Finset ℝ, Q₁.card ≤ Q.card ∧ IsCoveringQ Q₁ X ∧ asqMSE Q₁ X ≤ asqMSE Q X ∧
      (Q₁ \ coordSet X).card < (Q \ coordSet X).card := by
  classical
  let Q' := Q.erase q
  let S := Q' ∪ coordSet X
  have hS_ne : S.Nonempty := ⟨X ⟨0, hd⟩, Finset.mem_union_right _ (mem_coordSet_iff.mpr ⟨_, rfl⟩)⟩
  have hqS : q ∉ S := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · exact Finset.notMem_erase q Q h1
    · exact hqC h2
  have hcard_ins : ∀ t : ℝ, (insert t Q').card ≤ Q.card := fun t ↦ by
    have h1 : (insert t Q').card ≤ Q'.card + 1 := Finset.card_insert_le t Q'
    have h2 : Q'.card + 1 = Q.card := Finset.card_erase_add_one hq
    omega
  by_cases hlo : ∃ t ∈ S, t ≤ q
  · by_cases hhi : ∃ t ∈ S, q ≤ t
    · have hSlo_ne : (S.filter (· < q)).Nonempty := by
        obtain ⟨t, htS, htq⟩ := hlo
        have hne : t ≠ q := fun h ↦ hqS (h ▸ htS)
        exact ⟨t, Finset.mem_filter.mpr ⟨htS, lt_of_le_of_ne htq hne⟩⟩
      have hShi_ne : (S.filter (q < ·)).Nonempty := by
        obtain ⟨t, htS, hqt⟩ := hhi
        have hne : q ≠ t := fun h ↦ hqS (h.symm ▸ htS)
        exact ⟨t, Finset.mem_filter.mpr ⟨htS, lt_of_le_of_ne hqt hne⟩⟩
      let l := (S.filter (· < q)).max' hSlo_ne
      let u := (S.filter (q < ·)).min' hShi_ne
      have hlS : l ∈ S := (Finset.mem_filter.mp (Finset.max'_mem _ hSlo_ne)).1
      have hlq : l < q := (Finset.mem_filter.mp (Finset.max'_mem _ hSlo_ne)).2
      have huS : u ∈ S := (Finset.mem_filter.mp (Finset.min'_mem _ hShi_ne)).1
      have hqu : q < u := (Finset.mem_filter.mp (Finset.min'_mem _ hShi_ne)).2
      have hnoS : ∀ t ∈ S, t ≤ l ∨ u ≤ t := by
        intro t htS
        rcases lt_trichotomy t q with htq | rfl | hqt
        · exact Or.inl (Finset.le_max' _ t (Finset.mem_filter.mpr ⟨htS, htq⟩))
        · exact False.elim (hqS htS)
        · exact Or.inr (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨htS, hqt⟩))
      have hQ_eq : insert q Q' = Q := Finset.insert_erase hq
      have hcov_l : IsCoveringQ (insert l Q') X := by
        intro i
        rcases hnoS (X i) (Finset.mem_union_right _ (mem_coordSet_iff.mpr ⟨i, rfl⟩)) with
          hXi | hXi
        · refine ⟨?_, ⟨l, Finset.mem_insert_self l Q', hXi⟩⟩
          obtain ⟨a, haQ, haX⟩ := (hQ i).1
          have ha_ne : a ≠ q := by linarith
          exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha_ne, haQ⟩), haX⟩
        · refine ⟨⟨l, Finset.mem_insert_self l Q', (hlq.trans hqu).le.trans hXi⟩, ?_⟩
          obtain ⟨b, hbQ, hXb⟩ := (hQ i).2
          have hb_ne : b ≠ q := by linarith
          exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hb_ne, hbQ⟩), hXb⟩
      have hcov_u : IsCoveringQ (insert u Q') X := by
        intro i
        rcases hnoS (X i) (Finset.mem_union_right _ (mem_coordSet_iff.mpr ⟨i, rfl⟩)) with
          hXi | hXi
        · refine ⟨?_, ⟨u, Finset.mem_insert_self u Q', hXi.trans (hlq.trans hqu).le⟩⟩
          obtain ⟨a, haQ, haX⟩ := (hQ i).1
          have ha_ne : a ≠ q := by linarith
          exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha_ne, haQ⟩), haX⟩
        · refine ⟨⟨u, Finset.mem_insert_self u Q', hXi⟩, ?_⟩
          obtain ⟨b, hbQ, hXb⟩ := (hQ i).2
          have hb_ne : b ≠ q := by linarith
          exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hb_ne, hbQ⟩), hXb⟩
      let linTerm (i : Fin d) (t : ℝ) : ℝ :=
        if X i ≤ l then
          if ∃ p ∈ Q', X i ≤ p ∧ p ≤ l then
            (upperQuant Q' (X i) - X i) * (X i - lowerQuant Q' (X i))
          else
            (t - X i) * (X i - lowerQuant Q' (X i))
        else
          if ∃ p ∈ Q', u ≤ p ∧ p ≤ X i then
            (upperQuant Q' (X i) - X i) * (X i - lowerQuant Q' (X i))
          else
            (upperQuant Q' (X i) - X i) * (X i - t)
      have hmatch : ∀ t ∈ ({l, q, u} : Finset ℝ),
          asqMSE (insert t Q') X = ∑ i : Fin d, linTerm i t := by
        intro t ht
        have htl : l ≤ t := by
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact le_rfl
          · rcases Finset.mem_insert.mp ht with rfl | ht
            · exact hlq.le
            · rw [Finset.mem_singleton.mp ht]; exact (hlq.trans hqu).le
        have htu : t ≤ u := by
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact (hlq.trans hqu).le
          · rcases Finset.mem_insert.mp ht with rfl | ht
            · exact hqu.le
            · rw [Finset.mem_singleton.mp ht]
        rw [asqMSE_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases hnoS (X i) (Finset.mem_union_right _ (mem_coordSet_iff.mpr ⟨i, rfl⟩)) with
          hXil | hXiu
        · have hlow_eq : lowerQuant (insert t Q') (X i) = lowerQuant Q' (X i) ∨
              (X i = l ∧ t = l) := by
            by_cases hxl : X i = l ∧ t = l
            · exact Or.inr hxl
            · left
              have hlt_t : X i < t := by
                rcases lt_or_eq_of_le hXil with hlt | heq
                · exact hlt.trans_le htl
                · exact lt_of_le_of_ne (heq ▸ htl) fun h ↦ hxl ⟨heq, heq.symm.trans h |>.symm⟩
              apply le_antisymm
              · have hne : ∃ p ∈ insert t Q', p ≤ X i := by
                  obtain ⟨a, haQ, haX⟩ := (hQ i).1
                  have ha_ne : a ≠ q := by linarith
                  exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha_ne, haQ⟩), haX⟩
                have hm := lowerQuant_mem hne
                have hmle := lowerQuant_le hne
                rcases Finset.mem_insert.mp hm with h_eq | hmQ'
                · rw [h_eq] at hmle
                  exact False.elim (hlt_t.not_ge hmle)
                · exact le_lowerQuant hmQ' hmle
              · obtain ⟨a, haQ, haX⟩ := (hQ i).1
                have ha_ne : a ≠ q := by linarith
                exact lowerQuant_le_lowerQuant_of_subset (Finset.subset_insert t Q')
                  ⟨a, Finset.mem_erase.mpr ⟨ha_ne, haQ⟩, haX⟩
          dsimp only [linTerm]
          rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hXil)]
          split_ifs with hp
          · obtain ⟨p, hpQ', hXp, hpl⟩ := hp
            rcases hlow_eq with hlow | ⟨h1, h2⟩
            · have hupp : upperQuant (insert t Q') (X i) = upperQuant Q' (X i) := by
                apply le_antisymm
                · exact upperQuant_le_upperQuant_of_subset (Finset.subset_insert t Q')
                    ⟨p, hpQ', hXp⟩
                · have hne : ∃ r ∈ insert t Q', X i ≤ r := ⟨p, Finset.mem_insert_of_mem hpQ', hXp⟩
                  have hm := upperQuant_mem hne
                  have hlem := le_upperQuant hne
                  rcases Finset.mem_insert.mp hm with h_eq | hmQ'
                  · rw [h_eq]
                    exact (upperQuant_le hpQ' hXp).trans (hpl.trans htl)
                  · exact upperQuant_le hmQ' hlem
              rw [hlow, hupp]
            · have hp_eq : p = X i := le_antisymm (hpl.trans h1.symm.le) hXp
              have hp_mem : X i ∈ Q' := hp_eq ▸ hpQ'
              have hmem_ins : X i ∈ insert t Q' := Finset.mem_insert_of_mem hp_mem
              simp [lowerQuant_eq_self hp_mem, upperQuant_eq_self hp_mem,
                lowerQuant_eq_self hmem_ins, upperQuant_eq_self hmem_ins]
          · rcases eq_or_lt_of_le (hXil.trans htl) with hXt | hXt
            · have hXt' : t = X i := hXt.symm
              have hmem : X i ∈ insert (X i) Q' := Finset.mem_insert_self (X i) Q'
              rw [hXt', upperQuant_eq_self hmem]
              ring
            · have hupp : upperQuant (insert t Q') (X i) = t := by
                apply le_antisymm
                · exact upperQuant_le (Finset.mem_insert_self t Q') hXt.le
                · have hne : ∃ r ∈ insert t Q', X i ≤ r :=
                    ⟨t, Finset.mem_insert_self t Q', hXt.le⟩
                  have hm := upperQuant_mem hne
                  have hlem := le_upperQuant hne
                  rcases Finset.mem_insert.mp hm with h_eq | hmQ'
                  · rw [h_eq]
                  · rcases hnoS _ (Finset.mem_union_left _ hmQ') with hml | hmu
                    · exact False.elim (hp ⟨_, hmQ', hlem, hml⟩)
                    · exact htu.trans hmu
              have hlow' : lowerQuant (insert t Q') (X i) = lowerQuant Q' (X i) := by
                rcases hlow_eq with hlow | ⟨h1, h2⟩
                · exact hlow
                · exact False.elim (hXt.ne (h1.trans h2.symm))
              rw [hlow', hupp]
        · have hnot_l : ¬ X i ≤ l := fun h ↦ ((hlq.trans hqu).trans_le hXiu).not_ge h
          have hupp_eq : upperQuant (insert t Q') (X i) = upperQuant Q' (X i) ∨
              (X i = u ∧ t = u) := by
            by_cases hxu : X i = u ∧ t = u
            · exact Or.inr hxu
            · left
              have hlt_t : t < X i := by
                rcases lt_or_eq_of_le hXiu with hlt | heq
                · exact htu.trans_lt hlt
                · exact lt_of_le_of_ne (heq ▸ htu) fun h ↦ hxu ⟨heq.symm, h.trans heq.symm⟩
              apply le_antisymm
              · obtain ⟨b, hbQ, hXb⟩ := (hQ i).2
                have hb_ne : b ≠ q := by linarith
                exact upperQuant_le_upperQuant_of_subset (Finset.subset_insert t Q')
                  ⟨b, Finset.mem_erase.mpr ⟨hb_ne, hbQ⟩, hXb⟩
              · have hne : ∃ r ∈ insert t Q', X i ≤ r := by
                  obtain ⟨b, hbQ, hXb⟩ := (hQ i).2
                  have hb_ne : b ≠ q := by linarith
                  exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hb_ne, hbQ⟩), hXb⟩
                have hm := upperQuant_mem hne
                have hlem := le_upperQuant hne
                rcases Finset.mem_insert.mp hm with h_eq | hmQ'
                · rw [h_eq] at hlem
                  exact False.elim (hlt_t.not_ge hlem)
                · exact upperQuant_le hmQ' hlem
          dsimp only [linTerm]
          rw [ite_eq_right_iff.mpr fun h_l ↦ False.elim (hnot_l h_l)]
          split_ifs with hp
          · obtain ⟨p, hpQ', hup, hpX⟩ := hp
            rcases hupp_eq with hupp | ⟨h1, h2⟩
            · have hlow : lowerQuant (insert t Q') (X i) = lowerQuant Q' (X i) := by
                apply le_antisymm
                · have hne : ∃ r ∈ insert t Q', r ≤ X i := ⟨p, Finset.mem_insert_of_mem hpQ', hpX⟩
                  have hm := lowerQuant_mem hne
                  have hmle := lowerQuant_le hne
                  rcases Finset.mem_insert.mp hm with h_eq | hmQ'
                  · rw [h_eq]
                    exact (htu.trans hup).trans (le_lowerQuant hpQ' hpX)
                  · exact le_lowerQuant hmQ' hmle
                · exact lowerQuant_le_lowerQuant_of_subset (Finset.subset_insert t Q')
                    ⟨p, hpQ', hpX⟩
              rw [hlow, hupp]
            · have hp_eq : p = X i := by linarith
              have hp_mem : X i ∈ Q' := hp_eq ▸ hpQ'
              have hmem_ins : X i ∈ insert t Q' := Finset.mem_insert_of_mem hp_mem
              simp [lowerQuant_eq_self hp_mem, upperQuant_eq_self hp_mem,
                lowerQuant_eq_self hmem_ins, upperQuant_eq_self hmem_ins]
          · rcases eq_or_lt_of_le (htu.trans hXiu) with htX | htX
            · have htX' : t = X i := htX
              have hmem : X i ∈ insert (X i) Q' := Finset.mem_insert_self (X i) Q'
              rw [htX', lowerQuant_eq_self hmem]
              ring
            · have hlow : lowerQuant (insert t Q') (X i) = t := by
                apply le_antisymm
                · have hne : ∃ r ∈ insert t Q', r ≤ X i :=
                    ⟨t, Finset.mem_insert_self t Q', htX.le⟩
                  have hm := lowerQuant_mem hne
                  have hmle := lowerQuant_le hne
                  rcases Finset.mem_insert.mp hm with h_eq | hmQ'
                  · rw [h_eq]
                  · rcases hnoS _ (Finset.mem_union_left _ hmQ') with hml | hmu
                    · exact hml.trans htl
                    · exact False.elim (hp ⟨_, hmQ', hmu, hmle⟩)
                · exact le_lowerQuant (Finset.mem_insert_self t Q') htX.le
              have hupp' : upperQuant (insert t Q') (X i) = upperQuant Q' (X i) := by
                rcases hupp_eq with hupp | ⟨h1, h2⟩
                · exact hupp
                · exact False.elim (htX.ne (h2.trans h1.symm))
              rw [hlow, hupp']
      have haff : ∀ i : Fin d,
          (u - q) * linTerm i l + (q - l) * linTerm i u = (u - l) * linTerm i q := by
        intro i
        dsimp only [linTerm]
        split_ifs <;> ring
      have hsum_aff :
          (u - q) * (∑ i : Fin d, linTerm i l) + (q - l) * (∑ i : Fin d, linTerm i u) =
            (u - l) * (∑ i : Fin d, linTerm i q) := by
        calc
          (u - q) * (∑ i : Fin d, linTerm i l) + (q - l) * (∑ i : Fin d, linTerm i u)
              = ∑ i : Fin d, ((u - q) * linTerm i l + (q - l) * linTerm i u) := by
                simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          _ = ∑ i : Fin d, (u - l) * linTerm i q := Finset.sum_congr rfl fun i _ ↦ haff i
          _ = (u - l) * (∑ i : Fin d, linTerm i q) := by rw [← Finset.mul_sum]
      have hle_min : asqMSE (insert l Q') X ≤ asqMSE Q X ∨
          asqMSE (insert u Q') X ≤ asqMSE Q X := by
        have hl_eq := hmatch l (Finset.mem_insert_self l _)
        have hq_eq : asqMSE Q X = ∑ i : Fin d, linTerm i q := by
          rw [← hQ_eq]
          exact hmatch q (Finset.mem_insert_of_mem (Finset.mem_insert_self q _))
        have hu_eq := hmatch u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self u)))
        rw [hl_eq, hq_eq, hu_eq]
        by_contra hnot
        push Not at hnot
        have h1 : (u - q) * (∑ i : Fin d, linTerm i q) <
            (u - q) * (∑ i : Fin d, linTerm i l) :=
          mul_lt_mul_of_pos_left hnot.1 (sub_pos.mpr hqu)
        have h2 : (q - l) * (∑ i : Fin d, linTerm i q) <
            (q - l) * (∑ i : Fin d, linTerm i u) :=
          mul_lt_mul_of_pos_left hnot.2 (sub_pos.mpr hlq)
        linarith
      rcases hle_min with hml | hmu
      · exact ⟨insert l Q', hcard_ins l, hcov_l, hml, insert_sdiff_card_lt hq hqC rfl hlS⟩
      · exact ⟨insert u Q', hcard_ins u, hcov_u, hmu, insert_sdiff_card_lt hq hqC rfl huS⟩
    · -- `t < q` for all `t ∈ S`: replace `q` by `M = S.max' hS_ne`
      let M := S.max' hS_ne
      have hMS : M ∈ S := Finset.max'_mem S hS_ne
      have hMq : M < q := by
        by_contra hge
        exact hhi ⟨M, hMS, not_lt.mp hge⟩
      have hXleM : ∀ i : Fin d, X i ≤ M := fun i ↦
        Finset.le_max' S (X i) (Finset.mem_union_right _ (mem_coordSet_iff.mpr ⟨i, rfl⟩))
      refine ⟨insert M Q', hcard_ins M, ?_, ?_, insert_sdiff_card_lt hq hqC rfl hMS⟩
      · intro i
        refine ⟨?_, ⟨M, Finset.mem_insert_self M Q', hXleM i⟩⟩
        obtain ⟨a, haQ, haX⟩ := (hQ i).1
        have ha_ne : a ≠ q := by linarith [hXleM i]
        exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha_ne, haQ⟩), haX⟩
      · simp only [asqMSE_def]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases eq_or_lt_of_le (hXleM i) with hXM | hXM
        · have hmem : X i ∈ insert M Q' := hXM ▸ Finset.mem_insert_self M Q'
          simp only [upperQuant_eq_self hmem, sub_self, zero_mul]
          exact mul_nonneg (sub_nonneg.mpr (le_upperQuant (hQ i).2))
            (sub_nonneg.mpr (lowerQuant_le (hQ i).1))
        · have hlow : lowerQuant (insert M Q') (X i) = lowerQuant Q (X i) := by
            apply le_antisymm
            · have hne : ∃ r ∈ insert M Q', r ≤ X i := by
                obtain ⟨a, haQ, haX⟩ := (hQ i).1
                have ha_ne : a ≠ q := by linarith
                exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha_ne, haQ⟩), haX⟩
              have hm := lowerQuant_mem hne
              have hmle := lowerQuant_le hne
              rcases Finset.mem_insert.mp hm with h_eq | hmQ'
              · rw [h_eq] at hmle
                exact False.elim (hXM.not_ge hmle)
              · exact le_lowerQuant (Finset.erase_subset q Q hmQ') hmle
            · have hle := lowerQuant_le (hQ i).1
              have hmem := lowerQuant_mem (hQ i).1
              have hne_q : lowerQuant Q (X i) ≠ q := by linarith
              exact le_lowerQuant
                (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_q, hmem⟩)) hle
          have hupp : upperQuant (insert M Q') (X i) ≤ upperQuant Q (X i) := by
            have hmem := upperQuant_mem (hQ i).2
            have hge := le_upperQuant (hQ i).2
            by_cases hbq : upperQuant Q (X i) = q
            · rw [hbq]
              exact (upperQuant_le (Finset.mem_insert_self M Q') hXM.le).trans hMq.le
            · exact upperQuant_le
                (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbq, hmem⟩)) hge
          rw [hlow]
          exact mul_le_mul_of_nonneg_right (sub_le_sub_right hupp (X i))
            (sub_nonneg.mpr (lowerQuant_le (hQ i).1))
  · -- `q < t` for all `t ∈ S`: replace `q` by `m = S.min' hS_ne`
    let m := S.min' hS_ne
    have hmS : m ∈ S := Finset.min'_mem S hS_ne
    have hqm : q < m := by
      by_contra hle
      exact hlo ⟨m, hmS, not_lt.mp hle⟩
    have hmleX : ∀ i : Fin d, m ≤ X i := fun i ↦
      Finset.min'_le S (X i) (Finset.mem_union_right _ (mem_coordSet_iff.mpr ⟨i, rfl⟩))
    refine ⟨insert m Q', hcard_ins m, ?_, ?_, insert_sdiff_card_lt hq hqC rfl hmS⟩
    · intro i
      refine ⟨⟨m, Finset.mem_insert_self m Q', hmleX i⟩, ?_⟩
      obtain ⟨b, hbQ, hXb⟩ := (hQ i).2
      have hb_ne : b ≠ q := by linarith [hmleX i]
      exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hb_ne, hbQ⟩), hXb⟩
    · simp only [asqMSE_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rcases eq_or_lt_of_le (hmleX i) with hmX | hmX
      · have hmem : X i ∈ insert m Q' := hmX ▸ Finset.mem_insert_self m Q'
        simp only [lowerQuant_eq_self hmem, sub_self, mul_zero]
        exact mul_nonneg (sub_nonneg.mpr (le_upperQuant (hQ i).2))
          (sub_nonneg.mpr (lowerQuant_le (hQ i).1))
      · have hupp : upperQuant (insert m Q') (X i) = upperQuant Q (X i) := by
          apply le_antisymm
          · have hge := le_upperQuant (hQ i).2
            have hmem := upperQuant_mem (hQ i).2
            have hne_q : upperQuant Q (X i) ≠ q := by linarith
            exact upperQuant_le
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_q, hmem⟩)) hge
          · have hne : ∃ r ∈ insert m Q', X i ≤ r := by
              obtain ⟨b, hbQ, hXb⟩ := (hQ i).2
              have hb_ne : b ≠ q := by linarith
              exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hb_ne, hbQ⟩), hXb⟩
            have hm_mem := upperQuant_mem hne
            have hm_ge := le_upperQuant hne
            rcases Finset.mem_insert.mp hm_mem with h_eq | hmQ'
            · rw [h_eq] at hm_ge
              exact False.elim (hmX.not_ge hm_ge)
            · exact upperQuant_le (Finset.erase_subset q Q hmQ') hm_ge
        have hlow : lowerQuant Q (X i) ≤ lowerQuant (insert m Q') (X i) := by
          have hmem := lowerQuant_mem (hQ i).1
          have hle := lowerQuant_le (hQ i).1
          by_cases haq : lowerQuant Q (X i) = q
          · rw [haq]
            exact hqm.le.trans (le_lowerQuant (Finset.mem_insert_self m Q') hmX.le)
          · exact le_lowerQuant
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨haq, hmem⟩)) hle
        rw [hupp]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left hlow (X i))
          (sub_nonneg.mpr (le_upperQuant (hQ i).2))

private lemma exists_subset_covering_aux :
    ∀ (n d : ℕ), 0 < d → ∀ (X : EuclideanSpace ℝ (Fin d)) (Q : Finset ℝ),
      (Q \ coordSet X).card = n → IsCoveringQ Q X →
      ∃ Q_sub ⊆ coordSet X, Q_sub.card ≤ Q.card ∧ IsCoveringQ Q_sub X ∧
        asqMSE Q_sub X ≤ asqMSE Q X := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d hd X Q hn hQ
    by_cases hsub : Q ⊆ coordSet X
    · exact ⟨Q, hsub, le_rfl, hQ, le_rfl⟩
    · obtain ⟨q, hqQ, hqC⟩ := Finset.not_subset.mp hsub
      obtain ⟨Q₁, hcard, hcov, hmse, hlt⟩ := exists_subset_step hd X hQ hqQ hqC
      rw [hn] at hlt
      obtain ⟨Q_sub, h1, h2, h3, h4⟩ := ih (Q₁ \ coordSet X).card hlt d hd X Q₁ rfl hcov
      exact ⟨Q_sub, h1, h2.trans hcard, h3, h4.trans hmse⟩

/-- **Subset Optimality**: for any covering quantization set `Q`, there exists a subset
`Q_sub ⊆ coordSet X` with `Q_sub.card ≤ Q.card`, still covering `X`, and with no larger MSE. -/
theorem exists_subset_covering_le_mse {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {Q : Finset ℝ}
    (hQ : IsCoveringQ Q X) :
    ∃ Q_sub ⊆ coordSet X, Q_sub.card ≤ Q.card ∧ IsCoveringQ Q_sub X ∧
      asqMSE Q_sub X ≤ asqMSE Q X := by
  by_cases hd : 0 < d
  · exact exists_subset_covering_aux _ d hd X Q rfl hQ
  · have hd0 : d = 0 := by omega
    subst hd0
    refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, fun i ↦ Fin.elim0 i, ?_⟩
    simp [asqMSE_def]

/-- Optimal ASQ MSE `opt_{X, s}` over covering quantization sets `Q` with `|Q| ≤ s`. -/
noncomputable def optMSE {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (s : ℕ) : ℝ := by
  classical
  exact sInf ((fun Q ↦ asqMSE Q X) '' {Q : Finset ℝ | Q.card ≤ s ∧ IsCoveringQ Q X})

theorem optMSE_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    optMSE X s = by
      classical
      exact sInf ((fun Q ↦ asqMSE Q X) '' {Q : Finset ℝ | Q.card ≤ s ∧ IsCoveringQ Q X}) := by
  rfl

/-- Every feasible covering quantization set `Q` of cardinality `≤ s` upper-bounds `optMSE X s`. -/
theorem optMSE_le {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} {s : ℕ} {Q : Finset ℝ}
    (hcard : Q.card ≤ s) (hQ : IsCoveringQ Q X) : optMSE X s ≤ asqMSE Q X := by
  classical
  rw [optMSE_def]
  refine csInf_le ⟨0, ?_⟩ ⟨Q, ⟨hcard, hQ⟩, rfl⟩
  rintro y ⟨Q', ⟨_, hQ'⟩, rfl⟩
  exact asqMSE_nonneg hQ'

/-- Attainment of `optMSE X s` by a subset `Q* ⊆ coordSet X` whenever `0 < d` and `2 ≤ s`. -/
theorem exists_optimal_subset {d : ℕ} (hd : 0 < d) (X : EuclideanSpace ℝ (Fin d)) {s : ℕ}
    (hs : 2 ≤ s) :
    ∃ Q_opt ⊆ coordSet X, Q_opt.card ≤ s ∧ IsCoveringQ Q_opt X ∧
      asqMSE Q_opt X = optMSE X s := by
  classical
  let F := (coordSet X).powerset.filter (fun Q ↦ Q.card ≤ s ∧ IsCoveringQ Q X)
  have hC_ne : (coordSet X).Nonempty := ⟨X ⟨0, hd⟩, mem_coordSet_iff.mpr ⟨_, rfl⟩⟩
  let minVal := (coordSet X).min' hC_ne
  let maxVal := (coordSet X).max' hC_ne
  have hQ0_mem : ({minVal, maxVal} : Finset ℝ) ∈ F := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.min'_mem _ hC_ne
      · rw [Finset.mem_singleton.mp hx]; exact Finset.max'_mem _ hC_ne
    · exact (Finset.card_insert_le _ _).trans (by simp; omega)
    · intro i
      have hmem : X i ∈ coordSet X := mem_coordSet_iff.mpr ⟨i, rfl⟩
      exact ⟨⟨minVal, Finset.mem_insert_self _ _, Finset.min'_le _ _ hmem⟩,
        ⟨maxVal, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.le_max' _ _ hmem⟩⟩
  obtain ⟨Q_opt, hQ_mem, hQ_inf⟩ := Finset.exists_mem_eq_inf' ⟨_, hQ0_mem⟩ (fun Q ↦ asqMSE Q X)
  rw [Finset.mem_filter, Finset.mem_powerset] at hQ_mem
  rcases hQ_mem with ⟨hsub, hcard, hcov⟩
  refine ⟨Q_opt, hsub, hcard, hcov, le_antisymm ?_ (optMSE_le hcard hcov)⟩
  rw [optMSE_def]
  refine le_csInf ⟨asqMSE Q_opt X, Q_opt, ⟨hcard, hcov⟩, rfl⟩ ?_
  rintro y ⟨Q, ⟨hQc, hQcov⟩, rfl⟩
  obtain ⟨Q_sub, hsub_C, hsub_card, hsub_cov, hsub_le⟩ := exists_subset_covering_le_mse X hQcov
  have hQsub_mem : Q_sub ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub_C, hsub_card.trans hQc, hsub_cov⟩
  exact (hQ_inf ▸ Finset.inf'_le (fun Q ↦ asqMSE Q X) hQsub_mem).trans hsub_le

end SubsetOptimality

end Papers.arxiv_2402_03158

end
