module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonin Clerc, Michael Quellmalz, Moritz Piening, Philipp Flotho, Gregor Kornhardt, and Gabriele
Steidl, "HOT-POT: Optimal Transport for Sparse Stereo Matching", arXiv:2601.12423 (v2),
https://arxiv.org/abs/2601.12423, published in Journal of Mathematical Imaging and Vision 68(6),
pages 951-976, 2026, https://doi.org/10.1007/s10851-026-01336-3. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.BirkhoffMatching
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Data.Matrix.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Partial.Basic

/-!
# Point Matching via Discrete and Partial Optimal Transport

Section 3.1 (*Point Matching via Optimal Transport*) of Clerc, Quellmalz, Piening, Flotho,
Kornhardt, and Steidl (*HOT-POT: Optimal Transport for Sparse Stereo Matching*,
`arXiv:2601.12423v2`) in `namespace Papers.arxiv_2601_12423`: empirical measures
(`empiricalPointMeasure`), balanced discrete OT (`otCost`, convexity of transport polytopes and
transport cost, `TauCeti.transportCost` equivalence, Birkhoff–von Neumann attainment), and partial
OT (`potCost`, polytope convexity, `TauCeti.partialTransportCost` equivalence, and specialization
to balanced OT at `N = M`, `m = 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_12423

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Empirical Point Measures (`\eqref{eq:measures}`) -/

/-- Empirical probability measure $\mu = \frac{1}{N} \sum_{i=1}^N \delta_{X_i}$ associated with a
finite point configuration `X : Fin N → α` (`\eqref{eq:measures}`). -/
def empiricalPointMeasure {N : ℕ} {α : Type*} [MeasurableSpace α] (X : Fin N → α) : Measure α :=
  (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (X i)

/-- Definitional unfolding of `empiricalPointMeasure`. -/
theorem empiricalPointMeasure_def {N : ℕ} {α : Type*} [MeasurableSpace α] (X : Fin N → α) :
    empiricalPointMeasure X = (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (X i) := by
  unfold empiricalPointMeasure; rfl

/-- `empiricalPointMeasure X` coincides with `MeasureTheory.uniformProbMeasure X`. -/
theorem empiricalPointMeasure_eq_uniformProbMeasure {N : ℕ} {α : Type*} [MeasurableSpace α]
    (X : Fin N → α) : empiricalPointMeasure X = MeasureTheory.uniformProbMeasure X := by
  by_cases hN : N = 0
  · subst hN; simp [empiricalPointMeasure_def, MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_def]
  · rw [empiricalPointMeasure_def, MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_def, Fintype.card_fin, Finset.smul_sum]
    have hpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]

/-- For `N ≠ 0`, `empiricalPointMeasure X` coincides with `TauCeti`'s empirical measure. -/
theorem empiricalPointMeasure_eq_empiricalMeasureOfFintype {N : ℕ} [NeZero N] {α : Type*}
    [MeasurableSpace α] (X : Fin N → α) :
    empiricalPointMeasure X = (TauCeti.Probability.empiricalMeasureOfFintype X : Measure α) := by
  rw [empiricalPointMeasure_def, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    Fintype.card_fin, Finset.smul_sum]

/-- For `N ≠ 0`, `empiricalPointMeasure X` is a probability measure. -/
instance isProbabilityMeasure_empiricalPointMeasure {N : ℕ} [NeZero N] {α : Type*}
    [MeasurableSpace α] (X : Fin N → α) : IsProbabilityMeasure (empiricalPointMeasure X) := by
  rw [empiricalPointMeasure_eq_empiricalMeasureOfFintype]; infer_instance

/-! ### 2. Balanced Discrete Optimal Transport (`\eqref{eq:OT_one_to_one}`) -/

/-- Inner product cost $\langle C, \Pi \rangle = \sum_{i=1}^N \sum_{j=1}^M c(X_i, Y_j) \Pi_{i,j}$
of a real transport matrix $\Pi$ against point clouds `X` and `Y`. -/
def transportCost {N M : ℕ} {α β : Type*} (c : α → β → ℝ)
    (X : Fin N → α) (Y : Fin M → β) (P : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin M, c (X i) (Y j) * P i j

/-- Definitional unfolding of `transportCost`. -/
theorem transportCost_def {N M : ℕ} {α β : Type*} (c : α → β → ℝ)
    (X : Fin N → α) (Y : Fin M → β) (P : Matrix (Fin N) (Fin M) ℝ) :
    transportCost c X Y P = ∑ i : Fin N, ∑ j : Fin M, c (X i) (Y j) * P i j := by
  unfold transportCost; rfl

/-- Feasibility predicate for a balanced discrete transport plan `\eqref{eq:OT_one_to_one}`:
$\Pi \ge 0$, $\Pi \mathbf{1}_M = \frac{1}{N}\mathbf{1}_N$, and
$\Pi^\top \mathbf{1}_N = \frac{1}{M}\mathbf{1}_M$. -/
def IsTransportPlan (N M : ℕ) (P : Matrix (Fin N) (Fin M) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j : Fin M, P i j = (N : ℝ)⁻¹) ∧
    (∀ j, ∑ i : Fin N, P i j = (M : ℝ)⁻¹)

/-- Characterization of `IsTransportPlan` by entrywise nonnegativity and uniform row and column
marginals. -/
theorem isTransportPlan_iff (N M : ℕ) (P : Matrix (Fin N) (Fin M) ℝ) :
    IsTransportPlan N M P ↔ (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j : Fin M, P i j = (N : ℝ)⁻¹) ∧
      (∀ j, ∑ i : Fin N, P i j = (M : ℝ)⁻¹) := Iff.rfl

/-- The independent uniform transport plan $\Pi_{i,j} = \frac{1}{NM}$. -/
def uniformTransportPlan (N M : ℕ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun _ _ ↦ ((N : ℝ) * M)⁻¹

/-- Definitional unfolding of `uniformTransportPlan`. -/
theorem uniformTransportPlan_def (N M : ℕ) :
    uniformTransportPlan N M = Matrix.of fun _ _ ↦ ((N : ℝ) * M)⁻¹ := by
  unfold uniformTransportPlan; rfl

/-- For `N ≠ 0` and `M ≠ 0`, `uniformTransportPlan N M` is a valid balanced transport plan. -/
theorem isTransportPlan_uniformTransportPlan (N M : ℕ) [NeZero N] [NeZero M] :
    IsTransportPlan N M (uniformTransportPlan N M) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  refine ⟨fun _ _ ↦ by dsimp [uniformTransportPlan]; positivity, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · simp only [uniformTransportPlan, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv]
    rw [mul_left_comm (M : ℝ), mul_inv_cancel₀ hM, mul_one]
  · simp only [uniformTransportPlan, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv]
    rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]

/-- Total transported mass of any balanced transport plan is `1` when `N ≠ 0`. -/
theorem IsTransportPlan.sum_eq_one {N M : ℕ} [NeZero N] {P : Matrix (Fin N) (Fin M) ℝ}
    (hP : IsTransportPlan N M P) : ∑ i : Fin N, ∑ j : Fin M, P i j = 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  simp_rw [hP.2.1]
  simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hN]

/-- Equivalence between `IsTransportPlan` and `MeasureTheory.IsDiscreteCoupling` with uniform
weights. -/
theorem isTransportPlan_iff_isDiscreteCoupling (N M : ℕ) (P : Matrix (Fin N) (Fin M) ℝ) :
    IsTransportPlan N M P ↔
      MeasureTheory.IsDiscreteCoupling (fun _ : Fin N ↦ (N : ℝ)⁻¹) (fun _ : Fin M ↦ (M : ℝ)⁻¹)
        (fun i j ↦ P i j) := by
  simp [IsTransportPlan]

/-- Compactness of the balanced transportation polytope in `Fin N → Fin M → ℝ`. -/
theorem isCompact_setOf_isTransportPlan (N M : ℕ) :
    IsCompact {W : Fin N → Fin M → ℝ | IsTransportPlan N M (Matrix.of W)} := by
  rw [show {W : Fin N → Fin M → ℝ | IsTransportPlan N M (Matrix.of W)} =
      {W | MeasureTheory.IsDiscreteCoupling (fun _ : Fin N ↦ (N : ℝ)⁻¹)
        (fun _ : Fin M ↦ (M : ℝ)⁻¹) W} from Set.ext fun W ↦
      isTransportPlan_iff_isDiscreteCoupling N M (Matrix.of W)]
  exact MeasureTheory.isCompact_setOf_isDiscreteCoupling _ _

/-- Convexity of the balanced transportation polytope `{P | IsTransportPlan N M P}`. -/
theorem convex_setOf_isTransportPlan (N M : ℕ) :
    Convex ℝ {P : Matrix (Fin N) (Fin M) ℝ | IsTransportPlan N M P} := by
  refine convex_iff_forall_pos.2 fun P hP Q hQ a b ha hb hab ↦ ?_
  rw [Set.mem_ofPred_eq, isTransportPlan_iff] at hP hQ ⊢
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha.le (hP.1 i j)) (mul_nonneg hb.le (hQ.1 i j))
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP.2.1 i, hQ.2.1 i, ← add_mul, hab, one_mul]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP.2.2 j, hQ.2.2 j, ← add_mul, hab, one_mul]

/-- For any convex set `s` of matrices, `transportCost c X Y` is convex on `s` as a linear
functional of the transport matrix. -/
theorem convexOn_transportCost {N M : ℕ} {α β : Type*} (c : α → β → ℝ)
    (X : Fin N → α) (Y : Fin M → β) {s : Set (Matrix (Fin N) (Fin M) ℝ)} (hs : Convex ℝ s) :
    ConvexOn ℝ s (transportCost c X Y) := by
  let f : Matrix (Fin N) (Fin M) ℝ →ₗ[ℝ] ℝ :=
    { toFun := transportCost c X Y
      map_add' := fun P Q ↦ by
        simp only [transportCost_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r P ↦ by
        simp only [transportCost_def, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
  exact f.convexOn hs

private theorem exists_isMin_transportCost {N M : ℕ} {α β : Type*}
    {Q : Matrix (Fin N) (Fin M) ℝ → Prop}
    (hS : IsCompact {W : Fin N → Fin M → ℝ | Q (Matrix.of W)})
    (hne : ∃ P, Q P) (c : α → β → ℝ) (X : Fin N → α) (Y : Fin M → β) :
    ∃ P₀, Q P₀ ∧ sInf (transportCost c X Y '' {P | Q P}) = transportCost c X Y P₀ ∧
      ∀ P, Q P → sInf (transportCost c X Y '' {P | Q P}) ≤ transportCost c X Y P := by
  obtain ⟨P₁, hP₁⟩ := hne
  have hf : Continuous fun W : Fin N → Fin M → ℝ ↦ transportCost c X Y (Matrix.of W) :=
    continuous_finsetSum Finset.univ fun _ _ ↦ continuous_finsetSum Finset.univ fun _ _ ↦
      continuous_const.mul ((continuous_apply _).comp (continuous_apply _))
  obtain ⟨W₀, hW₀, hmin⟩ := hS.exists_isMinOn ⟨fun i j ↦ P₁ i j, hP₁⟩ hf.continuousOn
  have himg : transportCost c X Y '' {P | Q P} =
      (fun W : Fin N → Fin M → ℝ ↦ transportCost c X Y (Matrix.of W)) '' {W | Q (Matrix.of W)} :=
    Set.ext fun _ ↦ ⟨by rintro ⟨P, hP, rfl⟩; exact ⟨fun i j ↦ P i j, hP, rfl⟩,
      by rintro ⟨W, hW, rfl⟩; exact ⟨Matrix.of W, hW, rfl⟩⟩
  have hle : ∀ W, Q (Matrix.of W) →
      transportCost c X Y (Matrix.of W₀) ≤ transportCost c X Y (Matrix.of W) :=
    fun _ hW ↦ isMinOn_iff.1 hmin _ hW
  have heq : sInf (transportCost c X Y '' {P | Q P}) = transportCost c X Y (Matrix.of W₀) := by
    rw [himg]
    exact le_antisymm (csInf_le ⟨_, by rintro _ ⟨W, hW, rfl⟩; exact hle W hW⟩ ⟨W₀, hW₀, rfl⟩)
      (le_csInf ⟨_, W₀, hW₀, rfl⟩ (by rintro _ ⟨W, hW, rfl⟩; exact hle W hW))
  exact ⟨Matrix.of W₀, hW₀, heq, fun P hP ↦ heq ▸ hle (fun i j ↦ P i j) hP⟩

private theorem exists_min_of_convex_comb {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (C : Fin N → Fin M → ℝ) (Q : ι → Matrix (Fin N) (Fin M) ℝ) (A : Matrix (Fin N) (Fin M) ℝ)
    (w : ι → ℝ) (hw_nonneg : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ, w σ = 1)
    (hA_eq : ∀ i j, A i j = ∑ σ, w σ * Q σ i j) :
    ∃ σ₀ : ι, (∑ i, ∑ j, C i j * Q σ₀ i j) ≤ ∑ i, ∑ j, C i j * A i j := by
  classical
  obtain ⟨σ₀, _, hσ₀min⟩ := Finset.exists_min_image Finset.univ
    (fun σ : ι ↦ ∑ i : Fin N, ∑ j : Fin M, C i j * Q σ i j) Finset.univ_nonempty
  refine ⟨σ₀, ?_⟩
  have hconv : (∑ i : Fin N, ∑ j : Fin M, C i j * A i j) =
      ∑ σ : ι, w σ * (∑ i : Fin N, ∑ j : Fin M, C i j * Q σ i j) := by
    simp_rw [hA_eq, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun (_ : Fin N) _ ↦ Finset.sum_comm), Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hconv]
  calc ∑ i, ∑ j, C i j * Q σ₀ i j
      = ∑ σ, w σ * (∑ i, ∑ j, C i j * Q σ₀ i j) := by rw [← Finset.sum_mul, hw_sum, one_mul]
    _ ≤ ∑ σ, w σ * (∑ i, ∑ j, C i j * Q σ i j) := Finset.sum_le_sum fun σ _ ↦
        mul_le_mul_of_nonneg_left (hσ₀min σ (Finset.mem_univ _)) (hw_nonneg σ)

/-- Discrete optimal transport cost $\mathrm{OT}_c(X, Y)$ (`\eqref{eq:OT_one_to_one}`). -/
def otCost {N M : ℕ} {α β : Type*} (c : α → β → ℝ) (X : Fin N → α) (Y : Fin M → β) : ℝ :=
  sInf (transportCost c X Y '' {P | IsTransportPlan N M P})

/-- Definitional unfolding of `otCost`. -/
theorem otCost_def {N M : ℕ} {α β : Type*} (c : α → β → ℝ) (X : Fin N → α) (Y : Fin M → β) :
    otCost c X Y = sInf (transportCost c X Y '' {P | IsTransportPlan N M P}) := by
  unfold otCost; rfl

/-- Attainment of `otCost`: for `N ≠ 0` and `M ≠ 0`, there exists an optimal balanced transport
plan `P` achieving `otCost c X Y`. -/
theorem exists_isTransportPlan_otCost_eq {N M : ℕ} [NeZero N] [NeZero M] {α β : Type*}
    (c : α → β → ℝ) (X : Fin N → α) (Y : Fin M → β) :
    ∃ P : Matrix (Fin N) (Fin M) ℝ,
      IsTransportPlan N M P ∧ otCost c X Y = transportCost c X Y P :=
  let ⟨P, hP, heq, _⟩ := exists_isMin_transportCost (isCompact_setOf_isTransportPlan N M)
    ⟨uniformTransportPlan N M, isTransportPlan_uniformTransportPlan N M⟩ c X Y
  ⟨P, hP, heq⟩

/-- Any feasible balanced transport plan bounds `otCost c X Y` from above. -/
theorem otCost_le_of_isTransportPlan {N M : ℕ} {α β : Type*}
    (c : α → β → ℝ) (X : Fin N → α) (Y : Fin M → β)
    {P : Matrix (Fin N) (Fin M) ℝ} (hP : IsTransportPlan N M P) :
    otCost c X Y ≤ transportCost c X Y P :=
  (exists_isMin_transportCost (isCompact_setOf_isTransportPlan N M) ⟨P, hP⟩ c X Y).choose_spec.2.2
    P hP

/-- Lower bound on `otCost c X Y` from a uniform lower bound over all balanced transport plans. -/
theorem le_otCost {N M : ℕ} [NeZero N] [NeZero M] {α β : Type*}
    {c : α → β → ℝ} {X : Fin N → α} {Y : Fin M → β} {r : ℝ}
    (hr : ∀ P : Matrix (Fin N) (Fin M) ℝ, IsTransportPlan N M P → r ≤ transportCost c X Y P) :
    r ≤ otCost c X Y :=
  le_csInf ⟨_, uniformTransportPlan N M, isTransportPlan_uniformTransportPlan N M, rfl⟩
    (by rintro _ ⟨P, hP, rfl⟩; exact hr P hP)

/-- Nonnegativity of `otCost c X Y` for nonnegative cost functions. -/
theorem otCost_nonneg {N M : ℕ} [NeZero N] [NeZero M] {α β : Type*}
    {c : α → β → ℝ} (hc : ∀ a b, 0 ≤ c a b) (X : Fin N → α) (Y : Fin M → β) :
    0 ≤ otCost c X Y :=
  le_otCost fun _ hP ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hc (X i) (Y j)) (hP.1 i j)

private theorem lintegral_discreteCouplingMeasure_ofReal_cost {N M : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {c : α → β → ℝ} (hc : ∀ a b, 0 ≤ c a b) (X : Fin N → α) (Y : Fin M → β)
    {W : Fin N → Fin M → ℝ} (hW : ∀ i j, 0 ≤ W i j) :
    ∫⁻ z, ENNReal.ofReal (c z.1 z.2) ∂MeasureTheory.discreteCouplingMeasure X Y W =
      ENNReal.ofReal (∑ i : Fin N, ∑ j : Fin M, c (X i) (Y j) * W i j) := by
  rw [MeasureTheory.lintegral_discreteCouplingMeasure]
  simp_rw [← ENNReal.ofReal_mul (hW _ _), mul_comm (W _ _) (c _ _),
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hc _ _) (hW _ j))]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc _ _) (hW i j)]

/-- Exact identification of `TauCeti.transportCost` on the empirical point measures
`empiricalPointMeasure X` and `empiricalPointMeasure Y` with `ENNReal.ofReal (otCost c X Y)` when
singletons are measurable. -/
theorem transportCost_empiricalPointMeasure_eq_otCost {N M : ℕ} [NeZero N] [NeZero M]
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {c : α → β → ℝ} (hc : ∀ a b, 0 ≤ c a b) (X : Fin N → α) (Y : Fin M → β) :
    TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z.1 z.2))
      (empiricalPointMeasure X) (empiricalPointMeasure Y) = ENNReal.ofReal (otCost c X Y) := by
  rw [empiricalPointMeasure_eq_uniformProbMeasure, empiricalPointMeasure_eq_uniformProbMeasure,
    MeasureTheory.uniformProbMeasure_def, MeasureTheory.uniformProbMeasure_def,
    Fintype.card_fin, Fintype.card_fin]
  have hw : MeasureTheory.IsWeightVec (fun _ : Fin N ↦ (N : ℝ)⁻¹) := by
    have h := MeasureTheory.isWeightVec_uniform (ι := Fin N); rwa [Fintype.card_fin] at h
  have hv : MeasureTheory.IsWeightVec (fun _ : Fin M ↦ (M : ℝ)⁻¹) := by
    have h := MeasureTheory.isWeightVec_uniform (ι := Fin M); rwa [Fintype.card_fin] at h
  refine le_antisymm ?_ (TauCeti.le_transportCost fun π hπ ↦ ?_)
  · obtain ⟨P, hP, hcost⟩ := exists_isTransportPlan_otCost_eq c X Y
    have hcoup := MeasureTheory.isCoupling_discreteCouplingMeasure X Y
      ((isTransportPlan_iff_isDiscreteCoupling N M P).1 hP)
    exact (TauCeti.transportCost_le_lintegral hcoup _).trans_eq
      ((lintegral_discreteCouplingMeasure_ofReal_cost hc X Y hP.1).trans
        (by rw [← transportCost_def, ← hcost]))
  · obtain ⟨W, hW, rfl⟩ :=
      MeasureTheory.exists_isDiscreteCoupling_discreteCouplingMeasure_eq X Y hw hv hπ
    have hP := (isTransportPlan_iff_isDiscreteCoupling N M (Matrix.of W)).2 hW
    refine (ENNReal.ofReal_le_ofReal (otCost_le_of_isTransportPlan c X Y hP)).trans_eq ?_
    rw [transportCost_def]
    exact (lintegral_discreteCouplingMeasure_ofReal_cost hc X Y hW.nonneg).symm

/-- Scaled permutation transport plan $\Pi_\sigma$ with entries
$\frac{1}{N} \delta_{j, \sigma(i)}$. -/
def permTransportPlan {N : ℕ} (σ : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if σ i = j then (N : ℝ)⁻¹ else 0

/-- Definitional unfolding of `permTransportPlan`. -/
theorem permTransportPlan_def {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permTransportPlan σ = Matrix.of fun i j ↦ if σ i = j then (N : ℝ)⁻¹ else 0 := by
  unfold permTransportPlan; rfl

/-- Scaling `permTransportPlan σ` by `N` yields the permutation matrix `σ.permMatrix ℝ`. -/
theorem nsmul_permTransportPlan {N : ℕ} [NeZero N] (σ : Equiv.Perm (Fin N)) :
    (N : ℝ) • permTransportPlan σ = σ.permMatrix ℝ := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, permTransportPlan, Matrix.of_apply,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  split_ifs
  · exact mul_inv_cancel₀ hN
  · simp

/-- `permTransportPlan σ` is a valid balanced transport plan. -/
theorem isTransportPlan_permTransportPlan {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    IsTransportPlan N N (permTransportPlan σ) := by
  refine ⟨fun i j ↦ by dsimp [permTransportPlan]; split_ifs <;> positivity,
    fun i ↦ by simp [permTransportPlan], fun j ↦ ?_⟩
  simp only [permTransportPlan, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm j)
    (fun i _ hi ↦ by simp [show σ i ≠ j from fun h ↦ hi ((Equiv.symm_apply_eq σ).2 h.symm).symm])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

/-- Cost of `permTransportPlan σ` is $\frac{1}{N} \sum_{i=1}^N c(X_i, Y_{\sigma(i)})$. -/
theorem transportCost_permTransportPlan {N : ℕ} {α β : Type*} (c : α → β → ℝ)
    (X : Fin N → α) (Y : Fin N → β) (σ : Equiv.Perm (Fin N)) :
    transportCost c X Y (permTransportPlan σ) = (N : ℝ)⁻¹ * ∑ i : Fin N, c (X i) (Y (σ i)) := by
  rw [transportCost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (σ i) (fun j _ hj ↦ by simp [permTransportPlan, hj.symm])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [permTransportPlan, mul_comm]

/-- **Birkhoff–von Neumann permutation attainment for balanced OT** (Section 3.1, line 834,
with normalization factor $\frac{1}{N}$): for $N \ge 1$ and $X, Y \in \alpha^N$, there exists a
permutation $\sigma \in \mathrm{Perm}(N)$ such that $N \Pi_\sigma$ is a permutation matrix,
$\Pi_\sigma$ attains $\mathrm{OT}_c(X, Y)$, and
$\mathrm{OT}_c(X, Y) = \frac{1}{N} \sum_{i=1}^N c(X_i, Y_{\sigma(i)})$. -/
theorem exists_perm_otCost_eq {N : ℕ} [NeZero N] {α β : Type*} (c : α → β → ℝ)
    (X : Fin N → α) (Y : Fin N → β) :
    ∃ σ : Equiv.Perm (Fin N),
      otCost c X Y = transportCost c X Y (permTransportPlan σ) ∧
      otCost c X Y = (N : ℝ)⁻¹ * ∑ i : Fin N, c (X i) (Y (σ i)) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  obtain ⟨σ₀, _, hσ₀min⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm (Fin N) ↦ transportCost c X Y (permTransportPlan σ)) Finset.univ_nonempty
  have hattain : otCost c X Y = transportCost c X Y (permTransportPlan σ₀) := by
    refine le_antisymm (otCost_le_of_isTransportPlan c X Y (isTransportPlan_permTransportPlan σ₀))
      (le_otCost fun P hP ↦ ?_)
    have hM : ((N : ℝ) • P) ∈ doublyStochastic ℝ (Fin N) :=
      (mem_doublyStochastic_iff_sum).2 ⟨fun i j ↦ mul_nonneg hNpos.le (hP.1 i j),
        fun i ↦ by simp [← Finset.mul_sum, hP.2.1 i, mul_inv_cancel₀ hNpos.ne'],
        fun j ↦ by simp [← Finset.mul_sum, hP.2.2 j, mul_inv_cancel₀ hNpos.ne']⟩
    obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
    have hP_eq : ∀ i j, P i j = ∑ σ : Equiv.Perm (Fin N), w σ * permTransportPlan σ i j := by
      intro i j
      have hij := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ ↦ (N : ℝ)⁻¹ * A i j) hw_eq.symm
      simp only [Matrix.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hNpos.ne',
        Matrix.sum_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
        Option.some.injEq, Finset.mul_sum] at hij
      rw [hij]
      exact Finset.sum_congr rfl fun σ _ ↦ by
        simp only [permTransportPlan, Matrix.of_apply]; split_ifs <;> ring
    obtain ⟨σ₁, hσ₁⟩ := exists_min_of_convex_comb (fun i j ↦ c (X i) (Y j))
      permTransportPlan P w hw_nonneg hw_sum hP_eq
    exact (hσ₀min σ₁ (Finset.mem_univ _)).trans hσ₁
  exact ⟨σ₀, hattain, hattain.trans (transportCost_permTransportPlan c X Y σ₀)⟩

/-! ### 3. Partial Optimal Transport (`\eqref{eq:POT_matching}`) -/

/-- Feasibility predicate for a partial transport plan `\eqref{eq:POT_matching}` with total mass
constraint $m \in [0, 1]$: $\Pi \ge 0$, $\mathbf{1}_N^\top \Pi \mathbf{1}_M = m$,
$\Pi \mathbf{1}_M \le \frac{1}{N} \mathbf{1}_N$, and
$\Pi^\top \mathbf{1}_N \le \frac{1}{M} \mathbf{1}_M$. -/
def IsPartialTransportPlan (N M : ℕ) (m : ℝ) (P : Matrix (Fin N) (Fin M) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∑ i : Fin N, ∑ j : Fin M, P i j = m) ∧
    (∀ i, ∑ j : Fin M, P i j ≤ (N : ℝ)⁻¹) ∧ (∀ j, ∑ i : Fin N, P i j ≤ (M : ℝ)⁻¹)

/-- Characterization of `IsPartialTransportPlan` by entrywise nonnegativity, total mass `m`, and
sub-marginal bounds $\frac{1}{N}$ and $\frac{1}{M}$. -/
theorem isPartialTransportPlan_iff (N M : ℕ) (m : ℝ) (P : Matrix (Fin N) (Fin M) ℝ) :
    IsPartialTransportPlan N M m P ↔ (∀ i j, 0 ≤ P i j) ∧
      (∑ i : Fin N, ∑ j : Fin M, P i j = m) ∧
      (∀ i, ∑ j : Fin M, P i j ≤ (N : ℝ)⁻¹) ∧ (∀ j, ∑ i : Fin N, P i j ≤ (M : ℝ)⁻¹) := Iff.rfl

/-- Scaled uniform matrix $\Pi_{i,j} = \frac{m}{NM}$, feasible for `IsPartialTransportPlan N M m`
whenever $0 \le m \le 1$ and $N, M \ge 1$. -/
def scaledUniformPlan (N M : ℕ) (m : ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun _ _ ↦ m * ((N : ℝ) * M)⁻¹

/-- Definitional unfolding of `scaledUniformPlan`. -/
theorem scaledUniformPlan_def (N M : ℕ) (m : ℝ) :
    scaledUniformPlan N M m = Matrix.of fun _ _ ↦ m * ((N : ℝ) * M)⁻¹ := by
  unfold scaledUniformPlan; rfl

/-- Each row sum of `scaledUniformPlan N M m` equals `m * (N : ℝ)⁻¹` when `M ≠ 0`. -/
theorem scaledUniformPlan_row_sum (N M : ℕ) [NeZero M] (m : ℝ) (i : Fin N) :
    ∑ j : Fin M, scaledUniformPlan N M m i j = m * (N : ℝ)⁻¹ := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  simp only [scaledUniformPlan, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv]
  rw [mul_left_comm (M : ℝ) m, mul_left_comm (M : ℝ) (N : ℝ)⁻¹, mul_inv_cancel₀ hM, mul_one]

/-- Each column sum of `scaledUniformPlan N M m` equals `m * (M : ℝ)⁻¹` when `N ≠ 0`. -/
theorem scaledUniformPlan_col_sum (N M : ℕ) [NeZero N] (m : ℝ) (j : Fin M) :
    ∑ i : Fin N, scaledUniformPlan N M m i j = m * (M : ℝ)⁻¹ := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  simp only [scaledUniformPlan, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv]
  rw [mul_left_comm (N : ℝ) m, ← mul_assoc (N : ℝ), mul_inv_cancel₀ hN, one_mul]

/-- For $0 \le m \le 1$ and $N, M \ge 1$, `scaledUniformPlan N M m` is a feasible partial
transport plan. -/
theorem isPartialTransportPlan_scaledUniformPlan (N M : ℕ) [NeZero N] [NeZero M]
    {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    IsPartialTransportPlan N M m (scaledUniformPlan N M m) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  refine ⟨fun _ _ ↦ by dsimp [scaledUniformPlan]; positivity, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp_rw [scaledUniformPlan_row_sum N M m, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_left_comm, mul_inv_cancel₀ hN, mul_one]
  · rw [scaledUniformPlan_row_sum]; exact mul_le_of_le_one_left (by positivity) hm1
  · rw [scaledUniformPlan_col_sum]; exact mul_le_of_le_one_left (by positivity) hm1

/-- Compactness of the partial transportation polytope `{W | IsPartialTransportPlan N M m (of W)}`.
-/
theorem isCompact_setOf_isPartialTransportPlan (N M : ℕ) (m : ℝ) :
    IsCompact {W : Fin N → Fin M → ℝ | IsPartialTransportPlan N M m (Matrix.of W)} := by
  have hentry : ∀ i j, Continuous fun W : Fin N → Fin M → ℝ ↦ W i j :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hclosed : IsClosed {W : Fin N → Fin M → ℝ | IsPartialTransportPlan N M m (Matrix.of W)} := by
    rw [show {W : Fin N → Fin M → ℝ | IsPartialTransportPlan N M m (Matrix.of W)} =
        (⋂ i, ⋂ j, {W | 0 ≤ W i j}) ∩ ({W | ∑ i, ∑ j, W i j = m} ∩
          ((⋂ i, {W | ∑ j, W i j ≤ (N : ℝ)⁻¹}) ∩ (⋂ j, {W | ∑ i, W i j ≤ (M : ℝ)⁻¹}))) by
      ext; simp [IsPartialTransportPlan]]
    exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le continuous_const (hentry i j)).inter
      ((isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦
          continuous_finsetSum Finset.univ fun j _ ↦ hentry i j) continuous_const).inter
        ((isClosed_iInter fun i ↦ isClosed_le (continuous_finsetSum Finset.univ fun j _ ↦
            hentry i j) continuous_const).inter
          (isClosed_iInter fun j ↦ isClosed_le (continuous_finsetSum Finset.univ fun i _ ↦
            hentry i j) continuous_const)))
  exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_Icc (a := (0 : ℝ)) (b := (N : ℝ)⁻¹)).of_isClosed_subset hclosed
    fun W hW i _ j _ ↦ ⟨hW.1 i j,
      (Finset.single_le_sum (fun j' _ ↦ hW.1 i j') (Finset.mem_univ j)).trans (hW.2.2.1 i)⟩

/-- Convexity of the partial transportation polytope `{P | IsPartialTransportPlan N M m P}`. -/
theorem convex_setOf_isPartialTransportPlan (N M : ℕ) (m : ℝ) :
    Convex ℝ {P : Matrix (Fin N) (Fin M) ℝ | IsPartialTransportPlan N M m P} := by
  refine convex_iff_forall_pos.2 fun P hP Q hQ a b ha hb hab ↦ ?_
  rw [Set.mem_ofPred_eq, isPartialTransportPlan_iff] at hP hQ ⊢
  refine ⟨fun i j ↦ ?_, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha.le (hP.1 i j)) (mul_nonneg hb.le (hQ.1 i j))
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP.2.1, hQ.2.1, ← add_mul, hab, one_mul]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc a * ∑ j : Fin M, P i j + b * ∑ j : Fin M, Q i j
        ≤ a * (N : ℝ)⁻¹ + b * (N : ℝ)⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_left (hP.2.2.1 i) ha.le)
            (mul_le_mul_of_nonneg_left (hQ.2.2.1 i) hb.le)
      _ = (N : ℝ)⁻¹ := by rw [← add_mul, hab, one_mul]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc a * ∑ i : Fin N, P i j + b * ∑ i : Fin N, Q i j
        ≤ a * (M : ℝ)⁻¹ + b * (M : ℝ)⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_left (hP.2.2.2 j) ha.le)
            (mul_le_mul_of_nonneg_left (hQ.2.2.2 j) hb.le)
      _ = (M : ℝ)⁻¹ := by rw [← add_mul, hab, one_mul]

/-- Partial optimal transport cost $\mathrm{POT}_c(X, Y)$ (`\eqref{eq:POT_matching}`) with
transported mass parameter `m`. -/
def potCost {N M : ℕ} {α β : Type*} (c : α → β → ℝ) (m : ℝ)
    (X : Fin N → α) (Y : Fin M → β) : ℝ :=
  sInf (transportCost c X Y '' {P | IsPartialTransportPlan N M m P})

/-- Definitional unfolding of `potCost`. -/
theorem potCost_def {N M : ℕ} {α β : Type*} (c : α → β → ℝ) (m : ℝ)
    (X : Fin N → α) (Y : Fin M → β) :
    potCost c m X Y = sInf (transportCost c X Y '' {P | IsPartialTransportPlan N M m P}) := by
  unfold potCost; rfl

/-- Attainment of `potCost`: for $N, M \ge 1$ and $0 \le m \le 1$, there exists a feasible
partial transport plan attaining `potCost c m X Y`. -/
theorem exists_isPartialTransportPlan_potCost_eq {N M : ℕ} [NeZero N] [NeZero M] {α β : Type*}
    (c : α → β → ℝ) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (X : Fin N → α) (Y : Fin M → β) :
    ∃ P : Matrix (Fin N) (Fin M) ℝ,
      IsPartialTransportPlan N M m P ∧ potCost c m X Y = transportCost c X Y P :=
  let ⟨P, hP, heq, _⟩ := exists_isMin_transportCost (isCompact_setOf_isPartialTransportPlan N M m)
    ⟨scaledUniformPlan N M m, isPartialTransportPlan_scaledUniformPlan N M hm0 hm1⟩ c X Y
  ⟨P, hP, heq⟩

/-- Any feasible partial transport plan bounds `potCost c m X Y` from above. -/
theorem potCost_le_of_isPartialTransportPlan {N M : ℕ} {α β : Type*}
    (c : α → β → ℝ) {m : ℝ} (X : Fin N → α) (Y : Fin M → β)
    {P : Matrix (Fin N) (Fin M) ℝ} (hP : IsPartialTransportPlan N M m P) :
    potCost c m X Y ≤ transportCost c X Y P :=
  (exists_isMin_transportCost (isCompact_setOf_isPartialTransportPlan N M m) ⟨P, hP⟩ c X
    Y).choose_spec.2.2 P hP

/-- Lower bound on `potCost c m X Y` from a uniform lower bound over all partial plans. -/
theorem le_potCost {N M : ℕ} [NeZero N] [NeZero M] {α β : Type*}
    {c : α → β → ℝ} {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) {X : Fin N → α} {Y : Fin M → β} {r : ℝ}
    (hr : ∀ P : Matrix (Fin N) (Fin M) ℝ, IsPartialTransportPlan N M m P →
      r ≤ transportCost c X Y P) : r ≤ potCost c m X Y :=
  le_csInf ⟨_, scaledUniformPlan N M m, isPartialTransportPlan_scaledUniformPlan N M hm0 hm1, rfl⟩
    (by rintro _ ⟨P, hP, rfl⟩; exact hr P hP)

/-- Nonnegativity of `potCost c m X Y` for nonnegative costs. -/
theorem potCost_nonneg {N M : ℕ} [NeZero N] [NeZero M] {α β : Type*}
    {c : α → β → ℝ} (hc : ∀ a b, 0 ≤ c a b) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (X : Fin N → α) (Y : Fin M → β) : 0 ≤ potCost c m X Y :=
  le_potCost hm0 hm1 fun _ hP ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hc (X i) (Y j)) (hP.1 i j)

private theorem discreteCouplingMeasure_partial_marginals {N M : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (X : Fin N → α) (Y : Fin M → β)
    {m : ℝ} {P : Matrix (Fin N) (Fin M) ℝ} (hP : IsPartialTransportPlan N M m P) :
    (MeasureTheory.discreteCouplingMeasure X Y (fun i j ↦ P i j)).fst ≤ empiricalPointMeasure X ∧
    (MeasureTheory.discreteCouplingMeasure X Y (fun i j ↦ P i j)).snd ≤
      empiricalPointMeasure Y := by
  have hcoup := MeasureTheory.isCoupling_discreteCouplingMeasure X Y (hW :=
    (⟨hP.1, fun _ ↦ rfl, fun _ ↦ rfl⟩ : MeasureTheory.IsDiscreteCoupling
      (fun i ↦ ∑ j, P i j) (fun j ↦ ∑ i, P i j) (fun i j ↦ P i j)))
  rw [hcoup.fst_eq, hcoup.snd_eq, empiricalPointMeasure_eq_uniformProbMeasure,
    empiricalPointMeasure_eq_uniformProbMeasure, MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.uniformProbMeasure_def, Fintype.card_fin, Fintype.card_fin]
  refine ⟨Measure.le_iff.2 fun _ hs ↦ ?_, Measure.le_iff.2 fun _ hs ↦ ?_⟩ <;>
  · rw [MeasureTheory.finiteProbMeasure_apply _ _ hs, MeasureTheory.finiteProbMeasure_apply _ _ hs]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (by first | exact hP.2.2.1 k | exact hP.2.2.2 k)) bot_le

private theorem lintegral_dirac_le_apply {Ω : Type*} [MeasurableSpace Ω] (a : Ω) (f : Ω → ℝ≥0∞) :
    ∫⁻ z, f z ∂Measure.dirac a ≤ f a := by
  rw [lintegral_def]
  refine iSup₂_le fun g hg ↦ (le_of_eq ?_).trans (hg a)
  rw [SimpleFunc.lintegral, Finset.sum_eq_single (g a) (fun _ _ hx ↦ by
    rw [Measure.dirac_apply' _ (g.measurableSet_fiber _), Set.indicator_of_notMem, mul_zero]
    simpa using hx.symm) (fun h ↦ (h (g.mem_range_self a)).elim),
    Measure.dirac_apply_of_mem rfl, mul_one]

/-- Upper bound comparing `TauCeti.partialTransportCost` on the empirical point measures
`empiricalPointMeasure X` and `empiricalPointMeasure Y` at source-mass deficit `1 - m` against
`ENNReal.ofReal (potCost c m X Y)`. -/
theorem partialTransportCost_le_potCost {N M : ℕ} [NeZero N] [NeZero M] {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {c : α → β → ℝ}
    (hc : ∀ a b, 0 ≤ c a b) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (X : Fin N → α) (Y : Fin M → β) :
    TauCeti.partialTransportCost (fun z ↦ ENNReal.ofReal (c z.1 z.2))
      (empiricalPointMeasure X) (empiricalPointMeasure Y) (ENNReal.ofReal (1 - m)) ≤
      ENNReal.ofReal (potCost c m X Y) := by
  obtain ⟨P, hP, hcost⟩ := exists_isPartialTransportPlan_potCost_eq c hm0 hm1 X Y
  rw [hcost]
  let π : Measure (α × β) := MeasureTheory.discreteCouplingMeasure X Y (fun i j ↦ P i j)
  obtain ⟨hfst, hsnd⟩ := discreteCouplingMeasure_partial_marginals X Y hP
  have hπ_univ : π Set.univ = ENNReal.ofReal m := by
    dsimp [π]; rw [MeasureTheory.discreteCouplingMeasure_eq_finiteProbMeasure,
      MeasureTheory.finiteProbMeasure_apply _ _ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one, Fintype.sum_prod_type]
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hP.1 _ j)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hP.1 i j), hP.2.1]
  have hmass : empiricalPointMeasure X Set.univ ≤ π Set.univ + ENNReal.ofReal (1 - m) := by
    rw [measure_univ, hπ_univ, ← ENNReal.ofReal_add hm0 (sub_nonneg.2 hm1),
      add_sub_cancel, ENNReal.ofReal_one]
  refine (TauCeti.partialTransportCost_le_lintegral hfst hsnd hmass).trans ?_
  rw [MeasureTheory.discreteCouplingMeasure_def, lintegral_finsetSum_measure]
  refine (Finset.sum_le_sum (g := fun i ↦
    ∑ j : Fin M, ENNReal.ofReal (P i j) * ENNReal.ofReal (c (X i) (Y j)))
    fun i _ ↦ ?_).trans_eq ?_
  · rw [lintegral_finsetSum_measure]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [lintegral_smul_measure, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (lintegral_dirac_le_apply _ _) bot_le
  · rw [transportCost]
    simp_rw [← ENNReal.ofReal_mul (hP.1 _ _), mul_comm (P _ _) (c _ _),
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hc _ _) (hP.1 _ j))]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc _ _) (hP.1 i j)]

private theorem finiteProbMeasure_const_mul {ι γ : Type*} [Fintype ι] [MeasurableSpace γ]
    (z : ι → γ) {t : ℝ} (ht : 0 ≤ t) (u : ι → ℝ) :
    MeasureTheory.finiteProbMeasure z (fun k ↦ t * u k) =
      ENNReal.ofReal t • MeasureTheory.finiteProbMeasure z u := by
  rw [MeasureTheory.finiteProbMeasure_def, MeasureTheory.finiteProbMeasure_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, ENNReal.ofReal_mul ht]

private theorem exists_weight_le_uniform_of_le_uniformProbMeasure
    {N : ℕ} [NeZero N] {γ : Type*} [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (z : Fin N → γ) {μ₀ : Measure γ} (hμ₀ : μ₀ ≤ MeasureTheory.uniformProbMeasure z) :
    ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ (N : ℝ)⁻¹) ∧
      (∑ i, w i = (μ₀ Set.univ).toReal) ∧ MeasureTheory.finiteProbMeasure z w = μ₀ := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have : IsFiniteMeasure μ₀ := isFiniteMeasure_of_le _ hμ₀
  let img : Finset γ := Finset.univ.image z
  let cnt : γ → ℕ := fun a ↦ (Finset.univ.filter (fun i : Fin N ↦ z i = a)).card
  have hcnt_pos : ∀ i : Fin N, (0 : ℝ) < cnt (z i) := fun i ↦
    Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩)
  have hμ₀_eq : μ₀ = ∑ a ∈ img, μ₀ {a} • Measure.dirac a :=
    Measure.ae_mem_finset_iff.1 <| mem_ae_iff.2 <| nonpos_iff_eq_zero.1 <|
      (hμ₀ (img : Set γ)ᶜ).trans_eq <| mem_ae_iff.1 <| by
        rw [MeasureTheory.uniformProbMeasure_def]
        exact MeasureTheory.finiteProbMeasure_ae_mem_image z _
  let w : Fin N → ℝ := fun i ↦ (μ₀ {z i}).toReal / (cnt (z i) : ℝ)
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ div_nonneg ENNReal.toReal_nonneg (hcnt_pos i).le
  have hw_le : ∀ i, w i ≤ (N : ℝ)⁻¹ := fun i ↦ by
    have hunif : MeasureTheory.uniformProbMeasure z {z i} =
        ENNReal.ofReal ((cnt (z i) : ℝ) / (N : ℝ)) := by
      rw [MeasureTheory.uniformProbMeasure_def, Fintype.card_fin,
        MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
      simp only [Set.mem_singleton_iff, Set.indicator_apply, Pi.one_apply, mul_ite, mul_one,
        mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hμ₀ {z i}).trans hunif.le)
    rw [ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) hNpos.le)] at hle
    exact (div_le_iff₀ (hcnt_pos i)).2 (by simpa [div_eq_mul_inv, mul_comm] using hle)
  have hfib_sum : ∀ a ∈ img,
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ z i = a), w i) = (μ₀ {a}).toReal := by
    intro a ha; obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.1 ha
    have hca : (cnt a : ℝ) ≠ 0 := by rw [← hi₀]; exact (hcnt_pos i₀).ne'
    have hterm : (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ z i = a), w i) =
        ∑ _ ∈ Finset.univ.filter (fun i : Fin N ↦ z i = a), (μ₀ {a}).toReal / (cnt a : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ by simp only [w, (Finset.mem_filter.1 hi).2]
    rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hca]
  refine ⟨w, hw_nn, hw_le, ?_, ?_⟩
  · have huniv : μ₀ Set.univ = ∑ a ∈ img, μ₀ {a} := by
      simpa [sum_apply] using congrArg (fun ν : Measure γ ↦ ν Set.univ) hμ₀_eq
    rw [← Finset.sum_fiberwise_of_maps_to (g := z) (t := img) (fun i _ ↦
        Finset.mem_image_of_mem z (Finset.mem_univ i)), Finset.sum_congr rfl hfib_sum, huniv,
      ENNReal.toReal_sum fun a _ ↦ measure_ne_top μ₀ _]
  · rw [MeasureTheory.finiteProbMeasure_eq_sum_dirac z w]
    refine (Finset.sum_congr rfl fun a ha ↦ ?_).trans hμ₀_eq.symm
    rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    simp only [Set.mem_singleton_iff, Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hw_nn _),
      hfib_sum a ha, ENNReal.ofReal_toReal (measure_ne_top μ₀ _)]

private theorem exists_isPartialTransportPlan_of_subcoupling {N M : ℕ} [NeZero N] [NeZero M]
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {c : α → β → ℝ} (hc : ∀ a b, 0 ≤ c a b) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (X : Fin N → α) (Y : Fin M → β) {π : Measure (α × β)}
    (hfst : π.fst ≤ empiricalPointMeasure X) (hsnd : π.snd ≤ empiricalPointMeasure Y)
    (hmass : empiricalPointMeasure X Set.univ ≤ π Set.univ + ENNReal.ofReal (1 - m)) :
    ∃ P : Matrix (Fin N) (Fin M) ℝ, IsPartialTransportPlan N M m P ∧
      ENNReal.ofReal (transportCost c X Y P) ≤ ∫⁻ z, ENNReal.ofReal (c z.1 z.2) ∂π := by
  have hπ_le : π Set.univ ≤ 1 := by
    calc π Set.univ = π.fst Set.univ := (Measure.fst_apply MeasurableSet.univ).symm
      _ ≤ empiricalPointMeasure X Set.univ := hfst Set.univ
      _ = 1 := measure_univ
  have hπ_nt : π Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hπ_le
  let T : ℝ := (π Set.univ).toReal
  have hm_le_T : m ≤ T := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hπ_nt, ENNReal.ofReal_ne_top⟩)
      (by simpa [measure_univ] using hmass)
    rw [ENNReal.toReal_one, ENNReal.toReal_add hπ_nt ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.2 hm1)] at h1
    linarith
  have hTpos : 0 < T := lt_of_lt_of_le hm0 hm_le_T
  rw [empiricalPointMeasure_eq_uniformProbMeasure] at hfst hsnd
  obtain ⟨w₀, hw₀_nn, hw₀_le, hw₀_sum, hw₀_eq⟩ :=
    exists_weight_le_uniform_of_le_uniformProbMeasure X hfst
  obtain ⟨v₀, hv₀_nn, hv₀_le, hv₀_sum, hv₀_eq⟩ :=
    exists_weight_le_uniform_of_le_uniformProbMeasure Y hsnd
  rw [Measure.fst_univ] at hw₀_sum; rw [Measure.snd_univ] at hv₀_sum
  have hw : MeasureTheory.IsWeightVec (fun i ↦ T⁻¹ * w₀ i) :=
    ⟨fun i ↦ mul_nonneg (inv_nonneg.2 hTpos.le) (hw₀_nn i),
      by rw [← Finset.mul_sum, hw₀_sum, inv_mul_cancel₀ hTpos.ne']⟩
  have hv : MeasureTheory.IsWeightVec (fun j ↦ T⁻¹ * v₀ j) :=
    ⟨fun j ↦ mul_nonneg (inv_nonneg.2 hTpos.le) (hv₀_nn j),
      by rw [← Finset.mul_sum, hv₀_sum, inv_mul_cancel₀ hTpos.ne']⟩
  have hπ₁ : TauCeti.IsCoupling ((ENNReal.ofReal T)⁻¹ • π)
      (MeasureTheory.finiteProbMeasure X _) (MeasureTheory.finiteProbMeasure Y _) :=
    ⟨(Measure.map_smul _ measurable_fst.aemeasurable).trans <| by
      change (ENNReal.ofReal T)⁻¹ • π.fst = _; rw [← hw₀_eq,
        finiteProbMeasure_const_mul X (inv_nonneg.2 hTpos.le) w₀, ENNReal.ofReal_inv_of_pos hTpos],
     (Measure.map_smul _ measurable_snd.aemeasurable).trans <| by
      change (ENNReal.ofReal T)⁻¹ • π.snd = _; rw [← hv₀_eq,
        finiteProbMeasure_const_mul Y (inv_nonneg.2 hTpos.le) v₀, ENNReal.ofReal_inv_of_pos hTpos]⟩
  obtain ⟨W, hW, hW_eq⟩ :=
    MeasureTheory.exists_isDiscreteCoupling_discreteCouplingMeasure_eq X Y hw hv hπ₁
  let P : Matrix (Fin N) (Fin M) ℝ := Matrix.of fun i j ↦ m * W i j
  have hmT_le : m * T⁻¹ ≤ 1 := by simpa [div_eq_mul_inv] using (div_le_one hTpos).2 hm_le_T
  refine ⟨P, ⟨fun i j ↦ mul_nonneg hm0.le (hW.nonneg i j),
    by simp only [P, Matrix.of_apply, ← Finset.mul_sum, hW.sum_sum_eq_one hw, mul_one],
    fun i ↦ by
      simp only [P, Matrix.of_apply, ← Finset.mul_sum, hW.sum_snd i, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hw₀_le i) (by positivity)).trans
        (mul_le_of_le_one_left (by positivity) hmT_le),
    fun j ↦ by
      simp only [P, Matrix.of_apply, ← Finset.mul_sum, hW.sum_fst j, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hv₀_le j) (by positivity)).trans
        (mul_le_of_le_one_left (by positivity) hmT_le)⟩, ?_⟩
  have hcost_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin M, c (X i) (Y j) * W i j := Finset.sum_nonneg
    fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc (X i) (Y j)) (hW.nonneg i j)
  rw [show transportCost c X Y P = m * ∑ i : Fin N, ∑ j : Fin M, c (X i) (Y j) * W i j by
    simp only [transportCost, P, Matrix.of_apply, mul_left_comm (c _ _) m, ← Finset.mul_sum]]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hm_le_T hcost_nn)).trans_eq ?_
  rw [ENNReal.ofReal_mul hTpos.le,
    ← lintegral_discreteCouplingMeasure_ofReal_cost hc X Y hW.nonneg, ← smul_eq_mul,
    ← lintegral_smul_measure, hW_eq, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hTpos).ne' ENNReal.ofReal_ne_top, one_smul]

/-- Exact identification of `TauCeti.partialTransportCost` on the empirical point measures
`empiricalPointMeasure X` and `empiricalPointMeasure Y` at deficit `1 - m` with
`ENNReal.ofReal (potCost c m X Y)` when singletons are measurable. -/
theorem partialTransportCost_eq_potCost {N M : ℕ} [NeZero N] [NeZero M] {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {c : α → β → ℝ} (hc : ∀ a b, 0 ≤ c a b) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (X : Fin N → α) (Y : Fin M → β) :
    TauCeti.partialTransportCost (fun z ↦ ENNReal.ofReal (c z.1 z.2))
      (empiricalPointMeasure X) (empiricalPointMeasure Y) (ENNReal.ofReal (1 - m)) =
      ENNReal.ofReal (potCost c m X Y) := by
  refine le_antisymm (partialTransportCost_le_potCost hc hm0 hm1 X Y) ?_
  rcases eq_or_lt_of_le hm0 with rfl | hm_pos
  · have hzero : potCost c 0 X Y = 0 := le_antisymm
      ((potCost_le_of_isPartialTransportPlan c X Y
        (isPartialTransportPlan_scaledUniformPlan N M le_rfl zero_le_one)).trans_eq
        (by simp [transportCost, scaledUniformPlan]))
      (potCost_nonneg hc le_rfl zero_le_one X Y)
    simp [hzero]
  · refine TauCeti.le_partialTransportCost fun π hfst hsnd hmass ↦ ?_
    obtain ⟨P, hP, hcost⟩ :=
      exists_isPartialTransportPlan_of_subcoupling hc hm_pos hm1 X Y hfst hsnd hmass
    exact (ENNReal.ofReal_le_ofReal (potCost_le_of_isPartialTransportPlan c X Y hP)).trans hcost

private theorem eq_of_le_of_sum_eq {ι : Type*} [Fintype ι] {f : ι → ℝ} {c : ℝ}
    (hle : ∀ i, f i ≤ c) (hsum : ∑ i : ι, f i = (Fintype.card ι : ℝ) * c) (i : ι) :
    f i = c := by
  by_contra hne
  have hlt : ∑ i' : ι, f i' < ∑ _ : ι, c :=
    Finset.sum_lt_sum (fun i' _ ↦ hle i') ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne⟩
  simp [Finset.sum_const, nsmul_eq_mul, hsum] at hlt

/-- Specialization of POT to balanced OT when $N = M$ and $m = 1$ (Section 3.1, line 852). -/
theorem isPartialTransportPlan_one_iff_isTransportPlan {N : ℕ} [NeZero N]
    (P : Matrix (Fin N) (Fin N) ℝ) :
    IsPartialTransportPlan N N 1 P ↔ IsTransportPlan N N P := by
  have hcard : (Fintype.card (Fin N) : ℝ) * (N : ℝ)⁻¹ = 1 := by
    rw [Fintype.card_fin, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne N))]
  exact ⟨fun ⟨hnonneg, hmass, hrow, hcol⟩ ↦ ⟨hnonneg,
      eq_of_le_of_sum_eq hrow (hmass.trans hcard.symm),
      eq_of_le_of_sum_eq hcol ((Finset.sum_comm.trans hmass).trans hcard.symm)⟩,
    fun h ↦ ⟨h.1, h.sum_eq_one, fun i ↦ (h.2.1 i).le, fun j ↦ (h.2.2 j).le⟩⟩

/-- When $N = M$ and $m = 1$, $\mathrm{POT}_c(X, Y, 1) = \mathrm{OT}_c(X, Y)$. -/
theorem potCost_one_eq_otCost {N : ℕ} [NeZero N] {α β : Type*} (c : α → β → ℝ)
    (X : Fin N → α) (Y : Fin N → β) :
    potCost c 1 X Y = otCost c X Y := by
  simp only [potCost, otCost, isPartialTransportPlan_one_iff_isTransportPlan]

end Papers.arxiv_2601_12423
