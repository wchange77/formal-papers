module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilin Mo and Bruno Sinopoli, "Towards Finding the Critical Value for Kalman Filtering with
Intermittent Observations", arXiv:1005.2442 (v1), https://arxiv.org/abs/1005.2442v1. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proof translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1005_2442.BatchSpectralBounds

/-!
# Infinite Intermittent Gramian and Uniform Riccati Bounds

Bernoulli sequence law, infinite intermittent observability Gramian, and uniform expected
Riccati equivalence and sandwich in Yilin Mo and Bruno Sinopoli,
*Towards Finding the Critical Value for Kalman Filtering with Intermittent Observations*
(`arXiv:1005.2442v1`, Section V.A). Passing `k → ∞` inside
`\mathbb{E}[(G(\gamma) + A^{-(k+1)H} A^{-(k+1)})^{-1}]` (lines 597–598) is established by proving
almost-sure positive definiteness of `G(\gamma)` from uniform Riccati boundedness via
quadratic-form reciprocity.

## Main declarations (`namespace Papers.arxiv_1005_2442`)

- **Bernoulli sequence law**: `bernoulliSeqMeasure`, `isProbabilityMeasure_bernoulliSeqMeasure`,
  `isIIDSample_eval_bernoulliSeqMeasure`, `revShiftPerm`, `measurePreserving_comp_revShiftPerm`.
- **Infinite intermittent Gramian**: `infiniteGramianTerm`, `infiniteIntermittentGramian`,
  `IsInfiniteGramianInvIntegrable`, `expectedInfiniteGramianInv`,
  `infiniteIntermittentGramian_conj`.
- **Uniform expected Riccati sandwich**:
  `theorem_uniformbound_diagonal`, `theorem_uniformbound`.

## Source correspondence (`journal2009kalman.tex`, Section V.A)

- `\label{theorem:uniformbound}` (307–314, 544–602): `IsInfiniteGramianInvIntegrable`,
  `expectedInfiniteGramianInv`, `theorem_uniformbound_diagonal`, `theorem_uniformbound`.

## Formalization Notes: None.
-/

@[expose] public section

namespace Papers.arxiv_1005_2442

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder ENNReal MatrixOrder Topology

section
open scoped Matrix.Norms.Elementwise

/-- Elementwise-norm `ESeminormedAddCommMonoid` instance on `Matrix`. -/
@[instance_reducible]
scoped instance instMatrixElementwiseESeminormedAddCommMonoid {m n α : Type*} [Fintype m]
    [Fintype n] [SeminormedAddCommGroup α] : ESeminormedAddCommMonoid (Matrix m n α) :=
  @SeminormedAddCommGroup.toESeminormedAddCommMonoid (Matrix m n α) Matrix.seminormedAddCommGroup
end

section Helpers
open scoped Matrix.Norms.Elementwise Papers.arxiv_1005_2442

private lemma matrix_aestronglyMeasurable {Ω n m 𝕜 : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [RCLike 𝕜] {f : Ω → Matrix n m 𝕜} (hf : Measurable f)
    [Finite n] [Finite m] : AEStronglyMeasurable f μ := by
  have := Fintype.ofFinite n; have := Fintype.ofFinite m
  have : SecondCountableTopology (Matrix n m 𝕜) :=
    inferInstanceAs (SecondCountableTopology (n → m → 𝕜))
  have : BorelSpace (Matrix n m 𝕜) := inferInstanceAs (BorelSpace (n → m → 𝕜))
  exact hf.aestronglyMeasurable

private lemma matrix_inv_measurable {Ω n 𝕜 : Type*} [MeasurableSpace Ω] [Fintype n]
    [DecidableEq n] [Field 𝕜] [MeasurableSpace 𝕜] [MeasurableMul₂ 𝕜] [MeasurableAdd₂ 𝕜]
    [MeasurableInv 𝕜] {f : Ω → Matrix n n 𝕜}
    (hf : Measurable f) : Measurable (fun ω ↦ (f ω)⁻¹) := by
  rw [Matrix.measurable_iff]; intro a b
  have hdet : Measurable (fun ω ↦ (f ω).det) := by
    simp_rw [Matrix.det_apply]; refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
    have hm := Finset.measurable_prod Finset.univ fun i _ ↦ Matrix.measurable_iff.mp hf (σ i) i
    simpa [Units.smul_def, smul_eq_mul] using hm.const_mul ((Equiv.Perm.sign σ : ℤ) : 𝕜)
  have hadj : Measurable (fun ω ↦ (f ω).adjugate a b) := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
    have hm : Measurable (fun ω ↦ ∏ i : n, (f ω).updateRow b (Pi.single a 1) (σ i) i) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ by
        by_cases hi : σ i = b
        · subst hi; simp only [Matrix.updateRow_self]; exact measurable_const
        · simp only [Matrix.updateRow_ne hi]; exact Matrix.measurable_iff.mp hf (σ i) i
    simpa [Units.smul_def, smul_eq_mul] using hm.const_mul ((Equiv.Perm.sign σ : ℤ) : 𝕜)
  have hinv_eq : (fun ω ↦ (f ω)⁻¹ a b) = fun ω ↦ ((f ω).det)⁻¹ * (f ω).adjugate a b := by
    ext ω; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hinv_eq]; exact hdet.inv.mul hadj
end Helpers

private lemma diagonal_inv_eq {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]
    {v : n → 𝕜} (hv : ∀ i, v i ≠ 0) : (diagonal v)⁻¹ = diagonal (fun i ↦ (v i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [diagonal_mul_diagonal]; ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hv i)]
  · simp [hij]

private lemma ofReal_nonneg_rclike {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 ≤ r) :
    (0 : 𝕜) ≤ (r : 𝕜) := by
  rw [RCLike.nonneg_iff]; exact ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩
private lemma ofReal_pos_rclike {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 < r) :
    (0 : 𝕜) < (r : 𝕜) := by
  rw [RCLike.pos_iff]; exact ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩
private lemma dotProduct_star_self_eq_sum_norm_sq {α 𝕜 : Type*} [Fintype α] [RCLike 𝕜]
    (x : α → 𝕜) : RCLike.re (star x ⬝ᵥ x) = ∑ a : α, ‖x a‖ ^ 2 := by
  rw [dotProduct, map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-! ### 1. Canonical Bernoulli Sequence Law and Time-Reversal Invariance -/

section InfiniteGramian

/-- Canonical i.i.d. `Bernoulli(p)` sequence measure on `ℕ → Bool`. -/
noncomputable def bernoulliSeqMeasure (p : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p))
lemma bernoulliSeqMeasure_def (p : ℝ) :
    bernoulliSeqMeasure p = Measure.infinitePi (Function.const ℕ (bernoulliBoolMeasure p)) := rfl

theorem isProbabilityMeasure_bernoulliSeqMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliSeqMeasure p) := by
  have : ∀ i : ℕ, IsProbabilityMeasure (Function.const ℕ (bernoulliBoolMeasure p) i) :=
    fun _ ↦ isProbabilityMeasure_bernoulliBoolMeasure hp
  rw [bernoulliSeqMeasure_def]; infer_instance

theorem isIIDSample_eval_bernoulliSeqMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsIIDSample (fun (t : ℕ) (γ : ℕ → Bool) ↦ γ t) (bernoulliBoolMeasure p)
      (bernoulliSeqMeasure p) := by
  have := isProbabilityMeasure_bernoulliBoolMeasure hp
  exact isIIDSample_eval_infinitePi (bernoulliBoolMeasure p)

/-- Involution on `ℕ` swapping `k - i ↔ i + 1` for `i ≤ k` (`0 ↔ k + 1`, `1 ↔ k`, ...) and
fixing `t ≥ k + 2`. -/
def revShiftPerm (k : ℕ) : Equiv.Perm ℕ :=
  let f : ℕ → ℕ := fun t ↦ if t = 0 then k + 1 else if t ≤ k + 1 then k + 1 - t else t
  have hinv : Function.LeftInverse f f := fun t ↦ by
    dsimp only [f]; by_cases h0 : t = 0
    · simp [h0]
    · by_cases h1 : t ≤ k + 1
      · by_cases h2 : t = k + 1
        · simp [h2]
        · simp [h0, h1, show k + 1 - t ≠ 0 by omega, Nat.sub_le (k + 1) t]; omega
      · simp [h0, h1]
  ⟨f, f, hinv, hinv⟩

@[simp] lemma revShiftPerm_sub (k : ℕ) {i : ℕ} (hi : i ≤ k) :
    revShiftPerm k (k - i) = i + 1 := by
  dsimp only [revShiftPerm, Equiv.coe_fn_mk]; by_cases hik : i = k
  · subst hik; simp
  · simp only [show k - i ≠ 0 by omega, ↓reduceIte, show k - i ≤ k + 1 by omega]; omega

theorem measurePreserving_comp_revShiftPerm {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    MeasurePreserving (fun (γ : ℕ → Bool) t ↦ γ (revShiftPerm k t))
      (bernoulliSeqMeasure p) (bernoulliSeqMeasure p) := by
  have hprob : ∀ _ : ℕ, IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    fun _ ↦ isProbabilityMeasure_bernoulliBoolMeasure hp
  let _ := hprob
  have heq : (fun (γ : ℕ → Bool) t ↦ γ (revShiftPerm k t)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (revShiftPerm k).symm) := by
    ext γ t; rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]; simp
  rw [heq, bernoulliSeqMeasure_def]
  exact ⟨(MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (revShiftPerm k).symm).measurable,
    @Measure.infinitePi_map_piCongrLeft ℕ (fun _ ↦ Bool) (fun _ ↦ inferInstance)
      (fun _ ↦ bernoulliBoolMeasure p) hprob ℕ (revShiftPerm k).symm⟩

/-! ### 2. Infinite Intermittent Gramian and Conjugation -/

/-- `i`-th term `A^{-(i+1)H} C^H C A^{-(i+1)}` of the infinite intermittent observability
Gramian (corresponding to index `i + 1 ≥ 1`). -/
noncomputable def infiniteGramianTerm {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (i : ℕ) : Matrix n n 𝕜 :=
  (A⁻¹ ^ (i + 1))ᴴ * Cᴴ * C * A⁻¹ ^ (i + 1)
lemma infiniteGramianTerm_def {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [CommRing 𝕜] [StarRing 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (i : ℕ) :
    infiniteGramianTerm A C i = (A⁻¹ ^ (i + 1))ᴴ * Cᴴ * C * A⁻¹ ^ (i + 1) := rfl

/-- Infinite intermittent observability Gramian
`\sum_{i=1}^{\infty} \gamma_i A^{-iH} C^H C A^{-i}`. -/
noncomputable def infiniteIntermittentGramian {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [CommRing 𝕜] [StarRing 𝕜] [TopologicalSpace 𝕜]
    (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (γ : ℕ → Bool) : Matrix n n 𝕜 :=
  ∑' i : ℕ, if γ (i + 1) then infiniteGramianTerm A C i else 0
lemma infiniteIntermittentGramian_def {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [CommRing 𝕜] [StarRing 𝕜] [TopologicalSpace 𝕜]
    (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (γ : ℕ → Bool) :
    infiniteIntermittentGramian A C γ =
      ∑' i : ℕ, if γ (i + 1) then infiniteGramianTerm A C i else 0 := rfl

private lemma posSemidef_infiniteGramianTerm {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (i : ℕ) :
    (infiniteGramianTerm A C i).PosSemidef := by
  rw [infiniteGramianTerm_def, show (A⁻¹ ^ (i + 1))ᴴ * Cᴴ * C * A⁻¹ ^ (i + 1) =
      (C * A⁻¹ ^ (i + 1))ᴴ * (C * A⁻¹ ^ (i + 1)) by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]]
  exact posSemidef_conjTranspose_mul_self _

theorem summable_infiniteGramianTerm_of_diagonal {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [RCLike 𝕜] {lam : n → 𝕜} (hunst : ∀ i, 1 < ‖lam i‖) (C : Matrix m n 𝕜) :
    Summable (fun k : ℕ ↦ infiniteGramianTerm (diagonal lam) C k) := by
  open scoped Matrix.Norms.Elementwise in
  by_cases hn : Nonempty n
  · let r_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ‖lam i‖)
    have hr_min : 1 < r_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hunst i
    have hmin : ∀ i, r_min ≤ ‖lam i‖ := fun i ↦ Finset.inf'_le (fun i ↦ ‖lam i‖) (Finset.mem_univ i)
    let K : ℝ := ‖Cᴴ * C‖
    have hgeom : Summable (fun k : ℕ ↦ K * (r_min⁻¹ ^ 2) ^ (k + 1)) := by
      refine Summable.mul_left K ?_
      have hlt1 : r_min⁻¹ ^ 2 < 1 := by
        nlinarith [inv_lt_one_of_one_lt₀ hr_min, inv_pos.mpr (by linarith : 0 < r_min)]
      exact (summable_geometric_of_lt_one (by positivity) hlt1).comp_injective Nat.succ_injective
    refine Summable.of_norm_bounded hgeom fun k ↦ ?_
    rw [norm_le_iff (by positivity)]; intro a b
    have hAinv_pow : ((diagonal lam)⁻¹ ^ (k + 1)) = diagonal (fun i ↦ (lam i)⁻¹ ^ (k + 1)) := by
      rw [diagonal_inv_eq (fun i ↦ norm_pos_iff.mp (by linarith [hunst i])), diagonal_pow]; rfl
    have hterm : infiniteGramianTerm (diagonal lam) C k a b =
        star ((lam a)⁻¹ ^ (k + 1)) * (Cᴴ * C) a b * (lam b)⁻¹ ^ (k + 1) := by
      rw [infiniteGramianTerm_def, hAinv_pow, diagonal_conjTranspose,
        Matrix.mul_assoc _ Cᴴ C, Matrix.mul_assoc, diagonal_mul, mul_diagonal]; simp [mul_assoc]
    rw [hterm, norm_mul, norm_mul, norm_star, norm_pow, norm_pow, norm_inv, norm_inv]
    have ha : ‖lam a‖⁻¹ ^ (k + 1) ≤ r_min⁻¹ ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) (hmin a)) _
    have hb : ‖lam b‖⁻¹ ^ (k + 1) ≤ r_min⁻¹ ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) (hmin b)) _
    have hCC : ‖(Cᴴ * C) a b‖ ≤ K := norm_apply_le_norm (Cᴴ * C)
    calc ‖lam a‖⁻¹ ^ (k + 1) * ‖(Cᴴ * C) a b‖ * ‖lam b‖⁻¹ ^ (k + 1)
        ≤ r_min⁻¹ ^ (k + 1) * K * r_min⁻¹ ^ (k + 1) := by gcongr
      _ = K * (r_min⁻¹ ^ 2) ^ (k + 1) := by ring
  · have : IsEmpty n := not_nonempty_iff.mp hn
    simp [Subsingleton.elim (infiniteGramianTerm (diagonal lam) C _) 0]

theorem summable_infiniteIntermittentGramian_of_diagonal {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [RCLike 𝕜] {lam : n → 𝕜} (hunst : ∀ i, 1 < ‖lam i‖) (C : Matrix m n 𝕜)
    (γ : ℕ → Bool) :
    Summable (fun k : ℕ ↦ if γ (k + 1) then infiniteGramianTerm (diagonal lam) C k else 0) := by
  open scoped Matrix.Norms.Elementwise in
  exact (summable_infiniteGramianTerm_of_diagonal hunst C).norm.of_norm_bounded_eventually
    (Eventually.of_forall fun k ↦ by cases γ (k + 1) <;> simp)

theorem posSemidef_infiniteIntermittentGramian_of_diagonal {n m 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [RCLike 𝕜] {lam : n → 𝕜} (hunst : ∀ i, 1 < ‖lam i‖)
    (C : Matrix m n 𝕜) (γ : ℕ → Bool) :
    (infiniteIntermittentGramian (diagonal lam) C γ).PosSemidef := by
  have hs := (summable_infiniteIntermittentGramian_of_diagonal hunst C γ).hasSum
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto hs (Eventually.of_forall fun s ↦
    posSemidef_sum s fun i _ ↦ by
      cases γ (i + 1)
      · simpa using PosSemidef.zero
      · simpa using posSemidef_infiniteGramianTerm (diagonal lam) C i)

theorem measurable_infiniteIntermittentGramian_of_diagonal {n m 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [RCLike 𝕜] {lam : n → 𝕜} (hunst : ∀ i, 1 < ‖lam i‖)
    (C : Matrix m n 𝕜) :
    Measurable (infiniteIntermittentGramian (diagonal lam) C) := by
  rw [Matrix.measurable_iff]; intro a b
  have hlim : Tendsto (fun N (γ : ℕ → Bool) ↦ (∑ i ∈ Finset.range N,
      if γ (i + 1) then infiniteGramianTerm (diagonal lam) C i else 0) a b) atTop
      (𝓝 (fun γ ↦ infiniteIntermittentGramian (diagonal lam) C γ a b)) := by
    rw [tendsto_pi_nhds]; intro γ
    have hsum := (summable_infiniteIntermittentGramian_of_diagonal hunst C γ).hasSum.tendsto_sum_nat
    exact (continuous_apply_apply a b).continuousAt.tendsto.comp hsum
  refine measurable_of_tendsto_metrizable (fun N ↦ ?_) hlim
  simp only [Matrix.sum_apply]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hmeas_b : Measurable (fun γ : ℕ → Bool ↦ γ (i + 1)) := measurable_pi_apply (i + 1)
  have hdiscr : Measurable (fun x : Bool ↦
      (if x = true then infiniteGramianTerm (diagonal lam) C i else 0) a b) :=
    Measurable.of_discrete
  exact hdiscr.comp hmeas_b

theorem infiniteIntermittentGramian_conj {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [RCLike 𝕜] {A T : Matrix n n 𝕜} (hA : IsUnit A) (hT : IsUnit T) (C : Matrix m n 𝕜)
    (hsum : Summable (fun k : ℕ ↦ infiniteGramianTerm A C k)) (γ : ℕ → Bool) :
    infiniteIntermittentGramian (T⁻¹ * A * T) (C * T) γ =
      Tᴴ * infiniteIntermittentGramian A C γ * T := by
  have hTdet := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hAdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hconj_inv : (T⁻¹ * A * T)⁻¹ = T⁻¹ * A⁻¹ * T := by
    refine Matrix.inv_eq_right_inv ?_
    have ha : (T⁻¹ * A * T) * (T⁻¹ * A⁻¹ * T) = T⁻¹ * (A * ((T * T⁻¹) * A⁻¹)) * T := by
      simp only [Matrix.mul_assoc]
    rw [ha, mul_nonsing_inv T hTdet, Matrix.one_mul, mul_nonsing_inv A hAdet, Matrix.mul_one,
      nonsing_inv_mul T hTdet]
  have hconj_pow : ∀ k : ℕ, (T⁻¹ * A * T)⁻¹ ^ k = T⁻¹ * A⁻¹ ^ k * T := fun k ↦ by
    induction k with
    | zero => simp [nonsing_inv_mul T hTdet]
    | succ k ih =>
      rw [pow_succ, ih, hconj_inv]
      have ha : (T⁻¹ * A⁻¹ ^ k * T) * (T⁻¹ * A⁻¹ * T) =
          T⁻¹ * (A⁻¹ ^ k * ((T * T⁻¹) * A⁻¹)) * T := by simp only [Matrix.mul_assoc]
      rw [ha, mul_nonsing_inv T hTdet, Matrix.one_mul, ← pow_succ]
  have hterm : ∀ i : ℕ, infiniteGramianTerm (T⁻¹ * A * T) (C * T) i =
      Tᴴ * infiniteGramianTerm A C i * T := fun i ↦ by
    rw [infiniteGramianTerm_def, infiniteGramianTerm_def, hconj_pow (i + 1), conjTranspose_mul,
      conjTranspose_mul, conjTranspose_mul]
    have hTT_h : (T⁻¹)ᴴ * Tᴴ = 1 := by
      simpa only [conjTranspose_mul, conjTranspose_one] using
        congrArg conjTranspose (mul_nonsing_inv T hTdet)
    have hL : Tᴴ * (A⁻¹ ^ (i + 1))ᴴ * (T⁻¹)ᴴ * (Tᴴ * Cᴴ) =
        Tᴴ * (A⁻¹ ^ (i + 1))ᴴ * Cᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (T⁻¹)ᴴ Tᴴ, hTT_h, Matrix.one_mul]
    have hR : C * T * (T⁻¹ * A⁻¹ ^ (i + 1) * T) = C * A⁻¹ ^ (i + 1) * T := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T T⁻¹, mul_nonsing_inv T hTdet, Matrix.one_mul]
    have hmid : (Tᴴ * (A⁻¹ ^ (i + 1))ᴴ * (T⁻¹)ᴴ * (Tᴴ * Cᴴ)) * (C * T * (T⁻¹ * A⁻¹ ^ (i + 1) * T)) =
        Tᴴ * (A⁻¹ ^ (i + 1))ᴴ * Cᴴ * C * A⁻¹ ^ (i + 1) * T := by
      rw [hL, hR]; simp only [Matrix.mul_assoc]
    simpa only [Matrix.mul_assoc] using hmid
  open scoped Matrix.Norms.Elementwise in
  have hsumγ : Summable (fun i : ℕ ↦ if γ (i + 1) then infiniteGramianTerm A C i else 0) :=
    hsum.norm.of_norm_bounded_eventually (Eventually.of_forall fun i ↦ by cases γ (i + 1) <;> simp)
  let Φ : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
    { toFun := fun M ↦ Tᴴ * M * T
      map_add' := fun _ _ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
      cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }
  rw [infiniteIntermittentGramian_def, infiniteIntermittentGramian_def]
  have hΦ := Φ.map_tsum hsumγ
  change Φ (∑' i : ℕ, if γ (i + 1) then infiniteGramianTerm A C i else 0) =
    ∑' i : ℕ, Φ (if γ (i + 1) then infiniteGramianTerm A C i else 0) at hΦ
  change (∑' i : ℕ, if γ (i + 1) then infiniteGramianTerm (T⁻¹ * A * T) (C * T) i else 0) =
    Φ (∑' i : ℕ, if γ (i + 1) then infiniteGramianTerm A C i else 0)
  rw [hΦ]
  refine tsum_congr fun i ↦ ?_
  cases γ (i + 1) <;> simp [Φ, hterm i]

/-- Integrability predicate for the inverse infinite intermittent Gramian
`\mathbb{E}[(\sum_{i=1}^\infty \gamma_i A^{-iH} C^H C A^{-i})^{-1}]`. -/
def IsInfiniteGramianInvIntegrable {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (p : ℝ) : Prop :=
  open scoped Matrix.Norms.Elementwise Papers.arxiv_1005_2442 in
  (∀ᵐ γ ∂bernoulliSeqMeasure p, (infiniteIntermittentGramian A C γ).PosDef) ∧
    Integrable (fun γ ↦ (infiniteIntermittentGramian A C γ)⁻¹) (bernoulliSeqMeasure p)

/-- Expected inverse infinite intermittent Gramian
`\mathbb{E}[(\sum_{i=1}^\infty \gamma_i A^{-iH} C^H C A^{-i})^{-1}]`. -/
noncomputable def expectedInfiniteGramianInv {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜) (p : ℝ) : Matrix n n 𝕜 :=
  open scoped Matrix.Norms.Elementwise Papers.arxiv_1005_2442 in
  ∫ γ, (infiniteIntermittentGramian A C γ)⁻¹ ∂(bernoulliSeqMeasure p)

/-! ### 3. Uniform Expected Riccati Equivalence and Sandwich -/

private lemma batchTildeTGram_revShiftPerm {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (γ : ℕ → Bool) (k : ℕ) :
    batchTildeTGram A C (fun t ↦ γ (revShiftPerm k t)) k =
      (∑ i ∈ Finset.range (k + 1), if γ (i + 1) then infiniteGramianTerm A C i else 0) +
        (A⁻¹ ^ (k + 1))ᴴ * A⁻¹ ^ (k + 1) := by
  let γ' : ℕ → Bool := fun t ↦ γ (revShiftPerm k t)
  rw [batchTildeTGram_def]; ext a b; rw [Matrix.mul_apply]
  have hsub : (∑ r : ActiveBatchRow m n γ' k,
      (batchTildeT A C γ' k)ᴴ a r * batchTildeT A C γ' k r b) =
      ∑ r : (Fin (k + 1) × m) ⊕ n, if batchActivePred (m := m) (n := n) γ' k r = true then
        star (batchT A C k r a) * batchT A C k r b else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun r _ ↦ r.1) (fun r _ ↦ by simp [r.2])
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun r hr ↦
        ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
      (fun r _ ↦ by simp [batchTildeT_apply])
  have hsum_all : (∑ r : (Fin (k + 1) × m) ⊕ n, if batchActivePred γ' k r = true then
        star (batchT A C k r a) * batchT A C k r b else 0) =
      (∑ i : Fin (k + 1), if γ' (k - i.1) = true then
        ∑ c : m, star (batchT A C k (Sum.inl (i, c)) a) * batchT A C k (Sum.inl (i, c)) b
        else 0) + ∑ c : n, star (batchT A C k (Sum.inr c) a) * batchT A C k (Sum.inr c) b := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : γ' (k - i.1) = true <;> simp [batchActivePred_inl, hi]
  have h1 : (∑ i : Fin (k + 1), if γ' (k - i.1) = true then
      ∑ c : m, star (batchT A C k (Sum.inl (i, c)) a) * batchT A C k (Sum.inl (i, c)) b else 0) =
      (∑ i ∈ Finset.range (k + 1),
        if γ (i + 1) then infiniteGramianTerm A C i else 0) a b := by
    rw [Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range (fun i ↦
      (if γ (i + 1) = true then infiniteGramianTerm A C i else 0) a b)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hγ' : γ' (k - i.1) = γ (i.1 + 1) := by
      dsimp only [γ']; rw [revShiftPerm_sub k (Nat.le_of_lt_succ i.2)]
    rw [hγ']
    by_cases hgi : γ (i.1 + 1) = true
    · simp only [hgi, ↓reduceIte, infiniteGramianTerm_def]
      calc ∑ c : m, star ((C * A⁻¹ ^ (i.1 + 1)) c a) * (C * A⁻¹ ^ (i.1 + 1)) c b
          = ((C * A⁻¹ ^ (i.1 + 1))ᴴ * (C * A⁻¹ ^ (i.1 + 1))) a b := rfl
        _ = ((A⁻¹ ^ (i.1 + 1))ᴴ * Cᴴ * C * A⁻¹ ^ (i.1 + 1)) a b := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    · simp [hgi]
  have h2 : (∑ c : n, star (batchT A C k (Sum.inr c) a) * batchT A C k (Sum.inr c) b) =
      ((A⁻¹ ^ (k + 1))ᴴ * A⁻¹ ^ (k + 1)) a b := by simp only [batchT_inr]; rfl
  rw [hsub, hsum_all, h1, h2, Matrix.add_apply]

private lemma matrix_inv_quad_reciprocity {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {W : Matrix n n 𝕜} (hW : W.PosDef) (v : n → 𝕜) :
    (RCLike.re (star v ⬝ᵥ v)) ^ 2 ≤
      RCLike.re (star v ⬝ᵥ (W *ᵥ v)) * RCLike.re (star v ⬝ᵥ (W⁻¹ *ᵥ v)) := by
  classical
  let U := (hW.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let ev := hW.isHermitian.eigenvalues
  have hspec := hW.isHermitian.spectral_theorem
  have hU_mem := hW.isHermitian.eigenvectorUnitary.prop
  have hUU : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU_mem).1
  have hUU' : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU_mem).2
  let w : n → 𝕜 := Uᴴ *ᵥ v
  have hsw : star v ᵥ* U = star w := by
    dsimp only [w]; rw [star_mulVec, conjTranspose_conjTranspose]
  have hv_norm : RCLike.re (star v ⬝ᵥ v) = ∑ i : n, ‖w i‖ ^ 2 := by
    rw [← dotProduct_star_self_eq_sum_norm_sq w, show star w ⬝ᵥ w = star v ⬝ᵥ v from by
      rw [← hsw, ← dotProduct_mulVec, mulVec_mulVec, hUU', one_mulVec]]
  have hdiag_quad : ∀ d : n → ℝ, RCLike.re (star w ⬝ᵥ (diagonal (RCLike.ofReal ∘ d) *ᵥ w)) =
      ∑ i : n, d i * ‖w i‖ ^ 2 := fun d ↦ by
    rw [dotProduct, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulVec_diagonal, Function.comp_apply, Pi.star_apply,
      show star (w i) * ((d i : 𝕜) * w i) = (d i : 𝕜) * (star (w i) * w i) by ring,
      RCLike.re_ofReal_mul, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hwW : RCLike.re (star v ⬝ᵥ (W *ᵥ v)) = ∑ i : n, ev i * ‖w i‖ ^ 2 := by
    have heq : star v ⬝ᵥ (W *ᵥ v) = star w ⬝ᵥ (diagonal (RCLike.ofReal ∘ ev) *ᵥ w) := by
      conv_lhs => rw [hspec]
      change star v ⬝ᵥ ((U * diagonal (RCLike.ofReal ∘ ev) * star U) *ᵥ v) = _
      rw [star_eq_conjTranspose, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec, hsw]
    rw [heq, hdiag_quad ev]
  have hWinv_spec : W⁻¹ = U * diagonal (RCLike.ofReal ∘ fun i ↦ (ev i)⁻¹) * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_; conv_lhs => rw [hspec]
    change (U * diagonal (RCLike.ofReal ∘ ev) * star U) *
      (U * diagonal (RCLike.ofReal ∘ fun i ↦ (ev i)⁻¹) * Uᴴ) = 1
    rw [star_eq_conjTranspose]
    calc (U * diagonal (RCLike.ofReal ∘ ev) * Uᴴ) *
          (U * diagonal (RCLike.ofReal ∘ fun i ↦ (ev i)⁻¹) * Uᴴ)
        = U * (diagonal (RCLike.ofReal ∘ ev) * ((Uᴴ * U) *
            diagonal (RCLike.ofReal ∘ fun i ↦ (ev i)⁻¹))) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal (RCLike.ofReal ∘ ev) * diagonal (RCLike.ofReal ∘ fun i ↦ (ev i)⁻¹)) *
            Uᴴ := by rw [hUU, Matrix.one_mul]
      _ = U * 1 * Uᴴ := by
          congr 2; ext i j; rw [diagonal_mul_diagonal]
          by_cases hij : i = j
          · subst hij; simp only [Matrix.one_apply_eq, diagonal_apply_eq, Function.comp_apply]
            rw [← RCLike.ofReal_mul, mul_inv_cancel₀ (hW.eigenvalues_pos i).ne', RCLike.ofReal_one]
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hUU']
  have hwWinv : RCLike.re (star v ⬝ᵥ (W⁻¹ *ᵥ v)) = ∑ i : n, (ev i)⁻¹ * ‖w i‖ ^ 2 := by
    have heq : star v ⬝ᵥ (W⁻¹ *ᵥ v) =
        star w ⬝ᵥ (diagonal (RCLike.ofReal ∘ fun i ↦ (ev i)⁻¹) *ᵥ w) := by
      conv_lhs => rw [hWinv_spec]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hsw]
    rw [heq, hdiag_quad (fun i ↦ (ev i)⁻¹)]
  rw [hv_norm, hwW, hwWinv]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
    (fun i ↦ Real.sqrt (ev i) * ‖w i‖) (fun i ↦ Real.sqrt (ev i)⁻¹ * ‖w i‖)
  have h1 : ∑ i : n, (Real.sqrt (ev i) * ‖w i‖) * (Real.sqrt (ev i)⁻¹ * ‖w i‖) =
      ∑ i : n, ‖w i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
    have hp := hW.eigenvalues_pos i
    rw [show (Real.sqrt (ev i) * ‖w i‖) * (Real.sqrt (ev i)⁻¹ * ‖w i‖) =
        (Real.sqrt (ev i) * Real.sqrt (ev i)⁻¹) * ‖w i‖ ^ 2 by ring,
      ← Real.sqrt_mul hp.le, mul_inv_cancel₀ hp.ne', Real.sqrt_one, one_mul]
  have h2 : ∑ i : n, (Real.sqrt (ev i) * ‖w i‖) ^ 2 = ∑ i : n, ev i * ‖w i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hW.eigenvalues_pos i).le]
  have h3 : ∑ i : n, (Real.sqrt (ev i)⁻¹ * ‖w i‖) ^ 2 = ∑ i : n, (ev i)⁻¹ * ‖w i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_pow, Real.sq_sqrt (inv_pos.mpr (hW.eigenvalues_pos i)).le]
  rwa [h1, h2, h3] at hCS

private lemma expectedIntermittentRiccati_eq_integral_revShift {n m 𝕜 : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] (A : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (Q P₀ : Matrix n n 𝕜) (R : Matrix m m 𝕜) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    expectedIntermittentRiccati A C Q P₀ R p (k + 1) =
      open scoped Matrix.Norms.Elementwise in
      ∫ γ, intermittentRiccati A C Q P₀ R (fun t ↦ γ (revShiftPerm k t)) (k + 1)
        ∂(bernoulliSeqMeasure p) := by
  classical
  open scoped Matrix.Norms.Elementwise Papers.arxiv_1005_2442 in
  have hprob : IsProbabilityMeasure (bernoulliSeqMeasure p) :=
    isProbabilityMeasure_bernoulliSeqMeasure hp
  have hiid := isIIDSample_eval_bernoulliSeqMeasure hp
  have hmeas_b : Measurable (fun γ : ℕ → Bool ↦ intermittentRiccati A C Q P₀ R γ (k + 1)) := by
    let Φ : (ℕ → Bool) → Fin (k + 1) → Bool := fun γ t ↦ γ t.1
    have hΦ : Measurable Φ := Measurable.of_eval fun t ↦ measurable_pi_apply t.1
    have hcomp : (fun γ ↦ intermittentRiccati A C Q P₀ R γ (k + 1)) =
        (fun σ : Fin (k + 1) → Bool ↦ intermittentRiccati A C Q P₀ R
          (fun t ↦ if h : t < k + 1 then σ ⟨t, h⟩ else false) (k + 1)) ∘ Φ := by
      ext γ; exact congrFun (congrFun (intermittentRiccati_congr A C Q P₀ R fun t ht ↦ by
        simp [Φ, ht]) _) _
    rw [hcomp]
    exact Measurable.comp (.of_discrete) hΦ
  have hint_eq : expectedIntermittentRiccati A C Q P₀ R p (k + 1) =
      ∫ γ, intermittentRiccati A C Q P₀ R γ (k + 1) ∂(bernoulliSeqMeasure p) := by
    have hmeas_int : Integrable (fun γ : ℕ → Bool ↦
        intermittentRiccati A C Q P₀ R γ (k + 1)) (bernoulliSeqMeasure p) := by
      let Φ : (ℕ → Bool) → Fin (k + 1) → Bool := fun γ t ↦ γ t.1
      let f_fin : (Fin (k + 1) → Bool) → Matrix n n 𝕜 := fun σ ↦
        intermittentRiccati A C Q P₀ R (fun t ↦ if h : t < k + 1 then σ ⟨t, h⟩ else false) (k + 1)
      have hf_ne : (Finset.univ : Finset (Fin (k + 1) → Bool)).Nonempty :=
        ⟨fun _ ↦ false, Finset.mem_univ _⟩
      refine Integrable.of_bound (matrix_aestronglyMeasurable hmeas_b)
        (Finset.univ.sup' hf_ne (fun σ ↦ ‖f_fin σ‖)) (Eventually.of_forall fun γ ↦ ?_)
      have heq : intermittentRiccati A C Q P₀ R γ (k + 1) = f_fin (Φ γ) :=
        intermittentRiccati_congr A C Q P₀ R fun t ht ↦ by simp [Φ, ht]
      rw [heq]; exact Finset.le_sup' (fun σ ↦ ‖f_fin σ‖) (Finset.mem_univ (Φ γ))
    ext a b
    have hcoord : (∫ γ, intermittentRiccati A C Q P₀ R γ (k + 1) ∂(bernoulliSeqMeasure p)) a b =
        ∫ γ, intermittentRiccati A C Q P₀ R γ (k + 1) a b ∂(bernoulliSeqMeasure p) := by
      let ev_ab : Matrix n n 𝕜 →L[ℝ] 𝕜 :=
        { toFun := fun M ↦ M a b
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          cont := continuous_apply_apply a b }
      exact (ev_ab.integral_comp_comm hmeas_int).symm
    rw [hcoord, integral_intermittentRiccati_eq_expected hp hiid A C Q P₀ R (k + 1) a b]
  rw [hint_eq]
  let e : (ℕ → Bool) ≃ᵐ (ℕ → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (revShiftPerm k).symm
  have he : ⇑e = fun (γ : ℕ → Bool) t ↦ γ (revShiftPerm k t) := by
    ext γ t; rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]; simp
  have hmp : MeasurePreserving e (bernoulliSeqMeasure p) (bernoulliSeqMeasure p) := by
    simpa only [he] using measurePreserving_comp_revShiftPerm hp k
  simpa only [he] using (hmp.integral_comp' (fun γ ↦ intermittentRiccati A C Q P₀ R γ (k + 1))).symm

private lemma entry_norm_le_re_trace_of_posSemidef {n 𝕜 : Type*} [Fintype n]
    [RCLike 𝕜] {M : Matrix n n 𝕜} (hM : M.PosSemidef) (a b : n) :
    ‖M a b‖ ≤ RCLike.re M.trace := by
  classical
  have hdiag_le : ∀ i : n, RCLike.re (M i i) ≤ RCLike.re M.trace := fun i ↦ by
    have h :=
      (le_iff.mp (posSemidef_le_re_trace_smul_one hM)).dotProduct_mulVec_nonneg (Pi.single i 1)
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      RCLike.nonneg_iff, map_sub, smul_eq_mul, RCLike.re_ofReal_mul, sub_nonneg] at h
    have h1 : star (Pi.single i (1 : 𝕜)) ⬝ᵥ (M *ᵥ Pi.single i 1) = M i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have h2 : star (Pi.single i (1 : 𝕜)) ⬝ᵥ Pi.single i (1 : 𝕜) = 1 := by
      simp [dotProduct, Pi.single_apply]
    simpa [h1, h2] using h.1
  by_cases hab : a = b
  · subst hab
    have hda := hM.diag_nonneg (i := a); rw [RCLike.nonneg_iff] at hda
    have him : M a a = (RCLike.re (M a a) : 𝕜) := RCLike.ext (by simp) (by simp [hda.2])
    rw [him, RCLike.norm_ofReal, abs_of_nonneg hda.1]; exact hdiag_le a
  · have hda := hM.diag_nonneg (i := a); rw [RCLike.nonneg_iff] at hda
    have hdb := hM.diag_nonneg (i := b); rw [RCLike.nonneg_iff] at hdb
    have h22 : ‖M a b‖ ^ 2 ≤ RCLike.re (M a a) * RCLike.re (M b b) := by
      by_cases hz : M a b = 0
      · simp [hz, mul_nonneg hda.1 hdb.1]
      · let u : 𝕜 := -(star (M a b) / (‖M a b‖ : 𝕜))
        have hu_star : star u = -(M a b / (‖M a b‖ : 𝕜)) := by
          simp [u, RCLike.star_def, RCLike.conj_ofReal]
        have hconj_mab : M a b * star (M a b) = ((‖M a b‖ ^ 2 : ℝ) : 𝕜) := by
          rw [mul_comm, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
        have hu_mul : M a b * u = -(‖M a b‖ : 𝕜) := by
          calc M a b * u = -(M a b * star (M a b) / (‖M a b‖ : 𝕜)) := by
                dsimp only [u]; rw [mul_neg, mul_div_assoc']
            _ = -(((‖M a b‖ ^ 2 : ℝ) : 𝕜) / (‖M a b‖ : 𝕜)) := by rw [hconj_mab]
            _ = -(‖M a b‖ : 𝕜) := by
                rw [RCLike.ofReal_pow, sq,
                  mul_div_cancel_right₀ _ (by simp [norm_ne_zero_iff.mpr hz])]
        have hu_norm : star u * u = 1 := by
          rw [hu_star, neg_mul_neg, div_mul_div_comm, mul_comm (M a b), mul_comm (star (M a b)),
            hconj_mab, RCLike.ofReal_pow, ← sq]
          exact div_self (pow_ne_zero 2 (by simp [norm_ne_zero_iff.mpr hz]))
        have hba : M b a = star (M a b) := by
          simpa [conjTranspose_apply] using (congrFun (congrFun hM.isHermitian.eq b) a).symm
        have hsum_nonneg : ∀ t : ℝ,
            0 ≤ RCLike.re (M a a) * t ^ 2 - 2 * ‖M a b‖ * t + RCLike.re (M b b) := fun t ↦ by
          let v : n → 𝕜 := (t : 𝕜) • Pi.single a 1 + u • Pi.single b 1
          have hsd : ∀ i j : n, star (Pi.single i (1 : 𝕜)) ⬝ᵥ (M *ᵥ Pi.single j 1) = M i j :=
            fun i j ↦ by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
          have hstar_v : star v = (t : 𝕜) • star (Pi.single a (1 : 𝕜)) +
              star u • star (Pi.single b (1 : 𝕜)) := by
            ext i; simp only [v, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              star_add, star_mul', RCLike.star_def, RCLike.conj_ofReal]
          have hv_eq : star v ⬝ᵥ (M *ᵥ v) =
              (t : 𝕜) ^ 2 * M a a + 2 * (t : 𝕜) * (-(‖M a b‖ : 𝕜)) + M b b := by
            have hstar_ba : star u * ((t : 𝕜) * M b a) = (t : 𝕜) * (-(‖M a b‖ : 𝕜)) := by
              rw [hba]; calc star u * ((t : 𝕜) * star (M a b))
                  = (t : 𝕜) * (star (M a b) * star u) := by ring
                _ = (t : 𝕜) * star (M a b * u) := by rw [star_mul']
                _ = (t : 𝕜) * (-(‖M a b‖ : 𝕜)) := by
                      rw [hu_mul, star_neg, RCLike.star_def, RCLike.conj_ofReal]
            rw [show star v ⬝ᵥ (M *ᵥ v) = (t : 𝕜) ^ 2 * M a a + (t : 𝕜) * (M a b * u) +
                star u * ((t : 𝕜) * M b a) + (star u * u) * M b b by
              rw [hstar_v]; dsimp only [v]
              simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
                smul_dotProduct, dotProduct_smul, hsd, smul_eq_mul]; ring]
            rw [hu_mul, hstar_ba, hu_norm, one_mul]; ring
          have hv := hM.re_dotProduct_nonneg v
          rw [hv_eq, map_add, map_add] at hv
          have hre1 : RCLike.re ((t : 𝕜) ^ 2 * M a a) = RCLike.re (M a a) * t ^ 2 := by
            rw [← RCLike.ofReal_pow, RCLike.re_ofReal_mul, mul_comm]
          have hre2 : RCLike.re (2 * (t : 𝕜) * (-(‖M a b‖ : 𝕜))) = -(2 * ‖M a b‖ * t) := by
            rw [show 2 * (t : 𝕜) * (-(‖M a b‖ : 𝕜)) = ((-(2 * ‖M a b‖ * t) : ℝ) : 𝕜) by
              push_cast; ring, RCLike.ofReal_re]
          linarith
        by_cases ha0 : RCLike.re (M a a) = 0
        · by_contra! hgt
          have hpos : 0 < ‖M a b‖ := by
            by_contra! hle0
            have h0 : ‖M a b‖ = 0 := le_antisymm hle0 (norm_nonneg _)
            rw [h0] at hgt; linarith [mul_nonneg hda.1 hdb.1]
          have h2 := hsum_nonneg ((RCLike.re (M b b) + 1) / (2 * ‖M a b‖))
          rw [ha0, zero_mul, zero_sub] at h2
          have hcancel : 2 * ‖M a b‖ * ((RCLike.re (M b b) + 1) / (2 * ‖M a b‖)) =
              RCLike.re (M b b) + 1 := mul_div_cancel₀ _ (by positivity)
          linarith
        · have ha_pos : 0 < RCLike.re (M a a) := lt_of_le_of_ne hda.1 (Ne.symm ha0)
          have h1 := hsum_nonneg (‖M a b‖ / RCLike.re (M a a))
          have hiden : RCLike.re (M a a) * (‖M a b‖ / RCLike.re (M a a)) ^ 2 -
              2 * ‖M a b‖ * (‖M a b‖ / RCLike.re (M a a)) + RCLike.re (M b b) =
              (RCLike.re (M a a) * RCLike.re (M b b) - ‖M a b‖ ^ 2) / RCLike.re (M a a) := by
            field_simp; ring
          rw [hiden, div_nonneg_iff] at h1
          rcases h1 with ⟨hnum, _⟩ | ⟨_, hneg⟩ <;> linarith
    have htr_le := mul_le_mul (hdiag_le a) (hdiag_le b) hdb.1 (hda.1.trans (hdiag_le a))
    have htr_nonneg : 0 ≤ RCLike.re M.trace := hda.1.trans (hdiag_le a)
    nlinarith [norm_nonneg (M a b)]

private lemma tendsto_diagonal_inv_pow_conj_mul_self {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {lam : n → 𝕜} (hunst : ∀ i, 1 < ‖lam i‖) :
    Tendsto (fun k : ℕ ↦ ((diagonal lam)⁻¹ ^ (k + 1))ᴴ * (diagonal lam)⁻¹ ^ (k + 1))
      atTop (𝓝 0) := by
  have heq : (fun k : ℕ ↦ ((diagonal lam)⁻¹ ^ (k + 1))ᴴ * (diagonal lam)⁻¹ ^ (k + 1)) =
      fun k : ℕ ↦ diagonal (fun i ↦ ((‖lam i‖⁻¹ ^ 2 : ℝ) : 𝕜) ^ (k + 1)) := by
    ext k a b
    have hAinv_pow : ((diagonal lam)⁻¹ ^ (k + 1)) =
        diagonal (fun i ↦ (lam i)⁻¹ ^ (k + 1)) := by
      rw [diagonal_inv_eq (fun i ↦ norm_pos_iff.mp (by linarith [hunst i])), diagonal_pow]; rfl
    rw [hAinv_pow, diagonal_conjTranspose, diagonal_mul_diagonal]
    by_cases hab : a = b
    · subst hab
      simp only [diagonal_apply_eq, Pi.star_apply, RCLike.star_def]
      rw [RCLike.conj_mul, RCLike.ofReal_pow, norm_pow, norm_inv]
      push_cast; ring
    · simp [hab]
  rw [heq]
  have hzero : (0 : Matrix n n 𝕜) = diagonal (fun _ ↦ (0 : 𝕜)) := by ext i j; simp
  rw [hzero]
  have hdiag_cont : Continuous (diagonal : (n → 𝕜) → Matrix n n 𝕜) :=
    continuous_matrix fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simpa [diagonal] using continuous_apply i
      · simpa [diagonal, hij] using continuous_const
  refine hdiag_cont.continuousAt.tendsto.comp ?_
  rw [tendsto_pi_nhds]; intro a
  have hlt1 : ‖lam a‖⁻¹ ^ 2 < 1 := by
    have h1 : ‖lam a‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hunst a)
    have h0 : 0 < ‖lam a‖⁻¹ := inv_pos.mpr (by linarith [hunst a])
    nlinarith
  have hnorm : Tendsto (fun k : ℕ ↦ ((‖lam a‖⁻¹ ^ 2 : ℝ) ^ (k + 1) : ℝ)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).comp (tendsto_add_atTop_nat 1)
  have hnorm_k : Tendsto (fun k : ℕ ↦ ((‖lam a‖⁻¹ ^ 2 : ℝ) : 𝕜) ^ (k + 1)) atTop (𝓝 (0 : 𝕜)) := by
    have h := (RCLike.continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp hnorm
    have heq' : (RCLike.ofReal ∘ fun k : ℕ ↦ (‖lam a‖⁻¹ ^ 2) ^ (k + 1)) =
        fun k : ℕ ↦ ((‖lam a‖⁻¹ ^ 2 : ℝ) : 𝕜) ^ (k + 1) := by
      ext k; simp only [Function.comp_apply, RCLike.ofReal_pow]
    exact heq' ▸ (by simpa only [RCLike.ofReal_zero] using h)
  exact hnorm_k

section ElemNormHelpers
open scoped Matrix.Norms.Elementwise Papers.arxiv_1005_2442

private lemma integrable_posSemidef_of_re_trace_bound {n 𝕜 : Type*} [Fintype n]
    [RCLike 𝕜] {μ : Measure (ℕ → Bool)} {f : (ℕ → Bool) → Matrix n n 𝕜}
    (hf_meas : AEStronglyMeasurable f μ) (hf_psd : ∀ᵐ γ ∂μ, (f γ).PosSemidef)
    (htr : Integrable (fun γ ↦ RCLike.re (f γ).trace) μ) :
    Integrable f μ := by
  refine Integrable.mono' htr hf_meas ?_
  filter_upwards [hf_psd] with γ hγ
  rw [Matrix.norm_le_iff]
  · intro a b; exact entry_norm_le_re_trace_of_posSemidef hγ a b
  · rw [Matrix.trace, map_sum]; refine Finset.sum_nonneg fun i _ ↦ ?_
    have hi := hγ.diag_nonneg (i := i); rw [RCLike.nonneg_iff] at hi; exact hi.1

private lemma posSemidef_integral {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {μ : Measure (ℕ → Bool)} {g : (ℕ → Bool) → Matrix n n 𝕜}
    (hg : Integrable g μ) (hgpsd : ∀ᵐ γ ∂μ, (g γ).PosSemidef) :
    (∫ γ, g γ ∂μ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · have hadj : (∫ γ, g γ ∂μ)ᴴ = ∫ γ, (g γ)ᴴ ∂μ := by
      let H_map : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
        { toFun := conjTranspose, map_add' := conjTranspose_add
          map_smul' := fun _ _ ↦ by simp, cont := continuous_id.matrix_conjTranspose }
      exact (H_map.integral_comp_comm hg).symm
    rw [Matrix.IsHermitian, hadj]
    exact integral_congr_ae (hgpsd.mono fun _ hγ ↦ hγ.isHermitian.eq)
  · let φ : Matrix n n 𝕜 →L[ℝ] 𝕜 :=
      { toFun := fun M ↦ star v ⬝ᵥ (M *ᵥ v)
        map_add' := fun _ _ ↦ by simp [add_mulVec, dotProduct_add]
        map_smul' := fun _ _ ↦ by simp [smul_mulVec, dotProduct_smul]
        cont := continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const) }
    have hcomm : φ (∫ γ, g γ ∂μ) = ∫ γ, φ (g γ) ∂μ := (φ.integral_comp_comm hg).symm
    change 0 ≤ φ (∫ γ, g γ ∂μ); rw [hcomm]
    have h_im : ∫ γ, RCLike.im (φ (g γ)) ∂μ = 0 :=
      integral_eq_zero_of_ae (hgpsd.mono fun _ hγ ↦ by
        have hnn := hγ.dotProduct_mulVec_nonneg v; rw [RCLike.nonneg_iff] at hnn; exact hnn.2)
    have h_re : 0 ≤ ∫ γ, RCLike.re (φ (g γ)) ∂μ :=
      integral_nonneg_of_ae (hgpsd.mono fun _ hγ ↦ hγ.re_dotProduct_nonneg v)
    rw [RCLike.nonneg_iff]
    have hre_c := RCLike.reCLM.integral_comp_comm (φ.integrable_comp hg)
    have him_c := RCLike.imCLM.integral_comp_comm (φ.integrable_comp hg)
    change ∫ γ, RCLike.re (φ (g γ)) ∂μ = RCLike.re (∫ γ, φ (g γ) ∂μ) at hre_c
    change ∫ γ, RCLike.im (φ (g γ)) ∂μ = RCLike.im (∫ γ, φ (g γ) ∂μ) at him_c
    exact ⟨hre_c ▸ h_re, him_c ▸ h_im⟩

private lemma integral_le_of_ae_le {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {μ : Measure (ℕ → Bool)} {f g : (ℕ → Bool) → Matrix n n 𝕜}
    (hf : Integrable f μ) (hg : Integrable g μ) (hle : ∀ᵐ γ ∂μ, f γ ≤ g γ) :
    ∫ γ, f γ ∂μ ≤ ∫ γ, g γ ∂μ := by
  rw [le_iff, ← integral_sub hg hf]
  exact posSemidef_integral (hg.sub hf) (hle.mono fun _ hγ ↦ le_iff.mp hγ)

private def smulRCLikeCLM (n 𝕜 : Type*) [RCLike 𝕜] (c : ℝ) :
    Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 where
  toFun M := (c : 𝕜) • M
  map_add' _ _ := smul_add _ _ _
  map_smul' r M := by
    change (c : 𝕜) • (r • M) = r • ((c : 𝕜) • M)
    rw [smul_comm (c : 𝕜) r M]
  cont := Continuous.smul (continuous_const : Continuous fun _ : Matrix n n 𝕜 ↦ (c : 𝕜))
    continuous_id

end ElemNormHelpers

section DiagHelpers
open scoped Matrix.Norms.Elementwise Papers.arxiv_1005_2442

private lemma re_trace_nonneg_of_posSemidef {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) : 0 ≤ RCLike.re M.trace := by
  rw [Matrix.trace, map_sum]; refine Finset.sum_nonneg fun i _ ↦ ?_
  have hi := hM.diag_nonneg (i := i); rw [RCLike.nonneg_iff] at hi; exact hi.1

private lemma re_trace_le_of_le {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] {X Y : Matrix n n 𝕜}
    (h : X ≤ Y) : RCLike.re X.trace ≤ RCLike.re Y.trace := by
  have hdiff := (le_iff.mp h).trace_nonneg
  rw [Matrix.trace_sub, RCLike.nonneg_iff, map_sub, sub_nonneg] at hdiff; exact hdiff.1

private lemma re_trace_measurable {Ω n 𝕜 : Type*} [MeasurableSpace Ω] [Fintype n] [RCLike 𝕜]
    {f : Ω → Matrix n n 𝕜} (hf : Measurable f) : Measurable (fun ω ↦ RCLike.re (f ω).trace) := by
  refine RCLike.continuous_re.measurable.comp ?_
  simp_rw [Matrix.trace]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ Matrix.measurable_iff.mp hf i i

private noncomputable def diagDelta {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (lam : n → 𝕜) (k : ℕ) : Matrix n n 𝕜 :=
  ((diagonal lam)⁻¹ ^ (k + 1))ᴴ * (diagonal lam)⁻¹ ^ (k + 1)

private noncomputable def diagGN {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [RCLike 𝕜] (lam : n → 𝕜) (C : Matrix m n 𝕜) (k : ℕ) (γ : ℕ → Bool) : Matrix n n 𝕜 :=
  ∑ i ∈ Finset.range (k + 1), if γ (i + 1) then infiniteGramianTerm (diagonal lam) C i else 0

private noncomputable def diagWN {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [RCLike 𝕜] (lam : n → 𝕜) (C : Matrix m n 𝕜) (k : ℕ) (γ : ℕ → Bool) : Matrix n n 𝕜 :=
  diagGN lam C k γ + diagDelta lam k

private lemma uniformbound_diag_sandwich {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] {lam : n → 𝕜} (hunst : ∀ i, 1 < ‖lam i‖)
    (C : Matrix m n 𝕜) {Q S₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ α_lo > (0 : ℝ), ∃ α_hi > (0 : ℝ),
      (∀ k, Integrable (fun γ ↦ (diagWN lam C k γ)⁻¹) (bernoulliSeqMeasure p)) ∧
      (∀ k, (α_lo : 𝕜) • (∫ γ, (diagWN lam C k γ)⁻¹ ∂(bernoulliSeqMeasure p)) ≤
          expectedIntermittentRiccati (diagonal lam) C Q S₀ R p (k + 1) ∧
        expectedIntermittentRiccati (diagonal lam) C Q S₀ R p (k + 1) ≤
          (α_hi : 𝕜) • (∫ γ, (diagWN lam C k γ)⁻¹ ∂(bernoulliSeqMeasure p))) := by
  let A := diagonal lam
  let μ := bernoulliSeqMeasure p
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_bernoulliSeqMeasure hp
  have hW_N_meas : ∀ k, Measurable (fun γ ↦ (diagWN lam C k γ)⁻¹) := fun k ↦ by
    let Φ : (ℕ → Bool) → (Fin (k + 1) → Bool) := fun γ t ↦ γ (t.1 + 1)
    have hcomp : (fun γ ↦ (diagWN lam C k γ)⁻¹) = (fun σ : Fin (k + 1) → Bool ↦
        ((∑ i : Fin (k + 1), if σ i then infiniteGramianTerm A C i.1 else 0) +
          diagDelta lam k)⁻¹) ∘ Φ := by
      ext γ i j; simp only [diagWN, diagGN, diagDelta, Function.comp_apply]
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if γ (i + 1) then infiniteGramianTerm A C i else 0)]
    rw [hcomp]
    exact Measurable.comp (.of_discrete) (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hW_N_int : ∀ k, Integrable (fun γ ↦ (diagWN lam C k γ)⁻¹) μ := fun k ↦ by
    let σ_of : (ℕ → Bool) → (Fin (k + 1) → Bool) := fun γ i ↦ γ (i.1 + 1)
    let f_fin : (Fin (k + 1) → Bool) → Matrix n n 𝕜 := fun σ ↦
      ((∑ i : Fin (k + 1), if σ i then infiniteGramianTerm A C i.1 else 0) + diagDelta lam k)⁻¹
    have hf_ne : (Finset.univ : Finset (Fin (k + 1) → Bool)).Nonempty :=
      ⟨fun _ ↦ false, Finset.mem_univ _⟩
    refine Integrable.of_bound (matrix_aestronglyMeasurable (hW_N_meas k))
      (Finset.univ.sup' hf_ne (fun σ ↦ ‖f_fin σ‖)) (Eventually.of_forall fun γ ↦ ?_)
    have heq : (diagWN lam C k γ)⁻¹ = f_fin (σ_of γ) := by
      simp only [f_fin, diagWN, diagGN, diagDelta, σ_of]
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if γ (i + 1) then infiniteGramianTerm A C i else 0)]
    rw [heq]; exact Finset.le_sup' (fun σ ↦ ‖f_fin σ‖) (Finset.mem_univ (σ_of γ))
  obtain ⟨α_lo, hα_lo, α_hi, hα_hi, hpseudo⟩ := lemma_pseudoinv hunst C hQ hS₀ hR
  refine ⟨α_lo, hα_lo, α_hi, hα_hi, hW_N_int, fun k ↦ ?_⟩
  rw [expectedIntermittentRiccati_eq_integral_revShift A C Q S₀ R hp k]
  let Φ : (ℕ → Bool) → (Fin (k + 1) → Bool) := fun γ t ↦ γ (revShiftPerm k t.1)
  let f_fin : (Fin (k + 1) → Bool) → Matrix n n 𝕜 := fun σ ↦
    intermittentRiccati A C Q S₀ R (fun t ↦ if h : t < k + 1 then σ ⟨t, h⟩ else false) (k + 1)
  have hP_rev_meas : Measurable (fun γ : ℕ → Bool ↦
      intermittentRiccati A C Q S₀ R (fun t ↦ γ (revShiftPerm k t)) (k + 1)) := by
    have hcomp : (fun γ : ℕ → Bool ↦
        intermittentRiccati A C Q S₀ R (fun t ↦ γ (revShiftPerm k t)) (k + 1)) = f_fin ∘ Φ := by
      ext γ a b
      exact congrFun (congrFun (intermittentRiccati_congr A C Q S₀ R fun t ht ↦ by
        simp [Φ, ht]) a) b
    rw [hcomp]
    exact Measurable.comp (.of_discrete) (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hP_rev_int : Integrable (fun γ : ℕ → Bool ↦
      intermittentRiccati A C Q S₀ R (fun t ↦ γ (revShiftPerm k t)) (k + 1)) μ := by
    have hf_ne : (Finset.univ : Finset (Fin (k + 1) → Bool)).Nonempty :=
      ⟨fun _ ↦ false, Finset.mem_univ _⟩
    refine Integrable.of_bound (matrix_aestronglyMeasurable hP_rev_meas)
      (Finset.univ.sup' hf_ne (fun σ ↦ ‖f_fin σ‖)) (Eventually.of_forall fun γ ↦ ?_)
    have heq : intermittentRiccati A C Q S₀ R (fun t ↦ γ (revShiftPerm k t)) (k + 1) =
        f_fin (Φ γ) :=
      intermittentRiccati_congr A C Q S₀ R fun t ht ↦ by simp [Φ, ht]
    rw [heq]; exact Finset.le_sup' (fun σ ↦ ‖f_fin σ‖) (Finset.mem_univ (Φ γ))
  have hp_pt : ∀ γ : ℕ → Bool,
      (α_lo : 𝕜) • (diagWN lam C k γ)⁻¹ ≤
        intermittentRiccati A C Q S₀ R (fun t ↦ γ (revShiftPerm k t)) (k + 1) ∧
      intermittentRiccati A C Q S₀ R (fun t ↦ γ (revShiftPerm k t)) (k + 1) ≤
        (α_hi : 𝕜) • (diagWN lam C k γ)⁻¹ := fun γ ↦ by
    have heq : batchTildeTGram A C (fun t ↦ γ (revShiftPerm k t)) k = diagWN lam C k γ := by
      simpa only [diagWN, diagGN, diagDelta] using batchTildeTGram_revShiftPerm A C γ k
    simpa only [heq, A] using hpseudo (fun t ↦ γ (revShiftPerm k t)) k
  let S_lo := smulRCLikeCLM n 𝕜 α_lo
  let S_hi := smulRCLikeCLM n 𝕜 α_hi
  have hlo_smul : (α_lo : 𝕜) • (∫ γ, (diagWN lam C k γ)⁻¹ ∂μ) =
      ∫ γ, (α_lo : 𝕜) • (diagWN lam C k γ)⁻¹ ∂μ := (S_lo.integral_comp_comm (hW_N_int k)).symm
  have hhi_smul : (α_hi : 𝕜) • (∫ γ, (diagWN lam C k γ)⁻¹ ∂μ) =
      ∫ γ, (α_hi : 𝕜) • (diagWN lam C k γ)⁻¹ ∂μ := (S_hi.integral_comp_comm (hW_N_int k)).symm
  exact ⟨hlo_smul ▸ integral_le_of_ae_le (S_lo.integrable_comp (hW_N_int k)) hP_rev_int
      (Eventually.of_forall fun γ ↦ (hp_pt γ).1),
    hhi_smul ▸ integral_le_of_ae_le hP_rev_int (S_hi.integrable_comp (hW_N_int k))
      (Eventually.of_forall fun γ ↦ (hp_pt γ).2)⟩

private lemma uniformbound_diag_tail_beta {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [RCLike 𝕜] {lam : n → 𝕜} (hunst : ∀ i, 1 < ‖lam i‖) (C : Matrix m n 𝕜) :
    ∃ β > (0 : ℝ), ∀ k γ,
      ((min 1 β⁻¹ : ℝ) : 𝕜) • infiniteIntermittentGramian (diagonal lam) C γ ≤
        diagWN lam C k γ := by
  let A := diagonal lam
  let M_sum : Matrix n n 𝕜 := ∑' i : ℕ, infiniteGramianTerm A C i
  have hsum_A : Summable (fun i : ℕ ↦ infiniteGramianTerm A C i) :=
    summable_infiniteGramianTerm_of_diagonal hunst C
  have hM_sum_psd : M_sum.PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto hsum_A.hasSum
      (Eventually.of_forall fun s ↦ posSemidef_sum s fun i _ ↦ posSemidef_infiniteGramianTerm A C i)
  let β : ℝ := max 1 (RCLike.re M_sum.trace + 1)
  have hβ_pos : 0 < β := by positivity
  have hM_sum_le : M_sum ≤ (β : 𝕜) • (1 : Matrix n n 𝕜) := by
    have h1 := posSemidef_le_re_trace_smul_one hM_sum_psd
    have hle_β : RCLike.re M_sum.trace ≤ β :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    have h2 : (RCLike.re M_sum.trace : 𝕜) • (1 : Matrix n n 𝕜) ≤ (β : 𝕜) • 1 := by
      rw [le_iff, ← sub_smul, ← RCLike.ofReal_sub]
      exact PosSemidef.one.smul (ofReal_nonneg_rclike (sub_nonneg.mpr hle_β))
    exact h1.trans h2
  refine ⟨β, hβ_pos, fun k γ ↦ ?_⟩
  let Φ_k : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
    { toFun := fun X ↦ (A⁻¹ ^ (k + 1))ᴴ * X * A⁻¹ ^ (k + 1)
      map_add' := fun _ _ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
      cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }
  have hΔ_ge : ((β⁻¹ : ℝ) : 𝕜) • (∑' i : ℕ, infiniteGramianTerm A C (i + (k + 1))) ≤
      diagDelta lam k := by
    have htail : (∑' i : ℕ, infiniteGramianTerm A C (i + (k + 1))) = Φ_k M_sum := by
      change (∑' i : ℕ, infiniteGramianTerm A C (i + (k + 1))) =
        Φ_k (∑' i : ℕ, infiniteGramianTerm A C i)
      rw [Φ_k.map_tsum hsum_A]; refine tsum_congr fun i ↦ ?_
      change infiniteGramianTerm A C (i + (k + 1)) =
        (A⁻¹ ^ (k + 1))ᴴ * infiniteGramianTerm A C i * A⁻¹ ^ (k + 1)
      rw [infiniteGramianTerm_def, infiniteGramianTerm_def,
        show i + (k + 1) + 1 = (i + 1) + (k + 1) by omega, pow_add, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [htail]
    have h1 : ((β⁻¹ : ℝ) : 𝕜) • Φ_k M_sum ≤ ((β⁻¹ : ℝ) : 𝕜) • Φ_k ((β : 𝕜) • 1) := by
      rw [le_iff, ← smul_sub, ← Φ_k.map_sub]
      change (((β⁻¹ : ℝ) : 𝕜) •
        ((A⁻¹ ^ (k + 1))ᴴ * ((β : 𝕜) • 1 - M_sum) * A⁻¹ ^ (k + 1))).PosSemidef
      exact (((le_iff.mp hM_sum_le).conjTranspose_mul_mul_same _).smul
        (ofReal_nonneg_rclike (inv_nonneg.mpr hβ_pos.le)))
    have h2 : ((β⁻¹ : ℝ) : 𝕜) • Φ_k ((β : 𝕜) • (1 : Matrix n n 𝕜)) = diagDelta lam k := by
      change ((β⁻¹ : ℝ) : 𝕜) • ((A⁻¹ ^ (k + 1))ᴴ * ((β : 𝕜) • 1) * A⁻¹ ^ (k + 1)) = diagDelta lam k
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul, ← RCLike.ofReal_mul,
        inv_mul_cancel₀ hβ_pos.ne', RCLike.ofReal_one, one_smul]; rfl
    exact h1.trans_eq h2
  have htail_ge : (∑' i : ℕ, if γ (i + (k + 1) + 1) then
        infiniteGramianTerm A C (i + (k + 1)) else 0) ≤
      ∑' i : ℕ, infiniteGramianTerm A C (i + (k + 1)) := by
    have hs1 : Summable (fun i : ℕ ↦ if γ (i + (k + 1) + 1) then
        infiniteGramianTerm A C (i + (k + 1)) else 0) :=
      (summable_nat_add_iff (k + 1)).mpr
        (summable_infiniteIntermittentGramian_of_diagonal hunst C γ)
    have hs2 : Summable (fun i : ℕ ↦ infiniteGramianTerm A C (i + (k + 1))) :=
      (summable_nat_add_iff (k + 1)).mpr hsum_A
    rw [le_iff, ← hs2.tsum_sub hs1]
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto (hs2.sub hs1).hasSum
      (Eventually.of_forall fun s ↦ posSemidef_sum s fun i _ ↦ by
        cases γ (i + (k + 1) + 1)
        · simpa using posSemidef_infiniteGramianTerm A C (i + (k + 1))
        · simpa using PosSemidef.zero)
  have hG_split : infiniteIntermittentGramian A C γ = diagGN lam C k γ +
      ∑' i : ℕ, if γ (i + (k + 1) + 1) then infiniteGramianTerm A C (i + (k + 1)) else 0 := by
    rw [infiniteIntermittentGramian_def, diagGN]
    exact ((summable_infiniteIntermittentGramian_of_diagonal hunst C γ).sum_add_tsum_nat_add
      (k + 1)).symm
  have hG_N_psd : (diagGN lam C k γ).PosSemidef := by
    rw [diagGN]; exact posSemidef_sum _ fun i _ ↦ by
      cases γ (i + 1)
      · simpa using PosSemidef.zero
      · simpa using posSemidef_infiniteGramianTerm A C i
  let c : ℝ := min 1 β⁻¹
  have h1 : (c : 𝕜) • diagGN lam C k γ ≤ diagGN lam C k γ := by
    rw [le_iff, show diagGN lam C k γ - (c : 𝕜) • diagGN lam C k γ =
        (((1 - c : ℝ) : 𝕜)) • diagGN lam C k γ by
      rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]]
    exact hG_N_psd.smul (ofReal_nonneg_rclike (sub_nonneg.mpr (min_le_left _ _)))
  have h2 : (c : 𝕜) • (∑' i : ℕ, if γ (i + (k + 1) + 1) then
      infiniteGramianTerm A C (i + (k + 1)) else 0) ≤ diagDelta lam k := by
    have hc_le : (c : 𝕜) • (∑' i : ℕ, if γ (i + (k + 1) + 1) then
          infiniteGramianTerm A C (i + (k + 1)) else 0) ≤
        ((β⁻¹ : ℝ) : 𝕜) • (∑' i : ℕ, if γ (i + (k + 1) + 1) then
          infiniteGramianTerm A C (i + (k + 1)) else 0) := by
      rw [le_iff, ← sub_smul, ← RCLike.ofReal_sub]
      refine PosSemidef.smul ?_ (ofReal_nonneg_rclike (sub_nonneg.mpr (min_le_right _ _)))
      have hs1 : Summable (fun i : ℕ ↦ if γ (i + (k + 1) + 1) then
          infiniteGramianTerm A C (i + (k + 1)) else 0) :=
        (summable_nat_add_iff (k + 1)).mpr
          (summable_infiniteIntermittentGramian_of_diagonal hunst C γ)
      exact isClosed_setOfPred_posSemidef.mem_of_tendsto hs1.hasSum
        (Eventually.of_forall fun s ↦ posSemidef_sum s fun i _ ↦ by
          cases γ (i + (k + 1) + 1)
          · simpa using PosSemidef.zero
          · simpa using posSemidef_infiniteGramianTerm A C (i + (k + 1)))
    have hβ_le : ((β⁻¹ : ℝ) : 𝕜) • (∑' i : ℕ, if γ (i + (k + 1) + 1) then
          infiniteGramianTerm A C (i + (k + 1)) else 0) ≤
        ((β⁻¹ : ℝ) : 𝕜) • (∑' i : ℕ, infiniteGramianTerm A C (i + (k + 1))) := by
      rw [le_iff, ← smul_sub]
      exact (le_iff.mp htail_ge).smul (ofReal_nonneg_rclike (inv_nonneg.mpr hβ_pos.le))
    exact hc_le.trans (hβ_le.trans hΔ_ge)
  rw [diagWN, hG_split, smul_add]; exact add_le_add h1 h2

private lemma uniformbound_diag_setup {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [RCLike 𝕜] {lam : n → 𝕜} (hunst : ∀ i, 1 < ‖lam i‖) (C : Matrix m n 𝕜) :
    (∀ k, (diagDelta lam k).PosDef) ∧
    (∀ γ, (infiniteIntermittentGramian (diagonal lam) C γ).PosSemidef) ∧
    (∀ k γ, diagGN lam C k γ ≤ infiniteIntermittentGramian (diagonal lam) C γ) ∧
    (∀ k γ, (diagWN lam C k γ).PosDef) ∧
    (∀ k, diagDelta lam (k + 1) ≤ diagDelta lam k) := by
  let A := diagonal lam
  have hA : IsUnit A := isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦
    Ne.isUnit (norm_pos_iff.mp (by linarith [hunst i])))
  have hΔ_pd : ∀ k : ℕ, (diagDelta lam k).PosDef := fun k ↦
    PosDef.conjTranspose_mul_self _
      (mulVec_injective_of_isUnit ((isUnit_nonsing_inv_iff.mpr hA).pow (k + 1)))
  have hG_N_psd : ∀ k γ, (diagGN lam C k γ).PosSemidef := fun k γ ↦ by
    rw [diagGN]; exact posSemidef_sum _ fun i _ ↦ by
      cases γ (i + 1)
      · simpa using PosSemidef.zero
      · simpa using posSemidef_infiniteGramianTerm A C i
  have hG_psd : ∀ γ, (infiniteIntermittentGramian A C γ).PosSemidef :=
    posSemidef_infiniteIntermittentGramian_of_diagonal hunst C
  have hG_N_le_G : ∀ k γ, diagGN lam C k γ ≤ infiniteIntermittentGramian A C γ := fun k γ ↦ by
    rw [le_iff]
    have hs := (summable_infiniteIntermittentGramian_of_diagonal hunst C γ).hasSum.tendsto_sum_nat
    have hmem : ∀ᶠ N in atTop,
        (∑ i ∈ Finset.range N, if γ (i + 1) then infiniteGramianTerm A C i else 0) -
          diagGN lam C k γ ∈ {X : Matrix n n 𝕜 | X.PosSemidef} := by
      filter_upwards [eventually_ge_atTop (k + 1)] with N hN
      have hsub : diagGN lam C k γ ≤ ∑ i ∈ Finset.range N,
          if γ (i + 1) then infiniteGramianTerm A C i else 0 := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
        induction d with
        | zero => simp [diagGN, A]
        | succ d ih =>
          refine ih (by omega) |>.trans ?_
          rw [show k + 1 + (d + 1) = (k + 1 + d) + 1 by omega, Finset.sum_range_succ,
            le_iff, add_sub_cancel_left]
          cases γ ((k + 1 + d) + 1)
          · simpa using PosSemidef.zero
          · simpa using posSemidef_infiniteGramianTerm A C (k + 1 + d)
      exact le_iff.mp hsub
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto (hs.sub tendsto_const_nhds) hmem
  have hW_N_pd : ∀ k γ, (diagWN lam C k γ).PosDef := fun k γ ↦ by
    rw [diagWN, add_comm]; exact (hΔ_pd k).add_posSemidef (hG_N_psd k γ)
  have hΔ_antitone : ∀ k, diagDelta lam (k + 1) ≤ diagDelta lam k := fun k ↦ by
    rw [diagDelta, diagDelta, le_iff]
    have hsub : (A⁻¹ ^ (k + 1))ᴴ * A⁻¹ ^ (k + 1) - (A⁻¹ ^ (k + 1 + 1))ᴴ * A⁻¹ ^ (k + 1 + 1) =
        (A⁻¹ ^ (k + 1))ᴴ * (1 - (A⁻¹)ᴴ * A⁻¹) * A⁻¹ ^ (k + 1) := by
      have hp1 : A⁻¹ ^ (k + 1 + 1) = A⁻¹ * A⁻¹ ^ (k + 1) := by
        rw [show k + 1 + 1 = 1 + (k + 1) by omega, pow_add, pow_one]
      have hconj : (A⁻¹ ^ (k + 1 + 1))ᴴ = (A⁻¹ ^ (k + 1))ᴴ * (A⁻¹)ᴴ := by
        rw [hp1, conjTranspose_mul]
      rw [hconj, hp1]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    change (A⁻¹ ^ (k + 1))ᴴ * A⁻¹ ^ (k + 1) -
      (A⁻¹ ^ (k + 1 + 1))ᴴ * A⁻¹ ^ (k + 1 + 1) ∈ {X : Matrix n n 𝕜 | X.PosSemidef}
    rw [hsub]
    refine PosSemidef.conjTranspose_mul_mul_same ?_ _
    have h1 : (A⁻¹)ᴴ * A⁻¹ ≤ (1 : Matrix n n 𝕜) := by
      have hAinv : A⁻¹ = diagonal (fun i ↦ (lam i)⁻¹) :=
        diagonal_inv_eq (fun i ↦ norm_pos_iff.mp (by linarith [hunst i]))
      rw [hAinv, diagonal_conjTranspose, diagonal_mul_diagonal, le_iff]
      have hsub_eq : (1 - diagonal fun i ↦ star (lam i)⁻¹ * (lam i)⁻¹) =
          diagonal (fun i ↦ ((1 - ‖lam i‖⁻¹ ^ 2 : ℝ) : 𝕜)) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.sub_apply, Matrix.one_apply_eq, diagonal_apply_eq,
            RCLike.star_def, RCLike.conj_mul, norm_inv]; push_cast; ring
        · simp [hij]
      change (1 - diagonal fun i ↦ star (lam i)⁻¹ * (lam i)⁻¹).PosSemidef
      rw [hsub_eq, posSemidef_diagonal_iff]; intro i
      have hlt : ‖lam i‖⁻¹ ^ 2 ≤ 1 := by
        have h1 : ‖lam i‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hunst i)
        have h0 : 0 < ‖lam i‖⁻¹ := inv_pos.mpr (by linarith [hunst i])
        nlinarith
      exact ofReal_nonneg_rclike (sub_nonneg.mpr hlt)
    exact le_iff.mp h1
  exact ⟨hΔ_pd, hG_psd, hG_N_le_G, hW_N_pd, hΔ_antitone⟩

private lemma uniformbound_gdelta_integrable_abs {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {μ : Measure (ℕ → Bool)} {G : (ℕ → Bool) → Matrix n n 𝕜}
    {Δ : ℕ → Matrix n n 𝕜} {G_N W_N : ℕ → (ℕ → Bool) → Matrix n n 𝕜}
    (hG_meas : Measurable G) (hΔ_pd : ∀ k, (Δ k).PosDef)
    (hG_psd : ∀ γ, (G γ).PosSemidef) (hG_N_le_G : ∀ k γ, G_N k γ ≤ G γ)
    (hW_N_pd : ∀ k γ, (W_N k γ).PosDef) (hW_eq : ∀ k γ, W_N k γ = G_N k γ + Δ k)
    (hW_N_int : ∀ k, Integrable (fun γ ↦ (W_N k γ)⁻¹) μ) :
    (∀ k γ, (G γ + Δ k).PosDef) ∧
    (∀ k γ, (G γ + Δ k)⁻¹ ≤ (W_N k γ)⁻¹) ∧
    (∀ k, Measurable (fun γ ↦ (G γ + Δ k)⁻¹)) ∧
    (∀ k, Integrable (fun γ ↦ RCLike.re ((G γ + Δ k)⁻¹).trace) μ) ∧
    (∀ k, Integrable (fun γ ↦ (G γ + Δ k)⁻¹) μ) := by
  have hGΔ_pd : ∀ k γ, (G γ + Δ k).PosDef := fun k γ ↦ by
    rw [add_comm]; exact (hΔ_pd k).add_posSemidef (hG_psd γ)
  have hinv_le : ∀ k γ, (G γ + Δ k)⁻¹ ≤ (W_N k γ)⁻¹ := fun k γ ↦ by
    rw [hW_eq k γ]
    exact inv_le_inv_of_posDef (hW_eq k γ ▸ hW_N_pd k γ) (add_le_add (hG_N_le_G k γ) le_rfl)
  have hmeas : ∀ k, Measurable (fun γ ↦ (G γ + Δ k)⁻¹) := fun k ↦
    matrix_inv_measurable (Matrix.measurable_iff.mpr fun i j ↦
      (Matrix.measurable_iff.mp hG_meas i j).add measurable_const)
  have htr_int : ∀ k, Integrable (fun γ ↦ RCLike.re ((G γ + Δ k)⁻¹).trace) μ := fun k ↦ by
    have h_wn := RCLike.reCLM.integrable_comp
      ((traceLinearMap n 𝕜 𝕜).toContinuousLinearMap.integrable_comp (hW_N_int k))
    refine Integrable.mono' h_wn (re_trace_measurable (hmeas k)).aestronglyMeasurable
      (Eventually.of_forall fun γ ↦ ?_)
    have h0 := re_trace_nonneg_of_posSemidef (hGΔ_pd k γ).inv.posSemidef
    have hle := re_trace_le_of_le (hinv_le k γ)
    rwa [Real.norm_of_nonneg h0]
  exact ⟨hGΔ_pd, hinv_le, hmeas, htr_int, fun k ↦
    integrable_posSemidef_of_re_trace_bound (matrix_aestronglyMeasurable (hmeas k))
      (Eventually.of_forall fun γ ↦ (hGΔ_pd k γ).inv.posSemidef) (htr_int k)⟩

private lemma uniformbound_ae_pd_of_sup_abs {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {μ : Measure (ℕ → Bool)} (hprob : IsProbabilityMeasure μ)
    {G : (ℕ → Bool) → Matrix n n 𝕜} {Δ : ℕ → Matrix n n 𝕜}
    (hG_meas : Measurable G) (hΔ_pd : ∀ k, (Δ k).PosDef)
    (hG_psd : ∀ γ, (G γ).PosSemidef) (hΔ_antitone : ∀ k, Δ (k + 1) ≤ Δ k)
    (hΔ_tend : Tendsto Δ atTop (𝓝 0)) {B : ℝ}
    (h_tr_bound : ∀ k, ∫ γ, RCLike.re ((G γ + Δ k)⁻¹).trace ∂μ ≤ B) :
    (∀ᵐ γ ∂μ, (G γ).PosDef) ∧ Integrable (fun γ ↦ (G γ)⁻¹) μ := by
  have hG_inv_meas : Measurable (fun γ ↦ (G γ)⁻¹) := matrix_inv_measurable hG_meas
  have hG_plus_Δ_pd : ∀ k γ, (G γ + Δ k).PosDef := fun k γ ↦ by
    rw [add_comm]; exact (hΔ_pd k).add_posSemidef (hG_psd γ)
  have h_inv_mono_Δ : ∀ k γ, (G γ + Δ k)⁻¹ ≤ (G γ + Δ (k + 1))⁻¹ := fun k γ ↦
    inv_le_inv_of_posDef (hG_plus_Δ_pd (k + 1) γ) (add_le_add le_rfl (hΔ_antitone k))
  have hGΔ_inv_meas : ∀ k, Measurable (fun γ ↦ (G γ + Δ k)⁻¹) := fun k ↦
    matrix_inv_measurable (Matrix.measurable_iff.mpr fun i j ↦
      (Matrix.measurable_iff.mp hG_meas i j).add measurable_const)
  have hGΔ_tr_int : ∀ k, Integrable (fun γ ↦ RCLike.re ((G γ + Δ k)⁻¹).trace) μ := fun k ↦ by
    refine Integrable.of_bound (re_trace_measurable (hGΔ_inv_meas k)).aestronglyMeasurable
      (RCLike.re (Δ k)⁻¹.trace) (Eventually.of_forall fun γ ↦ ?_)
    have h0 := re_trace_nonneg_of_posSemidef (hG_plus_Δ_pd k γ).inv.posSemidef
    have hle := re_trace_le_of_le
      (inv_le_inv_of_posDef (hΔ_pd k) (le_add_of_nonneg_left (hG_psd γ).nonneg))
    rwa [Real.norm_of_nonneg h0]
  let F_tr : ℕ → (ℕ → Bool) → ENNReal := fun k γ ↦ ENNReal.ofReal (RCLike.re ((G γ + Δ k)⁻¹).trace)
  have hF_tr_meas : ∀ k, Measurable (F_tr k) := fun k ↦
    ENNReal.measurable_ofReal.comp (re_trace_measurable (hGΔ_inv_meas k))
  have hF_tr_mono : Monotone F_tr := fun k l hkl γ ↦ by
    have hinv : (G γ + Δ k)⁻¹ ≤ (G γ + Δ l)⁻¹ := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
      induction d with
      | zero => simp
      | succ d ih => exact (ih (by omega)).trans (h_inv_mono_Δ (k + d) γ)
    exact ENNReal.ofReal_le_ofReal (re_trace_le_of_le hinv)
  have h_lintegral_sup : ∫⁻ γ, ⨆ k, F_tr k γ ∂μ ≤ ENNReal.ofReal B := by
    rw [lintegral_iSup hF_tr_meas hF_tr_mono]; refine iSup_le fun k ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hGΔ_tr_int k) (Eventually.of_forall fun γ ↦
      re_trace_nonneg_of_posSemidef (hG_plus_Δ_pd k γ).inv.posSemidef)]
    exact ENNReal.ofReal_le_ofReal (h_tr_bound k)
  have hae_lt_top : ∀ᵐ γ ∂μ, (⨆ k, F_tr k γ) < ⊤ := ae_lt_top (Measurable.iSup hF_tr_meas)
    (lt_of_le_of_lt h_lintegral_sup ENNReal.ofReal_lt_top).ne
  have hae_pd : ∀ᵐ γ ∂μ, (G γ).PosDef := by
    filter_upwards [hae_lt_top] with γ hγ_top
    let Cγ : ℝ := (⨆ k, F_tr k γ).toReal + 1
    have hCγ_pos : 0 < Cγ := by positivity
    have hCγ_bound : ∀ k, RCLike.re ((G γ + Δ k)⁻¹).trace ≤ Cγ := fun k ↦ by
      have h2 := ENNReal.toReal_mono hγ_top.ne (le_iSup (fun j ↦ F_tr j γ) k)
      rw [ENNReal.toReal_ofReal (re_trace_nonneg_of_posSemidef (hG_plus_Δ_pd k γ).inv.posSemidef)]
        at h2
      linarith
    refine PosDef.of_dotProduct_mulVec_pos (hG_psd γ).isHermitian fun v hv ↦ ?_
    have hvv_pos : 0 < RCLike.re (star v ⬝ᵥ v) := by
      rw [dotProduct_star_self_eq_sum_norm_sq]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨i₀, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
    have hrec : ∀ k, (RCLike.re (star v ⬝ᵥ v)) ^ 2 ≤
        RCLike.re (star v ⬝ᵥ ((G γ + Δ k) *ᵥ v)) * (Cγ * RCLike.re (star v ⬝ᵥ v)) := fun k ↦ by
      have h := (le_iff.mp (posSemidef_le_re_trace_smul_one
        (hG_plus_Δ_pd k γ).inv.posSemidef)).dotProduct_mulVec_nonneg v
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
        RCLike.nonneg_iff, map_sub, smul_eq_mul, RCLike.re_ofReal_mul, sub_nonneg] at h
      exact (matrix_inv_quad_reciprocity (hG_plus_Δ_pd k γ) v).trans (mul_le_mul_of_nonneg_left
        (h.1.trans (mul_le_mul_of_nonneg_right (hCγ_bound k) hvv_pos.le))
        ((hG_plus_Δ_pd k γ).posSemidef.re_dotProduct_nonneg v))
    have hlim_Δ : Tendsto (fun k ↦ RCLike.re (star v ⬝ᵥ ((G γ + Δ k) *ᵥ v))) atTop
        (𝓝 (RCLike.re (star v ⬝ᵥ (G γ *ᵥ v)))) := by
      have hcont : Continuous (fun M : Matrix n n 𝕜 ↦ RCLike.re (star v ⬝ᵥ (M *ᵥ v))) :=
        RCLike.continuous_re.comp
          (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
      have hadd : Tendsto (fun k ↦ G γ + Δ k) atTop (𝓝 (G γ)) := by
        simpa only [add_zero] using Tendsto.add (tendsto_const_nhds (x := G γ)) hΔ_tend
      exact hcont.continuousAt.tendsto.comp hadd
    have hconst_le := ge_of_tendsto' (hlim_Δ.mul_const _) hrec
    have hpos_re : 0 < RCLike.re (star v ⬝ᵥ (G γ *ᵥ v)) := by
      by_contra! hle0
      have hmul := mul_nonpos_of_nonpos_of_nonneg hle0 (mul_nonneg hCγ_pos.le hvv_pos.le)
      nlinarith [sq_pos_of_pos hvv_pos]
    rw [RCLike.pos_iff]
    exact ⟨hpos_re, by
      have hnn := (hG_psd γ).dotProduct_mulVec_nonneg v; rw [RCLike.nonneg_iff] at hnn; exact hnn.2⟩
  have hG_tr_int : Integrable (fun γ ↦ RCLike.re ((G γ)⁻¹).trace) μ := by
    have hF_sup_eq : ∀ᵐ γ ∂μ, ⨆ k, F_tr k γ = ENNReal.ofReal (RCLike.re ((G γ)⁻¹).trace) := by
      filter_upwards [hae_pd] with γ hGγ
      have hcont : ContinuousAt (Inv.inv : Matrix n n 𝕜 → Matrix n n 𝕜) (G γ) := by
        apply continuousAt_matrix_inv (G γ); rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp hGγ.isUnit |>.ne_zero)
      have hadd : Tendsto (fun k ↦ G γ + Δ k) atTop (𝓝 (G γ)) := by
        simpa only [add_zero] using Tendsto.add (tendsto_const_nhds (x := G γ)) hΔ_tend
      have htr_tend := (RCLike.continuous_re.comp
        continuous_id.matrix_trace).continuousAt.tendsto.comp (hcont.tendsto.comp hadd)
      exact tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hkl ↦ hF_tr_mono hkl γ)
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htr_tend)
    have h_lint_G : ∫⁻ γ, ENNReal.ofReal (RCLike.re ((G γ)⁻¹).trace) ∂μ < ⊤ :=
      (lintegral_congr_ae hF_sup_eq).symm ▸ lt_of_le_of_lt h_lintegral_sup ENNReal.ofReal_lt_top
    have h_ae_nonneg : ∀ᵐ γ ∂μ, 0 ≤ RCLike.re ((G γ)⁻¹).trace :=
      hae_pd.mono fun _ hγ ↦ re_trace_nonneg_of_posSemidef hγ.inv.posSemidef
    exact ⟨(re_trace_measurable hG_inv_meas).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal h_ae_nonneg).mpr h_lint_G⟩
  exact ⟨hae_pd, integrable_posSemidef_of_re_trace_bound (matrix_aestronglyMeasurable hG_inv_meas)
    (hae_pd.mono fun _ hγ ↦ hγ.inv.posSemidef) hG_tr_int⟩

private lemma uniformbound_diag_ae_pd_of_bound {n m 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [RCLike 𝕜] {lam : n → 𝕜} (hunst : ∀ i, 1 < ‖lam i‖)
    (C : Matrix m n 𝕜) {Q S₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosDef)
    (hS₀ : S₀.PosDef) (hR : R.PosDef) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {M : Matrix n n 𝕜}
    (hM : ∀ k : ℕ, expectedIntermittentRiccati (diagonal lam) C Q S₀ R p k ≤ M) :
    IsInfiniteGramianInvIntegrable (diagonal lam) C p := by
  let μ := bernoulliSeqMeasure p
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_bernoulliSeqMeasure hp
  obtain ⟨hΔ_pd, hG_psd, hG_N_le_G, hW_N_pd, hΔ_antitone⟩ := uniformbound_diag_setup hunst C
  obtain ⟨α_lo, hα_lo, _, _, hW_N_int, hP_sandwich⟩ :=
    uniformbound_diag_sandwich hunst C hQ hS₀ hR hp
  obtain ⟨_, h_inv_le_WN, _, hGΔ_tr_int, _⟩ :=
    uniformbound_gdelta_integrable_abs (measurable_infiniteIntermittentGramian_of_diagonal hunst C)
      hΔ_pd hG_psd hG_N_le_G hW_N_pd (fun _ _ ↦ rfl) hW_N_int
  refine uniformbound_ae_pd_of_sup_abs hprob
    (measurable_infiniteIntermittentGramian_of_diagonal hunst C) hΔ_pd hG_psd hΔ_antitone
    (show Tendsto (diagDelta lam) atTop (𝓝 0) from tendsto_diagonal_inv_pow_conj_mul_self hunst)
    (B := α_lo⁻¹ * RCLike.re M.trace) fun k ↦ ?_
  have hM_tr : RCLike.re (∫ γ, (diagWN lam C k γ)⁻¹ ∂μ).trace ≤ α_lo⁻¹ * RCLike.re M.trace := by
    have hdiff := (le_iff.mp ((hP_sandwich k).1.trans (hM (k + 1)))).trace_nonneg
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, RCLike.nonneg_iff,
      map_sub, sub_nonneg, RCLike.re_ofReal_mul] at hdiff
    rw [← div_eq_inv_mul, le_div_iff₀' hα_lo]; exact hdiff.1
  have h1 := (traceLinearMap n 𝕜 𝕜).toContinuousLinearMap.integrable_comp (hW_N_int k)
  have hcomm : ∫ γ, RCLike.re ((diagWN lam C k γ)⁻¹).trace ∂μ =
      RCLike.re (∫ γ, (diagWN lam C k γ)⁻¹ ∂μ).trace :=
    (RCLike.reCLM.integral_comp_comm h1).trans (congrArg RCLike.re
      ((traceLinearMap n 𝕜 𝕜).toContinuousLinearMap.integral_comp_comm (hW_N_int k)))
  have h_mono := integral_mono (hGΔ_tr_int k) (RCLike.reCLM.integrable_comp h1) fun γ ↦
    re_trace_le_of_le (h_inv_le_WN k γ)
  exact h_mono.trans (hcomm ▸ hM_tr)

end DiagHelpers

/-- **Uniform expected Riccati equivalence and sandwich for diagonal systems**: for unstable
diagonal `A = diag(λ)`, `Q, S₀, R > 0`, and `p ∈ [0, 1]`, boundedness of `k ↦ \mathbb{E}[P_k]` is
equivalent to `\mathbb{E}[(\sum_{i=1}^\infty \gamma_i A^{-iH} C^H C A^{-i})^{-1}]` being
well-defined, with positive scalar lower and upper bounds over all `k : ℕ`. -/
theorem theorem_uniformbound_diagonal {n m 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [RCLike 𝕜] {lam : n → 𝕜} (hunst : ∀ i, 1 < ‖lam i‖) (C : Matrix m n 𝕜)
    {Q S₀ : Matrix n n 𝕜} {R : Matrix m m 𝕜} (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ((∃ M : Matrix n n 𝕜, ∀ k : ℕ, expectedIntermittentRiccati (diagonal lam) C Q S₀ R p k ≤ M) ↔
      IsInfiniteGramianInvIntegrable (diagonal lam) C p) ∧
    (IsInfiniteGramianInvIntegrable (diagonal lam) C p →
      ∃ α_lo > (0 : ℝ), ∃ α_hi > (0 : ℝ),
        (∀ k : ℕ, expectedIntermittentRiccati (diagonal lam) C Q S₀ R p k ≤
          (α_hi : 𝕜) • expectedInfiniteGramianInv (diagonal lam) C p) ∧
        (∀ M : Matrix n n 𝕜,
          (∀ k : ℕ, expectedIntermittentRiccati (diagonal lam) C Q S₀ R p k ≤ M) →
            (α_lo : 𝕜) • expectedInfiniteGramianInv (diagonal lam) C p ≤ M)) := by
  open scoped Matrix.Norms.Elementwise Papers.arxiv_1005_2442 in
  have hprob : IsProbabilityMeasure (bernoulliSeqMeasure p) :=
    isProbabilityMeasure_bernoulliSeqMeasure hp
  let μ := bernoulliSeqMeasure p
  let A := diagonal lam
  let G : (ℕ → Bool) → Matrix n n 𝕜 := infiniteIntermittentGramian A C
  obtain ⟨hΔ_pd, hG_psd, hG_N_le_G, hW_N_pd, _⟩ := uniformbound_diag_setup hunst C
  obtain ⟨α_lo, hα_lo, α_hi, hα_hi, hW_N_int, hP_sandwich⟩ :=
    uniformbound_diag_sandwich hunst C hQ hS₀ hR hp
  obtain ⟨β, hβ_pos, hWN_lower⟩ := uniformbound_diag_tail_beta hunst C
  obtain ⟨hG_plus_Δ_pd, h_inv_le_WN, hGΔ_inv_meas, _, hGΔ_int⟩ :=
    uniformbound_gdelta_integrable_abs (measurable_infiniteIntermittentGramian_of_diagonal hunst C)
      hΔ_pd hG_psd hG_N_le_G hW_N_pd (fun _ _ ↦ rfl) hW_N_int
  obtain ⟨q_lo, hq_lo, _, _, hQ_lo, _⟩ := posDef_exists_bounds_smul_one hQ
  obtain ⟨_, _, s_hi, hs_hi, _, hS_hi⟩ := posDef_exists_bounds_smul_one hS₀
  have hQ_le_E1 : Q ≤ expectedIntermittentRiccati A C Q S₀ R p 1 := by
    rw [expectedIntermittentRiccati_def]
    have h1 : Q = ∑ σ : Fin 1 → Bool, (bernoulliPrefixProb p σ : 𝕜) • Q := by
      rw [← Finset.sum_smul, ← map_sum (algebraMap ℝ 𝕜), sum_bernoulliPrefixProb p 1,
        map_one, one_smul]
    conv_lhs => rw [h1]
    rw [le_iff, ← Finset.sum_sub_distrib]; refine posSemidef_sum _ fun σ _ ↦ ?_
    rw [← smul_sub, intermittentRiccati_succ]
    exact (le_iff.mp (noise_le_intermittentKalmanStep A C Q hS₀.posSemidef hR _)).smul
      (ofReal_nonneg_rclike (bernoulliPrefixProb_nonneg hp σ))
  have hS0_le : expectedIntermittentRiccati A C Q S₀ R p 0 ≤
      ((max 1 (s_hi / q_lo) : ℝ) : 𝕜) • expectedIntermittentRiccati A C Q S₀ R p 1 := by
    rw [expectedIntermittentRiccati_zero]
    have h1 : S₀ ≤ ((s_hi / q_lo : ℝ) : 𝕜) • Q := by
      have hq : ((s_hi / q_lo : ℝ) : 𝕜) • ((q_lo : 𝕜) • (1 : Matrix n n 𝕜)) ≤
          ((s_hi / q_lo : ℝ) : 𝕜) • Q := by
        rw [le_iff, ← smul_sub]
        exact (le_iff.mp hQ_lo).smul (ofReal_nonneg_rclike (div_pos hs_hi hq_lo).le)
      rw [smul_smul, ← RCLike.ofReal_mul, div_mul_cancel₀ _ hq_lo.ne'] at hq
      exact hS_hi.trans hq
    have h2 : ((s_hi / q_lo : ℝ) : 𝕜) • Q ≤
        ((max 1 (s_hi / q_lo) : ℝ) : 𝕜) • expectedIntermittentRiccati A C Q S₀ R p 1 := by
      have hm1 : ((s_hi / q_lo : ℝ) : 𝕜) • Q ≤ ((max 1 (s_hi / q_lo) : ℝ) : 𝕜) • Q := by
        rw [le_iff, ← sub_smul, ← RCLike.ofReal_sub]
        exact hQ.posSemidef.smul (ofReal_nonneg_rclike (sub_nonneg.mpr (le_max_right _ _)))
      have hm2 : ((max 1 (s_hi / q_lo) : ℝ) : 𝕜) • Q ≤
          ((max 1 (s_hi / q_lo) : ℝ) : 𝕜) • expectedIntermittentRiccati A C Q S₀ R p 1 := by
        rw [le_iff, ← smul_sub]; exact (le_iff.mp hQ_le_E1).smul (ofReal_nonneg_rclike
          (le_trans zero_le_one (le_max_left _ _)))
      exact hm1.trans hm2
    exact h1.trans h2
  have h_upper_succ : IsInfiniteGramianInvIntegrable A C p →
      ∀ k : ℕ, expectedIntermittentRiccati A C Q S₀ R p (k + 1) ≤
        ((α_hi * max 1 β : ℝ) : 𝕜) • expectedInfiniteGramianInv A C p := by
    rintro ⟨hae_pd, hG_inv_int⟩ k
    have hpt : ∀ᵐ γ ∂μ, (diagWN lam C k γ)⁻¹ ≤ ((max 1 β : ℝ) : 𝕜) • (G γ)⁻¹ := by
      filter_upwards [hae_pd] with γ hGγ
      have hc_pos : 0 < min 1 β⁻¹ := lt_min zero_lt_one (inv_pos.mpr hβ_pos)
      have hinv := inv_le_inv_of_posDef (hGγ.smul (ofReal_pos_rclike hc_pos)) (hWN_lower k γ)
      have hc_inv : min 1 β⁻¹ * max 1 β = 1 := by
        by_cases hβ1 : 1 ≤ β
        · rw [min_eq_right (inv_le_one_of_one_le₀ hβ1), max_eq_right hβ1,
            inv_mul_cancel₀ hβ_pos.ne']
        · have hβlt : β < 1 := lt_of_not_ge hβ1
          rw [min_eq_left (one_le_inv₀ hβ_pos |>.mpr hβlt.le), max_eq_left hβlt.le, mul_one]
      have hsm : (((min 1 β⁻¹ : ℝ) : 𝕜) • G γ)⁻¹ = ((max 1 β : ℝ) : 𝕜) • (G γ)⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hGγ.isUnit
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← RCLike.ofReal_mul, hc_inv,
          RCLike.ofReal_one, one_smul, mul_nonsing_inv _ hdet]
      rwa [hsm] at hinv
    let S_max := smulRCLikeCLM n 𝕜 (max 1 β)
    have hS_max_eq : ∫ γ, ((max 1 β : ℝ) : 𝕜) • (G γ)⁻¹ ∂μ =
        ((max 1 β : ℝ) : 𝕜) • expectedInfiniteGramianInv A C p := by
      dsimp only [G]; rw [expectedInfiniteGramianInv]; exact S_max.integral_comp_comm hG_inv_int
    have hWN_upper : ∫ γ, (diagWN lam C k γ)⁻¹ ∂μ ≤
        ((max 1 β : ℝ) : 𝕜) • expectedInfiniteGramianInv A C p :=
      hS_max_eq ▸ integral_le_of_ae_le (hW_N_int k) (S_max.integrable_comp hG_inv_int) hpt
    have h2 : (α_hi : 𝕜) • (∫ γ, (diagWN lam C k γ)⁻¹ ∂μ) ≤
        ((α_hi * max 1 β : ℝ) : 𝕜) • expectedInfiniteGramianInv A C p := by
      rw [RCLike.ofReal_mul, ← smul_smul, le_iff, ← smul_sub]
      exact (le_iff.mp hWN_upper).smul (ofReal_nonneg_rclike hα_hi.le)
    exact (hP_sandwich k).2.trans h2
  let c_hi : ℝ := max 1 (s_hi / q_lo) * (α_hi * max 1 β)
  have hc_hi_pos : 0 < c_hi := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (mul_pos hα_hi (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  have h_upper_all : IsInfiniteGramianInvIntegrable A C p →
      ∀ k : ℕ, expectedIntermittentRiccati A C Q S₀ R p k ≤
        (c_hi : 𝕜) • expectedInfiniteGramianInv A C p := fun hint k ↦ by
    have hE_psd := posSemidef_integral hint.2 (hint.1.mono fun _ h ↦ h.inv.posSemidef)
    cases k with
    | zero =>
      have h1 : ((max 1 (s_hi / q_lo) : ℝ) : 𝕜) • expectedIntermittentRiccati A C Q S₀ R p 1 ≤
          (c_hi : 𝕜) • expectedInfiniteGramianInv A C p := by
        dsimp only [c_hi]; rw [RCLike.ofReal_mul, ← smul_smul, le_iff, ← smul_sub]
        exact (le_iff.mp (h_upper_succ hint 0)).smul
          (ofReal_nonneg_rclike (le_trans zero_le_one (le_max_left _ _)))
      exact hS0_le.trans h1
    | succ k' =>
      have hle_c : α_hi * max 1 β ≤ c_hi :=
        le_mul_of_one_le_left (mul_pos hα_hi (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).le
          (le_max_left _ _)
      refine (h_upper_succ hint k').trans ?_
      rw [le_iff, ← sub_smul, ← RCLike.ofReal_sub]
      exact hE_psd.smul (ofReal_nonneg_rclike (sub_nonneg.mpr hle_c))
  have h_lower_given_int : IsInfiniteGramianInvIntegrable A C p →
      ∀ M : Matrix n n 𝕜,
        (∀ k : ℕ, expectedIntermittentRiccati A C Q S₀ R p k ≤ M) →
          (α_lo : 𝕜) • expectedInfiniteGramianInv A C p ≤ M := by
    rintro ⟨hae_pd, hG_inv_int⟩ M hM
    have h_dom : ∀ k, ∀ᵐ γ ∂μ, ‖(G γ + diagDelta lam k)⁻¹‖ ≤ RCLike.re ((G γ)⁻¹).trace :=
      fun k ↦ by
        filter_upwards [hae_pd] with γ hGγ
        have htr_le := re_trace_le_of_le (inv_le_inv_of_posDef hGγ
          (le_add_of_nonneg_right (hΔ_pd k).posSemidef.nonneg))
        rw [Matrix.norm_le_iff (re_trace_nonneg_of_posSemidef hGγ.inv.posSemidef)]
        intro a b
        exact (entry_norm_le_re_trace_of_posSemidef
          (hG_plus_Δ_pd k γ).inv.posSemidef a b).trans htr_le
    have hG_tr_int : Integrable (fun γ ↦ RCLike.re ((G γ)⁻¹).trace) μ :=
      RCLike.reCLM.integrable_comp
        ((traceLinearMap n 𝕜 𝕜).toContinuousLinearMap.integrable_comp hG_inv_int)
    have h_lim : ∀ᵐ γ ∂μ, Tendsto (fun k ↦ (G γ + diagDelta lam k)⁻¹) atTop (𝓝 (G γ)⁻¹) := by
      filter_upwards [hae_pd] with γ hGγ
      have hcont : ContinuousAt (Inv.inv : Matrix n n 𝕜 → Matrix n n 𝕜) (G γ) := by
        apply continuousAt_matrix_inv (G γ); rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp hGγ.isUnit |>.ne_zero)
      have h_dd : Tendsto (diagDelta lam) atTop (𝓝 0) :=
        tendsto_diagonal_inv_pow_conj_mul_self hunst
      have hadd : Tendsto (fun k ↦ G γ + diagDelta lam k) atTop (𝓝 (G γ)) := by
        simpa only [add_zero] using Tendsto.add (tendsto_const_nhds (x := G γ)) h_dd
      exact hcont.tendsto.comp hadd
    have h_tend_int : Tendsto (fun k ↦ ∫ γ, (G γ + diagDelta lam k)⁻¹ ∂μ) atTop
        (𝓝 (expectedInfiniteGramianInv A C p)) :=
      tendsto_integral_of_dominated_convergence (fun γ ↦ RCLike.re ((G γ)⁻¹).trace)
        (fun k ↦ matrix_aestronglyMeasurable (hGΔ_inv_meas k)) hG_tr_int h_dom h_lim
    let S_lo := smulRCLikeCLM n 𝕜 α_lo
    have h_tendsto_smul : Tendsto (fun k ↦ (α_lo : 𝕜) • (∫ γ, (G γ + diagDelta lam k)⁻¹ ∂μ)) atTop
        (𝓝 ((α_lo : 𝕜) • expectedInfiniteGramianInv A C p)) :=
      S_lo.continuous.continuousAt.tendsto.comp h_tend_int
    refine isClosed_Iic.mem_of_tendsto h_tendsto_smul (Eventually.of_forall fun k ↦ ?_)
    have h1 := integral_le_of_ae_le (hGΔ_int k) (hW_N_int k) (Eventually.of_forall (h_inv_le_WN k))
    have h2 : (α_lo : 𝕜) • (∫ γ, (G γ + diagDelta lam k)⁻¹ ∂μ) ≤
        (α_lo : 𝕜) • (∫ γ, (diagWN lam C k γ)⁻¹ ∂μ) := by
      rw [le_iff, ← smul_sub]; exact (le_iff.mp h1).smul (ofReal_nonneg_rclike hα_lo.le)
    exact (h2.trans (hP_sandwich k).1).trans (hM (k + 1))
  exact ⟨⟨fun ⟨_, hM⟩ ↦ uniformbound_diag_ae_pd_of_bound hunst C hQ hS₀ hR hp hM,
      fun hint ↦ ⟨(c_hi : 𝕜) • expectedInfiniteGramianInv A C p, h_upper_all hint⟩⟩,
    fun hint ↦ ⟨α_lo, hα_lo, c_hi, hc_hi_pos, h_upper_all hint, h_lower_given_int hint⟩⟩

private def mulLRCLM {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] (L R : Matrix n n 𝕜) :
    Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 where
  toFun M := L * M * R
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

/-- **Uniform expected Riccati equivalence and sandwich for complex-diagonalizable systems**:
for `A = T diag(λ) T⁻¹` with `‖λ_i‖ > 1`, `Q, S₀, R > 0`, and `p ∈ [0, 1]`, uniform boundedness
of `k ↦ \mathbb{E}[P_k]` is equivalent to almost-sure invertibility and Bochner integrability of
`(\sum_{i=1}^\infty \gamma_i A^{-iH} C^H C A^{-i})^{-1}`, with positive scalar lower and upper
bounds across all `k : ℕ`. -/
theorem theorem_uniformbound {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A T : Matrix n n ℂ} {lam : n → ℂ} (hT : IsUnit T) (hdiag : A = T * diagonal lam * T⁻¹)
    (hunst : ∀ i, 1 < ‖lam i‖) (C : Matrix m n ℂ) {Q S₀ : Matrix n n ℂ} {R : Matrix m m ℂ}
    (hQ : Q.PosDef) (hS₀ : S₀.PosDef) (hR : R.PosDef) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ((∃ M : Matrix n n ℂ, ∀ k : ℕ, expectedIntermittentRiccati A C Q S₀ R p k ≤ M) ↔
      IsInfiniteGramianInvIntegrable A C p) ∧
    (IsInfiniteGramianInvIntegrable A C p →
      ∃ α_lo > (0 : ℝ), ∃ α_hi > (0 : ℝ),
        (∀ k : ℕ, expectedIntermittentRiccati A C Q S₀ R p k ≤
          (α_hi : ℂ) • expectedInfiniteGramianInv A C p) ∧
        (∀ M : Matrix n n ℂ,
          (∀ k : ℕ, expectedIntermittentRiccati A C Q S₀ R p k ≤ M) →
            (α_lo : ℂ) • expectedInfiniteGramianInv A C p ≤ M)) := by
  open scoped Matrix.Norms.Elementwise Papers.arxiv_1005_2442 in
  have hTdet := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hT_inv : IsUnit T⁻¹ := isUnit_nonsing_inv_iff.mpr hT
  have hA_conj : T⁻¹ * A * T = diagonal lam := by
    rw [hdiag]
    calc T⁻¹ * (T * diagonal lam * T⁻¹) * T
        = (T⁻¹ * T) * diagonal lam * (T⁻¹ * T) := by simp only [Matrix.mul_assoc]
      _ = diagonal lam := by rw [nonsing_inv_mul T hTdet, Matrix.one_mul, Matrix.mul_one]
  have hD : IsUnit (diagonal lam) := isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦
    Ne.isUnit (norm_pos_iff.mp (by linarith [hunst i])))
  have hA : IsUnit A := by rw [hdiag]; exact (hT.mul hD).mul hT_inv
  have hQ' : (T⁻¹ * Q * (T⁻¹)ᴴ).PosDef :=
    hQ.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hT_inv)
  have hS₀' : (T⁻¹ * S₀ * (T⁻¹)ᴴ).PosDef :=
    hS₀.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hT_inv)
  have hconj_exp : ∀ k, expectedIntermittentRiccati (diagonal lam) (C * T)
      (T⁻¹ * Q * (T⁻¹)ᴴ) (T⁻¹ * S₀ * (T⁻¹)ᴴ) R p k =
      T⁻¹ * expectedIntermittentRiccati A C Q S₀ R p k * (T⁻¹)ᴴ := fun k ↦ by
    rw [← hA_conj]; exact expectedIntermittentRiccati_conj A C Q S₀ R hT p k
  have h_sum_A : Summable (fun k : ℕ ↦ infiniteGramianTerm A C k) := by
    have hD_sum := summable_infiniteGramianTerm_of_diagonal hunst (C * T)
    have hDdet := (Matrix.isUnit_iff_isUnit_det (diagonal lam)).mp hD
    have h1 : A⁻¹ = T * (diagonal lam)⁻¹ * T⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_; rw [hdiag]
      calc (T * diagonal lam * T⁻¹) * (T * (diagonal lam)⁻¹ * T⁻¹)
          = T * (diagonal lam * ((T⁻¹ * T) * (diagonal lam)⁻¹)) * T⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [nonsing_inv_mul T hTdet, Matrix.one_mul, mul_nonsing_inv _ hDdet,
            Matrix.mul_one, mul_nonsing_inv T hTdet]
    have hpow : ∀ k : ℕ, A⁻¹ ^ (k + 1) = T * (diagonal lam)⁻¹ ^ (k + 1) * T⁻¹ := fun k ↦ by
      induction (k + 1) with
      | zero => simp [mul_nonsing_inv T hTdet]
      | succ m ih =>
        rw [pow_succ, ih, h1]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc T⁻¹ T, nonsing_inv_mul T hTdet, Matrix.one_mul,
          ← Matrix.mul_assoc ((diagonal lam)⁻¹ ^ m), ← pow_succ]
    have hterm_A : ∀ k : ℕ, infiniteGramianTerm A C k =
        mulLRCLM (T⁻¹)ᴴ T⁻¹ (infiniteGramianTerm (diagonal lam) (C * T) k) := fun k ↦ by
      rw [infiniteGramianTerm_def, infiniteGramianTerm_def, hpow k, conjTranspose_mul,
        conjTranspose_mul, conjTranspose_mul]
      simp only [mulLRCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mul_assoc]
    rw [funext hterm_A]; exact (mulLRCLM (T⁻¹)ᴴ T⁻¹).summable hD_sum
  have hG_conj : ∀ γ, infiniteIntermittentGramian (diagonal lam) (C * T) γ =
      Tᴴ * infiniteIntermittentGramian A C γ * T := fun γ ↦ by
    rw [← hA_conj]; exact infiniteIntermittentGramian_conj hA hT C h_sum_A γ
  have hTh1 : Tᴴ * (T⁻¹)ᴴ = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_one] using
      congrArg conjTranspose (nonsing_inv_mul T hTdet)
  have hTh2 : (T⁻¹)ᴴ * Tᴴ = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_one] using
      congrArg conjTranspose (mul_nonsing_inv T hTdet)
  have hG_inv_conj : ∀ γ, (infiniteIntermittentGramian A C γ).PosDef →
      (infiniteIntermittentGramian (diagonal lam) (C * T) γ)⁻¹ =
        T⁻¹ * (infiniteIntermittentGramian A C γ)⁻¹ * (T⁻¹)ᴴ := fun γ hG ↦ by
    rw [hG_conj γ]; refine Matrix.inv_eq_right_inv ?_
    have hGdet := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
    calc (Tᴴ * infiniteIntermittentGramian A C γ * T) *
          (T⁻¹ * (infiniteIntermittentGramian A C γ)⁻¹ * (T⁻¹)ᴴ)
        = Tᴴ * (infiniteIntermittentGramian A C γ * ((T * T⁻¹) *
            (infiniteIntermittentGramian A C γ)⁻¹)) * (T⁻¹)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv T hTdet, Matrix.one_mul, mul_nonsing_inv _ hGdet,
          Matrix.mul_one, hTh1]
  have hI_equiv : IsInfiniteGramianInvIntegrable A C p ↔
      IsInfiniteGramianInvIntegrable (diagonal lam) (C * T) p := by
    have hpd_iff : ∀ γ, (infiniteIntermittentGramian A C γ).PosDef ↔
        (infiniteIntermittentGramian (diagonal lam) (C * T) γ).PosDef := fun γ ↦ by
      rw [hG_conj γ]
      simpa only [star_eq_conjTranspose] using hT.posDef_star_left_conjugate_iff.symm
    constructor
    · rintro ⟨hae_pd, hint⟩
      refine ⟨hae_pd.mono fun γ hγ ↦ (hpd_iff γ).mp hγ,
        ((mulLRCLM T⁻¹ (T⁻¹)ᴴ).integrable_comp hint).congr ?_⟩
      filter_upwards [hae_pd] with γ hγ; exact (hG_inv_conj γ hγ).symm
    · rintro ⟨hae_pd, hint⟩
      have hae_pd_A : ∀ᵐ γ ∂bernoulliSeqMeasure p, (infiniteIntermittentGramian A C γ).PosDef :=
        hae_pd.mono fun γ hγ ↦ (hpd_iff γ).mpr hγ
      refine ⟨hae_pd_A, ((mulLRCLM T Tᴴ).integrable_comp hint).congr ?_⟩
      filter_upwards [hae_pd_A] with γ hγ
      change T * (infiniteIntermittentGramian (diagonal lam) (C * T) γ)⁻¹ * Tᴴ = _
      rw [hG_inv_conj γ hγ]
      calc T * (T⁻¹ * (infiniteIntermittentGramian A C γ)⁻¹ * (T⁻¹)ᴴ) * Tᴴ
          = (T * T⁻¹) * (infiniteIntermittentGramian A C γ)⁻¹ * ((T⁻¹)ᴴ * Tᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = (infiniteIntermittentGramian A C γ)⁻¹ := by
            rw [mul_nonsing_inv T hTdet, hTh2, Matrix.one_mul, Matrix.mul_one]
  have hE_conj : IsInfiniteGramianInvIntegrable A C p →
      expectedInfiniteGramianInv (diagonal lam) (C * T) p =
        T⁻¹ * expectedInfiniteGramianInv A C p * (T⁻¹)ᴴ := fun hI ↦ by
    rw [expectedInfiniteGramianInv, expectedInfiniteGramianInv]
    have hcomp := (mulLRCLM T⁻¹ (T⁻¹)ᴴ).integral_comp_comm hI.2
    change ∫ γ, T⁻¹ * (infiniteIntermittentGramian A C γ)⁻¹ * (T⁻¹)ᴴ ∂bernoulliSeqMeasure p =
      T⁻¹ * (∫ γ, (infiniteIntermittentGramian A C γ)⁻¹ ∂bernoulliSeqMeasure p) * (T⁻¹)ᴴ at hcomp
    rw [← hcomp]; exact integral_congr_ae (hI.1.mono fun γ hγ ↦ hG_inv_conj γ hγ)
  have h_conj_le_iff : ∀ {X Y : Matrix n n ℂ},
      X ≤ Y ↔ T⁻¹ * X * (T⁻¹)ᴴ ≤ T⁻¹ * Y * (T⁻¹)ᴴ := fun {X Y} ↦ by
    rw [le_iff, le_iff, show T⁻¹ * Y * (T⁻¹)ᴴ - T⁻¹ * X * (T⁻¹)ᴴ =
        T⁻¹ * (Y - X) * (T⁻¹)ᴴ by simp only [Matrix.mul_sub, Matrix.sub_mul]]
    refine ⟨fun h ↦ h.mul_mul_conjTranspose_same T⁻¹, fun h ↦ ?_⟩
    have h1 := h.mul_mul_conjTranspose_same T
    have ha : T * (T⁻¹ * (Y - X) * (T⁻¹)ᴴ) * Tᴴ =
        (T * T⁻¹) * (Y - X) * ((T⁻¹)ᴴ * Tᴴ) := by simp only [Matrix.mul_assoc]
    rwa [ha, mul_nonsing_inv T hTdet, hTh2, Matrix.one_mul, Matrix.mul_one] at h1
  have hD_thm := theorem_uniformbound_diagonal hunst (C * T) hQ' hS₀' hR hp
  constructor
  · rw [hI_equiv, ← hD_thm.1]
    constructor
    · rintro ⟨M, hM⟩; exact ⟨T⁻¹ * M * (T⁻¹)ᴴ, fun k ↦ (hconj_exp k).symm ▸ h_conj_le_iff.mp (hM k)⟩
    · rintro ⟨M', hM'⟩; refine ⟨T * M' * Tᴴ, fun k ↦ ?_⟩
      rw [h_conj_le_iff, show T⁻¹ * (T * M' * Tᴴ) * (T⁻¹)ᴴ = (T⁻¹ * T) * M' * (Tᴴ * (T⁻¹)ᴴ) by
        simp only [Matrix.mul_assoc], nonsing_inv_mul T hTdet, hTh1, Matrix.one_mul,
        Matrix.mul_one, ← hconj_exp k]; exact hM' k
  · intro hI
    obtain ⟨α_lo, hα_lo, α_hi, hα_hi, h_upper, h_lower⟩ := hD_thm.2 (hI_equiv.mp hI)
    refine ⟨α_lo, hα_lo, α_hi, hα_hi, fun k ↦ ?_, fun M hM ↦ ?_⟩
    · rw [h_conj_le_iff, ← hconj_exp k, Matrix.mul_smul, Matrix.smul_mul, ← hE_conj hI]
      exact h_upper k
    · rw [h_conj_le_iff, Matrix.mul_smul, Matrix.smul_mul, ← hE_conj hI]
      exact h_lower (T⁻¹ * M * (T⁻¹)ᴴ) fun k ↦ (hconj_exp k).symm ▸ h_conj_le_iff.mp (hM k)
end InfiniteGramian
end Papers.arxiv_1005_2442
