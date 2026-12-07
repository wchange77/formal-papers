module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Evangelista, Elena Morotti, Elena
   Loli Piccolomini, James Nagy, "Ambiguity in solving imaging inverse problems with deep
   learning based operators", arXiv:2305.19774 (v1), https://arxiv.org/abs/2305.19774. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import Papers.arxiv_2305_19774.Defs

/-!
# Reconstructors, Accuracy, and Skip-Connected Neural Networks

This module proves the results of Section 1 and Sections 2.1–2.3 of `arXiv:2305.19774v1`:

1. **Variational existence and normalized image domain** (`introduction.tex`):
   `exists_isVariationalMinimizer_of_isCompact` (`\eqref{eq:regularized_problem}`) and compactness,
   convexity, and connectedness of `[0, 1]^n` (`normalizedImageDomain`).
2. **Moore–Penrose orthogonal projections and corrupted image domains** (`reconstructors.tex`,
   Definition 2.1):
   `metricInfDist_range_eq_norm_moorePenrose_residual`,
   `mem_corruptedImages_iff_exists_noisyObservation`, `corruptedImages_zero`, and
   `corruptedImages_eq_empty_of_neg`, built on `TauCeti.Analysis.InnerProductSpace.MoorePenrose`
   and `PaperLib.Analysis.InnerProductSpace.SmallestSingularValue`.
3. **Accuracy on compact domains** (`reconstructors.tex`, Definition 2.2 `\eqref{eq:accuracy}`):
   `isAccurateReconstructor_of_isCompact` and `exists_mem_reconstructingError_eq_accuracyMeasure`.
4. **Skip-connected neural network regularity** (`reconstructors.tex`, Definition 2.3):
   `continuous_nnReconstructor`, `isReconstructor_nnReconstructor`,
   `isReconstructorOn_nnReconstructor`, `lipschitzWith_nnReconstructor`, and a non-degenerate
   depth-2 skip-network witness `exists_nontrivial_skipArchitecture_finTwo`.

Stability definitions, stability bounds, and Theorem 2.1
live in `Papers/arxiv_2305_19774/{StabilityDefs,StabilityBounds,TradeOff}.lean`.

## Main declarations

* `Papers.arxiv_2305_19774.exists_isVariationalMinimizer_of_isCompact`,
  `Papers.arxiv_2305_19774.isCompact_normalizedImageDomain`,
  `Papers.arxiv_2305_19774.convex_normalizedImageDomain`,
  `Papers.arxiv_2305_19774.isConnected_normalizedImageDomain`.
* `Papers.arxiv_2305_19774.norm_moorePenroseInverse_apply_le`,
  `Papers.arxiv_2305_19774.norm_moorePenroseInverse_apply_eq_of_mem_orthogonal_ker`,
  `Papers.arxiv_2305_19774.metricInfDist_range_eq_norm_moorePenrose_residual`,
  `Papers.arxiv_2305_19774.mem_corruptedImages_iff_exists_noisyObservation`,
  `Papers.arxiv_2305_19774.isAccurateReconstructor_of_isCompact`.
* `Papers.arxiv_2305_19774.continuous_nnReconstructor`,
  `Papers.arxiv_2305_19774.isReconstructor_nnReconstructor`,
  `Papers.arxiv_2305_19774.isReconstructorOn_nnReconstructor`,
  `Papers.arxiv_2305_19774.lipschitzWith_nnReconstructor`,
  `Papers.arxiv_2305_19774.exists_nontrivial_skipArchitecture_finTwo`.

## Source correspondence

* `introduction.tex`: `\eqref{eq:regularized_problem}` (lines
  36–40) and domain compactness/connectedness (line 14).
* `reconstructors.tex`: Definitions 2.1–2.3 and Equations (2)–(5).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2305_19774

/-! ### Section 1: Variational existence and normalized image domains -/

section IntroductionTheorems

variable {n : ℕ}

/-- On any nonempty compact ground-truth image set `X ⊆ ℝ^n`, a continuous data-fidelity
functional `x ↦ F(K x, y^δ)` and continuous regularizer `R` admit a variational minimizer
`x^* ∈ X`. -/
theorem exists_isVariationalMinimizer_of_isCompact {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX_compact : IsCompact X) (hX_nonempty : X.Nonempty)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {R : EuclideanSpace ℝ (Fin n) → ℝ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (y_delta : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (hF : Continuous (fun z ↦ F z y_delta)) (hR : Continuous R) :
    ∃ x_star, IsVariationalMinimizer X F R K y_delta lam x_star := by
  have hcont : ContinuousOn (variationalObjective F R K y_delta lam) X := by
    refine Continuous.continuousOn ?_
    have hfun : variationalObjective F R K y_delta lam = fun x ↦ F (K x) y_delta + lam * R x :=
      funext (variationalObjective_def F R K y_delta lam)
    rw [hfun]
    exact (hF.comp K.continuous_of_finiteDimensional).add (continuous_const.mul hR)
  obtain ⟨x_star, hx_star, hmin⟩ := hX_compact.exists_isMinOn hX_nonempty hcont
  refine ⟨x_star, isVariationalMinimizer_iff.mpr ⟨hx_star, fun x hx ↦ hmin hx⟩⟩

/-- The normalized grayscale image domain `[0, 1]^n` is nonempty. -/
theorem nonempty_normalizedImageDomain (n : ℕ) : (normalizedImageDomain n).Nonempty :=
  ⟨0, mem_normalizedImageDomain_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- The normalized grayscale image domain `[0, 1]^n` is convex. -/
theorem convex_normalizedImageDomain (n : ℕ) : Convex ℝ (normalizedImageDomain n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_normalizedImageDomain_iff] at hx hy ⊢
  intro i
  exact convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab

/-- The normalized grayscale image domain `[0, 1]^n` is connected. -/
theorem isConnected_normalizedImageDomain (n : ℕ) : IsConnected (normalizedImageDomain n) :=
  (convex_normalizedImageDomain n).isConnected (nonempty_normalizedImageDomain n)

/-- The normalized grayscale image domain `[0, 1]^n` is compact. -/
theorem isCompact_normalizedImageDomain (n : ℕ) : IsCompact (normalizedImageDomain n) := by
  let cube : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hcube : IsCompact cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : normalizedImageDomain n = WithLp.toLp 2 '' cube := by
    ext x
    simp only [mem_normalizedImageDomain_iff, Set.mem_image, cube, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    constructor
    · intro hx
      exact ⟨x.ofLp, hx, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact hv
  rw [heq]
  exact hcube.image (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))

end IntroductionTheorems

/-! ### Section 2.1: Moore–Penrose projections and corrupted image domains -/

section CorruptedImageTheorems

variable {n : ℕ}

/-- The orthogonal projection `K(K† y)` minimizes the Euclidean distance `‖z - y‖` over all
`z ∈ LinearMap.range K`. -/
theorem norm_moorePenrose_residual_le
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖K (K.moorePenroseInverse y) - y‖ ≤ ‖K x - y‖ :=
  (ContinuousLinearMap.isLeastSquaresSol_iff.mp
    (K.toContinuousLinearMap.isLeastSquaresSol_moorePenroseInverse y)) x

/-- **Contractive projection bound for the Moore–Penrose pseudoinverse.**
`‖K†(K v)‖ ≤ ‖v‖` for every `v : EuclideanSpace ℝ (Fin n)`. -/
theorem norm_moorePenroseInverse_apply_le
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖K.moorePenroseInverse (K v)‖ ≤ ‖v‖ := by
  refine K.toContinuousLinearMap.norm_moorePenroseInverse_le_of_isLeastSquaresSol ?_
  rw [ContinuousLinearMap.isLeastSquaresSol_iff]
  intro z
  change ‖K v - K v‖ ≤ ‖K z - K v‖
  rw [sub_self, norm_zero]
  exact norm_nonneg _

/-- On `(LinearMap.ker K)ᗮ`, `K† ∘ₗ K` acts as the identity and preserves norms:
`‖K†(K v)‖ = ‖v‖`. -/
theorem norm_moorePenroseInverse_apply_eq_of_mem_orthogonal_ker
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ (LinearMap.ker K)ᗮ) :
    ‖K.moorePenroseInverse (K v)‖ = ‖v‖ := by
  have hleast : K.toContinuousLinearMap.IsLeastSquaresSol (K v) v := by
    rw [ContinuousLinearMap.isLeastSquaresSol_iff]
    intro z
    change ‖K v - K v‖ ≤ ‖K z - K v‖
    rw [sub_self, norm_zero]
    exact norm_nonneg _
  have hv_eq : v = K.moorePenroseInverse (K v) :=
    K.toContinuousLinearMap.eq_moorePenroseInverse_of_isLeastSquaresSol_of_mem_ker_orthogonal
      hleast hv
  exact congrArg norm hv_eq.symm

/-- The canonical metric infimum distance `Metric.infDist y^δ (LinearMap.range K)` equals the
residual norm `‖K(K† y^δ) - y^δ‖` of the Moore–Penrose orthogonal projection onto `Rg(K)`. -/
theorem metricInfDist_range_eq_norm_moorePenrose_residual
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (y_delta : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist y_delta (LinearMap.range K : Set (EuclideanSpace ℝ (Fin n))) =
      ‖K (K.moorePenroseInverse y_delta) - y_delta‖ := by
  have hne : (LinearMap.range K : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    ⟨0, 0, map_zero K⟩
  rw [Metric.infDist_eq_iInf]
  apply le_antisymm
  · refine ciInf_le ⟨0, fun _ ⟨y, hy⟩ ↦ hy ▸ dist_nonneg⟩
      ⟨K (K.moorePenroseInverse y_delta), K.moorePenroseInverse y_delta, rfl⟩ |>.trans_eq ?_
    rw [dist_eq_norm']
  · refine le_ciInf fun ⟨y, hy⟩ ↦ ?_
    rcases hy with ⟨x, rfl⟩
    rw [dist_eq_norm']
    exact norm_moorePenrose_residual_le K x y_delta

/-- The distance from `y^δ` to `Rg(K)` is bounded above by `‖K x - y^δ‖` for any `x ∈ ℝ^n`. -/
theorem metricInfDist_range_le_of_mem_range
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x y_delta : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist y_delta (LinearMap.range K : Set (EuclideanSpace ℝ (Fin n))) ≤
      ‖K x - y_delta‖ := by
  rw [metricInfDist_range_eq_norm_moorePenrose_residual]
  exact norm_moorePenrose_residual_le K x y_delta

/-- The metric distance from any `K x ∈ Rg(K)` to `LinearMap.range K` equals `0`. -/
theorem metricInfDist_range_apply_self
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist (K x) (LinearMap.range K : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  rw [metricInfDist_range_eq_norm_moorePenrose_residual,
    K.isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply x, sub_self, norm_zero]

/-- An image `y^δ` belongs to `Y^δ` if and only if it can be decomposed as `y^δ = K x + e` with
`‖e‖ ≤ δ`. -/
theorem mem_corruptedImages_iff_exists_noisyObservation
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (y_delta : EuclideanSpace ℝ (Fin n)) :
    y_delta ∈ corruptedImages K δ ↔
      ∃ x e : EuclideanSpace ℝ (Fin n), ‖e‖ ≤ δ ∧ y_delta = noisyObservation K x e := by
  rw [mem_corruptedImages_iff, metricInfDist_range_eq_norm_moorePenrose_residual]
  constructor
  · intro h
    refine ⟨K.moorePenroseInverse y_delta, y_delta - K (K.moorePenroseInverse y_delta), ?_, ?_⟩
    · rwa [norm_sub_rev]
    · simp [noisyObservation_def]
  · rintro ⟨x, e, he, rfl⟩
    have hsub : K x - noisyObservation K x e = -e := by
      simp [noisyObservation_def]
    calc ‖K (K.moorePenroseInverse (noisyObservation K x e)) - noisyObservation K x e‖
        ≤ ‖K x - noisyObservation K x e‖ :=
          norm_moorePenrose_residual_le K x (noisyObservation K x e)
      _ = ‖e‖ := by rw [hsub, norm_neg]
      _ ≤ δ := he

/-- Every noisy observation `y^δ = K x^{gt} + e` with `‖e‖ ≤ δ` belongs to `Y^δ`. -/
theorem noisyObservation_mem_corruptedImages
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x_gt : EuclideanSpace ℝ (Fin n)) {e : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (he : ‖e‖ ≤ δ) :
    noisyObservation K x_gt e ∈ corruptedImages K δ :=
  (mem_corruptedImages_iff_exists_noisyObservation K δ _).mpr ⟨x_gt, e, he, rfl⟩

/-- At noise level `δ = 0`, the corrupted image domain `Y^0` coincides with `Rg(K)`. -/
@[simp, grind =]
theorem corruptedImages_zero (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    corruptedImages K 0 = (LinearMap.range K : Set (EuclideanSpace ℝ (Fin n))) := by
  ext y
  rw [mem_corruptedImages_iff_exists_noisyObservation, SetLike.mem_coe, LinearMap.mem_range]
  constructor
  · rintro ⟨x, e, he, rfl⟩
    have he0 : e = 0 := norm_le_zero_iff.mp he
    exact ⟨x, by simp [noisyObservation_def, he0]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, 0, by simp, by simp⟩

/-- Monotonicity of `Y^δ` in the noise threshold `δ`. -/
theorem corruptedImages_mono (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    corruptedImages K δ₁ ⊆ corruptedImages K δ₂ :=
  fun _ hy ↦ mem_corruptedImages_iff.mpr (le_trans (mem_corruptedImages_iff.mp hy) hδ)

/-- For strictly negative noise threshold `δ < 0`, `corruptedImages K δ = ∅`. -/
@[simp, grind =]
theorem corruptedImages_eq_empty_of_neg
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : δ < 0) :
    corruptedImages K δ = ∅ := by
  ext y_delta
  simp only [mem_corruptedImages_iff, Set.mem_empty_iff_false, iff_false, not_le]
  exact lt_of_lt_of_le hδ Metric.infDist_nonneg

end CorruptedImageTheorems

/-! ### Section 2.2: Accuracy on compact image domains -/

section AccuracyTheorems

variable {n : ℕ}

/-- On any compact ground-truth image set `X ⊆ ℝ^n`, the noiseless error image
`{E_ψ(x^{gt}, K x^{gt}) | x^{gt} ∈ X}` of a continuous reconstructor `ψ` is bounded above. -/
theorem bddAbove_noiselessError_image_of_isCompact
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X)
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hψ : Continuous ψ) :
    BddAbove ((fun x_gt ↦ reconstructingError ψ x_gt (K x_gt)) '' X) := by
  have hcont : Continuous (fun x_gt ↦ reconstructingError ψ x_gt (K x_gt)) := by
    have hfun : (fun x_gt ↦ reconstructingError ψ x_gt (K x_gt)) =
        fun x_gt ↦ ‖ψ (K x_gt) - x_gt‖ :=
      funext fun x_gt ↦ reconstructingError_def ψ x_gt (K x_gt)
    rw [hfun]
    exact ((hψ.comp K.continuous_of_finiteDimensional).sub continuous_id).norm
  exact (hX.image hcont).bddAbove

/-- Every continuous reconstructor `ψ : ℝ^n → ℝ^n` is `η⁻¹`-accurate on a compact domain `X`
with `η = accuracyMeasure X K ψ`. -/
theorem isAccurateReconstructor_of_isCompact
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X)
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hψ : Continuous ψ) :
    IsAccurateReconstructor X K ψ (accuracyMeasure X K ψ) where
  continuous_reconstructor := hψ
  eta_eq := rfl
  error_le x_gt hx := by
    rw [accuracyMeasure_def]
    exact le_csSup (bddAbove_noiselessError_image_of_isCompact hX K hψ) ⟨x_gt, hx, rfl⟩

/-- On a nonempty compact ground-truth image set `X ⊆ ℝ^n`, the accuracy supremum
`η = accuracyMeasure X K ψ` of a continuous reconstructor `ψ` is attained at some `x^{gt} ∈ X`. -/
theorem exists_mem_reconstructingError_eq_accuracyMeasure
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X) (hXne : X.Nonempty)
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hψ : Continuous ψ) :
    ∃ x_gt ∈ X, reconstructingError ψ x_gt (K x_gt) = accuracyMeasure X K ψ := by
  have hcont : Continuous (fun x_gt ↦ reconstructingError ψ x_gt (K x_gt)) := by
    have hfun : (fun x_gt ↦ reconstructingError ψ x_gt (K x_gt)) =
        fun x_gt ↦ ‖ψ (K x_gt) - x_gt‖ :=
      funext fun x_gt ↦ reconstructingError_def ψ x_gt (K x_gt)
    rw [hfun]
    exact ((hψ.comp K.continuous_of_finiteDimensional).sub continuous_id).norm
  have hK : IsCompact ((fun x_gt ↦ reconstructingError ψ x_gt (K x_gt)) '' X) := hX.image hcont
  obtain ⟨x_gt, hx_gt, heq⟩ := hK.sSup_mem (hXne.image _)
  rw [accuracyMeasure_def]
  exact ⟨x_gt, hx_gt, heq⟩

end AccuracyTheorems

/-! ### Section 2.3: Continuity and Lipschitz regularity of skip-connected neural networks -/

section SkipNetworkTheorems

private lemma continuous_skipLayerTrace {L n : ℕ} (A : SkipArchitecture L n) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (θ : SkipNetworkParams A) :
    ∀ (m : ℕ) (hm : m ≤ L),
      Continuous (fun y_delta ↦ skipLayerTrace A ρ θ y_delta ⟨m, Nat.lt_succ_of_le hm⟩) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases m with _ | l
    · have hfun :
          (fun y_delta ↦ skipLayerTrace A ρ θ y_delta ⟨0, Nat.lt_succ_of_le hm⟩) =
            fun y_delta ↦ A.inputEquiv y_delta :=
        funext fun y_delta ↦ by
          change skipLayerTrace A ρ θ y_delta 0 = A.inputEquiv y_delta
          exact skipLayerTrace_zero A ρ θ y_delta
      rw [hfun]
      exact A.continuous_inputEquiv
    · let lFin : Fin L := ⟨l, hm⟩
      have hfun :
          (fun y_delta ↦ skipLayerTrace A ρ θ y_delta ⟨l + 1, Nat.lt_succ_of_le hm⟩) =
            fun y_delta ↦
              coordActivation ρ
                (θ.weight lFin
                  (skipLayerTrace A ρ θ y_delta ⟨l, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) +
                  θ.bias lFin +
                  ∑ k : Fin lFin.1,
                    A.skip lFin k (skipLayerTrace A ρ θ y_delta ⟨k.1 + 1, by omega⟩)) :=
        funext fun y_delta ↦ skipLayerTrace_succ A ρ θ y_delta lFin
      rw [hfun]
      refine (continuous_coordActivation hρ).comp ?_
      refine Continuous.add ?_ ?_
      · refine Continuous.add ?_ continuous_const
        exact (θ.weight lFin).continuous_of_finiteDimensional.comp
          (ih l (Nat.lt_succ_self l) (Nat.le_of_succ_le hm))
      · have hSum : ∀ s : Finset (Fin lFin.1), Continuous
            (fun y_delta ↦ ∑ k ∈ s,
              A.skip lFin k (skipLayerTrace A ρ θ y_delta ⟨k.1 + 1, by omega⟩)) := by
          intro s
          induction s using Finset.cons_induction with
          | empty =>
            simpa using continuous_const
          | cons k s _ ihs =>
            have hk : k.1 + 1 < l + 1 := Nat.succ_lt_succ k.2
            have hkL : k.1 + 1 ≤ L := by omega
            have hkcont := (A.skip lFin k).continuous_of_finiteDimensional.comp
              (ih (k.1 + 1) hk hkL)
            have hcons :
                (fun y_delta ↦ ∑ k' ∈ Finset.cons k s ‹_›,
                  A.skip lFin k' (skipLayerTrace A ρ θ y_delta ⟨k'.1 + 1, by omega⟩)) =
                fun y_delta ↦
                  A.skip lFin k (skipLayerTrace A ρ θ y_delta ⟨k.1 + 1, by omega⟩) +
                    ∑ k' ∈ s,
                      A.skip lFin k' (skipLayerTrace A ρ θ y_delta ⟨k'.1 + 1, by omega⟩) :=
              funext fun y_delta ↦ Finset.sum_cons _
            rw [hcons]
            exact hkcont.add ihs
        exact hSum Finset.univ

/-- Every skip-connected neural network `ψ_θ` with continuous activation `ρ` is continuous on
`ℝ^n`. -/
theorem continuous_nnReconstructor {L n : ℕ} (A : SkipArchitecture L n) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (θ : SkipNetworkParams A) :
    Continuous (nnReconstructor A ρ θ) := by
  have hfn : nnReconstructor A ρ θ =
      fun y_delta ↦ A.outputEquiv (skipLayerTrace A ρ θ y_delta (Fin.last L)) :=
    funext (nnReconstructor_def A ρ θ)
  rw [hfn]
  exact A.continuous_outputEquiv.comp (continuous_skipLayerTrace A hρ θ L le_rfl)

/-- Every skip-connected neural network `ψ_θ` with continuous activation `ρ` satisfies
`IsReconstructor`. -/
theorem isReconstructor_nnReconstructor {L n : ℕ} (A : SkipArchitecture L n) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (θ : SkipNetworkParams A) :
    IsReconstructor (nnReconstructor A ρ θ) :=
  isReconstructor_iff.mpr (continuous_nnReconstructor A hρ θ)

/-- Every skip-connected neural network `ψ_θ` with continuous activation `ρ` restricts to a
reconstructor on `corruptedImages K δ` (`\Xi_θ^A`). -/
theorem isReconstructorOn_nnReconstructor {L n : ℕ} (A : SkipArchitecture L n) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (θ : SkipNetworkParams A)
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    IsReconstructorOn K δ (nnReconstructor A ρ θ) :=
  (isReconstructor_nnReconstructor A hρ θ).isReconstructorOn K δ

private lemma exists_lipschitzWith_skipLayerTrace {L n : ℕ} (A : SkipArchitecture L n)
    {ρ : ℝ → ℝ} {K_ρ : ℝ≥0} (hρ : LipschitzWith K_ρ ρ) (θ : SkipNetworkParams A) :
    ∀ (m : ℕ) (hm : m ≤ L), ∃ C : ℝ≥0,
      LipschitzWith C (fun y_delta ↦ skipLayerTrace A ρ θ y_delta ⟨m, Nat.lt_succ_of_le hm⟩) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases m with _ | l
    · have hfun :
          (fun y_delta ↦ skipLayerTrace A ρ θ y_delta ⟨0, Nat.lt_succ_of_le hm⟩) =
            fun y_delta ↦ A.inputEquiv y_delta :=
        funext fun y_delta ↦ by
          change skipLayerTrace A ρ θ y_delta 0 = A.inputEquiv y_delta
          exact skipLayerTrace_zero A ρ θ y_delta
      rw [hfun]
      exact ⟨1, A.lipschitzWith_inputEquiv⟩
    · let lFin : Fin L := ⟨l, hm⟩
      have hfun :
          (fun y_delta ↦ skipLayerTrace A ρ θ y_delta ⟨l + 1, Nat.lt_succ_of_le hm⟩) =
            fun y_delta ↦
              coordActivation ρ
                (θ.weight lFin
                  (skipLayerTrace A ρ θ y_delta ⟨l, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) +
                  θ.bias lFin +
                  ∑ k : Fin lFin.1,
                    A.skip lFin k (skipLayerTrace A ρ θ y_delta ⟨k.1 + 1, by omega⟩)) :=
        funext fun y_delta ↦ skipLayerTrace_succ A ρ θ y_delta lFin
      rw [hfun]
      obtain ⟨C_prev, hC_prev⟩ := ih l (Nat.lt_succ_self l) (Nat.le_of_succ_le hm)
      have hW : LipschitzWith (‖(θ.weight lFin).toContinuousLinearMap‖₊ * C_prev)
          (fun y_delta ↦
            θ.weight lFin
              (skipLayerTrace A ρ θ y_delta ⟨l, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) +
              θ.bias lFin) := by
        have hlin := (θ.weight lFin).toContinuousLinearMap.lipschitzWith.comp hC_prev
        exact ((LipschitzWith.id.add (LipschitzWith.const (θ.bias lFin))).comp hlin).weaken
          (by simp)
      have hSum : ∀ s : Finset (Fin lFin.1), ∃ CS : ℝ≥0, LipschitzWith CS
          (fun y_delta ↦ ∑ k ∈ s,
            A.skip lFin k (skipLayerTrace A ρ θ y_delta ⟨k.1 + 1, by omega⟩)) := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          simpa using ⟨0, LipschitzWith.const 0⟩
        | cons k s hks ihs =>
          obtain ⟨CS, hCS⟩ := ihs
          have hk : k.1 + 1 < l + 1 := Nat.succ_lt_succ k.2
          have hkL : k.1 + 1 ≤ L := by omega
          obtain ⟨Ck, hCk⟩ := ih (k.1 + 1) hk hkL
          let S_op := (A.skip lFin k).toContinuousLinearMap
          refine ⟨‖S_op‖₊ * Ck + CS, ?_⟩
          simp_rw [Finset.sum_cons]
          exact (S_op.lipschitzWith.comp hCk).add hCS
      obtain ⟨CS, hCS⟩ := hSum Finset.univ
      refine ⟨K_ρ * (‖(θ.weight lFin).toContinuousLinearMap‖₊ * C_prev + CS),
        (lipschitzWith_coordActivation hρ).comp (hW.add hCS)⟩

/-- Every skip-connected neural network `ψ_θ` with Lipschitz activation `ρ` (e.g., ReLU) is
globally Lipschitz on `ℝ^n`. -/
theorem lipschitzWith_nnReconstructor {L n : ℕ} (A : SkipArchitecture L n)
    {ρ : ℝ → ℝ} {K_ρ : ℝ≥0} (hρ : LipschitzWith K_ρ ρ) (θ : SkipNetworkParams A) :
    ∃ C : ℝ≥0, LipschitzWith C (nnReconstructor A ρ θ) := by
  obtain ⟨C, hC⟩ := exists_lipschitzWith_skipLayerTrace A hρ θ L le_rfl
  refine ⟨1 * C, ?_⟩
  have hfn : nnReconstructor A ρ θ =
      fun y_delta ↦ A.outputEquiv (skipLayerTrace A ρ θ y_delta (Fin.last L)) :=
    funext (nnReconstructor_def A ρ θ)
  rw [hfn]
  exact A.lipschitzWith_outputEquiv.comp hC

private def nontrivialSkipArchFinTwo : SkipArchitecture 2 2 where
  width := ![2, 3, 2]
  width_zero := rfl
  width_last := rfl
  skip _ k :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦
        if h : i.1 < (![2, 3, 2] : Fin 3 → ℕ) ⟨k.1 + 1, by omega⟩ then v ⟨i.1, h⟩ else 0)
      map_add' := fun u v ↦ by
        ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c v ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp }

private def nontrivialSkipParamsFinTwo : SkipNetworkParams nontrivialSkipArchFinTwo where
  weight l := match l with
    | 0 =>
      { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦
          if h : i.1 < nontrivialSkipArchFinTwo.width 0 then v ⟨i.1, h⟩ else 0)
        map_add' := fun u v ↦ by
          ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
        map_smul' := fun c v ↦ by
          ext i; simp only [PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp }
    | 1 => 0
  bias _ := 0

private lemma nontrivialSkipArchFinTwo_skip_apply
    (v : EuclideanSpace ℝ (Fin (nontrivialSkipArchFinTwo.width ⟨0 + 1, by decide⟩))) :
    (nontrivialSkipArchFinTwo.skip 1 ⟨0, by decide⟩ v) ⟨0, by decide⟩ = v ⟨0, by decide⟩ := rfl

private lemma nontrivialSkipParamsFinTwo_weight_zero_apply
    (v : EuclideanSpace ℝ (Fin (nontrivialSkipArchFinTwo.width 0))) :
    (nontrivialSkipParamsFinTwo.weight 0 v) ⟨0, by decide⟩ = v ⟨0, by decide⟩ := rfl

private lemma nontrivialNNFinTwo_eval_zero (x : EuclideanSpace ℝ (Fin 2)) (hx0 : 0 ≤ x 0) :
    (nnReconstructor nontrivialSkipArchFinTwo NeuralNetwork.relu
      nontrivialSkipParamsFinTwo x) 0 = x 0 := by
  rw [nnReconstructor_def, nontrivialSkipArchFinTwo.outputEquiv_apply]
  change (skipLayerTrace nontrivialSkipArchFinTwo NeuralNetwork.relu
    nontrivialSkipParamsFinTwo x (1 : Fin 2).succ) ⟨0, by decide⟩ = x 0
  rw [skipLayerTrace_succ]
  have hsum1 :
      (∑ k : Fin (1 : Fin 2).1,
        nontrivialSkipArchFinTwo.skip 1 k
          (skipLayerTrace nontrivialSkipArchFinTwo NeuralNetwork.relu
            nontrivialSkipParamsFinTwo x ⟨k.1 + 1, by omega⟩)) =
        nontrivialSkipArchFinTwo.skip 1 ⟨0, by decide⟩
          (skipLayerTrace nontrivialSkipArchFinTwo NeuralNetwork.relu
            nontrivialSkipParamsFinTwo x (0 : Fin 2).succ) :=
    Fin.sum_univ_one _
  have hzero1 :
      nontrivialSkipParamsFinTwo.weight 1
          (skipLayerTrace nontrivialSkipArchFinTwo NeuralNetwork.relu
            nontrivialSkipParamsFinTwo x (1 : Fin 2).castSucc) +
        nontrivialSkipParamsFinTwo.bias 1 = 0 := by
    simp [nontrivialSkipParamsFinTwo]
  rw [hzero1, zero_add, hsum1, coordActivation_apply, NeuralNetwork.relu_def,
    nontrivialSkipArchFinTwo_skip_apply, skipLayerTrace_succ]
  have hsum0 :
      (∑ k : Fin (0 : Fin 2).1,
        nontrivialSkipArchFinTwo.skip 0 k
          (skipLayerTrace nontrivialSkipArchFinTwo NeuralNetwork.relu
            nontrivialSkipParamsFinTwo x ⟨k.1 + 1, by omega⟩)) = 0 :=
    Finset.sum_empty
  have hzero0 :
      skipLayerTrace nontrivialSkipArchFinTwo NeuralNetwork.relu
          nontrivialSkipParamsFinTwo x (0 : Fin 2).castSucc =
        nontrivialSkipArchFinTwo.inputEquiv x :=
    skipLayerTrace_zero _ _ _ x
  have hbias0 : nontrivialSkipParamsFinTwo.bias 0 = 0 := rfl
  rw [hsum0, add_zero, hbias0, add_zero, hzero0, coordActivation_apply, NeuralNetwork.relu_def,
    nontrivialSkipParamsFinTwo_weight_zero_apply, SkipArchitecture.inputEquiv_apply]
  change max (max (x 0) 0) 0 = x 0
  exact (max_eq_left (le_max_right _ 0)).trans (max_eq_left hx0)

/-- Concrete non-degenerate depth-2 skip-connected neural network witness on `ℝ^2` with hidden
width `3`, nonzero skip connection `S_{1, 1} ≠ 0`, and `NeuralNetwork.relu` activation. -/
theorem exists_nontrivial_skipArchitecture_finTwo :
    ∃ (A : SkipArchitecture 2 2) (θ : SkipNetworkParams A),
      A.skip 1 ⟨0, by decide⟩ ≠ 0 ∧
      nnReconstructor A NeuralNetwork.relu θ ∈ nnReconstructorFamily A NeuralNetwork.relu ∧
      Continuous (nnReconstructor A NeuralNetwork.relu θ) ∧
      nnReconstructor A NeuralNetwork.relu θ (EuclideanSpace.single 0 1) ≠
        nnReconstructor A NeuralNetwork.relu θ 0 := by
  let A := nontrivialSkipArchFinTwo
  let θ := nontrivialSkipParamsFinTwo
  refine ⟨A, θ, ?_, mem_nnReconstructorFamily_iff.mpr ⟨θ, rfl⟩,
    continuous_nnReconstructor A NeuralNetwork.continuous_relu θ, ?_⟩
  · intro h0
    let e₀ : EuclideanSpace ℝ (Fin (A.width ⟨0 + 1, by decide⟩)) :=
      WithLp.toLp 2 (fun i ↦ if i.1 = 0 then (1 : ℝ) else 0)
    have hval := LinearMap.congr_fun h0 e₀
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin (A.width 2)) ↦ z ⟨0, by decide⟩) hval
    have h_eq : (A.skip 1 ⟨0, by decide⟩ e₀) ⟨0, by decide⟩ = (1 : ℝ) := by
      change (nontrivialSkipArchFinTwo.skip 1 ⟨0, by decide⟩ e₀) ⟨0, by decide⟩ = 1
      rw [nontrivialSkipArchFinTwo_skip_apply]
      rfl
    have h_zero : ((0 : EuclideanSpace ℝ (Fin (A.width ⟨0 + 1, by decide⟩)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (A.width (1 : Fin 2).succ))) e₀) ⟨0, by decide⟩ = 0 := rfl
    rw [h_eq, h_zero] at hcoord
    norm_num at hcoord
  · have hpos : (nnReconstructor A NeuralNetwork.relu θ (EuclideanSpace.single 0 1)) 0 = 1 := by
      simpa using nontrivialNNFinTwo_eval_zero (EuclideanSpace.single 0 1) (by simp)
    have hzero : (nnReconstructor A NeuralNetwork.relu θ 0) 0 = 0 := by
      simpa using nontrivialNNFinTwo_eval_zero 0 le_rfl
    intro heq
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    linarith

end SkipNetworkTheorems

end Papers.arxiv_2305_19774
