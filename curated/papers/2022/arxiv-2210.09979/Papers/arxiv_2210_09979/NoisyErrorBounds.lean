module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakytzhan Kurmanbek, Elina Robeva,
   "Multivariate Super-Resolution without Separation", arXiv:2210.09979,
   https://arxiv.org/abs/2210.09979. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09979.Setup
public import PaperLib.Analysis.Approximation.TchebychevSystem.Basic

import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Noisy Dual-Certificate Error Bounds and Generalized Wasserstein Stability (`arXiv:2210.09979`)

Formalizes support-neighborhood geometry, dual polynomial certificate predicates `IsDualCertQ` and
`IsDualCertQ0`, error bounds away from and near the support, the generalized Wasserstein error
bound, and counterexamples documenting the repaired statements.

## Main declarations

* `Papers.arxiv_2210_09979.atomBox`, `Papers.arxiv_2210_09979.supportNeighborhood`,
  `Papers.arxiv_2210_09979.pairwise_disjoint_atomBox_of_sep`: `ℓ_∞` boxes around atom centers,
  their union, and disjointness under strict `2ε < sep` separation.
* `Papers.arxiv_2210_09979.IsDualCertQ`, `Papers.arxiv_2210_09979.IsDualCertQ0`: dual
  certificate predicates and interior-density sufficiency `IsDualCertQ.of_interior`.
* `Papers.arxiv_2210_09979.lem_3`, `Papers.arxiv_2210_09979.lem_3_interior`: tail mass bound
  off the support neighborhood.
* `Papers.arxiv_2210_09979.lem_4_repaired`,
  `Papers.arxiv_2210_09979.lem_4_literal_counterexample`: near-support amplitude error bound
  with strict box disjointness and repaired evaluation point, plus counterexample without
  disjointness.
* `Papers.arxiv_2210_09979.prop_0_sharp`, `Papers.arxiv_2210_09979.prop_0_repaired`,
  `Papers.arxiv_2210_09979.prop_0_literal_counterexample`: generalized Wasserstein error bound
  with dimensional factor `d * ε`, plus `T`-system counterexample to the `ε` term.

## Source correspondence

* `main.tex` (`eq:er_away`, `eq:0.2`, `lem:3`, `lem:4`, `prop:0`,
  `eq:wass_metric`, Appendices C and D).

## Formalization Notes

* `lem:4` (`main.tex:478`) writes `\theta = \theta_{k,\varepsilon}` instead of `\theta = \theta_k`
  and omits disjointness of the `\ell_\infty` boxes (`2\varepsilon < \mathrm{sep}`).
* `prop:0` (`main.tex:495`) writes `(\varepsilon + 3\alpha)` instead of
  `(d\varepsilon + 3\alpha)` for the `\ell_1` ground metric over `\ell_\infty` boxes.
-/

public section

namespace Papers.arxiv_2210_09979

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### 1. Support Neighborhoods and Box Disjointness -/

section Neighborhoods

/-- Closed `ℓ_∞` box `{η ∈ [0, 1]^d | ∀ i, |η i - θ k i| ≤ ε}` around atom `θ k`. -/
def atomBox {d K : ℕ} (θ : Fin K → CubePoint d) (k : Fin K) (ε : ℝ) : Set (CubePoint d) :=
  {η ∈ cubeSet d | ∀ i : Fin d, |η i - θ k i| ≤ ε}

/-- Definitional formula for `atomBox`. -/
theorem atomBox_def {d K : ℕ} (θ : Fin K → CubePoint d) (k : Fin K) (ε : ℝ) :
    atomBox θ k ε = {η ∈ cubeSet d | ∀ i : Fin d, |η i - θ k i| ≤ ε} := by rfl

/-- Membership criterion for `atomBox`. -/
@[simp]
theorem mem_atomBox {d K : ℕ} {θ : Fin K → CubePoint d} {k : Fin K} {ε : ℝ} {η : CubePoint d} :
    η ∈ atomBox θ k ε ↔ η ∈ cubeSet d ∧ ∀ i : Fin d, |η i - θ k i| ≤ ε := by rfl

/-- Every `atomBox` is contained in `cubeSet d`. -/
theorem atomBox_subset_cubeSet {d K : ℕ} (θ : Fin K → CubePoint d) (k : Fin K) (ε : ℝ) :
    atomBox θ k ε ⊆ cubeSet d := fun _ h ↦ h.1

/-- Each `atomBox θ k ε` is closed in `CubePoint d`. -/
theorem isClosed_atomBox {d K : ℕ} (θ : Fin K → CubePoint d) (k : Fin K) (ε : ℝ) :
    IsClosed (atomBox θ k ε) := by
  rw [show atomBox θ k ε = cubeSet d ∩ ⋂ i : Fin d, {η : CubePoint d | |η i - θ k i| ≤ ε} by
    ext η; simp]
  exact (isClosed_cubeSet d).inter (isClosed_iInter fun i ↦
    isClosed_le ((PiLp.continuous_apply 1 _ i).sub continuous_const).abs continuous_const)

/-- Each `atomBox θ k ε` is Borel measurable. -/
theorem measurableSet_atomBox {d K : ℕ} (θ : Fin K → CubePoint d) (k : Fin K) (ε : ℝ) :
    MeasurableSet (atomBox θ k ε) := (isClosed_atomBox θ k ε).measurableSet

/-- Atom center `θ k` belongs to `atomBox θ k ε` when `θ k ∈ cubeSet d` and `0 ≤ ε`. -/
theorem self_mem_atomBox {d K : ℕ} {θ : Fin K → CubePoint d} {k : Fin K} {ε : ℝ}
    (hθ : θ k ∈ cubeSet d) (hε : 0 ≤ ε) : θ k ∈ atomBox θ k ε :=
  ⟨hθ, fun _ ↦ by simpa using hε⟩

/-- Union `Θ_ε = ⋃ k, atomBox θ k ε` of the `ε`-boxes around the support atoms. -/
def supportNeighborhood {d K : ℕ} (θ : Fin K → CubePoint d) (ε : ℝ) : Set (CubePoint d) :=
  ⋃ k : Fin K, atomBox θ k ε

/-- Definitional formula for `supportNeighborhood`. -/
theorem supportNeighborhood_def {d K : ℕ} (θ : Fin K → CubePoint d) (ε : ℝ) :
    supportNeighborhood θ ε = ⋃ k : Fin K, atomBox θ k ε := by rfl

/-- Membership criterion for `supportNeighborhood`. -/
@[simp]
theorem mem_supportNeighborhood {d K : ℕ} {θ : Fin K → CubePoint d} {ε : ℝ} {η : CubePoint d} :
    η ∈ supportNeighborhood θ ε ↔ ∃ k : Fin K, η ∈ atomBox θ k ε := by
  simp [supportNeighborhood]

/-- Each `atomBox` lies inside `supportNeighborhood`. -/
theorem atomBox_subset_supportNeighborhood {d K : ℕ} (θ : Fin K → CubePoint d) (k : Fin K)
    (ε : ℝ) : atomBox θ k ε ⊆ supportNeighborhood θ ε :=
  Set.subset_iUnion (fun j ↦ atomBox θ j ε) k

/-- The support neighborhood `supportNeighborhood θ ε` is contained in `cubeSet d`. -/
theorem supportNeighborhood_subset_cubeSet {d K : ℕ} (θ : Fin K → CubePoint d) (ε : ℝ) :
    supportNeighborhood θ ε ⊆ cubeSet d := Set.iUnion_subset fun k ↦ atomBox_subset_cubeSet θ k ε

/-- The support neighborhood `supportNeighborhood θ ε` is closed in `CubePoint d`. -/
theorem isClosed_supportNeighborhood {d K : ℕ} (θ : Fin K → CubePoint d) (ε : ℝ) :
    IsClosed (supportNeighborhood θ ε) := isClosed_iUnion_of_finite fun k ↦ isClosed_atomBox θ k ε

/-- The support neighborhood `supportNeighborhood θ ε` is Borel measurable. -/
theorem measurableSet_supportNeighborhood {d K : ℕ} (θ : Fin K → CubePoint d) (ε : ℝ) :
    MeasurableSet (supportNeighborhood θ ε) := (isClosed_supportNeighborhood θ ε).measurableSet

/-- When `0 < d`, `IsEpsSeparatedTuple θ sep`, and `2 * ε < sep`, distinct boxes `atomBox θ k ε`
and `atomBox θ l ε` are pairwise disjoint. -/
theorem pairwise_disjoint_atomBox_of_sep {d K : ℕ} (hd : 0 < d) {θ : Fin K → CubePoint d}
    {ε sep : ℝ} (hsep : IsEpsSeparatedTuple θ sep) (hε : 2 * ε < sep) :
    ∀ k l : Fin K, k ≠ l → Disjoint (atomBox θ k ε) (atomBox θ l ε) := by
  refine fun k l hkl ↦ Set.disjoint_left.mpr fun η hηk hηl ↦ ?_
  let i0 : Fin d := ⟨0, hd⟩
  have h1 := (mem_atomBox.mp hηk).2 i0; have h2 := (mem_atomBox.mp hηl).2 i0
  have h3 := hsep.sep_coord hkl i0
  have htri : |θ k i0 - θ l i0| ≤ |η i0 - θ k i0| + |η i0 - θ l i0| := by
    rw [abs_sub_comm (η i0) (θ k i0)]
    exact abs_sub_le (θ k i0) (η i0) (θ l i0)
  linarith

end Neighborhoods

/-! ### 2. Dual Certificates `IsDualCertQ` and `IsDualCertQ0` -/

section DualCertificates

/-- Dual certificate `Q` bounding mass away from the support: `Q` is nonnegative on `[0, 1]^d`,
at least `gBar > 0` on `[0, 1]^d \ Θ_ε`, and vanishes at every atom location `θ k`. -/
def IsDualCertQ {d M K : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ) (θ : Fin K → CubePoint d)
    (ε gBar : ℝ) (b : TensorSpace d M) : Prop :=
  0 < gBar ∧ (∀ η ∈ cubeSet d, 0 ≤ tensorPoly ψ b η) ∧
    (∀ η ∈ cubeSet d \ supportNeighborhood θ ε, gBar ≤ tensorPoly ψ b η) ∧
    (∀ k : Fin K, tensorPoly ψ b (θ k) = 0)

/-- Definitional characterization of `IsDualCertQ`. -/
theorem isDualCertQ_def {d M K : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ) (θ : Fin K → CubePoint d)
    (ε gBar : ℝ) (b : TensorSpace d M) :
    IsDualCertQ ψ θ ε gBar b ↔
      0 < gBar ∧ (∀ η ∈ cubeSet d, 0 ≤ tensorPoly ψ b η) ∧
        (∀ η ∈ cubeSet d \ supportNeighborhood θ ε, gBar ≤ tensorPoly ψ b η) ∧
        (∀ k : Fin K, tensorPoly ψ b (θ k) = 0) := by rfl

/-- Simplification equivalence for `IsDualCertQ`. -/
@[simp]
theorem isDualCertQ_iff {d M K : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ} {θ : Fin K → CubePoint d}
    {ε gBar : ℝ} {b : TensorSpace d M} :
    IsDualCertQ ψ θ ε gBar b ↔
      0 < gBar ∧ (∀ η ∈ cubeSet d, 0 ≤ tensorPoly ψ b η) ∧
        (∀ η ∈ cubeSet d \ supportNeighborhood θ ε, gBar ≤ tensorPoly ψ b η) ∧
        (∀ k : Fin K, tensorPoly ψ b (θ k) = 0) := by rfl

private lemma exists_tendsto_cubeInterior {d : ℕ} {η : CubePoint d} (hη : η ∈ cubeSet d) :
    ∃ x : ℕ → CubePoint d, (∀ n, x n ∈ cubeInterior d) ∧ Tendsto x atTop (𝓝 η) := by
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let x : ℕ → CubePoint d := fun n ↦ mkCubePoint fun i ↦ (1 - t n) * η i + t n * (1 / 2)
  have ht0 : ∀ n, 0 < t n := fun _ ↦ by positivity
  have ht1 : ∀ n, t n < 1 := fun n ↦ (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨x, fun n ↦ mem_cubeInterior.mpr fun i ↦ ?_, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  · obtain ⟨h0, h1⟩ := mem_cubeSet.mp hη i; simp only [x, mkCubePoint_apply]
    exact ⟨by nlinarith [ht0 n, ht1 n], by nlinarith [ht0 n, ht1 n]⟩
  · have hle : ∀ n, dist (x n) η ≤ (d : ℝ) * t n := fun n ↦ by
      rw [dist_cubePoint_eq]
      calc ∑ i : Fin d, |x n i - η i|
          ≤ ∑ _ : Fin d, t n := Finset.sum_le_sum fun i _ ↦ by
            obtain ⟨h0, h1⟩ := mem_cubeSet.mp hη i
            rw [show x n i - η i = t n * (1 / 2 - η i) by simp [x]; ring,
              abs_mul, abs_of_pos (ht0 n)]
            exact mul_le_of_le_one_right (ht0 n).le (abs_le.mpr ⟨by linarith, by linarith⟩)
        _ = (d : ℝ) * t n := by simp [Finset.sum_const, nsmul_eq_mul]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa [t, mul_zero, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        tendsto_const_nhds.mul ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1))) (fun _ ↦ dist_nonneg) hle

/-- If `ψ i m` are continuous on `[0, 1]`, then interior bounds on `tensorPoly ψ b` extend to
the closed cube `cubeSet d`, upgrading interior dual certificate conditions to `IsDualCertQ`. -/
theorem IsDualCertQ.of_interior {d M K : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ}
    (hcont : ∀ i m, ContinuousOn (ψ i m) (Set.Icc 0 1))
    {θ : Fin K → CubePoint d} {ε gBar : ℝ} {b : TensorSpace d M} (hgBar : 0 < gBar)
    (hnonneg : ∀ η ∈ cubeInterior d, 0 ≤ tensorPoly ψ b η)
    (haway : ∀ η ∈ cubeInterior d \ supportNeighborhood θ ε, gBar ≤ tensorPoly ψ b η)
    (hzero : ∀ k : Fin K, tensorPoly ψ b (θ k) = 0) : IsDualCertQ ψ θ ε gBar b := by
  have htend_of : ∀ {η : CubePoint d} (_ : η ∈ cubeSet d) (x : ℕ → CubePoint d),
      (∀ n, x n ∈ cubeInterior d) → Tendsto x atTop (𝓝 η) →
      Tendsto (fun n ↦ tensorPoly ψ b (x n)) atTop (𝓝 (tensorPoly ψ b η)) :=
    fun hη _ hxi hxt ↦ ((continuousOn_tensorPoly hcont b) _ hη).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨hxt, Eventually.of_forall fun n ↦ cubeInterior_subset_cubeSet d (hxi n)⟩)
  refine ⟨hgBar, fun η hη ↦ ?_, fun η hη ↦ ?_, hzero⟩
  · obtain ⟨x, hxi, hxt⟩ := exists_tendsto_cubeInterior hη
    exact ge_of_tendsto (htend_of hη x hxi hxt) (Eventually.of_forall fun n ↦ hnonneg (x n) (hxi n))
  · obtain ⟨x, hxi, hxt⟩ := exists_tendsto_cubeInterior hη.1
    exact ge_of_tendsto (htend_of hη.1 x hxi hxt)
      ((hxt.eventually ((isClosed_supportNeighborhood θ ε).isOpen_compl.mem_nhds hη.2)).mono
        fun n hn ↦ haway (x n) ⟨hxi n, hn⟩)

/-- Dual certificate `Q⁰` bounding amplitude errors near the support for sign pattern `s`. -/
def IsDualCertQ0 {d M K : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ) (θ : Fin K → CubePoint d)
    (ε α : ℝ) (s : Fin K → ℝ) (b0 : TensorSpace d M) : Prop :=
  0 ≤ α ∧ α ≤ 1 ∧ (∀ k : Fin K, s k = 1 ∨ s k = -1) ∧
    (∀ η ∈ cubeSet d, -1 ≤ tensorPoly ψ b0 η) ∧
    (∀ k : Fin K, s k = 1 → ∀ η ∈ atomBox θ k ε, 1 ≤ tensorPoly ψ b0 η) ∧
    (∀ k : Fin K, s k = 1 → tensorPoly ψ b0 (θ k) = 1) ∧
    (∀ k : Fin K, s k = -1 → tensorPoly ψ b0 (θ k) = -1 + α)

/-- Definitional characterization of `IsDualCertQ0`. -/
theorem isDualCertQ0_def {d M K : ℕ} (ψ : Fin d → Fin M → ℝ → ℝ) (θ : Fin K → CubePoint d)
    (ε α : ℝ) (s : Fin K → ℝ) (b0 : TensorSpace d M) :
    IsDualCertQ0 ψ θ ε α s b0 ↔
      0 ≤ α ∧ α ≤ 1 ∧ (∀ k : Fin K, s k = 1 ∨ s k = -1) ∧
        (∀ η ∈ cubeSet d, -1 ≤ tensorPoly ψ b0 η) ∧
        (∀ k : Fin K, s k = 1 → ∀ η ∈ atomBox θ k ε, 1 ≤ tensorPoly ψ b0 η) ∧
        (∀ k : Fin K, s k = 1 → tensorPoly ψ b0 (θ k) = 1) ∧
        (∀ k : Fin K, s k = -1 → tensorPoly ψ b0 (θ k) = -1 + α) := by rfl

/-- Simplification equivalence for `IsDualCertQ0`. -/
@[simp]
theorem isDualCertQ0_iff {d M K : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ} {θ : Fin K → CubePoint d}
    {ε α : ℝ} {s : Fin K → ℝ} {b0 : TensorSpace d M} :
    IsDualCertQ0 ψ θ ε α s b0 ↔
      0 ≤ α ∧ α ≤ 1 ∧ (∀ k : Fin K, s k = 1 ∨ s k = -1) ∧
        (∀ η ∈ cubeSet d, -1 ≤ tensorPoly ψ b0 η) ∧
        (∀ k : Fin K, s k = 1 → ∀ η ∈ atomBox θ k ε, 1 ≤ tensorPoly ψ b0 η) ∧
        (∀ k : Fin K, s k = 1 → tensorPoly ψ b0 (θ k) = 1) ∧
        (∀ k : Fin K, s k = -1 → tensorPoly ψ b0 (θ k) = -1 + α) := by rfl

end DualCertificates

/-! ### 3. Error Bounds Away From and Near the Support -/

section TailAndNearBounds

private lemma ae_mem_cubeSet_restrict {d : ℕ} {μ : Measure (CubePoint d)}
    (hsupp : μ (cubeSet d)ᶜ = 0) (s : Set (CubePoint d)) :
    ∀ᵐ x ∂(μ.restrict s), x ∈ cubeSet d := by
  rw [ae_iff]; exact measure_mono_null (fun _ hx ↦ hx)
    (nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans hsupp.le))

private lemma integral_sub_le_two_mul_norm {d M K : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ}
    (hcont : ∀ i m, ContinuousOn (ψ i m) (Set.Icc 0 1))
    {θ : Fin K → CubePoint d} {a : Fin K → ℝ} {δ' : ℝ} {y : TensorSpace d M}
    {μHat : Measure (CubePoint d)} (hμ₀ : IsProgramSolution ψ y δ' (sparseMeasure a θ))
    (hμHat : IsProgramSolution ψ y δ' μHat) (b : TensorSpace d M) :
    (∫ x, tensorPoly ψ b x ∂μHat) - ∫ x, tensorPoly ψ b x ∂(sparseMeasure a θ) ≤
      2 * ‖b‖ * δ' := by
  have : IsFiniteMeasure μHat := hμHat.isFiniteMeasure
  have hmeas : ‖measureEval ψ μHat - measureEval ψ (sparseMeasure a θ)‖ ≤ 2 * δ' :=
    calc ‖measureEval ψ μHat - measureEval ψ (sparseMeasure a θ)‖
        = ‖(y - measureEval ψ (sparseMeasure a θ)) - (y - measureEval ψ μHat)‖ := by congr 1; abel
      _ ≤ ‖y - measureEval ψ (sparseMeasure a θ)‖ + ‖y - measureEval ψ μHat‖ := norm_sub_le _ _
      _ ≤ δ' + δ' := add_le_add hμ₀.norm_sub_le hμHat.norm_sub_le
      _ = 2 * δ' := by ring
  calc (∫ x, tensorPoly ψ b x ∂μHat) - ∫ x, tensorPoly ψ b x ∂(sparseMeasure a θ)
      = ⟪b, measureEval ψ μHat - measureEval ψ (sparseMeasure a θ)⟫_ℝ :=
        integral_tensorPoly_sub hcont hμHat.supported_on hμ₀.supported_on b
    _ ≤ ‖b‖ * ‖measureEval ψ μHat - measureEval ψ (sparseMeasure a θ)‖ := real_inner_le_norm _ _
    _ ≤ ‖b‖ * (2 * δ') := mul_le_mul_of_nonneg_left hmeas (norm_nonneg b)
    _ = 2 * ‖b‖ * δ' := by ring

/-- Tail mass bound away from the support neighborhood under a dual certificate `Q`. -/
theorem lem_3 {d M K : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ}
    (hcont : ∀ i m, ContinuousOn (ψ i m) (Set.Icc 0 1))
    {θ : Fin K → CubePoint d} {a : Fin K → ℝ} {ε gBar δ' : ℝ}
    {y b : TensorSpace d M} {μHat : Measure (CubePoint d)}
    (ha : ∀ k, 0 ≤ a k) (hμ₀ : IsProgramSolution ψ y δ' (sparseMeasure a θ))
    (hμHat : IsProgramSolution ψ y δ' μHat) (hQ : IsDualCertQ ψ θ ε gBar b) :
    μHat.real (supportNeighborhood θ ε)ᶜ ≤ 2 * ‖b‖ * δ' / gBar := by
  have : IsFiniteMeasure μHat := hμHat.isFiniteMeasure
  obtain ⟨hgBar, hQ_nonneg, hQ_away, hQ_zero⟩ := isDualCertQ_iff.mp hQ
  have hint := integrable_tensorPoly hcont hμHat.supported_on b
  have hmeas := measurableSet_supportNeighborhood θ ε
  have hμ₀_zero : ∫ x, tensorPoly ψ b x ∂(sparseMeasure a θ) = 0 := by
    rw [integral_sparseMeasure_of_nonneg ha]; simp only [hQ_zero, mul_zero, Finset.sum_const_zero]
  have hpair := integral_sub_le_two_mul_norm hcont hμ₀ hμHat b
  rw [hμ₀_zero, sub_zero] at hpair
  have hin_nn : 0 ≤ ∫ x in supportNeighborhood θ ε, tensorPoly ψ b x ∂μHat :=
    setIntegral_nonneg hmeas fun x hx ↦ hQ_nonneg x (supportNeighborhood_subset_cubeSet θ ε hx)
  have hout_ge : gBar * μHat.real (supportNeighborhood θ ε)ᶜ ≤
      ∫ x in (supportNeighborhood θ ε)ᶜ, tensorPoly ψ b x ∂μHat := by
    simpa [Measure.real, mul_comm] using integral_mono_ae (integrable_const gBar) hint.integrableOn
      (by filter_upwards [ae_mem_cubeSet_restrict hμHat.supported_on _,
        ae_restrict_mem hmeas.compl] with x hxc hxo; exact hQ_away x ⟨hxc, hxo⟩)
  exact (le_div_iff₀ hgBar).mpr (by linarith [integral_add_compl hmeas hint])

/-- Tail mass bound away from the support neighborhood deduced from interior certificate bounds. -/
theorem lem_3_interior {d M K : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ}
    (hcont : ∀ i m, ContinuousOn (ψ i m) (Set.Icc 0 1))
    {θ : Fin K → CubePoint d} {a : Fin K → ℝ} {ε gBar δ' : ℝ}
    {y b : TensorSpace d M} {μHat : Measure (CubePoint d)}
    (ha : ∀ k, 0 ≤ a k) (hμ₀ : IsProgramSolution ψ y δ' (sparseMeasure a θ))
    (hμHat : IsProgramSolution ψ y δ' μHat) (hgBar : 0 < gBar)
    (hnonneg : ∀ η ∈ cubeInterior d, 0 ≤ tensorPoly ψ b η)
    (haway : ∀ η ∈ cubeInterior d \ supportNeighborhood θ ε, gBar ≤ tensorPoly ψ b η)
    (hzero : ∀ k : Fin K, tensorPoly ψ b (θ k) = 0) :
    μHat.real (supportNeighborhood θ ε)ᶜ ≤ 2 * ‖b‖ * δ' / gBar :=
  lem_3 hcont ha hμ₀ hμHat (IsDualCertQ.of_interior hcont hgBar hnonneg haway hzero)

/-- Amplitude error bound near the support under disjoint `ε`-boxes and dual certificates `Q`
and `Q⁰` evaluated at atom centers `θ k`. -/
theorem lem_4_repaired {d M K : ℕ} (hd : 0 < d) {ψ : Fin d → Fin M → ℝ → ℝ}
    (hcont : ∀ i m, ContinuousOn (ψ i m) (Set.Icc 0 1))
    {θ : Fin K → CubePoint d} {a : Fin K → ℝ} {ε sep gBar α δ' : ℝ}
    {y b b0 : TensorSpace d M} {μHat : Measure (CubePoint d)}
    (hsep : IsEpsSeparatedTuple θ sep) (hsep_lt : 2 * ε < sep)
    (ha : ∀ k, 0 ≤ a k) (hμ₀ : IsProgramSolution ψ y δ' (sparseMeasure a θ))
    (hμHat : IsProgramSolution ψ y δ' μHat) (hQ : IsDualCertQ ψ θ ε gBar b)
    (hQ0 : IsDualCertQ0 ψ θ ε α
      (fun k ↦ if 0 < μHat.real (atomBox θ k ε) - a k then (1 : ℝ) else -1) b0) :
    ∑ k : Fin K, |μHat.real (atomBox θ k ε) - a k| ≤
      α * (sparseMeasure a θ).real Set.univ + 2 * (‖b0‖ + ‖b‖ / gBar) * δ' := by
  classical
  have : IsFiniteMeasure μHat := hμHat.isFiniteMeasure
  let s : Fin K → ℝ := fun k ↦ if 0 < μHat.real (atomBox θ k ε) - a k then 1 else -1
  obtain ⟨hα0, _, _, hQ0_cube, hQ0_pos, hQ0_eq_pos, hQ0_eq_neg⟩ := isDualCertQ0_iff.mp hQ0
  have hint_Hat := integrable_tensorPoly hcont hμHat.supported_on b0
  have hterm : ∀ k : Fin K, |μHat.real (atomBox θ k ε) - a k| ≤
      α * a k + ((∫ x in atomBox θ k ε, tensorPoly ψ b0 x ∂μHat) -
        a k * tensorPoly ψ b0 (θ k)) := fun k ↦ by
    have hs_abs : |μHat.real (atomBox θ k ε) - a k| = s k * (μHat.real (atomBox θ k ε) - a k) := by
      dsimp [s]; split_ifs with hpos <;>
        [rw [one_mul, abs_of_pos hpos]; rw [neg_one_mul, abs_of_nonpos (not_lt.mp hpos)]]
    have hHat_le : s k * μHat.real (atomBox θ k ε) ≤
        ∫ x in atomBox θ k ε, tensorPoly ψ b0 x ∂μHat := by
      simpa [Measure.real, mul_comm] using setIntegral_mono_on
        (integrable_const (s k)).integrableOn hint_Hat.integrableOn
        (measurableSet_atomBox θ k ε) fun x hx ↦ by
          dsimp [s]; split_ifs with hpos
          · exact hQ0_pos k (by simp [hpos]) x hx
          · exact hQ0_cube x (atomBox_subset_cubeSet θ k ε hx)
    have hsp_bound : tensorPoly ψ b0 (θ k) - s k ≤ α := by
      dsimp [s]; split_ifs with hpos
      · rw [hQ0_eq_pos k (by simp [hpos]), sub_self]; exact hα0
      · rw [hQ0_eq_neg k (by simp [hpos])]; linarith
    linarith [hs_abs, hHat_le, (mul_le_mul_of_nonneg_left hsp_bound (ha k)).trans_eq (mul_comm _ _)]
  have hsum_Hat : ∑ k : Fin K, ∫ x in atomBox θ k ε, tensorPoly ψ b0 x ∂μHat =
      ∫ x in supportNeighborhood θ ε, tensorPoly ψ b0 x ∂μHat := by
    rw [← integral_biUnion_finset Finset.univ (fun k _ ↦ measurableSet_atomBox θ k ε)
      (fun k _ l _ hkl ↦ pairwise_disjoint_atomBox_of_sep hd hsep hsep_lt k l hkl)
      (fun k _ ↦ hint_Hat.integrableOn),
      show (⋃ k ∈ (Finset.univ : Finset (Fin K)), atomBox θ k ε) =
        supportNeighborhood θ ε from by ext x; simp]
  have htail_bound : -(∫ x in (supportNeighborhood θ ε)ᶜ, tensorPoly ψ b0 x ∂μHat) ≤
      μHat.real (supportNeighborhood θ ε)ᶜ := by
    have hle := integral_mono_ae (integrable_const (-1 : ℝ) : Integrable (fun _ ↦ (-1 : ℝ))
        (μHat.restrict (supportNeighborhood θ ε)ᶜ)) hint_Hat.integrableOn
      ((ae_mem_cubeSet_restrict hμHat.supported_on _).mono fun x hx ↦ hQ0_cube x hx)
    have hconst : ∫ _ in (supportNeighborhood θ ε)ᶜ, (-1 : ℝ) ∂μHat =
        -μHat.real (supportNeighborhood θ ε)ᶜ := by simp [Measure.real]
    rw [hconst] at hle; linarith
  have hpair_b0 := integral_sub_le_two_mul_norm hcont hμ₀ hμHat b0
  rw [integral_sparseMeasure_of_nonneg ha] at hpair_b0
  calc ∑ k : Fin K, |μHat.real (atomBox θ k ε) - a k|
      ≤ ∑ k : Fin K, (α * a k + ((∫ x in atomBox θ k ε, tensorPoly ψ b0 x ∂μHat) -
          a k * tensorPoly ψ b0 (θ k))) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = α * (sparseMeasure a θ).real Set.univ +
          ((∫ x in supportNeighborhood θ ε, tensorPoly ψ b0 x ∂μHat) -
            ∑ k : Fin K, a k * tensorPoly ψ b0 (θ k)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sparseMeasure_univ ha, hsum_Hat]
    _ ≤ α * (sparseMeasure a θ).real Set.univ + 2 * (‖b0‖ + ‖b‖ / gBar) * δ' := by
        linarith [integral_add_compl (measurableSet_supportNeighborhood θ ε) hint_Hat,
          lem_3 hcont ha hμ₀ hμHat hQ,
          show 2 * (‖b0‖ + ‖b‖ / gBar) * δ' = 2 * ‖b0‖ * δ' + 2 * ‖b‖ * δ' / gBar by ring]

/-- Concrete counterexample with a positively oriented `T`-system (`M = 6 = 2K + 2`) and
`ε`-separated atoms (`ε = 1/3 ∈ (0, 1/2]`) showing that without pairwise disjoint `ε`-boxes
(`2 * ε < sep`), the literal near-support bound fails. -/
theorem lem_4_literal_counterexample :
    ∃ (ψ : Fin 1 → Fin 6 → ℝ → ℝ) (θ : Fin 2 → CubePoint 1) (a : Fin 2 → ℝ)
      (ε gBar α δ' : ℝ) (b b0 y : TensorSpace 1 6) (μHat : Measure (CubePoint 1)),
      (∀ i, Real.IsPosTchebychevSystemOn (ψ i) (Set.Icc 0 1)) ∧
      0 < ε ∧ ε ≤ 1 / 2 ∧ IsEpsSeparatedTuple θ ε ∧ (∀ k, 0 ≤ a k) ∧
      IsProgramSolution ψ y δ' (sparseMeasure a θ) ∧
      IsProgramSolution ψ y δ' μHat ∧
      IsDualCertQ ψ θ ε gBar b ∧
      IsDualCertQ0 ψ θ ε α
        (fun k ↦ if 0 < μHat.real (atomBox θ k ε) - a k then (1 : ℝ) else -1) b0 ∧
      α * (sparseMeasure a θ).real Set.univ + 2 * (‖b0‖ + ‖b‖ / gBar) * δ' <
        ∑ k : Fin 2, |μHat.real (atomBox θ k ε) - a k| := by
  classical
  let ψ : Fin 1 → Fin 6 → ℝ → ℝ := fun _ m t ↦ t ^ (m : ℕ)
  let θ : Fin 2 → CubePoint 1 := fun k ↦ mkCubePoint fun _ ↦ if k = 0 then (1 / 3 : ℝ) else 2 / 3
  let a : Fin 2 → ℝ := fun _ ↦ 1; let ε : ℝ := 1 / 3; let gBar : ℝ := 1
  let α : ℝ := 0; let δ' : ℝ := 1 / 6
  let b : TensorSpace 1 6 := mkTensor fun idx ↦ ![4 / 81, -4 / 9, 13 / 9, -2, 1, 0] (idx 0)
  let b0 : TensorSpace 1 6 := mkTensor fun idx ↦ if idx = 0 then 1 else 0
  let y : TensorSpace 1 6 := measureEval ψ (sparseMeasure a θ)
  let c₀ : CubePoint 1 := mkCubePoint fun _ ↦ (1 / 2 : ℝ)
  let μHat : Measure (CubePoint 1) := (2 : ℝ≥0∞) • Measure.dirac c₀
  have hsep : IsEpsSeparatedTuple θ ε := isEpsSeparatedTuple_iff.mpr
    ⟨fun k _ ↦ by fin_cases k <;> simp [θ, ε] <;> norm_num, fun k l hkl _ ↦ by
      fin_cases k <;> fin_cases l <;> first | exact (hkl rfl).elim | (simp [θ, ε]; norm_num)⟩
  have ha : ∀ k, 0 ≤ a k := fun _ ↦ zero_le_one
  have hc₀_cube : c₀ ∈ cubeSet 1 := mem_cubeSet.mpr fun _ ↦ by simp [c₀]; norm_num
  have hc₀_box : ∀ k : Fin 2, c₀ ∈ atomBox θ k ε := fun k ↦ ⟨hc₀_cube, fun _ ↦ by
    fin_cases k <;> simp [c₀, θ, ε] <;> norm_num⟩
  have hμHat_real : ∀ k : Fin 2, μHat.real (atomBox θ k ε) = 2 := fun k ↦ by
    simp [μHat, Measure.real, Measure.dirac_apply' c₀ (measurableSet_atomBox θ k ε), hc₀_box k]
  have hsum : ∀ f : (Fin 1 → Fin 6) → ℝ,
      ∑ idx : Fin 1 → Fin 6, f idx = ∑ m : Fin 6, f (fun _ ↦ m) := fun f ↦
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 6)) _ (fun m ↦ f (fun _ ↦ m))
      fun idx ↦ congrArg f (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)
  have hk : ∀ (idx : Fin 1 → Fin 6) (p : CubePoint 1),
      tensorKernel ψ idx p = (p 0) ^ (idx 0 : ℕ) := fun _ _ ↦ by
    rw [tensorKernel_apply, Fin.prod_univ_one]
  have hnorm_sub : ‖y - measureEval ψ μHat‖ ≤ δ' := by
    have hev_h : ∀ idx, measureEval ψ μHat idx = 2 * (1 / 2 : ℝ) ^ (idx 0 : ℕ) := fun idx ↦ by
      rw [measureEval_apply, integral_smul_measure, integral_dirac, smul_eq_mul, hk]; simp [c₀]
    have hsq : ‖y - measureEval ψ μHat‖ ^ 2 < (1 / 6 : ℝ) ^ 2 := by
      rw [norm_sq_tensorSpace, hsum]
      simp only [PiLp.sub_apply, show ∀ idx, y idx = measureEval ψ (sparseMeasure a θ) idx from
        fun _ ↦ rfl, measureEval_sparseMeasure ψ ha θ, hev_h, hk, Fin.sum_univ_two, a, θ]
      simp [Fin.sum_univ_six]; norm_num
    dsimp [δ']; nlinarith [norm_nonneg (y - measureEval ψ μHat)]
  have hμ₀_sol : IsProgramSolution ψ y δ' (sparseMeasure a θ) := isProgramSolution_iff.mpr
    ⟨inferInstance, sparseMeasure_supported_on a (hsep.mem_cubeSet (by norm_num [ε])),
      by simp [y, δ']⟩
  have hμHat_sol : IsProgramSolution ψ y δ' μHat :=
    isProgramSolution_iff.mpr ⟨⟨by simp [μHat]⟩, by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' c₀ (measurableSet_cubeSet 1).compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hc₀_cube), mul_zero], hnorm_sub⟩
  have hQ_poly : ∀ η : CubePoint 1, tensorPoly ψ b η = (η 0 - 1 / 3) ^ 2 * (η 0 - 2 / 3) ^ 2 :=
    fun η ↦ by rw [tensorPoly_apply, hsum]; simp [b, ψ, Fin.sum_univ_six]; ring
  have hQ0_poly : ∀ η : CubePoint 1, tensorPoly ψ b0 η = 1 := fun η ↦ by
    rw [tensorPoly_apply]; simp [b0, ψ]
  have hQ : IsDualCertQ ψ θ ε gBar b := by
    refine ⟨by norm_num [gBar], fun η _ ↦ by rw [hQ_poly]; positivity, fun η hη ↦ ?_,
      fun k ↦ by rw [hQ_poly]; fin_cases k <;> simp [θ]⟩
    exfalso; obtain ⟨h0, h1⟩ := mem_cubeSet.mp hη.1 0; apply hη.2; rw [mem_supportNeighborhood]
    by_cases hle : η 0 ≤ 2 / 3
    · exact ⟨0, mem_atomBox.mpr ⟨hη.1, fun i ↦ by
        rw [Fin.eq_zero i]; simp only [θ, ε, mkCubePoint_apply, Fin.isValue, ↓reduceIte]
        exact abs_le.mpr ⟨by linarith, by linarith⟩⟩⟩
    · exact ⟨1, mem_atomBox.mpr ⟨hη.1, fun i ↦ by
        rw [Fin.eq_zero i]; simp only [θ, ε, mkCubePoint_apply, Fin.isValue, Fin.one_eq_zero_iff]
        norm_num; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩⟩
  have hs1 : ∀ k : Fin 2, (if 0 < μHat.real (atomBox θ k ε) - a k then (1 : ℝ) else -1) = 1 :=
    fun k ↦ by rw [hμHat_real k]; norm_num [a]
  have hQ0 : IsDualCertQ0 ψ θ ε α
      (fun k ↦ if 0 < μHat.real (atomBox θ k ε) - a k then (1 : ℝ) else -1) b0 :=
    ⟨le_rfl, zero_le_one, fun k ↦ Or.inl (hs1 k), fun η _ ↦ by rw [hQ0_poly]; norm_num,
      fun k _ η _ ↦ by rw [hQ0_poly], fun k _ ↦ hQ0_poly (θ k),
      fun k hk ↦ by dsimp only at hk; rw [hs1 k] at hk; norm_num at hk⟩
  have hnorm_b : ‖b‖ < 3 := by
    have hsq : ‖b‖ ^ 2 < 3 ^ 2 := by
      rw [norm_sq_tensorSpace, hsum]; simp [b, Fin.sum_univ_six]; norm_num
    nlinarith [norm_nonneg b]
  have hnorm_b0 : ‖b0‖ = 1 := by
    have hsq : ‖b0‖ ^ 2 = 1 := by rw [norm_sq_tensorSpace]; simp [b0]
    nlinarith [norm_nonneg b0]
  refine ⟨ψ, θ, a, ε, gBar, α, δ', b, b0, y, μHat,
    fun _ ↦ Real.isPosTchebychevSystemOn_monomial 6 (Set.Icc 0 1), by norm_num [ε],
    by norm_num [ε], hsep, ha, hμ₀_sol, hμHat_sol, hQ, hQ0, ?_⟩
  rw [hnorm_b0, sparseMeasure_univ ha, Fin.sum_univ_two, Fin.sum_univ_two,
    hμHat_real 0, hμHat_real 1]
  simp only [α, gBar, δ', a]; nlinarith

end TailAndNearBounds

/-! ### 4. Generalized Wasserstein Error Bound and Counterexample -/

section WassersteinErrorBound

/-- Sharp generalized Wasserstein error bound separating `μ₀ = sparseMeasure a θ` and `μHat`. -/
theorem prop_0_sharp {d M K : ℕ} (hd : 0 < d) {ψ : Fin d → Fin M → ℝ → ℝ}
    (hcont : ∀ i m, ContinuousOn (ψ i m) (Set.Icc 0 1))
    {θ : Fin K → CubePoint d} {a : Fin K → ℝ} {ε sep gBar α δ' : ℝ}
    {y b b0 : TensorSpace d M} {μHat : Measure (CubePoint d)}
    (hε : 0 ≤ ε) (hsep : IsEpsSeparatedTuple θ sep) (hsep_lt : 2 * ε < sep)
    (ha : ∀ k, 0 ≤ a k) (hμ₀ : IsProgramSolution ψ y δ' (sparseMeasure a θ))
    (hμHat : IsProgramSolution ψ y δ' μHat) (hQ : IsDualCertQ ψ θ ε gBar b)
    (hQ0 : IsDualCertQ0 ψ θ ε α
      (fun k ↦ if 0 < μHat.real (atomBox θ k ε) - a k then (1 : ℝ) else -1) b0) :
    genWassDist (sparseMeasure a θ) μHat ≤
      (4 * ‖b‖ / gBar + 2 * ‖b0‖) * δ' +
        ((d : ℝ) * ε + α) * (sparseMeasure a θ).real Set.univ := by
  classical
  have : IsFiniteMeasure μHat := hμHat.isFiniteMeasure
  have hdisj := pairwise_disjoint_atomBox_of_sep hd hsep hsep_lt
  let m : Fin K → ℝ := fun k ↦ min (a k) (μHat.real (atomBox θ k ε))
  let w : Fin K → ℝ≥0∞ := fun k ↦
    if 0 < μHat.real (atomBox θ k ε) then ENNReal.ofReal (m k / μHat.real (atomBox θ k ε)) else 0
  let ν : Fin K → Measure (CubePoint d) := fun k ↦ w k • μHat.restrict (atomBox θ k ε)
  let π : Measure (CubePoint d × CubePoint d) := ∑ k : Fin K, (Measure.dirac (θ k)).prod (ν k)
  have hm_nn : ∀ k, 0 ≤ m k := fun k ↦ le_min (ha k) measureReal_nonneg
  have hw_le : ∀ k, w k ≤ 1 := fun k ↦ by
    dsimp [w]; split_ifs with hpos
    · exact ENNReal.ofReal_le_one.mpr ((div_le_one hpos).mpr (min_le_right _ _))
    · exact zero_le_one
  have hν_fin : ∀ k, IsFiniteMeasure (ν k) := fun k ↦ ⟨by
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ((hw_le k).trans_lt ENNReal.one_lt_top) (measure_lt_top μHat _)⟩
  have hν_univ : ∀ k, ν k Set.univ = ENNReal.ofReal (m k) := fun k ↦ by
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, w]; split_ifs with hpos
    · rw [← ofReal_measureReal (s := atomBox θ k ε),
        ← ENNReal.ofReal_mul (div_nonneg (hm_nn k) measureReal_nonneg), div_mul_cancel₀ _ hpos.ne']
    · have hm0 : m k = 0 := le_antisymm
        ((min_le_right _ _).trans (le_antisymm (not_lt.mp hpos) measureReal_nonneg).le) (hm_nn k)
      rw [hm0]; simp
  have hsub : IsSubCoupling π (sparseMeasure a θ) μHat := by
    refine ⟨Measure.le_iff.mpr fun S hS ↦ ?_, Measure.le_iff.mpr fun S hS ↦ ?_⟩
    · rw [Measure.fst_apply hS, ← Set.prod_univ, FunLike.coe_sum, Finset.sum_apply,
        sparseMeasure_def, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have := hν_fin k; rw [Measure.prod_prod, hν_univ k, smul_apply, smul_eq_mul, mul_comm]
      gcongr; exact min_le_left _ _
    · rw [Measure.snd_apply hS, ← Set.univ_prod, FunLike.coe_sum, Finset.sum_apply]
      have hsum_le : ∑ k : Fin K, ((Measure.dirac (θ k)).prod (ν k)) (Set.univ ×ˢ S) ≤
          ∑ k : Fin K, μHat (S ∩ atomBox θ k ε) := Finset.sum_le_sum fun k _ ↦ by
        have := hν_fin k; rw [Measure.prod_prod, measure_univ, one_mul, smul_apply, smul_eq_mul,
          Measure.restrict_apply hS]; exact mul_le_of_le_one_left bot_le (hw_le k)
      refine hsum_le.trans ?_
      rw [← measure_biUnion_finset (fun k _ l _ hkl ↦ (hdisj k l hkl).mono
        Set.inter_subset_right Set.inter_subset_right)
        (fun k _ ↦ hS.inter (measurableSet_atomBox θ k ε))]
      exact measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)
  have hπ_univ : π Set.univ = ENNReal.ofReal (∑ k : Fin K, m k) := by
    rw [← Set.univ_prod_univ, FunLike.coe_sum, Finset.sum_apply,
      ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hm_nn k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have := hν_fin k; rw [Measure.prod_prod, measure_univ, one_mul, hν_univ k]
  have hmass_abs : ((sparseMeasure a θ) Set.univ - π Set.univ) + (μHat Set.univ - π Set.univ) =
      ENNReal.ofReal (∑ k : Fin K, |μHat.real (atomBox θ k ε) - a k|) +
        μHat (supportNeighborhood θ ε)ᶜ := by
    have hμ₀_sub : (sparseMeasure a θ) Set.univ - π Set.univ =
        ENNReal.ofReal (∑ k : Fin K, (a k - m k)) := by
      rw [← ofReal_measureReal, sparseMeasure_univ ha, hπ_univ,
        ← ENNReal.ofReal_sub _ (Finset.sum_nonneg fun k _ ↦ hm_nn k), Finset.sum_sub_distrib]
    have hμHat_sub : μHat Set.univ - π Set.univ =
        ENNReal.ofReal (∑ k : Fin K, (μHat.real (atomBox θ k ε) - m k)) +
          μHat (supportNeighborhood θ ε)ᶜ := by
      have hsplit : μHat Set.univ = ENNReal.ofReal (∑ k : Fin K, μHat.real (atomBox θ k ε)) +
          μHat (supportNeighborhood θ ε)ᶜ := by
        rw [← measure_add_measure_compl (measurableSet_supportNeighborhood θ ε),
          show supportNeighborhood θ ε = ⋃ k ∈ (Finset.univ : Finset (Fin K)), atomBox θ k ε
            from by ext x; simp,
          measure_biUnion_finset (fun k _ l _ hkl ↦ hdisj k l hkl)
            (fun k _ ↦ measurableSet_atomBox θ k ε),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ (ofReal_measureReal (s := atomBox θ k ε)).symm
      rw [hsplit, show ∑ k : Fin K, μHat.real (atomBox θ k ε) =
          (∑ k : Fin K, (μHat.real (atomBox θ k ε) - m k)) + ∑ k : Fin K, m k by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        ENNReal.ofReal_add (Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (min_le_right _ _))
          (Finset.sum_nonneg fun k _ ↦ hm_nn k),
        ← hπ_univ, add_right_comm, ENNReal.add_sub_cancel_right (hπ_univ ▸ ENNReal.ofReal_ne_top)]
    rw [hμ₀_sub, hμHat_sub, ← add_assoc,
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (min_le_left _ _))
        (Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (min_le_right _ _)), ← Finset.sum_add_distrib]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases le_total (a k) (μHat.real (atomBox θ k ε)) with hle | hle <;>
      [rw [min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)];
        rw [min_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]] <;> ring
  have hdε : 0 ≤ (d : ℝ) * ε := mul_nonneg (Nat.cast_nonneg d) hε
  have htrans_le : eLpNorm (fun z : CubePoint d × CubePoint d ↦ edist z.1 z.2) 1 π ≤
      ENNReal.ofReal ((d : ℝ) * ε * ∑ k : Fin K, a k) := by
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
    simp only [eNorm_eq_self, show π = ∑ k : Fin K, (Measure.dirac (θ k)).prod (ν k) from rfl,
      lintegral_finsetSum_measure]
    have hterm : ∀ k : Fin K, ∫⁻ z, edist z.1 z.2 ∂((Measure.dirac (θ k)).prod (ν k)) ≤
        ENNReal.ofReal ((d : ℝ) * ε * a k) := fun k ↦ by
      have := hν_fin k; rw [lintegral_prod _ measurable_edist.aemeasurable, lintegral_dirac]
      have hae : ∀ᵐ y ∂(ν k), edist (θ k) y ≤ ENNReal.ofReal ((d : ℝ) * ε) := by
        rw [ae_iff]
        have hnull : (ν k) {y | ¬edist (θ k) y ≤ ENNReal.ofReal ((d : ℝ) * ε)} ≤
            w k * μHat ({y | ¬edist (θ k) y ≤ ENNReal.ofReal ((d : ℝ) * ε)} ∩ atomBox θ k ε) := by
          simp only [ν, smul_apply, smul_eq_mul,
            Measure.restrict_apply' (measurableSet_atomBox θ k ε)]; exact le_rfl
        have hemp : {y | ¬edist (θ k) y ≤ ENNReal.ofReal ((d : ℝ) * ε)} ∩ atomBox θ k ε = ∅ := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro hne hy; apply hne; rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
          rw [dist_cubePoint_eq]
          calc ∑ i : Fin d, |θ k i - y i|
              = ∑ i : Fin d, |y i - θ k i| := Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
            _ ≤ ∑ _ : Fin d, ε := Finset.sum_le_sum fun i _ ↦ (mem_atomBox.mp hy).2 i
            _ = (d : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]
        rw [hemp, measure_empty, mul_zero] at hnull; exact nonpos_iff_eq_zero.1 hnull
      calc ∫⁻ y, edist (θ k) y ∂(ν k) ≤ ∫⁻ _, ENNReal.ofReal ((d : ℝ) * ε) ∂(ν k) :=
            lintegral_mono_ae hae
        _ = ENNReal.ofReal ((d : ℝ) * ε) * ν k Set.univ := lintegral_const _
        _ = ENNReal.ofReal ((d : ℝ) * ε * m k) := by rw [hν_univ k, ← ENNReal.ofReal_mul hdε]
        _ ≤ ENNReal.ofReal ((d : ℝ) * ε * a k) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_left _ _) hdε)
    calc ∑ k : Fin K, ∫⁻ z, edist z.1 z.2 ∂((Measure.dirac (θ k)).prod (ν k))
        ≤ ∑ k : Fin K, ENNReal.ofReal ((d : ℝ) * ε * a k) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ENNReal.ofReal ((d : ℝ) * ε * ∑ k : Fin K, a k) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg hdε (ha k)), Finset.mul_sum]
  have hEDist : genWassersteinEDist 1 1 1 (sparseMeasure a θ) μHat ≤
      ENNReal.ofReal (∑ k : Fin K, |μHat.real (atomBox θ k ε) - a k|) +
        μHat (supportNeighborhood θ ε)ᶜ + ENNReal.ofReal ((d : ℝ) * ε * ∑ k : Fin K, a k) :=
    (genWassersteinEDist_le_of_isSubCoupling (p := 1) hsub).trans (by
      rw [one_mul, one_mul, hmass_abs]; exact add_le_add le_rfl htrans_le)
  have hdist_le : genWassDist (sparseMeasure a θ) μHat ≤
      (∑ k : Fin K, |μHat.real (atomBox θ k ε) - a k|) +
        μHat.real (supportNeighborhood θ ε)ᶜ + (d : ℝ) * ε * (sparseMeasure a θ).real Set.univ := by
    have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top, measure_ne_top μHat _⟩, ENNReal.ofReal_ne_top⟩) hEDist
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, measure_ne_top μHat _⟩)
        ENNReal.ofReal_ne_top, ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top μHat _),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg hdε (Finset.sum_nonneg fun k _ ↦ ha k)),
      ← sparseMeasure_univ ha,
      show (μHat (supportNeighborhood θ ε)ᶜ).toReal = μHat.real (supportNeighborhood θ ε)ᶜ from
        rfl] at htoReal
    simpa only [genWassDist_def, genWassersteinDist_def, ENNReal.coe_one] using htoReal
  have hlem3 := lem_3 hcont ha hμ₀ hμHat hQ
  have hlem4 := lem_4_repaired hd hcont hsep hsep_lt ha hμ₀ hμHat hQ hQ0
  linarith [show (4 * ‖b‖ / gBar + 2 * ‖b0‖) * δ' =
      2 * ‖b‖ * δ' / gBar + 2 * (‖b0‖ + ‖b‖ / gBar) * δ' by ring,
    show ((d : ℝ) * ε + α) * (sparseMeasure a θ).real Set.univ =
      α * (sparseMeasure a θ).real Set.univ + (d : ℝ) * ε * (sparseMeasure a θ).real Set.univ by
      ring]

/-- Repaired generalized Wasserstein error bound from the dual certificates `Q` and `Q⁰`,
including the dimensional factor `d * ε` for the `ℓ₁` ground metric on `ℓ_∞` boxes. -/
theorem prop_0_repaired {d M K : ℕ} (hd : 0 < d) {ψ : Fin d → Fin M → ℝ → ℝ}
    (hcont : ∀ i m, ContinuousOn (ψ i m) (Set.Icc 0 1))
    {θ : Fin K → CubePoint d} {a : Fin K → ℝ} {ε sep gBar α δ' : ℝ}
    {y b b0 : TensorSpace d M} {μHat : Measure (CubePoint d)}
    (hε : 0 ≤ ε) (hsep : IsEpsSeparatedTuple θ sep) (hsep_lt : 2 * ε < sep)
    (ha : ∀ k, 0 ≤ a k) (hμ₀ : IsProgramSolution ψ y δ' (sparseMeasure a θ))
    (hμHat : IsProgramSolution ψ y δ' μHat) (hQ : IsDualCertQ ψ θ ε gBar b)
    (hQ0 : IsDualCertQ0 ψ θ ε α
      (fun k ↦ if 0 < μHat.real (atomBox θ k ε) - a k then (1 : ℝ) else -1) b0) :
    genWassDist (sparseMeasure a θ) μHat ≤
      (8 * ‖b‖ / gBar + 6 * ‖b0‖) * δ' +
        ((d : ℝ) * ε + 3 * α) * (sparseMeasure a θ).real Set.univ := by
  have hsharp := prop_0_sharp hd hcont hε hsep hsep_lt ha hμ₀ hμHat hQ hQ0
  obtain ⟨hgBar, _, _, _⟩ := isDualCertQ_iff.mp hQ
  obtain ⟨hα0, _, _, _, _, _, _⟩ := isDualCertQ0_iff.mp hQ0
  have hδ : 0 ≤ δ' := (norm_nonneg _).trans hμ₀.norm_sub_le
  have h1 : 4 * ‖b‖ / gBar ≤ 8 * ‖b‖ / gBar := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (norm_nonneg b) hgBar.le)
  exact hsharp.trans (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add h1 (by linarith [norm_nonneg b0])) hδ)
    (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg))

/-- Concrete counterexample at `d = 4, K = 1, M = 10` with a positively oriented `T`-system
showing that the dimensional factor `d` in `(d * ε + 3 * α)` cannot be replaced by `1`. -/
theorem prop_0_literal_counterexample :
    ∃ (ψ : Fin 4 → Fin 10 → ℝ → ℝ) (θ : Fin 1 → CubePoint 4) (a : Fin 1 → ℝ)
      (ε sep gBar α δ' : ℝ) (b b0 y : TensorSpace 4 10) (μHat : Measure (CubePoint 4)),
      (∀ i : Fin 4, Real.IsPosTchebychevSystemOn (ψ i) (Set.Icc 0 1)) ∧
      0 < ε ∧ 2 * ε < sep ∧ IsEpsSeparatedTuple θ sep ∧ (∀ k, 0 ≤ a k) ∧
      IsProgramSolution ψ y δ' (sparseMeasure a θ) ∧
      IsProgramSolution ψ y δ' μHat ∧
      IsDualCertQ ψ θ ε gBar b ∧
      IsDualCertQ0 ψ θ ε α
        (fun k ↦ if 0 < μHat.real (atomBox θ k ε) - a k then (1 : ℝ) else -1) b0 ∧
      (8 * ‖b‖ / gBar + 6 * ‖b0‖) * δ' + (ε + 3 * α) * (sparseMeasure a θ).real Set.univ <
        genWassDist (sparseMeasure a θ) μHat := by
  classical
  let w : Fin 10 → ℝ := fun m ↦ if (m : ℕ) = 0 ∨ (m : ℕ) = 8 then 1 else (2 : ℝ) ^ (-40 : ℤ)
  let ψ : Fin 4 → Fin 10 → ℝ → ℝ := fun _ m t ↦ w m * (t - 1 / 2) ^ (m : ℕ)
  let cCenter : CubePoint 4 := mkCubePoint fun _ ↦ (1 / 2 : ℝ)
  let cPert : CubePoint 4 := mkCubePoint fun _ ↦ (9 / 16 : ℝ)
  let θ : Fin 1 → CubePoint 4 := fun _ ↦ cCenter; let a : Fin 1 → ℝ := fun _ ↦ 1
  let ε : ℝ := 1 / 5; let sep : ℝ := 1 / 2; let gBar : ℝ := (1 / 5 : ℝ) ^ 8; let α : ℝ := 0
  let μ₀ : Measure (CubePoint 4) := sparseMeasure a θ
  let μHat : Measure (CubePoint 4) := Measure.dirac cPert
  let y : TensorSpace 4 10 := measureEval ψ μ₀
  let δ' : ℝ := ‖measureEval ψ μ₀ - measureEval ψ μHat‖
  let eIdx : Fin 4 → Fin 4 → Fin 10 := fun i j ↦ if j = i then ⟨8, by decide⟩ else 0
  let basisTensor : (Fin 4 → Fin 10) → TensorSpace 4 10 := fun α₀ ↦
    mkTensor fun idx ↦ if idx = α₀ then 1 else 0
  let b : TensorSpace 4 10 := ∑ i : Fin 4, basisTensor (eIdx i)
  let b0 : TensorSpace 4 10 := -basisTensor (fun _ ↦ 0)
  have hTsys : ∀ i : Fin 4, Real.IsPosTchebychevSystemOn (ψ i) (Set.Icc 0 1) := fun i ↦ by
    refine Real.isPosTchebychevSystemOn_iff.mpr ⟨fun m ↦
      (continuous_const.mul ((continuous_id.sub continuous_const).pow _)).continuousOn,
      fun t ht _ ↦ ?_⟩
    rw [show (Matrix.of fun j m ↦ ψ i m (t j)) = Matrix.of fun j m ↦
      w m * (Matrix.of fun r s : Fin 10 ↦ (t r - 1 / 2) ^ (s : ℕ)) j m from rfl,
      Matrix.det_mul_row]
    exact mul_pos (Finset.prod_pos fun m _ ↦ by dsimp [w]; split_ifs <;> positivity)
      ((Real.isPosTchebychevSystemOn_iff.mp (Real.isPosTchebychevSystemOn_monomial 10
        Set.univ)).2 (fun j ↦ t j - 1 / 2) (fun _ _ h ↦ sub_lt_sub_right (ht h) _)
        (fun _ ↦ Set.mem_univ _))
  have hsep : IsEpsSeparatedTuple θ sep := isEpsSeparatedTuple_iff.mpr
    ⟨fun _ _ ↦ by simp [θ, cCenter, sep]; norm_num,
     fun _ _ hkl _ ↦ (hkl (Subsingleton.elim _ _)).elim⟩
  have ha : ∀ k, 0 ≤ a k := fun _ ↦ zero_le_one
  have hcPert_cube : cPert ∈ cubeSet 4 := mem_cubeSet.mpr fun _ ↦ by simp [cPert]; norm_num
  have hcPert_box : cPert ∈ atomBox θ 0 ε := mem_atomBox.mpr
    ⟨hcPert_cube, fun _ ↦ by simp [θ, cCenter, cPert, ε]; norm_num⟩
  have hμ₀_sol : IsProgramSolution ψ y δ' μ₀ := isProgramSolution_iff.mpr ⟨inferInstance,
    sparseMeasure_supported_on a (hsep.mem_cubeSet (by norm_num [sep])), by simp [y, δ']⟩
  have hμHat_sol : IsProgramSolution ψ y δ' μHat := isProgramSolution_iff.mpr ⟨inferInstance, by
    rw [Measure.dirac_apply' cPert (measurableSet_cubeSet 4).compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hcPert_cube)], le_rfl⟩
  have hbasis_norm : ∀ α₀, ‖basisTensor α₀‖ = 1 := fun α₀ ↦ by
    have hsq : ‖basisTensor α₀‖ ^ 2 = 1 := by
      rw [norm_sq_tensorSpace]; simp [basisTensor, Finset.sum_ite_eq']
    nlinarith [norm_nonneg (basisTensor α₀)]
  have hQ_poly : ∀ η : CubePoint 4, tensorPoly ψ b η = ∑ i : Fin 4, (η i - 1 / 2) ^ 8 := fun η ↦ by
    rw [show b = ∑ i : Fin 4, basisTensor (eIdx i) from rfl, tensorPoly_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tensorPoly_apply]; simp only [basisTensor, mkTensor_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, tensorKernel_apply]
    rw [Finset.prod_eq_single i]
    · simp [eIdx, ψ, w]
    · intro j _ hj; simp [eIdx, hj, ψ, w]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hQ0_poly : ∀ η : CubePoint 4, tensorPoly ψ b0 η = -1 := fun η ↦ by
    rw [show b0 = (-1 : ℝ) • basisTensor (fun _ ↦ 0) from by simp [b0], tensorPoly_smul,
      tensorPoly_apply]; simp [basisTensor, tensorKernel_apply, ψ, w]
  have hQ : IsDualCertQ ψ θ ε gBar b := by
    refine ⟨by positivity, fun η _ ↦ ?_, fun η hη ↦ ?_, fun k ↦ by rw [hQ_poly]; simp [θ, cCenter]⟩
    · rw [hQ_poly]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
    have hex : ∃ i : Fin 4, ε < |η i - cCenter i| := by
      by_contra hno; push Not at hno
      exact hη.2 (mem_supportNeighborhood.mpr ⟨0, mem_atomBox.mpr ⟨hη.1, hno⟩⟩)
    obtain ⟨i₀, hi₀⟩ := hex
    have hsq : (1 / 5 : ℝ) ^ 2 ≤ (η i₀ - 1 / 2) ^ 2 := by
      rw [← sq_abs (η i₀ - 1 / 2)]
      exact pow_le_pow_left₀ (by norm_num) (by simpa [cCenter, ε] using hi₀.le) 2
    have hpow : (1 / 5 : ℝ) ^ 8 ≤ (η i₀ - 1 / 2) ^ 8 :=
      calc (1 / 5 : ℝ) ^ 8 = ((1 / 5 : ℝ) ^ 2) ^ 4 := by ring
        _ ≤ ((η i₀ - 1 / 2) ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hsq 4
        _ = (η i₀ - 1 / 2) ^ 8 := by ring
    rw [hQ_poly]; exact hpow.trans (Finset.single_le_sum (f := fun j : Fin 4 ↦ (η j - 1 / 2) ^ 8)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i₀))
  have hs0 : ∀ k : Fin 1, (if 0 < μHat.real (atomBox θ k ε) - a k then (1 : ℝ) else -1) = -1 :=
    fun k ↦ by rw [Fin.eq_zero k]; simp [μHat, Measure.real,
      Measure.dirac_apply' cPert (measurableSet_atomBox θ 0 ε), hcPert_box, a]
  have hQ0 : IsDualCertQ0 ψ θ ε α
      (fun k ↦ if 0 < μHat.real (atomBox θ k ε) - a k then (1 : ℝ) else -1) b0 :=
    ⟨le_rfl, zero_le_one, fun k ↦ Or.inr (hs0 k), fun η _ ↦ by rw [hQ0_poly],
      fun k hk ↦ by dsimp only at hk; rw [hs0 k] at hk; norm_num at hk,
      fun k hk ↦ by dsimp only at hk; rw [hs0 k] at hk; norm_num at hk,
      fun _ _ ↦ by rw [hQ0_poly]; ring⟩
  have hnorm_b : ‖b‖ ≤ 4 := (norm_sum_le _ _).trans_eq (by simp [hbasis_norm])
  have hnorm_b0 : ‖b0‖ = 1 := by
    rw [show b0 = -basisTensor (fun _ ↦ 0) from rfl, norm_neg, hbasis_norm]
  have hμ₀_dirac : μ₀ = Measure.dirac cCenter := by
    rw [show μ₀ = sparseMeasure a θ from rfl, sparseMeasure_def, Fin.sum_univ_one]; simp [a, θ]
  have hδ_sq : δ' ^ 2 ≤ (1 + (2 : ℝ) ^ (-64 : ℤ) + 10 * (2 : ℝ) ^ (-88 : ℤ)) ^ 4 - 1 := by
    have hk0_p : tensorKernel ψ 0 cPert = 1 := by rw [tensorKernel_apply]; simp [ψ, w]
    have hμ₀_eval : ∀ idx : Fin 4 → Fin 10, measureEval ψ μ₀ idx = if idx = 0 then 1 else 0 :=
      fun idx ↦ by
        rw [hμ₀_dirac, measureEval_apply, integral_dirac, tensorKernel_apply]
        split_ifs with h0
        · subst h0; simp [ψ, w]
        · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp h0
          have hne : (idx i₀ : ℕ) ≠ 0 := fun h ↦ hi₀ (Fin.ext h)
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [ψ, cCenter, hne])
    have hsq_eq : δ' ^ 2 = (∑ idx : Fin 4 → Fin 10, (tensorKernel ψ idx cPert) ^ 2) - 1 := by
      rw [show δ' = ‖measureEval ψ μ₀ - measureEval ψ μHat‖ from rfl, norm_sq_tensorSpace]
      simp_rw [show ∀ idx, ((measureEval ψ μ₀ - measureEval ψ μHat) idx) ^ 2 =
        (tensorKernel ψ idx cPert) ^ 2 - if idx = 0 then 1 else 0 from fun idx ↦ by
          rw [PiLp.sub_apply, hμ₀_eval, measureEval_apply, integral_dirac]
          split_ifs with h0 <;> [rw [h0, hk0_p]; skip] <;> ring,
        Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp
    have hfactor : ∑ idx : Fin 4 → Fin 10, (tensorKernel ψ idx cPert) ^ 2 =
        ∏ i : Fin 4, ∑ m : Fin 10, (ψ i m (9 / 16)) ^ 2 := by
      simp_rw [show ∀ idx : Fin 4 → Fin 10,
        (tensorKernel ψ idx cPert) ^ 2 = ∏ i : Fin 4, (ψ i (idx i) (9 / 16)) ^ 2 from fun idx ↦ by
          rw [tensorKernel_apply, Finset.prod_pow]; simp [cPert]]
      exact (Fintype.prod_sum fun i m ↦ (ψ i m (9 / 16)) ^ 2).symm
    have hrow : ∀ i : Fin 4, ∑ m : Fin 10, (ψ i m (9 / 16)) ^ 2 ≤
        1 + (2 : ℝ) ^ (-64 : ℤ) + 10 * (2 : ℝ) ^ (-88 : ℤ) := fun i ↦
      calc ∑ m : Fin 10, (ψ i m (9 / 16)) ^ 2
          ≤ ∑ m : Fin 10, (if m = 0 then (1 : ℝ) else if m = ⟨8, by decide⟩ then
              (2 : ℝ) ^ (-64 : ℤ) else (2 : ℝ) ^ (-88 : ℤ)) :=
            Finset.sum_le_sum fun m _ ↦ by fin_cases m <;> simp [ψ, w] <;> norm_num
        _ ≤ 1 + (2 : ℝ) ^ (-64 : ℤ) + 10 * (2 : ℝ) ^ (-88 : ℤ) := by norm_num [Fin.sum_univ_succ]
    rw [hsq_eq, hfactor]
    have hprod_le : ∏ i : Fin 4, ∑ m : Fin 10, (ψ i m (9 / 16)) ^ 2 ≤
        ∏ _ : Fin 4, (1 + (2 : ℝ) ^ (-64 : ℤ) + 10 * (2 : ℝ) ^ (-88 : ℤ)) := by
      gcongr with i _; exact hrow i
    simpa [Finset.prod_const] using sub_le_sub_right hprod_le 1
  have hδ_mul : (8 * ‖b‖ / gBar + 6 * ‖b0‖) * δ' < 1 / 20 := by
    have hcoeff_le : 8 * ‖b‖ / gBar + 6 * ‖b0‖ ≤ 8 * 4 / (1 / 5 : ℝ) ^ 8 + 6 := by
      rw [hnorm_b0, mul_one]; gcongr
    have hsq_lt : ((8 * ‖b‖ / gBar + 6 * ‖b0‖) * δ') ^ 2 < (1 / 20 : ℝ) ^ 2 :=
      calc ((8 * ‖b‖ / gBar + 6 * ‖b0‖) * δ') ^ 2
          = (8 * ‖b‖ / gBar + 6 * ‖b0‖) ^ 2 * δ' ^ 2 := by ring
        _ ≤ (8 * 4 / (1 / 5 : ℝ) ^ 8 + 6) ^ 2 *
              ((1 + (2 : ℝ) ^ (-64 : ℤ) + 10 * (2 : ℝ) ^ (-88 : ℤ)) ^ 4 - 1) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hcoeff_le 2) hδ_sq (sq_nonneg _)
              (by positivity)
        _ < (1 / 20 : ℝ) ^ 2 := by norm_num
    nlinarith [show (0 : ℝ) ≤ 8 * ‖b‖ / gBar + 6 * ‖b0‖ from by positivity,
      show (0 : ℝ) ≤ δ' from norm_nonneg _]
  have hGW : genWassDist μ₀ μHat = 1 / 4 := by
    rw [hμ₀_dirac, genWassDist_def,
      genWassersteinDist_dirac_dirac 1 1 le_rfl ENNReal.one_ne_top cCenter cPert,
      show dist cCenter cPert = 1 / 4 by rw [dist_cubePoint_eq]; simp [cCenter, cPert]; norm_num]
    norm_num
  have hmass_μ₀ : μ₀.real Set.univ = 1 := by
    rw [show μ₀ = sparseMeasure a θ from rfl, sparseMeasure_univ ha]; simp [a]
  refine ⟨ψ, θ, a, ε, sep, gBar, α, δ', b, b0, y, μHat,
    hTsys, by norm_num [ε], by norm_num [ε, sep], hsep, ha, hμ₀_sol, hμHat_sol, hQ, hQ0, ?_⟩
  rw [hGW, hmass_μ₀]; simp only [α, ε]; linarith

end WassersteinErrorBound

end Papers.arxiv_2210_09979
