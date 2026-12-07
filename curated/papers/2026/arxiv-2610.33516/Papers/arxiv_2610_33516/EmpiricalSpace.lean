module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Zozoulenko, Daniel Falkowski, Thomas
   Cass, Lukas Gonon, "Affine-invariant Cubic Newton with Weak Learners", arXiv:2610.33516 (v1),
   https://arxiv.org/abs/2610.33516. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Empirical Boosting Space and Axis-Aligned Decision Tree Families

This module formalizes the empirical Hilbert space $\mathcal{H}_X = \mathcal{L}^2(\widehat{\nu}_n)$,
its $L^2(\widehat{\nu}_n)$ isometric equivalence, axis-aligned decision trees, leaf subspaces, and
finite tree templates from Section 4.1 (`sec:gradient-boosting`) of Nikita Zozoulenko,
Daniel Falkowski, Thomas Cass, and Lukas Gonon, *Affine-invariant Cubic Newton with Weak Learners*
(`arXiv:2610.33516v1`).

## Main declarations

- **Empirical Hilbert space**: `EmpiricalVec`, equipped with `AddCommGroup`, `Module ℝ`,
  `NormedAddCommGroup`, `InnerProductSpace ℝ` with normalized empirical inner product
  `⟪u, v⟫_ℝ = (n : ℝ)⁻¹ * ∑ i, u.ofFun i * v.ofFun i`, `CompleteSpace`, `FiniteDimensional ℝ`
  (`finrank_empiricalVec`), `MeasurableSpace`, `BorelSpace`, and the linear isometry equivalence
  `toEuclidean : EmpiricalVec n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`.
- **Empirical measure & $L^2(\widehat{\nu}_n)$ bridge**: `empiricalMeasure`,
  `isProbabilityMeasure_empiricalMeasure`, and the linear isometry equivalence
  `empiricalVecLpEquiv : EmpiricalVec n ≃ₗᵢ[ℝ] MeasureTheory.Lp ℝ 2 (empiricalMeasure x)` for
  injective sample configurations.
- **Axis-aligned decision trees & leaf subspaces**: `AxisAlignedTree`, `depth`, `eval`, `leafPath`,
  `relabel`, `evalVec`, `leafSubspace`, `treeClass`, `mem_treeClass_iff_exists_leafSubspace`,
  `isScalable_treeClass`, `leafPath_card_le_two_pow`, and `finrank_leafSubspace_le_two_pow`.
- **Finite tree template representation**: `TreeTemplate` with `Fintype`, `TreeTemplate.toTree`,
  `toTree_depth_le`, `exists_template_leafSubspace_eq`, and `treeClass_eq_iUnion_leafSubspace`.

## Source correspondence

Reference: `references.tex` (`arXiv:2610.33516v1`).

- `sec:gradient-boosting` — `EmpiricalVec`, `empiricalMeasure`, `empiricalVecLpEquiv`,
  `AxisAlignedTree`, `leafSubspace`, `treeClass`, `isScalable_treeClass`.

## Formalization notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2610_33516

/-! ### Empirical vector space -/

section EmpiricalVec

/-- Empirical function vector on `n` sample points, identified with `Fin n → ℝ` and equipped with
the normalized empirical inner product `(n : ℝ)⁻¹ * ∑ i, u.ofFun i * v.ofFun i`. -/
@[ext]
structure EmpiricalVec (n : ℕ) where
  /-- Coordinate evaluation on the sample indices `Fin n`. -/
  ofFun : Fin n → ℝ

variable {n : ℕ}

section Instances

/-- Core `AddCommGroup` structure on `EmpiricalVec n` inherited pointwise from `Fin n → ℝ`. -/
@[expose, instance_reducible]
def EmpiricalVec.addCommGroupCore (n : ℕ) : AddCommGroup (EmpiricalVec n) where
  add u v := ⟨u.ofFun + v.ofFun⟩
  add_assoc u v w := by ext i; exact add_assoc (u.ofFun i) (v.ofFun i) (w.ofFun i)
  zero := ⟨0⟩
  zero_add u := by ext i; exact zero_add (u.ofFun i)
  add_zero u := by ext i; exact add_zero (u.ofFun i)
  nsmul k u := ⟨k • u.ofFun⟩
  nsmul_zero u := by ext i; exact zero_nsmul (u.ofFun i)
  nsmul_succ k u := by ext i; exact succ_nsmul (u.ofFun i) k
  neg u := ⟨-u.ofFun⟩
  zsmul k u := ⟨k • u.ofFun⟩
  zsmul_zero' u := by ext i; exact zero_zsmul (u.ofFun i)
  zsmul_succ' k u := by
    ext i
    change ((k + 1 : ℕ) : ℤ) • u.ofFun i = (k : ℤ) • u.ofFun i + u.ofFun i
    simp [add_smul]
  zsmul_neg' k u := by
    ext i
    change Int.negSucc k • u.ofFun i = -(((k + 1 : ℕ) : ℤ) • u.ofFun i)
    simp [Int.negSucc_eq]; ring
  neg_add_cancel u := by ext i; exact neg_add_cancel (u.ofFun i)
  add_comm u v := by ext i; exact add_comm (u.ofFun i) (v.ofFun i)
  sub u v := ⟨u.ofFun - v.ofFun⟩
  sub_eq_add_neg u v := by ext i; exact sub_eq_add_neg (u.ofFun i) (v.ofFun i)

attribute [local instance] EmpiricalVec.addCommGroupCore

/-- Core `Module ℝ` structure on `EmpiricalVec n` inherited pointwise from `Fin n → ℝ`. -/
@[expose, instance_reducible]
def EmpiricalVec.moduleCore (n : ℕ) : Module ℝ (EmpiricalVec n) where
  smul c u := ⟨c • u.ofFun⟩
  one_smul u := by ext i; exact one_smul ℝ (u.ofFun i)
  mul_smul a b u := by ext i; exact mul_smul a b (u.ofFun i)
  smul_zero a := by ext i; exact mul_zero a
  smul_add a u v := by ext i; exact mul_add a (u.ofFun i) (v.ofFun i)
  add_smul a b u := by ext i; exact add_mul a b (u.ofFun i)
  zero_smul u := by ext i; exact zero_mul (u.ofFun i)

attribute [local instance] EmpiricalVec.moduleCore

/-- Core `InnerProductSpace.Core` structure on `EmpiricalVec n` with `(n : ℝ)⁻¹` weight. -/
@[expose, instance_reducible]
noncomputable def EmpiricalVec.innerCore (n : ℕ) :
    InnerProductSpace.Core ℝ (EmpiricalVec n) where
  inner u v := (n : ℝ)⁻¹ * ∑ i : Fin n, u.ofFun i * v.ofFun i
  conj_inner_symm u v := by simp [mul_comm]
  add_left u v w := by
    change (n : ℝ)⁻¹ * ∑ i, (u.ofFun i + v.ofFun i) * w.ofFun i = _
    simp [add_mul, Finset.sum_add_distrib, mul_add]
  smul_left u v c := by
    change (n : ℝ)⁻¹ * ∑ i, (c * u.ofFun i) * v.ofFun i = _
    simp [Finset.mul_sum, mul_left_comm, mul_assoc]
  re_inner_nonneg u := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  definite u hu := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · ext i; exact Fin.elim0 i
    · have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
      have hsum : ∑ i : Fin n, u.ofFun i * u.ofFun i = 0 := by simpa [hn0] using hu
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg _)] at hsum
      ext i; exact mul_self_eq_zero.mp (hsum i (Finset.mem_univ i))

attribute [local instance] EmpiricalVec.innerCore

/-- `NormedAddCommGroup` instance on `EmpiricalVec n` induced by `EmpiricalVec.innerCore`. -/
noncomputable instance (n : ℕ) : NormedAddCommGroup (EmpiricalVec n) :=
  (EmpiricalVec.innerCore n).toNormedAddCommGroup

/-- `InnerProductSpace ℝ` instance on `EmpiricalVec n` induced by `EmpiricalVec.innerCore`. -/
noncomputable instance (n : ℕ) : InnerProductSpace ℝ (EmpiricalVec n) :=
  InnerProductSpace.ofCore (EmpiricalVec.innerCore n).toCore

end Instances

/-- Coordinate evaluation of `(0 : EmpiricalVec n)`. -/
@[simp] theorem zero_ofFun (i : Fin n) : (0 : EmpiricalVec n).ofFun i = 0 := rfl

/-- Coordinate evaluation of `u + v` in `EmpiricalVec n`. -/
@[simp] theorem add_ofFun (u v : EmpiricalVec n) (i : Fin n) :
    (u + v).ofFun i = u.ofFun i + v.ofFun i := rfl

/-- Coordinate evaluation of `-u` in `EmpiricalVec n`. -/
@[simp] theorem neg_ofFun (u : EmpiricalVec n) (i : Fin n) : (-u).ofFun i = -u.ofFun i := rfl

/-- Coordinate evaluation of `u - v` in `EmpiricalVec n`. -/
@[simp] theorem sub_ofFun (u v : EmpiricalVec n) (i : Fin n) :
    (u - v).ofFun i = u.ofFun i - v.ofFun i := rfl

/-- Coordinate evaluation of `c • u` in `EmpiricalVec n`. -/
@[simp] theorem smul_ofFun (c : ℝ) (u : EmpiricalVec n) (i : Fin n) :
    (c • u).ofFun i = c * u.ofFun i := rfl

/-- Normalized empirical inner product formula `⟪u, v⟫_ℝ = (n : ℝ)⁻¹ * ∑ i, u_i v_i`. -/
@[simp] theorem inner_eq (u v : EmpiricalVec n) :
    ⟪u, v⟫_ℝ = (n : ℝ)⁻¹ * ∑ i : Fin n, u.ofFun i * v.ofFun i := rfl

/-- Squared empirical norm formula `‖u‖² = (n : ℝ)⁻¹ * ∑ i, u_i²`. -/
@[simp] theorem norm_sq_eq (u : EmpiricalVec n) :
    ‖u‖ ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n, u.ofFun i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]; simp_rw [pow_two]

/-- Empirical norm formula `‖u‖ = √((n : ℝ)⁻¹ * ∑ i, u_i²)`. -/
theorem norm_eq (u : EmpiricalVec n) :
    ‖u‖ = Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, u.ofFun i ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg u), norm_sq_eq]

/-- Isometric identification of `EmpiricalVec n` with `EuclideanSpace ℝ (Fin n)` via coordinatewise
rescaling by `n ^ (-1/2)`. -/
@[expose] noncomputable def toEuclidean (n : ℕ) :
    EmpiricalVec n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun u := WithLp.toLp 2 (fun i ↦ (Real.sqrt n)⁻¹ * u.ofFun i)
  invFun y := ⟨fun i ↦ Real.sqrt n * y i⟩
  map_add' u v := by ext i; simp [mul_add]
  map_smul' c u := by ext i; simp [mul_left_comm]
  left_inv u := by
    ext i
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Fin.elim0 i
    · have hsqrt : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      simp [hsqrt]
  right_inv y := by
    ext i
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Fin.elim0 i
    · have hsqrt : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      simp [hsqrt]
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, norm_sq_eq]
    have hcomp : ∀ i : Fin n,
        ‖(WithLp.toLp 2 (fun j ↦ (Real.sqrt n)⁻¹ * u.ofFun j)).ofLp i‖ ^ 2 =
          (n : ℝ)⁻¹ * u.ofFun i ^ 2 := fun i ↦ by
      rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg n)]
    change ∑ i : Fin n,
        ‖(WithLp.toLp 2 (fun j ↦ (Real.sqrt n)⁻¹ * u.ofFun j)).ofLp i‖ ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, u.ofFun i ^ 2
    simp_rw [hcomp, ← Finset.mul_sum]

/-- Forward evaluation of `toEuclidean n`. -/
@[simp] theorem toEuclidean_apply (u : EmpiricalVec n) :
    toEuclidean n u = WithLp.toLp 2 (fun i ↦ (Real.sqrt n)⁻¹ * u.ofFun i) := rfl

/-- Inverse evaluation of `(toEuclidean n).symm`. -/
@[simp] theorem toEuclidean_symm_apply (y : EuclideanSpace ℝ (Fin n)) :
    (toEuclidean n).symm y = ⟨fun i ↦ Real.sqrt n * y i⟩ := rfl

/-- Finite-dimensionality of `EmpiricalVec n` over `ℝ`. -/
instance : FiniteDimensional ℝ (EmpiricalVec n) :=
  (toEuclidean n).symm.toLinearEquiv.finiteDimensional

/-- Exact `Module.finrank ℝ (EmpiricalVec n) = n`. -/
@[simp] theorem finrank_empiricalVec (n : ℕ) : Module.finrank ℝ (EmpiricalVec n) = n := by
  rw [(toEuclidean n).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

/-- Completeness of `EmpiricalVec n`. -/
noncomputable instance : CompleteSpace (EmpiricalVec n) :=
  FiniteDimensional.completeSpace ℝ (EmpiricalVec n)

/-- Borel measurable space instance on `EmpiricalVec n`. -/
noncomputable instance : MeasurableSpace (EmpiricalVec n) := borel (EmpiricalVec n)

/-- `BorelSpace` witness for `EmpiricalVec n`. -/
instance : BorelSpace (EmpiricalVec n) := ⟨rfl⟩

end EmpiricalVec

/-! ### Empirical measure and $L^2(\widehat{\nu}_n)$ isometric bridge -/

section EmpiricalMeasure

/-- The empirical measure $\widehat{\nu}_n = \frac{1}{n} \sum_{i=1}^n \delta_{x_i}$ on
`Fin p → ℝ`. -/
noncomputable def empiricalMeasure {n p : ℕ} (x : Fin n → Fin p → ℝ) : Measure (Fin p → ℝ) :=
  (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (x i)

/-- Unfolding lemma for `empiricalMeasure`. -/
theorem empiricalMeasure_def {n p : ℕ} (x : Fin n → Fin p → ℝ) :
    empiricalMeasure x = (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (x i) := (rfl)

/-- `empiricalMeasure x` is a probability measure whenever `0 < n`. -/
theorem isProbabilityMeasure_empiricalMeasure {n p : ℕ} (hn : 0 < n) (x : Fin n → Fin p → ℝ) :
    IsProbabilityMeasure (empiricalMeasure x) := by
  refine ⟨?_⟩
  rw [empiricalMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)

/-- Probability measure instance for `empiricalMeasure x` when `[NeZero n]`. -/
instance instIsProbabilityMeasureEmpiricalMeasure {n p : ℕ} [NeZero n] (x : Fin n → Fin p → ℝ) :
    IsProbabilityMeasure (empiricalMeasure x) :=
  isProbabilityMeasure_empiricalMeasure (NeZero.pos n) x

/-- Finite measure instance for `empiricalMeasure x` for all `n : ℕ`. -/
instance instIsFiniteMeasureEmpiricalMeasure {n p : ℕ} (x : Fin n → Fin p → ℝ) :
    IsFiniteMeasure (empiricalMeasure x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [empiricalMeasure_def, Finset.univ_eq_empty, Finset.sum_empty, smul_zero]; infer_instance
  · have := isProbabilityMeasure_empiricalMeasure hn x; infer_instance

private lemma empiricalMeasure_singleton_pos {n p : ℕ} (hn : 0 < n) (x : Fin n → Fin p → ℝ)
    (i : Fin n) : 0 < empiricalMeasure x {x i} := by
  have : IsProbabilityMeasure (empiricalMeasure x) := isProbabilityMeasure_empiricalMeasure hn x
  by_contra h0
  have hzero : empiricalMeasure x {x i} = 0 := not_lt.mp h0 |>.antisymm zero_le
  have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hle : (n : ℝ)⁻¹ ≤ (empiricalMeasure x).real {x i} := by
    rw [Measure.real, empiricalMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      FunLike.coe_sum, Finset.sum_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    refine le_mul_of_one_le_right hpos.le ?_
    have h1 : (1 : ℝ≥0∞) ≤ ∑ j : Fin n, Measure.dirac (x j) {x i} :=
      (by simp : (1 : ℝ≥0∞) = Measure.dirac (x i) {x i}).trans_le
        (Finset.single_le_sum (f := fun j : Fin n ↦ Measure.dirac (x j) {x i})
          (fun _ _ ↦ zero_le) (Finset.mem_univ i))
    have hne_top : (∑ j : Fin n, Measure.dirac (x j) {x i}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun j _ ↦ (measure_lt_top (Measure.dirac (x j)) {x i}).ne
    simpa using (ENNReal.toReal_le_toReal (by simp) hne_top).mpr h1
  have hreal0 : (empiricalMeasure x).real {x i} = 0 := by simp [Measure.real, hzero]
  linarith

private lemma eq_at_sample_of_ae_eq {n p : ℕ} (hn : 0 < n) (x : Fin n → Fin p → ℝ)
    {f g : (Fin p → ℝ) → ℝ} (hfg : f =ᵐ[empiricalMeasure x] g) (i : Fin n) :
    f (x i) = g (x i) := by
  by_contra hne
  have hsub : {x i} ⊆ {z : Fin p → ℝ | f z ≠ g z} := fun z hz ↦ by
    rw [Set.mem_singleton_iff] at hz; simpa [hz] using hne
  exact (empiricalMeasure_singleton_pos hn x i).ne' (measure_mono_null hsub (ae_iff.mp hfg))

private lemma ae_mem_range_empiricalMeasure {n p : ℕ} (x : Fin n → Fin p → ℝ) :
    ∀ᵐ z ∂(empiricalMeasure x), z ∈ Set.range x := by
  rw [ae_iff, empiricalMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    FunLike.coe_sum, Finset.sum_apply]
  have hzero : ∀ i : Fin n, Measure.dirac (x i) {a | a ∉ Set.range x} = 0 := fun i ↦ by
    change Measure.dirac (x i) (Set.range x)ᶜ = 0
    rw [Measure.dirac_apply' _ (Set.finite_range x).measurableSet.compl]; simp
  simp only [hzero, Finset.sum_const_zero, mul_zero]

private lemma integral_empiricalMeasure {n p : ℕ} (x : Fin n → Fin p → ℝ)
    (f : (Fin p → ℝ) → ℝ) :
    ∫ z, f z ∂(empiricalMeasure x) = (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) := by
  rw [empiricalMeasure_def, integral_smul_measure, integral_finsetSum_measure]
  · simp [ENNReal.toReal_inv]
  · exact fun i _ ↦ integrable_dirac (by simp)

private noncomputable def empSampleFun {n p : ℕ} (x : Fin n → Fin p → ℝ) (u : EmpiricalVec n)
    (z : Fin p → ℝ) : ℝ :=
  ∑ i : Fin n, if z = x i then u.ofFun i else 0

private lemma empSampleFun_apply_sample {n p : ℕ} {x : Fin n → Fin p → ℝ}
    (hx : Function.Injective x) (u : EmpiricalVec n) (j : Fin n) :
    empSampleFun x u (x j) = u.ofFun j := by
  simp only [empSampleFun, hx.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma measurable_empSampleFun {n p : ℕ} (x : Fin n → Fin p → ℝ) (u : EmpiricalVec n) :
    Measurable (empSampleFun x u) :=
  Finset.measurable_sum _ fun _ _ ↦
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const

private lemma memLp_empSampleFun {n p : ℕ} (x : Fin n → Fin p → ℝ) (u : EmpiricalVec n) :
    MemLp (empSampleFun x u) 2 (empiricalMeasure x) := by
  refine MemLp.of_bound (measurable_empSampleFun x u).aestronglyMeasurable
    (∑ i : Fin n, |u.ofFun i|) (ae_of_all _ fun z ↦ ?_)
  calc
    ‖empSampleFun x u z‖ = |∑ i : Fin n, if z = x i then u.ofFun i else 0| := rfl
    _ ≤ ∑ i : Fin n, |if z = x i then u.ofFun i else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, |u.ofFun i| := Finset.sum_le_sum fun i _ ↦ by
        split_ifs <;> simp [abs_nonneg]

/-- Linear isometry equivalence between `EmpiricalVec n` and `L²(empiricalMeasure x)` when `0 < n`
and the sample points `x : Fin n → Fin p → ℝ` are pairwise distinct. -/
noncomputable def empiricalVecLpEquiv {n p : ℕ} (hn : 0 < n) {x : Fin n → Fin p → ℝ}
    (hx : Function.Injective x) :
    EmpiricalVec n ≃ₗᵢ[ℝ] MeasureTheory.Lp ℝ 2 (empiricalMeasure x) where
  toFun u := (memLp_empSampleFun x u).toLp (empSampleFun x u)
  invFun f := ⟨fun i ↦ f (x i)⟩
  map_add' u v := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.add_apply, empSampleFun, add_ofFun, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, empSampleFun, smul_ofFun, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  left_inv u := by
    ext i
    change ((memLp_empSampleFun x u).toLp (empSampleFun x u)) (x i) = u.ofFun i
    rw [eq_at_sample_of_ae_eq hn x (MemLp.coeFn_toLp (memLp_empSampleFun x u)) i,
      empSampleFun_apply_sample hx u i]
  right_inv f := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_empSampleFun x ⟨fun i ↦ f (x i)⟩),
      ae_mem_range_empiricalMeasure x] with z hto hmem
    rcases hmem with ⟨i, rfl⟩
    rw [hto, empSampleFun_apply_sample hx ⟨fun j ↦ f (x j)⟩ i]
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    change ∫ z, ⟪((memLp_empSampleFun x u).toLp (empSampleFun x u)) z,
      ((memLp_empSampleFun x u).toLp (empSampleFun x u)) z⟫_ℝ ∂(empiricalMeasure x) = ⟪u, u⟫_ℝ
    rw [integral_empiricalMeasure x, inner_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := eq_at_sample_of_ae_eq hn x (MemLp.coeFn_toLp (memLp_empSampleFun x u)) i
    rw [real_inner_eq_re_inner ℝ, RCLike.re_to_real]
    change (((memLp_empSampleFun x u).toLp (empSampleFun x u)) (x i)) *
      (((memLp_empSampleFun x u).toLp (empSampleFun x u)) (x i)) = u.ofFun i * u.ofFun i
    rw [hi, empSampleFun_apply_sample hx u i]

/-- Pointwise evaluation of `empiricalVecLpEquiv hn hx u` at sample point `x i`. -/
@[simp] theorem empiricalVecLpEquiv_apply_sample {n p : ℕ} (hn : 0 < n) {x : Fin n → Fin p → ℝ}
    (hx : Function.Injective x) (u : EmpiricalVec n) (i : Fin n) :
    (empiricalVecLpEquiv hn hx u) (x i) = u.ofFun i := by
  change ((memLp_empSampleFun x u).toLp (empSampleFun x u)) (x i) = u.ofFun i
  rw [eq_at_sample_of_ae_eq hn x (MemLp.coeFn_toLp (memLp_empSampleFun x u)) i,
    empSampleFun_apply_sample hx u i]

/-- Coordinate evaluation of `(empiricalVecLpEquiv hn hx).symm f`. -/
@[simp] theorem empiricalVecLpEquiv_symm_apply {n p : ℕ} (hn : 0 < n) {x : Fin n → Fin p → ℝ}
    (hx : Function.Injective x) (f : MeasureTheory.Lp ℝ 2 (empiricalMeasure x)) (i : Fin n) :
    ((empiricalVecLpEquiv hn hx).symm f).ofFun i = f (x i) := (rfl)

/-- Inverse equivalence `empiricalVecLpEquiv.symm` applied to `hf.toLp f`. -/
@[simp] theorem empiricalVecLpEquiv_symm_toLp {n p : ℕ} (hn : 0 < n) {x : Fin n → Fin p → ℝ}
    (hx : Function.Injective x) {f : (Fin p → ℝ) → ℝ}
    (hf : MemLp f 2 (empiricalMeasure x)) :
    (empiricalVecLpEquiv hn hx).symm (hf.toLp f) = ⟨fun i ↦ f (x i)⟩ := by
  ext i
  rw [empiricalVecLpEquiv_symm_apply]
  exact eq_at_sample_of_ae_eq hn x (MemLp.coeFn_toLp hf) i

/-- Forward equivalence `empiricalVecLpEquiv` sending the sample restriction of `f` to `hf.toLp f`.
-/
@[simp] theorem empiricalVecLpEquiv_toLp {n p : ℕ} (hn : 0 < n) {x : Fin n → Fin p → ℝ}
    (hx : Function.Injective x) {f : (Fin p → ℝ) → ℝ}
    (hf : MemLp f 2 (empiricalMeasure x)) :
    empiricalVecLpEquiv hn hx ⟨fun i ↦ f (x i)⟩ = hf.toLp f := by
  apply (empiricalVecLpEquiv hn hx).symm.injective
  simp

end EmpiricalMeasure

/-! ### Axis-aligned decision trees and leaf subspaces -/

section AxisAlignedTrees

/-- Axis-aligned binary decision tree on `Fin p → ℝ` with real leaf values. -/
inductive AxisAlignedTree (p : ℕ) : Type
  | leaf (val : ℝ)
  | split (coord : Fin p) (thresh : ℝ) (left right : AxisAlignedTree p)

namespace AxisAlignedTree

/-- Depth of an axis-aligned decision tree. -/
def depth {p : ℕ} : AxisAlignedTree p → ℕ
  | .leaf _ => 0
  | .split _ _ left right => 1 + max left.depth right.depth

/-- Leaf depth simplification. -/
@[simp] theorem depth_leaf {p : ℕ} (val : ℝ) : (AxisAlignedTree.leaf (p := p) val).depth = 0 :=
  (rfl)

/-- Split depth simplification. -/
@[simp] theorem depth_split {p : ℕ} (coord : Fin p) (thresh : ℝ) (left right : AxisAlignedTree p) :
    (AxisAlignedTree.split coord thresh left right).depth = 1 + max left.depth right.depth := (rfl)

/-- Evaluation of an axis-aligned decision tree on a feature vector `x : Fin p → ℝ`. -/
noncomputable def eval {p : ℕ} : AxisAlignedTree p → (Fin p → ℝ) → ℝ
  | .leaf val => fun _ ↦ val
  | .split coord thresh left right =>
      fun x ↦ if x coord ≤ thresh then left.eval x else right.eval x

/-- Leaf evaluation simplification. -/
@[simp] theorem eval_leaf {p : ℕ} (val : ℝ) (x : Fin p → ℝ) :
    (AxisAlignedTree.leaf val).eval x = val := (rfl)

/-- Split evaluation simplification. -/
@[simp] theorem eval_split {p : ℕ} (coord : Fin p) (thresh : ℝ) (left right : AxisAlignedTree p)
    (x : Fin p → ℝ) :
    (AxisAlignedTree.split coord thresh left right).eval x =
      if x coord ≤ thresh then left.eval x else right.eval x := (rfl)

/-- Root-to-leaf decision path (`false` for left `≤`, `true` for right `>`) of `x` in `T`. -/
noncomputable def leafPath {p : ℕ} : AxisAlignedTree p → (Fin p → ℝ) → List Bool
  | .leaf _ => fun _ ↦ []
  | .split coord thresh left right =>
      fun x ↦ if x coord ≤ thresh then false :: left.leafPath x else true :: right.leafPath x

/-- Leaf path simplification. -/
@[simp] theorem leafPath_leaf {p : ℕ} (val : ℝ) (x : Fin p → ℝ) :
    (AxisAlignedTree.leaf (p := p) val).leafPath x = [] := (rfl)

/-- Split path simplification. -/
@[simp] theorem leafPath_split {p : ℕ} (coord : Fin p) (thresh : ℝ)
    (left right : AxisAlignedTree p) (x : Fin p → ℝ) :
    (AxisAlignedTree.split coord thresh left right).leafPath x =
      if x coord ≤ thresh then false :: left.leafPath x else true :: right.leafPath x := (rfl)

/-- Relabel all leaves of `T` according to a leaf-path value function `v : List Bool → ℝ`,
preserving both tree structure (`depth`) and sample partitions (`leafPath`). -/
noncomputable def relabel {p : ℕ} (T : AxisAlignedTree p) (v : List Bool → ℝ) :
    AxisAlignedTree p :=
  match T with
  | .leaf _ => .leaf (v [])
  | .split coord thresh left right =>
      .split coord thresh
        (left.relabel (fun path ↦ v (false :: path)))
        (right.relabel (fun path ↦ v (true :: path)))

/-- Relabeling preserves tree depth. -/
@[simp] theorem depth_relabel {p : ℕ} (T : AxisAlignedTree p) (v : List Bool → ℝ) :
    (T.relabel v).depth = T.depth := by
  induction T generalizing v with
  | leaf _ => rfl
  | split coord thresh left right ihl ihr => simp [relabel, ihl, ihr]

/-- Relabeling preserves root-to-leaf paths. -/
@[simp] theorem leafPath_relabel {p : ℕ} (T : AxisAlignedTree p) (v : List Bool → ℝ)
    (x : Fin p → ℝ) : (T.relabel v).leafPath x = T.leafPath x := by
  induction T generalizing v with
  | leaf _ => rfl
  | split coord thresh left right ihl ihr =>
      simp only [relabel, leafPath_split]
      split_ifs <;> simp [ihl, ihr]

/-- Relabeling assigns `v (T.leafPath x)` to every input `x`. -/
@[simp] theorem eval_relabel {p : ℕ} (T : AxisAlignedTree p) (v : List Bool → ℝ)
    (x : Fin p → ℝ) : (T.relabel v).eval x = v (T.leafPath x) := by
  induction T generalizing v with
  | leaf _ => rfl
  | split coord thresh left right ihl ihr =>
      simp only [relabel, eval_split, leafPath_split]
      split_ifs <;> simp [ihl, ihr]

/-- Points with identical root-to-leaf paths in `T` have equal tree evaluations. -/
theorem eval_eq_of_leafPath_eq {p : ℕ} (T : AxisAlignedTree p) {x y : Fin p → ℝ}
    (h : T.leafPath x = T.leafPath y) : T.eval x = T.eval y := by
  induction T with
  | leaf val => rfl
  | split coord thresh left right ihl ihr =>
      simp only [leafPath_split, eval_split] at h ⊢
      split_ifs at h ⊢
      · exact ihl (List.cons.inj h).2
      · cases h
      · cases h
      · exact ihr (List.cons.inj h).2

/-- Empirical vector obtained by evaluating `T` on the dataset `X : Fin n → Fin p → ℝ`. -/
noncomputable def evalVec {n p : ℕ} (T : AxisAlignedTree p) (X : Fin n → Fin p → ℝ) :
    EmpiricalVec n :=
  ⟨fun i ↦ T.eval (X i)⟩

/-- Coordinate evaluation of `T.evalVec X`. -/
@[simp] theorem evalVec_ofFun {n p : ℕ} (T : AxisAlignedTree p) (X : Fin n → Fin p → ℝ)
    (i : Fin n) : (T.evalVec X).ofFun i = T.eval (X i) := (rfl)

end AxisAlignedTree

/-- Subspace $V_T \subset \mathcal{H}_X$ of empirical vectors constant on each leaf of `T`. -/
noncomputable def leafSubspace {n p : ℕ} (T : AxisAlignedTree p) (X : Fin n → Fin p → ℝ) :
    Submodule ℝ (EmpiricalVec n) where
  carrier := {g | ∀ i j : Fin n, T.leafPath (X i) = T.leafPath (X j) → g.ofFun i = g.ofFun j}
  zero_mem' _ _ _ := rfl
  add_mem' ha hb i j h := by simp [ha i j h, hb i j h]
  smul_mem' c _ ha i j h := by simp [ha i j h]

/-- Membership characterization for `leafSubspace T X`. -/
@[simp] theorem mem_leafSubspace {n p : ℕ} {T : AxisAlignedTree p} {X : Fin n → Fin p → ℝ}
    {g : EmpiricalVec n} :
    g ∈ leafSubspace T X ↔
      ∀ i j : Fin n, T.leafPath (X i) = T.leafPath (X j) → g.ofFun i = g.ofFun j := Iff.rfl

/-- Relabeling leaves does not alter `leafSubspace T X`. -/
@[simp] theorem leafSubspace_relabel {n p : ℕ} (T : AxisAlignedTree p) (v : List Bool → ℝ)
    (X : Fin n → Fin p → ℝ) :
    leafSubspace (T.relabel v) X = leafSubspace T X := by
  ext g; simp [mem_leafSubspace]

/-- Every evaluated tree vector `T.evalVec X` lies in `leafSubspace T X`. -/
theorem evalVec_mem_leafSubspace {n p : ℕ} (T : AxisAlignedTree p) (X : Fin n → Fin p → ℝ) :
    T.evalVec X ∈ leafSubspace T X := fun _ _ h ↦ T.eval_eq_of_leafPath_eq h

/-- Family $\mathcal{T}_J(X)$ of empirical vectors represented by axis-aligned trees of depth `≤ J`.
-/
def treeClass {n p : ℕ} (J : ℕ) (X : Fin n → Fin p → ℝ) : Set (EmpiricalVec n) :=
  {g | ∃ T : AxisAlignedTree p, T.depth ≤ J ∧ g = T.evalVec X}

/-- Characterization of `treeClass J X` as the union of leaf subspaces of depth-`≤ J` trees. -/
theorem mem_treeClass_iff_exists_leafSubspace {n p : ℕ} {J : ℕ} {X : Fin n → Fin p → ℝ}
    {g : EmpiricalVec n} :
    g ∈ treeClass J X ↔ ∃ T : AxisAlignedTree p, T.depth ≤ J ∧ g ∈ leafSubspace T X := by
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T, hT, evalVec_mem_leafSubspace T X⟩
  · rintro ⟨T, hT, hg⟩
    classical
    let v : List Bool → ℝ := fun path ↦
      if h : ∃ i : Fin n, T.leafPath (X i) = path then g.ofFun h.choose else 0
    refine ⟨T.relabel v, by simpa using hT, ?_⟩
    ext i
    have hi : ∃ j : Fin n, T.leafPath (X j) = T.leafPath (X i) := ⟨i, rfl⟩
    simp only [AxisAlignedTree.evalVec_ofFun, AxisAlignedTree.eval_relabel, v, hi, ↓reduceDIte]
    exact hg i hi.choose hi.choose_spec.symm

/-- The zero vector belongs to `treeClass J X`. -/
theorem zero_mem_treeClass {n p : ℕ} (J : ℕ) (X : Fin n → Fin p → ℝ) :
    (0 : EmpiricalVec n) ∈ treeClass J X :=
  ⟨.leaf 0, Nat.zero_le J, by ext i; simp⟩

/-- The depth-`J` decision tree family `treeClass J X` is scalable (`IsScalable`). -/
theorem isScalable_treeClass {n p : ℕ} (J : ℕ) (X : Fin n → Fin p → ℝ) :
    ∀ g ∈ treeClass J X, ∀ c : ℝ, c • g ∈ treeClass J X := by
  intro g hg c
  rw [mem_treeClass_iff_exists_leafSubspace] at hg ⊢
  rcases hg with ⟨T, hT, hg⟩
  exact ⟨T, hT, (leafSubspace T X).smul_mem c hg⟩

private def allLeafPaths {p : ℕ} : AxisAlignedTree p → Finset (List Bool)
  | .leaf _ => {[]}
  | .split _ _ left right =>
      (allLeafPaths left).image (false :: ·) ∪ (allLeafPaths right).image (true :: ·)

private lemma leafPath_mem_allLeafPaths {p : ℕ} (T : AxisAlignedTree p) (x : Fin p → ℝ) :
    T.leafPath x ∈ allLeafPaths T := by
  induction T with
  | leaf _ => simp [allLeafPaths]
  | split coord thresh left right ihl ihr =>
      simp only [AxisAlignedTree.leafPath_split, allLeafPaths, Finset.mem_union,
        Finset.mem_image]
      split_ifs
      · exact Or.inl ⟨left.leafPath x, ihl, rfl⟩
      · exact Or.inr ⟨right.leafPath x, ihr, rfl⟩

private lemma card_allLeafPaths_le {p : ℕ} (T : AxisAlignedTree p) :
    (allLeafPaths T).card ≤ 2 ^ T.depth := by
  induction T with
  | leaf _ => simp [allLeafPaths]
  | split coord thresh left right ihl ihr =>
      simp only [allLeafPaths, AxisAlignedTree.depth_split]
      calc
        ((allLeafPaths left).image (false :: ·) ∪ (allLeafPaths right).image (true :: ·)).card
          ≤ ((allLeafPaths left).image (false :: ·)).card +
              ((allLeafPaths right).image (true :: ·)).card := Finset.card_union_le _ _
        _ ≤ (allLeafPaths left).card + (allLeafPaths right).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ 2 ^ left.depth + 2 ^ right.depth := Nat.add_le_add ihl ihr
        _ ≤ 2 ^ max left.depth right.depth + 2 ^ max left.depth right.depth :=
            Nat.add_le_add (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
              (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
        _ = 2 ^ (1 + max left.depth right.depth) := by rw [Nat.pow_add, Nat.pow_one, two_mul]

/-- A tree `T` induces at most `2 ^ T.depth` distinct leaf paths on any sample `X`. -/
theorem leafPath_card_le_two_pow {n p : ℕ} (T : AxisAlignedTree p) (X : Fin n → Fin p → ℝ) :
    (Finset.univ.image (fun i : Fin n ↦ T.leafPath (X i))).card ≤ 2 ^ T.depth := by
  refine (Finset.card_le_card ?_).trans (card_allLeafPaths_le T)
  intro path hpath; rcases Finset.mem_image.mp hpath with ⟨i, _, rfl⟩
  exact leafPath_mem_allLeafPaths T (X i)

/-- Dimension upper bound `Module.finrank ℝ (leafSubspace T X) ≤ 2 ^ T.depth`. -/
theorem finrank_leafSubspace_le_two_pow {n p : ℕ} (T : AxisAlignedTree p)
    (X : Fin n → Fin p → ℝ) : Module.finrank ℝ (leafSubspace T X) ≤ 2 ^ T.depth := by
  classical
  let P : Finset (List Bool) := Finset.univ.image (fun i : Fin n ↦ T.leafPath (X i))
  let ψ : leafSubspace T X →ₗ[ℝ] (P → ℝ) :=
    { toFun := fun g path ↦ g.1.ofFun (Finset.mem_image.mp path.2).choose
      map_add' := fun g₁ g₂ ↦ by ext path; simp
      map_smul' := fun c g ↦ by ext path; simp }
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro g hg; ext i
    have hi : T.leafPath (X i) ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    let j := (Finset.mem_image.mp hi).choose
    have hj : T.leafPath (X j) = T.leafPath (X i) := (Finset.mem_image.mp hi).choose_spec.2
    rw [ZeroMemClass.coe_zero, zero_ofFun, g.2 i j hj.symm]
    exact congrFun hg ⟨T.leafPath (X i), hi⟩
  calc
    Module.finrank ℝ (leafSubspace T X) ≤ Module.finrank ℝ (P → ℝ) :=
      LinearMap.finrank_le_finrank_of_injective hψ
    _ = P.card := by simp
    _ ≤ 2 ^ T.depth := leafPath_card_le_two_pow T X

end AxisAlignedTrees

/-! ### Finite tree template representation -/

section TreeTemplates

/-- Finite combinatorial template for axis-aligned decision trees of depth at most `J` on `n`
sample points in `Fin p → ℝ`, parametrizing all realizable sample partitions. -/
inductive TreeTemplate (n p : ℕ) : ℕ → Type
  | leaf {J : ℕ} : TreeTemplate n p J
  | split {J : ℕ} (splitIdx : Option (Fin n)) (coord : Fin p)
      (left right : TreeTemplate n p J) : TreeTemplate n p (J + 1)

namespace TreeTemplate

/-- `Nonempty` instance for `TreeTemplate n p J` witnessed by `.leaf`. -/
instance instNonempty (n p J : ℕ) : Nonempty (TreeTemplate n p J) := ⟨.leaf⟩

private def zeroEquiv (n p : ℕ) : TreeTemplate n p 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .leaf
  left_inv x := by cases x; rfl
  right_inv _ := rfl

private def succEquiv (n p J : ℕ) :
    TreeTemplate n p (J + 1) ≃
      Unit ⊕ (Option (Fin n) × Fin p × TreeTemplate n p J × TreeTemplate n p J) where
  toFun
    | .leaf => Sum.inl ()
    | .split s c l r => Sum.inr (s, c, l, r)
  invFun
    | Sum.inl () => .leaf
    | Sum.inr (s, c, l, r) => .split s c l r
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨s, c, l, r⟩ <;> rfl

/-- `Fintype` instance for `TreeTemplate n p J` by structural induction on `J`. -/
@[no_expose] instance instFintype (n p : ℕ) : (J : ℕ) → Fintype (TreeTemplate n p J)
  | 0 => Fintype.ofEquiv Unit (zeroEquiv n p).symm
  | J + 1 =>
      have : Fintype (TreeTemplate n p J) := instFintype n p J
      Fintype.ofEquiv _ (succEquiv n p J).symm

/-- Realize a finite tree template on a sample configuration `X : Fin n → Fin p → ℝ`. -/
noncomputable def toTree {n p : ℕ} :
    {J : ℕ} → TreeTemplate n p J → (Fin n → Fin p → ℝ) → AxisAlignedTree p
  | _, .leaf => fun _ ↦ .leaf 0
  | _, .split splitIdx coord left right => fun X ↦
      let thresh := match splitIdx with
        | some i => X i coord
        | none =>
            if h : (Finset.univ : Finset (Fin n)).Nonempty then
              (Finset.univ.inf' h (fun i ↦ X i coord)) - 1
            else 0
      .split coord thresh (left.toTree X) (right.toTree X)

/-- Every realized template `B.toTree X` has depth at most `J`. -/
theorem toTree_depth_le {n p : ℕ} {J : ℕ} (B : TreeTemplate n p J) (X : Fin n → Fin p → ℝ) :
    (B.toTree X).depth ≤ J := by
  induction B with
  | leaf => simp [toTree]
  | split splitIdx coord left right ihl ihr =>
      simp only [toTree, AxisAlignedTree.depth_split]; omega

/-- Every depth-`≤ J` axis-aligned tree has the same sample leaf paths as `B.toTree X` for some
template `B : TreeTemplate n p J`. -/
theorem exists_template_leafPath_eq {n p : ℕ} (X : Fin n → Fin p → ℝ) :
    ∀ (T : AxisAlignedTree p) (J : ℕ), T.depth ≤ J →
      ∃ B : TreeTemplate n p J, ∀ i : Fin n, (B.toTree X).leafPath (X i) = T.leafPath (X i)
  | .leaf _, J, _ => ⟨.leaf, fun _ ↦ rfl⟩
  | .split coord thresh left right, 0, hT => by simp at hT
  | .split coord thresh left right, J + 1, hT => by
      simp only [AxisAlignedTree.depth_split] at hT
      obtain ⟨BL, hBL⟩ := exists_template_leafPath_eq X left J (by omega)
      obtain ⟨BR, hBR⟩ := exists_template_leafPath_eq X right J (by omega)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨.split none coord BL BR, fun i ↦ Fin.elim0 i⟩
      · classical
        let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ X i coord ≤ thresh)
        by_cases hA : A.Nonempty
        · obtain ⟨i₀, hi₀A, hi₀max⟩ := Finset.exists_max_image A (fun i ↦ X i coord) hA
          have hi₀le : X i₀ coord ≤ thresh := (Finset.mem_filter.mp hi₀A).2
          refine ⟨.split (some i₀) coord BL BR, fun i ↦ ?_⟩
          simp only [toTree, AxisAlignedTree.leafPath_split]
          have hiff : X i coord ≤ X i₀ coord ↔ X i coord ≤ thresh :=
            ⟨fun h ↦ h.trans hi₀le, fun h ↦ hi₀max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)⟩
          by_cases h1 : X i coord ≤ thresh
          · have h2 : X i coord ≤ X i₀ coord := hiff.mpr h1
            simp [h1, h2, hBL i]
          · have h2 : ¬ X i coord ≤ X i₀ coord := fun h ↦ h1 (hiff.mp h)
            simp [h1, h2, hBR i]
        · have hnone : ∀ i : Fin n, ¬ X i coord ≤ thresh := fun i hi ↦
            hA ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          refine ⟨.split none coord BL BR, fun i ↦ ?_⟩
          simp only [toTree, AxisAlignedTree.leafPath_split, huniv, ↓reduceDIte]
          have hlt : Finset.univ.inf' huniv (fun j ↦ X j coord) - 1 < X i coord := by
            have := Finset.inf'_le (fun j : Fin n ↦ X j coord) (Finset.mem_univ i)
            linarith
          simp [hlt.not_ge, hnone i, hBR i]

/-- Every depth-`≤ J` leaf subspace equals `leafSubspace (B.toTree X) X` for some finite
template `B : TreeTemplate n p J`. -/
theorem exists_template_leafSubspace_eq {n p : ℕ} (X : Fin n → Fin p → ℝ) {J : ℕ}
    (T : AxisAlignedTree p) (hT : T.depth ≤ J) :
    ∃ B : TreeTemplate n p J, leafSubspace (B.toTree X) X = leafSubspace T X := by
  obtain ⟨B, hB⟩ := exists_template_leafPath_eq X T J hT
  exact ⟨B, by ext g; simp [mem_leafSubspace, hB]⟩

/-- Representation of `treeClass J X` as a finite union of `TreeTemplate` leaf subspaces. -/
theorem treeClass_eq_iUnion_leafSubspace {n p : ℕ} (J : ℕ) (X : Fin n → Fin p → ℝ) :
    treeClass J X =
      ⋃ B : TreeTemplate n p J, (leafSubspace (B.toTree X) X : Set (EmpiricalVec n)) := by
  ext g
  rw [mem_treeClass_iff_exists_leafSubspace, Set.mem_iUnion]
  constructor
  · rintro ⟨T, hT, hg⟩
    obtain ⟨B, hB⟩ := exists_template_leafSubspace_eq X T hT
    exact ⟨B, hB ▸ hg⟩
  · rintro ⟨B, hg⟩
    exact ⟨B.toTree X, B.toTree_depth_le X, hg⟩

end TreeTemplate

end TreeTemplates

end Papers.arxiv_2610_33516
