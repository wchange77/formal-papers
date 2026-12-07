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
public import PaperLib.Analysis.Approximation.TchebychevSystem.KarlinStudden

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Noiseless Super-Resolution Recovery (`arXiv:2210.09979`, Section 2)

Formalizes the noiseless recovery theory for tensor-product point-spread functions forming
continuous Tchebychev ($T$-)systems on `[0, 1]`, including Karlin–Studden's univariate dual
polynomial construction (`lem:uni`) and boundary counterexample, the repaired dual-uniqueness
criterion (`lem:2`) with its literal open-cube counterexample, existence of the tensor-product
dual certificate (`lem:2.1`), full column rank of the collocation matrix, exact noiseless
recovery (`theo:1`), and a concrete shifted-Gaussian non-vacuity witness.

## Main declarations

* `Papers.arxiv_2210_09979.lem_uni`,
  `Papers.arxiv_2210_09979.lem_uni_literal_counterexample`:
  univariate `T`-system nonnegative polynomial with prescribed interior zeros and boundary
  counterexample.
* `Papers.arxiv_2210_09979.lem_2_repaired`,
  `Papers.arxiv_2210_09979.lem_2_literal_counterexample`:
  repaired noiseless uniqueness criterion on `[0, 1]^d` and counterexample to the literal
  open-cube hypothesis.
* `Papers.arxiv_2210_09979.lem_2_1`: tensor-product dual polynomial certificate for
  `M ≥ 2K + 1`.
* `Papers.arxiv_2210_09979.collocation_full_rank`: full column rank of the `M^d × K`
  tensor-product collocation matrix when `K ≤ M`.
* `Papers.arxiv_2210_09979.theo_1`, `Papers.arxiv_2210_09979.theo_1_nonvacuous_witness`:
  exact noiseless recovery theorem and a concrete shifted-Gaussian witness at
  `d = 2, K = 2, M = 5`.

## Source correspondence

* `main.tex` (`lem:uni`, `lem:2`, `lem:2.1`, `theo:1`,
  `apx:A`, `apx:B`).

## Formalization Notes

* `lem:2` (`main.tex:281`) asks for `Q ≥ 0` on `interior(𝕀^d)` vanishing only on `Θ`; we provide
  the boundary-atom counterexample `lem_2_literal_counterexample` (`δ_{1/2} + δ_0` at `d = 1`) and
  prove the repaired version `lem_2_repaired` requiring `Q ≥ 0` on closed `𝕀^d` vanishing on `𝕀^d`
  only on `Θ`, matching `lem_2_1` and the proof in `apx:A`.
-/

public section

namespace Papers.arxiv_2210_09979

open Filter MeasureTheory Set
open scoped BigOperators Matrix

/-! ### 1. Univariate Karlin–Studden Polynomial and Boundary Counterexample -/

section Univariate

/-- Univariate nonnegative polynomial of a continuous `T`-system on `[0, 1]` vanishing on `[0, 1]`
precisely at a prescribed finite interior set `T' ⊆ (0, 1)` with `2 * T'.card + 1 ≤ M`. -/
theorem lem_uni {M : ℕ} {φ : Fin M → ℝ → ℝ}
    (hφ : Real.IsTchebychevSystemOn φ (Set.Icc 0 1))
    (T' : Finset ℝ) (hT' : ∀ t ∈ T', t ∈ Set.Ioo (0 : ℝ) 1)
    (hM : 2 * T'.card + 1 ≤ M) :
    ∃ b : Fin M → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ m : Fin M, b m * φ m t) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ((∑ m : Fin M, b m * φ m t) = 0 ↔ t ∈ T') :=
  hφ.exists_nonneg_eq_zero_iff_mem_Icc zero_lt_one T' hT' hM

/-- Boundary counterexample showing that the univariate zero-set prescription on `[0, 1]` fails at
`M = 3` and `K' = 1` when `T' = {0}` includes the boundary point `0`, even for a positively
oriented continuous `T`-system on `[0, 1]`. -/
theorem lem_uni_literal_counterexample :
    ∃ φ : Fin 3 → ℝ → ℝ, Real.IsPosTchebychevSystemOn φ (Set.Icc 0 1) ∧
      ¬ ∃ b : Fin 3 → ℝ,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ m : Fin 3, b m * φ m t) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, ((∑ m : Fin 3, b m * φ m t) = 0 ↔ t ∈ ({0} : Finset ℝ)) :=
  Real.not_exists_nonneg_eq_zero_iff_mem_Icc_boundary

end Univariate

/-! ### 2. Repaired Uniqueness Lemma and Open-Cube Counterexample -/

section Uniqueness

private lemma eq_sparseMeasure_of_support_range {d K : ℕ} {θ : Fin K → CubePoint d}
    (hinj : Function.Injective θ) {ν : Measure (CubePoint d)} [IsFiniteMeasure ν]
    (hsupp : ν (Set.range θ)ᶜ = 0) :
    ν = sparseMeasure (fun k ↦ ν.real {θ k}) θ := by
  ext s hs
  have hrange : MeasurableSet (Set.range θ) := (Set.finite_range θ).measurableSet
  have hdiff : ν (s \ Set.range θ) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) hsupp
  have hs_inter : ν s = ν (s ∩ Set.range θ) := by
    have hsplit := measure_inter_add_sdiff s hrange (μ := ν)
    rw [hdiff, add_zero] at hsplit
    exact hsplit.symm
  have hunion : s ∩ Set.range θ = ⋃ k : Fin K, (s ∩ {θ k}) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, k, rfl⟩
      exact ⟨k, hx, rfl⟩
    · rintro ⟨k, hx, rfl⟩
      exact ⟨hx, k, rfl⟩
  have hdisj : Pairwise fun k₁ k₂ : Fin K ↦ Disjoint (s ∩ {θ k₁}) (s ∩ {θ k₂}) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨_, hx₁⟩ ⟨_, hx₂⟩
    exact hne (hinj (hx₁.symm.trans hx₂))
  have hm_meas : ∀ k : Fin K, MeasurableSet (s ∩ {θ k}) := fun k ↦
    hs.inter (measurableSet_singleton (θ k))
  rw [hs_inter, hunion, measure_iUnion hdisj hm_meas, tsum_fintype, sparseMeasure_def,
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top ν {θ k}), Measure.dirac_apply' _ hs]
  by_cases hk : θ k ∈ s
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hk), Set.indicator_of_mem hk,
      Pi.one_apply, mul_one]
  · rw [Set.inter_singleton_eq_empty.mpr hk, measure_empty, Set.indicator_of_notMem hk,
      mul_zero]

/-- Repaired noiseless uniqueness criterion: a `K`-sparse nonnegative measure `μ` supported on `K`
distinct interior points `θ 0, ..., θ (K - 1)` is the unique solution to the noiseless convex
feasibility program (`δ' = 0`) whenever the `M^d × K` collocation matrix has full column rank and
there exists a tensor polynomial `tensorPoly ψ b` that is nonnegative on closed `[0, 1]^d` and
vanishes on `[0, 1]^d` precisely at `Set.range θ`. -/
theorem lem_2_repaired {d M K : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ}
    {a : Fin K → ℝ} {θ : Fin K → CubePoint d} {μ : Measure (CubePoint d)}
    (hμ : μ = sparseMeasure a θ) (hinj : Function.Injective θ)
    (hθ : ∀ k, θ k ∈ cubeInterior d) (ha : ∀ k, 0 ≤ a k)
    (hcont : ∀ i m, ContinuousOn (ψ i m) (Set.Icc 0 1))
    (hfull : ∀ v : Fin K → ℝ,
      (∀ α : Fin d → Fin M, (∑ k : Fin K, v k * tensorKernel ψ α (θ k)) = 0) → v = 0)
    {b : TensorSpace d M}
    (hb_nonneg : ∀ η ∈ cubeSet d, 0 ≤ tensorPoly ψ b η)
    (hb_zero : ∀ η ∈ cubeSet d, tensorPoly ψ b η = 0 ↔ η ∈ Set.range θ) :
    IsProgramSolution ψ (measureEval ψ μ) 0 μ ∧
      ∀ μHat, IsProgramSolution ψ (measureEval ψ μ) 0 μHat → μHat = μ := by
  subst hμ
  have hfin : IsFiniteMeasure (sparseMeasure a θ) := inferInstance
  have hsupp : sparseMeasure a θ (cubeSet d)ᶜ = 0 :=
    sparseMeasure_supported_on a fun k ↦ cubeInterior_subset_cubeSet d (hθ k)
  refine ⟨isProgramSolution_iff.mpr ⟨hfin, hsupp, by simp⟩, fun μHat hHat ↦ ?_⟩
  have hfinHat : IsFiniteMeasure μHat := hHat.isFiniteMeasure
  have hsuppHat : μHat (cubeSet d)ᶜ = 0 := hHat.supported_on
  have heval_eq : measureEval ψ (sparseMeasure a θ) = measureEval ψ μHat := by
    have hnorm := hHat.norm_sub_le
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
  have hint_sub := integral_tensorPoly_sub hcont hsupp hsuppHat b
  rw [heval_eq, sub_self, inner_zero_right, sub_eq_zero] at hint_sub
  have hint_μ : (∫ η, tensorPoly ψ b η ∂(sparseMeasure a θ)) = 0 := by
    rw [integral_sparseMeasure_of_nonneg ha]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hzk : tensorPoly ψ b (θ k) = 0 :=
      (hb_zero (θ k) (cubeInterior_subset_cubeSet d (hθ k))).mpr ⟨k, rfl⟩
    rw [hzk, mul_zero]
  have hint_Hat : (∫ η, tensorPoly ψ b η ∂μHat) = 0 := hint_sub.symm.trans hint_μ
  have hae_mem : ∀ᵐ η ∂μHat, η ∈ cubeSet d := ae_iff.mpr hsuppHat
  have hae_nonneg : 0 ≤ᵐ[μHat] tensorPoly ψ b := hae_mem.mono fun η hη ↦ hb_nonneg η hη
  have hae_zero : tensorPoly ψ b =ᵐ[μHat] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_nonneg
      (integrable_tensorPoly hcont hsuppHat b)).mp hint_Hat
  have hae_range : ∀ᵐ η ∂μHat, η ∈ Set.range θ :=
    (hae_mem.and hae_zero).mono fun η ⟨hη, h0⟩ ↦ (hb_zero η hη).mp h0
  have hsupp_range : μHat (Set.range θ)ᶜ = 0 := ae_iff.mp hae_range
  have hμHat_eq : μHat = sparseMeasure (fun k ↦ μHat.real {θ k}) θ :=
    eq_sparseMeasure_of_support_range hinj hsupp_range
  have haHat_nonneg : ∀ k, 0 ≤ μHat.real {θ k} := fun _ ↦ ENNReal.toReal_nonneg
  have hv : (fun k ↦ a k - μHat.real {θ k}) = 0 := by
    refine hfull _ fun α ↦ ?_
    have hα := congrArg (fun y : TensorSpace d M ↦ y α) heval_eq
    rw [measureEval_sparseMeasure ψ ha θ α] at hα
    conv_rhs at hα => rw [hμHat_eq, measureEval_sparseMeasure ψ haHat_nonneg θ α]
    simp_rw [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact hα
  have ha_eq : a = fun k ↦ μHat.real {θ k} := funext fun k ↦
    sub_eq_zero.mp (congrFun hv k)
  rw [hμHat_eq, ← ha_eq]

/-- Counterexample showing that the literal open-cube condition in the uniqueness lemma fails:
with `d = 1`, `K = 1`, `M = 3`, continuous coordinate functions `t, t^2, t^3` on `[0, 1]`,
an interior point `1/2`, a full-rank collocation matrix, and a polynomial `Q(t) = t * (t - 1/2)^2`
that is nonnegative on `(0, 1)` and vanishes on `(0, 1)` only at `1/2`, the boundary-augmented
measure `δ_{1/2} + δ_0` satisfies the noiseless feasibility program while differing from
`δ_{1/2}`. -/
theorem lem_2_literal_counterexample :
    ∃ (ψ : Fin 1 → Fin 3 → ℝ → ℝ) (a : Fin 1 → ℝ) (θ : Fin 1 → CubePoint 1)
      (b : TensorSpace 1 3) (μHat : Measure (CubePoint 1)),
      (∀ i m, ContinuousOn (ψ i m) (Set.Icc 0 1)) ∧
      Function.Injective θ ∧ (∀ k, θ k ∈ cubeInterior 1) ∧ (∀ k, 0 < a k) ∧
      (∀ v : Fin 1 → ℝ,
        (∀ α : Fin 1 → Fin 3, (∑ k : Fin 1, v k * tensorKernel ψ α (θ k)) = 0) → v = 0) ∧
      (∀ η ∈ cubeInterior 1, 0 ≤ tensorPoly ψ b η) ∧
      (∀ η ∈ cubeInterior 1, tensorPoly ψ b η = 0 ↔ η ∈ Set.range θ) ∧
      IsProgramSolution ψ (measureEval ψ (sparseMeasure a θ)) 0 μHat ∧
      μHat ≠ sparseMeasure a θ := by
  let ψ : Fin 1 → Fin 3 → ℝ → ℝ :=
    fun _ ↦ ![fun t ↦ t, fun t ↦ t ^ 2, fun t ↦ t ^ 3]
  let a : Fin 1 → ℝ := ![1]
  let θ : Fin 1 → CubePoint 1 := ![mkCubePoint ![1 / 2]]
  let b : TensorSpace 1 3 := mkTensor fun α ↦ (![1 / 4, -1, 1] : Fin 3 → ℝ) (α 0)
  let μHat : Measure (CubePoint 1) :=
    sparseMeasure ![1, 1] ![mkCubePoint ![1 / 2], mkCubePoint ![0]]
  have hQ_eq : ∀ η : CubePoint 1, tensorPoly ψ b η = η 0 * (η 0 - 1 / 2) ^ 2 := fun η ↦ by
    rw [tensorPoly_apply, Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _
      (fun m ↦ (![1 / 4, -1, 1] : Fin 3 → ℝ) m * ψ 0 m (η 0))]
    · rw [Fin.sum_univ_three]
      change (1 / 4 : ℝ) * η 0 + (-1 : ℝ) * (η 0) ^ 2 + (1 : ℝ) * (η 0) ^ 3 =
        η 0 * (η 0 - 1 / 2) ^ 2
      ring
    · intro α
      simp [b, tensorKernel_apply]
  refine ⟨ψ, a, θ, b, μHat, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i m
    fin_cases i; fin_cases m <;> dsimp [ψ] <;> fun_prop
  · exact fun k₁ k₂ _ ↦ Subsingleton.elim k₁ k₂
  · intro k
    rw [mem_cubeInterior]
    intro i
    fin_cases k; fin_cases i
    simp [θ, Set.mem_Ioo]; norm_num
  · intro k
    fin_cases k; simp [a]
  · intro v hv
    have h0 := hv (fun _ ↦ 0)
    simp only [Fin.sum_univ_one, tensorKernel_apply, Fin.prod_univ_one, ψ,
      Matrix.cons_val_zero, θ, mkCubePoint_apply] at h0
    have hv0 : v 0 = 0 := by linarith
    funext k; fin_cases k; exact hv0
  · intro η hη
    rw [hQ_eq η]
    exact mul_nonneg ((mem_cubeInterior.mp hη 0).1.le) (sq_nonneg _)
  · intro η hη
    rw [hQ_eq η, mul_eq_zero, sq_eq_zero_iff]
    have hpos : η 0 ≠ 0 := (mem_cubeInterior.mp hη 0).1.ne'
    simp only [hpos, false_or, sub_eq_zero, Set.mem_range]
    constructor
    · intro hval
      refine ⟨0, ?_⟩
      ext i; fin_cases i
      simp [θ, hval]
    · rintro ⟨k, rfl⟩
      fin_cases k
      simp [θ]
  · refine isProgramSolution_iff.mpr ⟨inferInstance, ?_, ?_⟩
    · refine sparseMeasure_supported_on _ fun k ↦ mem_cubeSet.mpr fun i ↦ ?_
      fin_cases k <;> fin_cases i <;> simp [Set.mem_Icc]
      norm_num
    · have heval : measureEval ψ (sparseMeasure a θ) = measureEval ψ μHat := by
        ext α
        have ha1 : ∀ k : Fin 1, 0 ≤ a k := fun k ↦ by fin_cases k; simp [a]
        have ha2 : ∀ k : Fin 2, 0 ≤ (![1, 1] : Fin 2 → ℝ) k := fun k ↦ by fin_cases k <;> simp
        rw [measureEval_sparseMeasure ψ ha1 θ α, measureEval_sparseMeasure ψ ha2 _ α]
        simp only [Fin.sum_univ_one, Fin.sum_univ_two, a, θ, Matrix.cons_val_zero,
          Matrix.cons_val_one, tensorKernel_apply, Fin.prod_univ_one, mkCubePoint_apply]
        have hzero : ψ 0 (α 0) 0 = 0 := by
          generalize hm : α 0 = m
          fin_cases m <;> simp [ψ]
        rw [hzero, mul_zero, add_zero]
      rw [heval, sub_self, norm_zero]
  · intro heq
    have hmass := congrArg (fun m : Measure (CubePoint 1) ↦ m.real Set.univ) heq
    have ha1 : ∀ k : Fin 1, 0 ≤ a k := fun k ↦ by fin_cases k; simp [a]
    have ha2 : ∀ k : Fin 2, 0 ≤ (![1, 1] : Fin 2 → ℝ) k := fun k ↦ by fin_cases k <;> simp
    rw [sparseMeasure_univ ha2, sparseMeasure_univ ha1] at hmass
    simp [a] at hmass

end Uniqueness

/-! ### 3. Dual Certificate Existence, Collocation Rank, and Noiseless Recovery -/

section DualCertificateAndMainTheorem

/-- Existence of a nonnegative dual tensor polynomial certificate vanishing on `[0, 1]^d`
precisely at the `K` interior point sources `θ 0, ..., θ (K - 1)` when `2 * K + 1 ≤ M` and
each coordinate system `ψ i` is a continuous `T`-system on `[0, 1]`. -/
theorem lem_2_1 {d M K : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ} (θ : Fin K → CubePoint d)
    (hθ : ∀ k, θ k ∈ cubeInterior d) (hM : 2 * K + 1 ≤ M)
    (hψ : ∀ i, Real.IsTchebychevSystemOn (ψ i) (Set.Icc 0 1)) :
    ∃ b : TensorSpace d M,
      (∀ η ∈ cubeSet d, 0 ≤ tensorPoly ψ b η) ∧
        ∀ η ∈ cubeSet d, tensorPoly ψ b η = 0 ↔ η ∈ Set.range θ := by
  classical
  let T_set : (Fin K → Fin d) → Fin d → Finset ℝ := fun π i ↦
    (Finset.univ.filter fun k ↦ π k = i).image (fun k ↦ θ k i)
  have hT_Ioo : ∀ π i, ∀ t ∈ T_set π i, t ∈ Set.Ioo (0 : ℝ) 1 := by
    intro π i t ht
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
    exact mem_cubeInterior.mp (hθ k) i
  have hT_card : ∀ π i, 2 * (T_set π i).card + 1 ≤ M := fun π i ↦ by
    have hc : (T_set π i).card ≤ K :=
      Finset.card_image_le.trans
        ((Finset.card_filter_le _ _).trans (by simp))
    omega
  have hex_c : ∀ (π : Fin K → Fin d) (i : Fin d), ∃ c : Fin M → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ m : Fin M, c m * ψ i m t) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ((∑ m : Fin M, c m * ψ i m t) = 0 ↔ t ∈ T_set π i) :=
    fun π i ↦ lem_uni (hψ i) (T_set π i) (hT_Ioo π i) (hT_card π i)
  choose c hc_nonneg hc_zero using hex_c
  let b : TensorSpace d M := ∑ π : Fin K → Fin d, tensorProdCoeffs (c π)
  have hb_eval : ∀ η : CubePoint d,
      tensorPoly ψ b η = ∑ π : Fin K → Fin d, ∏ i : Fin d, ∑ m : Fin M, c π i m * ψ i m (η i) :=
    fun η ↦ by
      rw [tensorPoly_sum]
      refine Finset.sum_congr rfl fun π _ ↦ tensorPoly_tensorProdCoeffs ψ (c π) η
  refine ⟨b, fun η hη ↦ ?_, fun η hη ↦ ?_⟩
  · rw [hb_eval η]
    refine Finset.sum_nonneg fun π _ ↦ Finset.prod_nonneg fun i _ ↦ ?_
    exact hc_nonneg π i (η i) (mem_cubeSet.mp hη i)
  · constructor
    · intro hzero
      by_contra hnot
      have hex_i : ∀ k : Fin K, ∃ i : Fin d, η i ≠ θ k i := fun k ↦ by
        by_contra hEq
        push Not at hEq
        exact hnot ⟨k, PiLp.ext fun i ↦ (hEq i).symm⟩
      choose π_star hπ_star using hex_i
      have hnot_mem : ∀ i : Fin d, η i ∉ T_set π_star i := fun i hmem ↦ by
        obtain ⟨k, hk_filt, hk_eq⟩ := Finset.mem_image.mp hmem
        have hpi : π_star k = i := (Finset.mem_filter.mp hk_filt).2
        exact hπ_star k (by rw [hpi]; exact hk_eq.symm)
      have hprod_pos :
          0 < ∏ i : Fin d, ∑ m : Fin M, c π_star i m * ψ i m (η i) := by
        refine Finset.prod_pos fun i _ ↦ ?_
        have hnn := hc_nonneg π_star i (η i) (mem_cubeSet.mp hη i)
        have hne : (∑ m : Fin M, c π_star i m * ψ i m (η i)) ≠ 0 := by
          rw [ne_eq, hc_zero π_star i (η i) (mem_cubeSet.mp hη i)]
          exact hnot_mem i
        exact lt_of_le_of_ne hnn hne.symm
      have hle : (∏ i : Fin d, ∑ m : Fin M, c π_star i m * ψ i m (η i)) ≤
          tensorPoly ψ b η := by
        rw [hb_eval η]
        refine Finset.single_le_sum
          (f := fun π ↦ ∏ i : Fin d, ∑ m : Fin M, c π i m * ψ i m (η i))
          (fun π _ ↦ Finset.prod_nonneg fun i _ ↦ hc_nonneg π i (η i) (mem_cubeSet.mp hη i))
          (Finset.mem_univ π_star)
      linarith
    · rintro ⟨k, rfl⟩
      rw [hb_eval (θ k)]
      refine Finset.sum_eq_zero fun π _ ↦ ?_
      refine Finset.prod_eq_zero (Finset.mem_univ (π k)) ?_
      rw [hc_zero π (π k) (θ k (π k))
        (mem_cubeSet.mp (cubeInterior_subset_cubeSet d (hθ k)) (π k))]
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩, rfl⟩

private lemma exists_coord_interpolant {M K : ℕ} {φ : Fin M → ℝ → ℝ}
    (hφ : Real.IsTchebychevSystemOn φ (Set.Icc 0 1)) (hM : K ≤ M)
    (x : Fin K → ℝ) (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) (k₀ : Fin K) :
    ∃ c : Fin M → ℝ, (∑ m : Fin M, c m * φ m (x k₀)) = 1 ∧
      ∀ k : Fin K, x k ≠ x k₀ → (∑ m : Fin M, c m * φ m (x k)) = 0 := by
  classical
  let P₀ : Finset ℝ := Finset.univ.image x
  have hP₀_sub : (P₀ : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1 := fun y hy ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    exact hx k
  have hP₀_card : P₀.card ≤ M := (Finset.card_image_le.trans (by simp)).trans hM
  have hinf : ((Set.Icc (0 : ℝ) 1) \ (P₀ : Set ℝ)).Infinite :=
    (Set.Icc_infinite zero_lt_one).sdiff P₀.finite_toSet
  obtain ⟨E, hE_sub, hE_card⟩ := hinf.exists_subset_card_eq (M - P₀.card)
  let P : Finset ℝ := P₀ ∪ E
  have hdisj : Disjoint P₀ E :=
    Finset.disjoint_left.mpr fun y hyP hyE ↦ (hE_sub hyE).2 hyP
  have hP_card : P.card = M := by
    rw [Finset.card_union_of_disjoint hdisj, hE_card]
    omega
  have hP_mem : ∀ y ∈ P, y ∈ Set.Icc (0 : ℝ) 1 := fun y hy ↦ by
    rcases Finset.mem_union.mp hy with hyP | hyE
    · exact hP₀_sub hyP
    · exact (hE_sub hyE).1
  let t : Fin M ↪o ℝ := P.orderEmbOfFin hP_card
  have ht_mem : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    hP_mem (t j) (Finset.orderEmbOfFin_mem P hP_card j)
  have hex_idx : ∀ k : Fin K, ∃ j : Fin M, t j = x k := fun k ↦ by
    have hkP : x k ∈ P :=
      Finset.mem_union_left E (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    obtain ⟨j, hj⟩ := (P.orderIsoOfFin hP_card).surjective ⟨x k, hkP⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  obtain ⟨j₀, hj₀⟩ := hex_idx k₀
  let A : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun j m ↦ φ m (t j)
  have hdet : A.det ≠ 0 := (Real.isTchebychevSystemOn_iff.mp hφ).2 t t.strictMono ht_mem
  let c : Fin M → ℝ := A⁻¹.mulVec (Pi.single j₀ (1 : ℝ))
  have hmul : A.mulVec c = Pi.single j₀ (1 : ℝ) := by
    dsimp [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have heval : ∀ j : Fin M,
      (∑ m : Fin M, c m * φ m (t j)) = (Pi.single j₀ (1 : ℝ) : Fin M → ℝ) j := by
    intro j
    have hj := congrFun hmul j
    simpa [A, Matrix.mulVec, dotProduct, mul_comm] using hj
  refine ⟨c, ?_, ?_⟩
  · rw [← hj₀, heval j₀, Pi.single_eq_same]
  · intro k hk_ne
    obtain ⟨j, hj⟩ := hex_idx k
    have hj_ne : j ≠ j₀ := fun h ↦ hk_ne (by rw [← hj, ← hj₀, h])
    rw [← hj, heval j, Pi.single_eq_of_ne hj_ne]

/-- Full column rank of the `M^d × K` tensor-product collocation matrix when `K ≤ M`, the `K`
source locations `θ 0, ..., θ (K - 1)` are distinct points in `(0, 1)^d`, and each coordinate
family `ψ i` forms a continuous `T`-system on `[0, 1]`. -/
theorem collocation_full_rank {d M K : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ}
    {θ : Fin K → CubePoint d} (hinj : Function.Injective θ)
    (hθ : ∀ k, θ k ∈ cubeInterior d) (hM : K ≤ M)
    (hψ : ∀ i, Real.IsTchebychevSystemOn (ψ i) (Set.Icc 0 1)) :
    ∀ v : Fin K → ℝ,
      (∀ α : Fin d → Fin M, (∑ k : Fin K, v k * tensorKernel ψ α (θ k)) = 0) → v = 0 := by
  classical
  intro v hv
  funext k₀
  have hcoord : ∀ i : Fin d, ∃ c : Fin M → ℝ,
      (∑ m : Fin M, c m * ψ i m (θ k₀ i)) = 1 ∧
        ∀ k : Fin K, θ k i ≠ θ k₀ i → (∑ m : Fin M, c m * ψ i m (θ k i)) = 0 := fun i ↦
    exists_coord_interpolant (hψ i) hM (fun k ↦ θ k i)
      (fun k ↦ mem_cubeSet.mp (cubeInterior_subset_cubeSet d (hθ k)) i) k₀
  choose c hc_one hc_zero using hcoord
  let b : TensorSpace d M := tensorProdCoeffs c
  have hb_one : tensorPoly ψ b (θ k₀) = 1 := by
    rw [tensorPoly_tensorProdCoeffs]
    exact Finset.prod_eq_one fun i _ ↦ hc_one i
  have hb_zero : ∀ k : Fin K, k ≠ k₀ → tensorPoly ψ b (θ k) = 0 := fun k hne ↦ by
    have hθ_ne : θ k ≠ θ k₀ := hinj.ne hne
    have hex_i : ∃ i : Fin d, θ k i ≠ θ k₀ i := by
      by_contra hEq
      push Not at hEq
      exact hθ_ne (PiLp.ext hEq)
    obtain ⟨i, hi⟩ := hex_i
    rw [tensorPoly_tensorProdCoeffs]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hc_zero i k hi)
  have hdouble : (∑ α : Fin d → Fin M, b α * ∑ k : Fin K, v k * tensorKernel ψ α (θ k)) = 0 :=
    Finset.sum_eq_zero fun α _ ↦ by rw [hv α, mul_zero]
  simp_rw [Finset.mul_sum] at hdouble
  rw [Finset.sum_comm] at hdouble
  have hswap : (∑ k : Fin K, ∑ α : Fin d → Fin M, b α * (v k * tensorKernel ψ α (θ k))) =
      ∑ k : Fin K, v k * tensorPoly ψ b (θ k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tensorPoly_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    ring
  rw [hswap, Finset.sum_eq_single k₀] at hdouble
  · rw [hb_one, mul_one] at hdouble
    exact hdouble
  · intro k _ hne
    rw [hb_zero k hne, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k₀) hk

/-- Exact noiseless super-resolution recovery: if `μ` is a `K`-sparse positive atomic measure
supported on `K` distinct points in `(0, 1)^d`, `2 * K + 1 ≤ M`, and each coordinate family
`ψ i` forms a continuous `T`-system on `[0, 1]`, then `μ` is the unique solution to the
noiseless feasibility program (`δ' = 0`). -/
theorem theo_1 {d M K : ℕ} {ψ : Fin d → Fin M → ℝ → ℝ}
    {a : Fin K → ℝ} {θ : Fin K → CubePoint d} {μ : Measure (CubePoint d)}
    (hμ : μ = sparseMeasure a θ) (hinj : Function.Injective θ)
    (hθ : ∀ k, θ k ∈ cubeInterior d) (ha : ∀ k, 0 < a k) (hM : 2 * K + 1 ≤ M)
    (hψ : ∀ i, Real.IsTchebychevSystemOn (ψ i) (Set.Icc 0 1)) :
    IsProgramSolution ψ (measureEval ψ μ) 0 μ ∧
      ∀ μHat, IsProgramSolution ψ (measureEval ψ μ) 0 μHat → μHat = μ := by
  obtain ⟨b, hb_nonneg, hb_zero⟩ := lem_2_1 θ hθ hM hψ
  exact lem_2_repaired hμ hinj hθ (fun k ↦ (ha k).le)
    (fun i ↦ (Real.isTchebychevSystemOn_iff.mp (hψ i)).1)
    (collocation_full_rank hinj hθ (by omega) hψ) hb_nonneg hb_zero

/-- Non-vacuity witness for the noiseless recovery theorem at `d = 2`, `K = 2`, `M = 5` using
shifted Gaussian measurement functions on a uniform grid, distinct interior point sources, and
strictly positive unequal amplitudes. -/
theorem theo_1_nonvacuous_witness :
    ∃ (ψ : Fin 2 → Fin 5 → ℝ → ℝ) (a : Fin 2 → ℝ) (θ : Fin 2 → CubePoint 2)
      (μ : Measure (CubePoint 2)),
      μ = sparseMeasure a θ ∧
      Function.Injective θ ∧
      (∀ k, θ k ∈ cubeInterior 2) ∧
      (∀ k, 0 < a k) ∧
      2 * 2 + 1 ≤ 5 ∧
      (∀ i, Real.IsTchebychevSystemOn (ψ i) (Set.Icc 0 1)) ∧
      IsProgramSolution ψ (measureEval ψ μ) 0 μ ∧
      ∀ μHat, IsProgramSolution ψ (measureEval ψ μ) 0 μHat → μHat = μ := by
  let grid : Fin 2 → Fin 5 → ℝ := fun _ m ↦ (m : ℝ) / 4
  let ψ : Fin 2 → Fin 5 → ℝ → ℝ :=
    shiftedPsf (fun _ x ↦ Real.exp (-1 * x ^ 2)) grid
  let a : Fin 2 → ℝ := ![1, 2]
  let θ : Fin 2 → CubePoint 2 := ![mkCubePoint ![1 / 3, 1 / 4], mkCubePoint ![2 / 3, 3 / 4]]
  let μ : Measure (CubePoint 2) := sparseMeasure a θ
  have hinj : Function.Injective θ := by
    intro k₁ k₂ heq
    have h0 := congrArg (fun x : CubePoint 2 ↦ x 0) heq
    fin_cases k₁ <;> fin_cases k₂
    · rfl
    · simp [θ] at h0; norm_num at h0
    · simp [θ] at h0; norm_num at h0
    · rfl
  have hθ : ∀ k, θ k ∈ cubeInterior 2 := fun k ↦ mem_cubeInterior.mpr fun i ↦ by
    fin_cases k <;> fin_cases i <;> simp [θ, Set.mem_Ioo] <;> norm_num
  have ha : ∀ k, 0 < a k := fun k ↦ by
    fin_cases k <;> simp [a]
  have hψ : ∀ i, Real.IsTchebychevSystemOn (ψ i) (Set.Icc 0 1) := fun i ↦ by
    have hgrid : StrictMono (grid i) := fun j k hjk ↦
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hjk) (by norm_num)
    have hgauss :=
      (Real.isPosTchebychevSystemOn_gaussian zero_lt_one hgrid (Set.Icc 0 1)).isTchebychevSystemOn
    have hψ_eq : ψ i = fun m t ↦ Real.exp (-1 * (t - grid i m) ^ 2) := by
      ext m t
      simp only [ψ, shiftedPsf_apply]
      ring
    rwa [hψ_eq]
  obtain ⟨hsol, huniq⟩ := theo_1 rfl hinj hθ ha (by decide) hψ
  exact ⟨ψ, a, θ, μ, rfl, hinj, hθ, ha, by decide, hψ, hsol, huniq⟩

end DualCertificateAndMainTheorem

end Papers.arxiv_2210_09979
