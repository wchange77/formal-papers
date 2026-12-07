module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Luthfi Shahab, Gabriella Alfa
   Indahsari, Imam Mukhlash, Hadi Susanto, "Hybrid Joint-Selective Optimization: Reduced-Space
   Levenberg-Marquardt Refinement of Low-Dimensional Parameters of Interest", arXiv:2609.37308,
   https://arxiv.org/abs/2609.37308. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_37308.Defs
public import Papers.arxiv_2609_37308.Descent
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# HJSO Benchmark Formulation: Matrix Eigenvalue Problem and Lehmer Matrix

This module formalizes the matrix eigenvalue problem and the `n × n` Lehmer matrix studied under
Hybrid Joint-Selective Optimization (HJSO):

- Symmetry and strict positive definiteness of the `n × n` Lehmer matrix via its explicit
  weighted upper-tail sum-of-squares quadratic form.
- Normalized constant all-ones initialization `(1 / √n) (1, …, 1)ᵀ` and vector renormalization.
- Eigenpair residual `A v - λ v`, vanishing-loss eigenpair characterization, joint objective,
  reduced selective objective, and selective objective compatibility (`c = 1`, `C = 0`).
- Residual Jacobian `-v̄`, scalar derivative `λ ‖v̄‖₂² - v̄ᵀ A v̄`, exact Rayleigh-quotient
  optimality, closed-form damped Levenberg-Marquardt update `(μ λ + v̄ᵀ A v̄) / (1 + μ)`, monotone
  reduced-objective decrease, undamped Gauss-Newton limit as `μ → 0`, and conditional cycle-wise
  HJSO descent.

All results are proved under standard Lean axioms.

## Main declarations

- `lehmerMatrix`, `lehmerMatrix_isSymm`, `lehmerMatrix_dotProduct_mulVec`, `lehmerMatrix_posDef`.
- `eigenInitialVec`, `eigenInitialVec_norm`, `normalizeVec`, `normalizeVec_norm`.
- `eigenResidual`, `eigenLoss`, `eigenLoss_eq_zero_iff`, `eigenReducedObj`,
  `eigen_selective_compatible`.
- `rayleighQuotientVec`, `eigenJacobian`, `hasDerivAt_eigenResidual`,
  `hasDerivAt_eigenReducedObj`, `eigenReducedObj_rayleigh_le`.
- `eigenLMStep`, `eigenLMStep_isLMStep`, `eigenReducedObj_lmStep_le`,
  `eigenLMStep_tendsto_rayleigh`, `lehmer_hjsoCycle_descent`, `eigen_hjsoCycle_descent`.

## Source correspondence

- `main.tex` (`arXiv:2609.37308`, Subsection
  `subsec:eigenvalue_problem`, lines 1008-1219):
  - Equation `eq:lehmer_matrix` (lines 1024-1035): `lehmerMatrix`, `lehmerMatrix_isSymm`,
    `lehmerMatrix_dotProduct_mulVec`, `lehmerMatrix_posDef`.
  - Equations `eq:eigen_loss`–`eq:eigenvector_renormalization` (lines 1041-1071):
    `eigenResidual`, `eigenLoss`, `eigenInitialVec`, `eigenInitialVec_norm`,
    `normalizeVec`, `normalizeVec_norm`.
  - Equations `eq:eigen_parameter_partition`–`eq:eigen_rayleigh_update` (lines 1076-1135):
    `eigenReducedObj`, `eigen_selective_compatible`, `eigenJacobian`,
    `hasDerivAt_eigenResidual`, `hasDerivAt_eigenReducedObj`, `rayleighQuotientVec`,
    `eigenReducedObj_rayleigh_le`, `eigenLMStep`, `eigenLMStep_isLMStep`,
    `eigenReducedObj_lmStep_le`, `eigenLMStep_tendsto_rayleigh`, `eigenLoss_eq_zero_iff`,
    `lehmer_hjsoCycle_descent`, `eigen_hjsoCycle_descent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37308

open scoped Matrix

/-- The `n × n` Lehmer matrix with `(i, j)` entry `min(i + 1, j + 1) / max(i + 1, j + 1)`
for `0`-indexed `i, j : Fin n`. -/
noncomputable def lehmerMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (min (i.val + 1) (j.val + 1) : ℝ) / (max (i.val + 1) (j.val + 1) : ℝ)

@[simp]
theorem lehmerMatrix_apply (n : ℕ) (i j : Fin n) :
    lehmerMatrix n i j =
      (min (i.val + 1) (j.val + 1) : ℝ) / (max (i.val + 1) (j.val + 1) : ℝ) := by
  unfold lehmerMatrix; rfl

/-- The Lehmer matrix is symmetric for every dimension `n`. -/
theorem lehmerMatrix_isSymm (n : ℕ) : (lehmerMatrix n).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, lehmerMatrix_apply, min_comm, max_comm]

private lemma sum_odd_range_eq_sq (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (2 * (k : ℝ) + 1)) = ((m : ℝ) + 1) ^ 2 := by
  induction m with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private lemma sum_odd_fin_le_min {n : ℕ} (i j : Fin n) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val ≤ i.val ∧ k.val ≤ j.val),
      (2 * (k.val : ℝ) + 1)) = ((min i.val j.val : ℕ) + 1 : ℝ) ^ 2 := by
  rw [← sum_odd_range_eq_sq (min i.val j.val)]
  refine Finset.sum_bij (fun k _ ↦ k.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [Finset.mem_range]
    omega
  · intro k₁ _ k₂ _ h
    exact Fin.ext h
  · intro c hc
    rw [Finset.mem_range] at hc
    refine ⟨⟨c, by have := i.isLt; omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

private lemma lehmerMatrix_entry_eq_sum {n : ℕ} (i j : Fin n) :
    lehmerMatrix n i j =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val ≤ i.val ∧ k.val ≤ j.val),
        (2 * (k.val : ℝ) + 1)) / (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1)) := by
  rw [sum_odd_fin_le_min, lehmerMatrix_apply]
  have hmin : (min ((i.val : ℝ) + 1) ((j.val : ℝ) + 1)) = ((min i.val j.val : ℕ) + 1 : ℝ) := by
    have h1 : min (i.val + 1) (j.val + 1) = min i.val j.val + 1 := by omega
    exact_mod_cast h1
  have hprod : min ((i.val : ℝ) + 1) ((j.val : ℝ) + 1) *
      max ((i.val : ℝ) + 1) ((j.val : ℝ) + 1) = ((i.val : ℝ) + 1) * ((j.val : ℝ) + 1) := by
    exact_mod_cast min_mul_max (i.val + 1) (j.val + 1)
  have hmax_pos : (0 : ℝ) < max ((i.val : ℝ) + 1) ((j.val : ℝ) + 1) :=
    (by positivity : (0 : ℝ) < (i.val : ℝ) + 1).trans_le (le_max_left _ _)
  have hden_pos : (0 : ℝ) < ((i.val : ℝ) + 1) * ((j.val : ℝ) + 1) := by positivity
  rw [div_eq_div_iff hmax_pos.ne' hden_pos.ne', hmin]
  calc
    ((min i.val j.val : ℕ) + 1 : ℝ) * (((i.val : ℝ) + 1) * ((j.val : ℝ) + 1))
      = ((min i.val j.val : ℕ) + 1 : ℝ) *
          (min ((i.val : ℝ) + 1) ((j.val : ℝ) + 1) *
            max ((i.val : ℝ) + 1) ((j.val : ℝ) + 1)) := by rw [hprod]
    _ = ((min i.val j.val : ℕ) + 1 : ℝ) ^ 2 *
          max ((i.val : ℝ) + 1) ((j.val : ℝ) + 1) := by rw [hmin]; ring

/-- Exact sum-of-squares decomposition of the Lehmer quadratic form `xᵀ A x`. -/
theorem lehmerMatrix_dotProduct_mulVec (n : ℕ) (x : Fin n → ℝ) :
    x ⬝ᵥ (lehmerMatrix n *ᵥ x) =
      ∑ k : Fin n, (2 * (k.val : ℝ) + 1) *
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k.val ≤ i.val),
          x i / ((i.val : ℝ) + 1)) ^ 2 := by
  have hrhs :
      (∑ k : Fin n, (2 * (k.val : ℝ) + 1) *
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k.val ≤ i.val),
          x i / ((i.val : ℝ) + 1)) ^ 2) =
      ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        if k.val ≤ i.val ∧ k.val ≤ j.val then
          (2 * (k.val : ℝ) + 1) * ((x i / ((i.val : ℝ) + 1)) * (x j / ((j.val : ℝ) + 1)))
        else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq, Finset.sum_filter, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> first | tauto | ring
  rw [hrhs, Finset.sum_comm, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner :
      (∑ k : Fin n,
        if k.val ≤ i.val ∧ k.val ≤ j.val then
          (2 * (k.val : ℝ) + 1) * ((x i / ((i.val : ℝ) + 1)) * (x j / ((j.val : ℝ) + 1)))
        else 0) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val ≤ i.val ∧ k.val ≤ j.val),
        (2 * (k.val : ℝ) + 1)) * ((x i / ((i.val : ℝ) + 1)) * (x j / ((j.val : ℝ) + 1))) := by
    rw [Finset.sum_mul, ← Finset.sum_filter]
  have hi1 : ((i.val : ℝ) + 1) ≠ 0 := by positivity
  have hj1 : ((j.val : ℝ) + 1) ≠ 0 := by positivity
  rw [hinner, lehmerMatrix_entry_eq_sum]
  field_simp [hi1, hj1]

/-- The `n × n` Lehmer matrix is symmetric positive definite for every `n : ℕ`. -/
theorem lehmerMatrix_posDef (n : ℕ) : (lehmerMatrix n).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨lehmerMatrix_isSymm n, fun x hx ↦ ?_⟩
  rw [star_trivial, lehmerMatrix_dotProduct_mulVec]
  let tailSum : Fin n → ℝ := fun k ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k.val ≤ i.val), x i / ((i.val : ℝ) + 1)
  have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (2 * (k.val : ℝ) + 1) * tailSum k ^ 2 := fun k _ ↦ by positivity
  by_contra hnotpos
  have hsum_zero : (∑ k : Fin n, (2 * (k.val : ℝ) + 1) * tailSum k ^ 2) = 0 :=
    le_antisymm (le_of_not_gt hnotpos) (Finset.sum_nonneg hnonneg)
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
  have htail_zero : ∀ k : Fin n, tailSum k = 0 := by
    intro k
    have hpos : (0 : ℝ) < 2 * (k.val : ℝ) + 1 := by positivity
    rcases mul_eq_zero.mp (hterm_zero k (Finset.mem_univ k)) with h1 | h2
    · linarith
    · exact sq_eq_zero_iff.mp h2
  apply hx
  ext k
  simp only [Pi.zero_apply]
  have hden : ((k.val : ℝ) + 1) ≠ 0 := by positivity
  by_cases hk1 : k.val + 1 < n
  · let kNext : Fin n := ⟨k.val + 1, hk1⟩
    have hfilter :
        Finset.univ.filter (fun i : Fin n ↦ k.val ≤ i.val) =
          insert k (Finset.univ.filter (fun i : Fin n ↦ kNext.val ≤ i.val)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, kNext]
      exact ⟨fun hki ↦ (eq_or_lt_of_le hki).imp (fun h ↦ Fin.ext h.symm) id,
        by rintro (rfl | hlt); exacts [le_rfl, Nat.le_of_succ_le hlt]⟩
    have hnotmem : k ∉ Finset.univ.filter (fun i : Fin n ↦ kNext.val ≤ i.val) := by simp [kNext]
    have hsplit : tailSum k = x k / ((k.val : ℝ) + 1) + tailSum kNext := by
      dsimp only [tailSum]; rw [hfilter, Finset.sum_insert hnotmem]
    have hdiv : x k / ((k.val : ℝ) + 1) = 0 := by
      linarith [htail_zero k, htail_zero kNext, hsplit]
    exact (div_eq_zero_iff.mp hdiv).resolve_right hden
  · have hfilter_singleton : Finset.univ.filter (fun i : Fin n ↦ k.val ≤ i.val) = {k} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hki ↦ Fin.ext (by have := i.isLt; omega), fun h ↦ h ▸ le_rfl⟩
    have hsingle : tailSum k = x k / ((k.val : ℝ) + 1) := by
      dsimp only [tailSum]; rw [hfilter_singleton, Finset.sum_singleton]
    have hdiv : x k / ((k.val : ℝ) + 1) = 0 := by linarith [htail_zero k, hsingle]
    exact (div_eq_zero_iff.mp hdiv).resolve_right hden

/-- Normalized constant all-ones initial vector `(1 / √n) (1, …, 1)ᵀ ∈ ℝ^n`. -/
noncomputable def eigenInitialVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun _ : Fin n ↦ 1 / Real.sqrt (n : ℝ)

@[simp]
theorem eigenInitialVec_ofLp_apply (n : ℕ) (i : Fin n) :
    (eigenInitialVec n).ofLp i = 1 / Real.sqrt (n : ℝ) := by
  unfold eigenInitialVec; rfl

/-- For `0 < n`, the normalized all-ones initial vector has unit Euclidean norm. -/
theorem eigenInitialVec_norm {n : ℕ} (hn : 0 < n) : ‖eigenInitialVec n‖ = 1 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : ‖eigenInitialVec n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    simp only [eigenInitialVec_ofLp_apply, Real.norm_eq_abs, sq_abs, one_div, inv_pow,
      Real.sq_sqrt hnpos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hnpos.ne'
  nlinarith [norm_nonneg (eigenInitialVec n)]

/-- Euclidean vector renormalization `v ↦ ‖v‖₂⁻¹ • v`. -/
noncomputable def normalizeVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ‖v‖⁻¹ • v

@[simp]
theorem normalizeVec_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    normalizeVec v = ‖v‖⁻¹ • v := by
  unfold normalizeVec; rfl

/-- Every nonzero vector has unit Euclidean norm after renormalization. -/
theorem normalizeVec_norm {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ‖normalizeVec v‖ = 1 := by
  rw [normalizeVec_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Eigenpair residual vector `r(v, λ) = A v - λ v ∈ ℝ^n`. -/
noncomputable def eigenResidual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A *ᵥ v.ofLp - lam • v.ofLp)

theorem eigenResidual_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    eigenResidual A v lam = WithLp.toLp 2 (A *ᵥ v.ofLp - lam • v.ofLp) := by
  unfold eigenResidual; rfl

@[simp]
theorem eigenResidual_ofLp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    (eigenResidual A v lam).ofLp = A *ᵥ v.ofLp - lam • v.ofLp := by
  unfold eigenResidual; rfl

theorem eigenResidual_eq_sub_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    eigenResidual A v lam =
      (WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin n)) - lam • v := by
  ext i; simp [eigenResidual_def]

/-- Embeds a scalar eigenvalue parameter `λ ∈ ℝ` into the `1`-dimensional POI space `ℝ¹`. -/
noncomputable def scalarPoi (lam : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ lam

@[simp]
theorem scalarPoi_ofLp_apply (lam : ℝ) (i : Fin 1) :
    (scalarPoi lam).ofLp i = lam := by
  unfold scalarPoi; rfl

/-- Joint-phase eigenvalue residual objective `L(v, λ) = (1 / 2) ‖A v - λ v‖₂²` on
`ParamVec n 1`. -/
noncomputable def eigenLoss {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (θ : ParamVec n 1) : ℝ :=
  (1 / 2 : ℝ) * ‖eigenResidual A (remBlock θ) ((poiBlock θ).ofLp 0)‖ ^ 2

@[simp]
theorem eigenLoss_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (θ : ParamVec n 1) :
    eigenLoss A θ = (1 / 2 : ℝ) * ‖eigenResidual A (remBlock θ) ((poiBlock θ).ofLp 0)‖ ^ 2 := by
  unfold eigenLoss; rfl

/-- The eigenvalue residual loss vanishes if and only if `(remBlock θ, (poiBlock θ) 0)` satisfies
the exact matrix eigenvalue equation `A v = λ v`. -/
theorem eigenLoss_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (θ : ParamVec n 1) :
    eigenLoss A θ = 0 ↔ A *ᵥ (remBlock θ).ofLp = (poiBlock θ).ofLp 0 • (remBlock θ).ofLp := by
  rw [eigenLoss_apply]
  simp only [one_div, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, ne_eq,
    not_false_eq_true, pow_eq_zero_iff, norm_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [eigenResidual_ofLp, WithLp.ofLp_zero, sub_eq_zero] using congr_arg WithLp.ofLp h
  · ext i; simp [h]

/-- Selective-phase reduced eigenvalue objective `Φ(θ_poi) = (1 / 2) ‖A v̄ - λ v̄‖₂²` for a
frozen vector `v̄ ∈ ℝ^n`. -/
noncomputable def eigenReducedObj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (vBar : EuclideanSpace ℝ (Fin n)) (θpoi : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  reducedLeastSquaresObj (eigenResidual A vBar (θpoi.ofLp 0))

@[simp]
theorem eigenReducedObj_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (vBar : EuclideanSpace ℝ (Fin n)) (θpoi : EuclideanSpace ℝ (Fin 1)) :
    eigenReducedObj A vBar θpoi =
      reducedLeastSquaresObj (eigenResidual A vBar (θpoi.ofLp 0)) := by
  unfold eigenReducedObj; rfl

/-- Selective objective compatibility for the eigenvalue formulation holds with exact constants
`c = 1` and `C = 0`. -/
theorem eigen_selective_compatible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (vBar : EuclideanSpace ℝ (Fin n)) :
    IsSelectiveCompatible (eigenLoss A)
      (fun v θpoi ↦ eigenResidual A v (θpoi.ofLp 0)) vBar := by
  rw [isSelectiveCompatible_def]
  refine ⟨1, 0, zero_lt_one, fun θpoi ↦ ?_⟩
  rw [eigenLoss_apply, remBlock_recombineBlock, poiBlock_recombineBlock,
    reducedLeastSquaresObj_apply]
  ring

/-- Quadratic form / Rayleigh inner product `vᵀ A v = ⟨v, A v⟩` for `v ∈ ℝ^n`. -/
noncomputable def rayleighQuotientVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ v (WithLp.toLp 2 (A *ᵥ v.ofLp))

@[simp]
theorem rayleighQuotientVec_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    rayleighQuotientVec A v = inner ℝ v (WithLp.toLp 2 (A *ᵥ v.ofLp)) := by
  unfold rayleighQuotientVec; rfl

/-- Matrix representation `J_poi = -v̄ ∈ ℝ^{n × 1}` of the eigenvalue residual Jacobian with
respect to the scalar POI `λ`. -/
def eigenJacobian {n : ℕ} (vBar : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ -vBar.ofLp i

@[simp]
theorem eigenJacobian_apply {n : ℕ} (vBar : EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin 1) :
    eigenJacobian vBar i j = -vBar.ofLp i := by
  unfold eigenJacobian; rfl

/-- Derivative of the eigenpair residual `λ ↦ A v̄ - λ v̄` with respect to the scalar POI `λ`,
giving the Jacobian vector `-v̄`. -/
theorem hasDerivAt_eigenResidual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (vBar : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    HasDerivAt (eigenResidual A vBar) (-vBar) lam := by
  have heq : eigenResidual A vBar =
      fun l : ℝ ↦ (WithLp.toLp 2 (A *ᵥ vBar.ofLp) : EuclideanSpace ℝ (Fin n)) - l • vBar :=
    funext (eigenResidual_eq_sub_smul A vBar)
  rw [heq]
  have hsmul : HasDerivAt (fun l : ℝ ↦ l • vBar) vBar lam := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id lam).smul_const vBar
  exact hsmul.const_sub (WithLp.toLp 2 (A *ᵥ vBar.ofLp) : EuclideanSpace ℝ (Fin n))

/-- Exact scalar derivative of the reduced eigenvalue objective
`λ ↦ Φ(λ) = (1 / 2) ‖A v̄ - λ v̄‖₂²`, equal to `λ ‖v̄‖₂² - v̄ᵀ A v̄`. -/
theorem hasDerivAt_eigenReducedObj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (vBar : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    HasDerivAt (fun l : ℝ ↦ eigenReducedObj A vBar (scalarPoi l))
      (lam * ‖vBar‖ ^ 2 - rayleighQuotientVec A vBar) lam := by
  have hfderiv := hasFDerivAt_reducedLeastSquaresObj
    (hasDerivAt_eigenResidual A vBar lam).hasFDerivAt
  have hderiv : HasDerivAt (fun l : ℝ ↦ reducedLeastSquaresObj (eigenResidual A vBar l))
      (inner ℝ (eigenResidual A vBar lam) (-vBar)) lam := by
    simpa [ContinuousLinearMap.comp_apply] using hfderiv.hasDerivAt
  have hinner : inner ℝ (eigenResidual A vBar lam) (-vBar) =
      lam * ‖vBar‖ ^ 2 - rayleighQuotientVec A vBar := by
    rw [eigenResidual_eq_sub_smul, inner_neg_right, inner_sub_left, inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm vBar, rayleighQuotientVec_apply]
    simp only [conj_trivial]
    ring
  rw [hinner] at hderiv
  simpa only [eigenReducedObj_apply, scalarPoi_ofLp_apply] using hderiv

private lemma eigenReducedObj_unit_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {vBar : EuclideanSpace ℝ (Fin n)} (hv : ‖vBar‖ = 1) (lam : ℝ) :
    eigenReducedObj A vBar (scalarPoi lam) =
      (1 / 2 : ℝ) * (‖WithLp.toLp 2 (A *ᵥ vBar.ofLp)‖ ^ 2 - rayleighQuotientVec A vBar ^ 2) +
        (1 / 2 : ℝ) * (lam - rayleighQuotientVec A vBar) ^ 2 := by
  rw [eigenReducedObj_apply, scalarPoi_ofLp_apply, reducedLeastSquaresObj_apply,
    eigenResidual_eq_sub_smul, norm_sub_sq_real, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, hv, real_inner_comm, rayleighQuotientVec_apply]
  ring

/-- When `‖v̄‖₂ = 1`, the Rayleigh quotient `v̄ᵀ A v̄` is the exact global minimizer of the
reduced eigenvalue objective `Φ(λ)`. -/
theorem eigenReducedObj_rayleigh_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {vBar : EuclideanSpace ℝ (Fin n)} (hv : ‖vBar‖ = 1) (lam : ℝ) :
    eigenReducedObj A vBar (scalarPoi (rayleighQuotientVec A vBar)) ≤
      eigenReducedObj A vBar (scalarPoi lam) := by
  rw [eigenReducedObj_unit_eq A hv (rayleighQuotientVec A vBar),
    eigenReducedObj_unit_eq A hv lam]
  linarith [sq_nonneg (lam - rayleighQuotientVec A vBar)]

/-- Closed-form damped Levenberg-Marquardt update `(μ λ + v̄ᵀ A v̄) / (1 + μ)` for the scalar
eigenvalue POI with normalized vector `v̄`. -/
noncomputable def eigenLMStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (vBar : EuclideanSpace ℝ (Fin n)) (μ lam : ℝ) : ℝ :=
  (μ * lam + rayleighQuotientVec A vBar) / (1 + μ)

theorem eigenLMStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (vBar : EuclideanSpace ℝ (Fin n)) :
    eigenLMStep A vBar = fun μ lam ↦ (μ * lam + rayleighQuotientVec A vBar) / (1 + μ) := by
  unfold eigenLMStep; rfl

@[simp]
theorem eigenLMStep_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (vBar : EuclideanSpace ℝ (Fin n)) (μ lam : ℝ) :
    eigenLMStep A vBar μ lam = (μ * lam + rayleighQuotientVec A vBar) / (1 + μ) := by
  unfold eigenLMStep; rfl

/-- When `‖v̄‖₂ = 1` and `1 + μ ≠ 0`, `eigenLMStep A vBar μ lam` solves the Levenberg-Marquardt
normal equations `(Jᵀ J + μ I₁) Δλ = Jᵀ r` with `J = -v̄`. -/
theorem eigenLMStep_isLMStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {vBar : EuclideanSpace ℝ (Fin n)} (hv : ‖vBar‖ = 1) {μ : ℝ} (hμ : 1 + μ ≠ 0) (lam : ℝ) :
    IsLMStep (eigenJacobian vBar) (eigenResidual A vBar lam).ofLp μ
      (scalarPoi lam) (scalarPoi (eigenLMStep A vBar μ lam)) := by
  rw [isLMStep_def]
  ext j
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  have hv_sum : (∑ i : Fin n, vBar.ofLp i * vBar.ofLp i) = 1 := by
    have h1 : ‖vBar‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)] at h1
    simpa [Real.norm_eq_abs, sq] using h1
  have hrq_sum :
      (∑ i : Fin n, vBar.ofLp i * (A *ᵥ vBar.ofLp) i) = rayleighQuotientVec A vBar := by
    rw [rayleighQuotientVec_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hnorm_entry : lmNormalMatrix (eigenJacobian vBar) μ 0 0 = 1 + μ := by
    rw [lmNormalMatrix_apply]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, eigenJacobian_apply,
      neg_mul_neg, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hv_sum]
  have hrhs_entry : lmRhs (eigenJacobian vBar) (eigenResidual A vBar lam).ofLp 0 =
      lam - rayleighQuotientVec A vBar := by
    rw [lmRhs_apply, Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply, eigenJacobian_apply, eigenResidual_ofLp, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    have hlin :
        (∑ x : Fin n, -vBar.ofLp x * ((A *ᵥ vBar.ofLp) x - lam * vBar.ofLp x)) =
          lam * (∑ x : Fin n, vBar.ofLp x * vBar.ofLp x) -
            (∑ x : Fin n, vBar.ofLp x * (A *ᵥ vBar.ofLp) x) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin, hv_sum, hrq_sum, mul_one]
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hnorm_entry, hrhs_entry]
  simp only [Pi.sub_apply, scalarPoi_ofLp_apply, eigenLMStep_apply]
  field_simp [hμ]
  ring

/-- For every strictly positive damping parameter `0 < μ` and unit vector `‖v̄‖₂ = 1`, the
damped Levenberg-Marquardt update does not increase the reduced eigenvalue objective `Φ`. -/
theorem eigenReducedObj_lmStep_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {vBar : EuclideanSpace ℝ (Fin n)} (hv : ‖vBar‖ = 1) {μ : ℝ} (hμ : 0 < μ) (lam : ℝ) :
    eigenReducedObj A vBar (scalarPoi (eigenLMStep A vBar μ lam)) ≤
      eigenReducedObj A vBar (scalarPoi lam) := by
  rw [eigenReducedObj_unit_eq A hv (eigenLMStep A vBar μ lam),
    eigenReducedObj_unit_eq A hv lam]
  have h1μ : (0 : ℝ) < 1 + μ := by linarith
  have hdiff : eigenLMStep A vBar μ lam - rayleighQuotientVec A vBar =
      μ / (1 + μ) * (lam - rayleighQuotientVec A vBar) := by
    rw [eigenLMStep_apply]; field_simp [h1μ.ne']; ring
  have hgap :
      (lam - rayleighQuotientVec A vBar) ^ 2 -
        (eigenLMStep A vBar μ lam - rayleighQuotientVec A vBar) ^ 2 =
      (1 + 2 * μ) / (1 + μ) ^ 2 * (lam - rayleighQuotientVec A vBar) ^ 2 := by
    rw [hdiff]; field_simp [h1μ.ne']; ring
  have hgap_nonneg : 0 ≤ (1 + 2 * μ) / (1 + μ) ^ 2 * (lam - rayleighQuotientVec A vBar) ^ 2 := by
    positivity
  linarith

/-- As the Levenberg-Marquardt damping `μ → 0`, the damped update converges to the exact
one-step Gauss-Newton Rayleigh-quotient update `v̄ᵀ A v̄`. -/
theorem eigenLMStep_tendsto_rayleigh {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (vBar : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    Filter.Tendsto (fun μ ↦ eigenLMStep A vBar μ lam) (nhds 0)
      (nhds (rayleighQuotientVec A vBar)) := by
  have hcont : ContinuousAt (fun μ : ℝ ↦ (μ * lam + rayleighQuotientVec A vBar) / (1 + μ)) 0 := by
    refine ContinuousAt.div ?_ ?_ (by norm_num)
    · exact (continuousAt_id.mul continuousAt_const).add continuousAt_const
    · exact continuousAt_const.add continuousAt_id
  have heval : ((0 : ℝ) * lam + rayleighQuotientVec A vBar) / (1 + 0) =
      rayleighQuotientVec A vBar := by ring
  have hfun : (fun μ ↦ eigenLMStep A vBar μ lam) =
      fun μ ↦ (μ * lam + rayleighQuotientVec A vBar) / (1 + μ) :=
    funext fun μ ↦ eigenLMStep_apply A vBar μ lam
  have htend := hcont.tendsto
  rw [heval] at htend
  rw [hfun]
  exact htend

/-- Vector-valued selective LM update operator on `ℝ¹` associated with `eigenLMStep`. -/
noncomputable def eigenLMUpdate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (vBar : EuclideanSpace ℝ (Fin n)) (θpoi : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  scalarPoi (eigenLMStep A vBar μ (θpoi.ofLp 0))

@[simp]
theorem eigenLMUpdate_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (vBar : EuclideanSpace ℝ (Fin n)) (θpoi : EuclideanSpace ℝ (Fin 1)) :
    eigenLMUpdate A μ vBar θpoi = scalarPoi (eigenLMStep A vBar μ (θpoi.ofLp 0)) := by
  unfold eigenLMUpdate; rfl

/-- Conditional cycle-wise descent on the Lehmer matrix eigenvalue problem: whenever the joint
phase does not increase `eigenLoss` and produces a unit-norm eigenvector iterate, the completed
HJSO cycle with damped LM step `eigenLMUpdate` (`0 < μ`) does not increase `eigenLoss`. -/
theorem lehmer_hjsoCycle_descent {n : ℕ}
    {foUpdate : ParamVec n 1 → ParamVec n 1} {stopFO : ParamVec n 1 → Bool}
    {stopLM : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) → Bool}
    {μ : ℝ} (hμ : 0 < μ) {tFO tLM : ℕ} {θ : ParamVec n 1}
    (hJoint : eigenLoss (lehmerMatrix n) (foPhase foUpdate stopFO tFO θ) ≤
      eigenLoss (lehmerMatrix n) θ)
    (hNorm : ‖remBlock (foPhase foUpdate stopFO tFO θ)‖ = 1) :
    eigenLoss (lehmerMatrix n)
      (hjsoCycle foUpdate stopFO (eigenLMUpdate (lehmerMatrix n) μ) stopLM tFO tLM θ) ≤
    eigenLoss (lehmerMatrix n) θ := by
  apply conditional_cyclewise_descent
    (r := fun v θpoi ↦ eigenResidual (lehmerMatrix n) v (θpoi.ofLp 0)) hJoint
  · exact eigen_selective_compatible (lehmerMatrix n) _
  · refine lmPhase_monotone
      (Φ := fun θpoi ↦
        reducedLeastSquaresObj (eigenResidual (lehmerMatrix n)
          (remBlock (foPhase foUpdate stopFO tFO θ)) (θpoi.ofLp 0)))
      stopLM (fun θpoi ↦ ?_) tLM _
    have hpoi : scalarPoi (θpoi.ofLp 0) = θpoi := by
      ext j
      rw [Subsingleton.elim j 0]
      simp
    simpa only [eigenLMUpdate_apply, eigenReducedObj_apply, hpoi] using
      eigenReducedObj_lmStep_le (lehmerMatrix n) hNorm hμ (θpoi.ofLp 0)

/-- Concrete non-degenerate Lehmer-matrix HJSO cycle descent for every dimension `n ≥ 1` and
damping `μ > 0`, starting from the normalized all-ones initialization
`(eigenInitialVec n, scalarPoi lam₀)`. -/
theorem eigen_hjsoCycle_descent {n : ℕ} (hn : 1 ≤ n)
    (stopLM : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) → Bool)
    {μ : ℝ} (hμ : 0 < μ) (tLM : ℕ) (lam₀ : ℝ) :
    let θ₀ := recombineBlock (eigenInitialVec n) (scalarPoi lam₀)
    (lehmerMatrix n).PosDef ∧ ‖eigenInitialVec n‖ = 1 ∧
      eigenLoss (lehmerMatrix n)
        (hjsoCycle id (fun _ ↦ true) (eigenLMUpdate (lehmerMatrix n) μ) stopLM 0 tLM θ₀) ≤
      eigenLoss (lehmerMatrix n) θ₀ := by
  have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
  have hnorm : ‖eigenInitialVec n‖ = 1 := eigenInitialVec_norm hn_pos
  refine ⟨lehmerMatrix_posDef n, hnorm, ?_⟩
  exact lehmer_hjsoCycle_descent (foUpdate := id) (stopFO := fun _ ↦ true)
    (stopLM := stopLM) hμ (tFO := 0) (tLM := tLM)
    (θ := recombineBlock (eigenInitialVec n) (scalarPoi lam₀))
    (by simp) (by simp [hnorm])

end Papers.arxiv_2609_37308
