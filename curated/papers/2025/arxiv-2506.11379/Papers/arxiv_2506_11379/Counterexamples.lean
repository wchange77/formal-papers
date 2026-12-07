module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Li, Liang Ding, "SVD method for sparse
   recovery", arXiv:2506.11379, https://arxiv.org/abs/2506.11379. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11379.L1Regularization
public import Papers.arxiv_2506_11379.LHalfRegularization
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Joint Non-Vacuity Witnesses and Counterexamples on $\ell^2(\mathbb{N}, \mathbb{R})$

Diagonal operators on $\ell^2(\mathbb{N}, \mathbb{R})$ for Long Li and Liang Ding, *"SVD method
for sparse recovery"* (`arXiv:2506.11379v1`) under standard Lean axioms: joint non-vacuity
witnesses on `harmonicDiagCLM` ($\sigma_n = (n + 1)^{-1}$) for Theorem 3.3, Remark 3.4, and
Theorems 3.6, 3.8, 3.9 (including `l1SvdOp_noisy_rate_adjoint_l43`), 3.12, and 3.13, and
genuine-carrier counterexamples for the Section 2 and Section 3 statement discrepancies in
`main.tex` (`arXiv:2506.11379v1`).

## Main declarations

- `Papers.arxiv_2506_11379.stdBasisVec`, `Papers.arxiv_2506_11379.harmonicDiagCLM`,
  `Papers.arxiv_2506_11379.isSingularSystem_harmonicDiagCLM`,
  `Papers.arxiv_2506_11379.isCompact_injective_infiniteRank_harmonicDiagCLM`,
  `Papers.arxiv_2506_11379.slowDecaySigma`, `Papers.arxiv_2506_11379.slowDecayDiagCLM`,
  `Papers.arxiv_2506_11379.isSingularSystem_slowDecayDiagCLM`,
  `Papers.arxiv_2506_11379.isCompact_injective_infiniteRank_slowDecayDiagCLM`,
  `Papers.arxiv_2506_11379.slowDecaySource`: canonical $\ell^2(\mathbb{N}, \mathbb{R})$
  basis vectors, compact diagonal operators, and slow-decay source vector.
- `Papers.arxiv_2506_11379.nonvacuous_l1SvdOp_unique_minimizer`,
  `Papers.arxiv_2506_11379.nonvacuous_l1SvdOp_source_rates`,
  `Papers.arxiv_2506_11379.nonvacuous_l1SvdOp_regularization_and_rates`,
  `Papers.arxiv_2506_11379.nonvacuous_lHalfSvdOp_stationary_and_global`: joint non-vacuity
  witnesses for variational optimality, source-condition rates, `l1SvdOp_noisy_rate_adjoint_l43`,
  Gram/sparse noisy rates, and $\ell^{1/2}$ stationarity and global optimality.
- `Papers.arxiv_2506_11379.counterexample_lemma2_5_finite_rank`,
  `Papers.arxiv_2506_11379.counterexample_lemma2_5_singular_expansions`,
  `Papers.arxiv_2506_11379.counterexample_lemma2_6`: Section 2 counterexamples for finite-rank
  singular systems, kernel elements in singular expansions, and the spectral coordinate identity.
- `Papers.arxiv_2506_11379.counterexample_theorem3_1`,
  `Papers.arxiv_2506_11379.counterexample_theorem3_3_necessity`,
  `Papers.arxiv_2506_11379.not_exists_uniform_linear_bound_l1SvdOp`,
  `Papers.arxiv_2506_11379.not_exists_uniform_linear_bound_lHalfSvdOp`,
  `Papers.arxiv_2506_11379.not_tendsto_self_of_ker_ne_bot`,
  `Papers.arxiv_2506_11379.not_exists_uniform_c1_c2_theorem3_8`,
  `Papers.arxiv_2506_11379.counterexample_theorem3_8_l2_source_rates`,
  `Papers.arxiv_2506_11379.tendsto_printed_schedule_noise_term_atTop`,
  `Papers.arxiv_2506_11379.counterexample_theorem3_9_printed_schedules`,
  `Papers.arxiv_2506_11379.counterexample_theorem3_9_proof_schedules`,
  `Papers.arxiv_2506_11379.counterexample_theorem3_12_transition_and_local_radius`: Section 3
  counterexamples for spectral filters at $\sigma_0 = \|K\|$, variational necessity with
  nontrivial kernel, uniform linear bounds, kernel projection, source-rate uniform constants and
  $\ell^2$ regularity, printed and proof parameter schedules, and the $\ell^{1/2}$ transition
  region and local optimality radius.
-/

public noncomputable section

namespace Papers.arxiv_2506_11379

open scoped lp NNReal ENNReal InnerProductSpace

/-! ### 1. Canonical Infinite-Rank Compact Diagonal Operators on `ℓ^2(ℕ, ℝ)` -/

/-- Standard orthonormal coordinate vector $e_n \in \ell^2(\mathbb{N}, \mathbb{R})$. -/
def stdBasisVec (n : ℕ) : ℓ^2(ℕ, ℝ) := lp.single 2 n (1 : ℝ)

/-- Unapplied definitional equality for `stdBasisVec`. -/
theorem stdBasisVec_def (n : ℕ) : stdBasisVec n = lp.single 2 n (1 : ℝ) := by rfl

/-- Coordinate evaluation of `stdBasisVec`. -/
@[simp] theorem stdBasisVec_apply (m n : ℕ) :
    stdBasisVec m n = if n = m then (1 : ℝ) else 0 := by
  rw [stdBasisVec_def, lp.coeFn_single]; by_cases hnm : n = m <;> simp [hnm]

@[simp] private lemma norm_stdBasisVec (n : ℕ) : ‖stdBasisVec n‖ = 1 := by
  rw [stdBasisVec_def, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
@[simp] private lemma inner_stdBasisVec_right (x : ℓ^2(ℕ, ℝ)) (n : ℕ) :
    ⟪x, stdBasisVec n⟫_ℝ = x n := by
  rw [stdBasisVec_def, lp.inner_single_right, RCLike.inner_apply, RCLike.conj_to_real, one_mul]
@[simp] private lemma inner_stdBasisVec_left (n : ℕ) (x : ℓ^2(ℕ, ℝ)) :
    ⟪stdBasisVec n, x⟫_ℝ = x n := by rw [real_inner_comm, inner_stdBasisVec_right]
private lemma stdBasisVec_ne_zero (n : ℕ) : stdBasisVec n ≠ 0 := fun h0 ↦ by
  have h := congr_arg (fun z : ℓ^2(ℕ, ℝ) ↦ z n) h0; simp at h

private lemma not_hasFiniteRange_of_nat_isSingularSystem {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {K : X →L[ℝ] Y} {σ : ℕ → ℝ} {v : ℕ → X} {u : ℕ → Y}
    (hS : K.IsSingularSystem σ v u) : ¬ (K : X →ₗ[ℝ] Y).HasFiniteRange := fun hfin ↦ by
  rw [LinearMap.hasFiniteRange_iff_range, ← Module.Finite.iff_fg] at hfin
  let uRange : ℕ → LinearMap.range (K : X →ₗ[ℝ] Y) := fun n ↦ ⟨u n, (σ n)⁻¹ • v n, by
    change K ((σ n)⁻¹ • v n) = u n; rw [map_smul, hS.map_right n, RCLike.ofReal_real_eq_id, id_eq,
      smul_smul, inv_mul_cancel₀ (hS.pos n).ne', one_smul]⟩
  have hcomp : (LinearMap.range (K : X →ₗ[ℝ] Y)).subtype ∘ uRange = u := rfl
  have _ : Finite ℕ := (LinearIndependent.of_comp (LinearMap.range (K : X →ₗ[ℝ] Y)).subtype
    (hcomp.symm ▸ hS.orthonormal_left.linearIndependent)).finite
  exact not_finite ℕ

private lemma diagCLM_props (d : ℓ^∞(ℕ, ℝ)) (σ : ℕ → ℝ) (hd : ∀ n, d n = σ n)
    (hpos : ∀ n, 0 < σ n) (htend : Filter.Tendsto σ Filter.atTop (nhds 0)) :
    (lp.diagonalCLM (p := 2) d).IsSingularSystem σ stdBasisVec stdBasisVec ∧
      IsCompactOperator (lp.diagonalCLM (p := 2) d) ∧
      Function.Injective (lp.diagonalCLM (p := 2) d) ∧
      ¬ (lp.diagonalCLM (p := 2) d : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)).HasFiniteRange := by
  have hS : (lp.diagonalCLM (p := 2) d).IsSingularSystem σ stdBasisVec stdBasisVec := by
    have h0 := ContinuousLinearMap.isSingularSystem_diagonalCLM d fun n ↦ (hd n).symm ▸ hpos n
    rwa [funext hd, (funext fun i ↦ (stdBasisVec_def i).symm :
      (fun i ↦ lp.single 2 i (1 : ℝ)) = stdBasisVec)] at h0
  refine ⟨hS, lp.isCompactOperator_diagonalCLM (p := 2) d ?_, fun x₁ x₂ h12 ↦ ?_,
    not_hasFiniteRange_of_nat_isSingularSystem hS⟩
  · rw [Nat.cofinite_eq_atTop]
    exact htend.congr fun n ↦ by rw [hd n, Real.norm_of_nonneg (hpos n).le]
  · ext n; have hn := congr_arg (fun z : ℓ^2(ℕ, ℝ) ↦ z n) h12
    simp only [lp.diagonalCLM_apply, hd] at hn; exact mul_left_cancel₀ (hpos n).ne' hn

private lemma antitone_harmonicNNReal : Antitone (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹) := fun _ _ hmn ↦
  inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
private def harmonicDiagSeq : ℓ^∞(ℕ, ℝ) := lp.ofAntitone ℝ antitone_harmonicNNReal
private lemma harmonicDiagSeq_apply (n : ℕ) : harmonicDiagSeq n = 1 / ((n : ℝ) + 1) := by
  simp [harmonicDiagSeq, one_div]

/-- Canonical infinite-rank compact injective diagonal operator with $\sigma_n = 1 / (n + 1)$. -/
def harmonicDiagCLM : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) := lp.diagonalCLM (p := 2) harmonicDiagSeq

/-- Coordinate evaluation of `harmonicDiagCLM`. -/
@[simp] theorem harmonicDiagCLM_apply (x : ℓ^2(ℕ, ℝ)) (n : ℕ) :
    harmonicDiagCLM x n = (1 / ((n : ℝ) + 1)) * x n := by
  rw [harmonicDiagCLM, lp.diagonalCLM_apply, harmonicDiagSeq_apply]

/-- The harmonic singular values $\sigma_n = 1 / (n + 1)$ are antitone and tend to $0$. -/
theorem antitone_and_tendsto_harmonicSigma : Antitone (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∧
    Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
  ⟨fun _ _ hmn ↦ one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hmn 1), tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- Canonical singular system of `harmonicDiagCLM`. -/
theorem isSingularSystem_harmonicDiagCLM :
    harmonicDiagCLM.IsSingularSystem (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) stdBasisVec stdBasisVec :=
  (diagCLM_props harmonicDiagSeq _ harmonicDiagSeq_apply (fun _ ↦ by positivity)
    antitone_and_tendsto_harmonicSigma.2).1

/-- `harmonicDiagCLM` is compact, injective, and of infinite rank. -/
theorem isCompact_injective_infiniteRank_harmonicDiagCLM :
    IsCompactOperator harmonicDiagCLM ∧ Function.Injective harmonicDiagCLM ∧
      ¬ (harmonicDiagCLM : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)).HasFiniteRange :=
  (diagCLM_props harmonicDiagSeq _ harmonicDiagSeq_apply (fun _ ↦ by positivity)
    antitone_and_tendsto_harmonicSigma.2).2

/-- Slow-decay singular value sequence $\sigma_n = (n + 1)^{-1/10}$ on $\mathbb{N}$. -/
def slowDecaySigma (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(1 / 10 : ℝ))

/-- Unapplied definitional equality for `slowDecaySigma`. -/
theorem slowDecaySigma_def (n : ℕ) : slowDecaySigma n = ((n : ℝ) + 1) ^ (-(1 / 10 : ℝ)) := by rfl

private lemma slowDecaySigma_pos (n : ℕ) : 0 < slowDecaySigma n :=
  Real.rpow_pos_of_pos (by positivity) _
private lemma antitone_slowDecayNNReal :
    Antitone (fun n : ℕ ↦ (⟨slowDecaySigma n, (slowDecaySigma_pos n).le⟩ : ℝ≥0)) := fun _ _ hmn ↦ by
  change slowDecaySigma _ ≤ slowDecaySigma _; rw [slowDecaySigma_def, slowDecaySigma_def,
    Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1) (by norm_num))
private def slowDecayDiagSeq : ℓ^∞(ℕ, ℝ) := lp.ofAntitone ℝ antitone_slowDecayNNReal
private lemma slowDecayDiagSeq_apply (n : ℕ) : slowDecayDiagSeq n = slowDecaySigma n :=
  lp.ofAntitone_apply ℝ antitone_slowDecayNNReal n
private lemma tendsto_slowDecaySigma : Filter.Tendsto slowDecaySigma Filter.atTop (nhds 0) := by
  have ht1 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp ht1).congr fun _ ↦ rfl

/-- Infinite-rank compact injective diagonal operator with $\sigma_n = (n + 1)^{-1/10}$. -/
def slowDecayDiagCLM : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) := lp.diagonalCLM (p := 2) slowDecayDiagSeq

/-- Coordinate evaluation of `slowDecayDiagCLM`. -/
@[simp] theorem slowDecayDiagCLM_apply (x : ℓ^2(ℕ, ℝ)) (n : ℕ) :
    slowDecayDiagCLM x n = slowDecaySigma n * x n := by
  rw [slowDecayDiagCLM, lp.diagonalCLM_apply, slowDecayDiagSeq_apply]

/-- Canonical singular system of `slowDecayDiagCLM`. -/
theorem isSingularSystem_slowDecayDiagCLM :
    slowDecayDiagCLM.IsSingularSystem slowDecaySigma stdBasisVec stdBasisVec :=
  (diagCLM_props slowDecayDiagSeq _ slowDecayDiagSeq_apply slowDecaySigma_pos
    tendsto_slowDecaySigma).1

/-- `slowDecayDiagCLM` is compact, injective, and of infinite rank. -/
theorem isCompact_injective_infiniteRank_slowDecayDiagCLM :
    IsCompactOperator slowDecayDiagCLM ∧ Function.Injective slowDecayDiagCLM ∧
      ¬ (slowDecayDiagCLM : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)).HasFiniteRange :=
  (diagCLM_props slowDecayDiagSeq _ slowDecayDiagSeq_apply slowDecaySigma_pos
    tendsto_slowDecaySigma).2

private lemma summable_shift_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)) := by
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-p)) := Real.summable_nat_rpow.mpr (by linarith)
  exact (hs.comp_injective Nat.succ_injective).congr fun n ↦ by simp [Nat.cast_add, Nat.cast_one]
private lemma memℓp_rpow_neg {q : ℝ} (hq : 1 / 2 < q) :
    Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-q)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine (summable_shift_rpow_neg (p := 2 * q) (by linarith)).congr fun n ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity)]; ring_nf

/-- Canonical $\ell^2(\mathbb{N}, \mathbb{R})$ source vector $z_n = (n + 1)^{-3/5}$. -/
def slowDecaySource : ℓ^2(ℕ, ℝ) :=
  ⟨fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 5 : ℝ)), memℓp_rpow_neg (by norm_num)⟩

/-- Coordinate evaluation of `slowDecaySource`. -/
@[simp] theorem slowDecaySource_apply (n : ℕ) :
    slowDecaySource n = ((n : ℝ) + 1) ^ (-(3 / 5 : ℝ)) := by rfl

private lemma slowDecaySource_ne_zero : slowDecaySource ≠ 0 := fun h0 ↦ by
  have h := congr_arg (fun z : ℓ^2(ℕ, ℝ) ↦ z 0) h0; simp at h

/-! ### 2. Joint Non-Vacuity Witnesses on `harmonicDiagCLM` -/

private lemma isSSparse_one_smul_stdBasisVec {a : ℝ} (ha : a ≠ 0) (n₀ : ℕ) :
    IsSSparse stdBasisVec 1 (a • stdBasisVec n₀) := by
  have hsupp : basisSupport stdBasisVec (a • stdBasisVec n₀) = {n₀} := by
    ext n; rw [mem_basisSupport_iff, Set.mem_singleton_iff, real_inner_smul_left,
      inner_stdBasisVec_right, stdBasisVec_apply]; by_cases hnn : n = n₀ <;> simp [hnn, ha]
  rw [isSSparse_iff, isBasisSparse_iff, l0Count_def, hsupp]
  exact ⟨Set.finite_singleton n₀, Set.ncard_singleton n₀⟩

/-- Joint non-vacuity witness on `harmonicDiagCLM`: for $\alpha = 1 / 2$ and $y^\delta = 2 e_0$,
`l1SvdOp` equals $(7 / 4) e_0 \ne 0$, is $1$-sparse, and is the strict unique global minimizer. -/
theorem nonvacuous_l1SvdOp_unique_minimizer :
    let K := harmonicDiagCLM; let yδ : ℓ^2(ℕ, ℝ) := (2 : ℝ) • stdBasisVec 0
    let xStar := l1SvdOp isSingularSystem_harmonicDiagCLM (1 / 2) yδ
    IsCompactOperator K ∧ Function.Injective K ∧ ¬ (K : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)).HasFiniteRange ∧
      xStar = (7 / 4 : ℝ) • stdBasisVec 0 ∧ xStar ≠ 0 ∧ IsSSparse stdBasisVec 1 xStar ∧
      (∀ x : ℓ^2(ℕ, ℝ), IsSparsityMinimizer K stdBasisVec 1 (1 / 2) yδ x ↔ x = xStar) ∧
      (∀ h : ℓ^2(ℕ, ℝ), h ≠ 0 → sparsityObjectiveENNReal K stdBasisVec 1 (1 / 2) yδ xStar <
        sparsityObjectiveENNReal K stdBasisVec 1 (1 / 2) yδ (xStar + h)) := by
  intro K yδ xStar; obtain ⟨hK, hinj, hinf⟩ := isCompact_injective_infiniteRank_harmonicDiagCLM
  have hxStar_eq : xStar = (7 / 4 : ℝ) • stdBasisVec 0 := by
    rw [show xStar = l1SvdOp isSingularSystem_harmonicDiagCLM (1 / 2) yδ from rfl, l1SvdOp_def,
      tsum_eq_single 0]
    · have hinner : ⟪yδ, stdBasisVec 0⟫_ℝ = 2 := by
        simp only [yδ, real_inner_smul_left, inner_stdBasisVec_right]
        norm_num
      have harg : (1 / (((0 : ℕ) : ℝ) + 1)) * ⟪yδ, stdBasisVec 0⟫_ℝ = 2 := by
        rw [hinner]
        norm_num
      rw [harg, softThresholdOp_of_ge (by norm_num) (by norm_num)]
      norm_num
    · intro n hn; simp [yδ, real_inner_smul_left, hn, softThresholdOp_zero_right]
  have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun z : ℓ^2(ℕ, ℝ) ↦ ⟪z, stdBasisVec 0⟫_ℝ) (hxStar_eq.symm.trans h0)
    simp [real_inner_smul_left] at h
  exact ⟨hK, hinj, hinf, hxStar_eq, hxStar_ne, hxStar_eq ▸ isSSparse_one_smul_stdBasisVec
    (by norm_num) 0, isSparsityMinimizer_l1_iff_of_injective isSingularSystem_harmonicDiagCLM hK
    hinj (by norm_num) yδ, fun h hh ↦ l1SvdOp_strict_min_of_injective
    isSingularSystem_harmonicDiagCLM hK hinj (by norm_num) yδ hh⟩

private def invSqSource : ℓ^2(ℕ, ℝ) :=
  ⟨fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-2 : ℝ), memℓp_rpow_neg (by norm_num)⟩
@[simp] private lemma invSqSource_apply (n : ℕ) : invSqSource n = ((n : ℝ) + 1) ^ (-2 : ℝ) := rfl
private lemma not_isBasisSparse_invSqSource : ¬ IsBasisSparse stdBasisVec invSqSource := by
  rw [isBasisSparse_iff, show basisSupport stdBasisVec invSqSource = Set.univ from Set.ext fun n ↦
    by simp only [mem_basisSupport_iff, inner_stdBasisVec_right, invSqSource_apply, Set.mem_univ,
         iff_true]; exact (Real.rpow_pos_of_pos (by positivity) _).ne']; exact Set.infinite_univ
private lemma summable_invSqSource_l1 :
    Summable (fun n : ℕ ↦ |⟪invSqSource, stdBasisVec n⟫_ℝ|) :=
  (summable_shift_rpow_neg (p := 2) (by norm_num)).congr fun n ↦ by
    rw [inner_stdBasisVec_right, invSqSource_apply,
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
private lemma summable_invSqSource_l43 :
    Summable (fun n : ℕ ↦ |⟪invSqSource, stdBasisVec n⟫_ℝ| ^ (4 / 3 : ℝ)) :=
  (summable_shift_rpow_neg (p := 8 / 3) (by norm_num)).congr fun n ↦ by
    rw [inner_stdBasisVec_right, invSqSource_apply,
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), ← Real.rpow_mul (by positivity)]
    norm_num
private lemma isSSparse_two_pair : IsSSparse stdBasisVec 2 (stdBasisVec 0 + stdBasisVec 1) := by
  have hsupp : basisSupport stdBasisVec (stdBasisVec 0 + stdBasisVec 1) = ({0, 1} : Set ℕ) := by
    ext n; rw [mem_basisSupport_iff, inner_add_left]; rcases n with _ | _ | n <;> simp
  rw [isSSparse_iff, isBasisSparse_iff, l0Count_def, hsupp]; exact ⟨Set.toFinite _, by simp⟩

/-- Joint non-vacuity witness on `harmonicDiagCLM` verifying fixed-$\alpha$ and uniform
$\alpha \to 0^+$ source-condition bounds on $z_n = (n + 1)^{-2}$ and $e_0 + e_1$. -/
theorem nonvacuous_l1SvdOp_source_rates :
    let K := harmonicDiagCLM; let hS := isSingularSystem_harmonicDiagCLM
    ∃ (z x_sp : ℓ^2(ℕ, ℝ)), ¬ IsBasisSparse stdBasisVec z ∧ IsSSparse stdBasisVec 2 x_sp ∧
      ‖l1SvdOp hS (1 / 4) (K (K.adjoint z)) - K.adjoint z‖ ≤ 2 * Real.sqrt (1 / 4 : ℝ) * ‖z‖ ∧
      ‖l1SvdOp hS (1 / 4) (K (K.adjoint (K z))) - K.adjoint (K z)‖ ≤
        (4 : ℝ) * (1 / 4 : ℝ) * ‖z‖ ∧
      (∀ α > 0, ‖l1SvdOp hS α (K (K.adjoint z)) - K.adjoint z‖ ≤
        (4 : ℝ) ^ (-(1 / 6 : ℝ)) * α ^ (1 / 3 : ℝ) *
          Real.sqrt (∑' n : ℕ, |⟪z, stdBasisVec n⟫_ℝ| ^ (4 / 3 : ℝ))) ∧
      (∀ α > 0, ‖l1SvdOp hS α (K (K.adjoint (K z))) - K.adjoint (K z)‖ ≤
        Real.sqrt ((α / 2) * ∑' n : ℕ, |⟪z, stdBasisVec n⟫_ℝ|)) ∧
      (∀ α > 0, ‖l1SvdOp hS α (K x_sp) - x_sp‖ ≤
        (Real.sqrt (2 : ℕ) / (2 * (1 / 2 : ℝ) ^ 2)) * α) := by
  intro K hS; obtain ⟨_, hinj, _⟩ := isCompact_injective_infiniteRank_harmonicDiagCLM
  have hle1 (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by positivity)
  refine ⟨invSqSource, stdBasisVec 0 + stdBasisVec 1, not_isBasisSparse_invSqSource,
    isSSparse_two_pair, ?_, ?_, fun α hα ↦ norm_l1SvdOp_adjoint_sub_le_l43 hS hα
      summable_invSqSource_l43, fun α hα ↦ norm_l1SvdOp_gram_sub_le_l1 hS hα
      summable_invSqSource_l1, fun α hα ↦ ?_⟩
  · refine norm_l1SvdOp_adjoint_sub_le_of_sigma_le hS (by norm_num) (by norm_num) (fun n ↦ ?_) _
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; linarith [hle1 n]
  · refine norm_l1SvdOp_gram_sub_le_of_sigma_sq_le hS (by norm_num) (by norm_num) (fun n ↦ ?_) _
    have hsq : (1 / ((n : ℝ) + 1)) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (by positivity) (hle1 n) 2
    linarith
  · have hker : stdBasisVec 0 + stdBasisVec 1 ∈ (LinearMap.ker (K : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)))ᗮ :=
      by rw [LinearMap.ker_eq_bot.mpr hinj, Submodule.bot_orthogonal_eq_top]; trivial
    refine norm_l1SvdOp_sparse_sub_le hS hα hker isSSparse_two_pair (by norm_num) fun i hi ↦ ?_
    rw [mem_basisSupport_iff, inner_add_left] at hi
    rcases i with _ | _ | i <;> [norm_num; norm_num; (exfalso; simp at hi)]

/-- Joint non-vacuity witness on `harmonicDiagCLM`: `l1SvdOp` is a full-space nonlinear
regularization strategy, satisfies the active-mode norm bound, and achieves the $O(\delta^{1/4})$
adjoint-$\ell^{4/3}$, $O(\delta^{1/3})$ Gram-$\ell^1$, and $O(\delta^{1/2})$ sparse noisy rates
under $\|y^\delta - K x\| = \delta$. -/
theorem nonvacuous_l1SvdOp_regularization_and_rates :
    let K := harmonicDiagCLM; let hS := isSingularSystem_harmonicDiagCLM
    ∃ (z x_sp : ℓ^2(ℕ, ℝ)) (d1_a d2_a d1_g d2_g d1_s d2_s : ℝ),
      ¬ IsBasisSparse stdBasisVec z ∧ IsSSparse stdBasisVec 2 x_sp ∧
      IsNonlinearRegularizationStrategy K (l1SvdOp hS) ∧
      ‖l1SvdOp hS (1 / 2) ((2 : ℝ) • stdBasisVec 0)‖ ≤
        1 * ‖((2 : ℝ) • stdBasisVec 0 : ℓ^2(ℕ, ℝ))‖ ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → let yδ := K (K.adjoint z) + δ • stdBasisVec 0
        ‖yδ - K (K.adjoint z)‖ = δ ∧
          ‖l1SvdOp hS ((δ / 1) ^ (3 / 4 : ℝ)) yδ - K.adjoint z‖ ≤
            (d1_a + d2_a) * δ ^ (1 / 4 : ℝ)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → let yδ := K (K.adjoint (K z)) + δ • stdBasisVec 0
        ‖yδ - K (K.adjoint (K z))‖ = δ ∧
          ‖l1SvdOp hS ((δ / 1) ^ (2 / 3 : ℝ)) yδ - K.adjoint (K z)‖ ≤
            (d1_g + Real.sqrt d2_g) * δ ^ (1 / 3 : ℝ)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → let yδ := K x_sp + δ • stdBasisVec 0
        ‖yδ - K x_sp‖ = δ ∧ ‖l1SvdOp hS ((δ / 1) ^ (1 / 2 : ℝ)) yδ - x_sp‖ ≤
          (d1_s + d2_s) * δ ^ (1 / 2 : ℝ)) := by
  intro K hS; obtain ⟨_, hinj, _⟩ := isCompact_injective_infiniteRank_harmonicDiagCLM
  set z := invSqSource; set x_sp := stdBasisVec 0 + stdBasisVec 1
  set ya := K (K.adjoint z); set yg := K (K.adjoint (K z)); set ys := K x_sp
  set d2_a := (4 : ℝ) ^ (-(1 / 6 : ℝ)) *
    Real.sqrt (∑' n : ℕ, |⟪z, stdBasisVec n⟫_ℝ| ^ (4 / 3 : ℝ))
  set d1_a := 2 * (‖ya‖ + 1)
  set d2_g := ∑' n : ℕ, |⟪z, stdBasisVec n⟫_ℝ|; set d1_g := 2 * (‖yg‖ + 1)
  set d2_s := Real.sqrt (2 : ℕ) / (2 * (1 / 2 : ℝ) ^ 2); set d1_s := 2 * (‖ys‖ + 1)
  have hnoise (y : ℓ^2(ℕ, ℝ)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
      ‖(y + δ • stdBasisVec 0) - y‖ = δ ∧
        2 * max ‖y + δ • stdBasisVec 0‖ ‖y‖ ≤ 2 * (‖y‖ + 1) := by
    have htri : ‖y + δ • stdBasisVec 0‖ ≤ ‖y‖ + 1 := (norm_add_le _ _).trans (by
      rw [norm_smul, norm_stdBasisVec, mul_one, Real.norm_of_nonneg hδ.le]; linarith)
    exact ⟨by rw [add_sub_cancel_left, norm_smul, norm_stdBasisVec, mul_one,
      Real.norm_of_nonneg hδ.le], by linarith [max_le htri (le_add_of_nonneg_right zero_le_one)]⟩
  refine ⟨z, x_sp, d1_a, d2_a, d1_g, d2_g, d1_s, d2_s, not_isBasisSparse_invSqSource,
    isSSparse_two_pair, isNonlinearRegularizationStrategy_l1SvdOp_of_injective hS hinj,
    ?_, ?_, ?_, ?_⟩
  · refine norm_l1SvdOp_le_of_active_bound hS (by norm_num) (by norm_num) fun n hact ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num
    · have h0 : ⟪(2 : ℝ) • stdBasisVec 0, stdBasisVec n⟫_ℝ = 0 := by
        simp [real_inner_smul_left, hn]
      rw [h0, mul_zero, abs_zero] at hact; linarith
  · intro δ hδ hδ1; dsimp only; obtain ⟨hn, hd1⟩ := hnoise ya hδ hδ1
    exact ⟨hn, by simpa using (l1SvdOp_noisy_rate_adjoint_l43 hS summable_invSqSource_l43
      (d1 := d1_a) (d2 := d2_a) (δ := δ) (E := 1) (c := 1) (by dsimp [d2_a, z]; linarith)
      hδ zero_lt_one zero_lt_one hn.le hd1)⟩
  · intro δ hδ hδ1; dsimp only; obtain ⟨hn, hd1⟩ := hnoise yg hδ hδ1
    have hts_nn : 0 ≤ ∑' i : ℕ, |⟪invSqSource, stdBasisVec i⟫_ℝ| :=
      tsum_nonneg fun _ ↦ abs_nonneg _
    exact ⟨hn, by simpa using (l1SvdOp_noisy_rate_gram_l1 hS summable_invSqSource_l1
      (d1 := d1_g) (d2 := d2_g) (δ := δ) (E := 1) (c := 1) (by dsimp [d2_g, z]; linarith)
      hts_nn hδ zero_lt_one zero_lt_one hn.le hd1)⟩
  · intro δ hδ hδ1; dsimp only; obtain ⟨hn, hd1⟩ := hnoise ys hδ hδ1
    have hker : x_sp ∈ (LinearMap.ker (K : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)))ᗮ := by
      rw [LinearMap.ker_eq_bot.mpr hinj, Submodule.bot_orthogonal_eq_top]; trivial
    have hσ_supp : ∀ i ∈ basisSupport stdBasisVec x_sp, (1 / 2 : ℝ) ≤ 1 / ((i : ℝ) + 1) := by
      intro i hi; rw [mem_basisSupport_iff, inner_add_left] at hi
      rcases i with _ | _ | i <;> [norm_num; norm_num; (exfalso; simp at hi)]
    exact ⟨hn, by simpa using (l1SvdOp_noisy_rate_sparse hS hker isSSparse_two_pair
      (σ_min := 1 / 2) (d1 := d1_s) (d2 := d2_s) (δ := δ) (E := 1) (c := 1)
      (by norm_num) hσ_supp (by dsimp [d2_s]; linarith) hδ zero_lt_one zero_lt_one hn.le hd1)⟩

/-- Joint non-vacuity witness on `harmonicDiagCLM` with $\alpha = 1$ and $y^\delta = 4 e_0$:
`lHalfSvdOp` equals `globalLHalfSvdOp`, is nonzero, $1$-sparse, a stationary point, a strict local
minimizer, and the unique global minimizer, satisfies the norm bound, and is a regularization
strategy. -/
theorem nonvacuous_lHalfSvdOp_stationary_and_global :
    let K := harmonicDiagCLM; let hS := isSingularSystem_harmonicDiagCLM
    let yδ : ℓ^2(ℕ, ℝ) := (4 : ℝ) • stdBasisVec 0; let xStar := lHalfSvdOp hS 1 yδ
    xStar = globalLHalfSvdOp hS 1 yδ ∧ xStar ≠ 0 ∧ IsSSparse stdBasisVec 1 xStar ∧
      IsLHalfStationaryPoint K stdBasisVec 1 yδ xStar ∧
      (∃ ρ > 0, ∀ h : ℓ^2(ℕ, ℝ), ‖h‖ ≤ ρ → h ≠ 0 →
        sparsityObjectiveENNReal K stdBasisVec (1 / 2) 1 yδ xStar <
          sparsityObjectiveENNReal K stdBasisVec (1 / 2) 1 yδ (xStar + h)) ∧
      (∀ x : ℓ^2(ℕ, ℝ), IsSparsityMinimizer K stdBasisVec (1 / 2) 1 yδ x ↔ x = xStar) ∧
      ‖xStar‖ ≤ (4 / 3) * ‖yδ‖ ∧ IsNonlinearRegularizationStrategy K (lHalfSvdOp hS) := by
  intro K hS yδ xStar; obtain ⟨hK, hinj, _⟩ := isCompact_injective_infiniteRank_harmonicDiagCLM
  have hcut_lt4 : globalHalfCutoff 1 < 4 := by
    rw [globalHalfCutoff_def, Real.one_rpow, mul_one]
    have h64 : (64 : ℝ) ^ (1 / 3 : ℝ) = 4 := by
      rw [show (64 : ℝ) = 4 ^ 3 by norm_num, one_div]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by decide : (3 : ℕ) ≠ 0)
    linarith [h64.symm ▸ Real.rpow_lt_rpow (x := 54) (y := 64) (by norm_num) (by norm_num)
      (by norm_num)]
  have hno : ∀ i : ℕ, |((1 / ((i : ℝ) + 1)) ^ (1 / 3 : ℝ)) * ⟪yδ, stdBasisVec i⟫_ℝ| ∉
      Set.Ioc ((3 / 4) * (1 : ℝ) ^ (2 / 3 : ℝ)) (globalHalfCutoff 1) := by
    intro i hi; rcases eq_or_ne i 0 with rfl | hne
    · have hy0 : ⟪yδ, stdBasisVec 0⟫_ℝ = 4 := by simp [yδ, real_inner_smul_left]
      have hval : |((1 / (((0 : ℕ) : ℝ) + 1)) ^ (1 / 3 : ℝ)) * ⟪yδ, stdBasisVec 0⟫_ℝ| = 4 := by
        rw [hy0]; push_cast; rw [show (1 : ℝ) / (0 + 1) = 1 by norm_num, Real.one_rpow, one_mul,
          abs_of_pos (by norm_num)]
      linarith [hi.2, hval]
    · have hyn : ⟪yδ, stdBasisVec i⟫_ℝ = 0 := by simp [yδ, real_inner_smul_left, hne]
      rw [hyn, mul_zero, abs_zero, Real.one_rpow] at hi; linarith [hi.1]
  have hxStar_eq : xStar = halfThreshold 1 1 4 • stdBasisVec 0 := by
    rw [show xStar = lHalfSvdOp hS 1 yδ from rfl, lHalfSvdOp_def, tsum_eq_single 0]
    · have hy0 : ⟪yδ, stdBasisVec 0⟫_ℝ = 4 := by simp [yδ, real_inner_smul_left]
      rw [hy0]; push_cast; rw [show (1 : ℝ) / (0 + 1) = 1 by norm_num, Real.one_rpow, one_mul]
    · intro n hn; have hyn : ⟪yδ, stdBasisVec n⟫_ℝ = 0 := by simp [yδ, real_inner_smul_left, hn]
      rw [hyn, mul_zero, halfThreshold_zero, zero_smul]
  have hu0_ne : halfThreshold 1 1 4 ≠ 0 := by
    rw [halfThreshold_ne_zero_iff zero_lt_one zero_lt_one, Real.one_rpow]; norm_num
  have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun z : ℓ^2(ℕ, ℝ) ↦ ⟪z, stdBasisVec 0⟫_ℝ) (hxStar_eq.symm.trans h0)
    simp [real_inner_smul_left, hu0_ne] at h
  refine ⟨(globalLHalfSvdOp_eq_lHalfSvdOp_of_not_transition hS zero_lt_one yδ hno).symm, hxStar_ne,
    hxStar_eq ▸ isSSparse_one_smul_stdBasisVec hu0_ne 0,
    isLHalfStationaryPoint_lHalfSvdOp hS zero_lt_one yδ,
    strict_localMin_lHalfSvdOp_of_injective hS hK hinj zero_lt_one yδ,
    isSparsityMinimizer_eq_lHalfSvdOp_iff_of_not_transition hS hK hinj zero_lt_one hno,
    norm_lHalfSvdOp_le_of_active_bound hS zero_lt_one (by norm_num) fun n hact ↦ ?_,
    isNonlinearRegularizationStrategy_lHalfSvdOp_of_injective hS hinj⟩
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  · have hyn : ⟪yδ, stdBasisVec n⟫_ℝ = 0 := by simp [yδ, real_inner_smul_left, hn]
    rw [hyn, mul_zero, abs_zero, Real.one_rpow] at hact; linarith

/-! ### 3. Genuine-Carrier Counterexamples on `ℓ^2(ℕ, ℝ)` -/

private def kerZeroDiagSeq : ℓ^∞(ℕ, ℝ) := harmonicDiagSeq - lp.single ∞ 0 (1 : ℝ)

private lemma kerZeroDiagSeq_zero : kerZeroDiagSeq 0 = 0 := by
  simp [kerZeroDiagSeq, harmonicDiagSeq_apply]

private lemma kerZeroDiagSeq_succ (n : ℕ) : kerZeroDiagSeq (n + 1) = 1 / ((n : ℝ) + 2) := by
  simp [kerZeroDiagSeq, harmonicDiagSeq_apply]; ring_nf

private def kerZeroDiagCLM : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) := lp.diagonalCLM (p := 2) kerZeroDiagSeq

private lemma kerZeroDiagCLM_adjoint : kerZeroDiagCLM.adjoint = kerZeroDiagCLM :=
  ContinuousLinearMap.ext fun y ↦ ext_inner_left ℝ fun z ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1 with n
    simp only [kerZeroDiagCLM, lp.diagonalCLM_apply, RCLike.inner_apply, RCLike.conj_to_real]
    ring

private lemma isSingularSystem_kerZeroDiagCLM :
    kerZeroDiagCLM.IsSingularSystem (fun n : ℕ ↦ 1 / ((n : ℝ) + 2))
      (fun n ↦ stdBasisVec (n + 1)) (fun n ↦ stdBasisVec (n + 1)) := by
  have horth : Orthonormal ℝ (fun n : ℕ ↦ stdBasisVec (n + 1)) :=
    isSingularSystem_harmonicDiagCLM.orthonormal_right.comp _ Nat.succ_injective
  have hmap (n : ℕ) :
      kerZeroDiagCLM (stdBasisVec (n + 1)) = (1 / ((n : ℝ) + 2)) • stdBasisVec (n + 1) := by
    ext k; by_cases hk : k = n + 1
    · subst hk; simp [kerZeroDiagCLM, lp.diagonalCLM_apply, kerZeroDiagSeq_succ]
    · simp [kerZeroDiagCLM, lp.diagonalCLM_apply, hk]
  refine ⟨fun _ ↦ by positivity, horth, horth, fun n ↦ by simpa using hmap n,
    fun n ↦ by rw [kerZeroDiagCLM_adjoint]; simpa using hmap n, fun z ↦ ?_⟩
  have hfull : HasSum (fun m : ℕ ↦ (kerZeroDiagSeq m * z m) • stdBasisVec m)
      (kerZeroDiagCLM z) := by
    rw [HasSum, SummationFilter.unconditional_filter]
    refine (lp.tendsto_diagonalTruncation_apply (by simp : (2 : ℝ≥0∞) ≠ ∞)
      kerZeroDiagSeq z).congr fun s ↦ ?_
    rw [lp.diagonalTruncation_apply_eq_sum_single]; rfl
  have hshift := (hasSum_nat_add_iff' 1).mpr hfull
  rw [Finset.sum_range_one, kerZeroDiagSeq_zero, zero_mul, zero_smul, sub_zero] at hshift
  exact hshift.congr_fun fun n ↦ by simp [kerZeroDiagSeq_succ]

private lemma isCompact_kerZeroDiagCLM : IsCompactOperator kerZeroDiagCLM := by
  refine lp.isCompactOperator_diagonalCLM (p := 2) kerZeroDiagSeq ?_
  rw [Nat.cofinite_eq_atTop]; refine antitone_and_tendsto_harmonicSigma.2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m (hm : 1 ≤ m)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [kerZeroDiagSeq_succ, show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring,
    Real.norm_of_nonneg (by positivity)]

private lemma kerZeroDiagCLM_apply_stdBasisVec_zero : kerZeroDiagCLM (stdBasisVec 0) = 0 := by
  ext m; rcases m with _ | m <;> simp [kerZeroDiagCLM, lp.diagonalCLM_apply, kerZeroDiagSeq_zero]

private lemma ker_kerZeroDiagCLM_ne_bot :
    LinearMap.ker (kerZeroDiagCLM : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) ≠ ⊥ := fun hb ↦
  stdBasisVec_ne_zero 0 ((Submodule.eq_bot_iff _).mp hb (stdBasisVec 0)
    (LinearMap.mem_ker.mpr kerZeroDiagCLM_apply_stdBasisVec_zero))

/-- A nonzero finite-rank compact diagonal operator on $\ell^2(\mathbb{N}, \mathbb{R})$ admits
no $\mathbb{N}$-indexed singular system with strictly positive singular values. -/
theorem counterexample_lemma2_5_finite_rank :
    ∃ (K : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)),
      K ≠ 0 ∧ IsCompactOperator K ∧ (K : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)).HasFiniteRange ∧
      ¬ ∃ (σ : ℕ → ℝ) (v u : ℕ → ℓ^2(ℕ, ℝ)), K.IsSingularSystem σ v u := by
  let d : ℓ^∞(ℕ, ℝ) := lp.single ∞ 0 (1 : ℝ)
  let K : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) := lp.diagonalCLM (p := 2) d
  have hK0 : K (stdBasisVec 0) = stdBasisVec 0 := by
    ext n; by_cases hn : n = 0 <;> simp [K, d, lp.diagonalCLM_apply, hn]
  have hK_ne : K ≠ 0 := fun h0 ↦ stdBasisVec_ne_zero 0 (by simpa [h0] using hK0.symm)
  have hK_comp : IsCompactOperator K := by
    refine lp.isCompactOperator_diagonalCLM (p := 2) d ?_
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      simp [d, show n ≠ 0 by omega])
  have hK_fin : (K : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)).HasFiniteRange := by
    rw [LinearMap.hasFiniteRange_iff_range]
    refine ⟨{stdBasisVec 0}, le_antisymm ?_ ?_⟩
    · rintro y hy
      rw [Finset.coe_singleton, Submodule.mem_span_singleton] at hy
      obtain ⟨r, rfl⟩ := hy
      refine ⟨r • stdBasisVec 0, ?_⟩
      change K (r • stdBasisVec 0) = r • stdBasisVec 0
      rw [map_smul, hK0]
    · rintro _ ⟨x, rfl⟩
      have hKx : K x = (x 0) • stdBasisVec 0 := by
        ext n; by_cases hn : n = 0 <;> simp [K, d, lp.diagonalCLM_apply, hn]
      change K x ∈ Submodule.span ℝ (({stdBasisVec 0} : Finset ℓ^2(ℕ, ℝ)) : Set ℓ^2(ℕ, ℝ))
      rw [hKx, Finset.coe_singleton]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  exact ⟨K, hK_ne, hK_comp, hK_fin, fun ⟨σ, v, u, hS⟩ ↦
    not_hasFiniteRange_of_nat_isSingularSystem hS hK_fin⟩

/-- For an infinite-rank compact diagonal operator on $\ell^2(\mathbb{N}, \mathbb{R})$ with
nontrivial kernel, nonzero vectors in $\ker K$ and $\ker K^*$ have zero singular-basis
expansions and hence are not recovered by the right or left singular expansions. -/
theorem counterexample_lemma2_5_singular_expansions :
    ∃ (K : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) (σ : ℕ → ℝ) (v u : ℕ → ℓ^2(ℕ, ℝ))
      (x y : ℓ^2(ℕ, ℝ)),
      K.IsSingularSystem σ v u ∧ IsCompactOperator K ∧
      ¬ (K : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)).HasFiniteRange ∧
      x ∈ LinearMap.ker (K : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) ∧ x ≠ 0 ∧
      (∑' n : ℕ, ⟪x, v n⟫_ℝ • v n) = 0 ∧ (∑' n : ℕ, ⟪x, v n⟫_ℝ • v n) ≠ x ∧
      y ∈ LinearMap.ker (K.adjoint : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) ∧ y ≠ 0 ∧
      (∑' n : ℕ, ⟪y, u n⟫_ℝ • u n) = 0 ∧ (∑' n : ℕ, ⟪y, u n⟫_ℝ • u n) ≠ y := by
  have hS := isSingularSystem_kerZeroDiagCLM
  have hx_ne : stdBasisVec 0 ≠ 0 := stdBasisVec_ne_zero 0
  have htsum : (∑' n : ℕ, ⟪stdBasisVec 0, stdBasisVec (n + 1)⟫_ℝ • stdBasisVec (n + 1)) = 0 := by
    simp [tsum_zero]
  refine ⟨kerZeroDiagCLM, _, _, _, stdBasisVec 0, stdBasisVec 0, hS, isCompact_kerZeroDiagCLM,
    not_hasFiniteRange_of_nat_isSingularSystem hS,
    LinearMap.mem_ker.mpr kerZeroDiagCLM_apply_stdBasisVec_zero, hx_ne, htsum,
    htsum ▸ hx_ne.symm, ?_, hx_ne, htsum, htsum ▸ hx_ne.symm⟩
  rw [LinearMap.mem_ker]; change kerZeroDiagCLM.adjoint (stdBasisVec 0) = 0
  rw [kerZeroDiagCLM_adjoint, kerZeroDiagCLM_apply_stdBasisVec_zero]

/-- On `harmonicDiagCLM`, the spectral relation $\langle y, u_n \rangle = \sigma_n \langle x,
v_n \rangle$ fails when $K x \ne y$. -/
theorem counterexample_lemma2_6 :
    let K := harmonicDiagCLM; let σ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    ∃ (x y : ℓ^2(ℕ, ℝ)) (n : ℕ),
      K.IsSingularSystem σ stdBasisVec stdBasisVec ∧ IsCompactOperator K ∧
      ¬ (K : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)).HasFiniteRange ∧
      K x ≠ y ∧ ⟪y, stdBasisVec n⟫_ℝ ≠ σ n * ⟪x, stdBasisVec n⟫_ℝ := by
  intro K σ; obtain ⟨hK, _, hinf⟩ := isCompact_injective_infiniteRank_harmonicDiagCLM
  refine ⟨0, stdBasisVec 0, 0, isSingularSystem_harmonicDiagCLM, hK, hinf, ?_, ?_⟩
  · rw [map_zero]; exact (stdBasisVec_ne_zero 0).symm
  · simp

/-- On `harmonicDiagCLM`, a filter $q(\alpha, \sigma)$ satisfying $|q(\alpha, \sigma_n)| \le 1$,
$|q(\alpha, \sigma_n)| \le c(\alpha) \sigma_n$, and $q(\alpha, \sigma_n) \to 1$ only on the
strict range $0 < \sigma_n < \|K\|$ can vanish at $\sigma_0 = \|K\|$, yielding bounded linear
operators with $\|R_\alpha\| \le c(\alpha)$ that annihilate $K e_0$ and fail to form a linear
regularization strategy. -/
theorem counterexample_theorem3_1 :
    let K := harmonicDiagCLM; let σ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let q : ℝ → ℝ → ℝ := fun α t ↦ if t < 1 then (if α ≤ t then 1 else 0) else 0
    let c : ℝ → ℝ := fun α ↦ α⁻¹
    ∃ R : ℝ → ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ),
      IsCompactOperator K ∧ ¬ (K : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)).HasFiniteRange ∧
      ‖K‖ = 1 ∧ σ 0 = ‖K‖ ∧
      (∀ α > 0, ∀ n : ℕ, 0 < σ n → σ n < ‖K‖ →
        |q α (σ n)| ≤ 1 ∧ |q α (σ n)| ≤ c α * σ n) ∧
      (∀ n : ℕ, 0 < σ n → σ n < ‖K‖ →
        Filter.Tendsto (fun α ↦ q α (σ n)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) ∧
      (∀ α > 0, ‖R α‖ ≤ c α ∧
        ∀ y, R α y = ∑' n : ℕ, (q α (σ n) / σ n * ⟪y, stdBasisVec n⟫_ℝ) • stdBasisVec n) ∧
      ¬ IsLinearRegularizationStrategy K R ∧ (∀ α > 0, R α (K (stdBasisVec 0)) = 0) := by
  intro K σ q c
  have hS := isSingularSystem_harmonicDiagCLM
  obtain ⟨hK, _, hinf⟩ := isCompact_injective_infiniteRank_harmonicDiagCLM
  have hnorm_le : ‖K‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound K zero_le_one fun x ↦ by
    rw [one_mul]
    have hsum_x : Summable (fun n : ℕ ↦ (⟪stdBasisVec n, x⟫_ℝ) ^ 2) := by
      simpa [real_inner_comm] using summable_inner_sq_real hS.orthonormal_right x
    have hle_sq : ‖K x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← (hS.hasSum_norm_sq_apply x).tsum_eq]
      calc (∑' n : ℕ, (σ n) ^ 2 * ‖⟪stdBasisVec n, x⟫_ℝ‖ ^ 2)
          ≤ ∑' n : ℕ, (⟪stdBasisVec n, x⟫_ℝ) ^ 2 := by
            refine (hS.hasSum_norm_sq_apply x).summable.tsum_le_tsum (fun n ↦ ?_) hsum_x
            rw [Real.norm_eq_abs, sq_abs]
            have h1 : σ n ≤ 1 := div_le_one_of_le₀
              (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by positivity)
            exact mul_le_of_le_one_left (sq_nonneg _)
              (by simpa using pow_le_pow_left₀ (by positivity) h1 2)
        _ ≤ ‖x‖ ^ 2 := by simpa [real_inner_comm] using tsum_inner_left_sq_le hS.adjoint x
    rw [← abs_of_nonneg (norm_nonneg (K x)), ← abs_of_nonneg (norm_nonneg x), ← sq_le_sq]
    exact hle_sq
  have hK0 : K (stdBasisVec 0) = stdBasisVec 0 := by simpa using hS.map_right 0
  have hnorm : ‖K‖ = 1 :=
    le_antisymm hnorm_le (by simpa [hK0] using K.le_opNorm (stdBasisVec 0))
  have hσ0 : σ 0 = ‖K‖ := by rw [hnorm]; dsimp [σ]; norm_num
  have hc₀ : ∀ α > 0, 0 ≤ c α := fun α hα ↦ inv_nonneg.mpr hα.le
  have hq_bdd : ∀ α t : ℝ, |q α t| ≤ 1 := fun α t ↦ by dsimp [q]; split_ifs <;> norm_num
  have hq_stab : ∀ α > 0, ∀ n : ℕ, |q α (σ n)| ≤ c α * σ n := fun α hα n ↦ by
    dsimp [q, c]; split_ifs with hlt hle
    · rw [abs_one, ← div_eq_inv_mul, one_le_div hα]; exact hle
    · rw [abs_zero]; positivity
    · rw [abs_zero]; positivity
  let R : ℝ → ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) := fun α ↦
    if hα : 0 < α then hS.spectralFilterOp (q α) (c α) (hc₀ α hα) (hq_stab α hα) else 0
  have hR0 : ∀ α > 0, R α (K (stdBasisVec 0)) = 0 := fun α hα ↦ by
    simp only [R, hα, dite_true]
    have hhs := hS.hasSum_spectralFilterOp_apply_self
      (q α) (c α) (hc₀ α hα) (hq_stab α hα) (stdBasisVec 0)
    refine hhs.unique
      ((hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℓ^2(ℕ, ℝ))) 0).congr_fun fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp [q]
    · simp [hn.symm]
  have hseq : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ antitone_and_tendsto_harmonicSigma.2
      (Filter.Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (by positivity))
  refine ⟨R, hK, hinf, hnorm, hσ0, fun α hα n _ _ ↦ ⟨hq_bdd α (σ n), hq_stab α hα n⟩,
    fun n hσ_pos hσ_lt ↦ ?_, fun α hα ↦ ?_, fun hreg ↦ ?_, hR0⟩
  · rw [hnorm] at hσ_lt; refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hσ_pos)]
      with α (hα0 : 0 < α) (hασ : α < σ n)
    dsimp [q]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hσ_lt h, ite_eq_left_iff.mpr fun h ↦ absurd hασ.le h]
  · simp only [R, hα, dite_true]
    refine ⟨hS.norm_spectralFilterOp_le (q α) (c α) (hc₀ α hα) (hq_stab α hα), fun y ↦ ?_⟩
    rw [hS.spectralFilterOp_apply]
    exact tsum_congr fun n ↦ by rw [RCLike.ofReal_real_eq_id, id_eq, real_inner_comm]
  · refine stdBasisVec_ne_zero 0 (tendsto_nhds_unique
      (((isLinearRegularizationStrategy_iff K R).mp hreg (stdBasisVec 0)).comp hseq)
      (tendsto_const_nhds.congr fun k ↦ by dsimp; rw [hR0 _ (by positivity)]))

/-- On an infinite-rank compact diagonal operator with nontrivial kernel, a nonzero element in
$\ker K$ is a global minimizer of the $\ell^1$ objective for $y^\delta = 0$ yet differs from
`l1SvdOp` at $0$. -/
theorem counterexample_theorem3_3_necessity :
    ∃ (K : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) (σ : ℕ → ℝ) (v u : ℕ → ℓ^2(ℕ, ℝ))
      (hS : K.IsSingularSystem σ v u) (xStar : ℓ^2(ℕ, ℝ)),
      IsCompactOperator K ∧ ¬ (K : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)).HasFiniteRange ∧
      LinearMap.ker (K : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) ≠ ⊥ ∧ xStar ≠ 0 ∧
      IsSparsityMinimizer K v 1 1 0 xStar ∧ xStar ≠ l1SvdOp hS 1 0 := by
  have hS := isSingularSystem_kerZeroDiagCLM
  have hx_ne : stdBasisVec 0 ≠ 0 := stdBasisVec_ne_zero 0
  refine ⟨kerZeroDiagCLM, _, _, _, hS, stdBasisVec 0, isCompact_kerZeroDiagCLM,
    not_hasFiniteRange_of_nat_isSingularSystem hS, ker_kerZeroDiagCLM_ne_bot, hx_ne, ?_, ?_⟩
  · rw [isSparsityMinimizer_iff]; intro x
    have hobj0 : sparsityObjectiveENNReal kerZeroDiagCLM (fun n ↦ stdBasisVec (n + 1)) 1 1 0
        (stdBasisVec 0) = 0 := by
      rw [sparsityObjectiveENNReal_def, kerZeroDiagCLM_apply_stdBasisVec_zero, sub_zero,
        norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, zero_add,
        sparsityPenaltyENNReal_def]
      simp
    rw [hobj0]; exact zero_le
  · rw [l1SvdOp_zero_right hS zero_le_one]; exact hx_ne

/-- On `harmonicDiagCLM`, for every $\alpha > 0$, no $y^\delta$-independent constant $C$ satisfies
$\|\mathcal{R}_\alpha y^\delta\| \le C \|y^\delta\|$ on $\ell^2(\mathbb{N}, \mathbb{R})$ for
`l1SvdOp`. -/
theorem not_exists_uniform_linear_bound_l1SvdOp {α : ℝ} (hα : 0 < α) :
    ¬ ∃ C : ℝ, ∀ yδ : ℓ^2(ℕ, ℝ),
      ‖l1SvdOp isSingularSystem_harmonicDiagCLM α yδ‖ ≤ C * ‖yδ‖ := by
  rintro ⟨C, hC⟩; set n : ℕ := Nat.ceil (2 * max C 0) + 1; set c : ℝ := ((n : ℝ) + 1) * α
  have hc : 0 < c := by positivity
  set yδ : ℓ^2(ℕ, ℝ) := c • stdBasisVec n
  have hy_norm : ‖yδ‖ = c := by rw [norm_smul, norm_stdBasisVec, mul_one, Real.norm_of_nonneg hc.le]
  have hcoord : ⟪l1SvdOp isSingularSystem_harmonicDiagCLM α yδ, stdBasisVec n⟫_ℝ =
      (((n : ℝ) + 1) / 2) * c := by
    rw [inner_l1SvdOp_right isSingularSystem_harmonicDiagCLM hα yδ n]
    have hyn : ⟪yδ, stdBasisVec n⟫_ℝ = c := by simp [yδ, real_inner_smul_left]
    rw [hyn, show (1 / ((n : ℝ) + 1)) * c = α by dsimp [c]; field_simp,
      show softThresholdOp α α = α / 2 by rw [softThresholdOp_of_ge hα.le (by linarith)]; ring]
    dsimp [c]; field_simp
  have hcs : |⟪l1SvdOp isSingularSystem_harmonicDiagCLM α yδ, stdBasisVec n⟫_ℝ| ≤
      ‖l1SvdOp isSingularSystem_harmonicDiagCLM α yδ‖ := by
    simpa [norm_stdBasisVec] using
      abs_real_inner_le_norm (l1SvdOp isSingularSystem_harmonicDiagCLM α yδ) (stdBasisVec n)
  have hmul_le : (((n : ℝ) + 1) / 2) * c ≤ C * c := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ (((n : ℝ) + 1) / 2) * c), ← hcoord]
    exact hcs.trans (hy_norm ▸ hC yδ)
  have hle_C : ((n : ℝ) + 1) / 2 ≤ C := le_of_mul_le_mul_right hmul_le hc
  have hn_cast : (n : ℝ) = (Nat.ceil (2 * max C 0) : ℝ) + 1 := by dsimp [n]; push_cast; ring
  linarith [Nat.le_ceil (2 * max C 0), le_max_left C 0]

/-- On `harmonicDiagCLM`, for every $\alpha > 0$, no $y^\delta$-independent constant $C$ satisfies
$\|\mathcal{R}_\alpha y^\delta\| \le C \|y^\delta\|$ on $\ell^2(\mathbb{N}, \mathbb{R})$ for
`lHalfSvdOp`. -/
theorem not_exists_uniform_linear_bound_lHalfSvdOp {α : ℝ} (hα : 0 < α) :
    ¬ ∃ C : ℝ, ∀ yδ : ℓ^2(ℕ, ℝ),
      ‖lHalfSvdOp isSingularSystem_harmonicDiagCLM α yδ‖ ≤ C * ‖yδ‖ := by
  rintro ⟨C, hC⟩; set n : ℕ := Nat.ceil (4 * max C 0) + 1; set σn : ℝ := 1 / ((n : ℝ) + 1)
  have hσn : 0 < σn := by dsimp [σn]; positivity
  set s : ℝ := σn ^ (1 / 3 : ℝ); have hs : 0 < s := Real.rpow_pos_of_pos hσn _
  have hs3 : s ^ 3 = σn := by
    dsimp [s]; rw [one_div]; exact Real.rpow_inv_natCast_pow hσn.le (by decide : (3 : ℕ) ≠ 0)
  have hs4 : s ^ 4 = σn ^ (4 / 3 : ℝ) := by
    dsimp [s]; rw [← Real.rpow_mul_natCast hσn.le (1 / 3) 4]; norm_num
  set a23 : ℝ := α ^ (2 / 3 : ℝ); have ha23 : 0 < a23 := Real.rpow_pos_of_pos hα _
  set c : ℝ := a23 / s; have hc : 0 < c := div_pos ha23 hs; set yδ : ℓ^2(ℕ, ℝ) := c • stdBasisVec n
  have hy_norm : ‖yδ‖ = c := by rw [norm_smul, norm_stdBasisVec, mul_one, Real.norm_of_nonneg hc.le]
  have hcoord : ⟪lHalfSvdOp isSingularSystem_harmonicDiagCLM α yδ, stdBasisVec n⟫_ℝ =
      halfThreshold α σn a23 := by
    rw [inner_lHalfSvdOp_right isSingularSystem_harmonicDiagCLM hα yδ n]
    have hyn : ⟪yδ, stdBasisVec n⟫_ℝ = c := by simp [yδ, real_inner_smul_left]
    change halfThreshold α σn (s * ⟪yδ, stdBasisVec n⟫_ℝ) = halfThreshold α σn a23
    rw [hyn, show s * c = a23 by dsimp [c]; field_simp]
  have hgt_abs : a23 / (4 * σn ^ (4 / 3 : ℝ)) < |halfThreshold α σn a23| :=
    abs_halfThreshold_gt hα hσn (by rw [abs_of_pos ha23]; linarith)
  have hcs : |halfThreshold α σn a23| ≤ ‖lHalfSvdOp isSingularSystem_harmonicDiagCLM α yδ‖ := by
    rw [← hcoord]; simpa [norm_stdBasisVec] using
      abs_real_inner_le_norm (lHalfSvdOp isSingularSystem_harmonicDiagCLM α yδ) (stdBasisVec n)
  have hrew : a23 / (4 * σn ^ (4 / 3 : ℝ)) = (((n : ℝ) + 1) / 4) * c := by
    rw [← hs4]; dsimp [c]
    calc a23 / (4 * s ^ 4) = (1 / (4 * s ^ 3)) * (a23 / s) := by field_simp
      _ = (((n : ℝ) + 1) / 4) * (a23 / s) := by rw [hs3]; dsimp [σn]; field_simp
  have hlt_C : ((n : ℝ) + 1) / 4 < C :=
    lt_of_mul_lt_mul_right ((hrew ▸ hgt_abs).trans_le (hcs.trans (hy_norm ▸ hC yδ))) hc.le
  have hn_cast : (n : ℝ) = (Nat.ceil (4 * max C 0) : ℝ) + 1 := by dsimp [n]; push_cast; ring
  linarith [Nat.le_ceil (4 * max C 0), le_max_left C 0]

/-- On an infinite-rank compact diagonal operator $K$ on $\ell^2(\mathbb{N}, \mathbb{R})$ with
$\ker K \ne \perp$, both `l1SvdOp` and `lHalfSvdOp` converge on $(\ker K)^\perp$ yet fail to
converge to $x = e_0 \in \ker K \setminus \{0\}$. -/
theorem not_tendsto_self_of_ker_ne_bot :
    ∃ (K : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) (σ : ℕ → ℝ) (v u : ℕ → ℓ^2(ℕ, ℝ))
      (hS : K.IsSingularSystem σ v u) (x : ℓ^2(ℕ, ℝ)),
      IsCompactOperator K ∧ ¬ (K : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)).HasFiniteRange ∧
      LinearMap.ker (K : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) ≠ ⊥ ∧ x ≠ 0 ∧
      (LinearMap.ker (K : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)))ᗮ.starProjection x = 0 ∧
      IsNonlinearRegularizationOnKerOrth K (l1SvdOp hS) ∧
      IsNonlinearRegularizationOnKerOrth K (lHalfSvdOp hS) ∧
      ¬ Filter.Tendsto (fun α ↦ l1SvdOp hS α (K x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) ∧
      ¬ Filter.Tendsto (fun α ↦ lHalfSvdOp hS α (K x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
  have hS := isSingularSystem_kerZeroDiagCLM
  set x : ℓ^2(ℕ, ℝ) := stdBasisVec 0
  have hx_ne : x ≠ 0 := stdBasisVec_ne_zero 0
  have hKx : kerZeroDiagCLM x = 0 := kerZeroDiagCLM_apply_stdBasisVec_zero
  have hproj0 : ((LinearMap.ker (kerZeroDiagCLM : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)))ᗮ.starProjection x :
      ℓ^2(ℕ, ℝ)) = 0 := (singularSystem_expansions_real hS x 0).1.unique
    ((hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℓ^2(ℕ, ℝ))) 0).congr_fun fun n ↦ by simp [x])
  have hseq : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ antitone_and_tendsto_harmonicSigma.2
      (Filter.Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (by positivity))
  exact ⟨kerZeroDiagCLM, _, _, _, hS, x, isCompact_kerZeroDiagCLM,
    not_hasFiniteRange_of_nat_isSingularSystem hS, ker_kerZeroDiagCLM_ne_bot, hx_ne, hproj0,
    isNonlinearRegularizationOnKerOrth_l1SvdOp hS,
    isNonlinearRegularizationOnKerOrth_lHalfSvdOp hS,
    fun ht ↦ hx_ne (tendsto_nhds_unique (ht.comp hseq) (tendsto_const_nhds.congr fun k ↦ by
      dsimp; rw [hKx, l1SvdOp_zero_right hS (by positivity)])),
    fun ht ↦ hx_ne (tendsto_nhds_unique (ht.comp hseq) (tendsto_const_nhds.congr fun _ ↦ by
      dsimp; rw [hKx, lHalfSvdOp_def]; simp))⟩

/-- For any singular system $(\sigma_i, v_i, u_i)$ and index $i_0$, the uniform hypotheses
$\exists c_1, \forall \alpha > 0, \sigma_{i_0} / \sqrt{\alpha} \le c_1$ and
$\exists c_2, \forall \alpha > 0, \sigma_{i_0}^2 / \alpha \le c_2$ are unsatisfiable. -/
theorem not_exists_uniform_c1_c2_theorem3_8 {X Y ι : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {K : X →L[ℝ] Y} {σ : ι → ℝ} {v : ι → X} {u : ι → Y}
    (hS : K.IsSingularSystem σ v u) (i₀ : ι) :
    (¬ ∃ c1 : ℝ, ∀ α > 0, σ i₀ / Real.sqrt α ≤ c1) ∧
      (¬ ∃ c2 : ℝ, ∀ α > 0, (σ i₀) ^ 2 / α ≤ c2) := by
  have hσ : 0 < σ i₀ := hS.pos i₀; refine ⟨fun ⟨c1, hc1⟩ ↦ ?_, fun ⟨c2, hc2⟩ ↦ ?_⟩
  · set M : ℝ := max c1 0 + 1; have hM : 0 < M := by positivity
    have hle := hc1 ((σ i₀ / M) ^ 2) (by positivity)
    rw [Real.sqrt_sq (by positivity : 0 ≤ σ i₀ / M), show σ i₀ / (σ i₀ / M) = M by field_simp]
      at hle; linarith [le_max_left c1 0]
  · set M : ℝ := max c2 0 + 1; have hM : 0 < M := by positivity
    have hle := hc2 ((σ i₀) ^ 2 / M) (by positivity)
    rw [show (σ i₀) ^ 2 / ((σ i₀) ^ 2 / M) = M by field_simp] at hle; linarith [le_max_left c2 0]

private lemma rpow_neg_anti {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 ≤ p) :
    b ^ (-p) ≤ a ^ (-p) := by
  rw [Real.rpow_neg ha.le, Real.rpow_neg (ha.trans_le hab).le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hab hp)

private lemma norm_sq_l1SvdOp_slowDecay_ge {x : ℓ^2(ℕ, ℝ)} {q : ℝ} (hq : 0 < q)
    (hx_coord : ∀ n : ℕ, ⟪x, stdBasisVec n⟫_ℝ = ((n : ℝ) + 1) ^ (-q)) {N : ℕ} (hN : 1 ≤ N) :
    let α : ℝ := 2 * ((N : ℝ) + 1) ^ (-(q + 1 / 5))
    0 < α ∧ (2 : ℝ) ^ (-(2 * q)) * (N : ℝ) ^ (1 - 2 * q) ≤
      ‖l1SvdOp isSingularSystem_slowDecayDiagCLM α (slowDecayDiagCLM x) - x‖ ^ 2 := by
  intro α; have hα : 0 < α := mul_pos two_pos (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨hα, ?_⟩; have hS := isSingularSystem_slowDecayDiagCLM
  obtain ⟨_, hinj, _⟩ := isCompact_injective_infiniteRank_slowDecayDiagCLM
  have hx_orth : x ∈ (LinearMap.ker (slowDecayDiagCLM : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)))ᗮ := by
    rw [LinearMap.ker_eq_bot.mpr hinj, Submodule.bot_orthogonal_eq_top]; trivial
  have hbias := norm_sq_l1SvdOp_apply_sub_starProjection hS hα x
  rw [Submodule.starProjection_eq_self_iff.mpr hx_orth] at hbias
  set f : ℕ → ℝ := fun n ↦ min (α ^ 2 / (4 * (slowDecaySigma n) ^ 4)) ((⟪x, stdBasisVec n⟫_ℝ) ^ 2)
  have hf_sum : Summable f := Summable.of_nonneg_of_le
    (fun _ ↦ le_min (by positivity) (sq_nonneg _)) (fun _ ↦ min_le_right _ _)
    (summable_inner_sq_real hS.orthonormal_right x)
  let block : Finset ℕ := (Finset.range N).map ⟨fun k ↦ N + k, add_right_injective N⟩
  have hterm_ge : ∀ n ∈ block, (2 * (N : ℝ)) ^ (-(2 * q)) ≤ f n := by
    intro n hn; obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hn
    have hk_lt : k < N := Finset.mem_range.mp hk; set t : ℝ := ((N + k : ℕ) : ℝ) + 1
    have ht : 0 < t := by dsimp [t]; positivity
    have hNn : (N : ℝ) + 1 ≤ t := by dsimp [t]; exact_mod_cast (by omega : N + 1 ≤ N + k + 1)
    have hn2N : t ≤ 2 * (N : ℝ) := by dsimp [t]; exact_mod_cast (by omega : N + k + 1 ≤ 2 * N)
    have hx_n : (⟪x, stdBasisVec (N + k)⟫_ℝ) ^ 2 = t ^ (-(2 * q)) := by
      rw [hx_coord, ← Real.rpow_mul_natCast ht.le (-q) 2,
        show (-q) * (2 : ℕ) = -(2 * q) by push_cast; ring]
    have hα_ge : t ^ (-(2 * q)) ≤ α ^ 2 / (4 * (slowDecaySigma (N + k)) ^ 4) := by
      have hα2 : α ^ 2 = 4 * ((N : ℝ) + 1) ^ (-(2 * q + 2 / 5)) := by
        dsimp [α]; rw [mul_pow, ← Real.rpow_mul_natCast (by positivity) _ 2,
          show -(q + 1 / 5) * (2 : ℕ) = -(2 * q + 2 / 5) by push_cast; ring]; norm_num
      have hσ4 : (slowDecaySigma (N + k)) ^ 4 = t ^ (-(2 / 5 : ℝ)) := by
        rw [slowDecaySigma_def, ← Real.rpow_mul_natCast ht.le _ 4]; norm_num
      rw [hα2, hσ4, show 4 * ((N : ℝ) + 1) ^ (-(2 * q + 2 / 5)) / (4 * t ^ (-(2 / 5 : ℝ))) =
        ((N : ℝ) + 1) ^ (-(2 * q + 2 / 5)) / t ^ (-(2 / 5 : ℝ)) by field_simp,
        show t ^ (-(2 * q)) = t ^ (-(2 * q + 2 / 5)) / t ^ (-(2 / 5 : ℝ)) by
          rw [← Real.rpow_sub ht]; ring_nf]
      exact div_le_div_of_nonneg_right (rpow_neg_anti (by positivity) hNn (by linarith))
        (Real.rpow_nonneg ht.le _)
    have hf_eq : f (N + k) = t ^ (-(2 * q)) := by dsimp [f]; rw [hx_n, min_eq_right hα_ge]
    exact hf_eq ▸ rpow_neg_anti ht hn2N (by linarith)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  calc (2 : ℝ) ^ (-(2 * q)) * (N : ℝ) ^ (1 - 2 * q) = (N : ℝ) * (2 * (N : ℝ)) ^ (-(2 * q)) := by
        rw [Real.mul_rpow two_pos.le hN_pos.le,
          show (N : ℝ) ^ (1 - 2 * q) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 * q)) by
            rw [← Real.rpow_add hN_pos]; ring_nf, Real.rpow_one]; ring
    _ = ∑ _n ∈ block, (2 * (N : ℝ)) ^ (-(2 * q)) := by simp [block]
    _ ≤ ∑ n ∈ block, f n := Finset.sum_le_sum hterm_ge
    _ ≤ ∑' n, f n := hf_sum.sum_le_tsum block fun _ _ ↦ le_min (by positivity) (sq_nonneg _)
    _ = ‖l1SvdOp hS α (slowDecayDiagCLM x) - x‖ ^ 2 := hbias.symm

private lemma not_le_mul_rpow_of_slowDecay {q b B : ℝ} (hq : 0 < q) (hb : 0 < b)
    (hexp : 2 * q - 1 < (q + 1 / 5) * b) (hB : 0 ≤ B)
    (hbound : ∀ N : ℕ, 1 ≤ N → let α := 2 * ((N : ℝ) + 1) ^ (-(q + 1 / 5))
      α < 1 → (2 : ℝ) ^ (-(2 * q)) * (N : ℝ) ^ (1 - 2 * q) ≤ B * α ^ b) : False := by
  set r : ℝ := q + 1 / 5; have hr : 0 < r := by dsimp [r]; linarith
  set c0 : ℝ := (2 : ℝ) ^ (-(2 * q)); have hc0 : 0 < c0 := Real.rpow_pos_of_pos two_pos _
  have ht_α : Filter.Tendsto (fun N : ℕ ↦ 2 * ((N : ℝ) + 1) ^ (-r)) Filter.atTop (nhds 0) := by
    have ht1 : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using ((tendsto_rpow_neg_atTop hr).comp ht1).const_mul 2
  have ht_grow : Filter.Tendsto (fun N : ℕ ↦ c0 * (N : ℝ) ^ (r * b - (2 * q - 1)))
      Filter.atTop Filter.atTop := ((tendsto_rpow_atTop (by dsimp [r] at hexp ⊢; linarith)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop hc0
  obtain ⟨N, hN1, hα_lt1, hgt⟩ := ((Filter.eventually_ge_atTop 1).and
    ((ht_α.eventually (gt_mem_nhds zero_lt_one)).and
      (ht_grow.eventually_gt_atTop (B * (2 : ℝ) ^ b)))).exists
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hα_le : (2 * ((N : ℝ) + 1) ^ (-r)) ^ b ≤ (2 : ℝ) ^ b * (N : ℝ) ^ (-(r * b)) := by
    have h1 := rpow_neg_anti (b := (N : ℝ) + 1) hN_pos (by linarith) hr.le
    calc (2 * ((N : ℝ) + 1) ^ (-r)) ^ b ≤ (2 * (N : ℝ) ^ (-r)) ^ b :=
            Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left h1 two_pos.le) hb.le
      _ = (2 : ℝ) ^ b * (N : ℝ) ^ (-(r * b)) := by
            rw [Real.mul_rpow two_pos.le (Real.rpow_nonneg hN_pos.le _),
              ← Real.rpow_mul hN_pos.le, neg_mul]
  have hcomb : c0 * (N : ℝ) ^ (1 - 2 * q) ≤ (B * (2 : ℝ) ^ b) * (N : ℝ) ^ (-(r * b)) :=
    (hbound N hN1 hα_lt1).trans ((mul_le_mul_of_nonneg_left hα_le hB).trans_eq (by ring))
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hN_pos.le (r * b))
  have hl : c0 * (N : ℝ) ^ (1 - 2 * q) * (N : ℝ) ^ (r * b) =
      c0 * (N : ℝ) ^ (r * b - (2 * q - 1)) := by rw [mul_assoc, ← Real.rpow_add hN_pos]; ring_nf
  have hr_eq : B * (2 : ℝ) ^ b * (N : ℝ) ^ (-(r * b)) * (N : ℝ) ^ (r * b) = B * (2 : ℝ) ^ b := by
    rw [mul_assoc, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  linarith [hmul, hl, hr_eq, hgt]

private lemma inner_adjoint_slowDecaySource (n : ℕ) :
    ⟪slowDecayDiagCLM.adjoint slowDecaySource, stdBasisVec n⟫_ℝ =
      ((n : ℝ) + 1) ^ (-(7 / 10 : ℝ)) := by
  rw [ContinuousLinearMap.adjoint_inner_left, isSingularSystem_slowDecayDiagCLM.map_right n,
    RCLike.ofReal_real_eq_id, id_eq, inner_smul_right, inner_stdBasisVec_right,
    slowDecaySource_apply, slowDecaySigma_def, ← Real.rpow_add (by positivity)]; norm_num
private lemma inner_gram_slowDecaySource (n : ℕ) :
    ⟪slowDecayDiagCLM.adjoint (slowDecayDiagCLM slowDecaySource), stdBasisVec n⟫_ℝ =
      ((n : ℝ) + 1) ^ (-(4 / 5 : ℝ)) := by
  have ht : 0 < (n : ℝ) + 1 := by positivity
  rw [ContinuousLinearMap.adjoint_inner_left, isSingularSystem_slowDecayDiagCLM.map_right n,
    RCLike.ofReal_real_eq_id, id_eq, inner_smul_right, inner_stdBasisVec_right,
    slowDecayDiagCLM_apply, slowDecaySource_apply, slowDecaySigma_def, ← mul_assoc,
    ← Real.rpow_add ht, ← Real.rpow_add ht]; norm_num

/-- On `slowDecayDiagCLM` with $z = \mathrm{slowDecaySource} \in \ell^2(\mathbb{N}, \mathbb{R})$,
neither the $O(\sqrt{\alpha})$ rate for $x = K^* z$ nor the $O(\alpha)$ rate for $x = K^* K z$
holds uniformly as $\alpha \to 0^+$. -/
theorem counterexample_theorem3_8_l2_source_rates :
    let K := slowDecayDiagCLM; let hS := isSingularSystem_slowDecayDiagCLM; let z := slowDecaySource
    IsCompactOperator K ∧ Function.Injective K ∧ ¬ (K : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)).HasFiniteRange ∧
      z ≠ 0 ∧ (¬ ∃ C : ℝ, ∀ α > 0, ‖l1SvdOp hS α (K (K.adjoint z)) - K.adjoint z‖ ≤
        C * Real.sqrt α * ‖z‖) ∧
      (¬ ∃ C : ℝ, ∀ α > 0, ‖l1SvdOp hS α (K (K.adjoint (K z))) - K.adjoint (K z)‖ ≤
        C * α * ‖z‖) := by
  intro K hS z; obtain ⟨hK, hinj, hinf⟩ := isCompact_injective_infiniteRank_slowDecayDiagCLM
  refine ⟨hK, hinj, hinf, slowDecaySource_ne_zero, fun ⟨C, hC⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · refine not_le_mul_rpow_of_slowDecay (q := 7 / 10) (b := 1) (B := C ^ 2 * ‖z‖ ^ 2)
      (by norm_num) zero_lt_one (by norm_num) (by positivity) fun N hN _ ↦ ?_
    obtain ⟨hα, hge⟩ := norm_sq_l1SvdOp_slowDecay_ge (by norm_num : (0 : ℝ) < 7 / 10)
      inner_adjoint_slowDecaySource hN
    refine hge.trans ((pow_le_pow_left₀ (norm_nonneg _) (hC _ hα) 2).trans_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt hα.le, Real.rpow_one]; ring
  · refine not_le_mul_rpow_of_slowDecay (q := 4 / 5) (b := 2) (B := C ^ 2 * ‖z‖ ^ 2)
      (by norm_num) two_pos (by norm_num) (by positivity) fun N hN _ ↦ ?_
    obtain ⟨hα, hge⟩ := norm_sq_l1SvdOp_slowDecay_ge (by norm_num : (0 : ℝ) < 4 / 5)
      inner_gram_slowDecaySource hN
    refine hge.trans ((pow_le_pow_left₀ (norm_nonneg _) (hC _ hα) 2).trans_eq ?_)
    rw [Real.rpow_two]; ring

/-- Under $\alpha(\delta) = c (\delta / E)^{4/3}$ with $d_1, c, E > 0$, the noise stability
quotient $d_1 \delta / \alpha(\delta)$ diverges to $+\infty$ as $\delta \to 0^+$. -/
theorem tendsto_printed_schedule_noise_term_atTop {d1 c E : ℝ} (hd1 : 0 < d1) (hc : 0 < c)
    (hE : 0 < E) : Filter.Tendsto (fun δ : ℝ ↦ d1 * δ / (c * (δ / E) ^ (4 / 3 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hconst : 0 < d1 * E ^ (4 / 3 : ℝ) / c := by
    have : 0 < E ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hE _; positivity
  refine ((tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 3 : ℝ) < 0)).const_mul_atTop
    hconst).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ); rw [Real.div_rpow hδ.le hE.le]
  have hsub : δ / δ ^ (4 / 3 : ℝ) = δ ^ (-(1 / 3 : ℝ)) := by
    nth_rw 1 [← Real.rpow_one δ]; rw [← Real.rpow_sub hδ 1 (4 / 3)]; norm_num
  have _ : E ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hE _).ne'; rw [← hsub]; field_simp

/-- On `slowDecayDiagCLM` with $z = \mathrm{slowDecaySource}$ and $E = \|z\| > 0$, for every
$c > 0$, neither $\alpha(\delta) = c (\delta / E)^{4/3}$ with rate $O(\delta^{1/3} E^{2/3})$ for
$x = K^* z$ nor $\alpha(\delta) = c \delta / E$ with rate $O(\delta^{1/2} E^{1/2})$ for
$x = K^* K z$ holds uniformly over $\delta > 0$ with $\alpha(\delta) < 1$ and
$\|y^\delta - K x\| \le \delta$. -/
theorem counterexample_theorem3_9_printed_schedules {c : ℝ} (hc : 0 < c) :
    let K := slowDecayDiagCLM; let hS := isSingularSystem_slowDecayDiagCLM
    let z := slowDecaySource; let E := ‖z‖
    0 < E ∧ (¬ ∃ C : ℝ, ∀ δ > 0, c * (δ / E) ^ (4 / 3 : ℝ) < 1 → ∀ yδ : ℓ^2(ℕ, ℝ),
        ‖yδ - K (K.adjoint z)‖ ≤ δ → ‖l1SvdOp hS (c * (δ / E) ^ (4 / 3 : ℝ)) yδ - K.adjoint z‖ ≤
          C * δ ^ (1 / 3 : ℝ) * E ^ (2 / 3 : ℝ)) ∧
      (¬ ∃ C : ℝ, ∀ δ > 0, c * δ / E < 1 → ∀ yδ : ℓ^2(ℕ, ℝ),
        ‖yδ - K (K.adjoint (K z))‖ ≤ δ → ‖l1SvdOp hS (c * δ / E) yδ - K.adjoint (K z)‖ ≤
          C * δ ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ)) := by
  intro K hS z E; have hE : 0 < E := norm_pos_iff.mpr slowDecaySource_ne_zero
  refine ⟨hE, fun ⟨C, hC⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · refine not_le_mul_rpow_of_slowDecay (q := 7 / 10) (b := 1 / 2)
      (B := C ^ 2 * E ^ 2 / c ^ (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by have : 0 < c ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hc _; positivity) fun N hN hα1 ↦ ?_
    obtain ⟨hα, hge⟩ := norm_sq_l1SvdOp_slowDecay_ge (by norm_num : (0 : ℝ) < 7 / 10)
      inner_adjoint_slowDecaySource hN
    set α : ℝ := 2 * ((N : ℝ) + 1) ^ (-((7 / 10 : ℝ) + 1 / 5))
    set δ : ℝ := E * (α / c) ^ (3 / 4 : ℝ)
    have hδ : 0 < δ := mul_pos hE (Real.rpow_pos_of_pos (div_pos hα hc) _)
    have hsched : c * (δ / E) ^ (4 / 3 : ℝ) = α := by
      rw [show δ / E = (α / c) ^ (3 / 4 : ℝ) by dsimp [δ]; field_simp,
        ← Real.rpow_mul (div_pos hα hc).le]; norm_num; field_simp
    have hb := hC δ hδ (hsched.symm ▸ hα1) (K (K.adjoint z)) (by simp [hδ.le]); rw [hsched] at hb
    refine hge.trans ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq ?_); dsimp [δ]
    rw [Real.mul_rpow hE.le (Real.rpow_nonneg (div_pos hα hc).le _),
      ← Real.rpow_mul (div_pos hα hc).le, show (3 / 4 : ℝ) * (1 / 3) = 1 / 4 by norm_num]
    have hE1 : E ^ (1 / 3 : ℝ) * E ^ (2 / 3 : ℝ) = E := by rw [← Real.rpow_add hE]; norm_num
    have hrew : C * (E ^ (1 / 3 : ℝ) * (α / c) ^ (1 / 4 : ℝ)) * E ^ (2 / 3 : ℝ) =
        C * E * (α / c) ^ (1 / 4 : ℝ) := by
      calc C * (E ^ (1 / 3 : ℝ) * (α / c) ^ (1 / 4 : ℝ)) * E ^ (2 / 3 : ℝ)
          = C * (E ^ (1 / 3 : ℝ) * E ^ (2 / 3 : ℝ)) * (α / c) ^ (1 / 4 : ℝ) := by ring
        _ = C * E * (α / c) ^ (1 / 4 : ℝ) := by rw [hE1]
    rw [hrew, mul_pow, ← Real.rpow_mul_natCast (div_pos hα hc).le (1 / 4) 2,
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, Real.div_rpow hα.le hc.le]; ring
  · refine not_le_mul_rpow_of_slowDecay (q := 4 / 5) (b := 1)
      (B := C ^ 2 * E ^ 2 / c) (by norm_num) zero_lt_one (by norm_num) (by positivity)
      fun N hN hα1 ↦ ?_
    obtain ⟨hα, hge⟩ := norm_sq_l1SvdOp_slowDecay_ge (by norm_num : (0 : ℝ) < 4 / 5)
      inner_gram_slowDecaySource hN
    set α : ℝ := 2 * ((N : ℝ) + 1) ^ (-((4 / 5 : ℝ) + 1 / 5)); set δ : ℝ := (E / c) * α
    have hδ : 0 < δ := mul_pos (div_pos hE hc) hα
    have hsched : c * δ / E = α := by dsimp [δ]; field_simp
    have hb := hC δ hδ (hsched.symm ▸ hα1) (K (K.adjoint (K z))) (by simp [hδ.le])
    rw [hsched] at hb; refine hge.trans ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq ?_)
    have hδ2 : (δ ^ (1 / 2 : ℝ)) ^ 2 = δ := by
      rw [← Real.rpow_mul_natCast hδ.le (1 / 2) 2]; norm_num
    have hE2 : (E ^ (1 / 2 : ℝ)) ^ 2 = E := by
      rw [← Real.rpow_mul_natCast hE.le (1 / 2) 2]; norm_num
    rw [mul_pow, mul_pow, hδ2, hE2, Real.rpow_one]; dsimp [δ]; ring

/-- On `slowDecayDiagCLM` with $z = \mathrm{slowDecaySource}$ and $E = \|z\| > 0$, for every
$c > 0$, neither $\alpha(\delta) = c (\delta / E)^{2/3}$ with rate $O(\delta^{1/3} E^{2/3})$ for
$x = K^* z$ nor $\alpha(\delta) = c (\delta / E)^{1/2}$ with rate $O(\delta^{1/2} E^{1/2})$ for
$x = K^* K z$ holds uniformly over $\delta > 0$ with $\alpha(\delta) < 1$ and
$\|y^\delta - K x\| \le \delta$. -/
theorem counterexample_theorem3_9_proof_schedules {c : ℝ} (hc : 0 < c) :
    let K := slowDecayDiagCLM; let hS := isSingularSystem_slowDecayDiagCLM
    let z := slowDecaySource; let E := ‖z‖
    0 < E ∧
      (¬ ∃ C : ℝ, ∀ δ > 0, c * (δ / E) ^ (2 / 3 : ℝ) < 1 → ∀ yδ : ℓ^2(ℕ, ℝ),
        ‖yδ - K (K.adjoint z)‖ ≤ δ → ‖l1SvdOp hS (c * (δ / E) ^ (2 / 3 : ℝ)) yδ - K.adjoint z‖ ≤
          C * δ ^ (1 / 3 : ℝ) * E ^ (2 / 3 : ℝ)) ∧
      (¬ ∃ C : ℝ, ∀ δ > 0, c * (δ / E) ^ (1 / 2 : ℝ) < 1 → ∀ yδ : ℓ^2(ℕ, ℝ),
        ‖yδ - K (K.adjoint (K z))‖ ≤ δ →
          ‖l1SvdOp hS (c * (δ / E) ^ (1 / 2 : ℝ)) yδ - K.adjoint (K z)‖ ≤
            C * δ ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ)) := by
  intro K hS z E; have hE : 0 < E := norm_pos_iff.mpr slowDecaySource_ne_zero
  refine ⟨hE, fun ⟨C, hC⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · refine not_le_mul_rpow_of_slowDecay (q := 7 / 10) (b := 1)
      (B := C ^ 2 * E ^ 2 / c) (by norm_num) zero_lt_one (by norm_num) (by positivity)
      fun N hN hα1 ↦ ?_
    obtain ⟨hα, hge⟩ := norm_sq_l1SvdOp_slowDecay_ge (by norm_num : (0 : ℝ) < 7 / 10)
      inner_adjoint_slowDecaySource hN
    set α : ℝ := 2 * ((N : ℝ) + 1) ^ (-((7 / 10 : ℝ) + 1 / 5))
    set δ : ℝ := E * (α / c) ^ (3 / 2 : ℝ)
    have hδ : 0 < δ := mul_pos hE (Real.rpow_pos_of_pos (div_pos hα hc) _)
    have hsched : c * (δ / E) ^ (2 / 3 : ℝ) = α := by
      rw [show δ / E = (α / c) ^ (3 / 2 : ℝ) by dsimp [δ]; field_simp,
        ← Real.rpow_mul (div_pos hα hc).le]; norm_num; field_simp
    have hb := hC δ hδ (hsched.symm ▸ hα1) (K (K.adjoint z)) (by simp [hδ.le]); rw [hsched] at hb
    refine hge.trans ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq ?_); dsimp [δ]
    rw [Real.mul_rpow hE.le (Real.rpow_nonneg (div_pos hα hc).le _),
      ← Real.rpow_mul (div_pos hα hc).le, show (3 / 2 : ℝ) * (1 / 3) = 1 / 2 by norm_num]
    have hE1 : E ^ (1 / 3 : ℝ) * E ^ (2 / 3 : ℝ) = E := by rw [← Real.rpow_add hE]; norm_num
    have hrew : C * (E ^ (1 / 3 : ℝ) * (α / c) ^ (1 / 2 : ℝ)) * E ^ (2 / 3 : ℝ) =
        C * E * (α / c) ^ (1 / 2 : ℝ) := by
      calc C * (E ^ (1 / 3 : ℝ) * (α / c) ^ (1 / 2 : ℝ)) * E ^ (2 / 3 : ℝ)
          = C * (E ^ (1 / 3 : ℝ) * E ^ (2 / 3 : ℝ)) * (α / c) ^ (1 / 2 : ℝ) := by ring
        _ = C * E * (α / c) ^ (1 / 2 : ℝ) := by rw [hE1]
    rw [hrew, mul_pow, ← Real.rpow_mul_natCast (div_pos hα hc).le (1 / 2) 2,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, Real.rpow_one]; ring
  · refine not_le_mul_rpow_of_slowDecay (q := 4 / 5) (b := 2)
      (B := C ^ 2 * E ^ 2 / c ^ 2) (by norm_num) two_pos (by norm_num) (by positivity)
      fun N hN hα1 ↦ ?_
    obtain ⟨hα, hge⟩ := norm_sq_l1SvdOp_slowDecay_ge (by norm_num : (0 : ℝ) < 4 / 5)
      inner_gram_slowDecaySource hN
    set α : ℝ := 2 * ((N : ℝ) + 1) ^ (-((4 / 5 : ℝ) + 1 / 5))
    set δ : ℝ := E * (α / c) ^ 2
    have hδ : 0 < δ := mul_pos hE (sq_pos_of_pos (div_pos hα hc))
    have hsched : c * (δ / E) ^ (1 / 2 : ℝ) = α := by
      rw [show δ / E = (α / c) ^ 2 by dsimp [δ]; field_simp,
        ← Real.rpow_natCast (α / c) 2, ← Real.rpow_mul (div_pos hα hc).le]
      norm_num; field_simp
    have hb := hC δ hδ (hsched.symm ▸ hα1) (K (K.adjoint (K z))) (by simp [hδ.le])
    rw [hsched] at hb; refine hge.trans ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq ?_)
    have hδ2 : (δ ^ (1 / 2 : ℝ)) ^ 2 = δ := by
      rw [← Real.rpow_mul_natCast hδ.le (1 / 2) 2]; norm_num
    have hE2 : (E ^ (1 / 2 : ℝ)) ^ 2 = E := by
      rw [← Real.rpow_mul_natCast hE.le (1 / 2) 2]; norm_num
    rw [mul_pow, mul_pow, hδ2, hE2, Real.rpow_two]; dsimp [δ]; ring

/-- On `harmonicDiagCLM` ($\alpha = 1$), there exists $y^\delta \in \ell^2(\mathbb{N}, \mathbb{R})$
with strictly nonzero coordinates $y^\delta_n \ne 0$ for all $n \in \mathbb{N}$ such that
$0 = \mathrm{globalLHalfSvdOp}$ is the global minimizer of $\Phi_1$, while
$x_\alpha^\delta = \mathrm{lHalfSvdOp}$ is a nonzero stationary point satisfying the norm and
active-mode side conditions yet $\mathcal{J}_1(0) < \mathcal{J}_1(x_\alpha^\delta)$, $1 \notin
\Lambda$ has inactive radius term $400$ with extended-real sum $\top$, and $h = -x_\alpha^\delta$
satisfies $\|h\| < 2$ and $\mathcal{J}_1(x_\alpha^\delta + h) < \mathcal{J}_1(x_\alpha^\delta)$. -/
theorem counterexample_theorem3_12_transition_and_local_radius :
    ∃ (yδ : ℓ^2(ℕ, ℝ)),
      let K := harmonicDiagCLM; let hS := isSingularSystem_harmonicDiagCLM
      let xStar := lHalfSvdOp hS 1 yδ
      (∀ n : ℕ, ⟪yδ, stdBasisVec n⟫_ℝ ≠ 0 ∧
        4 * (1 / ((n : ℝ) + 1)) ^ 2 * ⟪yδ, stdBasisVec n⟫_ℝ ^ 2 ≠ 0) ∧
      globalLHalfSvdOp hS 1 yδ = 0 ∧ IsSparsityMinimizer K stdBasisVec (1 / 2) 1 yδ 0 ∧
      xStar ≠ 0 ∧ IsLHalfStationaryPoint K stdBasisVec 1 yδ xStar ∧ (1 / 4 : ℝ) < ‖xStar‖ ∧
      (∀ n : ℕ, (3 / 4) * (1 : ℝ) ^ (2 / 3 : ℝ) <
          |((1 / ((n : ℝ) + 1)) ^ (1 / 3 : ℝ)) * ⟪yδ, stdBasisVec n⟫_ℝ| →
        1 ≤ (2 * Real.sqrt 2 * (1 / 4 : ℝ) ^ (3 / 4 : ℝ)) * (1 / ((n : ℝ) + 1))) ∧
      sparsityObjectiveENNReal K stdBasisVec (1 / 2) 1 yδ 0 <
        sparsityObjectiveENNReal K stdBasisVec (1 / 2) 1 yδ xStar ∧
      ¬ IsSparsityMinimizer K stdBasisVec (1 / 2) 1 yδ xStar ∧
      1 ∉ basisSupport stdBasisVec xStar ∧
      (1 : ℝ) ^ 2 / (4 * (1 / (((1 : ℕ) : ℝ) + 1)) ^ 2 * ⟪yδ, stdBasisVec 1⟫_ℝ ^ 2) = 400 ∧
      (∑' n : {n : ℕ // n ∉ basisSupport stdBasisVec xStar}, ENNReal.ofReal ((1 : ℝ) ^ 2 /
        (4 * (1 / ((n.1 : ℝ) + 1)) ^ 2 * ⟪yδ, stdBasisVec n.1⟫_ℝ ^ 2))) = ⊤ ∧
      (∃ h : ℓ^2(ℕ, ℝ), ‖h‖ < 2 ∧ sparsityObjectiveENNReal K stdBasisVec (1 / 2) 1 yδ (xStar + h) <
        sparsityObjectiveENNReal K stdBasisVec (1 / 2) 1 yδ xStar) := by
  let w : ℓ^2(ℕ, ℝ) := ⟨fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-1 : ℝ), memℓp_rpow_neg (by norm_num)⟩
  have hw (n : ℕ) : w n = 1 / ((n : ℝ) + 1) := by
    change ((n : ℝ) + 1) ^ (-1 : ℝ) = 1 / ((n : ℝ) + 1); rw [Real.rpow_neg_one, one_div]
  let yδ : ℓ^2(ℕ, ℝ) := (1 / 10 : ℝ) • w + (31 / 40 : ℝ) • stdBasisVec 0
  have hy0 : ⟪yδ, stdBasisVec 0⟫_ℝ = 7 / 8 := by
    simp [yδ, real_inner_smul_left, inner_add_left, hw]; norm_num
  have hyn (n : ℕ) (hn : n ≠ 0) : ⟪yδ, stdBasisVec n⟫_ℝ = 1 / (10 * ((n : ℝ) + 1)) := by
    simp [yδ, real_inner_smul_left, inner_add_left, hw, hn]; ring
  have hy_pos (n : ℕ) : 0 < ⟪yδ, stdBasisVec n⟫_ℝ := by
    rcases eq_or_ne n 0 with rfl | hn <;> [rw [hy0]; rw [hyn n hn]] <;> positivity
  refine ⟨yδ, ?_⟩; dsimp only; set K := harmonicDiagCLM
  set hS := isSingularSystem_harmonicDiagCLM
  obtain ⟨hK, _, _⟩ := isCompact_injective_infiniteRank_harmonicDiagCLM
  set xStar := lHalfSvdOp hS 1 yδ
  have hcut_gt : (7 / 8 : ℝ) < globalHalfCutoff 1 := by
    rw [globalHalfCutoff_def, Real.one_rpow, mul_one]
    have h54 : ((54 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 54 := by
      rw [one_div]; exact Real.rpow_inv_natCast_pow (by norm_num) (by decide : (3 : ℕ) ≠ 0)
    linarith [(pow_lt_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _)
      (by decide : 3 ≠ 0)).mp (h54.symm ▸ (by norm_num : (7 / 2 : ℝ) ^ 3 < 54))]
  have hinact_n (n : ℕ) (hn : n ≠ 0) :
      |((1 / ((n : ℝ) + 1)) ^ (1 / 3 : ℝ)) * ⟪yδ, stdBasisVec n⟫_ℝ| ≤
        (3 / 4) * (1 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [hyn n hn, Real.one_rpow, mul_one, abs_of_pos (by positivity)]
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hσ_le1 : (1 / ((n : ℝ) + 1)) ^ (1 / 3 : ℝ) ≤ 1 :=
      (Real.rpow_le_rpow (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
        (by norm_num)).trans_eq (Real.one_rpow _)
    have hy_le : 1 / (10 * ((n : ℝ) + 1)) ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact (mul_le_mul hσ_le1 hy_le (by positivity) zero_le_one).trans (by norm_num)
  have hglob_zero : globalLHalfSvdOp hS 1 yδ = 0 := by
    rw [globalLHalfSvdOp_def]; refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    have hle : |((1 / ((n : ℝ) + 1)) ^ (1 / 3 : ℝ)) * ⟪yδ, stdBasisVec n⟫_ℝ| ≤
        globalHalfCutoff 1 := by
      rcases eq_or_ne n 0 with rfl | hn
      · rw [hy0]; push_cast; rw [show (1 : ℝ) / (0 + 1) = 1 by norm_num, Real.one_rpow, one_mul,
          abs_of_pos (by norm_num)]; exact hcut_gt.le
      · exact (hinact_n n hn).trans (three_quarters_lt_globalHalfCutoff zero_lt_one).le
    rw [globalHalfThreshold_of_le hle, zero_smul]
  set u0 : ℝ := halfThreshold 1 1 (7 / 8)
  have hxStar_eq : xStar = u0 • stdBasisVec 0 := by
    rw [show xStar = lHalfSvdOp hS 1 yδ from rfl, lHalfSvdOp_def, tsum_eq_single 0]
    · rw [hy0]; push_cast; rw [show (1 : ℝ) / (0 + 1) = 1 by norm_num, Real.one_rpow, one_mul]
    · intro n hn; rw [halfThreshold_of_le (hinact_n n hn), zero_smul]
  have ht0_gt : (3 / 4) * (1 : ℝ) ^ (2 / 3 : ℝ) < |(1 : ℝ) ^ (1 / 3 : ℝ) * (7 / 8 : ℝ)| := by
    rw [Real.one_rpow, Real.one_rpow]; norm_num
  have hu0_gt : (1 / 4 : ℝ) < |u0| := by
    simpa [u0] using abs_halfThreshold_gt (α := 1) (σ := 1) (t := 7 / 8) zero_lt_one zero_lt_one
      (by rw [Real.one_rpow]; norm_num)
  have hu0_lt2 : |u0| < 2 := by
    have h1 := abs_halfThreshold_scaled_le (α := 1) (σ := 1) (y := 7 / 8) zero_lt_one zero_lt_one
    rw [Real.one_rpow, one_mul] at h1; exact h1.trans_lt (by norm_num)
  have hnorm_xStar : ‖xStar‖ = |u0| := by
    rw [hxStar_eq, norm_smul, norm_stdBasisVec, mul_one, Real.norm_eq_abs]
  have hc_eq1 : 2 * Real.sqrt 2 * (1 / 4 : ℝ) ^ (3 / 4 : ℝ) = 1 := by
    refine (pow_left_inj₀ (by positivity) zero_le_one (by decide : 4 ≠ 0)).mp ?_
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by norm_num) (3 / 4) 4,
      show (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  have hobj_lt : sparsityObjectiveENNReal K stdBasisVec (1 / 2) 1 yδ 0 <
      sparsityObjectiveENNReal K stdBasisVec (1 / 2) 1 yδ xStar := by
    have hsum0 := summable_rpow_of_isBasisSparse (isBasisSparse_zero stdBasisVec)
      (by norm_num : (0 : ℝ) < 1 / 2)
    have hsumS := summable_rpow_of_isBasisSparse (isBasisSparse_lHalfSvdOp hS hK zero_lt_one yδ)
      (by norm_num : (0 : ℝ) < 1 / 2)
    have hKx : K xStar = u0 • stdBasisVec 0 := by
      rw [hxStar_eq, map_smul, hS.map_right 0, RCLike.ofReal_real_eq_id, id_eq,
        show (1 : ℝ) / ((0 : ℕ) + 1) = 1 by push_cast; norm_num, one_smul]
    have hpenS : sparsityPenalty stdBasisVec (1 / 2) xStar = Real.sqrt |u0| := by
      rw [sparsityPenalty_def, hxStar_eq, tsum_eq_single 0]
      · simp [real_inner_smul_left, Real.sqrt_eq_rpow]
      · intro i hi; simp [real_inner_smul_left, hi]
    have hpen0 : sparsityPenalty stdBasisVec (1 / 2) (0 : ℓ^2(ℕ, ℝ)) = 0 := by
      rw [sparsityPenalty_def]; simp
    have hdiff : sparsityObjective K stdBasisVec (1 / 2) 1 yδ xStar -
        sparsityObjective K stdBasisVec (1 / 2) 1 yδ 0 =
        (1 * u0 - 7 / 8) ^ 2 + 1 * Real.sqrt |u0| - (7 / 8) ^ 2 := by
      rw [sparsityObjective_def, sparsityObjective_def, hKx, map_zero, zero_sub, norm_neg, hpenS,
        hpen0, norm_sub_sq_real, norm_smul, norm_stdBasisVec, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_smul_left, real_inner_comm, hy0]; ring
    have hcoord_lt := lHalfCoord_zero_lt_halfThreshold_of_transition (α := 1) (σ := 1) (y := 7 / 8)
      zero_lt_one zero_lt_one ht0_gt
      (by rw [Real.one_rpow, one_mul, abs_of_pos (by norm_num)]; exact hcut_gt)
    rw [Real.one_rpow, one_mul] at hcoord_lt
    have hnn0 : 0 ≤ sparsityObjective K stdBasisVec (1 / 2) 1 yδ 0 := by
      rw [sparsityObjective_def, map_zero, zero_sub, norm_neg, hpen0]; positivity
    rw [sparsityObjectiveENNReal_eq_ofReal zero_le_one yδ hsum0,
      sparsityObjectiveENNReal_eq_ofReal zero_le_one yδ hsumS]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hnot_supp_succ (k : ℕ) : k + 1 ∉ basisSupport stdBasisVec xStar := by
    rw [mem_basisSupport_iff, hxStar_eq]; simp
  set g : {n : ℕ // n ∉ basisSupport stdBasisVec xStar} → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal ((1 : ℝ) ^ 2 / (4 * (1 / ((n.1 : ℝ) + 1)) ^ 2 * ⟪yδ, stdBasisVec n.1⟫_ℝ ^ 2))
  let emb : ℕ → {n : ℕ // n ∉ basisSupport stdBasisVec xStar} := fun k ↦ ⟨k + 1, hnot_supp_succ k⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Nat.succ.inj (congr_arg Subtype.val h)
  have h1_le : ∑' _ : ℕ, (1 : ℝ≥0∞) ≤ ∑' k : ℕ, g (emb k) := by
    refine tsum_le_tsum (f := fun _ : ℕ ↦ (1 : ℝ≥0∞)) (g := fun k : ℕ ↦ g (emb k)) fun k ↦ ?_
    dsimp [g, emb]; rw [hyn (k + 1) (Nat.succ_ne_zero k)]
    have : 0 < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    rw [show (1 : ℝ) ^ 2 / (4 * (1 / (((k + 1 : ℕ) : ℝ) + 1)) ^ 2 *
        (1 / (10 * (((k + 1 : ℕ) : ℝ) + 1))) ^ 2) = 25 * (((k + 1 : ℕ) : ℝ) + 1) ^ 4 by
        field_simp; ring]
    exact ENNReal.one_le_ofReal.mpr (by
      have h1 : (1 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 4 :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ (k + 1 : ℕ))])
      linarith)
  have htsum_top : ∑' n, g n = ⊤ := eq_top_iff.mpr
    ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero).symm.trans_le
      (h1_le.trans (tsum_comp_le_tsum_of_injective hemb g)))
  have hden_ne (n : ℕ) : 4 * (1 / ((n : ℝ) + 1)) ^ 2 * ⟪yδ, stdBasisVec n⟫_ℝ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (by positivity)))
      (pow_ne_zero 2 (hy_pos n).ne')
  refine ⟨fun n ↦ ⟨(hy_pos n).ne', hden_ne n⟩, hglob_zero,
    hglob_zero ▸ globalLHalfSvdOp_isSparsityMinimizer hS hK zero_lt_one yδ,
    norm_pos_iff.mp (hnorm_xStar.symm ▸ (by linarith : 0 < |u0|)),
    isLHalfStationaryPoint_lHalfSvdOp hS zero_lt_one yδ, hnorm_xStar.symm ▸ hu0_gt,
    fun n hact ↦ ?_, hobj_lt,
    fun hmin ↦ not_le_of_gt hobj_lt ((isSparsityMinimizer_iff _ _ _ _ _ _).mp hmin 0),
    hnot_supp_succ 0, by rw [hyn 1 one_ne_zero]; push_cast; norm_num, htsum_top,
    ⟨-xStar, by rwa [norm_neg, hnorm_xStar], by simpa using hobj_lt⟩⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [hc_eq1]; norm_num
  · exact absurd hact (not_lt.mpr (hinact_n n hn))

end Papers.arxiv_2506_11379
