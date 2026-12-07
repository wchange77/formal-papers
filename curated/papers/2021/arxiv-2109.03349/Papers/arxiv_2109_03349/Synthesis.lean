module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Yang, Luca Carlone, "Certifiably
   Optimal Outlier-Robust Geometric Perception: Semidefinite Relaxations and Scalable Global
   Optimization", arXiv:2109.03349 (v1), https://arxiv.org/abs/2109.03349. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03349.DualWarmstart
public import Papers.arxiv_2109_03349.MRAReduction
public import Papers.arxiv_2109_03349.PerceptionExamples
public import Papers.arxiv_2109_03349.RobustCosts
public import Papers.arxiv_2109_03349.Stride
public import Papers.arxiv_2109_03349.Suboptimality

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

/-!
# End-to-End Non-Degenerate `SO(3)` Synthesis

This module provides a joint non-vacuity and end-to-end synthesis on a concrete non-degenerate 3D
single rotation averaging instance (`singleRotAvg3DTLS`, `N = 3`) from Heng Yang and Luca Carlone,
*Certifiably Optimal Outlier-Robust Geometric Perception: Semidefinite Relaxations and Scalable
Global Optimization* (`arXiv:2109.03349v1`), verified under standard Lean axioms:

- **End-to-end non-degenerate `SO(3)` synthesis (`singleRotAvg3DTLS`, `N = 3`)**: an explicit
  outlier-contaminated `SO(3)` instance with non-identity true rotation `diag(-1, -1, 1)` and
  gross outlier `1`, jointly proving polynomial expressibility, Archimedeanness, bounded primal
  trace, primal Slater strict feasibility via `40` explicit `(SO(3), {±1}^3)` lifts, exact `(SSR)`
  optimality (`primalOptVal = dualOptVal = optVal = 1`), rank-one rounding recovery, dual
  warmstart cone feasibility (`cssrSDP` & `cssrAssembleDual`), `STRIDE` global convergence and
  one-step certification, and `ADMM+` fixed-point KKT equivalence.

## Source correspondence

Corresponds to `arXiv:2109.03349v1` across `\label{prop:polynomialExpressibility}`, and
`\label{sec:app-admmplus}`:
- `synthTrueRot`, `synthOutlierRot`, `synthMeas`, `synthBeta`, `synthProb`, `synthTLS`,
  `synthXStar`, `synthThetaStar`, `synthTLS_optVal_and_ssr_exact`, `synthTLS_hasPrimalSlater`,
  `twoBlockWitnessSDP`, `twoBlockWitnessSDP_primalMap_surjective`, `synth_end_to_end`.
-/

public section

namespace Papers.arxiv_2109_03349

open scoped Topology
open Filter MvPolynomial Optimization.SumOfSquares

section EndToEndSynthesis

private lemma inner_sparsePolyMatrix_add {d N : ℕ} (p q : MvPolynomial (Fin d ⊕ Fin N) ℝ)
    (Xv : Matrix.SymmFrobenius (SparseBasisIdx d N)) :
    inner ℝ (sparsePolyMatrix d N (p + q)) Xv =
      inner ℝ (sparsePolyMatrix d N p) Xv + inner ℝ (sparsePolyMatrix d N q) Xv := by
  simp_rw [inner_sparsePolyMatrix_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul,
    Finset.sum_add_distrib]

private lemma inner_sparsePolyMatrix_sub {d N : ℕ} (p q : MvPolynomial (Fin d ⊕ Fin N) ℝ)
    (Xv : Matrix.SymmFrobenius (SparseBasisIdx d N)) :
    inner ℝ (sparsePolyMatrix d N (p - q)) Xv =
      inner ℝ (sparsePolyMatrix d N p) Xv - inner ℝ (sparsePolyMatrix d N q) Xv := by
  simp_rw [inner_sparsePolyMatrix_apply, MvPolynomial.coeff_sub, sub_mul, Finset.sum_sub_distrib]

private lemma inner_sparsePolyMatrix_smul {d N : ℕ} (c : ℝ) (p : MvPolynomial (Fin d ⊕ Fin N) ℝ)
    (Xv : Matrix.SymmFrobenius (SparseBasisIdx d N)) :
    inner ℝ (sparsePolyMatrix d N (MvPolynomial.C c * p)) Xv =
      c * inner ℝ (sparsePolyMatrix d N p) Xv := by
  simp_rw [inner_sparsePolyMatrix_apply, MvPolynomial.coeff_C_mul, mul_assoc, Finset.mul_sum]

private lemma inner_sparsePolyMatrix_sum {d N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin d ⊕ Fin N) ℝ)
    (Xv : Matrix.SymmFrobenius (SparseBasisIdx d N)) :
    inner ℝ (sparsePolyMatrix d N (∑ i ∈ s, f i)) Xv =
      ∑ i ∈ s, inner ℝ (sparsePolyMatrix d N (f i)) Xv := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inner_sparsePolyMatrix_apply]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, inner_sparsePolyMatrix_add, ih]

private lemma inner_sparsePolyMatrix_one {d N : ℕ}
    {Xv : Matrix.SymmFrobenius (SparseBasisIdx d N)}
    (hcons : IsSparseMomentConsistent Xv.toMatrix) :
    inner ℝ (sparsePolyMatrix d N 1) Xv = 1 := by
  rw [inner_sparsePolyMatrix_apply]
  let α₀ : sparseMomentMonomials d N := ⟨0, zero_mem_sparseMomentMonomials d N⟩
  have hterm : ∀ α : sparseMomentMonomials d N,
      (1 : MvPolynomial (Fin d ⊕ Fin N) ℝ).coeff α.1 *
          Xv.toMatrix (sparseMonomialRep α).1 (sparseMonomialRep α).2 =
        if α = α₀ then 1 else 0 := fun α ↦ by
    rw [MvPolynomial.coeff_one]
    split_ifs with h1 h2 h2
    · rw [one_mul]
      exact ((isSparseMomentConsistent_iff.mp hcons).2 _ _ (none, none) (none, none)
        (by rw [sparseBasisMonomial_sparseMonomialRep, ← h1]; simp)).trans
        (isSparseMomentConsistent_iff.mp hcons).1
    · exact absurd (Subtype.ext h1.symm) h2
    · exact absurd (congrArg Subtype.val h2).symm h1
    · ring
  simp_rw [hterm]
  simp

private lemma inner_sparsePolyMatrix_monomial_add {d N : ℕ} (u w : SparseBasisIdx d N)
    {Xv : Matrix.SymmFrobenius (SparseBasisIdx d N)}
    (hcons : IsSparseMomentConsistent Xv.toMatrix) :
    inner ℝ (sparsePolyMatrix d N
      (MvPolynomial.monomial (sparseBasisMonomial u + sparseBasisMonomial w) 1)) Xv =
      Xv.toMatrix u w := by
  rw [inner_sparsePolyMatrix_apply]
  let α₀ : sparseMomentMonomials d N :=
    ⟨sparseBasisMonomial u + sparseBasisMonomial w, by
      rw [sparseMomentMonomials_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (u, w))⟩
  have hterm : ∀ α : sparseMomentMonomials d N,
      (MvPolynomial.monomial (sparseBasisMonomial u + sparseBasisMonomial w) 1).coeff α.1 *
          Xv.toMatrix (sparseMonomialRep α).1 (sparseMonomialRep α).2 =
        if α = α₀ then Xv.toMatrix u w else 0 := fun α ↦ by
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h1 h2 h2
    · rw [one_mul]
      exact (isSparseMomentConsistent_iff.mp hcons).2 _ _ u w
        (by rw [sparseBasisMonomial_sparseMonomialRep, h1])
    · exact absurd (Subtype.ext h1.symm) h2
    · exact absurd (congrArg Subtype.val h2).symm h1
    · ring
  simp_rw [hterm]
  simp

private lemma inner_sparsePolyMatrix_sq_nonneg {d N : ℕ}
    {Xv : Matrix.SymmFrobenius (SparseBasisIdx d N)}
    (hpsd : Xv.toMatrix.PosSemidef) (hcons : IsSparseMomentConsistent Xv.toMatrix)
    (c : SparseBasisIdx d N → ℝ) :
    let l : MvPolynomial (Fin d ⊕ Fin N) ℝ :=
      ∑ u : SparseBasisIdx d N,
        MvPolynomial.C (c u) * MvPolynomial.monomial (sparseBasisMonomial u) 1
    0 ≤ inner ℝ (sparsePolyMatrix d N (l ^ 2)) Xv := by
  intro l
  have hl2 : l ^ 2 = ∑ u : SparseBasisIdx d N, ∑ w : SparseBasisIdx d N,
      MvPolynomial.C (c u * c w) *
        MvPolynomial.monomial (sparseBasisMonomial u + sparseBasisMonomial w) 1 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [mul_mul_mul_comm, ← map_mul, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hl2, inner_sparsePolyMatrix_sum]
  simp_rw [inner_sparsePolyMatrix_sum, inner_sparsePolyMatrix_smul,
    inner_sparsePolyMatrix_monomial_add _ _ hcons]
  have hquad : (∑ u : SparseBasisIdx d N, ∑ w : SparseBasisIdx d N, c u * c w * Xv.toMatrix u w) =
      dotProduct (star c) (Xv.toMatrix.mulVec c) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hquad]
  exact hpsd.dotProduct_mulVec_nonneg c

private lemma inner_sparsePolyMatrix_eqConstraint_inr_mul_rename_eq_zero {d N lh lg : ℕ}
    {T : PolyTLSProblem d N lh lg} {X : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b)}
    (hX : X ∈ T.ssrSDP.spectrahedron) (k : Fin N)
    {q₀ : MvPolynomial (Fin d) ℝ} (hq₀ : q₀.totalDegree ≤ 2) :
    inner ℝ (sparsePolyMatrix d N
      (T.toSemialgebraicPOP.eqCon (Sum.inr k) *
        MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Fin N) q₀))
      (X.ofLp none) = 0 := by
  classical
  have heq := (PolyTLSProblem.mem_spectrahedron_ssrSDP_iff.mp hX).2.2.1
  have hren : MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Fin N) q₀ =
      ∑ γ ∈ q₀.support,
        MvPolynomial.C (q₀.coeff γ) *
          MvPolynomial.monomial (Finsupp.mapDomain (Sum.inl : Fin d → Fin d ⊕ Fin N) γ) 1 := by
    conv_lhs => rw [q₀.as_sum, map_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [MvPolynomial.rename_monomial, MvPolynomial.C_mul_monomial, mul_one]
  rw [hren, Finset.mul_sum, inner_sparsePolyMatrix_sum]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  have hdeg : (∑ a : Fin d, γ a) ≤ 2 := by
    have ht : γ.degree ≤ 2 := (MvPolynomial.le_totalDegree hγ).trans hq₀
    change ∑ a ∈ γ.support, γ a ≤ 2 at ht
    rwa [Finset.sum_subset (Finset.subset_univ γ.support)
      fun _ _ hs ↦ Finsupp.notMem_support_iff.mp hs] at ht
  let α : (Fin d ⊕ Fin N) →₀ ℕ := Finsupp.mapDomain Sum.inl γ
  have hα_inl : (∑ a : Fin d, α (Sum.inl a)) ≤ 2 := by
    simpa [α, Finsupp.mapDomain_apply' Set.univ γ (Set.subset_univ _) Sum.inl_injective.injOn]
      using hdeg
  have hα_inr : (∑ i : Fin N, α (Sum.inr i)) = 0 := by
    simp [α, Finsupp.mapDomain_of_notMem_range]
  have hα_mem : α ∈ ssrEqMultipliers d N (T.toSemialgebraicPOP.eqCon (Sum.inr k)) := by
    rw [mem_ssrEqMultipliers_iff]
    refine ⟨mem_sparseMomentMonomials_iff.mpr ⟨hα_inl, by omega⟩, fun β hβ ↦ ?_⟩
    rw [PolyTLSProblem.toSemialgebraicPOP_eqCon_inr, sub_mul, one_mul,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one] at hβ
    have hne := MvPolynomial.mem_support_iff.mp hβ
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hne
    rw [mem_sparseMomentMonomials_iff]
    split_ifs at hne with h1 h2 h2
    · exfalso; simp_all
    · subst h1
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
        reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, Sum.inr.injEq]
      exact ⟨by simpa using hα_inl, by simp [hα_inr]⟩
    · subst h2
      exact ⟨hα_inl, by omega⟩
    · exfalso; simp_all
  rw [← mul_assoc, mul_comm (T.toSemialgebraicPOP.eqCon (Sum.inr k)), mul_assoc,
    inner_sparsePolyMatrix_smul, heq (Sum.inr k) ⟨α, hα_mem⟩, mul_zero]

private lemma inner_sparsePolyMatrix_eqConstraint_inl_mul_rename_inr_eq_zero {d N lh lg : ℕ}
    {T : PolyTLSProblem d N lh lg} {X : PiLp 2 fun b ↦ Matrix.SymmFrobenius (T.SsrBlockIdx b)}
    (hX : X ∈ T.ssrSDP.spectrahedron) (i : Fin lh) (hi : (T.eqConstraint i).totalDegree ≤ 2)
    {a₀ : MvPolynomial (Fin N) ℝ} (ha₀ : a₀.totalDegree ≤ 2) :
    inner ℝ (sparsePolyMatrix d N
      (T.toSemialgebraicPOP.eqCon (Sum.inl i) *
        MvPolynomial.rename (Sum.inr : Fin N → Fin d ⊕ Fin N) a₀))
      (X.ofLp none) = 0 := by
  classical
  have heq := (PolyTLSProblem.mem_spectrahedron_ssrSDP_iff.mp hX).2.2.1
  have hren : MvPolynomial.rename (Sum.inr : Fin N → Fin d ⊕ Fin N) a₀ =
      ∑ γ ∈ a₀.support,
        MvPolynomial.C (a₀.coeff γ) *
          MvPolynomial.monomial (Finsupp.mapDomain (Sum.inr : Fin N → Fin d ⊕ Fin N) γ) 1 := by
    conv_lhs => rw [a₀.as_sum, map_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [MvPolynomial.rename_monomial, MvPolynomial.C_mul_monomial, mul_one]
  rw [hren, Finset.mul_sum, inner_sparsePolyMatrix_sum]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  have hdeg : (∑ j : Fin N, γ j) ≤ 2 := by
    have ht : γ.degree ≤ 2 := (MvPolynomial.le_totalDegree hγ).trans ha₀
    change ∑ j ∈ γ.support, γ j ≤ 2 at ht
    rwa [Finset.sum_subset (Finset.subset_univ γ.support)
      fun _ _ hs ↦ Finsupp.notMem_support_iff.mp hs] at ht
  let α : (Fin d ⊕ Fin N) →₀ ℕ := Finsupp.mapDomain Sum.inr γ
  have hα_inl : (∑ a : Fin d, α (Sum.inl a)) = 0 := by
    simp [α, Finsupp.mapDomain_of_notMem_range]
  have hα_inr : (∑ j : Fin N, α (Sum.inr j)) ≤ 2 := by
    simpa [α, Finsupp.mapDomain_apply' Set.univ γ (Set.subset_univ _) Sum.inr_injective.injOn]
      using hdeg
  have hα_mem : α ∈ ssrEqMultipliers d N (T.toSemialgebraicPOP.eqCon (Sum.inl i)) := by
    rw [mem_ssrEqMultipliers_iff]
    refine ⟨mem_sparseMomentMonomials_iff.mpr ⟨by omega, hα_inr⟩, fun β hβ ↦ ?_⟩
    rw [PolyTLSProblem.toSemialgebraicPOP_eqCon_inl] at hβ
    have hne := MvPolynomial.mem_support_iff.mp hβ
    rw [MvPolynomial.coeff_mul_monomial'] at hne
    split_ifs at hne with hle
    · rw [mul_one] at hne
      have hδ := MvPolynomial.mem_support_iff.mpr hne
      rw [MvPolynomial.support_rename_of_injective Sum.inl_injective, Finset.mem_image] at hδ
      obtain ⟨δ, hδ, hδ_eq⟩ := hδ
      have hδ_deg : (∑ a : Fin d, δ a) ≤ 2 := by
        have ht : δ.degree ≤ 2 := (MvPolynomial.le_totalDegree hδ).trans hi
        change ∑ a ∈ δ.support, δ a ≤ 2 at ht
        rwa [Finset.sum_subset (Finset.subset_univ δ.support)
          fun _ _ hs ↦ Finsupp.notMem_support_iff.mp hs] at ht
      have hδ_inl :
          (∑ a : Fin d, Finsupp.mapDomain (Sum.inl : Fin d → Fin d ⊕ Fin N) δ (Sum.inl a)) ≤
            2 := by
        simpa [Finsupp.mapDomain_apply' Set.univ δ (Set.subset_univ _)
          Sum.inl_injective.injOn] using hδ_deg
      have hδ_inr :
          (∑ j : Fin N, Finsupp.mapDomain (Sum.inl : Fin d → Fin d ⊕ Fin N) δ (Sum.inr j)) =
            0 := by
        simp [Finsupp.mapDomain_of_notMem_range]
      rw [← tsub_add_cancel_of_le hle, ← hδ_eq, mem_sparseMomentMonomials_iff]
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
      exact ⟨by linarith, by linarith⟩
    · exact absurd rfl hne
  rw [← mul_assoc, mul_comm (T.toSemialgebraicPOP.eqCon (Sum.inl i)), mul_assoc,
    inner_sparsePolyMatrix_smul, heq (Sum.inl i) ⟨α, hα_mem⟩, mul_zero]

/-- Non-identity true 3D rotation `diag(-1, -1, 1) ∈ SO(3)` for the end-to-end synthesis. -/
def synthTrueRot : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, -1, 1]

/-- Gross outlier rotation `1 ∈ SO(3)` (`‖synthTrueRot - synthOutlierRot‖_F^2 = 8`). -/
def synthOutlierRot : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Measurement triple `![synthTrueRot, synthTrueRot, synthOutlierRot]` for 3D single rotation
averaging (`N = 3`, `1` gross outlier). -/
def synthMeas : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![synthTrueRot, synthTrueRot, synthOutlierRot]

/-- Uniform inlier threshold vector `![2, 2, 2]`. -/
def synthBeta : Fin 3 → ℝ := ![2, 2, 2]

/-- Robust estimation problem `singleRotAvg3D synthMeas synthBeta` (`3D`, `N = 3`). -/
noncomputable def synthProb : RobustEstProblem 9 3 (Matrix (Fin 3) (Fin 3) ℝ) :=
  singleRotAvg3D synthMeas synthBeta

/-- Binary TLS polynomial optimization problem `singleRotAvg3DTLS synthMeas synthBeta`. -/
noncomputable def synthTLS : PolyTLSProblem 9 3 15 0 :=
  singleRotAvg3DTLS synthMeas synthBeta

/-- Global minimizer rotation vector `so3VecEquiv synthTrueRot`. -/
def synthXStar : Fin 9 → ℝ := so3VecEquiv synthTrueRot

/-- Global minimizer binary outlier indicator `![1, 1, -1]`. -/
def synthThetaStar : Fin 3 → ℝ := ![1, 1, -1]

private lemma synthTrueRot_mem_so3 : synthTrueRot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [synthTrueRot], ?_⟩
  rw [synthTrueRot, Matrix.det_diagonal, Fin.prod_univ_three]
  norm_num

private lemma synthXStar_thetaStar_mem :
    (synthXStar, synthThetaStar) ∈ synthTLS.binaryFeasibleSet := by
  rw [PolyTLSProblem.mem_binaryFeasibleSet_iff, PolyTLSProblem.mem_domain_iff]
  refine ⟨⟨fun k ↦ ?_, fun j ↦ Fin.elim0 j⟩, fun i ↦ by fin_cases i <;> simp [synthThetaStar]⟩
  simpa [synthTLS, singleRotAvg3DTLS_def, synthXStar] using
    mem_specialOrthogonalGroup_iff_eval_so3EqPoly.mp synthTrueRot_mem_so3 k

private lemma synthTLS_scalar_identity (r00 r10 r20 r01 r11 r21 r02 r12 r22 th0 th1 th2 : ℝ) :
    let x0 := (-r00 - r11) / 2
    let obj :=
      (1 + th0) / 2 * (((r00 + 1) ^ 2 + r10 ^ 2 + r20 ^ 2 + r01 ^ 2 + (r11 + 1) ^ 2 + r21 ^ 2 +
        r02 ^ 2 + r12 ^ 2 + (r22 - 1) ^ 2) / 4) + (1 - th0) / 2 +
      ((1 + th1) / 2 * (((r00 + 1) ^ 2 + r10 ^ 2 + r20 ^ 2 + r01 ^ 2 + (r11 + 1) ^ 2 + r21 ^ 2 +
        r02 ^ 2 + r12 ^ 2 + (r22 - 1) ^ 2) / 4) + (1 - th1) / 2) +
      ((1 + th2) / 2 * (((r00 - 1) ^ 2 + r10 ^ 2 + r20 ^ 2 + r01 ^ 2 + (r11 - 1) ^ 2 + r21 ^ 2 +
        r02 ^ 2 + r12 ^ 2 + (r22 - 1) ^ 2) / 4) + (1 - th2) / 2)
    let sos :=
      ((1 - th0) * (1 + x0)) ^ 2 / 16 + ((1 + 3 * th0) * (1 - x0)) ^ 2 / 48 +
      ((1 - th1) * (1 + x0)) ^ 2 / 16 + ((1 + 3 * th1) * (1 - x0)) ^ 2 / 48 +
      ((1 + th2) * (1 + x0)) ^ 2 / 16 + ((1 - 3 * th2) * (1 - x0)) ^ 2 / 48 +
      (r10 ^ 2 + r20 ^ 2 + r01 ^ 2 + r21 ^ 2) / 2 + (r00 - r11) ^ 2 / 4 +
      (((1 + th0) * (r22 - 1)) ^ 2 + ((1 + th0) * r02) ^ 2 + ((1 + th0) * r12) ^ 2 +
       ((1 + th1) * (r22 - 1)) ^ 2 + ((1 + th1) * r02) ^ 2 + ((1 + th1) * r12) ^ 2 +
       ((1 + th2) * (r22 - 1)) ^ 2 + ((1 + th2) * r02) ^ 2 + ((1 + th2) * r12) ^ 2) / 16
    let u0 := 1 - r00 ^ 2 - r10 ^ 2 - r20 ^ 2
    let u1 := 1 - r01 ^ 2 - r11 ^ 2 - r21 ^ 2
    let q := -((r00 + r11 + 1) ^ 2 + r02 ^ 2 + r12 ^ 2 + (r22 - 1) ^ 2 + 3) / 16
    obj - 1 = sos + (1 - th0 - th1 - th2) * (u0 + u1) / 8 +
      ((th0 ^ 2 - 1) + (th1 ^ 2 - 1) + (th2 ^ 2 - 1)) * q := by
  intro x0 obj sos u0 u1 q
  dsimp only [x0, obj, sos, u0, u1, q]
  ring

private noncomputable def linForm (c : SparseBasisIdx 9 3 → ℝ) : MvPolynomial (Fin 9 ⊕ Fin 3) ℝ :=
  ∑ u : SparseBasisIdx 9 3, MvPolynomial.C (c u) * MvPolynomial.monomial (sparseBasisMonomial u) 1

private lemma eval_linForm (c : SparseBasisIdx 9 3 → ℝ) (v : Fin 9 ⊕ Fin 3 → ℝ) :
    MvPolynomial.eval v (linForm c) = ∑ u : SparseBasisIdx 9 3, c u *
      Option.elim u.1 1 (fun a ↦ v (Sum.inl a)) *
      Option.elim u.2 1 (fun i ↦ v (Sum.inr i)) := by
  have hv : v = Sum.elim (fun a ↦ v (Sum.inl a)) (fun i ↦ v (Sum.inr i)) :=
    funext fun x ↦ by rcases x <;> rfl
  rw [linForm, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C]
  conv_lhs => rw [hv]
  rw [eval_monomial_sparseBasisMonomial, sparseBasisVec_apply, mul_assoc]

private lemma synthTLS_poly_identity :
    let sqTerm (w : ℝ) (f : MvPolynomial (Fin 9 ⊕ Fin 3) ℝ) : MvPolynomial (Fin 9 ⊕ Fin 3) ℝ :=
      MvPolynomial.C w * f ^ 2
    let cA (k : Fin 3) (s : ℝ) : SparseBasisIdx 9 3 → ℝ := fun u ↦
      (match u.2 with | none => 1 | some j => if j = k then s else 0) *
        (match u.1 with | none => 1 | some a => if a = 0 ∨ a = 4 then -1 / 2 else 0)
    let cB (k : Fin 3) (s : ℝ) : SparseBasisIdx 9 3 → ℝ := fun u ↦
      (match u.2 with | none => 1 | some j => if j = k then s else 0) *
        (match u.1 with | none => 1 | some a => if a = 0 ∨ a = 4 then 1 / 2 else 0)
    let cVar (a : Fin 9) : SparseBasisIdx 9 3 → ℝ := fun u ↦
      (match u.2 with | none => 1 | some _ => 0) *
        (match u.1 with | none => 0 | some b => if b = a then 1 else 0)
    let cDiag : SparseBasisIdx 9 3 → ℝ := fun u ↦
      (match u.2 with | none => 1 | some _ => 0) *
        (match u.1 with | none => 0 | some a => if a = 0 then 1 else if a = 4 then -1 else 0)
    let cR22 (k : Fin 3) : SparseBasisIdx 9 3 → ℝ := fun u ↦
      (match u.2 with | none => 1 | some j => if j = k then 1 else 0) *
        (match u.1 with | none => -1 | some a => if a = 8 then 1 else 0)
    let cVarTh (a : Fin 9) (k : Fin 3) : SparseBasisIdx 9 3 → ℝ := fun u ↦
      (match u.2 with | none => 1 | some j => if j = k then 1 else 0) *
        (match u.1 with | none => 0 | some b => if b = a then 1 else 0)
    let sosPoly : MvPolynomial (Fin 9 ⊕ Fin 3) ℝ :=
      sqTerm (1/16) (linForm (cA 0 (-1))) + sqTerm (1/48) (linForm (cB 0 3)) +
      sqTerm (1/16) (linForm (cA 1 (-1))) + sqTerm (1/48) (linForm (cB 1 3)) +
      sqTerm (1/16) (linForm (cA 2 1)) + sqTerm (1/48) (linForm (cB 2 (-3))) +
      sqTerm (1/2) (linForm (cVar 1)) + sqTerm (1/2) (linForm (cVar 2)) +
      sqTerm (1/2) (linForm (cVar 3)) + sqTerm (1/2) (linForm (cVar 5)) +
      sqTerm (1/4) (linForm cDiag) +
      ∑ k : Fin 3, (sqTerm (1/16) (linForm (cR22 k)) +
        sqTerm (1/16) (linForm (cVarTh 6 k)) + sqTerm (1/16) (linForm (cVarTh 7 k)))
    let aUnit : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.C (1/8) * (1 - MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2)
    let qInl : MvPolynomial (Fin 9) ℝ :=
      MvPolynomial.C (-1/16) * ((MvPolynomial.X 0 + MvPolynomial.X 4 + 1) ^ 2 +
        MvPolynomial.X 6 ^ 2 + MvPolynomial.X 7 ^ 2 + (MvPolynomial.X 8 - 1) ^ 2 +
        MvPolynomial.C 3)
    synthTLS.toSemialgebraicPOP.obj - 1 = sosPoly +
      (synthTLS.toSemialgebraicPOP.eqCon (Sum.inl 0) +
       synthTLS.toSemialgebraicPOP.eqCon (Sum.inl 1)) * MvPolynomial.rename Sum.inr aUnit +
      (∑ k : Fin 3, synthTLS.toSemialgebraicPOP.eqCon (Sum.inr k)) *
        MvPolynomial.rename Sum.inl qInl := by
  intro sqTerm cA cB cVar cDiag cR22 cVarTh sosPoly aUnit qInl
  refine MvPolynomial.funext fun v ↦ ?_
  let prodCoeff (gx : Option (Fin 9) → ℝ) (gθ : Option (Fin 3) → ℝ) :
      SparseBasisIdx 9 3 → ℝ := fun u ↦ gθ u.2 * gx u.1
  have heval_prod : ∀ (gx : Option (Fin 9) → ℝ) (gθ : Option (Fin 3) → ℝ),
      MvPolynomial.eval v (linForm (prodCoeff gx gθ)) =
        (∑ oR : Option (Fin 9), gx oR * Option.elim oR 1 (fun a ↦ v (Sum.inl a))) *
          (∑ oθ : Option (Fin 3), gθ oθ * Option.elim oθ 1 (fun i ↦ v (Sum.inr i))) :=
    fun gx gθ ↦ by
      rw [eval_linForm, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun oR _ ↦ Finset.sum_congr rfl fun oθ _ ↦ ?_
      dsimp only [prodCoeff]; ring
  have hsum9 : ∀ f : Fin 9 → ℝ, (∑ a : Fin 9, f a) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := fun f ↦ by
    calc (∑ a : Fin 9, f a)
        = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) := by
            simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
      _ = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by ring
  have hLF_cA : ∀ k s, MvPolynomial.eval v (linForm (cA k s)) =
      (1 + s * v (Sum.inr k)) * (1 + (-v (Sum.inl 0) - v (Sum.inl 4)) / 2) := fun k s ↦ by
    have h1 := heval_prod
      (fun oR ↦ match oR with | none => 1 | some a => if a = 0 ∨ a = 4 then -1 / 2 else 0)
      (fun oθ ↦ match oθ with | none => 1 | some j => if j = k then s else 0)
    change MvPolynomial.eval v (linForm (cA k s)) = _ at h1
    rw [h1, Fintype.sum_option, Fintype.sum_option, hsum9, Fin.sum_univ_three]
    fin_cases k <;> simp <;> ring
  have hLF_cB : ∀ k s, MvPolynomial.eval v (linForm (cB k s)) =
      (1 + s * v (Sum.inr k)) * (1 - (-v (Sum.inl 0) - v (Sum.inl 4)) / 2) := fun k s ↦ by
    have h1 := heval_prod
      (fun oR ↦ match oR with | none => 1 | some a => if a = 0 ∨ a = 4 then 1 / 2 else 0)
      (fun oθ ↦ match oθ with | none => 1 | some j => if j = k then s else 0)
    change MvPolynomial.eval v (linForm (cB k s)) = _ at h1
    rw [h1, Fintype.sum_option, Fintype.sum_option, hsum9, Fin.sum_univ_three]
    fin_cases k <;> simp <;> ring
  have hLF_cVar : ∀ a, MvPolynomial.eval v (linForm (cVar a)) = v (Sum.inl a) := fun a ↦ by
    have h1 := heval_prod
      (fun oR ↦ match oR with | none => 0 | some b => if b = a then 1 else 0)
      (fun oθ ↦ match oθ with | none => 1 | some _ => 0)
    change MvPolynomial.eval v (linForm (cVar a)) = _ at h1
    rw [h1, Fintype.sum_option, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd (Finset.mem_univ a) h)]
    simp
  have hLF_cDiag : MvPolynomial.eval v (linForm cDiag) = v (Sum.inl 0) - v (Sum.inl 4) := by
    have h1 := heval_prod
      (fun oR ↦ match oR with | none => 0 | some a => if a = 0 then 1 else if a = 4 then -1 else 0)
      (fun oθ ↦ match oθ with | none => 1 | some _ => 0)
    change MvPolynomial.eval v (linForm cDiag) = _ at h1
    rw [h1, Fintype.sum_option, Fintype.sum_option, hsum9]
    simp; ring
  have hLF_cR22 : ∀ k, MvPolynomial.eval v (linForm (cR22 k)) =
      (1 + v (Sum.inr k)) * (v (Sum.inl 8) - 1) := fun k ↦ by
    have h1 := heval_prod
      (fun oR ↦ match oR with | none => -1 | some a => if a = 8 then 1 else 0)
      (fun oθ ↦ match oθ with | none => 1 | some j => if j = k then 1 else 0)
    change MvPolynomial.eval v (linForm (cR22 k)) = _ at h1
    rw [h1, Fintype.sum_option, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    rw [Finset.sum_eq_single (8 : Fin 9) (fun b _ hb ↦ by simp [hb])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp; ring
  have hLF_cVarTh : ∀ a k, MvPolynomial.eval v (linForm (cVarTh a k)) =
      (1 + v (Sum.inr k)) * v (Sum.inl a) := fun a k ↦ by
    have h1 := heval_prod
      (fun oR ↦ match oR with | none => 0 | some b => if b = a then 1 else 0)
      (fun oθ ↦ match oθ with | none => 1 | some j => if j = k then 1 else 0)
    change MvPolynomial.eval v (linForm (cVarTh a k)) = _ at h1
    rw [h1, Fintype.sum_option, Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp; ring
  have hobj_eval : MvPolynomial.eval v (synthTLS.toSemialgebraicPOP.obj - 1) =
      ((1 + v (Sum.inr 0)) / 2 * (((v (Sum.inl 0) + 1) ^ 2 + v (Sum.inl 1) ^ 2 +
          v (Sum.inl 2) ^ 2 + v (Sum.inl 3) ^ 2 + (v (Sum.inl 4) + 1) ^ 2 + v (Sum.inl 5) ^ 2 +
          v (Sum.inl 6) ^ 2 + v (Sum.inl 7) ^ 2 + (v (Sum.inl 8) - 1) ^ 2) / 4) +
        (1 - v (Sum.inr 0)) / 2) +
      ((1 + v (Sum.inr 1)) / 2 * (((v (Sum.inl 0) + 1) ^ 2 + v (Sum.inl 1) ^ 2 +
          v (Sum.inl 2) ^ 2 + v (Sum.inl 3) ^ 2 + (v (Sum.inl 4) + 1) ^ 2 + v (Sum.inl 5) ^ 2 +
          v (Sum.inl 6) ^ 2 + v (Sum.inl 7) ^ 2 + (v (Sum.inl 8) - 1) ^ 2) / 4) +
        (1 - v (Sum.inr 1)) / 2) +
      ((1 + v (Sum.inr 2)) / 2 * (((v (Sum.inl 0) - 1) ^ 2 + v (Sum.inl 1) ^ 2 +
          v (Sum.inl 2) ^ 2 + v (Sum.inl 3) ^ 2 + (v (Sum.inl 4) - 1) ^ 2 + v (Sum.inl 5) ^ 2 +
          v (Sum.inl 6) ^ 2 + v (Sum.inl 7) ^ 2 + (v (Sum.inl 8) - 1) ^ 2) / 4) +
        (1 - v (Sum.inr 2)) / 2) - 1 := by
    simp only [map_sub, map_one, synthTLS, singleRotAvg3DTLS_def,
      PolyTLSProblem.toSemialgebraicPOP_def, Fin.sum_univ_three, synthMeas, synthBeta, synthTrueRot,
      synthOutlierRot, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      MvPolynomial.eval_rename, Function.comp_def, eval_so3ChordalSqPoly, matFrobSq_apply,
      so3VecEquiv_symm_apply, so3ColIdx_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.diagonal_apply, Matrix.one_apply, map_zero, add_zero]
    norm_num; ring
  have heq0 : MvPolynomial.eval v (synthTLS.toSemialgebraicPOP.eqCon (Sum.inl 0)) =
      1 - v (Sum.inl 0) ^ 2 - v (Sum.inl 1) ^ 2 - v (Sum.inl 2) ^ 2 := by
    rw [PolyTLSProblem.toSemialgebraicPOP_eqCon_inl]
    simp only [synthTLS, singleRotAvg3DTLS_def]
    rw [MvPolynomial.eval_rename, show (0 : Fin 15) = ⟨(0 : Fin 3).1, by omega⟩ from rfl,
      eval_so3EqPoly_unit]
    simp [Fin.sum_univ_three, so3ColIdx_def]; ring
  have heq1 : MvPolynomial.eval v (synthTLS.toSemialgebraicPOP.eqCon (Sum.inl 1)) =
      1 - v (Sum.inl 3) ^ 2 - v (Sum.inl 4) ^ 2 - v (Sum.inl 5) ^ 2 := by
    rw [PolyTLSProblem.toSemialgebraicPOP_eqCon_inl]
    simp only [synthTLS, singleRotAvg3DTLS_def]
    rw [MvPolynomial.eval_rename, show (1 : Fin 15) = ⟨(1 : Fin 3).1, by omega⟩ from rfl,
      eval_so3EqPoly_unit]
    simp [Fin.sum_univ_three, so3ColIdx_def]; ring
  have heq_inr : ∀ k : Fin 3,
      MvPolynomial.eval v (synthTLS.toSemialgebraicPOP.eqCon (Sum.inr k)) =
        v (Sum.inr k) ^ 2 - 1 := fun k ↦ by simp
  rw [hobj_eval]
  dsimp only [sosPoly, aUnit, qInl, sqTerm]
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, hLF_cA, hLF_cB,
    hLF_cVar, hLF_cDiag, hLF_cR22, hLF_cVarTh, Fin.sum_univ_three, heq0, heq1, heq_inr,
    MvPolynomial.eval_rename, Function.comp_def, map_sub, map_one, MvPolynomial.eval_X]
  have hid := synthTLS_scalar_identity (v (Sum.inl 0)) (v (Sum.inl 1)) (v (Sum.inl 2))
    (v (Sum.inl 3)) (v (Sum.inl 4)) (v (Sum.inl 5)) (v (Sum.inl 6)) (v (Sum.inl 7))
    (v (Sum.inl 8)) (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2))
  apply eq_of_sub_eq_zero
  refine Eq.trans ?_ (sub_eq_zero.mpr hid)
  ring

/-- Exact optimal value and exact `(SSR)` theorem for `synthTLS`
(`popInf = ssrSDP.primalOptVal = 1`). -/
theorem synthTLS_optVal_and_ssr_exact :
    synthTLS.toSemialgebraicPOP.popInf = (1 : EReal) ∧
      synthProb.optVal tlsCost = (1 : EReal) ∧
      synthTLS.ssrSDP.primalOptVal = (1 : EReal) ∧
      synthTLS.toSemialgebraicPOP.IsGlobalMinimizer (Sum.elim synthXStar synthThetaStar) ∧
      synthTLS.ssrSDP.IsPrimalOptimal (synthTLS.ssrLift synthXStar synthThetaStar) := by
  have hQ := (singleRotAvg3D_expressible_and_archimedean synthMeas synthBeta).2.2.2.1
  have hobj_star : synthTLS.binaryObjective synthXStar synthThetaStar = 1 := by
    simp only [synthTLS, singleRotAvg3DTLS_def, PolyTLSProblem.binaryObjective_apply,
      Fin.sum_univ_three, synthMeas, synthBeta, synthTrueRot, synthOutlierRot, synthXStar,
      synthThetaStar, eval_so3ChordalSqPoly, LinearEquiv.symm_apply_apply, matFrobSq_apply,
      Matrix.diagonal_apply, map_zero, add_zero]
    norm_num
  have hpop_star :
      Sum.elim synthXStar synthThetaStar ∈ synthTLS.toSemialgebraicPOP.popFeasibleSet :=
    synthTLS.mem_popFeasibleSet_toSemialgebraicPOP_iff.mpr synthXStar_thetaStar_mem
  have hlift_mem : synthTLS.ssrLift synthXStar synthThetaStar ∈ synthTLS.ssrSDP.spectrahedron :=
    synthTLS.ssrLift_mem_spectrahedron hQ synthXStar_thetaStar_mem
  have hprimal_le_1 : synthTLS.ssrSDP.primalOptVal ≤ (1 : EReal) := by
    calc synthTLS.ssrSDP.primalOptVal ≤
          (synthTLS.ssrSDP.primalObj (synthTLS.ssrLift synthXStar synthThetaStar) : EReal) :=
        MultiBlockSDP.primalOptVal_le_of_mem_spectrahedron hlift_mem
      _ = (1 : EReal) := by rw [synthTLS.primalObj_ssrLift hQ, hobj_star]; rfl
  have h1_le_primal : (1 : EReal) ≤ synthTLS.ssrSDP.primalOptVal := by
    rw [MultiBlockSDP.primalOptVal_def, ProperCone.primalOptVal_def]
    refine le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun X hX ↦ ?_
    have hX' : X ∈ synthTLS.ssrSDP.spectrahedron := by rwa [MultiBlockSDP.spectrahedron_def]
    obtain ⟨hpsd, hcons, _, _⟩ := PolyTLSProblem.mem_spectrahedron_ssrSDP_iff.mp hX'
    apply EReal.coe_le_coe_iff.mpr
    rw [← MultiBlockSDP.primalObj_apply, synthTLS.ssrSDP_primalObj_apply]
    have hge1 : 0 ≤ inner ℝ (sparsePolyMatrix 9 3 (synthTLS.toSemialgebraicPOP.obj - 1))
        (X.ofLp none) := by
      rw [synthTLS_poly_identity, inner_sparsePolyMatrix_add, inner_sparsePolyMatrix_add]
      have ha_deg : (MvPolynomial.C (1 / 8 : ℝ) * (1 - MvPolynomial.X 0 - MvPolynomial.X 1 -
          MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ)).totalDegree ≤ 2 := by
        calc _ ≤ (1 - MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2 :
            MvPolynomial (Fin 3) ℝ).totalDegree := by
              refine (MvPolynomial.totalDegree_mul _ _).trans ?_
              rw [MvPolynomial.totalDegree_C, zero_add]
          _ ≤ 2 := by
              refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
              refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
              exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
      have hq_deg : (MvPolynomial.C (-1 / 16 : ℝ) *
          ((MvPolynomial.X 0 + MvPolynomial.X 4 + 1) ^ 2 +
            MvPolynomial.X 6 ^ 2 + MvPolynomial.X 7 ^ 2 + (MvPolynomial.X 8 - 1) ^ 2 +
            MvPolynomial.C 3 : MvPolynomial (Fin 9) ℝ)).totalDegree ≤ 2 := by
        calc _ ≤ ((MvPolynomial.X 0 + MvPolynomial.X 4 + 1) ^ 2 + MvPolynomial.X 6 ^ 2 +
            MvPolynomial.X 7 ^ 2 + (MvPolynomial.X 8 - 1) ^ 2 +
            MvPolynomial.C 3 : MvPolynomial (Fin 9) ℝ).totalDegree := by
              refine (MvPolynomial.totalDegree_mul _ _).trans ?_
              rw [MvPolynomial.totalDegree_C, zero_add]
          _ ≤ 2 := by
              have hd : ∀ (p q : MvPolynomial (Fin 9) ℝ), p.totalDegree ≤ 2 → q.totalDegree ≤ 2 →
                  (p + q).totalDegree ≤ 2 := fun p q hp hq ↦
                (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)
              have hsq : ∀ (p : MvPolynomial (Fin 9) ℝ),
                  p.totalDegree ≤ 1 → (p ^ 2).totalDegree ≤ 2 :=
                fun p hp ↦ (MvPolynomial.totalDegree_pow p 2).trans (by omega)
              refine hd _ _ (hd _ _ (hd _ _ (hd _ _ (hsq _ ?_) (hsq _ (by simp)))
                (hsq _ (by simp))) (hsq _ ?_)) (by simp)
              · exact (MvPolynomial.totalDegree_add _ _).trans
                  (max_le ((MvPolynomial.totalDegree_add _ _).trans
                    (max_le (by simp) (by simp))) (by simp))
              · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
      have h0 : inner ℝ (sparsePolyMatrix 9 3
          ((synthTLS.toSemialgebraicPOP.eqCon (Sum.inl 0) +
            synthTLS.toSemialgebraicPOP.eqCon (Sum.inl 1)) *
            MvPolynomial.rename Sum.inr (MvPolynomial.C (1 / 8 : ℝ) *
              (1 - MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2))))
          (X.ofLp none) = 0 := by
        rw [add_mul, inner_sparsePolyMatrix_add,
          inner_sparsePolyMatrix_eqConstraint_inl_mul_rename_inr_eq_zero hX' 0
            (by simpa [synthTLS, singleRotAvg3DTLS_def] using (totalDegree_so3EqPoly 0).le) ha_deg,
          inner_sparsePolyMatrix_eqConstraint_inl_mul_rename_inr_eq_zero hX' 1
            (by simpa [synthTLS, singleRotAvg3DTLS_def] using (totalDegree_so3EqPoly 1).le) ha_deg,
          add_zero]
      have h1 : inner ℝ (sparsePolyMatrix 9 3
          ((∑ k : Fin 3, synthTLS.toSemialgebraicPOP.eqCon (Sum.inr k)) *
            MvPolynomial.rename Sum.inl (MvPolynomial.C (-1 / 16 : ℝ) *
              ((MvPolynomial.X 0 + MvPolynomial.X 4 + 1) ^ 2 + MvPolynomial.X 6 ^ 2 +
                MvPolynomial.X 7 ^ 2 + (MvPolynomial.X 8 - 1) ^ 2 + MvPolynomial.C 3))))
          (X.ofLp none) = 0 := by
        rw [Finset.sum_mul, inner_sparsePolyMatrix_sum]
        exact Finset.sum_eq_zero fun k _ ↦
          inner_sparsePolyMatrix_eqConstraint_inr_mul_rename_eq_zero hX' k hq_deg
      have hsq_term : ∀ (w : ℝ) (c : SparseBasisIdx 9 3 → ℝ), 0 ≤ w →
          0 ≤ inner ℝ (sparsePolyMatrix 9 3 (MvPolynomial.C w * linForm c ^ 2)) (X.ofLp none) :=
        fun w c hw ↦ by
          rw [inner_sparsePolyMatrix_smul]
          exact mul_nonneg hw (inner_sparsePolyMatrix_sq_nonneg (hpsd none) hcons c)
      rw [h0, h1, add_zero, add_zero]
      simp only [inner_sparsePolyMatrix_add, inner_sparsePolyMatrix_sum]
      refine add_nonneg ?_ (Finset.sum_nonneg fun k _ ↦
        add_nonneg (add_nonneg (hsq_term _ _ (by norm_num)) (hsq_term _ _ (by norm_num)))
          (hsq_term _ _ (by norm_num)))
      iterate 10 refine add_nonneg ?_ (hsq_term _ _ (by norm_num))
      exact hsq_term _ _ (by norm_num)
    rw [inner_sparsePolyMatrix_sub, inner_sparsePolyMatrix_one hcons] at hge1
    linarith
  have hssr_eq : synthTLS.ssrSDP.primalOptVal = (1 : EReal) :=
    le_antisymm hprimal_le_1 h1_le_primal
  have hopt_le_1 : synthTLS.toSemialgebraicPOP.popInf ≤ (1 : EReal) := by
    calc synthTLS.toSemialgebraicPOP.popInf ≤
          (MvPolynomial.eval (Sum.elim synthXStar synthThetaStar) synthTLS.toSemialgebraicPOP.obj :
            EReal) := SemialgebraicPOP.popInf_le_of_mem hpop_star
      _ = (1 : EReal) := by rw [synthTLS.eval_toSemialgebraicPOP_obj, hobj_star]; rfl
  have h1_le_opt : (1 : EReal) ≤ synthTLS.toSemialgebraicPOP.popInf :=
    hssr_eq ▸ synthTLS.ssrSDP_primalOptVal_le_optVal hQ
  have hopt_eq : synthTLS.toSemialgebraicPOP.popInf = (1 : EReal) := le_antisymm hopt_le_1 h1_le_opt
  have hprob_eq : synthProb.optVal tlsCost = (1 : EReal) :=
    (singleRotAvg3D_expressible_and_archimedean synthMeas synthBeta).2.2.1.trans hopt_eq
  have hmin : synthTLS.toSemialgebraicPOP.IsGlobalMinimizer (Sum.elim synthXStar synthThetaStar) :=
    SemialgebraicPOP.isGlobalMinimizer_iff_popInf_eq.mpr
      ⟨hpop_star, by rw [hopt_eq, synthTLS.eval_toSemialgebraicPOP_obj, hobj_star]; rfl⟩
  exact ⟨hopt_eq, hprob_eq, hssr_eq, hmin,
    ((synthTLS.ssrSDP_rank_one_solutions hQ (hssr_eq.trans hopt_eq.symm)).1
      synthXStar synthThetaStar hmin).1⟩

private def slaterRots : Fin 10 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  | 1 => Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]]
  | 2 => Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]]
  | 3 => Matrix.of ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]]
  | 4 => Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]]
  | 5 => Matrix.of ![![-1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  | 6 => Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]]
  | 7 => Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]]
  | 8 => Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
  | 9 => Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

private def slaterThetas : Fin 4 → Fin 3 → ℝ
  | 0 => ![1, 1, 1]
  | 1 => ![-1, 1, 1]
  | 2 => ![1, -1, 1]
  | 3 => ![1, 1, -1]

private lemma slaterRots_mem_so3 (m : Fin 10) :
    slaterRots m ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, by fin_cases m <;> simp [slaterRots, Matrix.det_fin_three]⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases m <;> norm_num [slaterRots]

private lemma slater_pair_mem (m : Fin 10) (t : Fin 4) :
    (so3VecEquiv (slaterRots m), slaterThetas t) ∈ synthTLS.binaryFeasibleSet := by
  rw [PolyTLSProblem.mem_binaryFeasibleSet_iff, PolyTLSProblem.mem_domain_iff]
  refine ⟨⟨fun k ↦ ?_, fun j ↦ Fin.elim0 j⟩, fun i ↦ ?_⟩
  · simpa [synthTLS, singleRotAvg3DTLS_def] using
      mem_specialOrthogonalGroup_iff_eval_so3EqPoly.mp (slaterRots_mem_so3 m) k
  · fin_cases t <;> fin_cases i <;> simp [slaterThetas]

/-- Primal Slater strict feasibility (`synthTLS.ssrSDP.HasPrimalSlater`) proven via the uniform
barycenter of `40` lifted `(SO(3), {±1}^3)` points (`10` signed permutation rotations `×` `4`
sign patterns). -/
theorem synthTLS_hasPrimalSlater : synthTLS.ssrSDP.HasPrimalSlater := by
  have hQ := (singleRotAvg3D_expressible_and_archimedean synthMeas synthBeta).2.2.2.1
  let Xsl : PiLp 2 fun b ↦ Matrix.SymmFrobenius (synthTLS.SsrBlockIdx b) :=
    (1 / 40 : ℝ) • ∑ p : Fin 10 × Fin 4,
      synthTLS.ssrLift (so3VecEquiv (slaterRots p.1)) (slaterThetas p.2)
  refine synthTLS.ssrSDP.hasPrimalSlater_iff_posDef.mpr ⟨Xsl, fun b ↦ ?_, ?_⟩
  · rcases b with _ | j
    swap
    · exact Fin.elim0 j
    let M : Matrix (SparseBasisIdx 9 3) (SparseBasisIdx 9 3) ℝ := (Xsl.ofLp none).toMatrix
    have hM_def : M = (1 / 40 : ℝ) • ∑ p : Fin 10 × Fin 4,
        sparseMomentMatrix (so3VecEquiv (slaterRots p.1)) (slaterThetas p.2) := by
      dsimp only [M, Xsl]
      change ((WithLp.toLp 2 (fun b ↦ (1 / 40 : ℝ) • (∑ p : Fin 10 × Fin 4,
        synthTLS.ssrLift (so3VecEquiv (slaterRots p.1)) (slaterThetas p.2)).ofLp b)).ofLp
          none).toMatrix = _
      rw [WithLp.ofLp_toLp, map_smul]
      congr 1
      have hsum_ofLp : (∑ p : Fin 10 × Fin 4,
          synthTLS.ssrLift (so3VecEquiv (slaterRots p.1)) (slaterThetas p.2)).ofLp none =
          ∑ p : Fin 10 × Fin 4,
            (synthTLS.ssrLift (so3VecEquiv (slaterRots p.1)) (slaterThetas p.2)).ofLp none :=
        map_sum (WithLp.linearEquiv 2 ℝ (∀ b, Matrix.SymmFrobenius (synthTLS.SsrBlockIdx b)))
          (fun p : Fin 10 × Fin 4 ↦
            synthTLS.ssrLift (so3VecEquiv (slaterRots p.1)) (slaterThetas p.2)) Finset.univ
          |> fun h ↦ (congrFun h none).trans (Finset.sum_apply none _ _)
      rw [hsum_ofLp, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [PolyTLSProblem.ofLp_ssrLift_none, toMatrix_sparseMomentSymm]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Xsl.ofLp none).isHermitian_toMatrix
      fun w hw ↦ ?_
    have hquad : star w ⬝ᵥ (M.mulVec w) = (1 / 40 : ℝ) * ∑ p : Fin 10 × Fin 4,
        (∑ u : SparseBasisIdx 9 3,
          w u * sparseBasisVec (so3VecEquiv (slaterRots p.1)) (slaterThetas p.2) u) ^ 2 := by
      rw [hM_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [sparseMomentMatrix_def, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec,
        star_trivial, Finset.mul_sum, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    change 0 < star w ⬝ᵥ (M.mulVec w)
    rw [hquad]
    have hsum_nn : 0 ≤ ∑ p : Fin 10 × Fin 4,
        (∑ u : SparseBasisIdx 9 3,
          w u * sparseBasisVec (so3VecEquiv (slaterRots p.1)) (slaterThetas p.2) u) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases lt_or_eq_of_le hsum_nn with hpos | h0
    · exact mul_pos (by norm_num) hpos
    · exfalso; apply hw; ext u
      have hsq0 : ∀ p : Fin 10 × Fin 4,
          ∑ idx : SparseBasisIdx 9 3, w idx *
            sparseBasisVec (so3VecEquiv (slaterRots p.1)) (slaterThetas p.2) idx = 0 :=
        fun p ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ ↦ sq_nonneg _)).mp h0.symm p (Finset.mem_univ p))
      let row (m : Fin 10) (oθ : Option (Fin 3)) : ℝ :=
        ∑ oR : Option (Fin 9), w (oR, oθ) * Option.elim oR 1 (so3VecEquiv (slaterRots m))
      have hrow_term (m : Fin 10) (t : Fin 4) (oθ : Option (Fin 3)) :
          (∑ oR : Option (Fin 9),
            w (oR, oθ) * sparseBasisVec (so3VecEquiv (slaterRots m)) (slaterThetas t) (oR, oθ)) =
          Option.elim oθ 1 (slaterThetas t) * row m oθ := by
        simp only [row, sparseBasisVec_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun oR _ ↦ by ring
      have hθ0 : ∀ m t, row m none + slaterThetas t 0 * row m (some 0) +
          slaterThetas t 1 * row m (some 1) + slaterThetas t 2 * row m (some 2) = 0 := by
        intro m t
        have hm := hsq0 (m, t)
        rw [Fintype.sum_prod_type_right, Fintype.sum_option, Fin.sum_univ_three] at hm
        simp only [hrow_term, Option.elim_none, Option.elim_some, one_mul] at hm
        linarith only [hm]
      have hrow0 : ∀ (m : Fin 10) (oθ : Option (Fin 3)), row m oθ = 0 := fun m oθ ↦ by
        have ht0 := hθ0 m 0; have ht1 := hθ0 m 1; have ht2 := hθ0 m 2; have ht3 := hθ0 m 3
        simp only [slaterThetas, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          at ht0 ht1 ht2 ht3
        rcases oθ with _ | j
        · linarith only [ht0, ht1, ht2, ht3]
        · fin_cases j
          · change row m (some 0) = 0; linarith only [ht0, ht1, ht2, ht3]
          · change row m (some 1) = 0; linarith only [ht0, ht1, ht2, ht3]
          · change row m (some 2) = 0; linarith only [ht0, ht1, ht2, ht3]
      have hw0 : ∀ oθ : Option (Fin 3), ∀ oR : Option (Fin 9), w (oR, oθ) = 0 := fun oθ oR ↦ by
        have hm (m : Fin 10) : w (none, oθ) +
            ∑ a : Fin 9, w (some a, oθ) * so3VecEquiv (slaterRots m) a = 0 := by
          have h := hrow0 m oθ
          simpa [row, Fintype.sum_option] using h
        let e : Fin 3 × Fin 3 ≃ Fin 9 :=
          { toFun p := so3ColIdx p.1 p.2
            invFun a := (⟨a.1 / 3, by omega⟩, ⟨a.1 % 3, by omega⟩)
            left_inv p := by ext <;> simp [so3ColIdx_def]; omega
            right_inv a := by ext; simp [so3ColIdx_def]; omega }
        have hm' (m : Fin 10) : w (none, oθ) +
            ∑ p : Fin 3 × Fin 3,
              w (some (so3ColIdx p.1 p.2), oθ) * slaterRots m p.2 p.1 = 0 := by
          have h := hm m
          rw [← Equiv.sum_comp e (fun a ↦ w (some a, oθ) * so3VecEquiv (slaterRots m) a)] at h
          simpa [e, so3VecEquiv_so3ColIdx] using h
        have h0 := hm' 0; have h1 := hm' 1; have h2 := hm' 2; have h3 := hm' 3
        have h4 := hm' 4; have h5 := hm' 5; have h6 := hm' 6; have h7 := hm' 7
        have h8 := hm' 8; have h9 := hm' 9
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three, so3ColIdx_def, slaterRots,
          Matrix.of_apply] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
        norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
        have hnone : w (none, oθ) = 0 := by linarith only [h0, h1, h2, h3]
        have ha0 : w (some 0, oθ) = 0 := by linarith only [h0, h1, h2, h3]
        have ha4 : w (some 4, oθ) = 0 := by linarith only [h0, h1, h2, h3]
        have ha8 : w (some 8, oθ) = 0 := by linarith only [h0, h1, h2, h3]
        have ha5 : w (some 5, oθ) = 0 := by linarith only [hnone, ha0, h4, h5]
        have ha7 : w (some 7, oθ) = 0 := by linarith only [hnone, ha0, h4, h5]
        have ha1 : w (some 1, oθ) = 0 := by linarith only [hnone, ha8, h6, h7]
        have ha3 : w (some 3, oθ) = 0 := by linarith only [hnone, ha8, h6, h7]
        have ha6 : w (some 6, oθ) = 0 := by linarith only [hnone, ha1, ha5, h8]
        have ha2 : w (some 2, oθ) = 0 := by linarith only [hnone, ha3, ha7, h9]
        rcases oR with _ | a
        · exact hnone
        · fin_cases a <;>
            (first | exact ha0 | exact ha1 | exact ha2 | exact ha3 | exact ha4 |
              exact ha5 | exact ha6 | exact ha7 | exact ha8)
      exact hw0 u.2 u.1
  · rw [map_smul, map_sum]
    have hterm : ∀ p : Fin 10 × Fin 4,
        synthTLS.ssrSDP.primalMap (synthTLS.ssrLift (so3VecEquiv (slaterRots p.1))
          (slaterThetas p.2)) = synthTLS.ssrSDP.rhs := fun p ↦
      (MultiBlockSDP.mem_spectrahedron_iff.mp
        (synthTLS.ssrLift_mem_spectrahedron hQ (slater_pair_mem p.1 p.2))).2
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      show (1 / 40 : ℝ) * ((10 * 4 : ℕ) : ℝ) = 1 by norm_num, one_smul]

/-- Linearly independent two-block SDP wrapping `ProperCone.twoBlockDiagZeroMap` with surjective
`primalMap` and KKT optimality at `(xOpt, yOpt, sOpt)` (`dualOptVal = primalOptVal = 7`). -/
noncomputable def twoBlockWitnessSDP : MultiBlockSDP (Fin 2) (fun _ : Fin 2 ↦ Fin 2) 2 where
  cost := WithLp.toLp 2 ![Matrix.SymmFrobenius.symmSingle 0 0 + Matrix.SymmFrobenius.symmSingle 1 1,
    (3 : ℝ) • Matrix.SymmFrobenius.symmSingle 0 0 + (2 : ℝ) • Matrix.SymmFrobenius.symmSingle 1 1]
  constraint j := WithLp.toLp 2 (Pi.single j (Matrix.SymmFrobenius.symmSingle 0 0))
  rhs := !₂[1, 2]

/-- `twoBlockWitnessSDP.primalMap` equals `ProperCone.twoBlockDiagZeroMap` and is surjective. -/
theorem twoBlockWitnessSDP_primalMap_surjective :
    Function.Surjective twoBlockWitnessSDP.primalMap := by
  have heq : twoBlockWitnessSDP.primalMap = ProperCone.twoBlockDiagZeroMap := by
    ext X j
    rw [MultiBlockSDP.ofLp_primalMap_apply, ProperCone.twoBlockDiagZeroMap_apply]
    fin_cases j <;> simp [twoBlockWitnessSDP, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.SymmFrobenius.inner_symmSingle_self_left]
  intro y
  refine ⟨WithLp.toLp 2 fun b ↦ y.ofLp b • Matrix.SymmFrobenius.symmSingle 0 0, ?_⟩
  rw [heq, ProperCone.twoBlockDiagZeroMap_apply]
  ext j; fin_cases j <;> simp

/-- **End-to-End Non-Degenerate `SO(3)` Synthesis**: unites polynomial expressibility,
Archimedeanness, bounded primal trace, primal Slater strict feasibility, exact `(SSR)`
optimality and strong duality, rank-one rounding recovery, Rayleigh dual lower bounds, `(CSSR)`
cone assembly, `STRIDE` global convergence and one-step optimality certification, and `ADMM+`
fixed-point KKT equivalence on concrete non-degenerate SDPs under standard Lean axioms. -/
theorem synth_end_to_end :
    let M := PolyTLSProblem.ssrTraceBoundSq 3 3 Fin.elim0
    let XStar := synthTLS.ssrLift synthXStar synthThetaStar
    synthProb.domain = synthTLS.domain ∧
      IsPolyExpressibleRobust synthProb ∧
      synthTLS.IsQuadraticConstrained ∧
      synthTLS.toSemialgebraicPOP.IsArchimedean ∧
      synthTLS.SatisfiesTraceBounds M ∧
      synthTLS.ssrSDP.HasPrimalSlater ∧
      synthTLS.ssrSDP.primalOptVal = (1 : EReal) ∧
      synthTLS.ssrSDP.dualOptVal = (1 : EReal) ∧
      synthTLS.toSemialgebraicPOP.popInf = (1 : EReal) ∧
      synthTLS.ssrSDP.IsPrimalOptimal XStar ∧
      (XStar.ofLp none).toMatrix.rank = 1 ∧
      roundSparseVec (fun x ↦ x) (sparseBasisVec synthXStar synthThetaStar) =
        (synthXStar, synthThetaStar) ∧
      relSuboptimality synthTLS.ssrSDP.primalOptVal.toReal
        (synthTLS.binaryObjective synthXStar synthThetaStar) = 0 ∧
      synthTLS.cssrSDP.primalOptVal ≤ synthTLS.ssrSDP.primalOptVal ∧
      (∀ S_c ∈ ProperCone.multiBlockPsdCone synthTLS.CssrBlockIdx,
        synthTLS.cssrAssembleDual S_c ∈ ProperCone.multiBlockPsdCone synthTLS.SsrBlockIdx) ∧
      (∃ yStar : EuclideanSpace ℝ (Fin synthTLS.ssrConstraintCount),
        synthTLS.ssrSDP.IsDualOptimal yStar ∧ synthTLS.ssrSDP.dualObj yStar = 1 ∧
        (synthTLS.ssrDualLowerBound M yStar : EReal) ≤ synthTLS.toSemialgebraicPOP.popInf) ∧
      (∀ {ε : ℝ} (_ : 0 < ε) {σ : ℕ → ℝ} (_ : ∀ k, 0 < σ k) (_ : Monotone σ)
          {X S : ℕ → PiLp 2 fun b ↦ Matrix.SymmFrobenius (synthTLS.SsrBlockIdx b)}
          {y : ℕ → EuclideanSpace ℝ (Fin synthTLS.ssrConstraintCount)},
          synthTLS.ssrSDP.IsStrideTrajectory ε σ X y S →
            Filter.Tendsto (fun k ↦ synthTLS.ssrSDP.primalObj (X k)) Filter.atTop (𝓝 1)) ∧
      (∀ {σ₀ ε : ℝ}, 0 < σ₀ → 0 < ε →
        ∀ {y₁ : EuclideanSpace ℝ (Fin synthTLS.ssrConstraintCount)}
          {S₁ : PiLp 2 fun b ↦ Matrix.SymmFrobenius (synthTLS.SsrBlockIdx b)},
          synthTLS.ssrSDP.IsProjKKT (XStar - σ₀ • synthTLS.ssrSDP.cost)
            (synthTLS.ssrSDP.pgdStep σ₀ XStar) y₁ S₁ →
          ∀ XCand, synthTLS.ssrSDP.strideAcceptReject ε
            (synthTLS.ssrSDP.pgdStep σ₀ XStar) XCand = XStar ∧
            synthTLS.ssrSDP.maxKKTResidual XStar (σ₀⁻¹ • y₁) (σ₀⁻¹ • S₁) = 0) ∧
      (∃ xW sW : PiLp 2 (fun _ : Fin 2 ↦ Matrix.SymmFrobenius (Fin 2)),
        ∃ yW : EuclideanSpace ℝ (Fin 2),
        twoBlockWitnessSDP.IsKKT xW yW sW ∧
        (∀ {σ γ : ℝ}, 0 < σ → γ ∈ Set.Ioo 0 2 →
          twoBlockWitnessSDP.admmPlusXNext twoBlockWitnessSDP_primalMap_surjective σ γ xW sW =
            xW ∧
          twoBlockWitnessSDP.admmPlusSNext twoBlockWitnessSDP_primalMap_surjective σ xW sW =
            sW ∧
          twoBlockWitnessSDP.IsKKT xW (twoBlockWitnessSDP.admmPlusYNext
            twoBlockWitnessSDP_primalMap_surjective σ xW sW) sW)) := by
  intro M XStar
  obtain ⟨hdom, hexp, _, hQ, _, harch⟩ :=
    singleRotAvg3D_expressible_and_archimedean synthMeas synthBeta
  obtain ⟨hopt1, _, hssr1, hmin, hXStar⟩ := synthTLS_optVal_and_ssr_exact
  have hSlater := synthTLS_hasPrimalSlater
  have hdual1 : synthTLS.ssrSDP.dualOptVal = (1 : EReal) :=
    hSlater.dualOptVal_eq_primalOptVal.trans hssr1
  obtain ⟨yStar, hyOpt, hyVal⟩ := hSlater.exists_dualOptimal_of_bot_lt
    (hssr1 ▸ EReal.bot_lt_coe 1)
  have hM := singleRotAvg3DTLS_trace_bounds synthMeas synthBeta
  have hobj_star : synthTLS.binaryObjective synthXStar synthThetaStar = 1 := by
    rw [← synthTLS.eval_toSemialgebraicPOP_obj]
    exact EReal.coe_eq_coe_iff.mp
      ((SemialgebraicPOP.isGlobalMinimizer_iff_popInf_eq.mp hmin).2.symm.trans hopt1)
  refine ⟨hdom, hexp, hQ, harch, hM, hSlater, hssr1, hdual1, hopt1, hXStar, ?_, ?_, ?_,
    synthTLS.cssrSDP_primalOptVal_le_ssrSDP_primalOptVal (by decide) hQ,
    fun _ hS ↦ synthTLS.cssrAssembleDual_mem_cone hS,
    ⟨yStar, hyOpt, EReal.coe_eq_coe_iff.mp (hyVal.trans hssr1),
      synthTLS.ssrDualLowerBound_le_optVal hQ hM yStar⟩,
    fun {ε} hε {σ} hσ_pos hσ_mono {X} {S} {y} htraj ↦ ?_,
    fun {σ₀} {ε} hσ₀ hε {y₁} {S₁} hproj XCand ↦ ?_, ?_⟩
  · rw [PolyTLSProblem.ofLp_ssrLift_none, toMatrix_sparseMomentSymm]
    exact rank_sparseMomentMatrix synthXStar synthThetaStar
  · simpa using synthTLS.roundSparseVec_smul_sparseBasisVec (c := 1) one_ne_zero
      synthXStar_thetaStar_mem rfl
  · rw [hssr1, EReal.toReal_one, hobj_star, relSuboptimality_self]
  · simpa [hssr1] using synthTLS.ssrSDP.stride_global_convergence_toReal hSlater hε hσ_pos hσ_mono
      (hssr1 ▸ EReal.bot_lt_coe 1) htraj
  · obtain ⟨_, hacc, _, hres⟩ := synthTLS.one_step_certification_of_isGlobalMinimizer hQ
      (hssr1.trans hopt1.symm) hmin hσ₀ hε hproj XCand
    exact ⟨hacc, hres⟩
  · obtain ⟨_, _, hxW, hyW, _, _⟩ := ProperCone.twoBlockSlaterWitness
    let e00 : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let xW : PiLp 2 (fun _ : Fin 2 ↦ Matrix.SymmFrobenius (Fin 2)) :=
      WithLp.toLp 2 ![e00, (2 : ℝ) • e00]
    let yW : EuclideanSpace ℝ (Fin 2) := !₂[1, 3]
    let sW : PiLp 2 (fun _ : Fin 2 ↦ Matrix.SymmFrobenius (Fin 2)) :=
      twoBlockWitnessSDP.cost - twoBlockWitnessSDP.primalMap.adjoint yW
    have hkkt : twoBlockWitnessSDP.IsKKT xW yW sW := by
      have hprimal_eq : twoBlockWitnessSDP.primalMap = ProperCone.twoBlockDiagZeroMap := by
        ext X j; rw [MultiBlockSDP.ofLp_primalMap_apply, ProperCone.twoBlockDiagZeroMap_apply]
        fin_cases j <;> simp [twoBlockWitnessSDP, PiLp.inner_apply, Fin.sum_univ_two,
          Matrix.SymmFrobenius.inner_symmSingle_self_left]
      have hSlaterW : twoBlockWitnessSDP.HasPrimalSlater := by
        rw [MultiBlockSDP.hasPrimalSlater_def, hprimal_eq]
        exact ProperCone.twoBlockSlaterWitness.1
      have hdual_eq : twoBlockWitnessSDP.dualOptVal = twoBlockWitnessSDP.primalOptVal :=
        hSlaterW.dualOptVal_eq_primalOptVal
      rw [MultiBlockSDP.isKKT_iff_optimal_and_strong_duality]
      refine ⟨?_, ?_, rfl, hdual_eq.symm⟩
      · rw [MultiBlockSDP.isPrimalOptimal_def, hprimal_eq]; exact hxW
      · rw [MultiBlockSDP.isDualOptimal_def, hprimal_eq]; exact hyW
    refine ⟨xW, sW, yW, hkkt, fun {σ} {γ} hσ hγ ↦ ?_⟩
    have hstep := twoBlockWitnessSDP.admmPlusStep_of_isKKT
      twoBlockWitnessSDP_primalMap_surjective hσ γ hkkt
    rw [MultiBlockSDP.admmPlusStep_apply, Prod.mk.injEq, Prod.mk.injEq] at hstep
    exact ⟨hstep.1, hstep.2.2, hstep.2.1 ▸ hkkt⟩

end EndToEndSynthesis

end Papers.arxiv_2109_03349
