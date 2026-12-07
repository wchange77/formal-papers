module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Xiaoyang Xu, Jay Sarva, Ling
   Liang, Heng Yang, "Fast and Certifiable Trajectory Optimization", arXiv:2406.05846,
   https://arxiv.org/abs/2406.05846. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05846.Defs
public import Papers.arxiv_2406_05846.SgsAdmmAndCertificate

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Trace Upper Bounds for Rank-1 Lifting and Theorem 2 Errata / Repair

Formalizes Appendix B, Theorem 2 (`thm:strom:sgsadmm:existence-rbeta`) of Shucheng Kang,
Xiaoyang Xu, Jay Sarva, Ling Liang, and Heng Yang, *Fast and Certifiable Trajectory Optimization*
(`arXiv:2406.05846`):

1. **Exact Trace Formulas & Box Supremum**: exact trace identities for rank-1 moment and localizing
   matrices, the `ℓ_∞`-box `linfBox`, its compactness, and attainment of the supremum `polyBoxSup`
   of any multivariate polynomial over `linfBox`.
2. **Counterexamples to Literal Theorem 2**: explicit `ChainSparsePOP 1 1` counterexamples under
   standard Lean axioms refuting both the moment and localizing trace bounds stated in Appendix B,
   Theorem 2 for both `R_k > 1` (due to monomials of degree up to `κ` contributing `R_k^(2κ)` rather
   than `R_k^2`, and proof line 25 missing the square on `R_k`) and `0 < R_k < 1` (due to the
   degree-`0` constant monomial contributing `1 > R_k^2`).
3. **Sharp Repaired Theorem 2**: exact degree-by-degree trace bound (attained with equality at the
   box corner `z = (R, …, R)`), unified repaired bounds with `(max 1 R_k)^(2κ)` and
   `(max 1 R_k)^(2(κ - d^g_{k,i}))`, blockwise `repairedTraceBound` on `rankOneLift`, and recovery
   of the paper's literal formulas on the rescaled unit box `R_k = 1`.
-/

public section

namespace Papers.arxiv_2406_05846

open MvPolynomial Optimization.SumOfSquares PaperLib.Optimization.SparseMoments
open scoped Matrix BigOperators

/-! ### 1. Exact Trace Formulas and Polynomial Supremum over an `ℓ_∞`-Box -/

/-- Exact trace of the rank-1 moment matrix `M_k(z) = [z(I_k)]_κ [z(I_k)]_κᵀ`. -/
theorem trace_rankOneMomentMatrix {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ)
    (z : Fin d → ℝ) (k : Fin N) :
    (P.rankOneMomentMatrix κ z k).trace =
      ∑ α : BoundedDegreeIndex (P.cliques k) κ,
        (monomialVec κ (globalProj (P.cliques k) z) α) ^ 2 := by
  rw [ChainSparsePOP.rankOneMomentMatrix_def, Matrix.trace]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp [Matrix.vecMulVec_apply, sq]

/-- Exact trace of the rank-1 localizing matrix
`L_{k,i}(z) = g_{k,i}(z(I_k)) · [z(I_k)]_{κ - d^g_{k,i}} [z(I_k)]_{κ - d^g_{k,i}}ᵀ`. -/
theorem trace_rankOneLocalizingMatrix {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ)
    (z : Fin d → ℝ) (k : Fin N) (i : Fin (P.numIneq k)) :
    (P.rankOneLocalizingMatrix κ z k i).trace =
      MvPolynomial.eval (globalProj (P.cliques k) z) (P.ineq k i) *
        ∑ α : BoundedDegreeIndex (P.cliques k) (κ - polyHalfDegree (P.ineq k i)),
          (monomialVec (κ - polyHalfDegree (P.ineq k i))
            (globalProj (P.cliques k) z) α) ^ 2 := by
  rw [ChainSparsePOP.rankOneLocalizingMatrix_def, Matrix.trace_smul, smul_eq_mul, Matrix.trace]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp [Matrix.vecMulVec_apply, sq]

/-- The closed `ℓ_∞`-box `{w : I → ℝ | ∀ j, |w j| ≤ R}` of radius `R`. -/
def linfBox (I : Type*) (R : ℝ) : Set (I → ℝ) :=
  {w | ∀ j : I, |w j| ≤ R}

/-- Definitional unfolding of `linfBox`. -/
theorem linfBox_def (I : Type*) (R : ℝ) :
    linfBox I R = {w : I → ℝ | ∀ j : I, |w j| ≤ R} := by
  rfl

@[simp]
theorem mem_linfBox_iff {I : Type*} {R : ℝ} {w : I → ℝ} :
    w ∈ linfBox I R ↔ ∀ j : I, |w j| ≤ R := by
  rfl

/-- Every `ℓ_∞`-box `linfBox I R` is compact. -/
theorem isCompact_linfBox (I : Type*) (R : ℝ) : IsCompact (linfBox I R) := by
  have hEq : linfBox I R = Set.univ.pi fun _ : I ↦ Set.Icc (-R) R := by
    ext w
    simp [mem_linfBox_iff, abs_le, Pi.le_def, forall_and]
  rw [hEq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- For `0 ≤ R`, the `ℓ_∞`-box `linfBox I R` is nonempty (it contains `0`). -/
theorem nonempty_linfBox (I : Type*) {R : ℝ} (hR : 0 ≤ R) : (linfBox I R).Nonempty :=
  ⟨fun _ ↦ 0, fun _ ↦ by simpa using hR⟩

/-- Maximum value `max_{‖w‖_∞ ≤ R} g(w)` of a multivariate polynomial `g` on `linfBox I R`. -/
noncomputable def polyBoxSup {I : Type*} (g : MvPolynomial I ℝ) (R : ℝ) : ℝ :=
  sSup ((fun w ↦ MvPolynomial.eval w g) '' linfBox I R)

/-- Definitional unfolding of `polyBoxSup`. -/
theorem polyBoxSup_def {I : Type*} (g : MvPolynomial I ℝ) (R : ℝ) :
    polyBoxSup g R = sSup ((fun w ↦ MvPolynomial.eval w g) '' linfBox I R) := by
  rfl

/-- Any point `w ∈ linfBox I R` satisfies `eval w g ≤ polyBoxSup g R`. -/
theorem eval_le_polyBoxSup {I : Type*} (g : MvPolynomial I ℝ) {R : ℝ}
    {w : I → ℝ} (hw : w ∈ linfBox I R) :
    MvPolynomial.eval w g ≤ polyBoxSup g R := by
  rw [polyBoxSup_def]
  have hCont : Continuous fun v : I → ℝ ↦ MvPolynomial.eval v g := MvPolynomial.continuous_eval g
  have hBdd : BddAbove ((fun v ↦ MvPolynomial.eval v g) '' linfBox I R) :=
    ((isCompact_linfBox I R).image hCont).bddAbove
  exact le_csSup hBdd ⟨w, hw, rfl⟩

/-- For `0 ≤ R`, the supremum `polyBoxSup g R` is attained at some point of `linfBox I R`. -/
theorem exists_eval_eq_polyBoxSup {I : Type*} (g : MvPolynomial I ℝ) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ w ∈ linfBox I R, MvPolynomial.eval w g = polyBoxSup g R := by
  have hCont : Continuous fun v : I → ℝ ↦ MvPolynomial.eval v g := MvPolynomial.continuous_eval g
  obtain ⟨w, hw, hmax⟩ := (isCompact_linfBox I R).exists_isMaxOn (nonempty_linfBox I hR)
    hCont.continuousOn
  refine ⟨w, hw, ?_⟩
  rw [polyBoxSup_def]
  have hGreatest : IsGreatest ((fun v ↦ MvPolynomial.eval v g) '' linfBox I R)
      (MvPolynomial.eval w g) := by
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hmax hv
  exact hGreatest.csSup_eq.symm

/-! ### 2. Private Monomial Bounds and 1-Variable Trace Helpers -/

private lemma abs_monomialVec_le {I : Type*} [Fintype I] {d : ℕ} {w : I → ℝ} {R : ℝ}
    (hw : w ∈ linfBox I R) (α : BoundedDegreeIndex I d) :
    |monomialVec d w α| ≤ R ^ (α.1.sum fun _ e ↦ e) := by
  rw [monomialVec_apply, Finset.abs_prod, Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hw i) _

private lemma monomialVec_sq_le_pow {I : Type*} [Fintype I] {d : ℕ} {w : I → ℝ} {R : ℝ}
    (hw : w ∈ linfBox I R) (α : BoundedDegreeIndex I d) :
    (monomialVec d w α) ^ 2 ≤ R ^ (2 * α.1.sum fun _ e ↦ e) := by
  have habs := abs_monomialVec_le hw α
  calc
    (monomialVec d w α) ^ 2 = |monomialVec d w α| ^ 2 := (sq_abs _).symm
    _ ≤ (R ^ (α.1.sum fun _ e ↦ e)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = R ^ (2 * α.1.sum fun _ e ↦ e) := by rw [← pow_mul, mul_comm]

private lemma monomialVec_const_sq {I : Type*} [Fintype I] (d : ℕ) (R : ℝ)
    (α : BoundedDegreeIndex I d) :
    (monomialVec d (fun _ ↦ R) α) ^ 2 = R ^ (2 * α.1.sum fun _ e ↦ e) := by
  rw [monomialVec_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finset.prod_pow_eq_pow_sum,
    ← pow_mul, mul_comm]

private lemma sum_monomialVec_sq_le_repaired {I : Type*} [Fintype I] (d : ℕ) {w : I → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hw : w ∈ linfBox I R) :
    ∑ α : BoundedDegreeIndex I d, (monomialVec d w α) ^ 2 ≤
      (monomialDim (Fintype.card I) d : ℝ) * (max 1 R) ^ (2 * d) := by
  have h1 : (1 : ℝ) ≤ max 1 R := le_max_left 1 R
  have hRmax : R ≤ max 1 R := le_max_right 1 R
  calc
    ∑ α : BoundedDegreeIndex I d, (monomialVec d w α) ^ 2
        ≤ ∑ α : BoundedDegreeIndex I d, R ^ (2 * α.1.sum fun _ e ↦ e) :=
          Finset.sum_le_sum fun α _ ↦ monomialVec_sq_le_pow hw α
    _ ≤ ∑ α : BoundedDegreeIndex I d, (max 1 R) ^ (2 * d) := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          have hdeg : 2 * (α.1.sum fun _ e ↦ e) ≤ 2 * d := Nat.mul_le_mul_left 2 α.2
          calc
            R ^ (2 * α.1.sum fun _ e ↦ e)
                ≤ (max 1 R) ^ (2 * α.1.sum fun _ e ↦ e) := pow_le_pow_left₀ hR hRmax _
            _ ≤ (max 1 R) ^ (2 * d) := pow_le_pow_right₀ h1 hdeg
    _ = (Fintype.card (BoundedDegreeIndex I d) : ℝ) * (max 1 R) ^ (2 * d) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (monomialDim (Fintype.card I) d : ℝ) * (max 1 R) ^ (2 * d) := by
          rw [card_boundedDegreeIndex, monomialDim_def]

private lemma hasChainSparsity_single_clique :
    HasChainSparsity (fun _ : Fin 1 ↦ (Finset.univ : Finset (Fin 1))) := by
  rw [hasChainSparsity_iff, isCliqueCover_iff, hasChainRunningIntersection_iff]
  refine ⟨by ext x; simp, fun k hk ↦ ?_⟩
  omega

/-- Canonical equivalence between `BoundedDegreeIndex I d` for a 1-element clique `I = {0}` and
`Fin (d + 1)`. -/
private noncomputable def boundedDegreeEquivFin (d : ℕ) :
    BoundedDegreeIndex (Finset.univ : Finset (Fin 1)) d ≃ Fin (d + 1) where
  toFun α := ⟨α.1 ⟨0, Finset.mem_univ 0⟩, Nat.lt_succ_of_le <| by
    have h : (α.1.sum fun _ e ↦ e) ≤ d := α.2
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
    have huniq : (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 1))) =
        {⟨0, Finset.mem_univ 0⟩} := by
      ext ⟨x, hx⟩
      fin_cases x
      simp
    rw [huniq, Finset.sum_singleton] at h
    exact h⟩
  invFun m := ⟨Finsupp.single ⟨0, Finset.mem_univ 0⟩ m.1, by
    rw [Finsupp.degree_single]
    exact Nat.lt_succ_iff.1 m.2⟩
  left_inv α := by
    ext ⟨x, hx⟩
    fin_cases x
    simp
  right_inv m := by
    ext
    simp

private lemma sum_monomialVec_sq_fin1 (d : ℕ) (r : ℝ) :
    ∑ α : BoundedDegreeIndex (Finset.univ : Finset (Fin 1)) d,
        (monomialVec d (fun _ ↦ r) α) ^ 2 =
      ∑ m : Fin (d + 1), r ^ (2 * m.1) := by
  refine Fintype.sum_equiv (boundedDegreeEquivFin d) _ _ fun α ↦ ?_
  rw [monomialVec_const_sq]
  congr 2
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  have huniq : (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 1))) =
      {⟨0, Finset.mem_univ 0⟩} := by
    ext ⟨x, hx⟩
    fin_cases x
    simp
  rw [huniq, Finset.sum_singleton]
  rfl

private noncomputable def momentCounterexamplePOP : ChainSparsePOP 1 1 where
  cliques := fun _ ↦ Finset.univ
  chain := hasChainSparsity_single_clique
  obj := fun _ ↦ 0
  numIneq := fun _ ↦ 0
  ineq := fun _ ↦ Fin.elim0
  numEq := fun _ ↦ 0
  eqCon := fun _ ↦ Fin.elim0

private noncomputable def localizingCounterexamplePoly :
    MvPolynomial ↥(Finset.univ : Finset (Fin 1)) ℝ :=
  1 + (MvPolynomial.X ⟨0, Finset.mem_univ 0⟩) ^ 2

private lemma totalDegree_localizingCounterexamplePoly :
    localizingCounterexamplePoly.totalDegree = 2 := by
  have hle : localizingCounterexamplePoly.totalDegree ≤ 2 := by
    dsimp only [localizingCounterexamplePoly]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · simp
    · calc
        ((MvPolynomial.X ⟨0, Finset.mem_univ 0⟩ :
            MvPolynomial ↥(Finset.univ : Finset (Fin 1)) ℝ) ^ 2).totalDegree
            ≤ 2 * (MvPolynomial.X ⟨0, Finset.mem_univ 0⟩ :
              MvPolynomial ↥(Finset.univ : Finset (Fin 1)) ℝ).totalDegree :=
              MvPolynomial.totalDegree_pow _ 2
        _ = 2 := by simp
  have hge : 2 ≤ localizingCounterexamplePoly.totalDegree := by
    have hcoeff : localizingCounterexamplePoly.coeff
        (Finsupp.single ⟨0, Finset.mem_univ 0⟩ 2) ≠ 0 := by
      have hne : Finsupp.single (⟨0, Finset.mem_univ 0⟩ : ↥(Finset.univ : Finset (Fin 1))) 2 ≠ 0 :=
        Finsupp.single_ne_zero.2 (by decide)
      dsimp only [localizingCounterexamplePoly]
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), zero_add,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      norm_num
    have hmem : Finsupp.single (⟨0, Finset.mem_univ 0⟩ : ↥(Finset.univ : Finset (Fin 1))) 2 ∈
        localizingCounterexamplePoly.support :=
      MvPolynomial.mem_support_iff.2 hcoeff
    have h := MvPolynomial.le_totalDegree hmem
    simpa [Finsupp.sum_single_index] using h
  omega

private lemma polyHalfDegree_localizingCounterexamplePoly :
    polyHalfDegree localizingCounterexamplePoly = 1 := by
  rw [polyHalfDegree_def, totalDegree_localizingCounterexamplePoly]

private lemma eval_localizingCounterexamplePoly (w : ↥(Finset.univ : Finset (Fin 1)) → ℝ) :
    MvPolynomial.eval w localizingCounterexamplePoly = 1 + (w ⟨0, Finset.mem_univ 0⟩) ^ 2 := by
  simp [localizingCounterexamplePoly]

private lemma polyBoxSup_localizingCounterexamplePoly {R : ℝ} (hR : 0 ≤ R) :
    polyBoxSup localizingCounterexamplePoly R = 1 + R ^ 2 := by
  have hle : polyBoxSup localizingCounterexamplePoly R ≤ 1 + R ^ 2 := by
    obtain ⟨w, hw, hweq⟩ := exists_eval_eq_polyBoxSup localizingCounterexamplePoly hR
    rw [← hweq, eval_localizingCounterexamplePoly]
    have habs : |w ⟨0, Finset.mem_univ 0⟩| ≤ R := hw ⟨0, Finset.mem_univ 0⟩
    have hsq : (w ⟨0, Finset.mem_univ 0⟩) ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith
  have hge : 1 + R ^ 2 ≤ polyBoxSup localizingCounterexamplePoly R := by
    have hmem : (fun _ : ↥(Finset.univ : Finset (Fin 1)) ↦ R) ∈
        linfBox ↥(Finset.univ : Finset (Fin 1)) R := by
      intro j
      simp [abs_of_nonneg hR]
    have h := eval_le_polyBoxSup localizingCounterexamplePoly hmem
    simpa [eval_localizingCounterexamplePoly] using h
  linarith

private noncomputable def localizingCounterexamplePOP : ChainSparsePOP 1 1 where
  cliques := fun _ ↦ Finset.univ
  chain := hasChainSparsity_single_clique
  obj := fun _ ↦ 0
  numIneq := fun _ ↦ 1
  ineq := fun _ _ ↦ localizingCounterexamplePoly
  numEq := fun _ ↦ 0
  eqCon := fun _ ↦ Fin.elim0

/-! ### 3. Public Counterexamples to Literal Theorem 2 -/

/-- Counterexample (`R_0 > 1`) refuting the literal moment-matrix trace bound
`Tr(M_k(z)) ≤ s(|I_k|, κ) · R_k^2` (and proof line `s(|I_k|, κ) · R_k`) of Appendix B,
Theorem 2 (`thm:strom:sgsadmm:existence-rbeta`): for `I_0 = {0}`, `κ = 2`, `R_0 = 2`, and
feasible `z = ![2]`, `Tr(M_0(z)) = 1 + 4 + 16 = 21 > 12 = s(1, 2) · R_0^2 > 6 = s(1, 2) · R_0`. -/
theorem counterexample_thm2_moment_gt_one :
    ∃ (P : ChainSparsePOP 1 1) (z : Fin 1 → ℝ) (R₀ : ℝ),
      P.IsFeasible z ∧ P.IsValidOrder 2 ∧ 0 < R₀ ∧
        globalProj (P.cliques 0) z ∈ linfBox (P.cliques 0) R₀ ∧
        (P.rankOneMomentMatrix 2 z 0).trace = 21 ∧
        (monomialDim (P.cliques 0).card 2 : ℝ) * R₀ ^ 2 = 12 ∧
        (monomialDim (P.cliques 0).card 2 : ℝ) * R₀ = 6 ∧
        (monomialDim (P.cliques 0).card 2 : ℝ) * R₀ ^ 2 <
          (P.rankOneMomentMatrix 2 z 0).trace ∧
        (monomialDim (P.cliques 0).card 2 : ℝ) * R₀ <
          (P.rankOneMomentMatrix 2 z 0).trace := by
  have hrc : globalProj (momentCounterexamplePOP.cliques 0) (![2] : Fin 1 → ℝ) =
      fun _ ↦ (2 : ℝ) := by
    ext ⟨j, _⟩
    fin_cases j
    simp [globalProj_apply]
  have htr : (momentCounterexamplePOP.rankOneMomentMatrix 2 ![2] 0).trace = 21 := by
    rw [trace_rankOneMomentMatrix, hrc]
    change ∑ α : BoundedDegreeIndex (Finset.univ : Finset (Fin 1)) 2,
        (monomialVec 2 (fun _ ↦ (2 : ℝ)) α) ^ 2 = 21
    rw [sum_monomialVec_sq_fin1, Fin.sum_univ_three]
    norm_num
  have hbd2 : (monomialDim (momentCounterexamplePOP.cliques 0).card 2 : ℝ) * (2 : ℝ) ^ 2 = 12 := by
    simp [momentCounterexamplePOP, monomialDim_def]
    norm_num
  have hbd1 : (monomialDim (momentCounterexamplePOP.cliques 0).card 2 : ℝ) * (2 : ℝ) = 6 := by
    simp [momentCounterexamplePOP, monomialDim_def]
    norm_num
  refine ⟨momentCounterexamplePOP, ![2], 2, ?_, ?_, by norm_num, ?_, htr, hbd2, hbd1, ?_, ?_⟩
  · rw [ChainSparsePOP.isFeasible_iff]
    exact ⟨fun _ i ↦ Fin.elim0 i, fun _ j ↦ Fin.elim0 j⟩
  · rw [ChainSparsePOP.isValidOrder_iff]
    exact ⟨fun _ ↦ by simp [momentCounterexamplePOP], fun _ i ↦ Fin.elim0 i,
      fun _ j ↦ Fin.elim0 j⟩
  · intro ⟨j, _⟩
    fin_cases j
    norm_num [globalProj_apply]
  · linarith
  · linarith

/-- Counterexample (`0 < R_0 < 1`) refuting the literal moment-matrix trace bound of Appendix B,
Theorem 2 (`thm:strom:sgsadmm:existence-rbeta`): for `I_0 = {0}`, `κ = 1`, `R_0 = 1/2`, and
feasible `z = ![0]`, `Tr(M_0(z)) = 1 > 1/2 = s(1, 1) · R_0^2`. -/
theorem counterexample_thm2_moment_lt_one :
    ∃ (P : ChainSparsePOP 1 1) (z : Fin 1 → ℝ) (R₀ : ℝ),
      P.IsFeasible z ∧ P.IsValidOrder 1 ∧ 0 < R₀ ∧
        globalProj (P.cliques 0) z ∈ linfBox (P.cliques 0) R₀ ∧
        (P.rankOneMomentMatrix 1 z 0).trace = 1 ∧
        (monomialDim (P.cliques 0).card 1 : ℝ) * R₀ ^ 2 = 1 / 2 ∧
        (monomialDim (P.cliques 0).card 1 : ℝ) * R₀ ^ 2 <
          (P.rankOneMomentMatrix 1 z 0).trace := by
  have hrc : globalProj (momentCounterexamplePOP.cliques 0) (![0] : Fin 1 → ℝ) =
      fun _ ↦ (0 : ℝ) := by
    ext ⟨j, _⟩
    fin_cases j
    simp [globalProj_apply]
  have htr : (momentCounterexamplePOP.rankOneMomentMatrix 1 ![0] 0).trace = 1 := by
    rw [trace_rankOneMomentMatrix, hrc]
    change ∑ α : BoundedDegreeIndex (Finset.univ : Finset (Fin 1)) 1,
        (monomialVec 1 (fun _ ↦ (0 : ℝ)) α) ^ 2 = 1
    rw [sum_monomialVec_sq_fin1, Fin.sum_univ_two]
    norm_num
  have hbd : (monomialDim (momentCounterexamplePOP.cliques 0).card 1 : ℝ) * (1 / 2 : ℝ) ^ 2 =
      1 / 2 := by
    simp [momentCounterexamplePOP, monomialDim_def]
    norm_num
  refine ⟨momentCounterexamplePOP, ![0], 1 / 2, ?_, ?_, by norm_num, ?_, htr, hbd, ?_⟩
  · rw [ChainSparsePOP.isFeasible_iff]
    exact ⟨fun _ i ↦ Fin.elim0 i, fun _ j ↦ Fin.elim0 j⟩
  · rw [ChainSparsePOP.isValidOrder_iff]
    exact ⟨fun _ ↦ by simp [momentCounterexamplePOP], fun _ i ↦ Fin.elim0 i,
      fun _ j ↦ Fin.elim0 j⟩
  · intro ⟨j, _⟩
    fin_cases j
    norm_num [globalProj_apply]
  · linarith

/-- Counterexample (`R_0 > 1`) refuting the literal localizing-matrix trace bound of Appendix B,
Theorem 2 (`thm:strom:sgsadmm:existence-rbeta`): for `g_{0,0}(x) = 1 + x^2`, `κ = 3`, `R_0 = 2`,
and feasible `z = ![2]`, `Tr(L_{0,0}(z)) = 105 > 60 = max_{|w| ≤ 2} g(w) · s(1, 2) · R_0^2`. -/
theorem counterexample_thm2_localizing_gt_one :
    ∃ (P : ChainSparsePOP 1 1) (z : Fin 1 → ℝ) (R₀ : ℝ) (i : Fin (P.numIneq 0)),
      P.IsFeasible z ∧ P.IsValidOrder 3 ∧ 0 < R₀ ∧
        globalProj (P.cliques 0) z ∈ linfBox (P.cliques 0) R₀ ∧
        (P.rankOneLocalizingMatrix 3 z 0 i).trace = 105 ∧
        polyBoxSup (P.ineq 0 i) R₀ *
          (monomialDim (P.cliques 0).card (3 - polyHalfDegree (P.ineq 0 i)) : ℝ) * R₀ ^ 2 = 60 ∧
        polyBoxSup (P.ineq 0 i) R₀ *
          (monomialDim (P.cliques 0).card (3 - polyHalfDegree (P.ineq 0 i)) : ℝ) * R₀ ^ 2 <
            (P.rankOneLocalizingMatrix 3 z 0 i).trace := by
  let i₀ : Fin (localizingCounterexamplePOP.numIneq 0) :=
    ⟨0, by simp [localizingCounterexamplePOP]⟩
  have hrc : globalProj (localizingCounterexamplePOP.cliques 0) (![2] : Fin 1 → ℝ) =
      fun _ ↦ (2 : ℝ) := by
    ext ⟨j, _⟩
    fin_cases j
    simp [globalProj_apply]
  have htr : (localizingCounterexamplePOP.rankOneLocalizingMatrix 3 ![2] 0 i₀).trace = 105 := by
    rw [trace_rankOneLocalizingMatrix, hrc]
    change MvPolynomial.eval (fun _ ↦ (2 : ℝ)) localizingCounterexamplePoly *
      ∑ α : BoundedDegreeIndex (Finset.univ : Finset (Fin 1))
          (3 - polyHalfDegree localizingCounterexamplePoly),
        (monomialVec (3 - polyHalfDegree localizingCounterexamplePoly)
          (fun _ ↦ (2 : ℝ)) α) ^ 2 = 105
    rw [eval_localizingCounterexamplePoly, polyHalfDegree_localizingCounterexamplePoly,
      show 3 - 1 = 2 by rfl, sum_monomialVec_sq_fin1, Fin.sum_univ_three]
    norm_num
  have hbd : polyBoxSup (localizingCounterexamplePOP.ineq 0 i₀) 2 *
      (monomialDim (localizingCounterexamplePOP.cliques 0).card
        (3 - polyHalfDegree (localizingCounterexamplePOP.ineq 0 i₀)) : ℝ) * (2 : ℝ) ^ 2 = 60 := by
    change polyBoxSup localizingCounterexamplePoly 2 *
      (monomialDim (Finset.univ : Finset (Fin 1)).card
        (3 - polyHalfDegree localizingCounterexamplePoly) : ℝ) * (2 : ℝ) ^ 2 = 60
    rw [polyBoxSup_localizingCounterexamplePoly (by norm_num),
      polyHalfDegree_localizingCounterexamplePoly, monomialDim_def]
    norm_num
  refine ⟨localizingCounterexamplePOP, ![2], 2, i₀, ?_, ?_, by norm_num, ?_, htr, hbd, ?_⟩
  · rw [ChainSparsePOP.isFeasible_iff]
    refine ⟨fun k i ↦ ?_, fun _ j ↦ Fin.elim0 j⟩
    fin_cases k
    change 0 ≤ MvPolynomial.eval (globalProj (Finset.univ : Finset (Fin 1)) ![2])
      localizingCounterexamplePoly
    rw [eval_localizingCounterexamplePoly]
    norm_num [globalProj_apply]
  · rw [ChainSparsePOP.isValidOrder_iff]
    refine ⟨fun _ ↦ by simp [localizingCounterexamplePOP], fun k i ↦ ?_, fun _ j ↦ Fin.elim0 j⟩
    fin_cases k
    change polyHalfDegree localizingCounterexamplePoly ≤ 3
    rw [polyHalfDegree_localizingCounterexamplePoly]
    omega
  · intro ⟨j, _⟩
    fin_cases j
    norm_num [globalProj_apply]
  · linarith

/-- Counterexample (`0 < R_0 < 1`) refuting the literal localizing-matrix trace bound of Appendix B,
Theorem 2 (`thm:strom:sgsadmm:existence-rbeta`): for `g_{0,0}(x) = 1 + x^2`, `κ = 2`, `R_0 = 1/2`,
and feasible `z = ![1/2]`,
`Tr(L_{0,0}(z)) = 25/16 > 10/16 = max_{|w| ≤ 1/2} g(w) · s(1, 1) · R_0^2`. -/
theorem counterexample_thm2_localizing_lt_one :
    ∃ (P : ChainSparsePOP 1 1) (z : Fin 1 → ℝ) (R₀ : ℝ) (i : Fin (P.numIneq 0)),
      P.IsFeasible z ∧ P.IsValidOrder 2 ∧ 0 < R₀ ∧
        globalProj (P.cliques 0) z ∈ linfBox (P.cliques 0) R₀ ∧
        (P.rankOneLocalizingMatrix 2 z 0 i).trace = 25 / 16 ∧
        polyBoxSup (P.ineq 0 i) R₀ *
          (monomialDim (P.cliques 0).card (2 - polyHalfDegree (P.ineq 0 i)) : ℝ) * R₀ ^ 2 =
            10 / 16 ∧
        polyBoxSup (P.ineq 0 i) R₀ *
          (monomialDim (P.cliques 0).card (2 - polyHalfDegree (P.ineq 0 i)) : ℝ) * R₀ ^ 2 <
            (P.rankOneLocalizingMatrix 2 z 0 i).trace := by
  let i₀ : Fin (localizingCounterexamplePOP.numIneq 0) :=
    ⟨0, by simp [localizingCounterexamplePOP]⟩
  have hrc : globalProj (localizingCounterexamplePOP.cliques 0) (![1 / 2] : Fin 1 → ℝ) =
      fun _ ↦ (1 / 2 : ℝ) := by
    ext ⟨j, _⟩
    fin_cases j
    simp [globalProj_apply]
  have htr : (localizingCounterexamplePOP.rankOneLocalizingMatrix 2 ![1 / 2] 0 i₀).trace =
      25 / 16 := by
    rw [trace_rankOneLocalizingMatrix, hrc]
    change MvPolynomial.eval (fun _ ↦ (1 / 2 : ℝ)) localizingCounterexamplePoly *
      ∑ α : BoundedDegreeIndex (Finset.univ : Finset (Fin 1))
          (2 - polyHalfDegree localizingCounterexamplePoly),
        (monomialVec (2 - polyHalfDegree localizingCounterexamplePoly)
          (fun _ ↦ (1 / 2 : ℝ)) α) ^ 2 = 25 / 16
    rw [eval_localizingCounterexamplePoly, polyHalfDegree_localizingCounterexamplePoly,
      show 2 - 1 = 1 by rfl, sum_monomialVec_sq_fin1, Fin.sum_univ_two]
    norm_num
  have hbd : polyBoxSup (localizingCounterexamplePOP.ineq 0 i₀) (1 / 2) *
      (monomialDim (localizingCounterexamplePOP.cliques 0).card
        (2 - polyHalfDegree (localizingCounterexamplePOP.ineq 0 i₀)) : ℝ) * (1 / 2 : ℝ) ^ 2 =
      10 / 16 := by
    change polyBoxSup localizingCounterexamplePoly (1 / 2) *
      (monomialDim (Finset.univ : Finset (Fin 1)).card
        (2 - polyHalfDegree localizingCounterexamplePoly) : ℝ) * (1 / 2 : ℝ) ^ 2 = 10 / 16
    rw [polyBoxSup_localizingCounterexamplePoly (by norm_num),
      polyHalfDegree_localizingCounterexamplePoly, monomialDim_def]
    norm_num
  refine ⟨localizingCounterexamplePOP, ![1 / 2], 1 / 2, i₀, ?_, ?_, by norm_num, ?_, htr, hbd, ?_⟩
  · rw [ChainSparsePOP.isFeasible_iff]
    refine ⟨fun k i ↦ ?_, fun _ j ↦ Fin.elim0 j⟩
    fin_cases k
    change 0 ≤ MvPolynomial.eval (globalProj (Finset.univ : Finset (Fin 1)) ![1 / 2])
      localizingCounterexamplePoly
    rw [eval_localizingCounterexamplePoly]
    norm_num [globalProj_apply]
  · rw [ChainSparsePOP.isValidOrder_iff]
    refine ⟨fun _ ↦ by simp [localizingCounterexamplePOP], fun k i ↦ ?_, fun _ j ↦ Fin.elim0 j⟩
    fin_cases k
    change polyHalfDegree localizingCounterexamplePoly ≤ 2
    rw [polyHalfDegree_localizingCounterexamplePoly]
    omega
  · intro ⟨j, _⟩
    fin_cases j
    norm_num [globalProj_apply]
  · linarith

/-! ### 4. Sharp Repaired Theorem 2 -/

/-- Exact degree-by-degree trace upper bound for the rank-1 moment matrix on
`linfBox (P.cliques k) R`. -/
theorem trace_rankOneMomentMatrix_le_exact {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ)
    (z : Fin d → ℝ) (k : Fin N) {R : ℝ}
    (hz : globalProj (P.cliques k) z ∈ linfBox (P.cliques k) R) :
    (P.rankOneMomentMatrix κ z k).trace ≤
      ∑ α : BoundedDegreeIndex (P.cliques k) κ, R ^ (2 * α.1.sum fun _ e ↦ e) := by
  rw [trace_rankOneMomentMatrix]
  exact Finset.sum_le_sum fun α _ ↦ monomialVec_sq_le_pow hz α

/-- Sharpness of `trace_rankOneMomentMatrix_le_exact`: equality holds at the box corner
`z = (R, …, R)`. -/
theorem trace_rankOneMomentMatrix_eq_exact_at_corner {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ)
    (R : ℝ) (k : Fin N) :
    (P.rankOneMomentMatrix κ (fun _ ↦ R) k).trace =
      ∑ α : BoundedDegreeIndex (P.cliques k) κ, R ^ (2 * α.1.sum fun _ e ↦ e) := by
  rw [trace_rankOneMomentMatrix]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hrc : globalProj (P.cliques k) (fun _ ↦ R) = fun _ ↦ R := by
    ext _
    simp [globalProj_apply]
  rw [hrc, monomialVec_const_sq]

/-- Repaired moment-matrix trace upper bound (Theorem 2, repaired): for `0 ≤ R` and
`‖z(I_k)‖_∞ ≤ R`, `Tr(M_k(z)) ≤ s(|I_k|, κ) · (max 1 R)^(2κ)`. -/
theorem trace_rankOneMomentMatrix_le_repaired {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ)
    (z : Fin d → ℝ) (k : Fin N) {R : ℝ} (hR : 0 ≤ R)
    (hz : globalProj (P.cliques k) z ∈ linfBox (P.cliques k) R) :
    (P.rankOneMomentMatrix κ z k).trace ≤
      (monomialDim (P.cliques k).card κ : ℝ) * (max 1 R) ^ (2 * κ) := by
  rw [trace_rankOneMomentMatrix]
  have h := sum_monomialVec_sq_le_repaired κ hR hz
  simpa [Fintype.card_coe] using h

/-- Repaired localizing-matrix trace upper bound (Theorem 2, repaired): for `0 ≤ R`,
`‖z(I_k)‖_∞ ≤ R`, and `g_{k,i}(z(I_k)) ≥ 0`,
`Tr(L_{k,i}(z)) ≤ max_{‖w‖_∞ ≤ R} g_{k,i}(w) · s(|I_k|, κ - d^g_{k,i}) · (max 1 R)^(2(κ - d^g))`.
-/
theorem trace_rankOneLocalizingMatrix_le_repaired {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ)
    (z : Fin d → ℝ) (k : Fin N) (i : Fin (P.numIneq k)) {R : ℝ} (hR : 0 ≤ R)
    (hz : globalProj (P.cliques k) z ∈ linfBox (P.cliques k) R)
    (hg : 0 ≤ MvPolynomial.eval (globalProj (P.cliques k) z) (P.ineq k i)) :
    (P.rankOneLocalizingMatrix κ z k i).trace ≤
      polyBoxSup (P.ineq k i) R *
        (monomialDim (P.cliques k).card (κ - polyHalfDegree (P.ineq k i)) : ℝ) *
        (max 1 R) ^ (2 * (κ - polyHalfDegree (P.ineq k i))) := by
  rw [trace_rankOneLocalizingMatrix, mul_assoc]
  have hgSup : MvPolynomial.eval (globalProj (P.cliques k) z) (P.ineq k i) ≤
      polyBoxSup (P.ineq k i) R := eval_le_polyBoxSup (P.ineq k i) hz
  have hSumNonneg : 0 ≤ ∑ α : BoundedDegreeIndex (P.cliques k) (κ - polyHalfDegree (P.ineq k i)),
      (monomialVec (κ - polyHalfDegree (P.ineq k i))
        (globalProj (P.cliques k) z) α) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSumLe : ∑ α : BoundedDegreeIndex (P.cliques k) (κ - polyHalfDegree (P.ineq k i)),
        (monomialVec (κ - polyHalfDegree (P.ineq k i))
          (globalProj (P.cliques k) z) α) ^ 2 ≤
      (monomialDim (P.cliques k).card (κ - polyHalfDegree (P.ineq k i)) : ℝ) *
        (max 1 R) ^ (2 * (κ - polyHalfDegree (P.ineq k i))) := by
    have h := sum_monomialVec_sq_le_repaired (κ - polyHalfDegree (P.ineq k i)) hR hz
    simpa [Fintype.card_coe] using h
  exact mul_le_mul hgSup hSumLe hSumNonneg (le_trans hg hgSup)

/-- Repaired blockwise trace upper bound `R_β` for every moment and localizing block `β` of a
chain-sparse POP `P` under clique box radii `R : Fin N → ℝ`. -/
noncomputable def repairedTraceBound {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ)
    (R : Fin N → ℝ) : POPBlock P → ℝ
  | Sum.inl k => (monomialDim (P.cliques k).card κ : ℝ) * (max 1 (R k)) ^ (2 * κ)
  | Sum.inr ⟨k, i⟩ =>
    polyBoxSup (P.ineq k i) (R k) *
      (monomialDim (P.cliques k).card (κ - polyHalfDegree (P.ineq k i)) : ℝ) *
      (max 1 (R k)) ^ (2 * (κ - polyHalfDegree (P.ineq k i)))

@[simp]
theorem repairedTraceBound_inl {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ) (R : Fin N → ℝ)
    (k : Fin N) :
    repairedTraceBound P κ R (Sum.inl k) =
      (monomialDim (P.cliques k).card κ : ℝ) * (max 1 (R k)) ^ (2 * κ) := by
  rfl

@[simp]
theorem repairedTraceBound_inr {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ) (R : Fin N → ℝ)
    (k : Fin N) (i : Fin (P.numIneq k)) :
    repairedTraceBound P κ R (Sum.inr ⟨k, i⟩) =
      polyBoxSup (P.ineq k i) (R k) *
        (monomialDim (P.cliques k).card (κ - polyHalfDegree (P.ineq k i)) : ℝ) *
        (max 1 (R k)) ^ (2 * (κ - polyHalfDegree (P.ineq k i))) := by
  rfl

/-- Unified repaired Theorem 2 (`thm:strom:sgsadmm:existence-rbeta`): for every feasible point `z`
whose clique restrictions satisfy `‖z(I_k)‖_∞ ≤ R_k` (`0 ≤ R_k`), every block of the rank-1
lifting `X(z)` satisfies `Tr(X(z)_β) ≤ repairedTraceBound P κ R β`. -/
theorem trace_rankOneLift_le_repairedTraceBound {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ)
    (z : Fin d → ℝ) (R : Fin N → ℝ) (hfeas : P.IsFeasible z) (hR : ∀ k, 0 ≤ R k)
    (hbox : ∀ k, globalProj (P.cliques k) z ∈ linfBox (P.cliques k) (R k)) :
    ∀ β : POPBlock P, ((P.rankOneLift κ z) β).toMatrix.trace ≤ repairedTraceBound P κ R β := by
  rintro (k | ⟨k, i⟩)
  · rw [ChainSparsePOP.rankOneLift_inl_toMatrix, repairedTraceBound_inl]
    exact trace_rankOneMomentMatrix_le_repaired P κ z k (hR k) (hbox k)
  · rw [ChainSparsePOP.rankOneLift_inr_toMatrix, repairedTraceBound_inr]
    exact trace_rankOneLocalizingMatrix_le_repaired P κ z k i (hR k) (hbox k)
      ((ChainSparsePOP.isFeasible_iff.1 hfeas).1 k i)

/-- On the rescaled unit box `R = 1` (used in the paper's experimental section), the repaired
bounds recover the exact literal formulas `s(|I_k|, κ) · 1^2` and
`polyBoxSup g_{k,i} 1 · s(|I_k|, κ - d^g_{k,i}) · 1^2`. -/
theorem trace_rankOne_rescaled_unit_box {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ)
    (z : Fin d → ℝ) (k : Fin N)
    (hz : globalProj (P.cliques k) z ∈ linfBox (P.cliques k) 1) :
    (P.rankOneMomentMatrix κ z k).trace ≤
        (monomialDim (P.cliques k).card κ : ℝ) * (1 : ℝ) ^ 2 ∧
      ∀ i : Fin (P.numIneq k),
        0 ≤ MvPolynomial.eval (globalProj (P.cliques k) z) (P.ineq k i) →
        (P.rankOneLocalizingMatrix κ z k i).trace ≤
          polyBoxSup (P.ineq k i) 1 *
            (monomialDim (P.cliques k).card (κ - polyHalfDegree (P.ineq k i)) : ℝ) *
            (1 : ℝ) ^ 2 := by
  refine ⟨?_, fun i hg ↦ ?_⟩
  · have h := trace_rankOneMomentMatrix_le_repaired P κ z k (by norm_num) hz
    simpa using h
  · have h := trace_rankOneLocalizingMatrix_le_repaired P κ z k i (by norm_num) hz hg
    simpa using h

/-- End-to-end suboptimality certificate from clique box bounds (`sections/sgs-admm.tex:79`,
`sections/app-existance-Rbeta.tex:39`): combining the repaired Theorem 2 trace upper bounds
`repairedTraceBound` with the spectral inexact lower bound yields a valid lower bound on
`P.optVal` and a certified nonnegative suboptimality gap `ξ` for every dual iterate `y`. -/
theorem certified_suboptimality_of_box_bound {d N : ℕ} (P : ChainSparsePOP d N) (hN : 0 < N)
    (κ : ℕ) (hκ : P.IsValidOrder κ)
    (R : Fin N → ℝ) (hR : ∀ k, 0 ≤ R k)
    (hbox : ∀ z : Fin d → ℝ, P.IsFeasible z →
      ∀ k : Fin N, globalProj (P.cliques k) z ∈ linfBox (P.cliques k) (R k))
    {zHat : Fin d → ℝ} (hzHat : P.IsFeasible zHat)
    (y : EuclideanSpace ℝ (POPConstraintIdx P κ)) :
    let S := popToMultiBlockSDP P hN κ hκ
    let Rβ := repairedTraceBound P κ R
    let ξ := refinedSuboptGap S Rβ (P.rankOneLift κ zHat) y
    inexactLowerBound S Rβ y ≤ P.optVal ∧
      P.optVal ≤ P.objective zHat ∧
      0 ≤ ξ ∧
      P.objective zHat - P.optVal ≤
        ξ * (1 + |P.objective zHat| + |inexactLowerBound S Rβ y|) ∧
      (ξ = 0 → P.objective zHat = P.optVal) := by
  intro S Rβ ξ
  have htrace : ∀ z : Fin d → ℝ, P.IsFeasible z →
      ∀ β : POPBlock P, ((P.rankOneLift κ z) β).toMatrix.trace ≤ Rβ β :=
    fun z hz ↦ trace_rankOneLift_le_repairedTraceBound P κ z R hz hR (hbox z hz)
  obtain ⟨hlo, hhi, hobj⟩ := valid_lower_bound_pop P hN κ hκ Rβ htrace hzHat y
  obtain ⟨hξ_nn, hgap, hzero⟩ := refinedSuboptGap_pop_guarantee P hN κ hκ Rβ htrace hzHat y
  refine ⟨hlo, ?_, hξ_nn, hgap, hzero⟩
  simpa [hobj] using hhi

end Papers.arxiv_2406_05846
