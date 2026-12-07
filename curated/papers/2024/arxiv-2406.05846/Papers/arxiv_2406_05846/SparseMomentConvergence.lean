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
public import PaperLib.Optimization.SumOfSquares.SparsePositivstellensatz

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic

/-!
# Sparse Moment Relaxation, Convergence, and Rank-One Tightness

Formalization of the sparse moment relaxation properties, convergence theorem, rank-one
tightness extraction, and sharpness counterexample for Shucheng Kang, Xiaoyang Xu, Jay Sarva,
Ling Liang, and Heng Yang, *Fast and Certifiable Trajectory Optimization* (`arXiv:2406.05846`),
proved under standard Lean axioms:

1. **Sparse Moment Relaxation Properties** (`eq:strom:popsdp:sparse-momentrelax`,
   `eq:suboptimality`): Dirac feasibility (`diracTMS_isSparseMomentFeasible`), objective match
   (`momentObj_diracTMS`), lower-bound property (`relaxVal_le_objective`, `relaxVal_le_optVal`),
   order monotonicity (`isSparseMomentFeasible_mono`, `relaxVal_mono`), and suboptimality
   certificates (`suboptimalityGap_relaxVal_nonneg`, `objective_sub_optVal_le_of_suboptimalityGap`).
2. **Convergence of Sparse Moment Relaxations** (`thm:strom:popsdp:convergence-sparsemoment`):
   algebraic ball/box clique bounds (`ChainSparsePOP.HasCliqueBallOrBoxBounds`), finite-order
   solvability (`exists_sparseMoment_optimal`), asymptotic convergence (`tendsto_relaxVal_optVal`),
   rank-one tightness and minimizer extraction (`relaxVal_eq_optVal_of_rank_one`), and the
   bundled convergence theorem (`convergence_sparseMomentRelaxation`).
3. **Sharpness Counterexample** (`counterexample_thm1_unbounded_without_algebraic_bound`):
   a concrete single-clique POP whose feasible set satisfies `‖z‖_∞ ≤ 2` yet whose order-1
   moment relaxation is unbounded below without an explicit algebraic ball or box constraint.
-/

public section

namespace Papers.arxiv_2406_05846

open MvPolynomial Optimization.SumOfSquares PaperLib.Optimization.SparseMoments
open scoped Matrix BigOperators

/-! ### 1. Sparse Moment Relaxation Properties -/

/-- Every POP-feasible point `z` induces a sparse-moment-feasible Dirac sequence `diracTMS z` at
every relaxation order `κ`. -/
theorem diracTMS_isSparseMomentFeasible {d N : ℕ} (P : ChainSparsePOP d N) (κ : ℕ)
    {z : Fin d → ℝ} (hz : P.IsFeasible z) : P.IsSparseMomentFeasible κ (diracTMS z) := by
  obtain ⟨hineq, heq⟩ := ChainSparsePOP.isFeasible_iff.1 hz
  refine ChainSparsePOP.isSparseMomentFeasible_iff.2 ⟨diracTMS_zero z, fun k ↦ ?_, fun k i ↦ ?_,
    fun k j ↦ ?_⟩
  · rw [P.cliqueMomentMatrix_def, cliqueRiesz_diracTMS_eq_aeval]
    exact posSemidef_momentMatrix_eval κ (globalProj (P.cliques k) z)
  · rw [P.cliqueLocalizingMatrix_def, cliqueRiesz_diracTMS_eq_aeval]
    exact posSemidef_localizingMatrix_eval_of_nonneg _ (hineq k i)
  · rw [P.cliqueLocalizingVector_def, cliqueRiesz_diracTMS_eq_aeval]
    ext α; simp [localizingVector_apply, heq k j]

/-- The sparse moment objective evaluated on `diracTMS z` equals the POP objective `P.objective z`.
-/
theorem momentObj_diracTMS {d N : ℕ} (P : ChainSparsePOP d N) (z : Fin d → ℝ) :
    P.momentObj (diracTMS z) = P.objective z := by
  simp [ChainSparsePOP.momentObj_def, ChainSparsePOP.objective_def, cliqueRiesz_diracTMS_eq_aeval]

/-- Whenever the order-`κ` relaxation objective set is bounded below, `P.relaxVal κ` lower-bounds
the POP objective at every feasible point `z`. -/
theorem relaxVal_le_objective {d N : ℕ} {P : ChainSparsePOP d N} {κ : ℕ}
    (hbdd : BddBelow (P.relaxObjSet κ)) {z : Fin d → ℝ} (hz : P.IsFeasible z) :
    P.relaxVal κ ≤ P.objective z := by
  rw [P.relaxVal_def, ← momentObj_diracTMS P z]
  exact csInf_le hbdd (P.mem_relaxObjSet_iff.2 ⟨diracTMS z,
    diracTMS_isSparseMomentFeasible P κ hz, rfl⟩)

/-- Whenever `P.relaxObjSet κ` is bounded below and `P` is feasible, `P.relaxVal κ ≤ P.optVal`. -/
theorem relaxVal_le_optVal {d N : ℕ} {P : ChainSparsePOP d N} {κ : ℕ}
    (hbdd : BddBelow (P.relaxObjSet κ)) (hne : ∃ z, P.IsFeasible z) :
    P.relaxVal κ ≤ P.optVal := by
  rw [P.optVal_def]
  obtain ⟨z₀, hz₀⟩ := hne
  refine le_csInf ⟨P.objective z₀, P.mem_objectiveSet_iff.2 ⟨z₀, hz₀, rfl⟩⟩ fun r hr ↦ ?_
  obtain ⟨z, hz, rfl⟩ := P.mem_objectiveSet_iff.1 hr
  exact relaxVal_le_objective hbdd hz

/-- Order monotonicity of sparse moment feasibility: feasibility at order `κ₂` implies feasibility
at any lower order `κ₁ ≤ κ₂`. -/
theorem isSparseMomentFeasible_mono {d N : ℕ} {P : ChainSparsePOP d N} {κ₁ κ₂ : ℕ}
    (hκ : κ₁ ≤ κ₂) {φ : (Fin d →₀ ℕ) → ℝ} (hφ : P.IsSparseMomentFeasible κ₂ φ) :
    P.IsSparseMomentFeasible κ₁ φ := by
  obtain ⟨h0, hM, hL, hE⟩ := ChainSparsePOP.isSparseMomentFeasible_iff.1 hφ
  refine ChainSparsePOP.isSparseMomentFeasible_iff.2 ⟨h0, fun k ↦ ?_, fun k i ↦ ?_, fun k j ↦ ?_⟩
  · have hk := hM k; rw [P.cliqueMomentMatrix_def, posSemidef_momentMatrix_iff] at hk ⊢
    exact fun p hp ↦ hk p (hp.mono hκ)
  · have hki := hL k i; rw [P.cliqueLocalizingMatrix_def, posSemidef_localizingMatrix_iff] at hki ⊢
    exact fun p hp ↦ hki p (hp.mono (Nat.sub_le_sub_right hκ _))
  · have hkj := hE k j; rw [P.cliqueLocalizingVector_def, localizingVector_eq_zero_iff] at hkj ⊢
    exact fun q hq ↦ hkj q (hq.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hκ) _))

/-- Monotonicity of sparse moment relaxation values `p_{κ₁}⋆ ≤ p_{κ₂}⋆` for `κ₁ ≤ κ₂`. -/
theorem relaxVal_mono {d N : ℕ} {P : ChainSparsePOP d N} {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂)
    (hbdd : BddBelow (P.relaxObjSet κ₁)) (hne : ∃ φ, P.IsSparseMomentFeasible κ₂ φ) :
    P.relaxVal κ₁ ≤ P.relaxVal κ₂ := by
  obtain ⟨φ₀, hφ₀⟩ := hne
  rw [P.relaxVal_def, P.relaxVal_def]
  refine csInf_le_csInf hbdd ⟨P.momentObj φ₀, P.mem_relaxObjSet_iff.2 ⟨φ₀, hφ₀, rfl⟩⟩ fun r hr ↦ ?_
  obtain ⟨φ, hφ, rfl⟩ := P.mem_relaxObjSet_iff.1 hr
  exact P.mem_relaxObjSet_iff.2 ⟨φ, isSparseMomentFeasible_mono hκ hφ, rfl⟩

/-- The relative suboptimality certificate `ξ_κ` between any feasible point `z` and the lower
bound `P.relaxVal κ` is nonnegative (`eq:suboptimality`). -/
theorem suboptimalityGap_relaxVal_nonneg {d N : ℕ} {P : ChainSparsePOP d N} {κ : ℕ}
    (hbdd : BddBelow (P.relaxObjSet κ)) {z : Fin d → ℝ} (hz : P.IsFeasible z) :
    0 ≤ suboptimalityGap (P.objective z) (P.relaxVal κ) :=
  suboptimalityGap_nonneg (relaxVal_le_objective hbdd hz)

/-- Suboptimality bound: the optimality gap `P.objective z - P.optVal` of any feasible point `z`
is controlled by `suboptimalityGap (P.objective z) (P.relaxVal κ)` (`eq:suboptimality`). -/
theorem objective_sub_optVal_le_of_suboptimalityGap {d N : ℕ} {P : ChainSparsePOP d N} {κ : ℕ}
    (hbdd : BddBelow (P.relaxObjSet κ)) {z : Fin d → ℝ} (hz : P.IsFeasible z) :
    P.objective z - P.optVal ≤
      suboptimalityGap (P.objective z) (P.relaxVal κ) *
        (1 + |P.objective z| + |P.relaxVal κ|) := by
  have hle : P.relaxVal κ ≤ P.optVal := relaxVal_le_optVal hbdd ⟨z, hz⟩
  have hden := ne_of_gt (suboptimalityGap_denom_pos (P.objective z) (P.relaxVal κ))
  rw [suboptimalityGap_def, div_mul_cancel₀ _ hden]
  linarith

/-! ### 2. Algebraic Clique Bounds and Moment-Boundedness Helpers -/

/-- Explicit algebraic ball or per-coordinate box bounds on every clique (Lasserre's archimedean
bounding condition): for each clique `k`, `R k > 0` and either the quadratic ball polynomial
`|I_k| R_k² - ∑_{j ∈ I_k} z_j²` or all coordinate box polynomials `R_k² - z_j²` appear among the
inequality constraints of clique `k`. -/
def ChainSparsePOP.HasCliqueBallOrBoxBounds {d N : ℕ} (P : ChainSparsePOP d N)
    (R : Fin N → ℝ) : Prop :=
  (∀ k : Fin N, 0 < R k) ∧
    ∀ k : Fin N,
      (C ((P.cliques k).card * R k ^ 2) -
          ∑ j : P.cliques k, (X j : MvPolynomial (P.cliques k) ℝ) ^ 2) ∈ P.cliqueIneqSet k ∨
        ∀ j : P.cliques k,
          (C (R k ^ 2) - (X j : MvPolynomial (P.cliques k) ℝ) ^ 2) ∈ P.cliqueIneqSet k

/-- Definitional unfolding of `ChainSparsePOP.HasCliqueBallOrBoxBounds`. -/
theorem ChainSparsePOP.hasCliqueBallOrBoxBounds_def {d N : ℕ} (P : ChainSparsePOP d N)
    (R : Fin N → ℝ) :
    P.HasCliqueBallOrBoxBounds R =
      ((∀ k : Fin N, 0 < R k) ∧
        ∀ k : Fin N,
          (C ((P.cliques k).card * R k ^ 2) -
              ∑ j : P.cliques k, (X j : MvPolynomial (P.cliques k) ℝ) ^ 2) ∈ P.cliqueIneqSet k ∨
            ∀ j : P.cliques k,
              (C (R k ^ 2) - (X j : MvPolynomial (P.cliques k) ℝ) ^ 2) ∈ P.cliqueIneqSet k) := by
  rfl

@[simp]
theorem ChainSparsePOP.hasCliqueBallOrBoxBounds_iff {d N : ℕ} {P : ChainSparsePOP d N}
    {R : Fin N → ℝ} :
    P.HasCliqueBallOrBoxBounds R ↔
      (∀ k : Fin N, 0 < R k) ∧
        ∀ k : Fin N,
          (C ((P.cliques k).card * R k ^ 2) -
              ∑ j : P.cliques k, (X j : MvPolynomial (P.cliques k) ℝ) ^ 2) ∈ P.cliqueIneqSet k ∨
            ∀ j : P.cliques k,
              (C (R k ^ 2) - (X j : MvPolynomial (P.cliques k) ℝ) ^ 2) ∈ P.cliqueIneqSet k := by
  rfl

private lemma X_eq_monomial {σ : Type*} (i : σ) :
    (X i : MvPolynomial σ ℝ) = monomial (Finsupp.single i 1) 1 := rfl

private lemma totalDegree_monomial_le_degree {σ : Type*} (α : σ →₀ ℕ) (c : ℝ) :
    (monomial α c).totalDegree ≤ α.degree := MvPolynomial.totalDegree_monomial_le α c

private lemma totalDegree_X_le_one {σ : Type*} (i : σ) :
    (X i : MvPolynomial σ ℝ).totalDegree ≤ 1 := by
  rw [X_eq_monomial]; exact le_trans (totalDegree_monomial_le_degree _ 1) (by simp)

private lemma totalDegree_sum_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) {m : ℕ}
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ m) : (∑ i ∈ s, f i).totalDegree ≤ m := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by simp) fun a t ha ih hf ↦ ?_
  rw [Finset.sum_insert ha]
  exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (hf a (Finset.mem_insert_self a t))
    (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma cliqueRiesz_monomial {d : ℕ} (I : Finset (Fin d)) (φ : (Fin d →₀ ℕ) → ℝ)
    (α : I →₀ ℕ) : cliqueRiesz I φ (monomial α 1) = φ (α.mapDomain Subtype.val) := by
  rw [cliqueRiesz_apply, MvPolynomial.rename_monomial, MvPolynomial.rieszFunctional_monomial,
    one_mul]

private lemma cliqueRiesz_X {d : ℕ} (I : Finset (Fin d)) (φ : (Fin d →₀ ℕ) → ℝ) (i : I) :
    cliqueRiesz I φ (X i) = φ (Finsupp.single i.1 1) := by
  rw [X_eq_monomial, cliqueRiesz_monomial, Finsupp.mapDomain_single]

private lemma finsupp_degree_sub_single {σ : Type*} (α : σ →₀ ℕ) (j : σ) (hj : 0 < α j) :
    (α - Finsupp.single j 1) + Finsupp.single j 1 = α ∧
      (α - Finsupp.single j 1).degree + 1 = α.degree := by
  classical
  have hadd : (α - Finsupp.single j 1) + Finsupp.single j 1 = α := by
    ext i
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    split_ifs with h <;> [subst h; skip] <;> omega
  have hdeg := congrArg Finsupp.degree hadd
  rw [map_add, Finsupp.degree_single] at hdeg
  exact ⟨hadd, hdeg⟩

private lemma exists_add_of_degree_eq {σ : Type*} :
    ∀ (n : ℕ) (γ : σ →₀ ℕ), γ.degree = n →
      ∃ α β : σ →₀ ℕ, γ = α + β ∧ α.degree ≤ n / 2 ∧ β.degree ≤ (n + 1) / 2
  | 0, γ, hγ => ⟨0, 0, by simp [(Finsupp.degree_eq_zero_iff γ).1 hγ], by simp, by simp⟩
  | n + 1, γ, hγ => by
    classical
    have hne : γ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hγ; omega
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.2 hne
    obtain ⟨hadd, hdeg⟩ := finsupp_degree_sub_single γ j
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hj))
    obtain ⟨α, β, hγ', hα, hβ⟩ := exists_add_of_degree_eq n (γ - Finsupp.single j 1) (by omega)
    refine ⟨β, α + Finsupp.single j 1, by rw [← hadd, hγ']; ac_rfl, hβ,
      by rw [map_add, Finsupp.degree_single]; omega⟩

private lemma isMomentRelaxationFeasible_cliqueRiesz {d N : ℕ} {P : ChainSparsePOP d N} {κ : ℕ}
    {φ : (Fin d →₀ ℕ) → ℝ} (hφ : P.IsSparseMomentFeasible κ φ) (k : Fin N) :
    IsMomentRelaxationFeasible κ (P.cliqueEqSet k) (P.cliqueIneqSet k)
      (cliqueRiesz (P.cliques k) φ) := by
  obtain ⟨h0, hM, hL, hE⟩ := ChainSparsePOP.isSparseMomentFeasible_iff.1 hφ
  refine isMomentRelaxationFeasible_iff.2 ⟨by rw [cliqueRiesz_one, h0],
    by simpa [P.cliqueMomentMatrix_def] using hM k, fun h hh _ ↦ ?_, fun g hg _ ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := P.mem_cliqueEqSet_iff.1 hh
    simpa [P.cliqueLocalizingVector_def] using hE k j
  · obtain ⟨i, rfl⟩ := P.mem_cliqueIneqSet_iff.1 hg
    simpa [P.cliqueLocalizingMatrix_def] using hL k i

private lemma clique_archimedean_of_bounds {d N : ℕ} {P : ChainSparsePOP d N} {R : Fin N → ℝ}
    (hbound : P.HasCliqueBallOrBoxBounds R) (k : Fin N) :
    (idealAddQuadraticModule (P.cliqueEqSet k)
      (P.cliqueIneqSet k)).IsArchimedeanQuadraticModule := by
  refine isArchimedeanQuadraticModule_idealAddQuadraticModule_of_ball
    (R := (P.cliques k).card * R k ^ 2) ?_
  rcases hbound.2 k with hball | hbox
  · exact mem_idealAddQuadraticModule_iff.2
      ⟨0, Ideal.zero_mem _, _, AddSubmonoid.subset_quadraticModuleClosure _ hball, zero_add _⟩
  · have hsum_mem : ∑ j : P.cliques k,
        (C (R k ^ 2) - (X j : MvPolynomial (P.cliques k) ℝ) ^ 2) ∈
          idealAddQuadraticModule (P.cliqueEqSet k) (P.cliqueIneqSet k) :=
      AddSubmonoid.sum_mem _ fun j _ ↦ mem_idealAddQuadraticModule_iff.2
        ⟨0, Ideal.zero_mem _, _, AddSubmonoid.subset_quadraticModuleClosure _ (hbox j), zero_add _⟩
    convert hsum_mem using 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      map_mul, map_natCast]

private lemma clique_moment_step_bound {d N : ℕ} {P : ChainSparsePOP d N} {R : Fin N → ℝ}
    (hbound : P.HasCliqueBallOrBoxBounds R) {κ : ℕ} (hκ : 1 ≤ κ)
    {φ : (Fin d →₀ ℕ) → ℝ} (hφ : P.IsSparseMomentFeasible κ φ) (k : Fin N)
    {α : P.cliques k →₀ ℕ} (hα : α.degree ≤ κ - 1) (j : P.cliques k) :
    let L := cliqueRiesz (P.cliques k) φ
    let B : ℝ := max 1 ((P.cliques k).card * R k ^ 2)
    L (monomial ((α + Finsupp.single j 1) + (α + Finsupp.single j 1)) 1) ≤
      B * L (monomial (α + α) 1) := by
  intro L B
  obtain ⟨_, hM_all, hL_all, _⟩ := ChainSparsePOP.isSparseMomentFeasible_iff.1 hφ
  have hM : (momentMatrix κ L).PosSemidef := by simpa [P.cliqueMomentMatrix_def] using hM_all k
  have hmon_sq : ∀ β : P.cliques k →₀ ℕ, monomial (β + β) (1 : ℝ) = (monomial β (1 : ℝ)) ^ 2 :=
    fun β ↦ by rw [sq, MvPolynomial.monomial_mul_monomial, mul_one]
  have hsq_nonneg : ∀ β : P.cliques k →₀ ℕ, β.degree ≤ κ → 0 ≤ L (monomial (β + β) 1) := by
    intro β hβ
    rw [hmon_sq]
    exact (posSemidef_momentMatrix_iff.1 hM) _
      (isBoundedDegreeSOS_sq (le_trans (totalDegree_monomial_le_degree β 1) hβ))
  have hα_sos : IsBoundedDegreeSOS (κ - 1) (monomial (α + α) (1 : ℝ)) := by
    rw [hmon_sq]; exact isBoundedDegreeSOS_sq (le_trans (totalDegree_monomial_le_degree α 1) hα)
  have hmul_sq : ∀ j' : P.cliques k,
      (X j' : MvPolynomial (P.cliques k) ℝ) ^ 2 * monomial (α + α) 1 =
        monomial ((α + Finsupp.single j' 1) + (α + Finsupp.single j' 1)) 1 := fun j' ↦ by
    rw [sq, X_eq_monomial, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      mul_one, mul_one]; congr 1; ac_rfl
  have hloc_nonneg : ∀ g ∈ P.cliqueIneqSet k, g.totalDegree ≤ 2 →
      0 ≤ L (g * monomial (α + α) 1) := fun g hg hdeg ↦ by
    obtain ⟨i, rfl⟩ := P.mem_cliqueIneqSet_iff.1 hg
    have hloc := hL_all k i
    rw [P.cliqueLocalizingMatrix_def, posSemidef_localizingMatrix_iff] at hloc
    exact hloc _ (hα_sos.mono (Nat.sub_le_sub_left (polyHalfDegree_le_iff.2 hdeg) κ))
  have hdegX2 : ∀ j' : P.cliques k, ((X j' : MvPolynomial (P.cliques k) ℝ) ^ 2).totalDegree ≤ 2 :=
    fun j' ↦ by
      have := totalDegree_X_le_one j'
      have := MvPolynomial.totalDegree_pow (X j' : MvPolynomial (P.cliques k) ℝ) 2; omega
  rcases hbound.2 k with hball | hbox
  · have hnonneg := hloc_nonneg _ hball (le_trans (MvPolynomial.totalDegree_sub _ _)
      (max_le (by rw [MvPolynomial.totalDegree_C]; omega)
        (totalDegree_sum_le Finset.univ _ fun j' _ ↦ hdegX2 j')))
    rw [sub_mul, Finset.sum_mul, map_sub, map_sum, MvPolynomial.C_mul', map_smul,
      smul_eq_mul] at hnonneg
    have hterm_le : L (monomial ((α + Finsupp.single j 1) + (α + Finsupp.single j 1)) 1) ≤
        ∑ j' : P.cliques k, L ((X j' : MvPolynomial (P.cliques k) ℝ) ^ 2 * monomial (α + α) 1) := by
      rw [← hmul_sq j]
      refine Finset.single_le_sum (f := fun j' : P.cliques k ↦
        L ((X j' : MvPolynomial (P.cliques k) ℝ) ^ 2 * monomial (α + α) 1)) (fun j' _ ↦ ?_)
        (Finset.mem_univ j)
      rw [hmul_sq j']; exact hsq_nonneg _ (by rw [map_add, Finsupp.degree_single]; omega)
    have hleB := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((P.cliques k).card * R k ^ 2))
      (hsq_nonneg α (by omega))
    linarith
  · have hnonneg := hloc_nonneg _ (hbox j)
      (le_trans (MvPolynomial.totalDegree_sub _ _)
        (max_le (by rw [MvPolynomial.totalDegree_C]; omega) (hdegX2 j)))
    rw [sub_mul, map_sub, hmul_sq j, MvPolynomial.C_mul', map_smul, smul_eq_mul] at hnonneg
    have hcard_pos : (1 : ℝ) ≤ (P.cliques k).card := by
      exact_mod_cast (Finset.card_pos.2 ⟨j.1, j.2⟩)
    have hRle : R k ^ 2 ≤ B := le_trans (by nlinarith [sq_nonneg (R k)]) (le_max_right 1 _)
    have hleB := mul_le_mul_of_nonneg_right hRle (hsq_nonneg α (by omega))
    linarith

private lemma clique_moment_diag_bound {d N : ℕ} {P : ChainSparsePOP d N} {R : Fin N → ℝ}
    (hbound : P.HasCliqueBallOrBoxBounds R) {κ : ℕ} (hκ : 1 ≤ κ)
    {φ : (Fin d →₀ ℕ) → ℝ} (hφ : P.IsSparseMomentFeasible κ φ) (k : Fin N) :
    let L := cliqueRiesz (P.cliques k) φ
    let B : ℝ := max 1 ((P.cliques k).card * R k ^ 2)
    ∀ (n : ℕ) (α : P.cliques k →₀ ℕ), α.degree = n → n ≤ κ →
      L (monomial (α + α) 1) ≤ B ^ n := by
  intro L B n
  have hφ0 : φ 0 = 1 := (ChainSparsePOP.isSparseMomentFeasible_iff.1 hφ).1
  induction n with
  | zero => intro α hα _; rw [(Finsupp.degree_eq_zero_iff α).1 hα, add_zero,
      MvPolynomial.monomial_zero', MvPolynomial.C_1, cliqueRiesz_one, hφ0, pow_zero]
  | succ n ih =>
    intro α hα hn
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.2
      (show α ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hα; omega)
    obtain ⟨hadd, hdeg⟩ := finsupp_degree_sub_single α j
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hj))
    let α' := α - Finsupp.single j 1
    have hα'_deg : α'.degree = n := by dsimp only [α']; omega
    calc L (monomial (α + α) 1)
        = L (monomial ((α' + Finsupp.single j 1) + (α' + Finsupp.single j 1)) 1) := by rw [hadd]
      _ ≤ B * L (monomial (α' + α') 1) :=
          clique_moment_step_bound hbound hκ hφ k (α := α') (by omega) j
      _ ≤ B * B ^ n := mul_le_mul_of_nonneg_left (ih α' hα'_deg (by omega))
          (le_trans zero_le_one (le_max_left _ _))
      _ = B ^ (n + 1) := by rw [pow_succ']

private lemma clique_moment_abs_bound {d N : ℕ} {P : ChainSparsePOP d N} {R : Fin N → ℝ}
    (hbound : P.HasCliqueBallOrBoxBounds R) {κ : ℕ} (hκ : 1 ≤ κ)
    {φ : (Fin d →₀ ℕ) → ℝ} (hφ : P.IsSparseMomentFeasible κ φ) (k : Fin N)
    {γ : P.cliques k →₀ ℕ} (hγ : γ.degree ≤ 2 * κ) :
    |cliqueRiesz (P.cliques k) φ (monomial γ 1)| ≤
      (max 1 ((P.cliques k).card * R k ^ 2)) ^ κ := by
  let L := cliqueRiesz (P.cliques k) φ
  let B : ℝ := max 1 ((P.cliques k).card * R k ^ 2)
  obtain ⟨α, β, rfl, hα_le, hβ_le⟩ := exists_add_of_degree_eq γ.degree γ rfl
  have hα : α.degree ≤ κ := by omega
  have hβ : β.degree ≤ κ := by omega
  have hM : (momentMatrix κ L).PosSemidef := by
    simpa [P.cliqueMomentMatrix_def] using (ChainSparsePOP.isSparseMomentFeasible_iff.1 hφ).2.1 k
  have hdegα := le_trans (totalDegree_monomial_le_degree α 1) hα
  have hdegβ := le_trans (totalDegree_monomial_le_degree β 1) hβ
  have hp1 := (posSemidef_momentMatrix_iff.1 hM) _ (isBoundedDegreeSOS_sq
    (le_trans (MvPolynomial.totalDegree_add _ _) (max_le hdegα hdegβ)))
  have hp2 := (posSemidef_momentMatrix_iff.1 hM) _ (isBoundedDegreeSOS_sq
    (le_trans (MvPolynomial.totalDegree_sub _ _) (max_le hdegα hdegβ)))
  have hm : ∀ u v : P.cliques k →₀ ℕ,
      monomial u (1 : ℝ) * monomial v 1 = monomial (u + v) 1 :=
    fun u v ↦ by rw [MvPolynomial.monomial_mul_monomial, mul_one]
  have hexp1 : (monomial α (1 : ℝ) + monomial β 1) ^ 2 =
      monomial (α + α) 1 + (2 : ℝ) • monomial (α + β) 1 + monomial (β + β) 1 := by
    rw [add_sq, sq, sq, hm, hm, mul_assoc, hm, two_smul]; ring
  have hexp2 : (monomial α (1 : ℝ) - monomial β 1) ^ 2 =
      monomial (α + α) 1 - (2 : ℝ) • monomial (α + β) 1 + monomial (β + β) 1 := by
    rw [sub_sq, sq, sq, hm, hm, mul_assoc, hm, two_smul]; ring
  rw [hexp1, map_add, map_add, map_smul, smul_eq_mul] at hp1
  rw [hexp2, map_add, map_sub, map_smul, smul_eq_mul] at hp2
  have hdα := le_trans (clique_moment_diag_bound hbound hκ hφ k α.degree α rfl hα)
    (pow_le_pow_right₀ (le_max_left 1 _) hα)
  have hdβ := le_trans (clique_moment_diag_bound hbound hκ hφ k β.degree β rfl hβ)
    (pow_le_pow_right₀ (le_max_left 1 _) hβ)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### 3. Finite-Dimensional Reduction and Theorem 1(i): Solvability -/

private lemma cliqueRiesz_eq_sum_boundedDegree {d : ℕ} (I : Finset (Fin d)) (m : ℕ)
    (φ : (Fin d →₀ ℕ) → ℝ) {p : MvPolynomial I ℝ} (hp : p.totalDegree ≤ m) :
    cliqueRiesz I φ p =
      ∑ α : BoundedDegreeIndex I m, p.coeff α.1 * φ (α.1.mapDomain Subtype.val) := by
  have hp_eq : p = ∑ α : BoundedDegreeIndex I m, C (p.coeff α.1) * monomial α.1 1 := by
    ext β; rw [MvPolynomial.coeff_sum]
    by_cases hβ : β.degree ≤ m
    · rw [Finset.sum_eq_single (⟨β, hβ⟩ : BoundedDegreeIndex I m)
        (fun α _ hne ↦ by
          rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h),
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · have hcoeff0 : p.coeff β = 0 := by
        by_contra hne
        exact hβ (le_trans (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hne)) hp)
      rw [hcoeff0]
      exact (Finset.sum_eq_zero fun α _ ↦ by
        rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ α.2) hβ).symm
  conv_lhs => rw [hp_eq]
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [MvPolynomial.C_mul', map_smul, smul_eq_mul, cliqueRiesz_monomial]

private lemma cliqueRiesz_congr_on_finset {d : ℕ} (I : Finset (Fin d)) (m : ℕ)
    {φ₁ φ₂ : (Fin d →₀ ℕ) → ℝ}
    (hagree : ∀ α : BoundedDegreeIndex I m,
      φ₁ (α.1.mapDomain Subtype.val) = φ₂ (α.1.mapDomain Subtype.val))
    {p : MvPolynomial I ℝ} (hp : p.totalDegree ≤ m) :
    cliqueRiesz I φ₁ p = cliqueRiesz I φ₂ p := by
  rw [cliqueRiesz_eq_sum_boundedDegree I m φ₁ hp, cliqueRiesz_eq_sum_boundedDegree I m φ₂ hp]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [hagree α]

private lemma continuous_sum_finset_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (g : ι → X → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  revert hg
  refine Finset.induction_on s (fun _ ↦ by simpa using continuous_const) fun a t ha ih hg ↦ ?_
  have heq : (fun x ↦ ∑ i ∈ insert a t, g i x) = fun x ↦ g a x + ∑ i ∈ t, g i x :=
    funext fun _ ↦ Finset.sum_insert ha
  rw [heq]
  exact (hg a (Finset.mem_insert_self a t)).add
    (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma totalDegree_sq_linComb_le {σ : Type*} [Fintype σ] (m : ℕ)
    (v : BoundedDegreeIndex σ m → ℝ) :
    ((∑ α : BoundedDegreeIndex σ m, C (v α) * monomial α.1 1) ^ 2).totalDegree ≤ 2 * m :=
  le_trans (MvPolynomial.totalDegree_pow _ _) <| Nat.mul_le_mul_left 2 <|
    totalDegree_sum_le Finset.univ _ fun α _ ↦ by
      rw [MvPolynomial.C_mul_monomial, mul_one]
      exact le_trans (totalDegree_monomial_le_degree α.1 (v α)) α.2

/-- **Theorem 1(i) — Solvability of the Sparse Moment Relaxation**: under explicit algebraic ball
or box bounds on every clique, if `P` is feasible (`∃ z₀, P.IsFeasible z₀`), `0 < N`,
`P.IsValidOrder κ`, and `1 ≤ κ`, then the order-`κ` sparse moment relaxation attains its minimum at
a feasible truncated moment sequence `φStar`. -/
theorem exists_sparseMoment_optimal {d N : ℕ} {P : ChainSparsePOP d N} {R : Fin N → ℝ}
    (hN : 0 < N) (hne : ∃ z₀, P.IsFeasible z₀) (hbound : P.HasCliqueBallOrBoxBounds R)
    {κ : ℕ} (hord : P.IsValidOrder κ) (hκ : 1 ≤ κ) :
    ∃ φStar : (Fin d →₀ ℕ) → ℝ,
      P.IsSparseMomentFeasible κ φStar ∧
      (∀ φ, P.IsSparseMomentFeasible κ φ → P.momentObj φStar ≤ P.momentObj φ) ∧
      BddBelow (P.relaxObjSet κ) ∧
      P.momentObj φStar = P.relaxVal κ := by
  classical
  obtain ⟨hord_obj, hord_ineq, hord_eq⟩ := ChainSparsePOP.isValidOrder_iff.1 hord
  let S : Finset (Fin d →₀ ℕ) :=
    Finset.univ.biUnion fun k : Fin N ↦
      (Finset.univ : Finset (BoundedDegreeIndex (P.cliques k) (2 * κ))).image
        fun α ↦ α.1.mapDomain Subtype.val
  have hmemS : ∀ (k : Fin N) (α : BoundedDegreeIndex (P.cliques k) (2 * κ)),
      α.1.mapDomain Subtype.val ∈ S := fun k α ↦
    Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, Finset.mem_image.2 ⟨α, Finset.mem_univ α, rfl⟩⟩
  have h0S : (0 : Fin d →₀ ℕ) ∈ S := by simpa using hmemS ⟨0, hN⟩ ⟨0, by simp⟩
  let extZero : (S → ℝ) → ((Fin d →₀ ℕ) → ℝ) := fun y γ ↦ if hγ : γ ∈ S then y ⟨γ, hγ⟩ else 0
  let restr : ((Fin d →₀ ℕ) → ℝ) → (S → ℝ) := fun φ γ ↦ φ γ.1
  have hagree : ∀ (φ : (Fin d →₀ ℕ) → ℝ) (k : Fin N)
      (α : BoundedDegreeIndex (P.cliques k) (2 * κ)),
      extZero (restr φ) (α.1.mapDomain Subtype.val) = φ (α.1.mapDomain Subtype.val) :=
    fun _ k α ↦ by simp [extZero, restr, hmemS k α]
  have hcont_riesz : ∀ (k : Fin N) (p : MvPolynomial (P.cliques k) ℝ),
      p.totalDegree ≤ 2 * κ →
      Continuous (fun y : S → ℝ ↦ cliqueRiesz (P.cliques k) (extZero y) p) := fun k p hp ↦ by
    have heq : (fun y : S → ℝ ↦ cliqueRiesz (P.cliques k) (extZero y) p) =
        fun y : S → ℝ ↦ ∑ α : BoundedDegreeIndex (P.cliques k) (2 * κ),
          p.coeff α.1 * y ⟨α.1.mapDomain Subtype.val, hmemS k α⟩ := funext fun y ↦ by
      rw [cliqueRiesz_eq_sum_boundedDegree (P.cliques k) (2 * κ) (extZero y) hp]
      exact Finset.sum_congr rfl fun α _ ↦ by simp [extZero, hmemS k α]
    rw [heq]; exact continuous_sum_finset_real Finset.univ _ fun _ _ ↦
      continuous_const.mul (continuous_apply _)
  have hfeas_ext : ∀ φ, P.IsSparseMomentFeasible κ φ →
      P.IsSparseMomentFeasible κ (extZero (restr φ)) := fun φ hφ ↦ by
    obtain ⟨h0, hM, hL, hE⟩ := ChainSparsePOP.isSparseMomentFeasible_iff.1 hφ
    refine ChainSparsePOP.isSparseMomentFeasible_iff.2
      ⟨by simp [extZero, restr, h0S, h0], fun k ↦ ?_, fun k i ↦ ?_, fun k j ↦ ?_⟩
    · convert hM k using 1; ext α β
      rw [P.cliqueMomentMatrix_def, P.cliqueMomentMatrix_def, momentMatrix_apply,
        momentMatrix_apply]
      refine cliqueRiesz_congr_on_finset (P.cliques k) (2 * κ) (hagree φ k)
        (le_trans (totalDegree_monomial_le_degree _ 1) ?_)
      rw [map_add]; have := α.2; have := β.2; omega
    · convert hL k i using 1; ext α β
      rw [P.cliqueLocalizingMatrix_def, P.cliqueLocalizingMatrix_def, localizingMatrix_apply,
        localizingMatrix_apply]
      refine cliqueRiesz_congr_on_finset (P.cliques k) (2 * κ) (hagree φ k)
        (le_trans (MvPolynomial.totalDegree_mul _ _) ?_)
      have := hord_ineq k i; have := totalDegree_le_two_mul_polyHalfDegree (P.ineq k i)
      have := totalDegree_monomial_le_degree (α.1 + β.1) 1
      rw [map_add] at this; have := α.2; have := β.2; omega
    · convert hE k j using 1; ext α
      rw [P.cliqueLocalizingVector_def, P.cliqueLocalizingVector_def, localizingVector_apply,
        localizingVector_apply]
      refine cliqueRiesz_congr_on_finset (P.cliques k) (2 * κ) (hagree φ k)
        (le_trans (MvPolynomial.totalDegree_mul _ _) ?_)
      have := hord_eq k j; have := le_trans (totalDegree_monomial_le_degree α.1 1) α.2; omega
  have hobj_ext : ∀ φ, P.momentObj (extZero (restr φ)) = P.momentObj φ := fun φ ↦ by
    rw [P.momentObj_def, P.momentObj_def]
    exact Finset.sum_congr rfl fun k _ ↦
      cliqueRiesz_congr_on_finset (P.cliques k) (2 * κ) (hagree φ k) (hord_obj k)
  let F : Set (S → ℝ) := {y | P.IsSparseMomentFeasible κ (extZero y)}
  have hF_closed : IsClosed F := by
    have hF_eq : F = {y : S → ℝ | y ⟨0, h0S⟩ = 1} ∩
        (⋂ k : Fin N, ⋂ v : BoundedDegreeIndex (P.cliques k) κ → ℝ,
          {y | 0 ≤ dotProduct v ((P.cliqueMomentMatrix κ (extZero y) k).mulVec v)}) ∩
        (⋂ k : Fin N, ⋂ i : Fin (P.numIneq k),
          ⋂ v : BoundedDegreeIndex (P.cliques k) (κ - polyHalfDegree (P.ineq k i)) → ℝ,
          {y | 0 ≤ dotProduct v ((P.cliqueLocalizingMatrix κ (extZero y) k i).mulVec v)}) ∩
        (⋂ k : Fin N, ⋂ j : Fin (P.numEq k),
          ⋂ α : BoundedDegreeIndex (P.cliques k) (2 * κ - (P.eqCon k j).totalDegree),
          {y | P.cliqueLocalizingVector κ (extZero y) k j α = 0}) := by
      ext y
      simp only [F, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        ChainSparsePOP.isSparseMomentFeasible_iff]
      have h0_iff : extZero y 0 = 1 ↔ y ⟨0, h0S⟩ = 1 := by simp [extZero, h0S]
      have hM_iff : ∀ k, (P.cliqueMomentMatrix κ (extZero y) k).PosSemidef ↔
          ∀ v, 0 ≤ dotProduct v ((P.cliqueMomentMatrix κ (extZero y) k).mulVec v) := fun k ↦ by
        rw [P.cliqueMomentMatrix_def, Matrix.posSemidef_iff_dotProduct_mulVec]
        simp [momentMatrix_isSymm]
      have hL_iff : ∀ k i, (P.cliqueLocalizingMatrix κ (extZero y) k i).PosSemidef ↔
          ∀ v, 0 ≤ dotProduct v ((P.cliqueLocalizingMatrix κ (extZero y) k i).mulVec v) :=
        fun k i ↦ by
          rw [P.cliqueLocalizingMatrix_def, Matrix.posSemidef_iff_dotProduct_mulVec]
          simp [localizingMatrix_isSymm]
      have hE_iff : ∀ k j, P.cliqueLocalizingVector κ (extZero y) k j = 0 ↔
          ∀ α, P.cliqueLocalizingVector κ (extZero y) k j α = 0 :=
        fun _ _ ↦ ⟨fun h α ↦ by rw [h]; rfl, fun h ↦ funext h⟩
      simp only [h0_iff, hM_iff, hL_iff, hE_iff]; tauto
    rw [hF_eq]
    refine (((isClosed_eq (continuous_apply _) continuous_const).inter ?_).inter ?_).inter ?_
    · refine isClosed_iInter fun k ↦ isClosed_iInter fun v ↦ isClosed_le continuous_const ?_
      rw [show (fun y : S → ℝ ↦ dotProduct v ((P.cliqueMomentMatrix κ (extZero y) k).mulVec v)) =
          fun y ↦ cliqueRiesz (P.cliques k) (extZero y)
            ((∑ α : BoundedDegreeIndex (P.cliques k) κ, C (v α) * monomial α.1 1) ^ 2) from
        funext fun y ↦ by rw [P.cliqueMomentMatrix_def, dotProduct_momentMatrix_mulVec]]
      exact hcont_riesz k _ (totalDegree_sq_linComb_le κ v)
    · refine isClosed_iInter fun k ↦ isClosed_iInter fun i ↦ isClosed_iInter fun v ↦
        isClosed_le continuous_const ?_
      rw [show (fun y : S → ℝ ↦
            dotProduct v ((P.cliqueLocalizingMatrix κ (extZero y) k i).mulVec v)) =
          fun y ↦ cliqueRiesz (P.cliques k) (extZero y) (P.ineq k i *
            (∑ α : BoundedDegreeIndex (P.cliques k) (κ - polyHalfDegree (P.ineq k i)),
              C (v α) * monomial α.1 1) ^ 2) from
        funext fun y ↦ by rw [P.cliqueLocalizingMatrix_def, dotProduct_localizingMatrix_mulVec]]
      refine hcont_riesz k _ (le_trans (MvPolynomial.totalDegree_mul _ _) ?_)
      have := hord_ineq k i; have := totalDegree_le_two_mul_polyHalfDegree (P.ineq k i)
      have := totalDegree_sq_linComb_le (κ - polyHalfDegree (P.ineq k i)) v; omega
    · refine isClosed_iInter fun k ↦ isClosed_iInter fun j ↦ isClosed_iInter fun α ↦
        isClosed_eq ?_ continuous_const
      rw [show (fun y : S → ℝ ↦ P.cliqueLocalizingVector κ (extZero y) k j α) =
          fun y ↦ cliqueRiesz (P.cliques k) (extZero y) (P.eqCon k j * monomial α.1 1) from
        funext fun y ↦ by rw [P.cliqueLocalizingVector_def, localizingVector_apply]]
      refine hcont_riesz k _ (le_trans (MvPolynomial.totalDegree_mul _ _) ?_)
      have := hord_eq k j; have := le_trans (totalDegree_monomial_le_degree α.1 1) α.2; omega
  let Mmax : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    fun k : Fin N ↦ (max 1 ((P.cliques k).card * R k ^ 2)) ^ κ
  have hF_sub : F ⊆ Set.pi Set.univ fun _ : S ↦ Set.Icc (-Mmax) Mmax := by
    intro y hy γ _; have hγS := γ.2
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hγS
    obtain ⟨k, α, hα_eq⟩ := hγS
    have hyγ : y γ = cliqueRiesz (P.cliques k) (extZero y) (monomial α.1 1) := by
      rw [cliqueRiesz_monomial, hα_eq]; simp [extZero, γ.2]
    exact abs_le.1 (hyγ ▸ le_trans (clique_moment_abs_bound hbound hκ hy k α.2) (Finset.le_sup'
      (f := fun k : Fin N ↦ (max 1 ((P.cliques k).card * R k ^ 2)) ^ κ) (Finset.mem_univ k)))
  have hF_compact : IsCompact F :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hF_closed hF_sub
  obtain ⟨z₀, hz₀⟩ := hne
  have hF_ne : F.Nonempty :=
    ⟨restr (diracTMS z₀), hfeas_ext _ (diracTMS_isSparseMomentFeasible P κ hz₀)⟩
  have hobj_cont : Continuous (fun y : S → ℝ ↦ P.momentObj (extZero y)) := by
    rw [show (fun y : S → ℝ ↦ P.momentObj (extZero y)) =
        fun y : S → ℝ ↦ ∑ k : Fin N, cliqueRiesz (P.cliques k) (extZero y) (P.obj k) from
      funext fun y ↦ P.momentObj_def (extZero y)]
    exact continuous_sum_finset_real Finset.univ _ fun k _ ↦ hcont_riesz k (P.obj k) (hord_obj k)
  obtain ⟨yStar, hyStar_mem, hyStar_min⟩ := hF_compact.exists_isMinOn hF_ne hobj_cont.continuousOn
  have hmin : ∀ φ, P.IsSparseMomentFeasible κ φ → P.momentObj (extZero yStar) ≤ P.momentObj φ :=
    fun φ hφ ↦ by simpa [hobj_ext φ] using hyStar_min (hfeas_ext φ hφ)
  have hleast : IsLeast (P.relaxObjSet κ) (P.momentObj (extZero yStar)) :=
    ⟨P.mem_relaxObjSet_iff.2 ⟨extZero yStar, hyStar_mem, rfl⟩, fun r hr ↦ by
      obtain ⟨φ, hφ, rfl⟩ := P.mem_relaxObjSet_iff.1 hr; exact hmin φ hφ⟩
  exact ⟨extZero yStar, hyStar_mem, hmin, hleast.bddBelow, by rw [P.relaxVal_def, hleast.csInf_eq]⟩

/-! ### 4. Theorem 1(ii): Lower Bound and Asymptotic Convergence -/

private lemma sum_update_const {N : ℕ} {M : Type*} [AddCommGroup M]
    (g : Fin N → M) (k₀ : Fin N) (c : M) :
    ∑ k : Fin N, Function.update g k₀ (g k₀ - c) k = (∑ k : Fin N, g k) - c := by
  have h1 := Finset.add_sum_erase Finset.univ (fun k ↦ Function.update g k₀ (g k₀ - c) k)
    (Finset.mem_univ k₀)
  have h2 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ k₀)
  have hrest : ∑ k ∈ Finset.univ.erase k₀, Function.update g k₀ (g k₀ - c) k =
      ∑ k ∈ Finset.univ.erase k₀, g k :=
    Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  rw [← h1, ← h2, Function.update_self, hrest]; abel

/-- **Theorem 1(ii) — Asymptotic Convergence of Sparse Moment Relaxations**: under explicit
algebraic ball or box bounds on every clique, if `0 < N` and `P` is feasible, then
`P.relaxVal κ ≤ P.optVal` for all valid orders `κ ≥ 1`, and `P.relaxVal κ → P.optVal` as
`κ → ∞`. -/
theorem tendsto_relaxVal_optVal {d N : ℕ} {P : ChainSparsePOP d N} {R : Fin N → ℝ}
    (hN : 0 < N) (hne : ∃ z₀, P.IsFeasible z₀) (hbound : P.HasCliqueBallOrBoxBounds R) :
    (∀ κ, P.IsValidOrder κ → 1 ≤ κ → P.relaxVal κ ≤ P.optVal) ∧
      Filter.Tendsto (fun κ ↦ P.relaxVal κ) Filter.atTop (nhds P.optVal) := by
  have hle_all : ∀ κ, P.IsValidOrder κ → 1 ≤ κ → P.relaxVal κ ≤ P.optVal := fun κ hord hκ ↦
    relaxVal_le_optVal (exists_sparseMoment_optimal hN hne hbound hord hκ).choose_spec.2.2.1 hne
  refine ⟨hle_all, ?_⟩
  let κ₁ : ℕ := max P.minOrder 1
  have hbdd_κ₁ := (exists_sparseMoment_optimal hN hne hbound
    (P.isValidOrder_of_minOrder_le (le_max_left _ _)) (le_max_right _ _)).choose_spec.2.2.1
  have hbdd_obj : BddBelow P.objectiveSet := ⟨P.relaxVal κ₁, fun r hr ↦ by
    obtain ⟨z, hz, rfl⟩ := P.mem_objectiveSet_iff.1 hr; exact relaxVal_le_objective hbdd_κ₁ hz⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  let k₀ : Fin N := ⟨0, hN⟩
  let fShift : ∀ k : Fin N, MvPolynomial (P.cliques k) ℝ :=
    Function.update P.obj k₀ (P.obj k₀ - C (P.optVal - ε / 2))
  have hpos : ∀ z ∈ sparsePolyBasicSet P.cliques P.cliqueEqSet P.cliqueIneqSet,
      0 < ∑ k : Fin N, MvPolynomial.eval (fun i : P.cliques k ↦ z i.1) (fShift k) := by
    intro z hz
    have hz_feas : P.IsFeasible z := ChainSparsePOP.isFeasible_iff_forall_mem_polyBasicSet.2 fun k ↦
      by simpa [globalProj_def] using (mem_sparsePolyBasicSet_iff.1 hz) k
    have hopt_le : P.optVal ≤ P.objective z := by
      rw [P.optVal_def]; exact csInf_le hbdd_obj (P.mem_objectiveSet_iff.2 ⟨z, hz_feas, rfl⟩)
    have hup : ∀ k : Fin N, MvPolynomial.eval (fun i : P.cliques k ↦ z i.1) (fShift k) =
        Function.update
          (fun j : Fin N ↦ MvPolynomial.eval (globalProj (P.cliques j) z) (P.obj j)) k₀
          (MvPolynomial.eval (globalProj (P.cliques k₀) z) (P.obj k₀) - (P.optVal - ε / 2)) k :=
      fun k ↦ by
        by_cases hk : k = k₀
        · subst hk; simp [fShift, globalProj_def]
        · simp [fShift, hk, globalProj_def]
    simp_rw [hup]; rw [sum_update_const, ← P.objective_def z]; linarith
  have hrip : HasRunningIntersection P.cliques := P.chain.hasRunningIntersection
  obtain ⟨κ₀, hκ₀⟩ := exists_sparse_degreeBounded_decomp hN hrip
    (fun k ↦ clique_archimedean_of_bounds hbound k) fShift hpos
  refine ⟨max κ₀ κ₁, fun κ hκ ↦ ?_⟩
  have hκ_ge_1 : κ₁ ≤ κ := le_trans (le_max_right _ _) hκ
  obtain ⟨q, hq_deg, hq_eq⟩ := hκ₀ κ (le_trans (le_max_left _ _) hκ)
  have hlower : P.optVal - ε / 2 ≤ P.relaxVal κ := by
    obtain ⟨z₀, hz₀⟩ := hne
    rw [P.relaxVal_def]
    refine le_csInf ⟨P.momentObj (diracTMS z₀), P.mem_relaxObjSet_iff.2 ⟨diracTMS z₀,
      diracTMS_isSparseMomentFeasible P κ hz₀, rfl⟩⟩ fun r hr ↦ ?_
    obtain ⟨φ, hφ, rfl⟩ := P.mem_relaxObjSet_iff.1 hr
    have hφ0 : φ 0 = 1 := (ChainSparsePOP.isSparseMomentFeasible_iff.1 hφ).1
    have hsum_nonneg : 0 ≤ ∑ k : Fin N, cliqueRiesz (P.cliques k) φ (q k) :=
      Finset.sum_nonneg fun k _ ↦
        sosLowerBound_le_momentLowerBound (isMomentRelaxationFeasible_cliqueRiesz hφ k)
          (by simpa using hq_deg k)
    have hsum_eq : ∑ k : Fin N, cliqueRiesz (P.cliques k) φ (q k) =
        ∑ k : Fin N, cliqueRiesz (P.cliques k) φ (fShift k) := by
      simp only [cliqueRiesz_apply, ← map_sum, hq_eq]
    have hup : ∀ k : Fin N, cliqueRiesz (P.cliques k) φ (fShift k) =
        Function.update (fun j : Fin N ↦ cliqueRiesz (P.cliques j) φ (P.obj j))
          k₀ (cliqueRiesz (P.cliques k₀) φ (P.obj k₀) - (P.optVal - ε / 2)) k := fun k ↦ by
      by_cases hk : k = k₀
      · subst hk; dsimp only [fShift]
        rw [Function.update_self, Function.update_self, map_sub,
          MvPolynomial.C_eq_smul_one, map_smul, cliqueRiesz_one, hφ0, smul_eq_mul, mul_one]
      · simp [fShift, hk]
    rw [hsum_eq] at hsum_nonneg; simp_rw [hup] at hsum_nonneg
    rw [sum_update_const, ← P.momentObj_def φ] at hsum_nonneg; linarith
  have hupper := hle_all κ (P.isValidOrder_of_minOrder_le (le_trans (le_max_left _ _) hκ_ge_1))
    (le_trans (le_max_right _ _) hκ_ge_1)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-! ### 5. Theorem 1(iii): Rank-One Tightness and Minimizer Extraction -/

private lemma cliqueRiesz_eq_eval_of_rank_one {d N : ℕ} {P : ChainSparsePOP d N} {κ : ℕ}
    {φStar : (Fin d →₀ ℕ) → ℝ} (hκ : 1 ≤ κ) (hφ : P.IsSparseMomentFeasible κ φStar)
    (k : Fin N) (hrank : (P.cliqueMomentMatrix κ φStar k).rank = 1) :
    let zStar : Fin d → ℝ := fun j ↦ φStar (Finsupp.single j 1)
    ∀ p : MvPolynomial (P.cliques k) ℝ, p.totalDegree ≤ 2 * κ →
      cliqueRiesz (P.cliques k) φStar p =
        MvPolynomial.eval (globalProj (P.cliques k) zStar) p := by
  intro zStar
  obtain ⟨hφ0, hM_all, _, _⟩ := ChainSparsePOP.isSparseMomentFeasible_iff.1 hφ
  let L := cliqueRiesz (P.cliques k) φStar
  have hL1 : L 1 = 1 := by rw [cliqueRiesz_one, hφ0]
  have hPSD : (momentMatrix κ L).PosSemidef := by simpa [P.cliqueMomentMatrix_def] using hM_all k
  have hrk : (momentMatrix κ L).rank = 1 := by simpa [P.cliqueMomentMatrix_def] using hrank
  have hflat : IsFlatMomentMatrix κ 1 L := isFlatMomentMatrix_iff.2 ⟨le_rfl, hκ, by
    have := one_le_rank_momentMatrix_of_map_one (d := κ - 1) hL1
    have := rank_momentMatrix_mono (L := L) (Nat.sub_le κ 1); omega⟩
  obtain ⟨pts, w, _, _, _, hw_sum, _, hrep, _, _⟩ :=
    exists_atomic_rep_of_isFlatMomentMatrix hPSD hflat
  let e1 : Fin (momentMatrix κ L).rank ≃ Fin 1 := finCongr hrk
  let i0 : Fin (momentMatrix κ L).rank := e1.symm 0
  have hsum_single : ∀ g : Fin (momentMatrix κ L).rank → ℝ, ∑ i, g i = g i0 := fun g ↦
    Finset.sum_eq_single i0 (fun i _ hne ↦ absurd (e1.injective (Subsingleton.elim _ _)) hne)
      (fun h ↦ absurd (Finset.mem_univ i0) h)
  have hw0 : w i0 = 1 := by rw [← hsum_single w, hw_sum, hL1]
  have hrep1 : ∀ p : MvPolynomial (P.cliques k) ℝ, p.totalDegree ≤ 2 * κ →
      L p = MvPolynomial.eval (pts i0) p := fun p hp ↦ by
    rw [hrep p hp, hsum_single, hw0, one_mul]
  have hpts_eq : pts i0 = globalProj (P.cliques k) zStar := by
    ext i
    have hX := hrep1 (X i) (le_trans (totalDegree_X_le_one i) (by omega))
    rw [MvPolynomial.eval_X, cliqueRiesz_X] at hX; rw [globalProj_apply]; exact hX.symm
  exact fun p hp ↦ by rw [hrep1 p hp, hpts_eq]

/-- **Theorem 1(iii) — Rank-One Tightness and Minimizer Extraction**: if an optimal sparse moment
solution `φStar` at valid order `κ ≥ 1` has rank-one clique moment matrices `M_k⋆` for all `k`,
then the extracted degree-one vector `zStar j = φStar (e_j)` is POP-feasible and globally optimal,
`P.relaxVal κ = P.optVal`, and each `M_k⋆` equals `P.rankOneMomentMatrix κ zStar k`. -/
theorem relaxVal_eq_optVal_of_rank_one {d N : ℕ} {P : ChainSparsePOP d N} {κ : ℕ}
    {φStar : (Fin d →₀ ℕ) → ℝ}
    (hord : P.IsValidOrder κ) (hκ : 1 ≤ κ)
    (hφ : P.IsSparseMomentFeasible κ φStar)
    (hrank : ∀ k : Fin N, (P.cliqueMomentMatrix κ φStar k).rank = 1)
    (hopt : ∀ φ, P.IsSparseMomentFeasible κ φ → P.momentObj φStar ≤ P.momentObj φ) :
    let zStar : Fin d → ℝ := fun j ↦ φStar (Finsupp.single j 1)
    P.IsFeasible zStar ∧
      P.objective zStar = P.optVal ∧
      P.relaxVal κ = P.optVal ∧
      (∀ k : Fin N, P.cliqueMomentMatrix κ φStar k = P.rankOneMomentMatrix κ zStar k) := by
  intro zStar
  obtain ⟨hord_obj, hord_ineq, hord_eq⟩ := ChainSparsePOP.isValidOrder_iff.1 hord
  obtain ⟨_, _, hL_all, hE_all⟩ := ChainSparsePOP.isSparseMomentFeasible_iff.1 hφ
  have heval := fun k ↦ cliqueRiesz_eq_eval_of_rank_one hκ hφ k (hrank k)
  have hz_feas : P.IsFeasible zStar := by
    refine ChainSparsePOP.isFeasible_iff.2 ⟨fun k i ↦ ?_, fun k j ↦ ?_⟩
    · rw [← heval k (P.ineq k i) (le_trans (totalDegree_le_two_mul_polyHalfDegree _)
        (Nat.mul_le_mul_left 2 (hord_ineq k i)))]
      have hloc := hL_all k i
      rw [P.cliqueLocalizingMatrix_def, posSemidef_localizingMatrix_iff] at hloc
      simpa using hloc 1 (isBoundedDegreeSOS_one _)
    · rw [← heval k (P.eqCon k j) (hord_eq k j)]
      have hvec := hE_all k j
      rw [P.cliqueLocalizingVector_def, localizingVector_eq_zero_iff] at hvec
      simpa using hvec 1 (by simp)
  have hobj_eq : P.momentObj φStar = P.objective zStar := by
    rw [P.momentObj_def, P.objective_def]
    exact Finset.sum_congr rfl fun k _ ↦ heval k (P.obj k) (hord_obj k)
  have hrelax_eq : P.relaxVal κ = P.momentObj φStar := by
    rw [P.relaxVal_def]
    exact IsLeast.csInf_eq ⟨P.mem_relaxObjSet_iff.2 ⟨φStar, hφ, rfl⟩, fun r hr ↦ by
      obtain ⟨φ, hφ', rfl⟩ := P.mem_relaxObjSet_iff.1 hr; exact hopt φ hφ'⟩
  have hopt_eq : P.objective zStar = P.optVal := by
    rw [P.optVal_def]
    exact (IsLeast.csInf_eq ⟨P.mem_objectiveSet_iff.2 ⟨zStar, hz_feas, rfl⟩, fun r hr ↦ by
      obtain ⟨z, hz, rfl⟩ := P.mem_objectiveSet_iff.1 hr
      rw [← hobj_eq, ← momentObj_diracTMS P z]
      exact hopt (diracTMS z) (diracTMS_isSparseMomentFeasible P κ hz)⟩).symm
  have hrank1 : ∀ k : Fin N, P.cliqueMomentMatrix κ φStar k = P.rankOneMomentMatrix κ zStar k := by
    intro k; rw [P.rankOneMomentMatrix_eq_cliqueMomentMatrix]; ext α β
    rw [P.cliqueMomentMatrix_def, P.cliqueMomentMatrix_def, momentMatrix_apply, momentMatrix_apply,
      cliqueRiesz_diracTMS_eq_aeval]
    have hdeg : (monomial (α.1 + β.1) (1 : ℝ)).totalDegree ≤ 2 * κ := by
      refine le_trans (totalDegree_monomial_le_degree _ 1) ?_
      rw [map_add]; have := α.2; have := β.2; omega
    simpa [MvPolynomial.coe_aeval_eq_eval] using heval k (monomial (α.1 + β.1) 1) hdeg
  exact ⟨hz_feas, hopt_eq, by rw [hrelax_eq, hobj_eq, hopt_eq], hrank1⟩

/-- **Theorem 1 — Convergence of Sparse Moment Relaxations**
(`thm:strom:popsdp:convergence-sparsemoment`): bundles finite-order solvability (i), lower-bound
and asymptotic convergence (ii), and rank-one tightness with minimizer extraction (iii). -/
theorem convergence_sparseMomentRelaxation {d N : ℕ} {P : ChainSparsePOP d N} {R : Fin N → ℝ}
    (hN : 0 < N) (hne : ∃ z₀, P.IsFeasible z₀) (hbound : P.HasCliqueBallOrBoxBounds R) :
    (∀ κ, P.IsValidOrder κ → 1 ≤ κ →
      ∃ φStar, P.IsSparseMomentFeasible κ φStar ∧
        (∀ φ, P.IsSparseMomentFeasible κ φ → P.momentObj φStar ≤ P.momentObj φ) ∧
        P.momentObj φStar = P.relaxVal κ) ∧
    ((∀ κ, P.IsValidOrder κ → 1 ≤ κ → P.relaxVal κ ≤ P.optVal) ∧
      Filter.Tendsto (fun κ ↦ P.relaxVal κ) Filter.atTop (nhds P.optVal)) ∧
    (∀ κ φStar, P.IsValidOrder κ → 1 ≤ κ → P.IsSparseMomentFeasible κ φStar →
      (∀ k : Fin N, (P.cliqueMomentMatrix κ φStar k).rank = 1) →
      (∀ φ, P.IsSparseMomentFeasible κ φ → P.momentObj φStar ≤ P.momentObj φ) →
      let zStar : Fin d → ℝ := fun j ↦ φStar (Finsupp.single j 1)
      P.IsFeasible zStar ∧ P.objective zStar = P.optVal ∧ P.relaxVal κ = P.optVal) := by
  refine ⟨fun κ hord hκ ↦ ?_, tendsto_relaxVal_optVal hN hne hbound,
    fun κ φStar hord hκ hφ hrank hopt ↦ ?_⟩
  · obtain ⟨φStar, hφStar, hmin, _, hval⟩ := exists_sparseMoment_optimal hN hne hbound hord hκ
    exact ⟨φStar, hφStar, hmin, hval⟩
  · obtain ⟨h1, h2, h3, _⟩ := relaxVal_eq_optVal_of_rank_one hord hκ hφ hrank hopt
    exact ⟨h1, h2, h3⟩

/-! ### 6. Sharpness Counterexample: Necessity of Algebraic Bounds -/

private lemma posSemidef_localizingMatrix_zero_of_nonneg {σ : Type*} [Finite σ]
    {g : MvPolynomial σ ℝ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hg : 0 ≤ L g) :
    (localizingMatrix 0 g L).PosSemidef := by
  have := Fintype.ofFinite σ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨localizingMatrix_isHermitian 0 g L, fun c ↦ ?_⟩
  rw [star_trivial, dotProduct_localizingMatrix_mulVec]
  let z0 : BoundedDegreeIndex σ 0 := ⟨0, by simp⟩
  have hsum : ∑ α : BoundedDegreeIndex σ 0, C (c α) * monomial α.1 (1 : ℝ) = C (c z0) :=
    (Finset.sum_eq_single z0 (fun α _ hne ↦ absurd (Subtype.ext ((Finsupp.degree_eq_zero_iff α.1).1
      (Nat.eq_zero_of_le_zero α.2))) hne) (fun h ↦ absurd (Finset.mem_univ z0) h)).trans
      (by simp [z0])
  rw [hsum, ← map_pow, mul_comm, MvPolynomial.C_mul', map_smul, smul_eq_mul]
  exact mul_nonneg (sq_nonneg _) hg

private lemma degree_le_one_fin2_cases (α : BoundedDegreeIndex (Finset.univ : Finset (Fin 2)) 1) :
    let i0 : (Finset.univ : Finset (Fin 2)) := ⟨0, Finset.mem_univ 0⟩
    let i1 : (Finset.univ : Finset (Fin 2)) := ⟨1, Finset.mem_univ 1⟩
    α.1 = 0 ∨ α.1 = Finsupp.single i0 1 ∨ α.1 = Finsupp.single i1 1 := by
  intro i0 i1
  have hsum : α.1 i0 + α.1 i1 = α.1.degree := by
    rw [Finsupp.degree_eq_sum, show (Finset.univ : Finset _) = {i0, i1} by decide,
      Finset.sum_pair (by decide)]
  have hle : α.1 i0 + α.1 i1 ≤ 1 := hsum ▸ α.2
  rcases (by omega : (α.1 i0 = 0 ∧ α.1 i1 = 0) ∨ (α.1 i0 = 1 ∧ α.1 i1 = 0) ∨
      (α.1 i0 = 0 ∧ α.1 i1 = 1)) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; ext ⟨j, _⟩; fin_cases j <;> [exact h0; exact h1]
  · right; left; ext ⟨j, _⟩; fin_cases j
    · simpa [i0] using h0
    · simpa [i0, i1, Finsupp.single_apply] using h1
  · right; right; ext ⟨j, _⟩; fin_cases j
    · simpa [i0, i1, Finsupp.single_apply] using h0
    · simpa [i1] using h1

/-- **Sharpness Counterexample for Theorem 1(i)**: on the single-clique hyperbola-sector POP
`min -z₀` subject to `z₀ ≥ 1/2`, `z₁ ≥ 1/2`, `1 - z₀ z₁ ≥ 0`, the feasible set is nonempty and
satisfies the geometric bound `|z_i| ≤ 2` (`‖z(I_0)‖_∞ ≤ 2`), and `κ = 1` is a valid relaxation
order, yet the order-1 sparse moment relaxation is unbounded below (hence unsolvable). -/
theorem counterexample_thm1_unbounded_without_algebraic_bound :
    ∃ P : ChainSparsePOP 2 1,
      P.IsFeasible ![1, 1] ∧
      (∀ z : Fin 2 → ℝ, P.IsFeasible z → ∀ i : Fin 2, |z i| ≤ 2) ∧
      P.IsValidOrder 1 ∧
      ∀ M : ℝ, ∃ φ : (Fin 2 →₀ ℕ) → ℝ, P.IsSparseMomentFeasible 1 φ ∧ P.momentObj φ ≤ M := by
  let I0 : Finset (Fin 2) := Finset.univ
  let i0 : I0 := ⟨0, Finset.mem_univ 0⟩; let i1 : I0 := ⟨1, Finset.mem_univ 1⟩
  let x0 : MvPolynomial I0 ℝ := X i0; let x1 : MvPolynomial I0 ℝ := X i1
  let cliques : Fin 1 → Finset (Fin 2) := fun _ ↦ I0
  let P : ChainSparsePOP 2 1 := ⟨cliques,
    hasChainSparsity_iff.2 ⟨isCliqueCover_iff.2 (by simp [cliques, I0]),
      hasChainRunningIntersection_iff.2 (fun k hk ↦ absurd hk (by omega))⟩,
    fun _ ↦ -x0, fun _ ↦ 3, fun _ ↦ ![x0 - C (1 / 2), x1 - C (1 / 2), 1 - x0 * x1],
    fun _ ↦ 0, fun _ ↦ Fin.elim0⟩
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · refine ChainSparsePOP.isFeasible_iff.2 ⟨fun k i ↦ ?_, fun _ j ↦ Fin.elim0 j⟩
    cases Fin.eq_zero k; fin_cases i <;> simp [P, x0, x1, i0, i1, globalProj_def] <;> norm_num
  · intro z hz i
    obtain ⟨hineq, _⟩ := ChainSparsePOP.isFeasible_iff.1 hz
    have h0 : 0 ≤ z 0 - 1 / 2 := by simpa [P, x0, i0, globalProj_def] using hineq 0 0
    have h1 : 0 ≤ z 1 - 1 / 2 := by simpa [P, x1, i1, globalProj_def] using hineq 0 1
    have h2 : 0 ≤ 1 - z 0 * z 1 := by simpa [P, x0, x1, i0, i1, globalProj_def] using hineq 0 2
    fin_cases i
    · change |z 0| ≤ 2; rw [abs_le]; constructor <;> nlinarith
    · change |z 1| ≤ 2; rw [abs_le]; constructor <;> nlinarith
  · refine ChainSparsePOP.isValidOrder_iff.2 ⟨fun k ↦ ?_, fun k i ↦ ?_, fun _ j ↦ Fin.elim0 j⟩
    · cases Fin.eq_zero k; change (-x0).totalDegree ≤ 2
      rw [MvPolynomial.totalDegree_neg]; exact le_trans (totalDegree_X_le_one i0) (by omega)
    · cases Fin.eq_zero k; rw [polyHalfDegree_le_iff]; fin_cases i
      · exact le_trans (MvPolynomial.totalDegree_sub _ _)
          (max_le (le_trans (totalDegree_X_le_one i0) (by omega)) (by simp))
      · exact le_trans (MvPolynomial.totalDegree_sub _ _)
          (max_le (le_trans (totalDegree_X_le_one i1) (by omega)) (by simp))
      · change (1 - (X i0 : MvPolynomial I0 ℝ) * X i1).totalDegree ≤ 2
        refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) ?_)
        have := totalDegree_X_le_one i0; have := totalDegree_X_le_one i1
        have := MvPolynomial.totalDegree_mul (X i0 : MvPolynomial I0 ℝ) (X i1); omega
  · intro M
    let t : ℝ := max 1 (-M)
    have ht1 : 1 ≤ t := le_max_left _ _
    have htM : -t ≤ M := by have : -M ≤ t := le_max_right _ _; linarith
    let φ : (Fin 2 →₀ ℕ) → ℝ := fun α ↦ match α 0, α 1 with
      | 0, 0 => 1 | 1, 0 => t | 0, 1 => 1 / 2 | 2, 0 => 2 * t ^ 2 | 0, 2 => 1 | _, _ => 0
    have hφ0 : φ 0 = 1 := rfl
    have hL1 : cliqueRiesz I0 φ 1 = 1 := by rw [cliqueRiesz_one, hφ0]
    have hLx0 : cliqueRiesz I0 φ x0 = t := by rw [cliqueRiesz_X]; simp [φ, i0]
    have hLx1 : cliqueRiesz I0 φ x1 = 1 / 2 := by rw [cliqueRiesz_X]; simp [φ, i1]
    have hLx_sq : ∀ j : I0, cliqueRiesz I0 φ (X j ^ 2) = φ (Finsupp.single j.1 2) := fun j ↦ by
      rw [sq, X_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add,
        cliqueRiesz_monomial, Finsupp.mapDomain_single]
    have hLx0sq : cliqueRiesz I0 φ (x0 ^ 2) = 2 * t ^ 2 := by rw [hLx_sq i0]; simp [φ, i0]
    have hLx1sq : cliqueRiesz I0 φ (x1 ^ 2) = 1 := by rw [hLx_sq i1]; simp [φ, i1]
    have hmul01 : x0 * x1 = monomial (Finsupp.single i0 1 + Finsupp.single i1 1) (1 : ℝ) := by
      dsimp only [x0, x1]; rw [X_eq_monomial, X_eq_monomial, MvPolynomial.monomial_mul_monomial,
        mul_one]
    have hLx01 : cliqueRiesz I0 φ (x0 * x1) = 0 := by
      rw [hmul01, cliqueRiesz_monomial, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single]; simp [φ, i0, i1]
    refine ⟨φ, ChainSparsePOP.isSparseMomentFeasible_iff.2 ⟨hφ0, fun k ↦ ?_, fun k i ↦ ?_,
      fun _ j ↦ Fin.elim0 j⟩, ?_⟩
    · cases Fin.eq_zero k
      rw [P.cliqueMomentMatrix_def, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨momentMatrix_isHermitian 1 _, fun c ↦ ?_⟩
      rw [star_trivial, dotProduct_momentMatrix_mulVec]
      let a0 : BoundedDegreeIndex I0 1 := ⟨0, by simp⟩
      let a1 : BoundedDegreeIndex I0 1 := ⟨Finsupp.single i0 1, by simp⟩
      let a2 : BoundedDegreeIndex I0 1 := ⟨Finsupp.single i1 1, by simp⟩
      have hne01 : a0 ≠ a1 := fun h ↦ by simpa [a0, a1] using congrArg (fun x ↦ x.1 i0) h
      have hne02 : a0 ≠ a2 := fun h ↦ by simpa [a0, a2] using congrArg (fun x ↦ x.1 i1) h
      have hne12 : a1 ≠ a2 := fun h ↦ by simpa [a1, a2, i0, i1] using congrArg (fun x ↦ x.1 i0) h
      have huniv : (Finset.univ : Finset (BoundedDegreeIndex I0 1)) = {a0, a1, a2} := by
        ext α; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases degree_le_one_fin2_cases α with h | h | h <;>
          simp [a0, a1, a2, i0, i1, Subtype.ext_iff, h]
      have hpoly : ∑ α : BoundedDegreeIndex I0 1, C (c α) * monomial α.1 (1 : ℝ) =
          C (c a0) + C (c a1) * x0 + C (c a2) * x1 := by
        rw [huniv, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
          Finset.sum_singleton]
        simp only [a0, a1, a2, MvPolynomial.monomial_zero', MvPolynomial.C_1, mul_one]
        rw [← X_eq_monomial i0, ← X_eq_monomial i1]; ring
      have hexp : (C (c a0) + C (c a1) * x0 + C (c a2) * x1) ^ 2 =
          (c a0 ^ 2) • (1 : MvPolynomial I0 ℝ) + (2 * c a0 * c a1) • x0 + (2 * c a0 * c a2) • x1 +
          (c a1 ^ 2) • (x0 ^ 2) + (2 * c a1 * c a2) • (x0 * x1) + (c a2 ^ 2) • (x1 ^ 2) := by
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_pow, map_ofNat]; ring
      rw [hpoly, hexp, map_add, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul,
        map_smul, map_smul, map_smul, hL1, hLx0, hLx1, hLx0sq, hLx01, hLx1sq]
      simp only [smul_eq_mul]
      nlinarith [sq_nonneg (c a0 + t * c a1 + c a2 / 2),
        sq_nonneg (t * c a1 - c a2 / 2), sq_nonneg (c a2)]
    · cases Fin.eq_zero k; rw [P.cliqueLocalizingMatrix_def]
      have hdeg_pos : 1 ≤ (P.ineq 0 i).totalDegree := by
        have hlin : ∀ j : I0, 1 ≤ (X j - C (1 / 2 : ℝ) : MvPolynomial I0 ℝ).totalDegree := by
          intro j
          have hne0 : (0 : I0 →₀ ℕ) ≠ Finsupp.single j 1 :=
            fun h ↦ by simpa using congrFun (congrArg DFunLike.coe h) j
          have hle := MvPolynomial.le_totalDegree (p := X j - C (1 / 2 : ℝ))
            (s := Finsupp.single j 1) (MvPolynomial.mem_support_iff.2 (by
              simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne0]))
          simpa using hle
        fin_cases i
        · exact hlin i0
        · exact hlin i1
        · change 1 ≤ (1 - x0 * x1).totalDegree
          have hne0 : (0 : I0 →₀ ℕ) ≠ Finsupp.single i0 1 + Finsupp.single i1 1 := fun h ↦ by
            have := congrFun (congrArg DFunLike.coe h) i0; simp at this; omega
          have hle : (Finsupp.single i0 1 + Finsupp.single i1 1).degree ≤ _ :=
            MvPolynomial.le_totalDegree (p := 1 - x0 * x1) (MvPolynomial.mem_support_iff.2 (by
              rw [hmul01]; simp [MvPolynomial.coeff_one, MvPolynomial.coeff_monomial, hne0]))
          rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hle; omega
      have hhalf_ge : 1 ≤ polyHalfDegree (P.ineq 0 i) := by rw [polyHalfDegree_def]; omega
      have hC : cliqueRiesz I0 φ (C (1 / 2 : ℝ)) = 1 / 2 := by
        rw [MvPolynomial.C_eq_smul_one, map_smul, hL1, smul_eq_mul, mul_one]
      have hnonneg : 0 ≤ cliqueRiesz (P.cliques 0) φ (P.ineq 0 i) := by
        fin_cases i
        · change 0 ≤ cliqueRiesz I0 φ (x0 - C (1 / 2)); rw [map_sub, hLx0, hC]; linarith
        · change 0 ≤ cliqueRiesz I0 φ (x1 - C (1 / 2)); rw [map_sub, hLx1, hC]; linarith
        · change 0 ≤ cliqueRiesz I0 φ (1 - x0 * x1); rw [map_sub, hL1, hLx01]; linarith
      generalize hm : 1 - polyHalfDegree (P.ineq 0 i) = m
      obtain rfl : m = 0 := by omega
      exact posSemidef_localizingMatrix_zero_of_nonneg hnonneg
    · rw [P.momentObj_def, Fin.sum_univ_one]; change cliqueRiesz I0 φ (-x0) ≤ M
      rw [map_neg, hLx0]; exact htM

end Papers.arxiv_2406_05846
