module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiping Li, Weisheng Yan, "Receding Horizon
   Control Based Consensus Scheme in General Linear Multi-agent Systems", arXiv:1406.6167v1,
   https://arxiv.org/abs/1406.6167. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_1406_6167.Sufficient

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Numerical Examples (Section 5)

This module formalizes Section 5 (Simulation Studies) of Huiping Li and Weisheng Yan,
*Receding Horizon Control Based Consensus Scheme in General Linear Multi-agent Systems*
(`arXiv:1406.6167v1`), under standard Lean axioms:

1. **Row-stochastic spectral disk bound**: `norm_sub_one_le_one_of_mem_spectrum_normLaplacianMatrix`
   establishes `‖μ - 1‖ ≤ 1` for every eigenvalue `μ` of `normLaplacianMatrix G` under positive
   out-degrees.
2. **Section 5.1 (5-agent 1D system, `N = 3`)**: `example51Digraph`, `example51Digraph_properties`,
   `example51_controllable`, `example51_riccati_gap`, and `example51_achievesConsensus` verify the
   graph properties, controllability, `p(N) - p(N - 1) = 4 / 7 > 0`, and asymptotic consensus via
   `cor_consensus_1D_repaired` using `r_i = d_i r`.
3. **Section 5.2 (3-agent 2D system, `N = 10`)**: `example52_controllable`, `example52_riccati_gap`,
   `example52_repaired_thm3_fails_at_three_halves`, `threeAgentBenchmark_normLaplacian_charpoly`,
   `threeAgentBenchmark_normLaplacian_spectrum_mem_iff`, and `example52_achievesConsensus` verify
   controllability, `Q_N - P(N - 1) ≻ 0`, failure of the literal repaired `Δ₁ᵀ PiMat Δ₁` Loewner
   test at `μ = 3 / 2`, the exact spectrum `{0, 3 / 2}` of the normalized Laplacian, and asymptotic
   consensus via `col_sufficient_LTI_direct_consensus`.

## Main declarations

- `Papers.«arxiv-1406.6167».norm_sub_one_le_one_of_mem_spectrum_normLaplacianMatrix`
- `Papers.«arxiv-1406.6167».example51Digraph`,
  `Papers.«arxiv-1406.6167».example51Digraph_properties`,
  `Papers.«arxiv-1406.6167».example51_controllable`,
  `Papers.«arxiv-1406.6167».example51_riccati_gap`,
  `Papers.«arxiv-1406.6167».example51_achievesConsensus`
- `Papers.«arxiv-1406.6167».example52A`, `Papers.«arxiv-1406.6167».example52B`,
  `Papers.«arxiv-1406.6167».example52Q`, `Papers.«arxiv-1406.6167».example52QN`,
  `Papers.«arxiv-1406.6167».example52R`, `Papers.«arxiv-1406.6167».example52_controllable`,
  `Papers.«arxiv-1406.6167».example52_riccati_gap`,
  `Papers.«arxiv-1406.6167».example52_repaired_thm3_fails_at_three_halves`,
  `Papers.«arxiv-1406.6167».threeAgentBenchmark_normLaplacian_charpoly`,
  `Papers.«arxiv-1406.6167».threeAgentBenchmark_normLaplacian_spectrum_mem_iff`,
  `Papers.«arxiv-1406.6167».example52_achievesConsensus`

## Source correspondence & formalization notes

- `Consensus_RHC_one_column.tex` (`arXiv:1406.6167v1`):
  - Section 5 (`Consensus_RHC_one_column.tex:552-645`): Section 5.1 and Section 5.2 (see
    `README.md` `## Formalization Notes` for Section 5.2 eigenvalues `{0, 3 / 2}` vs
    `1.5 ± j 0.5`).
-/

public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_1406_6167

/-! ### 1. Row-Stochastic Gershgorin Spectral Disk Bound -/

section SpectralDisk

/-- For any finite nonempty digraph `G` with positive out-degrees, every eigenvalue `μ` of
`(normLaplacianMatrix G).map Complex.ofRealHom` lies in the closed unit disk centered at `1`,
i.e., `‖μ - 1‖ ≤ 1`. -/
theorem norm_sub_one_le_one_of_mem_spectrum_normLaplacianMatrix {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (hdeg : ∀ i, 0 < G.outDegree i) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom)) :
    ‖μ - 1‖ ≤ 1 := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
  obtain ⟨v, hv_ne, hMv⟩ := hμ
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) (fun i ↦ ‖v i‖) Finset.univ_nonempty
  have hv_pos : 0 < ‖v i₀‖ := by
    by_contra hle
    have h0 : ‖v i₀‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    apply hv_ne
    ext j
    have hj0 : ‖v j‖ ≤ 0 := h0 ▸ hi₀_max j (Finset.mem_univ j)
    exact norm_eq_zero.mp (le_antisymm hj0 (norm_nonneg _))
  have hrow_adj : ((normAdjMatrix G).map Complex.ofRealHom *ᵥ v) i₀ = (1 - μ) * v i₀ := by
    have h0 := congrFun hMv i₀
    have hlap : ∀ j : V, normLaplacianMatrix G i₀ j =
        (1 : Matrix V V ℝ) i₀ j - normAdjMatrix G i₀ j := by
      intro j
      rw [normLaplacianMatrix_eq_outLaplacian G hdeg, Matrix.outLaplacian_apply,
        outWeight_normAdjMatrix G hdeg i₀]
      by_cases hij : i₀ = j
      · subst hij
        rw [Matrix.one_apply_eq]
        simp
      · rw [Matrix.one_apply_ne hij]
        simp [hij]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Pi.smul_apply, smul_eq_mul] at h0 ⊢
    have hsum_sub : (∑ j : V, (normLaplacianMatrix G i₀ j : ℂ) * v j) =
        v i₀ - ∑ j : V, (normAdjMatrix G i₀ j : ℂ) * v j := by
      calc ∑ j : V, (normLaplacianMatrix G i₀ j : ℂ) * v j
          = ∑ j : V, (((1 : Matrix V V ℝ) i₀ j : ℂ) * v j -
              (normAdjMatrix G i₀ j : ℂ) * v j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hlap j]
              push_cast
              ring
        _ = (∑ j : V, ((1 : Matrix V V ℝ) i₀ j : ℂ) * v j) -
              ∑ j : V, (normAdjMatrix G i₀ j : ℂ) * v j := by simp only [Finset.sum_sub_distrib]
        _ = v i₀ - ∑ j : V, (normAdjMatrix G i₀ j : ℂ) * v j := by
              congr 1
              rw [Finset.sum_eq_single i₀]
              · simp
              · intro j _ hji; simp [Matrix.one_apply_ne hji.symm]
              · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
    rw [hsum_sub] at h0
    linear_combination -h0
  have hnorm_eq : ‖1 - μ‖ * ‖v i₀‖ = ‖((normAdjMatrix G).map Complex.ofRealHom *ᵥ v) i₀‖ := by
    rw [hrow_adj, norm_mul]
  have hnorm_le : ‖((normAdjMatrix G).map Complex.ofRealHom *ᵥ v) i₀‖ ≤ ‖v i₀‖ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe]
    calc ‖∑ j : V, (normAdjMatrix G i₀ j : ℂ) * v j‖
        ≤ ∑ j : V, ‖(normAdjMatrix G i₀ j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : V, normAdjMatrix G i₀ j * ‖v j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (normAdjMatrix_nonneg G i₀ j)]
      _ ≤ ∑ j : V, normAdjMatrix G i₀ j * ‖v i₀‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j))
              (normAdjMatrix_nonneg G i₀ j)
      _ = (∑ j : V, normAdjMatrix G i₀ j) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
      _ = ‖v i₀‖ := by rw [sum_normAdjMatrix_eq_one G hdeg i₀, one_mul]
  have h1m : ‖1 - μ‖ ≤ 1 := by
    have hmul : ‖1 - μ‖ * ‖v i₀‖ ≤ 1 * ‖v i₀‖ := by linarith
    exact le_of_mul_le_mul_right hmul hv_pos
  simpa [norm_sub_rev] using h1m

end SpectralDisk

/-! ### 2. Section 5.1: Five-Agent One-Dimensional Benchmark (`N = 3`) -/

section Example51

/-- Benchmark 5-agent directed communication graph with edges `0 → {1, 4}`, `1 → {2}`, `2 → {3}`,
`3 → {0, 2}`, `4 → {0, 1, 2}`. -/
@[expose] def example51Digraph : Digraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ (j = 1 ∨ j = 4)) ∨
    (i = 1 ∧ j = 2) ∨
    (i = 2 ∧ j = 3) ∨
    (i = 3 ∧ (j = 0 ∨ j = 2)) ∨
    (i = 4 ∧ (j = 0 ∨ j = 1 ∨ j = 2))

/-- Decidable adjacency instance for `example51Digraph`. -/
instance instDecidableRelExample51Digraph : DecidableRel example51Digraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (
    (i = 0 ∧ (j = 1 ∨ j = 4)) ∨
    (i = 1 ∧ j = 2) ∨
    (i = 2 ∧ j = 3) ∨
    (i = 3 ∧ (j = 0 ∨ j = 2)) ∨
    (i = 4 ∧ (j = 0 ∨ j = 1 ∨ j = 2))))

/-- Definitional expansion of `example51Digraph`. -/
lemma example51Digraph_def :
    example51Digraph = ⟨fun i j ↦
      (i = 0 ∧ (j = 1 ∨ j = 4)) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
        (i = 3 ∧ (j = 0 ∨ j = 2)) ∨ (i = 4 ∧ (j = 0 ∨ j = 1 ∨ j = 2))⟩ := rfl

/-- Adjacency characterization for `example51Digraph`. -/
@[simp, grind =] theorem example51Digraph_adj (i j : Fin 5) :
    example51Digraph.Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 4)) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
        (i = 3 ∧ (j = 0 ∨ j = 2)) ∨ (i = 4 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) := Iff.rfl

/-- Graph-theoretic properties of `example51Digraph`: loopless, positive out-degrees
`(2, 1, 1, 2, 3)`, `reverse.IsQuasiStronglyConnected` (with root `4`), and row-stochastic
`normAdjMatrix`. -/
theorem example51Digraph_properties :
    example51Digraph.IsLoopless ∧
    (∀ i : Fin 5, 0 < example51Digraph.outDegree i) ∧
    example51Digraph.reverse.IsQuasiStronglyConnected ∧
    (∀ i : Fin 5, ∑ j : Fin 5, normAdjMatrix example51Digraph i j = 1) := by
  have hloop : example51Digraph.IsLoopless := fun v hv ↦ by fin_cases v <;> simp at hv
  have hdeg : ∀ i : Fin 5, 0 < example51Digraph.outDegree i := by
    intro i
    rw [Digraph.outDegree_eq_card_filter]
    fin_cases i <;> decide
  have hconn : example51Digraph.reverse.IsQuasiStronglyConnected := by
    refine ⟨4, fun v ↦ Digraph.reflTransGen_reverse_iff.mpr ?_⟩
    fin_cases v
    · exact .single (by simp)
    · exact Relation.ReflTransGen.trans (.single (by simp : example51Digraph.Adj 1 2))
        (.trans (.single (by simp : example51Digraph.Adj 2 3))
          (.trans (.single (by simp : example51Digraph.Adj 3 0))
            (.single (by simp : example51Digraph.Adj 0 4))))
    · exact Relation.ReflTransGen.trans (.single (by simp : example51Digraph.Adj 2 3))
        (.trans (.single (by simp : example51Digraph.Adj 3 0))
          (.single (by simp : example51Digraph.Adj 0 4)))
    · exact Relation.ReflTransGen.trans (.single (by simp : example51Digraph.Adj 3 0))
        (.single (by simp : example51Digraph.Adj 0 4))
    · exact .refl
  exact ⟨hloop, hdeg, hconn, fun i ↦ sum_normAdjMatrix_eq_one example51Digraph hdeg i⟩

private lemma isControllable_finOne (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Matrix.IsControllable (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam v hv _ hBv
  apply hv
  ext i
  fin_cases i
  have h0 := congrFun hBv 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply,
    Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    Complex.coe_algebraMap, Pi.zero_apply] at h0
  have hbℂ : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  simpa using (mul_eq_zero.mp h0).resolve_left (by simpa using hbℂ)

/-- Controllability of the benchmark scalar plant `(a, b) = (2, 1)`. -/
theorem example51_controllable :
    Matrix.IsControllable ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
  isControllable_finOne 2 one_ne_zero

/-- Exact 1D Riccati calculations for `(a, b, q, qN, r, N) = (2, 1, 2, 6, 1, 3)`:
`p(3) = 6`, `p(2) = 38 / 7`, `p(3) - p(2) = 4 / 7 > 0` (`≈ 0.5714`), `p(1) = 242 / 45`, and
`α = 90 / 287`. -/
theorem example51_riccati_gap :
    riccati1D 2 1 2 6 1 0 = 6 ∧
    riccati1D 2 1 2 6 1 1 = 38 / 7 ∧
    riccati1D 2 1 2 6 1 0 - riccati1D 2 1 2 6 1 1 = 4 / 7 ∧
    riccati1D 2 1 2 6 1 2 = 242 / 45 ∧
    (2 : ℝ) * 1 / (1 + 1 ^ 2 * riccati1D 2 1 2 6 1 2) = 90 / 287 := by
  norm_num [riccati1D_zero, riccati1D_succ]

/-- Section 5.1 (`Consensus_RHC_one_column.tex:554-591`): 5-agent 1D system
(`x_i(k + 1) = 2 x_i(k) + u_i(k)`, `q = 2`, `qN = 6`, `r_i = d_i`, `N = 3`) reaches consensus. -/
theorem example51_achievesConsensus :
    AchievesConsensus (rhcClosedLoopTraj example51Digraph
        ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ (6 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun v ↦ (example51Digraph.outDegree v : ℝ) •
          ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) 3) := by
  have hprop := example51Digraph_properties
  have hdeg := hprop.2.1
  have hconn := hprop.2.2.1
  have hbase : riccati1D 2 1 2 6 1 1 ≤ 6 := by
    norm_num [riccati1D_succ, riccati1D_zero]
  refine cor_consensus_1D_repaired example51Digraph 2 1 2 6 1 (by norm_num)
    (by norm_num) zero_lt_one hbase (by decide : 0 < 3) hdeg hconn ?_
  intro μ hμ _
  have hdisk : ‖μ - 1‖ ≤ 1 :=
    norm_sub_one_le_one_of_mem_spectrum_normLaplacianMatrix example51Digraph hdeg hμ
  have hric := example51_riccati_gap
  have hp1 : riccati1D 2 1 2 6 1 (3 - 1) = 242 / 45 := hric.2.2.2.1
  rw [hp1]
  dsimp only
  have hα : (2 * 1 / (1 + 1 ^ 2 * (242 / 45 : ℝ))) = 90 / 287 := by norm_num
  rw [hα]
  have hsum : ∑ l ∈ Finset.range (3 - 1), |(90 / 287 : ℝ)| ^ l * 2 = (1 + 90 / 287) * 2 := by
    rw [show 3 - 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [hsum]
  have htd_nn : 0 ≤ |(90 / 287 : ℝ)| ^ (3 - 1) * 6 + (1 + 90 / 287) * 2 := by positivity
  calc ‖μ - 1‖ * 1 ^ 2 * (|(90 / 287 : ℝ)| ^ (3 - 1) * 6 + (1 + 90 / 287) * 2)
      ≤ 1 * 1 ^ 2 * (|(90 / 287 : ℝ)| ^ (3 - 1) * 6 + (1 + 90 / 287) * 2) := by gcongr
    _ < 1 + 1 ^ 2 * (242 / 45 : ℝ) - |2 * 1| := by norm_num

end Example51

/-! ### 3. Section 5.2: Three-Agent Two-Dimensional Benchmark (`N = 10`) -/

section Example52

private def mat2Z (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private lemma mat2Z_apply (a b c d : ℤ) (i j : Fin 2) :
    mat2Z a b c d i j = if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) :=
  rfl

/-- Benchmark 2D plant matrix `A = Matrix.of !![2, 0; 6/5, -1]`. -/
@[expose] noncomputable def example52A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then 6 / 5 else -1)

/-- Benchmark 2D input matrix `B = [1; 1]`. -/
@[expose] noncomputable def example52B : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Benchmark 2D stage state cost `Q = diag(2, 2)`. -/
@[expose] noncomputable def example52Q : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 0

/-- Benchmark 2D terminal state cost `QN = diag(15, 20)`. -/
@[expose] noncomputable def example52QN : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 15 else 0) else (if j = 0 then 0 else 20)

/-- Benchmark 2D input cost `R = 1`. -/
@[expose] noncomputable def example52R : Matrix (Fin 1) (Fin 1) ℝ := 1

private lemma isControllable_finTwo_col (A : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin 1) ℝ)
    (hdet : B 0 0 * (A * B) 1 0 - B 1 0 * (A * B) 0 0 ≠ 0) :
    Matrix.IsControllable A B := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam v hv hAv hBv
  have hBv0 : ((Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) 0 = 0 := by
    simpa using congrFun hBv 0
  have h0 : (B 0 0 : ℂ) * v 0 + (B 1 0 : ℂ) * v 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.coe_algebraMap, mul_comm] using hBv0
  have hBAv : ((Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ ((Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v)) 0 = 0 := by
    rw [hAv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hBv0, mul_zero]
  have h1 : ((A * B) 0 0 : ℂ) * v 0 + ((A * B) 1 0 : ℂ) * v 1 = 0 := by
    have hmul : Bᵀ.map (algebraMap ℝ ℂ) * Aᵀ.map (algebraMap ℝ ℂ) =
        ((A * B)ᵀ).map (algebraMap ℝ ℂ) := by
      rw [← Matrix.map_mul, ← Matrix.transpose_mul]
    rw [Matrix.mulVec_mulVec, hmul] at hBAv
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.transpose_apply, Complex.coe_algebraMap] at hBAv
    linear_combination hBAv
  have hdetℂ : ((B 0 0 : ℂ) * ((A * B) 1 0 : ℂ) - (B 1 0 : ℂ) * ((A * B) 0 0 : ℂ)) ≠ 0 := by
    exact_mod_cast hdet
  have hv0 : v 0 = 0 := by
    have hcomb : ((B 0 0 : ℂ) * ((A * B) 1 0 : ℂ) - (B 1 0 : ℂ) * ((A * B) 0 0 : ℂ)) * v 0 =
        0 := by linear_combination ((A * B) 1 0 : ℂ) * h0 - (B 1 0 : ℂ) * h1
    exact (mul_eq_zero.mp hcomb).resolve_left hdetℂ
  have hv1 : v 1 = 0 := by
    have hcomb : ((B 0 0 : ℂ) * ((A * B) 1 0 : ℂ) - (B 1 0 : ℂ) * ((A * B) 0 0 : ℂ)) * v 1 =
        0 := by linear_combination (B 0 0 : ℂ) * h1 - ((A * B) 0 0 : ℂ) * h0
    exact (mul_eq_zero.mp hcomb).resolve_left hdetℂ
  exact hv (funext fun i ↦ by fin_cases i <;> assumption)

/-- Controllability of the benchmark 2D LTI plant `(example52A, example52B)`. -/
theorem example52_controllable : Matrix.IsControllable example52A example52B := by
  refine isControllable_finTwo_col example52A example52B ?_
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, example52A, example52B]

private lemma posDef_of_twoByTwo {M : Matrix (Fin 2) (Fin 2) ℝ} (hsymm : M.IsSymm)
    (h00 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) : M.PosDef := by
  refine (Matrix.posDef_iff_dotProduct_mulVec).mpr ⟨hsymm, fun v hv ↦ ?_⟩
  have h10 : M 1 0 = M 0 1 := hsymm.apply 0 1
  have hquad : v ⬝ᵥ (M *ᵥ v) =
      M 0 0 * v 0 ^ 2 + 2 * M 0 1 * v 0 * v 1 + M 1 1 * v 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
    ring
  simp only [star_trivial]
  rw [hquad]
  have hmul : M 0 0 * (M 0 0 * v 0 ^ 2 + 2 * M 0 1 * v 0 * v 1 + M 1 1 * v 1 ^ 2) =
      (M 0 0 * v 0 + M 0 1 * v 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * v 1 ^ 2 := by ring
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    rw [hv1]
    nlinarith [sq_pos_iff.mpr hv0]
  · have hpos_rhs : 0 < (M 0 0 * v 0 + M 0 1 * v 1) ^ 2 +
        (M 0 0 * M 1 1 - M 0 1 ^ 2) * v 1 ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_iff.mpr hv1))
    nlinarith

/-- Exact one-step Riccati gap for the 2D benchmark:
`QN - riccatiStep example52A example52B example52Q example52R example52QN` equals
`[[26 / 5, -6], [-6, 82 / 9]]` (`≈ [[5.2, -6], [-6, 9.111]]`), and this matrix is strictly
positive definite. -/
theorem example52_riccati_gap :
    example52QN - Matrix.riccatiStep example52A example52B example52Q example52R example52QN =
      Matrix.of (fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 26 / 5 else -6) else (if j = 0 then -6 else 82 / 9)) ∧
    (example52QN -
      Matrix.riccatiStep example52A example52B example52Q example52R example52QN).PosDef := by
  have hHinv : (Matrix.lqrControlHessian example52B example52R example52QN)⁻¹ =
      (1 / 36 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.lqrControlHessian_def]
    ext i j; fin_cases i; fin_cases j
    norm_num [Matrix.mul_apply, example52B, example52R, example52QN]
  have heq : example52QN -
      Matrix.riccatiStep example52A example52B example52Q example52R example52QN =
      Matrix.of (fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 26 / 5 else -6) else (if j = 0 then -6 else 82 / 9)) := by
    rw [Matrix.riccatiStep_def, hHinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, example52A, example52B, example52Q, example52QN]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact posDef_of_twoByTwo (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by norm_num) (by norm_num)

private def ex52AZ : Matrix (Fin 2) (Fin 2) ℤ := mat2Z 10 0 6 (-5)
private def ex52BBTZ : Matrix (Fin 2) (Fin 2) ℤ := mat2Z 1 1 1 1

private def ex52LInt : Fin 10 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => mat2Z 150000 0 0 200000
  | 1 => mat2Z 97998 60000 60000 108887
  | 2 => mat2Z 58270 9350 9350 44219
  | 3 => mat2Z 58183 9709 9709 42343
  | 4 => mat2Z 57857 9182 9182 41490
  | 5 => mat2Z 57856 9172 9172 41383
  | 6 => mat2Z 57847 9155 9155 41348
  | 7 => mat2Z 57847 9154 9154 41342
  | 8 => mat2Z 57846 9153 9153 41341
  | 9 => mat2Z 57846 9153 9153 41341

private def ex52UInt : Fin 10 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => mat2Z 150000 0 0 200000
  | 1 => mat2Z 98002 60000 60000 108891
  | 2 => mat2Z 58275 9352 9352 44225
  | 3 => mat2Z 58188 9711 9711 42349
  | 4 => mat2Z 57862 9184 9184 41496
  | 5 => mat2Z 57861 9174 9174 41389
  | 6 => mat2Z 57852 9157 9157 41355
  | 7 => mat2Z 57852 9155 9155 41349
  | 8 => mat2Z 57852 9155 9155 41348
  | 9 => mat2Z 57852 9155 9155 41347

private def ex52DInt : Fin 10 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => mat2Z (-150000) 0 0 (-200000)
  | 1 => mat2Z (-95000) 60000 (-83333) 68889
  | 2 => mat2Z (-35442) 4232 (-6069) (-24274)
  | 3 => mat2Z (-35034) 9817 (-10881) (-3910)
  | 4 => mat2Z (-33076) 5930 (-7511) (-13724)
  | 5 => mat2Z (-33230) 7285 (-8593) (-9368)
  | 6 => mat2Z (-32940) 6508 (-7979) (-11457)
  | 7 => mat2Z (-33001) 6821 (-8228) (-10503)
  | 8 => mat2Z (-32948) 6658 (-8101) (-10955)
  | 9 => mat2Z (-32965) 6728 (-8157) (-10747)

private def sZ (L : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  10000 + L 0 0 + L 0 1 + L 1 0 + L 1 1

private def ex52RicScaledZ (L : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  sZ L • (ex52AZᵀ * L * ex52AZ + mat2Z 500000 0 0 500000) -
    ex52AZᵀ * L * ex52BBTZ * L * ex52AZ

private def ex52StepScaledZ (L : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ex52AZᵀ * (sZ L • (1 : Matrix (Fin 2) (Fin 2) ℤ) - L * ex52BBTZ)

private def isSymm2x2Z (M : Matrix (Fin 2) (Fin 2) ℤ) : Bool :=
  decide (M 0 1 = M 1 0)

private def isPd2x2Z (M : Matrix (Fin 2) (Fin 2) ℤ) : Bool :=
  decide (0 < M 0 0 ∧ M 0 1 = M 1 0 ∧ 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0)

private def frobSq2x2Z (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2

private def checkEx52StepZ (s : Fin 9) : Bool :=
  let L := ex52LInt s.castSucc
  let U := ex52UInt s.castSucc
  let L' := ex52LInt s.succ
  let U' := ex52UInt s.succ
  let D := ex52DInt s.castSucc
  let D' := ex52DInt s.succ
  let sL := sZ L
  let sU := sZ U
  let MLZ := ex52StepScaledZ L
  let dErr := (5 * sL) • D' - MLZ * D + (100000 * sL) • (1 : Matrix (Fin 2) (Fin 2) ℤ)
  let gap := (U 0 0 - L 0 0) + (U 1 1 - L 1 1)
  isSymm2x2Z L && isSymm2x2Z U && isSymm2x2Z L' && isSymm2x2Z U' &&
    isPd2x2Z L &&
    isPd2x2Z (ex52RicScaledZ L - (25 * sL) • L') &&
    isPd2x2Z ((25 * sU) • U' - ex52RicScaledZ U) &&
    isPd2x2Z ((211600 * sL ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℤ) - 10000 • (MLZᵀ * MLZ)) &&
    decide (0 ≤ gap ∧ 3 * gap ≤ 40) &&
    decide (120000 ≤ sL) &&
    decide (s.1 = 0 ∨ (∀ i j : Fin 2, |L i j| ≤ 110000)) &&
    decide (frobSq2x2Z dErr ≤ 2500 * sL ^ 2) &&
    decide (frobSq2x2Z D ≤ (if s.1 ≤ 1 then 625 else 25) * 10000 ^ 2)

private lemma ex52_steps_ok : ∀ s : Fin 9, checkEx52StepZ s = true := by decide

private lemma ex52_final_ok :
    isSymm2x2Z (ex52LInt 9) = true ∧
    isSymm2x2Z (ex52UInt 9) = true ∧
    isPd2x2Z (ex52LInt 9) = true ∧
    decide (0 ≤ (ex52UInt 9 0 0 - ex52LInt 9 0 0) + (ex52UInt 9 1 1 - ex52LInt 9 1 1) ∧
      3 * ((ex52UInt 9 0 0 - ex52LInt 9 0 0) + (ex52UInt 9 1 1 - ex52LInt 9 1 1)) ≤ 40) =
      true ∧
    decide (120000 ≤ sZ (ex52LInt 9)) = true ∧
    decide (frobSq2x2Z (ex52DInt 9) ≤ 16 * 10000 ^ 2) = true ∧
    decide (339 ^ 2 * 10000 ^ 2 ≤ 100 ^ 2 * (ex52DInt 9 0 0 ^ 2 + ex52DInt 9 1 0 ^ 2)) =
      true ∧
    decide (|10 * (ex52LInt 9 0 0 + ex52LInt 9 1 0) +
        6 * (ex52LInt 9 0 1 + ex52LInt 9 1 1)| ≤ 995000) = true ∧
    decide (|-(ex52LInt 9 0 1 + ex52LInt 9 1 1)| ≤ 59000) = true := by
  decide

private noncomputable def scaledZToR (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 10000 : ℝ) • M.map (Int.castRingHom ℝ)

private lemma scaledZToR_apply (M : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    scaledZToR M i j = (M i j : ℝ) / 10000 := by
  simp only [scaledZToR, Matrix.smul_apply, Matrix.map_apply, Int.coe_castRingHom, smul_eq_mul]
  ring

private lemma posDef_of_isPd2x2Z {M : Matrix (Fin 2) (Fin 2) ℤ} (h : isPd2x2Z M = true) :
    (M.map (Int.castRingHom ℝ)).PosDef := by
  simp only [isPd2x2Z, decide_eq_true_eq] at h
  have hsymm : (M.map (Int.castRingHom ℝ)).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h.2.1]
  have h00 : (0 : ℝ) < ((M.map (Int.castRingHom ℝ)) 0 0) := by
    simpa [Matrix.map_apply, Int.coe_castRingHom] using (Int.cast_pos.mpr h.1 : (0 : ℝ) < M 0 0)
  refine posDef_of_twoByTwo hsymm h00 ?_
  have hdet : (0 : ℝ) < ((M 0 0 * M 1 1 - M 0 1 * M 1 0 : ℤ) : ℝ) :=
    Int.cast_pos.mpr h.2.2
  simp only [Matrix.map_apply, Int.coe_castRingHom, Int.cast_sub, Int.cast_mul, h.2.1] at hdet ⊢
  linarith [sq (M 1 0 : ℝ)]

private lemma fin2_eq_zero_or_one : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
private lemma fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide
private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private lemma map_int_add (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A + B).map (Int.castRingHom ℝ) = A.map (Int.castRingHom ℝ) + B.map (Int.castRingHom ℝ) := by
  ext i j; simp

private lemma map_int_sub (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A - B).map (Int.castRingHom ℝ) = A.map (Int.castRingHom ℝ) - B.map (Int.castRingHom ℝ) := by
  ext i j; simp

private lemma map_int_smul (k : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (k • M).map (Int.castRingHom ℝ) = (k : ℝ) • M.map (Int.castRingHom ℝ) := by
  ext i j; rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply]; simp

private lemma map_nat_smul (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (k • M).map (Int.castRingHom ℝ) = (k : ℝ) • M.map (Int.castRingHom ℝ) := by
  ext i j; rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply]; simp

private lemma map_int_one :
    (1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma inv_one_add_mul_example52B {M : Matrix (Fin 2) (Fin 2) ℝ} (hsymm : M.IsSymm)
    {s : ℝ} (hs_eq : s = 1 + M 0 0 + M 0 1 + M 1 0 + M 1 1) (hs_ne : s ≠ 0) :
    (1 + M * example52B * example52R⁻¹ * example52Bᵀ)⁻¹ =
      1 - s⁻¹ • (M * (ex52BBTZ.map (Int.castRingHom ℝ))) := by
  refine Matrix.inv_eq_right_inv ?_
  have hRinv : example52R⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [example52R]
  rw [hRinv]
  have hM10 : M 1 0 = M 0 1 := hsymm.apply 0 1
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    · simp only [ex52BBTZ, mat2Z_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Int.coe_castRingHom,
        Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_two, Fin.sum_univ_one,
        example52B]
      norm_num [fin2_zero_ne_one, fin2_one_ne_zero]
      field_simp [hs_ne]
      rw [hs_eq, hM10]
      ring

private lemma inv_lqrControlHessian_example52B (P : Matrix (Fin 2) (Fin 2) ℝ)
    {s : ℝ} (hs_eq : s = 1 + P 0 0 + P 0 1 + P 1 0 + P 1 1) (hs_ne : s ≠ 0) :
    (Matrix.lqrControlHessian example52B example52R P)⁻¹ =
      s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.lqrControlHessian_def]
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, Fin.sum_univ_two, Fin.sum_univ_one, example52B,
    example52R, Matrix.of_apply]
  field_simp [hs_ne]
  rw [hs_eq]
  ring

private lemma cast_ex52RicScaledZ {P : Matrix (Fin 2) (Fin 2) ℤ} (hs : (0 : ℝ) < (sZ P : ℝ)) :
    (ex52RicScaledZ P).map (Int.castRingHom ℝ) =
      (250000 * (sZ P : ℝ)) •
        Matrix.riccatiStep example52A example52B example52Q example52R (scaledZToR P) := by
  have hs_eq : (sZ P : ℝ) / 10000 = 1 + scaledZToR P 0 0 + scaledZToR P 0 1 +
      scaledZToR P 1 0 + scaledZToR P 1 1 := by
    simp only [sZ, scaledZToR_apply, Int.cast_add, Int.cast_ofNat]
    ring
  have hHinv : (Matrix.lqrControlHessian example52B example52R (scaledZToR P))⁻¹ =
      (((sZ P : ℝ) / 10000)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    inv_lqrControlHessian_example52B (scaledZToR P) hs_eq (div_ne_zero hs.ne' (by norm_num))
  rw [Matrix.riccatiStep_def, hHinv]
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    · simp only [ex52RicScaledZ, mat2Z, ex52AZ, ex52BBTZ,
        Matrix.map_apply, Int.coe_castRingHom, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.one_apply_eq, smul_eq_mul, Fin.sum_univ_two, Fin.sum_univ_one, example52A,
        example52B, example52Q, scaledZToR_apply]
      norm_num [fin2_zero_ne_one, fin2_one_ne_zero]
      field_simp [hs.ne']
      simp only [sZ, Int.cast_add, Int.cast_ofNat]
      ring

private lemma cast_ex52StepScaledZ {P : Matrix (Fin 2) (Fin 2) ℤ}
    (hP : (scaledZToR P).PosSemidef) (hs : (0 : ℝ) < (sZ P : ℝ)) :
    (ex52StepScaledZ P).map (Int.castRingHom ℝ) =
      (5 * (sZ P : ℝ)) •
        (example52Aᵀ *
          (1 + scaledZToR P * example52B * example52R⁻¹ * example52Bᵀ)⁻¹) := by
  have hs_eq : (sZ P : ℝ) / 10000 = 1 + scaledZToR P 0 0 + scaledZToR P 0 1 +
      scaledZToR P 1 0 + scaledZToR P 1 1 := by
    simp only [sZ, scaledZToR_apply, Int.cast_add, Int.cast_ofNat]; ring
  have hinv := inv_one_add_mul_example52B hP.1.isSymm hs_eq (div_ne_zero hs.ne' (by norm_num))
  have hA : (ex52AZᵀ).map (Int.castRingHom ℝ) = (5 : ℝ) • example52Aᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [ex52AZ, mat2Z_apply, example52A]
  have hmap_mul : ∀ X Y : Matrix (Fin 2) (Fin 2) ℤ,
      (X * Y).map (Int.castRingHom ℝ) = X.map (Int.castRingHom ℝ) * Y.map (Int.castRingHom ℝ) :=
    fun X Y ↦ by ext i j; simp [Matrix.mul_apply]
  have hPmap : P.map (Int.castRingHom ℝ) = (10000 : ℝ) • scaledZToR P := by
    ext i j; simp [scaledZToR_apply]; ring
  rw [hinv, ex52StepScaledZ, hmap_mul, hA, map_int_sub, map_int_smul, map_int_one, hmap_mul,
    hPmap]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, smul_sub, smul_smul,
    ← Matrix.mul_assoc]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hs.ne']

private lemma entry_le_tr_of_loewner_2x2 {X Y : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.PosSemidef) (hYX : (Y - X).PosSemidef) :
    ∀ i j : Fin 2, |X i j| ≤ Y 0 0 + Y 1 1 := by
  have hx00 : 0 ≤ X 0 0 := hX.diag_nonneg
  have hx11 : 0 ≤ X 1 1 := hX.diag_nonneg
  have hyx00 : 0 ≤ Y 0 0 - X 0 0 := hYX.diag_nonneg
  have hyx11 : 0 ≤ Y 1 1 - X 1 1 := hYX.diag_nonneg
  have hs : X 1 0 = X 0 1 := hX.1.isSymm.apply 0 1
  have h01_p : 0 ≤ X 0 0 + X 1 1 + 2 * X 0 1 := by
    have hq := hX.dotProduct_mulVec_nonneg ![1, 1]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hs] at hq
    linarith
  have h01_m : 0 ≤ X 0 0 + X 1 1 - 2 * X 0 1 := by
    have hq := hX.dotProduct_mulVec_nonneg ![1, -1]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hs] at hq
    linarith
  intro i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
  · rw [abs_of_nonneg hx00]; linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [hs, abs_le]; constructor <;> linarith
  · rw [abs_of_nonneg hx11]; linarith

private lemma l2_opNorm_le_of_le_finTwo {M : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ≤ c * ‖x‖) : ‖M‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  have hfx : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := by
    ext i
    simp [Matrix.ofLp_toEuclideanCLM]
  rw [hfx]
  exact h x

private lemma l2_opNorm_mulVec_le_finTwo (M : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ≤ ‖M‖ * ‖x‖ := by
  have hfx : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := by
    ext i
    simp [Matrix.ofLp_toEuclideanCLM]
  rw [← hfx, ← Matrix.l2_opNorm_toEuclideanCLM M]
  exact ContinuousLinearMap.le_opNorm _ x

private lemma l2_opNorm_le_sqrt_frob_2x2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M‖ ≤ Real.sqrt (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) := by
  let S := M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2
  have hS : 0 ≤ S := by positivity
  refine l2_opNorm_le_of_le_finTwo (Real.sqrt_nonneg S) fun x ↦ ?_
  have hx_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq x, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hMx_sq : ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ^ 2 =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 1 0 * x 0 + M 1 1 * x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hcs : (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 1 0 * x 0 + M 1 1 * x 1) ^ 2 ≤
      S * (x 0 ^ 2 + x 1 ^ 2) := by
    have h0 : (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 ≤ (M 0 0 ^ 2 + M 0 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
      nlinarith [sq_nonneg (M 0 0 * x 1 - M 0 1 * x 0)]
    have h1 : (M 1 0 * x 0 + M 1 1 * x 1) ^ 2 ≤ (M 1 0 ^ 2 + M 1 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
      nlinarith [sq_nonneg (M 1 0 * x 1 - M 1 1 * x 0)]
    dsimp only [S]
    linarith
  have hsq_le : ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ^ 2 ≤ (Real.sqrt S * ‖x‖) ^ 2 := by
    rw [hMx_sq, mul_pow, Real.sq_sqrt hS, hx_sq]
    exact hcs
  nlinarith [norm_nonneg (WithLp.toLp 2 (M *ᵥ x.ofLp)),
    mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg x)]

private lemma posSemidef_example52Q : example52Q.PosSemidef :=
  (posDef_of_twoByTwo (by ext i j; fin_cases i <;> fin_cases j <;> simp [example52Q])
    (by norm_num [example52Q]) (by norm_num [example52Q])).posSemidef

private lemma posSemidef_example52QN : example52QN.PosSemidef :=
  (posDef_of_twoByTwo (by ext i j; fin_cases i <;> fin_cases j <;> simp [example52QN])
    (by norm_num [example52QN]) (by norm_num [example52QN])).posSemidef

private lemma ex52_riccatiIter_sandwich (s : Fin 10) :
    let P := Matrix.riccatiIter example52A example52B example52Q example52R example52QN s.1
    (P - scaledZToR (ex52LInt s)).PosSemidef ∧
      (scaledZToR (ex52UInt s) - P).PosSemidef := by
  have hQ := posSemidef_example52Q
  have hR : example52R.PosDef := Matrix.PosDef.one
  induction s using Fin.induction with
  | zero =>
    have h0L : scaledZToR (ex52LInt 0) = example52QN := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [scaledZToR_apply, ex52LInt, mat2Z_apply, example52QN]
    have h0U : scaledZToR (ex52UInt 0) = example52QN := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [scaledZToR_apply, ex52UInt, mat2Z_apply, example52QN]
    simp only [Fin.val_zero, Matrix.riccatiIter_zero, h0L, h0U, sub_self]
    exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
  | succ s ih =>
    have hchk := ex52_steps_ok s
    simp only [checkEx52StepZ, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hPdL⟩, hPdStepL⟩, hPdStepU⟩, _⟩, _⟩,
      hsL_ge_z⟩, _⟩, _⟩, _⟩
    have hL_psd : (scaledZToR (ex52LInt s.castSucc)).PosSemidef :=
      (posDef_of_isPd2x2Z hPdL).posSemidef.smul (by norm_num)
    have hP_psd : (Matrix.riccatiIter example52A example52B example52Q example52R
        example52QN s.castSucc.1).PosSemidef :=
      Matrix.posSemidef_riccatiIter _ _ hQ hR posSemidef_example52QN _
    have hsL_pos : (0 : ℝ) < (sZ (ex52LInt s.castSucc) : ℝ) := by
      have h12 : (120000 : ℝ) ≤ (sZ (ex52LInt s.castSucc) : ℝ) := by exact_mod_cast hsL_ge_z
      linarith
    have hsU_pos : (0 : ℝ) < (sZ (ex52UInt s.castSucc) : ℝ) := by
      have hU_psd : (scaledZToR (ex52UInt s.castSucc) -
          scaledZToR (ex52LInt s.castSucc)).PosSemidef := by
        simpa only [show scaledZToR (ex52UInt s.castSucc) - scaledZToR (ex52LInt s.castSucc) =
            (scaledZToR (ex52UInt s.castSucc) - Matrix.riccatiIter example52A example52B
              example52Q example52R example52QN s.castSucc.1) +
            (Matrix.riccatiIter example52A example52B example52Q example52R
              example52QN s.castSucc.1 - scaledZToR (ex52LInt s.castSucc)) by abel] using
          ih.2.add ih.1
      have hq := hU_psd.dotProduct_mulVec_nonneg (fun _ ↦ 1)
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, scaledZToR_apply,
        Fin.sum_univ_two] at hq
      have hle : (sZ (ex52LInt s.castSucc) : ℝ) ≤ (sZ (ex52UInt s.castSucc) : ℝ) := by
        simp only [sZ, Int.cast_add, Int.cast_ofNat]
        linarith
      linarith
    have hstepL := Matrix.posSemidef_riccatiStep_sub_riccatiStep example52A example52B hQ hR
      hL_psd ih.1
    have hstepU := Matrix.posSemidef_riccatiStep_sub_riccatiStep example52A example52B hQ hR
      hP_psd ih.2
    have hgapL : (Matrix.riccatiStep example52A example52B example52Q example52R
        (scaledZToR (ex52LInt s.castSucc)) - scaledZToR (ex52LInt s.succ)).PosSemidef := by
      have hc : (0 : ℝ) < (250000 * (sZ (ex52LInt s.castSucc) : ℝ))⁻¹ :=
        inv_pos.mpr (mul_pos (by norm_num) hsL_pos)
      have hpd := (posDef_of_isPd2x2Z hPdStepL).posSemidef.smul hc.le
      have heq : (250000 * (sZ (ex52LInt s.castSucc) : ℝ))⁻¹ •
          ((ex52RicScaledZ (ex52LInt s.castSucc) -
            (25 * sZ (ex52LInt s.castSucc)) • ex52LInt s.succ).map (Int.castRingHom ℝ)) =
          Matrix.riccatiStep example52A example52B example52Q example52R
            (scaledZToR (ex52LInt s.castSucc)) - scaledZToR (ex52LInt s.succ) := by
        rw [map_int_sub, map_int_smul, cast_ex52RicScaledZ hsL_pos]
        ext i j
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, Int.coe_castRingHom,
          smul_eq_mul, scaledZToR_apply, Int.cast_mul, Int.cast_ofNat]
        field_simp [hsL_pos.ne']; ring
      rwa [heq] at hpd
    have hgapU : (scaledZToR (ex52UInt s.succ) -
        Matrix.riccatiStep example52A example52B example52Q example52R
          (scaledZToR (ex52UInt s.castSucc))).PosSemidef := by
      have hc : (0 : ℝ) < (250000 * (sZ (ex52UInt s.castSucc) : ℝ))⁻¹ :=
        inv_pos.mpr (mul_pos (by norm_num) hsU_pos)
      have hpd := (posDef_of_isPd2x2Z hPdStepU).posSemidef.smul hc.le
      have heq : (250000 * (sZ (ex52UInt s.castSucc) : ℝ))⁻¹ •
          (((25 * sZ (ex52UInt s.castSucc)) • ex52UInt s.succ -
            ex52RicScaledZ (ex52UInt s.castSucc)).map (Int.castRingHom ℝ)) =
          scaledZToR (ex52UInt s.succ) -
            Matrix.riccatiStep example52A example52B example52Q example52R
              (scaledZToR (ex52UInt s.castSucc)) := by
        rw [map_int_sub, map_int_smul, cast_ex52RicScaledZ hsU_pos]
        ext i j
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, Int.coe_castRingHom,
          smul_eq_mul, scaledZToR_apply, Int.cast_mul, Int.cast_ofNat]
        field_simp [hsU_pos.ne']; ring
      rwa [heq] at hpd
    have hsuc : s.succ.1 = s.castSucc.1 + 1 := rfl
    rw [hsuc, Matrix.riccatiIter_succ]
    refine ⟨?_, ?_⟩
    · let Ps := Matrix.riccatiStep example52A example52B example52Q example52R
        (Matrix.riccatiIter example52A example52B example52Q example52R example52QN
          s.castSucc.1)
      let Ls := Matrix.riccatiStep example52A example52B example52Q example52R
        (scaledZToR (ex52LInt s.castSucc))
      change (Ps - scaledZToR (ex52LInt s.succ)).PosSemidef
      rw [show Ps - scaledZToR (ex52LInt s.succ) =
          (Ps - Ls) + (Ls - scaledZToR (ex52LInt s.succ)) by abel]
      exact hstepL.add hgapL
    · let Ps := Matrix.riccatiStep example52A example52B example52Q example52R
        (Matrix.riccatiIter example52A example52B example52Q example52R example52QN
          s.castSucc.1)
      let Us := Matrix.riccatiStep example52A example52B example52Q example52R
        (scaledZToR (ex52UInt s.castSucc))
      change (scaledZToR (ex52UInt s.succ) - Ps).PosSemidef
      rw [show scaledZToR (ex52UInt s.succ) - Ps =
          (scaledZToR (ex52UInt s.succ) - Us) + (Us - Ps) by abel]
      exact hgapU.add hstepU

private lemma ex52_delta_norm_bound (s : Fin 10) :
    ‖rhcDelta example52A example52B example52Q example52QN example52R 1 s.1 -
      scaledZToR (ex52DInt s)‖ ≤ if s.1 ≤ 1 then (1 / 1000 : ℝ) else (1 / 2 : ℝ) := by
  have hQ := posSemidef_example52Q
  have hQN := posSemidef_example52QN
  have hR : example52R.PosDef := Matrix.PosDef.one
  induction s using Fin.induction with
  | zero =>
    have h0 : scaledZToR (ex52DInt 0) = -example52QN := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [scaledZToR_apply, ex52DInt, mat2Z_apply, example52QN]
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, rhcDelta_zero, h0, sub_self, norm_zero]
    norm_num
  | succ s ih =>
    have hchk := ex52_steps_ok s
    simp only [checkEx52StepZ, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hPdL⟩, _⟩, _⟩, hPdML⟩, ⟨_, hgap_z⟩⟩,
      hsL_ge_z⟩, hL_bd_z⟩, hDerr_z⟩, hD_z⟩
    have hsand := ex52_riccatiIter_sandwich s.castSucc
    let P := Matrix.riccatiIter example52A example52B example52Q example52R example52QN s.castSucc.1
    let L := scaledZToR (ex52LInt s.castSucc)
    let U := scaledZToR (ex52UInt s.castSucc)
    let D := rhcDelta example52A example52B example52Q example52QN example52R 1 s.castSucc.1
    let D' := rhcDelta example52A example52B example52Q example52QN example52R 1 s.succ.1
    let Dh := scaledZToR (ex52DInt s.castSucc)
    let Dh' := scaledZToR (ex52DInt s.succ)
    let ML := example52Aᵀ * (1 + L * example52B * example52R⁻¹ * example52Bᵀ)⁻¹
    let MP :=
      rhcDeltaStepMatrix example52A example52B example52Q example52QN example52R s.castSucc.1
    have hL_psd : L.PosSemidef :=
      (posDef_of_isPd2x2Z hPdL).posSemidef.smul (by norm_num)
    have hsL_ge : (12 : ℝ) ≤ (sZ (ex52LInt s.castSucc) : ℝ) / 10000 := by
      have h12 : (120000 : ℝ) ≤ (sZ (ex52LInt s.castSucc) : ℝ) := by exact_mod_cast hsL_ge_z
      linarith
    have hsL_pos : (0 : ℝ) < (sZ (ex52LInt s.castSucc) : ℝ) := by linarith
    have hML_cast : (ex52StepScaledZ (ex52LInt s.castSucc)).map (Int.castRingHom ℝ) =
        (5 * (sZ (ex52LInt s.castSucc) : ℝ)) • ML :=
      cast_ex52StepScaledZ hL_psd hsL_pos
    have hML_norm : ‖ML‖ ≤ 92 / 100 := by
      have hc : (0 : ℝ) < (250000 * (sZ (ex52LInt s.castSucc) : ℝ) ^ 2)⁻¹ :=
        inv_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos hsL_pos))
      have hpd := (posDef_of_isPd2x2Z hPdML).posSemidef.smul hc.le
      have hmap : (250000 * (sZ (ex52LInt s.castSucc) : ℝ) ^ 2)⁻¹ •
          (((211600 * sZ (ex52LInt s.castSucc) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℤ) -
            10000 • ((ex52StepScaledZ (ex52LInt s.castSucc))ᵀ *
              ex52StepScaledZ (ex52LInt s.castSucc))).map (Int.castRingHom ℝ)) =
          (92 / 100 : ℝ) ^ 2 • 1 - MLᵀ * ML := by
        have hML_sq : ((ex52StepScaledZ (ex52LInt s.castSucc))ᵀ *
            ex52StepScaledZ (ex52LInt s.castSucc)).map (Int.castRingHom ℝ) =
            (25 * (sZ (ex52LInt s.castSucc) : ℝ) ^ 2) • (MLᵀ * ML) := by
          have h1 : ((ex52StepScaledZ (ex52LInt s.castSucc)).map (Int.castRingHom ℝ))ᵀ =
              (5 * (sZ (ex52LInt s.castSucc) : ℝ)) • MLᵀ := by
            rw [hML_cast, Matrix.transpose_smul]
          calc ((ex52StepScaledZ (ex52LInt s.castSucc))ᵀ *
                ex52StepScaledZ (ex52LInt s.castSucc)).map (Int.castRingHom ℝ)
              = ((ex52StepScaledZ (ex52LInt s.castSucc)).map (Int.castRingHom ℝ))ᵀ *
                  (ex52StepScaledZ (ex52LInt s.castSucc)).map (Int.castRingHom ℝ) := by
                ext i j; simp [Matrix.mul_apply]
            _ = (25 * (sZ (ex52LInt s.castSucc) : ℝ) ^ 2) • (MLᵀ * ML) := by
                rw [h1, hML_cast, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
        rw [map_int_sub, map_int_smul, map_nat_smul, map_int_one, hML_sq]
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast
        field_simp [hsL_pos.ne']; ring
      rw [hmap] at hpd
      refine l2_opNorm_le_of_le_finTwo (by norm_num) fun x ↦ ?_
      have hq := hpd.dotProduct_mulVec_nonneg x.ofLp
      have hx2 : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
        rw [EuclideanSpace.norm_sq_eq x]; simp [dotProduct, sq]
      have hMx2 : ‖WithLp.toLp 2 (ML *ᵥ x.ofLp)‖ ^ 2 =
          x.ofLp ⬝ᵥ ((MLᵀ * ML) *ᵥ x.ofLp) := by
        have h1 : x.ofLp ⬝ᵥ ((MLᵀ * ML) *ᵥ x.ofLp) = (ML *ᵥ x.ofLp) ⬝ᵥ (ML *ᵥ x.ofLp) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [h1, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, star_trivial, ← hx2, ← hMx2] at hq
      have hsq : ‖WithLp.toLp 2 (ML *ᵥ x.ofLp)‖ ^ 2 ≤ ((92 / 100 : ℝ) * ‖x‖) ^ 2 := by
        rw [mul_pow]; linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 (ML *ᵥ x.ofLp)), norm_nonneg x]
    have hD_err : ‖Dh' - (ML * Dh - example52Q)‖ ≤ 1 / 1000 := by
      let Derr := (5 * sZ (ex52LInt s.castSucc)) • ex52DInt s.succ -
        ex52StepScaledZ (ex52LInt s.castSucc) * ex52DInt s.castSucc +
        (100000 * sZ (ex52LInt s.castSucc)) • (1 : Matrix (Fin 2) (Fin 2) ℤ)
      have hDeq : Dh' - (ML * Dh - example52Q) =
          (5 * 10000 * (sZ (ex52LInt s.castSucc) : ℝ))⁻¹ •
            (Derr.map (Int.castRingHom ℝ)) := by
        have hQ_eq : example52Q = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j; fin_cases i <;> fin_cases j <;> norm_num [example52Q]
        have hDh'_map : (ex52DInt s.succ).map (Int.castRingHom ℝ) = (10000 : ℝ) • Dh' := by
          ext i j; simp [Dh', scaledZToR_apply]; ring
        have hMLDh_map : (5 * 10000 * (sZ (ex52LInt s.castSucc) : ℝ)) • (ML * Dh) =
            (ex52StepScaledZ (ex52LInt s.castSucc) * ex52DInt s.castSucc).map
              (Int.castRingHom ℝ) := by
          have hmul : ((ex52StepScaledZ (ex52LInt s.castSucc)).map (Int.castRingHom ℝ)) *
              (ex52DInt s.castSucc).map (Int.castRingHom ℝ) =
              (ex52StepScaledZ (ex52LInt s.castSucc) * ex52DInt s.castSucc).map
                (Int.castRingHom ℝ) := by ext i j; simp [Matrix.mul_apply]
          dsimp only [Dh, scaledZToR]
          rw [← hmul, hML_cast, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          congr 1; ring
        dsimp only [Derr]
        rw [map_int_add, map_int_sub, map_int_smul, map_int_smul, map_int_one, hDh'_map,
          ← hMLDh_map, hQ_eq]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast
        field_simp [hsL_pos.ne']; ring
      have hfrob : (Derr 0 0 : ℝ) ^ 2 + (Derr 0 1 : ℝ) ^ 2 + (Derr 1 0 : ℝ) ^ 2 +
          (Derr 1 1 : ℝ) ^ 2 ≤ 2500 * (sZ (ex52LInt s.castSucc) : ℝ) ^ 2 := by
        exact_mod_cast hDerr_z
      let M := Dh' - (ML * Dh - example52Q)
      have hfrobM : M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
        have hpos : (0 : ℝ) < (5 * 10000 * (sZ (ex52LInt s.castSucc) : ℝ)) ^ 2 :=
          sq_pos_of_pos (mul_pos (by norm_num) hsL_pos)
        calc M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2
            = ((Derr 0 0 : ℝ) ^ 2 + (Derr 0 1 : ℝ) ^ 2 + (Derr 1 0 : ℝ) ^ 2 +
                (Derr 1 1 : ℝ) ^ 2) /
                (5 * 10000 * (sZ (ex52LInt s.castSucc) : ℝ)) ^ 2 := by
              simp only [M, hDeq, Matrix.smul_apply, Matrix.map_apply, Int.coe_castRingHom,
                smul_eq_mul]; ring
          _ ≤ (2500 * (sZ (ex52LInt s.castSucc) : ℝ) ^ 2) /
                (5 * 10000 * (sZ (ex52LInt s.castSucc) : ℝ)) ^ 2 :=
              div_le_div_of_nonneg_right hfrob hpos.le
          _ = (1 / 1000 : ℝ) ^ 2 := by field_simp [hsL_pos.ne']; norm_num
      exact le_trans (l2_opNorm_le_sqrt_frob_2x2 M)
        (Real.sqrt_le_iff.mpr ⟨by norm_num, hfrobM⟩)
    have hP_psd : P.PosSemidef := Matrix.posSemidef_riccatiIter _ _ hQ hR hQN _
    have hPL_entry : ∀ i j : Fin 2, |P i j - L i j| ≤ 1 / 750 := by
      intro i j
      have hUPL : ((U - L) - (P - L)).PosSemidef := by
        simpa only [show (U - L) - (P - L) = U - P by abel] using hsand.2
      have htr : (U - L) 0 0 + (U - L) 1 1 ≤ 1 / 750 := by
        have hgap_r : 3 * (((ex52UInt s.castSucc 0 0 : ℝ) - ex52LInt s.castSucc 0 0) +
            ((ex52UInt s.castSucc 1 1 : ℝ) - ex52LInt s.castSucc 1 1)) ≤ 40 := by
          exact_mod_cast hgap_z
        simp only [U, L, Matrix.sub_apply, scaledZToR_apply]; linarith
      exact le_trans (entry_le_tr_of_loewner_2x2 hsand.1 hUPL i j) htr
    have hMP_diff : ‖MP - ML‖ ≤ if s.1 = 0 then (0 : ℝ) else 1 / 150 := by
      by_cases hs0 : s.1 = 0
      · simp only [hs0, ↓reduceIte]
        have hP0 : Matrix.riccatiIter example52A example52B example52Q example52R example52QN
            s.castSucc.1 = scaledZToR (ex52LInt s.castSucc) := by
          have hs0' : s.castSucc = 0 := Fin.ext hs0
          have h0L : scaledZToR (ex52LInt 0) = example52QN := by
            ext i j; fin_cases i <;> fin_cases j <;>
              norm_num [scaledZToR_apply, ex52LInt, mat2Z_apply, example52QN]
          rw [Fin.val_castSucc, hs0, Matrix.riccatiIter_zero, hs0', h0L]
        have hmeq : MP = ML := by
          dsimp only [MP, ML]
          rw [rhcDeltaStepMatrix_def, hP0]
        rw [hmeq, sub_self, norm_zero]
      · simp only [hs0, ↓reduceIte]
        have hL_entry : ∀ i j : Fin 2, |L i j| ≤ 11 := fun i j ↦ by
          have hr : |(ex52LInt s.castSucc i j : ℝ)| ≤ 110000 :=
            by exact_mod_cast (hL_bd_z.resolve_left hs0) i j
          dsimp only [L]
          rw [scaledZToR_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10000)]; linarith
        let sP : ℝ := 1 + P 0 0 + P 0 1 + P 1 0 + P 1 1
        let sL : ℝ := 1 + L 0 0 + L 0 1 + L 1 0 + L 1 1
        have hsL_eq : sL = (sZ (ex52LInt s.castSucc) : ℝ) / 10000 := by
          dsimp only [sL, L, sZ]; simp only [scaledZToR_apply, Int.cast_add, Int.cast_ofNat]; ring
        have hsL12 : (12 : ℝ) ≤ sL := hsL_eq ▸ hsL_ge
        have hsP12 : (12 : ℝ) ≤ sP := by
          have hq := hsand.1.dotProduct_mulVec_nonneg (fun _ ↦ 1)
          simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply,
            Fin.sum_univ_two] at hq
          dsimp only [sP, sL] at *; linarith
        have hs_diff : |sP - sL| ≤ 4 / 750 := by
          have h00 := hPL_entry 0 0; have h01 := hPL_entry 0 1
          have h10 := hPL_entry 1 0; have h11 := hPL_entry 1 1
          rw [abs_le] at h00 h01 h10 h11 ⊢; dsimp only [sP, sL]; constructor <;> linarith
        have hs_inv_diff : |sL⁻¹ - sP⁻¹| ≤ 1 / 27000 := by
          have hsLP_pos : 0 < sL * sP := mul_pos (by linarith) (by linarith)
          rw [inv_sub_inv (by linarith) (by linarith), abs_div, abs_of_pos hsLP_pos]
          have hprod : (144 : ℝ) ≤ sL * sP := by nlinarith
          calc |sP - sL| / (sL * sP) ≤ (4 / 750) / 144 :=
                div_le_div₀ (by positivity) hs_diff (by norm_num) hprod
            _ = 1 / 27000 := by norm_num
        let BBT : Matrix (Fin 2) (Fin 2) ℝ := ex52BBTZ.map (Int.castRingHom ℝ)
        have hinvP : (1 + P * example52B * example52R⁻¹ * example52Bᵀ)⁻¹ = 1 - sP⁻¹ • (P * BBT) :=
          inv_one_add_mul_example52B hP_psd.1.isSymm rfl (by linarith)
        have hinvL : (1 + L * example52B * example52R⁻¹ * example52Bᵀ)⁻¹ = 1 - sL⁻¹ • (L * BBT) :=
          inv_one_add_mul_example52B hL_psd.1.isSymm rfl (by linarith)
        let E : Matrix (Fin 2) (Fin 2) ℝ := sL⁻¹ • (L * BBT) - sP⁻¹ • (P * BBT)
        have hdiff_eq : MP - ML = example52Aᵀ * E := by
          dsimp only [MP, ML, E]
          rw [rhcDeltaStepMatrix_def, hinvP, hinvL, ← Matrix.mul_sub]
          congr 1; abel
        have hE_bd : ∀ a b : Fin 2, |E a b| ≤ 7 / 6750 := fun a b ↦ by
          have hsumBBT : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ),
              (M * BBT) a b = M a 0 + M a 1 := fun M ↦ by
            fin_cases b <;> simp [BBT, ex52BBTZ, mat2Z_apply, Matrix.mul_apply, Fin.sum_univ_two]
          have hEab : E a b = (sL⁻¹ - sP⁻¹) * (L a 0 + L a 1) +
              sP⁻¹ * ((L a 0 - P a 0) + (L a 1 - P a 1)) := by
            simp only [E, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hsumBBT]; ring
          have hLa : |L a 0 + L a 1| ≤ 22 := by
            have h0 := hL_entry a 0; have h1 := hL_entry a 1
            rw [abs_le] at h0 h1 ⊢; constructor <;> linarith
          have hLPa : |(L a 0 - P a 0) + (L a 1 - P a 1)| ≤ 2 / 750 := by
            have h0 := hPL_entry a 0; have h1 := hPL_entry a 1
            rw [abs_le] at h0 h1 ⊢; constructor <;> linarith
          have hsP_inv : sP⁻¹ ≤ 1 / 12 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
          have hsP_inv_abs : |sP⁻¹| = sP⁻¹ := abs_of_pos (inv_pos.mpr (by linarith : (0 : ℝ) < sP))
          calc |E a b| ≤ |(sL⁻¹ - sP⁻¹) * (L a 0 + L a 1)| +
                  |sP⁻¹ * ((L a 0 - P a 0) + (L a 1 - P a 1))| := by
                rw [hEab]; exact abs_add_le _ _
            _ = |sL⁻¹ - sP⁻¹| * |L a 0 + L a 1| +
                  sP⁻¹ * |(L a 0 - P a 0) + (L a 1 - P a 1)| := by
                rw [abs_mul, abs_mul, hsP_inv_abs]
            _ ≤ (1 / 27000) * 22 + (1 / 12) * (2 / 750) := by gcongr
            _ = 7 / 6750 := by norm_num
        have hM_row0 : ∀ j : Fin 2, |(example52Aᵀ * E) 0 j| ≤ 56 / 16875 := fun j ↦ by
          have h0j : (example52Aᵀ * E) 0 j = 2 * E 0 j + (6 / 5) * E 1 j := by
            simp [Matrix.mul_apply, Fin.sum_univ_two, example52A]
          have he0 := hE_bd 0 j; have he1 := hE_bd 1 j
          rw [abs_le] at he0 he1 ⊢; rw [h0j]; constructor <;> linarith
        have hM_row1 : ∀ j : Fin 2, |(example52Aᵀ * E) 1 j| ≤ 7 / 6750 := fun j ↦ by
          have h1j : (example52Aᵀ * E) 1 j = -E 1 j := by
            simp [Matrix.mul_apply, Fin.sum_univ_two, example52A]
          rw [h1j, abs_neg]; exact hE_bd 1 j
        have hfrob_diff : (MP - ML) 0 0 ^ 2 + (MP - ML) 0 1 ^ 2 +
            (MP - ML) 1 0 ^ 2 + (MP - ML) 1 1 ^ 2 ≤ (1 / 150 : ℝ) ^ 2 := by
          rw [hdiff_eq]
          have hsqle : ∀ {x c : ℝ}, |x| ≤ c → x ^ 2 ≤ c ^ 2 := fun {x c} h ↦ by
            rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
          linarith [hsqle (hM_row0 0), hsqle (hM_row0 1), hsqle (hM_row1 0), hsqle (hM_row1 1)]
        exact le_trans (l2_opNorm_le_sqrt_frob_2x2 (MP - ML))
          (Real.sqrt_le_iff.mpr ⟨by norm_num, hfrob_diff⟩)
    have hDh_norm : ‖Dh‖ ≤ if s.1 ≤ 1 then (25 : ℝ) else 5 := by
      have hfrob : Dh 0 0 ^ 2 + Dh 0 1 ^ 2 + Dh 1 0 ^ 2 + Dh 1 1 ^ 2 ≤
          if s.1 ≤ 1 then (25 : ℝ) ^ 2 else 5 ^ 2 := by
        have hr : (ex52DInt s.castSucc 0 0 : ℝ) ^ 2 + (ex52DInt s.castSucc 0 1 : ℝ) ^ 2 +
            (ex52DInt s.castSucc 1 0 : ℝ) ^ 2 + (ex52DInt s.castSucc 1 1 : ℝ) ^ 2 ≤
            (if s.1 ≤ 1 then (625 : ℝ) else 25) * 10000 ^ 2 := by
          by_cases h1 : s.1 ≤ 1 <;> simp only [h1, ↓reduceIte] at hD_z ⊢ <;> exact_mod_cast hD_z
        by_cases h1 : s.1 ≤ 1 <;> simp only [h1, ↓reduceIte] at hr ⊢ <;>
          · simp only [Dh, scaledZToR_apply]; linarith
      refine le_trans (l2_opNorm_le_sqrt_frob_2x2 Dh) ?_
      by_cases h1 : s.1 ≤ 1 <;> simp only [h1, ↓reduceIte] at hfrob ⊢ <;>
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, hfrob⟩
    have hrec : D' - Dh' = MP * (D - Dh) + (MP - ML) * Dh - (Dh' - (ML * Dh - example52Q)) := by
      have hsuc : s.succ.1 = s.castSucc.1 + 1 := rfl
      dsimp only [D']; rw [hsuc, rhcDelta_succ]
      have hP :
          rhcP example52A example52B example52Q example52QN example52R 1 s.castSucc.1 = P := by
        simpa only [one_smul] using
          smul_rhcP_eq_riccatiIter example52A example52B (zero_le_one : (0 : ℝ) ≤ 1)
            hQ hQN hR s.castSucc.1
      rw [hP, one_smul]
      change MP * D - example52Q - Dh' = _
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    have hMP_norm : ‖MP‖ ≤ 92 / 100 + if s.1 = 0 then (0 : ℝ) else 1 / 150 := by
      calc ‖MP‖ = ‖ML + (MP - ML)‖ := by rw [add_sub_cancel]
        _ ≤ ‖ML‖ + ‖MP - ML‖ := norm_add_le _ _
        _ ≤ _ := add_le_add hML_norm hMP_diff
    have htri : ‖D' - Dh'‖ ≤
        ‖MP‖ * ‖D - Dh‖ + ‖MP - ML‖ * ‖Dh‖ + ‖Dh' - (ML * Dh - example52Q)‖ := by
      rw [hrec]
      calc ‖MP * (D - Dh) + (MP - ML) * Dh - (Dh' - (ML * Dh - example52Q))‖
          ≤ ‖MP * (D - Dh) + (MP - ML) * Dh‖ + ‖Dh' - (ML * Dh - example52Q)‖ :=
            norm_sub_le _ _
        _ ≤ ‖MP * (D - Dh)‖ + ‖(MP - ML) * Dh‖ + ‖Dh' - (ML * Dh - example52Q)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ‖MP‖ * ‖D - Dh‖ + ‖MP - ML‖ * ‖Dh‖ + ‖Dh' - (ML * Dh - example52Q)‖ := by
            gcongr <;> exact Matrix.l2_opNorm_mul _ _
    have hcast : s.castSucc.1 = s.1 := rfl
    change ‖D' - Dh'‖ ≤ _
    rcases Nat.lt_trichotomy s.1 1 with hs0 | hs1 | hs2
    · have hs0_eq : s.1 = 0 := by omega
      have hDDh0 : ‖D - Dh‖ = 0 := by
        have hD0 : D = -example52QN := by dsimp only [D]; rw [hcast, hs0_eq, rhcDelta_zero]
        have hDh0 : Dh = -example52QN := by
          dsimp only [Dh]; rw [(Fin.ext hs0_eq : s.castSucc = 0)]
          ext i j; fin_cases i <;> fin_cases j <;>
            norm_num [scaledZToR_apply, ex52DInt, mat2Z_apply, example52QN]
        rw [hD0, hDh0, sub_self, norm_zero]
      have hMP_diff0 : ‖MP - ML‖ = 0 :=
        le_antisymm (by simpa only [hs0_eq, ↓reduceIte] using hMP_diff) (norm_nonneg _)
      have hs_le : s.succ.1 ≤ 1 := by rw [Fin.val_succ]; omega
      simp only [hs_le, ↓reduceIte]
      calc ‖D' - Dh'‖ ≤ ‖MP‖ * ‖D - Dh‖ + ‖MP - ML‖ * ‖Dh‖ + ‖Dh' - (ML * Dh - example52Q)‖ := htri
        _ = ‖Dh' - (ML * Dh - example52Q)‖ := by rw [hDDh0, hMP_diff0, mul_zero, zero_mul, zero_add,
            zero_add]
        _ ≤ 1 / 1000 := hD_err
    · have hs0 : s.1 ≠ 0 := by omega
      have hDDh_le : ‖D - Dh‖ ≤ 1 / 1000 := by
        simpa only [show s.castSucc.1 ≤ 1 by omega, ↓reduceIte] using ih
      have hMP_diff_le : ‖MP - ML‖ ≤ 1 / 150 := by simpa only [hs0, ↓reduceIte] using hMP_diff
      have hDh_le : ‖Dh‖ ≤ 25 := by
        simpa only [show s.1 ≤ 1 by omega, ↓reduceIte] using hDh_norm
      have hMP_le : ‖MP‖ ≤ 92 / 100 + 1 / 150 := by simpa only [hs0, ↓reduceIte] using hMP_norm
      have hs_nle : ¬ (s.succ.1 ≤ 1) := by rw [Fin.val_succ]; omega
      simp only [hs_nle, ↓reduceIte]
      have hm1 := mul_le_mul hMP_le hDDh_le (norm_nonneg _) (by norm_num)
      have hm2 := mul_le_mul hMP_diff_le hDh_le (norm_nonneg _) (by norm_num)
      linarith
    · have hs0 : s.1 ≠ 0 := by omega
      have hDDh_le : ‖D - Dh‖ ≤ 1 / 2 := by
        simpa only [show ¬ (s.castSucc.1 ≤ 1) by omega, ↓reduceIte] using ih
      have hMP_diff_le : ‖MP - ML‖ ≤ 1 / 150 := by simpa only [hs0, ↓reduceIte] using hMP_diff
      have hDh_le : ‖Dh‖ ≤ 5 := by
        simpa only [show ¬ (s.1 ≤ 1) by omega, ↓reduceIte] using hDh_norm
      have hMP_le : ‖MP‖ ≤ 92 / 100 + 1 / 150 := by simpa only [hs0, ↓reduceIte] using hMP_norm
      have hs_nle : ¬ (s.succ.1 ≤ 1) := by rw [Fin.val_succ]; omega
      simp only [hs_nle, ↓reduceIte]
      have hm1 := mul_le_mul hMP_le hDDh_le (norm_nonneg _) (by norm_num)
      have hm2 := mul_le_mul hMP_diff_le hDh_le (norm_nonneg _) (by norm_num)
      linarith

private lemma ex52_delta_nine_norm_bound :
    ‖rhcDelta example52A example52B example52Q example52QN example52R 1 (10 - 1) -
      scaledZToR (ex52DInt 9)‖ ≤ 1 / 2 := by
  have h9 := ex52_delta_norm_bound 9
  rw [show ((9 : Fin 10) : ℕ) = 10 - 1 by decide] at h9
  simpa only [show ¬ (10 - 1 ≤ 1) by decide, ↓reduceIte] using h9

private lemma dotProduct_transpose_mul_smul_inv {n : Type*} [Fintype n]
    (X : Matrix (Fin 1) n ℝ) (c : ℝ) (v : n → ℝ) :
    v ⬝ᵥ ((Xᵀ * (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * X) *ᵥ v) = c * ((X *ᵥ v) 0) ^ 2 := by
  have h1 : v ⬝ᵥ ((Xᵀ * (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * X) *ᵥ v) =
      (X *ᵥ v) ⬝ᵥ ((c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ (X *ᵥ v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, Fin.sum_univ_one, sq]

/-- Section 5.2 (`Consensus_RHC_one_column.tex:593-645`): for `A = [[2, 0], [6/5, -1]]`,
`B = [1; 1]`, `Q = 2 • 1`, `QN = diag(15, 20)`, `R = 1`, `N = 10`, the matrix-Stein test
`Q - Zᵀ Z - ‖μ - 1‖² Δ₁ᵀ Π Δ₁ ≻ 0` of `sufficient_matrix_LTI_repaired` fails at `μ = 3 / 2`. -/
theorem example52_repaired_thm3_fails_at_three_halves :
    let P₁ := Matrix.riccatiIter example52A example52B example52Q example52R example52QN (10 - 1)
    let S := Matrix.lqrControlHessian example52B example52R P₁
    let K := rhcGainKPos example52A example52B example52Q example52QN example52R 10
    let Δ₁ := rhcDelta example52A example52B example52Q example52QN example52R 1 (10 - 1)
    let Abar := example52A - example52B * K
    let Z := example52B * S⁻¹ * example52Bᵀ * P₁ * Abar
    let PiMat := (1 : Matrix (Fin 2) (Fin 2) ℝ) + example52B * S⁻¹ * example52Bᵀ
    ¬ (example52Q - Zᵀ * Z - (‖(3 / 2 : ℂ) - 1‖ ^ 2) • (Δ₁ᵀ * PiMat * Δ₁)).PosDef := by
  intro P₁ S K Δ₁ Abar Z PiMat hpd
  let Dh := scaledZToR (ex52DInt 9)
  have hQ := posSemidef_example52Q
  have hR : example52R.PosDef := Matrix.PosDef.one
  have hP₁ : P₁.PosSemidef := Matrix.posSemidef_riccatiIter _ _ hQ hR posSemidef_example52QN _
  have hS_inv : (S⁻¹).PosDef := (Matrix.posDef_lqrControlHessian example52B hR hP₁).inv
  have hΔ_diff : ‖Δ₁ - Dh‖ ≤ 1 / 2 := ex52_delta_nine_norm_bound
  have hDh_low_z : 339 ^ 2 * 10000 ^ 2 ≤
      100 ^ 2 * (ex52DInt 9 0 0 ^ 2 + ex52DInt 9 1 0 ^ 2) :=
    decide_eq_true_eq.mp ex52_final_ok.2.2.2.2.2.2.1
  let e0 : Fin 2 → ℝ := ![1, 0]
  have he0_ne : e0 ≠ 0 := fun h ↦ by simpa [e0] using congrFun h 0
  have he0_norm : ‖WithLp.toLp 2 e0‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [e0, Fin.sum_univ_two]
    nlinarith [norm_nonneg (WithLp.toLp 2 e0)]
  have hDh_e0_sq : (339 / 100 : ℝ) ^ 2 ≤ Dh 0 0 ^ 2 + Dh 1 0 ^ 2 := by
    have hr : (339 : ℝ) ^ 2 * 10000 ^ 2 ≤
        100 ^ 2 * ((ex52DInt 9 0 0 : ℝ) ^ 2 + (ex52DInt 9 1 0 : ℝ) ^ 2) := by
      exact_mod_cast hDh_low_z
    simp only [Dh, scaledZToR_apply]; linarith
  have hDh_e0_norm : (339 / 100 : ℝ) ≤ ‖WithLp.toLp 2 (Dh *ᵥ e0)‖ := by
    have hsq : (339 / 100 : ℝ) ^ 2 ≤ ‖WithLp.toLp 2 (Dh *ᵥ e0)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, add_zero, Real.norm_eq_abs, sq_abs] using hDh_e0_sq
    nlinarith [norm_nonneg (WithLp.toLp 2 (Dh *ᵥ e0))]
  have hdiff_e0_norm : ‖WithLp.toLp 2 ((Δ₁ - Dh) *ᵥ e0)‖ ≤ 1 / 2 := by
    calc ‖WithLp.toLp 2 ((Δ₁ - Dh) *ᵥ e0)‖
        ≤ ‖Δ₁ - Dh‖ * ‖WithLp.toLp 2 e0‖ :=
          l2_opNorm_mulVec_le_finTwo (Δ₁ - Dh) (WithLp.toLp 2 e0)
      _ ≤ 1 / 2 := by rw [he0_norm, mul_one]; exact hΔ_diff
  have hΔ_e0_norm : (289 / 100 : ℝ) ≤ ‖WithLp.toLp 2 (Δ₁ *ᵥ e0)‖ := by
    have htri : WithLp.toLp 2 (Dh *ᵥ e0) =
        WithLp.toLp 2 (Δ₁ *ᵥ e0) - WithLp.toLp 2 ((Δ₁ - Dh) *ᵥ e0) := by
      ext i; simp [Matrix.sub_mulVec]
    have hle : ‖WithLp.toLp 2 (Dh *ᵥ e0)‖ ≤
        ‖WithLp.toLp 2 (Δ₁ *ᵥ e0)‖ + ‖WithLp.toLp 2 ((Δ₁ - Dh) *ᵥ e0)‖ := by
      rw [htri]; exact norm_sub_le _ _
    linarith
  have hΔ_e0_sq : (289 / 100 : ℝ) ^ 2 ≤ (Δ₁ *ᵥ e0) ⬝ᵥ (Δ₁ *ᵥ e0) := by
    have hsq : (289 / 100 : ℝ) ^ 2 ≤ ‖WithLp.toLp 2 (Δ₁ *ᵥ e0)‖ ^ 2 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (Δ₁ *ᵥ e0))]
    have heq : ‖WithLp.toLp 2 (Δ₁ *ᵥ e0)‖ ^ 2 = (Δ₁ *ᵥ e0) ⬝ᵥ (Δ₁ *ᵥ e0) := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    linarith
  have hPi_ge : (Δ₁ *ᵥ e0) ⬝ᵥ (Δ₁ *ᵥ e0) ≤ (Δ₁ *ᵥ e0) ⬝ᵥ (PiMat *ᵥ (Δ₁ *ᵥ e0)) := by
    have hBSB : (example52B * S⁻¹ * example52Bᵀ).PosSemidef := by
      have htr : example52B * S⁻¹ * example52Bᵀ = (example52Bᵀ)ᵀ * S⁻¹ * example52Bᵀ := by
        rw [Matrix.transpose_transpose]
      rw [htr, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hS_inv.posSemidef.conjTranspose_mul_mul_same example52Bᵀ
    have hq := hBSB.dotProduct_mulVec_nonneg (Δ₁ *ᵥ e0)
    simp only [star_trivial] at hq
    dsimp only [PiMat]; rw [Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec]; linarith
  have hquad_pos := hpd.dotProduct_mulVec_pos he0_ne
  simp only [star_trivial] at hquad_pos
  have hQ_e0 : e0 ⬝ᵥ (example52Q *ᵥ e0) = 2 := by
    simp [e0, example52Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hZ_e0 : 0 ≤ e0 ⬝ᵥ ((Zᵀ * Z) *ᵥ e0) := by
    have h1 : e0 ⬝ᵥ ((Zᵀ * Z) *ᵥ e0) = (Z *ᵥ e0) ⬝ᵥ (Z *ᵥ e0) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h1]; simp only [dotProduct, Fin.sum_univ_two, ← sq]; positivity
  have hΔ_quad : e0 ⬝ᵥ ((Δ₁ᵀ * PiMat * Δ₁) *ᵥ e0) = (Δ₁ *ᵥ e0) ⬝ᵥ (PiMat *ᵥ (Δ₁ *ᵥ e0)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hnorm32 : ‖(3 / 2 : ℂ) - 1‖ ^ 2 = 1 / 4 := by
    rw [show (3 / 2 : ℂ) - 1 = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_eq_abs]; norm_num
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, hQ_e0, hΔ_quad, hnorm32] at hquad_pos
  linarith

/-- Characteristic polynomial of `normLaplacianMatrix threeAgentBenchmarkDigraph`:
`X * (X - 3 / 2) ^ 2` (so its nonzero complex eigenvalue is the repeated real root `3 / 2`). -/
theorem threeAgentBenchmark_normLaplacian_charpoly :
    (normLaplacianMatrix threeAgentBenchmarkDigraph).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (3 / 2 : ℝ)) ^ 2 := by
  have hdeg0 : threeAgentBenchmarkDigraph.outDegree 0 = 2 := by
    rw [Digraph.outDegree_eq_card_filter]; decide
  have hdeg1 : threeAgentBenchmarkDigraph.outDegree 1 = 1 := by
    rw [Digraph.outDegree_eq_card_filter]; decide
  have hdeg2 : threeAgentBenchmarkDigraph.outDegree 2 = 2 := by
    rw [Digraph.outDegree_eq_card_filter]; decide
  have hL : ∀ i j : Fin 3, normLaplacianMatrix threeAgentBenchmarkDigraph i j =
      if i = j then 1 else if i = 1 ∧ j = 2 then -1
      else if i = 1 ∧ j = 0 then 0 else -1 / 2 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [normLaplacianMatrix_apply, laplacianMatrix_apply, hdeg0, hdeg1, hdeg2] <;>
      norm_num
  have hc : (2 : Polynomial ℝ) * Polynomial.C (1 / 2 : ℝ) = 1 := by
    rw [← Polynomial.C_ofNat, ← map_mul]; norm_num
  have hcm : Polynomial.C (-1 / 2 : ℝ) = -Polynomial.C (1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, map_neg]
  have hc3 : Polynomial.C (3 / 2 : ℝ) = 3 * Polynomial.C (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 3 * (1 / 2 : ℝ) by norm_num, map_mul, Polynomial.C_ofNat]
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Ne, Fin.reduceEq,
    not_false_eq_true, hL, ↓reduceIte, Fin.isValue, one_ne_zero, false_and, and_self,
    and_false, map_neg, map_one, map_zero, neg_zero, neg_neg, hcm, hc3]
  linear_combination
    (Polynomial.C (1 / 2 : ℝ) + 1 - (5 * Polynomial.C (1 / 2 : ℝ) + 3) * Polynomial.X +
      3 * Polynomial.X ^ 2) * hc

/-- Exact complex spectrum characterization for `normLaplacianMatrix threeAgentBenchmarkDigraph`:
every eigenvalue is `0` or `3 / 2`, so `3 / 2 + I / 2` is not an eigenvalue. -/
theorem threeAgentBenchmark_normLaplacian_spectrum_mem_iff (μ : ℂ) :
    μ ∈ spectrum ℂ ((normLaplacianMatrix threeAgentBenchmarkDigraph).map Complex.ofRealHom) ↔
      μ = 0 ∨ μ = 3 / 2 := by
  have hchar_L : ((normLaplacianMatrix threeAgentBenchmarkDigraph).map Complex.ofRealHom).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (3 / 2 : ℂ)) ^ 2 := by
    rw [Matrix.charpoly_map, threeAgentBenchmark_normLaplacian_charpoly]
    simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar_L, Polynomial.IsRoot.def,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]

/-- Section 5.2 (`Consensus_RHC_one_column.tex:593-645`): 3-agent 2D benchmark system on
`threeAgentBenchmarkDigraph` achieves consensus via `col_sufficient_LTI_direct_consensus`. -/
theorem example52_achievesConsensus :
    AchievesConsensus (rhcClosedLoopTraj threeAgentBenchmarkDigraph example52A example52B
        (fun _ ↦ example52Q) (fun _ ↦ example52QN)
        (fun v ↦ (threeAgentBenchmarkDigraph.outDegree v : ℝ) • example52R) 10) := by
  have hQ_pos : example52Q.PosDef :=
    posDef_of_twoByTwo (by ext i j; fin_cases i <;> fin_cases j <;> simp [example52Q])
      (by norm_num [example52Q]) (by norm_num [example52Q])
  have hQN_psd : example52QN.PosSemidef := posSemidef_example52QN
  have hR_pos : example52R.PosDef := Matrix.PosDef.one
  have hmono : (example52QN -
      Matrix.riccatiIter example52A example52B example52Q example52R example52QN 1).PosSemidef := by
    simpa only [Matrix.riccatiIter_succ, Matrix.riccatiIter_zero] using
      example52_riccati_gap.2.posSemidef
  have hprop := threeAgentBenchmarkDigraph_properties
  refine col_sufficient_LTI_direct_consensus threeAgentBenchmarkDigraph example52A example52B
    hQ_pos hQN_psd hR_pos (by decide : 0 < 10) hmono hprop.2.1 hprop.2.2.1 fun μ hμ hμ0 ↦ ?_
  have hμ32 : μ = 3 / 2 :=
    ((threeAgentBenchmark_normLaplacian_spectrum_mem_iff μ).mp hμ).resolve_left hμ0
  subst hμ32
  let P₁ := Matrix.riccatiIter example52A example52B example52Q example52R example52QN (10 - 1)
  let Δ₁ := rhcDelta example52A example52B example52Q example52QN example52R 1 (10 - 1)
  let K := Matrix.lqrGain example52A example52B example52R P₁
  let S := Matrix.lqrControlHessian example52B example52R P₁
  let Abar := example52A - example52B * K
  have hP₁_psd : P₁.PosSemidef :=
    Matrix.posSemidef_riccatiIter _ _ hQ_pos.posSemidef hR_pos hQN_psd _
  have hS_inv : (S⁻¹).PosDef := (Matrix.posDef_lqrControlHessian example52B hR_pos hP₁_psd).inv
  let L := scaledZToR (ex52LInt 9)
  let U := scaledZToR (ex52UInt 9)
  let Dh := scaledZToR (ex52DInt 9)
  have hsand : (P₁ - L).PosSemidef ∧ (U - P₁).PosSemidef := by
    simpa only [show ((9 : Fin 10) : ℕ) = 10 - 1 by decide] using ex52_riccatiIter_sandwich 9
  have hchk := ex52_final_ok
  have hgap_z := (decide_eq_true_eq.mp hchk.2.2.2.1).2
  have hsL_z := decide_eq_true_eq.mp hchk.2.2.2.2.1
  have hD_z := decide_eq_true_eq.mp hchk.2.2.2.2.2.1
  have hB0_z := decide_eq_true_eq.mp hchk.2.2.2.2.2.2.2.1
  have hB1_z := decide_eq_true_eq.mp hchk.2.2.2.2.2.2.2.2
  have hPL_entry : ∀ i j : Fin 2, |P₁ i j - L i j| ≤ 1 / 750 := by
    intro i j
    have hUPL : ((U - L) - (P₁ - L)).PosSemidef := by
      simpa only [show (U - L) - (P₁ - L) = U - P₁ by abel] using hsand.2
    have htr : (U - L) 0 0 + (U - L) 1 1 ≤ 1 / 750 := by
      have hgap_r : 3 * (((ex52UInt 9 0 0 : ℝ) - ex52LInt 9 0 0) +
          ((ex52UInt 9 1 1 : ℝ) - ex52LInt 9 1 1)) ≤ 40 := by
        exact_mod_cast hgap_z
      simp only [U, L, Matrix.sub_apply, scaledZToR_apply]; linarith
    exact le_trans (entry_le_tr_of_loewner_2x2 hsand.1 hUPL i j) htr
  let sP : ℝ := 1 + P₁ 0 0 + P₁ 0 1 + P₁ 1 0 + P₁ 1 1
  have hsP12 : (12 : ℝ) ≤ sP := by
    have hsL12 : (12 : ℝ) ≤ 1 + L 0 0 + L 0 1 + L 1 0 + L 1 1 := by
      have h12 : (120000 : ℝ) ≤ (sZ (ex52LInt 9) : ℝ) := by exact_mod_cast hsL_z
      simp only [L, sZ, scaledZToR_apply, Int.cast_add, Int.cast_ofNat] at h12 ⊢; linarith
    have hq := hsand.1.dotProduct_mulVec_nonneg (fun _ ↦ 1)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Fin.sum_univ_two] at hq
    dsimp only [sP]; linarith
  have hsP_pos : 0 < sP := by linarith
  have hsP_inv_le : sP⁻¹ ≤ 1 / 12 :=
    inv_le_of_inv_le₀ (by norm_num) (by linarith : ((1 / 12 : ℝ))⁻¹ ≤ sP)
  have hS_inv_eq : S⁻¹ = sP⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    inv_lqrControlHessian_example52B P₁ rfl hsP_pos.ne'
  have hΔ_norm : ‖Δ₁‖ ≤ 9 / 2 := by
    have hDh_norm : ‖Dh‖ ≤ 4 := by
      have hfrob : Dh 0 0 ^ 2 + Dh 0 1 ^ 2 + Dh 1 0 ^ 2 + Dh 1 1 ^ 2 ≤ 4 ^ 2 := by
        have hr : (ex52DInt 9 0 0 : ℝ) ^ 2 + (ex52DInt 9 0 1 : ℝ) ^ 2 +
            (ex52DInt 9 1 0 : ℝ) ^ 2 + (ex52DInt 9 1 1 : ℝ) ^ 2 ≤ 16 * 10000 ^ 2 := by
          exact_mod_cast hD_z
        simp only [Dh, scaledZToR_apply]; linarith
      exact le_trans (l2_opNorm_le_sqrt_frob_2x2 Dh) (Real.sqrt_le_iff.mpr ⟨by norm_num, hfrob⟩)
    calc ‖Δ₁‖ = ‖Dh + (Δ₁ - Dh)‖ := by rw [add_sub_cancel]
      _ ≤ ‖Dh‖ + ‖Δ₁ - Dh‖ := norm_add_le _ _
      _ ≤ 4 + 1 / 2 := add_le_add hDh_norm ex52_delta_nine_norm_bound
      _ = 9 / 2 := by norm_num
  have hBT_P_B : example52Bᵀ * P₁ * example52B = (sP - 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, Fin.sum_univ_two, example52B, Matrix.of_apply, sP]
    ring
  have hBT_P_Abar : example52Bᵀ * P₁ * Abar = sP⁻¹ • (example52Bᵀ * P₁ * example52A) := by
    dsimp only [Abar, K]
    rw [Matrix.lqrGain_def, show (Matrix.lqrControlHessian example52B example52R P₁)⁻¹ =
      sP⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) from hS_inv_eq, Matrix.mul_sub]
    have h1 : example52Bᵀ * P₁ * (example52B * (sP⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) *
        (example52Bᵀ * P₁ * example52A))) =
        ((sP - 1) * sP⁻¹) • (example52Bᵀ * P₁ * example52A) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, ← Matrix.mul_assoc]
      rw [hBT_P_B]
      simp only [Matrix.smul_mul, Matrix.one_mul]
      rw [smul_smul, mul_comm sP⁻¹]
    rw [h1]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hsP_pos.ne']; ring
  have hsymm : (example52Q -
      (2 * ‖(3 / 2 : ℂ) - 1‖ ^ 2) • (Δ₁ᵀ * example52B * S⁻¹ * example52Bᵀ * Δ₁) -
      Abarᵀ * P₁ * example52B * S⁻¹ * example52Bᵀ * P₁ * Abar).IsSymm := by
    have hT1 : (Δ₁ᵀ * example52B * S⁻¹ * example52Bᵀ * Δ₁).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
        hS_inv.1.isSymm.eq]
      simp only [Matrix.mul_assoc]
    have hT2 : (Abarᵀ * P₁ * example52B * S⁻¹ * example52Bᵀ * P₁ * Abar).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose, hP₁_psd.1.isSymm.eq,
        hS_inv.1.isSymm.eq]
      simp only [Matrix.mul_assoc]
    exact (hQ_pos.1.isSymm.sub (hT1.smul _)).sub hT2
  refine (Matrix.posDef_iff_dotProduct_mulVec).mpr ⟨hsymm, fun v hv ↦ ?_⟩
  have hvv_pos : 0 < v ⬝ᵥ v := by
    simpa only [Matrix.one_mulVec, star_trivial] using Matrix.PosDef.one.dotProduct_mulVec_pos hv
  have hQ_v : v ⬝ᵥ (example52Q *ᵥ v) = 2 * (v ⬝ᵥ v) := by
    simp [example52Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hnorm32 : 2 * ‖(3 / 2 : ℂ) - 1‖ ^ 2 = 1 / 2 := by
    rw [show (3 / 2 : ℂ) - 1 = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_eq_abs]; norm_num
  have hΔ_v : (2 * ‖(3 / 2 : ℂ) - 1‖ ^ 2) *
      v ⬝ᵥ ((Δ₁ᵀ * example52B * S⁻¹ * example52Bᵀ * Δ₁) *ᵥ v) ≤ (27 / 16) * (v ⬝ᵥ v) := by
    let w := Δ₁ *ᵥ v
    have hquad : v ⬝ᵥ ((Δ₁ᵀ * example52B * S⁻¹ * example52Bᵀ * Δ₁) *ᵥ v) =
        sP⁻¹ * (w 0 + w 1) ^ 2 := by
      rw [show Δ₁ᵀ * example52B * S⁻¹ * example52Bᵀ * Δ₁ =
          (example52Bᵀ * Δ₁)ᵀ * (sP⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (example52Bᵀ * Δ₁) by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, hS_inv_eq]
        simp only [Matrix.mul_assoc], dotProduct_transpose_mul_smul_inv]
      congr 2; rw [← Matrix.mulVec_mulVec]
      simp [w, example52B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hw_sq : w 0 ^ 2 + w 1 ^ 2 ≤ (81 / 4) * (v ⬝ᵥ v) := by
      have hvec : ‖WithLp.toLp 2 w‖ ^ 2 ≤ (‖Δ₁‖ * ‖WithLp.toLp 2 v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec_le_finTwo Δ₁ (WithLp.toLp 2 v)) 2
      have h1 : ‖WithLp.toLp 2 w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [sq]
      have h2 : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
      have h3 : ‖Δ₁‖ ^ 2 ≤ (9 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΔ_norm 2
      rw [h1, mul_pow, h2] at hvec
      calc w 0 ^ 2 + w 1 ^ 2 ≤ ‖Δ₁‖ ^ 2 * (v ⬝ᵥ v) := hvec
        _ ≤ (9 / 2 : ℝ) ^ 2 * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_right h3 hvv_pos.le
        _ = (81 / 4) * (v ⬝ᵥ v) := by norm_num
    have hsum_sq : (w 0 + w 1) ^ 2 ≤ (81 / 2) * (v ⬝ᵥ v) := by
      nlinarith [sq_nonneg (w 0 - w 1)]
    have hs_prod : sP⁻¹ * (w 0 + w 1) ^ 2 ≤ (1 / 12) * ((81 / 2) * (v ⬝ᵥ v)) :=
      mul_le_mul hsP_inv_le hsum_sq (sq_nonneg _) (by norm_num)
    rw [hnorm32, hquad]; linarith
  have hAbar_v : v ⬝ᵥ ((Abarᵀ * P₁ * example52B * S⁻¹ * example52Bᵀ * P₁ * Abar) *ᵥ v) ≤
      (436 / 1728) * (v ⬝ᵥ v) := by
    have hquad : v ⬝ᵥ ((Abarᵀ * P₁ * example52B * S⁻¹ * example52Bᵀ * P₁ * Abar) *ᵥ v) =
        sP⁻¹ ^ 3 * (((example52Bᵀ * P₁ * example52A) *ᵥ v) 0 ^ 2) := by
      rw [show Abarᵀ * P₁ * example52B * S⁻¹ * example52Bᵀ * P₁ * Abar =
          (example52Bᵀ * P₁ * Abar)ᵀ * (sP⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
            (example52Bᵀ * P₁ * Abar) by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          hP₁_psd.1.isSymm.eq, hS_inv_eq]
        simp only [Matrix.mul_assoc],
        dotProduct_transpose_mul_smul_inv, hBT_P_Abar, Matrix.smul_mulVec, Pi.smul_apply,
        smul_eq_mul, mul_pow]
      ring
    let c0 : ℝ := (example52Bᵀ * P₁ * example52A) 0 0
    let c1 : ℝ := (example52Bᵀ * P₁ * example52A) 0 1
    have hc0_eq : c0 = (10 * (P₁ 0 0 + P₁ 1 0) + 6 * (P₁ 0 1 + P₁ 1 1)) / 5 := by
      simp only [c0, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        example52B, example52A, Matrix.of_apply, fin2_one_ne_zero, ↓reduceIte]; ring
    have hc1_eq : c1 = -(P₁ 0 1 + P₁ 1 1) := by
      simp only [c1, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        example52B, example52A, Matrix.of_apply, fin2_one_ne_zero, ↓reduceIte]; ring
    have hc0_bd : |c0| ≤ 20 := by
      have hB0_r : |10 * (L 0 0 + L 1 0) + 6 * (L 0 1 + L 1 1)| ≤ 995 / 10 := by
        have hz : |(10 * (ex52LInt 9 0 0 + ex52LInt 9 1 0) +
            6 * (ex52LInt 9 0 1 + ex52LInt 9 1 1) : ℝ)| ≤ 995000 := by exact_mod_cast hB0_z
        have heq : 10 * (L 0 0 + L 1 0) + 6 * (L 0 1 + L 1 1) =
            (10 * (ex52LInt 9 0 0 + ex52LInt 9 1 0) +
              6 * (ex52LInt 9 0 1 + ex52LInt 9 1 1) : ℝ) / 10000 := by
          simp only [L, scaledZToR_apply]; ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10000)]; linarith
      have h00 := hPL_entry 0 0; have h10 := hPL_entry 1 0
      have h01 := hPL_entry 0 1; have h11 := hPL_entry 1 1
      rw [abs_le] at hB0_r h00 h10 h01 h11 ⊢; rw [hc0_eq]; constructor <;> linarith
    have hc1_bd : |c1| ≤ 6 := by
      have hB1_r : |-(L 0 1 + L 1 1)| ≤ 59 / 10 := by
        have hz : |(-(ex52LInt 9 0 1 + ex52LInt 9 1 1) : ℝ)| ≤ 59000 := by exact_mod_cast hB1_z
        have heq : -(L 0 1 + L 1 1) = (-(ex52LInt 9 0 1 + ex52LInt 9 1 1) : ℝ) / 10000 := by
          simp only [L, scaledZToR_apply]; ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10000)]; linarith
      have h01 := hPL_entry 0 1; have h11 := hPL_entry 1 1
      rw [abs_le] at hB1_r h01 h11 ⊢; rw [hc1_eq]; constructor <;> linarith
    have hmul_sq : ((example52Bᵀ * P₁ * example52A) *ᵥ v) 0 ^ 2 ≤ 436 * (v ⬝ᵥ v) := by
      have hv_eq : ((example52Bᵀ * P₁ * example52A) *ᵥ v) 0 = c0 * v 0 + c1 * v 1 := by
        simp [c0, c1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hcs : (c0 * v 0 + c1 * v 1) ^ 2 ≤ (c0 ^ 2 + c1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
        nlinarith [sq_nonneg (c0 * v 1 - c1 * v 0)]
      have hc0_sq : c0 ^ 2 ≤ 20 ^ 2 :=
        le_of_eq_of_le (sq_abs c0).symm (pow_le_pow_left₀ (abs_nonneg _) hc0_bd 2)
      have hc1_sq : c1 ^ 2 ≤ 6 ^ 2 :=
        le_of_eq_of_le (sq_abs c1).symm (pow_le_pow_left₀ (abs_nonneg _) hc1_bd 2)
      have hvv_eq : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two, sq]
      rw [hv_eq, hvv_eq]; nlinarith
    have hsP_cube : sP⁻¹ ^ 3 ≤ (1 / 12 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hsP_pos.le) hsP_inv_le 3
    rw [hquad]
    calc sP⁻¹ ^ 3 * ((example52Bᵀ * P₁ * example52A) *ᵥ v) 0 ^ 2
        ≤ (1 / 12 : ℝ) ^ 3 * (436 * (v ⬝ᵥ v)) :=
          mul_le_mul hsP_cube hmul_sq (sq_nonneg _) (by positivity)
      _ = (436 / 1728) * (v ⬝ᵥ v) := by ring
  simp only [star_trivial]
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, hQ_v]
  linarith

end Example52

end Papers.arxiv_1406_6167
