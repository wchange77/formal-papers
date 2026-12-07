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
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Abel
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Source Discrepancy Counterexamples (`arXiv:1406.6167v1`)

This module constructs compiling counterexamples on genuine carriers satisfying all standing
assumptions of Huiping Li and Weisheng Yan, *Receding Horizon Control Based Consensus Scheme in
General Linear Multi-agent Systems* (`arXiv:1406.6167v1`), demonstrating the necessity of the
Theorem 2 and Lemma 3–5 repairs recorded in `Papers/arxiv-1406.6167/README.md`
(`## Formalization Notes`, with Theorem 3 and Corollary 1 counterexamples in
`Papers/arxiv-1406.6167/ErrataSufficient.lean`):

1. `erratum_thm2_gain_sign_counterexample` (Theorem 2): signed `K_i, G_i` vs unsigned gains
   `rhcGainKPos, rhcGainGPos` in `A - B K_i + (λ_i - 1) B G_i`.
2. `erratum_thm2_nonuniform_weights_counterexample` (Theorem 2): non-uniform `(Q_i, Q_{iN})`
   weights fail to preserve consensus even when every agent-wise closed-loop mode is Schur stable.
3. `erratum_thm2_necessity_counterexample` (Theorem 2): spanning-tree necessity fails on a
   disconnected 4-agent graph when `1 ∉ spectrum ℝ A` and `A - B K - B G` is Schur stable.
4. `erratum_lemma3_strict_posDef_counterexample` (Lemma 3): `Q_N - P(N - 1) ≻ 0` does not
   force strict definiteness `P(N - 1) - P(N - 2) ≻ 0` when `A` is singular.
5. `erratum_lemma4_counterexample` (Lemma 4): strict definiteness in the complex Hermitian LQR
   Lyapunov inequality fails on the boundary `‖μ - 1‖ = 1` (`μ = 2`) even for controllable systems
   with invertible `A` and `Q_N - P(N - 1) ≻ 0`.
6. `erratum_lemma5_norm_counterexample` (Lemma 5): omitting the `l = 0` term underestimates
   `‖Δ(1)‖` in 1D, and in 2D `Δ(1)` need not be symmetric nor bounded via spectral radius.

## Main declarations

- `Papers.«arxiv-1406.6167».errataTwoCycleDigraph`,
  `Papers.«arxiv-1406.6167».errataDisconnectedPairsDigraph`
- `Papers.«arxiv-1406.6167».erratum_thm2_gain_sign_counterexample`,
  `Papers.«arxiv-1406.6167».erratum_thm2_nonuniform_weights_counterexample`,
  `Papers.«arxiv-1406.6167».erratum_thm2_necessity_counterexample`,
  `Papers.«arxiv-1406.6167».erratum_lemma3_strict_posDef_counterexample`,
  `Papers.«arxiv-1406.6167».erratum_lemma4_counterexample`,
  `Papers.«arxiv-1406.6167».erratum_lemma5_norm_counterexample`

## Source correspondence

- `Consensus_RHC_one_column.tex` (`arXiv:1406.6167v1`):
  - Section 4.1 Theorem 2 (`Consensus_RHC_one_column.tex:329-335`), Section 4.2 Lemma 3
    (`Consensus_RHC_one_column.tex:417-419`), Lemma 4 (`Consensus_RHC_one_column.tex:421-428`),
    and Lemma 5 (`Consensus_RHC_one_column.tex:458-464`).
-/

public section

open Filter
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_1406_6167

/-! ### 1. Benchmark Counterexample Digraphs and Helpers -/

section GraphsAndHelpers

/-- Two-agent bidirectional cycle digraph `0 ↔ 1` on `Fin 2`. -/
@[expose] def errataTwoCycleDigraph : Digraph (Fin 2) where
  Adj u v := u ≠ v

/-- Decidable adjacency instance for `errataTwoCycleDigraph`. -/
instance instDecidableRelErrataTwoCycleDigraph : DecidableRel errataTwoCycleDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v))

/-- Definitional expansion of `errataTwoCycleDigraph`. -/
lemma errataTwoCycleDigraph_def : errataTwoCycleDigraph = ⟨fun u v ↦ u ≠ v⟩ := rfl

/-- Adjacency characterization for `errataTwoCycleDigraph`. -/
@[simp, grind =] theorem errataTwoCycleDigraph_adj (u v : Fin 2) :
    errataTwoCycleDigraph.Adj u v ↔ u ≠ v := Iff.rfl

/-- Disconnected four-agent digraph on `Fin 4` consisting of two disjoint 2-cycles `0 ↔ 1` and
`2 ↔ 3`. -/
@[expose] def errataDisconnectedPairsDigraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)

/-- Decidable adjacency instance for `errataDisconnectedPairsDigraph`. -/
instance instDecidableRelErrataDisconnectedPairsDigraph :
    DecidableRel errataDisconnectedPairsDigraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- Definitional expansion of `errataDisconnectedPairsDigraph`. -/
lemma errataDisconnectedPairsDigraph_def :
    errataDisconnectedPairsDigraph =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)⟩ := rfl

/-- Adjacency characterization for `errataDisconnectedPairsDigraph`. -/
@[simp, grind =] theorem errataDisconnectedPairsDigraph_adj (u v : Fin 4) :
    errataDisconnectedPairsDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := Iff.rfl

/-- Structural and spectral properties of `errataTwoCycleDigraph`. -/
lemma errataTwoCycleDigraph_properties :
    errataTwoCycleDigraph.IsLoopless ∧
      (∀ i : Fin 2, errataTwoCycleDigraph.outDegree i = 1) ∧
      (∀ i : Fin 2, 0 < errataTwoCycleDigraph.outDegree i) ∧
      errataTwoCycleDigraph.reverse.IsQuasiStronglyConnected ∧
      (2 : ℂ) ∈ spectrum ℂ ((normLaplacianMatrix errataTwoCycleDigraph).map Complex.ofRealHom) ∧
      ∀ μ ∈ spectrum ℂ ((normLaplacianMatrix errataTwoCycleDigraph).map Complex.ofRealHom),
        μ ≠ 0 → μ = 2 := by
  have hloop : errataTwoCycleDigraph.IsLoopless := fun _ h ↦ h rfl
  have hdeg1 : ∀ i : Fin 2, errataTwoCycleDigraph.outDegree i = 1 := fun i ↦ by
    rw [Digraph.outDegree_eq_card_filter]; fin_cases i <;> decide
  have hdeg : ∀ i : Fin 2, 0 < errataTwoCycleDigraph.outDegree i := fun i ↦ by
    rw [hdeg1 i]; exact zero_lt_one
  have hconn : errataTwoCycleDigraph.reverse.IsQuasiStronglyConnected := by
    refine ⟨0, fun v ↦ Digraph.reflTransGen_reverse_iff.mpr ?_⟩
    fin_cases v
    · exact .refl
    · exact .single (by decide)
  have hmat : normLaplacianMatrix errataTwoCycleDigraph =
      Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1) := by
    ext i j
    rw [normLaplacianMatrix_apply, laplacianMatrix_apply, hdeg1 i]
    fin_cases i <;> fin_cases j <;> simp
  have hcharR : (normLaplacianMatrix errataTwoCycleDigraph).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (2 : ℝ)) := by
    rw [hmat, Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Ne, Fin.reduceEq,
      not_false_eq_true, Matrix.of_apply, ↓reduceIte, map_neg, map_one, map_ofNat]
    ring
  have hchar : ((normLaplacianMatrix errataTwoCycleDigraph).map Complex.ofRealHom).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (2 : ℂ)) := by
    rw [Matrix.charpoly_map, hcharR]
    simp [Polynomial.map_sub, Polynomial.map_mul]
  have hmem2 : (2 : ℂ) ∈
      spectrum ℂ ((normLaplacianMatrix errataTwoCycleDigraph).map Complex.ofRealHom) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar]
    simp [Polynomial.IsRoot.def]
  have heig : ∀ μ ∈
      spectrum ℂ ((normLaplacianMatrix errataTwoCycleDigraph).map Complex.ofRealHom),
      μ ≠ 0 → μ = 2 := by
    intro μ hμ hμ0
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot.def,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero, or_iff_right hμ0] at hμ
    exact sub_eq_zero.mp hμ
  exact ⟨hloop, hdeg1, hdeg, hconn, hmem2, heig⟩

/-- Controllability criterion for `1 × 1` real matrix pairs `(A, B)` with `B 0 0 ≠ 0`. -/
lemma isControllable_finOne (A B : Matrix (Fin 1) (Fin 1) ℝ) (hb : B 0 0 ≠ 0) :
    Matrix.IsControllable A B := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam v hv _ hBv
  apply hv
  ext i
  fin_cases i
  have h0 := congrFun hBv 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply,
    Matrix.transpose_apply, Complex.coe_algebraMap, Pi.zero_apply] at h0
  have hbℂ : (B 0 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  exact (mul_eq_zero.mp h0).resolve_left hbℂ

/-- Controllability criterion for `2 × 2` real state matrix `A` and column input `B`. -/
lemma isControllable_finTwo_col (A : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin 1) ℝ)
    (hdet : B 0 0 * (A * B) 1 0 - B 1 0 * (A * B) 0 0 ≠ 0) :
    Matrix.IsControllable A B := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam v hv hAv hBv
  have hBv0 : ((Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) 0 = 0 := by simpa using congrFun hBv 0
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

/-- Sylvester positive-definiteness criterion for real symmetric `2 × 2` matrices. -/
lemma posDef_of_twoByTwo {M : Matrix (Fin 2) (Fin 2) ℝ} (hsymm : M.IsSymm)
    (h00 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) : M.PosDef := by
  refine (Matrix.posDef_iff_dotProduct_mulVec).mpr ⟨hsymm, fun v hv ↦ ?_⟩
  have h10 : M 1 0 = M 0 1 := hsymm.apply 0 1
  have hquad : v ⬝ᵥ (M *ᵥ v) =
      M 0 0 * v 0 ^ 2 + 2 * M 0 1 * v 0 * v 1 + M 1 1 * v 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]; ring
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

/-- Schur stability characterization for `1 × 1` complex scalar matrices `c • 1`. -/
lemma isComplexSchurStable_smul_one_finOne_iff (c : ℂ) :
    IsComplexSchurStable (c • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ↔ ‖c‖ < 1 := by
  rw [isComplexSchurStable_iff]
  constructor
  · intro h
    refine h c ?_
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 0), ?_⟩
    ext i; fin_cases i; simp [Matrix.smul_mulVec, Matrix.one_mulVec]
  · intro hlt ν hν
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hν
    obtain ⟨v, hv_ne, hMv⟩ := hν
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv_ne (funext fun i ↦ by fin_cases i; exact h0)
    have h0 := congrFun hMv 0
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at h0
    rwa [mul_right_cancel₀ hv0 h0.symm]

/-- Disproves Schur stability of a real `2 × 2` matrix whose characteristic polynomial is negative
at `-1`. -/
lemma not_isComplexSchurStable_of_eval_neg_one_lt_zero (M : Matrix (Fin 2) (Fin 2) ℝ)
    (heval : 1 + (M 0 0 + M 1 1) + (M 0 0 * M 1 1 - M 0 1 * M 1 0) < 0) :
    ¬ IsComplexSchurStable (M.map Complex.ofRealHom) := by
  intro hstab
  have hchar : M.charpoly =
      Polynomial.X ^ 2 - Polynomial.C (M 0 0 + M 1 1) * Polynomial.X +
        Polynomial.C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Ne, Fin.reduceEq,
      not_false_eq_true, Fin.isValue, map_add, map_sub, map_mul]
    ring
  have hev_m1 : M.charpoly.eval (-1) < 0 := by
    rw [hchar]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]; linarith
  let R : ℝ := 2 + |M 0 0 + M 1 1| + |M 0 0 * M 1 1 - M 0 1 * M 1 0|
  have hR_gt : 1 < R := by
    dsimp only [R]
    linarith [abs_nonneg (M 0 0 + M 1 1), abs_nonneg (M 0 0 * M 1 1 - M 0 1 * M 1 0)]
  have hev_mR : 0 < M.charpoly.eval (-R) := by
    rw [hchar]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    have hR0 : 0 ≤ R := by linarith
    have ht : -(M 0 0 + M 1 1) ≤ |M 0 0 + M 1 1| := neg_le_abs _
    have hd : -(M 0 0 * M 1 1 - M 0 1 * M 1 0) ≤ |M 0 0 * M 1 1 - M 0 1 * M 1 0| := neg_le_abs _
    have htrR : -(|M 0 0 + M 1 1| * R) ≤ (M 0 0 + M 1 1) * R := by
      nlinarith [mul_le_mul_of_nonneg_right ht hR0]
    have hsq : R ^ 2 = R * (2 + |M 0 0 + M 1 1| + |M 0 0 * M 1 1 - M 0 1 * M 1 0|) := by
      dsimp only [R]; ring
    nlinarith [hR_gt, abs_nonneg (M 0 0 * M 1 1 - M 0 1 * M 1 0), htrR, hd, hsq]
  have hivt : (0 : ℝ) ∈ Set.Icc (M.charpoly.eval (-1)) (M.charpoly.eval (-R)) :=
    ⟨hev_m1.le, hev_mR.le⟩
  obtain ⟨ζ, hζ_mem, hζ_root⟩ :=
    intermediate_value_Icc' (by linarith : -R ≤ -1) M.charpoly.continuous.continuousOn hivt
  have hζ_lt : ζ < -1 := lt_of_le_of_ne hζ_mem.2 fun h ↦ by linarith [h ▸ hζ_root]
  have hrootℂ : (M.map Complex.ofRealHom).charpoly.IsRoot (ζ : ℂ) := by
    rw [Matrix.charpoly_map, Polynomial.IsRoot.def, Polynomial.eval_map,
      ← Complex.ofReal_zero, ← hζ_root]
    simp [Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
  have hlt := (isComplexSchurStable_iff (M.map Complex.ofRealHom)).mp hstab (ζ : ℂ)
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hrootℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at hlt
  linarith

end GraphsAndHelpers

/-! ### 2. Theorem 2 (`Consensus_RHC_one_column.tex:329-335`) Counterexamples -/

section Theorem2Counterexamples

/-- Refutation witness for gain signs in consensus mode stability: on `errataTwoCycleDigraph`
with controllable plant `(A, B) = (2 • 1, 1)` and `(Q, QN, R, N) = (1, 1, 1, 1)`, the closed-loop
system achieves consensus, yet substituting signed `rhcGainK, rhcGainG` into
`A - B K + (μ - 1) B G` yields eigenvalue `7 / 2` outside the unit disc at `μ = 2`. -/
theorem erratum_thm2_gain_sign_counterexample :
    let G := errataTwoCycleDigraph
    let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let QN : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let N : ℕ := 1
    G.IsLoopless ∧ (∀ i, 0 < G.outDegree i) ∧ G.reverse.IsQuasiStronglyConnected ∧
      Matrix.IsControllable A B ∧ Q.PosDef ∧ QN.PosDef ∧ R.PosDef ∧ 0 < N ∧
      (2 : ℂ) ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom) ∧ (2 : ℂ) ≠ 0 ∧
      AchievesConsensus (rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
        (fun v ↦ (G.outDegree v : ℝ) • R) N) ∧
      ¬ IsComplexSchurStable ((A - B * rhcGainK A B Q QN R 1 (N - 1)).map Complex.ofRealHom +
        ((2 : ℂ) - 1) • (B * rhcGainG A B Q QN R 1 (N - 1)).map Complex.ofRealHom) := by
  intro G A B Q QN R N
  obtain ⟨hloop, _, hdeg, hconn, hmem2, heig⟩ := errataTwoCycleDigraph_properties
  have hctrl : Matrix.IsControllable A B := isControllable_finOne A B (by norm_num [B])
  have hHinv : (Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN (N - 1)))⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.lqrControlHessian_def, Nat.sub_self, Matrix.riccatiIter_zero]
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, B, R, QN]; norm_num
  have hKpos : rhcGainKPos A B Q QN R N = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [rhcGainKPos_def, Matrix.lqrGain_def, hHinv, Nat.sub_self, Matrix.riccatiIter_zero]
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, A, B, QN]
  have hGpos : rhcGainGPos A B Q QN R N = (-1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [rhcGainGPos_def, hHinv, Nat.sub_self, rhcDelta_zero]
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, B, QN]; norm_num
  have hcons : AchievesConsensus (rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
      (fun v ↦ (G.outDegree v : ℝ) • R) N) := by
    refine thm_iff_sufficient G A B Matrix.PosDef.one.posSemidef Matrix.PosDef.one.posSemidef
      Matrix.PosDef.one (by omega) hdeg hconn fun μ hμ hμ0 ↦ ?_
    rw [heig μ hμ hμ0]
    have hmat : (A - B * rhcGainKPos A B Q QN R N).map Complex.ofRealHom +
        ((2 : ℂ) - 1) • (B * rhcGainGPos A B Q QN R N).map Complex.ofRealHom =
        (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hKpos, hGpos]
      ext a b; fin_cases a; fin_cases b; simp [A, B]; norm_num
    rw [hmat, isComplexSchurStable_smul_one_finOne_iff]
    norm_num
  have hK_neg : rhcGainK A B Q QN R 1 (N - 1) = -(1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have h : rhcGainKPos A B Q QN R N = -rhcGainK A B Q QN R 1 (N - 1) :=
      rhcGainKPos_eq_neg_rhcGainK A B Matrix.PosDef.one.posSemidef
        Matrix.PosDef.one.posSemidef Matrix.PosDef.one N
    rw [hKpos, ← neg_inj, neg_neg] at h
    exact h.symm
  have hG_pos_signed : rhcGainG A B Q QN R 1 (N - 1) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have h : rhcGainGPos A B Q QN R N = -rhcGainG A B Q QN R 1 (N - 1) :=
      rhcGainGPos_eq_neg_rhcGainG A B Matrix.PosDef.one.posSemidef
        Matrix.PosDef.one.posSemidef Matrix.PosDef.one N
    rw [hGpos, ← neg_inj, neg_neg] at h
    rw [← h]
    ext a b; fin_cases a; fin_cases b; simp; norm_num
  have hsigned_eq : (A - B * rhcGainK A B Q QN R 1 (N - 1)).map Complex.ofRealHom +
      ((2 : ℂ) - 1) • (B * rhcGainG A B Q QN R 1 (N - 1)).map Complex.ofRealHom =
      (7 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hK_neg, hG_pos_signed]
    ext a b; fin_cases a; fin_cases b; simp [A, B]; norm_num
  have hnot : ¬ IsComplexSchurStable ((7 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    rw [isComplexSchurStable_smul_one_finOne_iff]; norm_num
  rw [← hsigned_eq] at hnot
  exact ⟨hloop, hdeg, hconn, hctrl, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one,
    by omega, hmem2, by norm_num, hcons, hnot⟩

/-- Refutation witness for non-uniform cost weights across agents: on `errataTwoCycleDigraph`
with controllable `(A, B) = (2 • 1, 1)`, `Q_0 = Q_1 = 1`, `QN_0 = 1`, `QN_1 = 2 • 1`, `R = 1`,
`N = 1`, every agent's error mode at `μ = 2` is Schur stable (even with corrected gain signs), yet
the coupled system diverges away from consensus starting from `x₀ _ _ = 1`. -/
theorem erratum_thm2_nonuniform_weights_counterexample :
    let G := errataTwoCycleDigraph
    let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Qfn : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let QNfn : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ if i = 0 then 1 else (2 : ℝ) • 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let N : ℕ := 1
    G.IsLoopless ∧ (∀ i, 0 < G.outDegree i) ∧ G.reverse.IsQuasiStronglyConnected ∧
      Matrix.IsControllable A B ∧ (∀ i, (Qfn i).PosDef) ∧ (∀ i, (QNfn i).PosDef) ∧
      R.PosDef ∧ 0 < N ∧
      (∀ i : Fin 2, ∀ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom), μ ≠ 0 →
        IsComplexSchurStable ((A - B * rhcGainKPos A B (Qfn i) (QNfn i) R N).map
          Complex.ofRealHom +
          (μ - 1) • (B * rhcGainGPos A B (Qfn i) (QNfn i) R N).map Complex.ofRealHom)) ∧
      ¬ AchievesConsensus (rhcClosedLoopTraj G A B Qfn QNfn
        (fun v ↦ (G.outDegree v : ℝ) • R) N) := by
  intro G A B Qfn QNfn R N
  obtain ⟨hloop, hdeg1, hdeg, hconn, _, heig⟩ := errataTwoCycleDigraph_properties
  have hctrl : Matrix.IsControllable A B := isControllable_finOne A B (by norm_num [B])
  have hQfn : ∀ i, (Qfn i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hQNfn : ∀ i, (QNfn i).PosDef := fun i ↦ by
    fin_cases i
    · exact Matrix.PosDef.one
    · exact Matrix.PosDef.one.smul (by norm_num)
  have hH0 : (Matrix.lqrControlHessian B R (Matrix.riccatiIter A B (Qfn 0) R (QNfn 0) 0))⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.lqrControlHessian_def, Matrix.riccatiIter_zero]
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, B, R, QNfn]; norm_num
  have hH1 : (Matrix.lqrControlHessian B R (Matrix.riccatiIter A B (Qfn 1) R (QNfn 1) 0))⁻¹ =
      (1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.lqrControlHessian_def, Matrix.riccatiIter_zero]
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, B, R, QNfn]; norm_num
  have hK0 : rhcGainKPos A B (Qfn 0) (QNfn 0) R N = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [rhcGainKPos_def, Matrix.lqrGain_def, Nat.sub_self, hH0, Matrix.riccatiIter_zero]
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, A, B, QNfn]
  have hG0 : rhcGainGPos A B (Qfn 0) (QNfn 0) R N = (-1 / 2 : ℝ) • 1 := by
    rw [rhcGainGPos_def, Nat.sub_self, hH0, rhcDelta_zero]
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, B, QNfn]; norm_num
  have hK1 : rhcGainKPos A B (Qfn 1) (QNfn 1) R N = (4 / 3 : ℝ) • 1 := by
    rw [rhcGainKPos_def, Matrix.lqrGain_def, Nat.sub_self, hH1, Matrix.riccatiIter_zero]
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, A, B, QNfn]; norm_num
  have hG1 : rhcGainGPos A B (Qfn 1) (QNfn 1) R N = (-2 / 3 : ℝ) • 1 := by
    rw [rhcGainGPos_def, Nat.sub_self, hH1, rhcDelta_zero]
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, B, QNfn]; norm_num
  have hmodes : ∀ i : Fin 2,
      ∀ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom), μ ≠ 0 →
        IsComplexSchurStable ((A - B * rhcGainKPos A B (Qfn i) (QNfn i) R N).map
          Complex.ofRealHom +
          (μ - 1) • (B * rhcGainGPos A B (Qfn i) (QNfn i) R N).map Complex.ofRealHom) := by
    intro i μ hμ hμ0
    rw [heig μ hμ hμ0]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have hmat : (A - B * rhcGainKPos A B (Qfn 0) (QNfn 0) R N).map Complex.ofRealHom +
          ((2 : ℂ) - 1) • (B * rhcGainGPos A B (Qfn 0) (QNfn 0) R N).map Complex.ofRealHom =
          (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        rw [hK0, hG0]; ext a b; fin_cases a; fin_cases b; simp [A, B]; norm_num
      rw [hmat, isComplexSchurStable_smul_one_finOne_iff]; norm_num
    · have hmat : (A - B * rhcGainKPos A B (Qfn 1) (QNfn 1) R N).map Complex.ofRealHom +
          ((2 : ℂ) - 1) • (B * rhcGainGPos A B (Qfn 1) (QNfn 1) R N).map Complex.ofRealHom =
          (0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        rw [hK1, hG1]; ext a b; fin_cases a; fin_cases b; simp [A, B]; norm_num
      rw [hmat, isComplexSchurStable_smul_one_finOne_iff]; norm_num
  have hnot : ¬ AchievesConsensus
      (rhcClosedLoopTraj G A B Qfn QNfn (fun v ↦ (G.outDegree v : ℝ) • R) N) := by
    intro hcons
    let x0 : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    let tr := rhcClosedLoopTraj G A B Qfn QNfn (fun v ↦ (G.outDegree v : ℝ) • R) N x0
    have hstep0 : ∀ k, tr (k + 1) 0 0 = tr k 0 0 + (1 / 2 : ℝ) * tr k 1 0 := fun k ↦ by
      change rhcClosedLoopStep G A B Qfn QNfn (fun v ↦ (G.outDegree v : ℝ) • R) N (tr k) 0 0 = _
      rw [rhcClosedLoopStep_def, rhcFeedbackLaw_smul_eq G A B (hQfn 0).posSemidef
        (hQNfn 0).posSemidef Matrix.PosDef.one (by omega) (hdeg 0)]
      have hK0' : Matrix.lqrGain A B R (Matrix.riccatiIter A B (Qfn 0) R (QNfn 0) (N - 1)) = 1 :=
        by simpa only [rhcGainKPos_def] using hK0
      have hG0' : (Matrix.lqrControlHessian B R
          (Matrix.riccatiIter A B (Qfn 0) R (QNfn 0) (N - 1)))⁻¹ * Bᵀ *
            rhcDelta A B (Qfn 0) (QNfn 0) R 1 (N - 1) = (-1 / 2 : ℝ) • 1 := by
        simpa only [rhcGainGPos_def] using hG0
      rw [hK0', hG0', hdeg1 0]
      simp [A, B, G, Fin.sum_univ_two, Matrix.mulVec, dotProduct]; ring
    have hstep1 : ∀ k, tr (k + 1) 1 0 = (2 / 3 : ℝ) * tr k 1 0 + (2 / 3 : ℝ) * tr k 0 0 :=
      fun k ↦ by
      change rhcClosedLoopStep G A B Qfn QNfn (fun v ↦ (G.outDegree v : ℝ) • R) N (tr k) 1 0 = _
      rw [rhcClosedLoopStep_def, rhcFeedbackLaw_smul_eq G A B (hQfn 1).posSemidef
        (hQNfn 1).posSemidef Matrix.PosDef.one (by omega) (hdeg 1)]
      have hK1' : Matrix.lqrGain A B R (Matrix.riccatiIter A B (Qfn 1) R (QNfn 1) (N - 1)) =
          (4 / 3 : ℝ) • 1 := by simpa only [rhcGainKPos_def] using hK1
      have hG1' : (Matrix.lqrControlHessian B R
          (Matrix.riccatiIter A B (Qfn 1) R (QNfn 1) (N - 1)))⁻¹ * Bᵀ *
            rhcDelta A B (Qfn 1) (QNfn 1) R 1 (N - 1) = (-2 / 3 : ℝ) • 1 := by
        simpa only [rhcGainGPos_def] using hG1
      rw [hK1', hG1', hdeg1 1]
      simp [A, B, G, Fin.sum_univ_two, Matrix.mulVec, dotProduct]; ring
    have hinv : ∀ k, 1 ≤ tr k 1 0 ∧ tr k 1 0 ≤ tr k 0 0 := by
      intro k; induction k with
      | zero => simp [tr, x0]
      | succ k ih =>
        rw [hstep0 k, hstep1 k]
        constructor <;> linarith [ih.1, ih.2]
    have hgap : ∀ k, (1 / 6 : ℝ) ≤ tr (k + 1) 0 0 - tr (k + 1) 1 0 := fun k ↦ by
      rw [hstep0 k, hstep1 k]; linarith [(hinv k).1, (hinv k).2]
    have htend : Tendsto (fun k ↦ tr (k + 1) 0 0 - tr (k + 1) 1 0) atTop (nhds 0) := by
      have ht0 := (tendsto_pi_nhds.mp (hcons x0 0 1) 0).comp (tendsto_add_atTop_nat 1)
      simpa [tr, Function.comp_def] using ht0
    obtain ⟨K0, hK0_bd⟩ := Metric.tendsto_atTop.mp htend (1 / 12) (by norm_num)
    have hmem := hK0_bd K0 le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hgap K0])] at hmem
    linarith [hgap K0]
  exact ⟨hloop, hdeg, hconn, hctrl, hQfn, hQNfn, Matrix.PosDef.one, by omega, hmodes, hnot⟩

/-- Refutation witness for spanning-tree necessity when `1 ∉ spectrum ℝ A`: on the disconnected
4-agent graph `errataDisconnectedPairsDigraph` (`0 ↔ 1`, `2 ↔ 3`) with `A = (1 / 2) • 1`,
`B = 1`, `Q = 1`, `QN = 1`, `R = 1`, `N = 1`, the system achieves consensus despite lacking a
spanning tree, because `A - B K - B G = (3 / 4) • 1` is Schur stable. -/
theorem erratum_thm2_necessity_counterexample :
    let G := errataDisconnectedPairsDigraph
    let A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let QN : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let N : ℕ := 1
    G.IsLoopless ∧ (∀ i, 0 < G.outDegree i) ∧ ¬ G.reverse.IsQuasiStronglyConnected ∧
      Matrix.IsControllable A B ∧ Q.PosDef ∧ QN.PosDef ∧ R.PosDef ∧ 0 < N ∧
      AchievesConsensus (rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
        (fun v ↦ (G.outDegree v : ℝ) • R) N) := by
  intro G A B Q QN R N
  have hloop : G.IsLoopless := fun v hv ↦ by fin_cases v <;> simp [G] at hv
  have hdeg1 : ∀ i : Fin 4, G.outDegree i = 1 := fun i ↦ by
    rw [Digraph.outDegree_eq_card_filter]; fin_cases i <;> decide
  have hdeg : ∀ i : Fin 4, 0 < G.outDegree i := fun i ↦ by rw [hdeg1 i]; exact zero_lt_one
  have hnconn : ¬ G.reverse.IsQuasiStronglyConnected := by
    rintro ⟨r, hr⟩
    have hstep : ∀ u v : Fin 4, Relation.ReflTransGen G.Adj v u →
        (v = 0 ∨ v = 1) → (u = 0 ∨ u = 1) := by
      intro u v h h01
      induction h with
      | refl => exact h01
      | @tail x y _ hxy ih =>
        rcases ih with rfl | rfl
        · rcases (errataDisconnectedPairsDigraph_adj 0 y).mp hxy with
            ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inr rfl
          all_goals exact absurd h (by decide)
        · rcases (errataDisconnectedPairsDigraph_adj 1 y).mp hxy with
            ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd h (by decide)
          · exact Or.inl rfl
          all_goals exact absurd h (by decide)
    have hstep23 : ∀ u v : Fin 4, Relation.ReflTransGen G.Adj v u →
        (v = 2 ∨ v = 3) → (u = 2 ∨ u = 3) := by
      intro u v h h23
      induction h with
      | refl => exact h23
      | @tail x y _ hxy ih =>
        rcases ih with rfl | rfl
        · rcases (errataDisconnectedPairsDigraph_adj 2 y).mp hxy with
            ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact Or.inr rfl
          · exact absurd h (by decide)
        · rcases (errataDisconnectedPairsDigraph_adj 3 y).mp hxy with
            ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact Or.inl rfl
    fin_cases r
    · have h02 := hstep23 0 2 (Digraph.reflTransGen_reverse_iff.mp (hr 2)) (Or.inl rfl)
      rcases h02 with h | h <;> exact absurd h (by decide)
    · have h12 := hstep23 1 2 (Digraph.reflTransGen_reverse_iff.mp (hr 2)) (Or.inl rfl)
      rcases h12 with h | h <;> exact absurd h (by decide)
    · have h20 := hstep 2 0 (Digraph.reflTransGen_reverse_iff.mp (hr 0)) (Or.inl rfl)
      rcases h20 with h | h <;> exact absurd h (by decide)
    · have h30 := hstep 3 0 (Digraph.reflTransGen_reverse_iff.mp (hr 0)) (Or.inl rfl)
      rcases h30 with h | h <;> exact absurd h (by decide)
  have hctrl : Matrix.IsControllable A B := isControllable_finOne A B (by norm_num [B])
  have hHinv : (Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN (N - 1)))⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.lqrControlHessian_def, Nat.sub_self, Matrix.riccatiIter_zero]
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, B, R, QN]; norm_num
  have hK : rhcGainKPos A B Q QN R N = (1 / 4 : ℝ) • 1 := by
    rw [rhcGainKPos_def, Matrix.lqrGain_def, hHinv, Nat.sub_self, Matrix.riccatiIter_zero]
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, A, B, QN]; norm_num
  have hG : rhcGainGPos A B Q QN R N = (-1 / 2 : ℝ) • 1 := by
    rw [rhcGainGPos_def, hHinv, Nat.sub_self, rhcDelta_zero]
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, B, QN]; norm_num
  have hschur0 :
      (A - B * rhcGainKPos A B Q QN R N - B * rhcGainGPos A B Q QN R N).IsSchurStable := by
    rw [isSchurStable_iff_isComplexSchurStable_map]
    have hmat : (A - B * rhcGainKPos A B Q QN R N - B * rhcGainGPos A B Q QN R N).map
        Complex.ofRealHom = (3 / 4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hK, hG]; ext a b; fin_cases a; fin_cases b; simp [A, B]; norm_num
    rw [hmat, isComplexSchurStable_smul_one_finOne_iff]; norm_num
  have heig : ∀ μ ∈ spectrum ℂ ((normLaplacianMatrix G).map Complex.ofRealHom),
      μ ≠ 0 → μ = 2 := by
    intro μ hμ hμ0
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
    obtain ⟨v, hv_ne, hMv⟩ := hμ
    have hmat : ∀ i j : Fin 4, normLaplacianMatrix G i j =
        if i = j then 1 else if G.Adj i j then -1 else 0 := fun i j ↦ by
      rw [normLaplacianMatrix_apply, laplacianMatrix_apply, hdeg1 i]
      by_cases hij : i = j
      · subst hij; simp [hloop i]
      · simp [hij]; split_ifs <;> norm_num
    have hrow : ∀ i : Fin 4, (normLaplacianMatrix G).map Complex.ofRealHom *ᵥ v = μ • v →
        ∀ k, (∑ j : Fin 4, (normLaplacianMatrix G k j : ℂ) * v j) = μ * v k := fun i h k ↦ by
      simpa [Matrix.mulVec, dotProduct] using congrFun h k
    have hr := hrow 0 hMv
    have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2; have hr3 := hr 3
    simp only [Fin.sum_univ_four, hmat, G, errataDisconnectedPairsDigraph_adj] at hr0 hr1 hr2 hr3
    norm_num at hr0 hr1 hr2 hr3
    have hpair01 : v 0 - v 1 = μ * v 0 ∧ -v 0 + v 1 = μ * v 1 :=
      ⟨by linear_combination hr0, by linear_combination hr1⟩
    have hpair23 : v 2 - v 3 = μ * v 2 ∧ -v 2 + v 3 = μ * v 3 :=
      ⟨by linear_combination hr2, by linear_combination hr3⟩
    have hzero : (μ * (μ - 2)) * v 0 = 0 ∧ (μ * (μ - 2)) * v 1 = 0 ∧
        (μ * (μ - 2)) * v 2 = 0 ∧ (μ * (μ - 2)) * v 3 = 0 := by
      refine ⟨by linear_combination -(μ - 1) * hpair01.1 + hpair01.2,
        by linear_combination -(μ - 1) * hpair01.2 + hpair01.1,
        by linear_combination -(μ - 1) * hpair23.1 + hpair23.2,
        by linear_combination -(μ - 1) * hpair23.2 + hpair23.1⟩
    by_contra hμ2
    have hmul_ne : μ * (μ - 2) ≠ 0 := mul_ne_zero hμ0 (sub_ne_zero.mpr hμ2)
    apply hv_ne; ext k; fin_cases k
    · exact (mul_eq_zero.mp hzero.1).resolve_left hmul_ne
    · exact (mul_eq_zero.mp hzero.2.1).resolve_left hmul_ne
    · exact (mul_eq_zero.mp hzero.2.2.1).resolve_left hmul_ne
    · exact (mul_eq_zero.mp hzero.2.2.2).resolve_left hmul_ne
  have hcons : AchievesConsensus (rhcClosedLoopTraj G A B (fun _ ↦ Q) (fun _ ↦ QN)
      (fun v ↦ (G.outDegree v : ℝ) • R) N) := by
    rw [thm_iff_repaired G A B Matrix.PosDef.one.posSemidef Matrix.PosDef.one.posSemidef
      Matrix.PosDef.one (by omega) hdeg]
    refine ⟨Or.inr hschur0, fun μ hμ hμ0 ↦ ?_⟩
    rw [heig μ hμ hμ0]
    have hmat : (A - B * rhcGainKPos A B Q QN R N).map Complex.ofRealHom +
        ((2 : ℂ) - 1) • (B * rhcGainGPos A B Q QN R N).map Complex.ofRealHom =
        (-1 / 4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hK, hG]; ext a b; fin_cases a; fin_cases b; simp [A, B]; norm_num
    rw [hmat, isComplexSchurStable_smul_one_finOne_iff]; norm_num
  exact ⟨hloop, hdeg, hnconn, hctrl, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.PosDef.one,
    by omega, hcons⟩

end Theorem2Counterexamples

/-! ### 3. Section 4.2 Counterexamples (Lemmas 3–5) -/

section SufficientConditionCounterexamples

/-- Refutation witness for strict Riccati monotonicity: for controllable `A = 0`, `B = 1`,
`Q = 1`, `QN = 2 • 1`, `R = 1`, `N = 3`, `QN - P(N - 1) ≻ 0` holds, yet `P(N - 1) - P(N - 2) = 0`
is not positive definite. -/
theorem erratum_lemma3_strict_posDef_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let QN : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let N : ℕ := 3
    Matrix.IsControllable A B ∧ Q.PosDef ∧ QN.PosDef ∧ R.PosDef ∧ 0 < N ∧
      (QN - Matrix.riccatiIter A B Q R QN 1).PosDef ∧
      ¬ (Matrix.riccatiIter A B Q R QN 1 - Matrix.riccatiIter A B Q R QN 2).PosDef ∧
      ¬ (Matrix.riccatiIter A B Q R QN 2 - Matrix.riccatiIter A B Q R QN 3).PosDef := by
  intro A B Q QN R N
  have hctrl : Matrix.IsControllable A B := isControllable_finOne A B (by norm_num [B])
  have hQN : QN.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hstep : ∀ P : Matrix (Fin 1) (Fin 1) ℝ, Matrix.riccatiStep A B Q R P = Q := fun P ↦ by
    rw [Matrix.riccatiStep_def]; simp [A]
  have hP1 : Matrix.riccatiIter A B Q R QN 1 = Q := by
    rw [Matrix.riccatiIter_succ, hstep]
  have hP2 : Matrix.riccatiIter A B Q R QN 2 = Q := by
    rw [Matrix.riccatiIter_succ, hstep]
  have hP3 : Matrix.riccatiIter A B Q R QN 3 = Q := by
    rw [Matrix.riccatiIter_succ, hstep]
  have hgap : (QN - Matrix.riccatiIter A B Q R QN 1).PosDef := by
    rw [hP1]; dsimp only [QN, Q]; rw [two_smul, add_sub_cancel_right]; exact Matrix.PosDef.one
  have hnot0 : ¬ (0 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := fun h ↦ by simpa using h.diag_pos (i := 0)
  have hnot12 : ¬ (Matrix.riccatiIter A B Q R QN 1 - Matrix.riccatiIter A B Q R QN 2).PosDef := by
    rw [hP1, hP2, sub_self]; exact hnot0
  have hnot23 : ¬ (Matrix.riccatiIter A B Q R QN 2 - Matrix.riccatiIter A B Q R QN 3).PosDef := by
    rw [hP2, hP3, sub_self]; exact hnot0
  exact ⟨hctrl, Matrix.PosDef.one, hQN, Matrix.PosDef.one, by omega, hgap, hnot12, hnot23⟩

/-- Refutation witness for strict Hermitian LQR Lyapunov inequality: on controllable
`Fin 2 × Fin 1` system `A = [[1/2, 1/2], [0, 1/2]]`, `B = [0; 1]`, `Q = 1`, `QN = 100 • 1`, `R = 1`,
`N = 2`, with invertible `A`, `QN - P(1) ≻ 0`, and `μ = 2 ∈ spectrum ℂ (normLaplacianMatrix ...)`,
strict positive definiteness of the Hermitian residual matrix fails on `‖μ - 1‖ = 1`. -/
theorem erratum_lemma4_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (1 / 2 : ℝ) else (if j = 0 then 0 else 1 / 2)
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let QN : Matrix (Fin 2) (Fin 2) ℝ := (100 : ℝ) • 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P₁ := Matrix.riccatiIter A B Q R QN 1
    let K := Matrix.lqrGain A B R P₁
    let μ : ℂ := 2
    let lbar : ℝ := μ.re + μ.re - ‖μ‖ ^ 2
    let Aμ := A.map Complex.ofRealHom - μ • (B * K).map Complex.ofRealHom
    Matrix.IsControllable A B ∧ IsUnit A ∧ Q.PosDef ∧ QN.PosDef ∧ R.PosDef ∧
      (QN - P₁).PosDef ∧
      μ ∈ spectrum ℂ ((normLaplacianMatrix errataTwoCycleDigraph).map Complex.ofRealHom) ∧
      ¬ (P₁.map Complex.ofRealHom - Aμᴴ * P₁.map Complex.ofRealHom * Aμ -
        ((1 - lbar) • P₁.map Complex.ofRealHom +
          (lbar - 1) • (Aᵀ * P₁ * A).map Complex.ofRealHom +
          lbar • Q.map Complex.ofRealHom)).PosDef := by
  intro A B Q QN R P₁ K μ lbar Aμ
  have hctrl : Matrix.IsControllable A B := by
    refine isControllable_finTwo_col A B ?_
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, A, B]
  have hAunit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : A.det = 1 / 4 := by rw [Matrix.det_fin_two]; norm_num [A]
    rw [hdet]; exact Ne.isUnit (by norm_num)
  have hQN : QN.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hHinv : (Matrix.lqrControlHessian B R QN)⁻¹ = (1 / 101 : ℝ) • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.lqrControlHessian_def]
    ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply, B, R, QN]
  have hP₁_eq : P₁ = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (26 : ℝ) else 25) else (if j = 0 then 25 else 2651 / 101)) := by
    dsimp only [P₁]
    rw [Matrix.riccatiIter_succ, Matrix.riccatiIter_zero, Matrix.riccatiStep_def, hHinv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, A, B, Q, QN]
  have hgap : (QN - P₁).PosDef := by
    rw [hP₁_eq]
    refine posDef_of_twoByTwo (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [QN])
      (by norm_num [QN]) (by norm_num [QN])
  have hP₁_psd : P₁.PosSemidef := Matrix.posSemidef_riccatiIter A B
    Matrix.PosDef.one.posSemidef Matrix.PosDef.one hQN.posSemidef 1
  have hP₀_eq : Matrix.riccatiStep A B Q R P₁ = Matrix.riccatiIter A B Q R QN 2 := rfl
  have hPdiff : (P₁ - Matrix.riccatiStep A B Q R P₁).PosSemidef :=
    posSemidef_riccatiIter_sub_succ A B Matrix.PosDef.one.posSemidef hQN.posSemidef
      Matrix.PosDef.one hgap.posSemidef 1
  have hid := hermitian_lyap_lqr_sub_eq A B Q (R := R) hP₁_psd Matrix.PosDef.one μ
  dsimp only at hid
  have hlbar : lbar = 0 := by dsimp only [lbar, μ]; norm_num
  have h2re : 2 * μ.re - ‖μ‖ ^ 2 = lbar := by dsimp only [lbar]; ring
  have hres_eq : P₁.map Complex.ofRealHom - Aμᴴ * P₁.map Complex.ofRealHom * Aμ -
      ((1 - lbar) • P₁.map Complex.ofRealHom +
        (lbar - 1) • (Aᵀ * P₁ * A).map Complex.ofRealHom + lbar • Q.map Complex.ofRealHom) =
      (4 : ℂ) • (Kᵀ * R * K).map Complex.ofRealHom := by
    have hnorm : ‖μ‖ ^ 2 = (4 : ℝ) := by norm_num [μ]
    have h1 : Aμ = A.map Complex.ofRealHom - μ • (B * K).map Complex.ofRealHom := rfl
    dsimp only [K]
    rw [← h1] at hid
    rw [hid, h2re, hlbar, hnorm]
    ext i j; simp [Complex.real_smul]
  have hnot_pd : ¬ ((4 : ℂ) • (Kᵀ * R * K).map Complex.ofRealHom).PosDef := by
    intro hpd
    let w : Fin 2 → ℝ :=
      if K 0 0 = 0 ∧ K 0 1 = 0 then ![1, 0] else fun i ↦ if i = 0 then -K 0 1 else K 0 0
    have hw_ne : w ≠ 0 := by
      by_cases hk : K 0 0 = 0 ∧ K 0 1 = 0
      · simp only [w, hk, and_self, ↓reduceIte]
        intro h0; exact one_ne_zero (congrFun h0 0)
      · simp only [w, hk, ↓reduceIte]
        intro h0
        apply hk
        exact ⟨congrFun h0 1, neg_eq_zero.mp (congrFun h0 0)⟩
    have hKw : K *ᵥ w = 0 := by
      ext i; fin_cases i
      by_cases hk : K 0 0 = 0 ∧ K 0 1 = 0
      · simp [w, hk, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [w, hk, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    let wℂ : Fin 2 → ℂ := fun i ↦ (w i : ℂ)
    have hwℂ_ne : wℂ ≠ 0 :=
      fun h0 ↦ hw_ne (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h0 i))
    have hq := hpd.dotProduct_mulVec_pos hwℂ_ne
    have hK_quad : star wℂ ⬝ᵥ (((4 : ℂ) • (Kᵀ * R * K).map Complex.ofRealHom) *ᵥ wℂ) = 0 := by
      have hreal : (Kᵀ * R * K) *ᵥ w = 0 := by
        rw [← Matrix.mulVec_mulVec, hKw, Matrix.mulVec_zero]
      have hcmplx : (Kᵀ * R * K).map Complex.ofRealHom *ᵥ wℂ = 0 := by
        ext i
        have hi := congrFun hreal i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
          wℂ, Pi.zero_apply] at hi ⊢
        exact_mod_cast hi
      rw [Matrix.smul_mulVec, hcmplx, smul_zero, dotProduct_zero]
    rw [hK_quad] at hq
    exact lt_irrefl (0 : ℂ) hq
  rw [← hres_eq] at hnot_pd
  exact ⟨hctrl, hAunit, Matrix.PosDef.one, hQN, Matrix.PosDef.one, hgap,
    errataTwoCycleDigraph_properties.2.2.2.2.1, hnot_pd⟩

/-- Refutation witness for auxiliary matrix norm bounds:
1. For controllable 1D `(A, B, Q, QN, R, N) = (1, 1, 1, 2 • 1, 1, 2)`, `QN - P(1) ≻ 0` holds and
   the step matrix has spectral radius `3 / 8`, yet omitting `l = 0` yields bound `3 / 4 < 5 / 3 =
   ‖Δ(1)‖`.
2. For controllable 2D `(A, B, Q, QN, R, N) = (!![0, 0; 1, 0], !![1; 0], 1, diag(4, 2), 1, 2)`,
   `QN - P(1) = 1 ≻ 0` holds and `rhcDeltaStepMatrix` has spectral radius `0`, yet `Δ(1)` is not
   symmetric and `1 < ‖Δ(1)‖`. -/
theorem erratum_lemma5_norm_counterexample :
    (let A1 : Matrix (Fin 1) (Fin 1) ℝ := 1
     let B1 : Matrix (Fin 1) (Fin 1) ℝ := 1
     let Q1 : Matrix (Fin 1) (Fin 1) ℝ := 1
     let QN1 : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
     let R1 : Matrix (Fin 1) (Fin 1) ℝ := 1
     let N1 : ℕ := 2
     Matrix.IsControllable A1 B1 ∧ Q1.PosDef ∧ QN1.PosDef ∧ R1.PosDef ∧
       (QN1 - Matrix.riccatiIter A1 B1 Q1 R1 QN1 1).PosDef ∧
       (3 / 8 : ℝ) ∈ spectrum ℝ (rhcDeltaStepMatrix A1 B1 Q1 QN1 R1 1) ∧
       (∀ ν ∈ spectrum ℂ ((rhcDeltaStepMatrix A1 B1 Q1 QN1 R1 1).map Complex.ofRealHom),
         ‖ν‖ = 3 / 8) ∧
       (3 / 8 : ℝ) ^ (N1 - 1) * ‖QN1‖ +
         ∑ l ∈ Finset.Ico 1 (N1 - 1), (3 / 8 : ℝ) ^ l * ‖Q1‖ <
           ‖rhcDelta A1 B1 Q1 QN1 R1 1 (N1 - 1)‖) ∧
    (let A2 : Matrix (Fin 2) (Fin 2) ℝ :=
       Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (1 : ℝ) else 0
     let B2 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
     let Q2 : Matrix (Fin 2) (Fin 2) ℝ := 1
     let QN2 : Matrix (Fin 2) (Fin 2) ℝ :=
       Matrix.of fun i j ↦ if i = j then (if i = 0 then (4 : ℝ) else 2) else 0
     let R2 : Matrix (Fin 1) (Fin 1) ℝ := 1
     let Δ2 := rhcDelta A2 B2 Q2 QN2 R2 1 1
     Matrix.IsControllable A2 B2 ∧ Q2.PosDef ∧ QN2.PosDef ∧ R2.PosDef ∧
       (QN2 - Matrix.riccatiIter A2 B2 Q2 R2 QN2 1).PosDef ∧ ¬ Δ2.IsSymm ∧
       (∀ ν ∈ spectrum ℂ ((rhcDeltaStepMatrix A2 B2 Q2 QN2 R2 0).map Complex.ofRealHom),
         ν = 0) ∧
       1 < ‖Δ2‖) := by
  refine ⟨?_, ?_⟩
  · intro A1 B1 Q1 QN1 R1 N1
    have hctrl : Matrix.IsControllable A1 B1 := isControllable_finOne A1 B1 (by norm_num [B1])
    have hQN1 : QN1.PosDef := Matrix.PosDef.one.smul (by norm_num)
    have hH0inv : (Matrix.lqrControlHessian B1 R1 QN1)⁻¹ =
        (1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.lqrControlHessian_def]
      ext i j; fin_cases i; fin_cases j; norm_num [B1, R1, QN1]
    have hP1 : Matrix.riccatiIter A1 B1 Q1 R1 QN1 1 = (5 / 3 : ℝ) • 1 := by
      rw [Matrix.riccatiIter_succ, Matrix.riccatiIter_zero, Matrix.riccatiStep_def, hH0inv]
      ext i j; fin_cases i; fin_cases j; norm_num [A1, B1, Q1, QN1]
    have hgap : (QN1 - Matrix.riccatiIter A1 B1 Q1 R1 QN1 1).PosDef := by
      rw [hP1]; dsimp only [QN1]; rw [← sub_smul]; exact Matrix.PosDef.one.smul (by norm_num)
    have hMinv : (1 + Matrix.riccatiIter A1 B1 Q1 R1 QN1 1 * B1 * R1⁻¹ * B1ᵀ)⁻¹ =
        (3 / 8 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hP1]
      ext i j; fin_cases i; fin_cases j; norm_num [B1, R1]
    have hM1 : rhcDeltaStepMatrix A1 B1 Q1 QN1 R1 1 = (3 / 8 : ℝ) • 1 := by
      rw [rhcDeltaStepMatrix_def, hMinv]; ext i j; fin_cases i; fin_cases j; norm_num [A1]
    have hspecR : (3 / 8 : ℝ) ∈ spectrum ℝ (rhcDeltaStepMatrix A1 B1 Q1 QN1 R1 1) := by
      rw [hM1, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
      refine ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 0), ?_⟩
      ext i; fin_cases i; simp [Matrix.smul_mulVec, Matrix.one_mulVec]
    have hspecC : ∀ ν ∈ spectrum ℂ ((rhcDeltaStepMatrix A1 B1 Q1 QN1 R1 1).map Complex.ofRealHom),
        ‖ν‖ = 3 / 8 := by
      intro ν hν
      rw [hM1, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hν
      obtain ⟨v, hv_ne, hMv⟩ := hν
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv_ne (funext fun i ↦ by fin_cases i; exact h0)
      have h0 := congrFun hMv 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply,
        Complex.ofRealHom_eq_coe, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        Pi.smul_apply] at h0
      have hν_eq : ν = 3 / 8 := mul_right_cancel₀ hv0 (by simpa [mul_comm] using h0.symm)
      rw [hν_eq]; norm_num
    have hΔ0inv : (1 + rhcP A1 B1 Q1 QN1 R1 1 0 * B1 * R1⁻¹ * B1ᵀ)⁻¹ =
        (1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [rhcP_zero]; ext i j; fin_cases i; fin_cases j; norm_num [B1, R1, QN1]
    have hΔ1 : rhcDelta A1 B1 Q1 QN1 R1 1 (N1 - 1) = (-5 / 3 : ℝ) • 1 := by
      change rhcDelta A1 B1 Q1 QN1 R1 1 1 = _
      rw [rhcDelta_succ, rhcDelta_zero, one_smul, hΔ0inv]
      ext i j; fin_cases i; fin_cases j; norm_num [A1, Q1, QN1]
    have hnorm_smul : ∀ c : ℝ,
        ‖c • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = |c| := fun c ↦ by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      have hclm : Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) (c • 1) =
          c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
        ext x i; simp
      rw [hclm, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
    have hnorm_lt : (3 / 8 : ℝ) ^ (N1 - 1) * ‖QN1‖ +
        ∑ l ∈ Finset.Ico 1 (N1 - 1), (3 / 8 : ℝ) ^ l * ‖Q1‖ <
          ‖rhcDelta A1 B1 Q1 QN1 R1 1 (N1 - 1)‖ := by
      have hico : Finset.Ico 1 (N1 - 1) = ∅ := by simp [N1]
      rw [hico, Finset.sum_empty, add_zero, hΔ1, hnorm_smul (-5 / 3 : ℝ), hnorm_smul (2 : ℝ)]
      norm_num [N1]
    exact ⟨hctrl, Matrix.PosDef.one, hQN1, Matrix.PosDef.one, hgap, hspecR, hspecC, hnorm_lt⟩
  · intro A2 B2 Q2 QN2 R2 Δ2
    have hctrl : Matrix.IsControllable A2 B2 := by
      refine isControllable_finTwo_col A2 B2 ?_
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, A2, B2]
    have hQN2 : QN2.PosDef := posDef_of_twoByTwo
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [QN2])
      (by norm_num [QN2]) (by norm_num [QN2])
    have hH2inv : (Matrix.lqrControlHessian B2 R2 QN2)⁻¹ =
        (1 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.lqrControlHessian_def]
      ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply, B2, QN2, R2]
    have hP2_1 : Matrix.riccatiIter A2 B2 Q2 R2 QN2 1 =
        Matrix.of (fun i j : Fin 2 ↦ if i = j then (if i = 0 then (3 : ℝ) else 1) else 0) := by
      rw [Matrix.riccatiIter_succ, Matrix.riccatiIter_zero, Matrix.riccatiStep_def, hH2inv]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, A2, B2, Q2, QN2]
    have hgap2 : (QN2 - Matrix.riccatiIter A2 B2 Q2 R2 QN2 1).PosDef := by
      have h1 : QN2 - Matrix.riccatiIter A2 B2 Q2 R2 QN2 1 = 1 := by
        rw [hP2_1]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [QN2]
      rw [h1]
      exact Matrix.PosDef.one
    have h0inv : (1 + rhcP A2 B2 Q2 QN2 R2 1 0 * B2 * R2⁻¹ * B2ᵀ)⁻¹ =
        Matrix.of (fun i j : Fin 2 ↦ if i = j then (if i = 0 then (1 / 5 : ℝ) else 1) else 0) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [rhcP_zero]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, B2, QN2, R2]
    have hΔ_eq : Δ2 = Matrix.of (fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (-1 : ℝ) else -2) else (if j = 0 then 0 else -1)) := by
      dsimp only [Δ2]
      rw [rhcDelta_succ, rhcDelta_zero, one_smul, h0inv]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, A2, Q2, QN2]
    have hnsymm : ¬ Δ2.IsSymm := fun h ↦ by
      have h01 := h.apply 0 1
      rw [hΔ_eq] at h01
      norm_num at h01
    have hM0_eq : rhcDeltaStepMatrix A2 B2 Q2 QN2 R2 0 =
        Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0) := by
      rw [rhcDeltaStepMatrix_def, Matrix.riccatiIter_zero]
      have h0' : (1 + QN2 * B2 * R2⁻¹ * B2ᵀ)⁻¹ =
          Matrix.of (fun i j : Fin 2 ↦ if i = j then (if i = 0 then (1 / 5 : ℝ) else 1) else 0) :=
        by simpa only [rhcP_zero] using h0inv
      rw [h0']
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, A2]
    have hspec0 : ∀ ν ∈ spectrum ℂ ((rhcDeltaStepMatrix A2 B2 Q2 QN2 R2 0).map Complex.ofRealHom),
        ν = 0 := by
      intro ν hν
      have hchar0 : (rhcDeltaStepMatrix A2 B2 Q2 QN2 R2 0).charpoly = Polynomial.X ^ 2 := by
        rw [hM0_eq, Matrix.charpoly, Matrix.det_fin_two]
        simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
        ring
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hchar0] at hν
      simpa [Polynomial.IsRoot.def] using hν
    have hnorm_gt : 1 < ‖Δ2‖ := by
      let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have hle := Matrix.l2_opNorm_mulVec Δ2 x
      have hx_sq : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq x, Fin.sum_univ_two]; norm_num [x]
      have hDx_sq : ‖WithLp.toLp 2 (Δ2 *ᵥ x.ofLp)‖ ^ 2 = 5 := by
        have hDx0 : (Δ2 *ᵥ x.ofLp) 0 = -2 := by
          rw [hΔ_eq]; norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, x]
        have hDx1 : (Δ2 *ᵥ x.ofLp) 1 = -1 := by
          rw [hΔ_eq]; norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, x]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [hDx0, hDx1]
        norm_num
      have hsq : (‖WithLp.toLp 2 (Δ2 *ᵥ x.ofLp)‖) ^ 2 ≤ (‖Δ2‖ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [hDx_sq, mul_pow, hx_sq] at hsq
      nlinarith [norm_nonneg Δ2]
    exact ⟨hctrl, Matrix.PosDef.one, hQN2, Matrix.PosDef.one, hgap2, hnsymm, hspec0, hnorm_gt⟩

end SufficientConditionCounterexamples

end Papers.arxiv_1406_6167
