module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Chen, "Synchronization of Frequency
   Modulated Multi-Agent Systems", arXiv:2108.06719 (v1), https://arxiv.org/abs/2108.06719.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.SpanningTreeSpectrum
public import Papers.arxiv_2108_06719.LyapunovISS

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Perturbed Consensus, H-Matrix Decomposition, and Algebraic Riccati Design

Formalizes Section IV (``, lines 815–1001) and the Section V finite-horizon
perturbed-consensus estimates (lines 1096–1133, 1202–1211) of Zhiyong Chen, *Synchronization of
Frequency Modulated Multi-Agent Systems*, `arXiv:2108.06719v1`, under standard Lean axioms.

## Main declarations

* `hasDirectedSpanningTree_iff_hasSpanningInTree`, `HasDirectedSpanningTree.one_le`,
  `IsNetworkAdjacency.isNonnegWeightMatrix`, `IsLaplacianHDecomposition`, `laplacianLeftEigvec`,
  `laplacianW`, `laplacianU`, `laplacianH`, `laplacianHDecomposition_spec`: spanning-tree bridge,
  reduced $H$-matrix block diagonalization $T L T^{-1} = \mathrm{diag}(0, H)$, and coordinate
  reconstruction $\sigma - (\mathbf{1}_n \otimes I_p)\bar\sigma = (U \otimes I_p)\zeta$.
* `consensusMatrix`, `consensusGainZeta`, `consensusGainChi`,
  `idealControl_eq_neg_toEuclideanLin_sum_outLaplacian`, `stackVec_chi_eq`,
  `toEuclideanLin_outLaplacian_kronecker_eq`, `norm_chi_apply_le`, `hasDerivWithinAt_consensusZeta`:
  modal matrix $A_\zeta = I_{n-1} \otimes S - H \otimes BM$, gains $\gamma_\zeta, \gamma_\chi$,
  compact control identities, and $\zeta$-dynamics.
* `consensus_finite_horizon_bound`: finite-horizon $[0, T]$ bounds on $\|\zeta(t)\|^2$,
  $\|\zeta(t)\|$, and $\|\chi_i(t)\|$ reused in Section V.
* `perturbed_consensus_limsup_le`, `perturbed_consensus_gain`, `exists_perturbed_consensus_gain`:
  Lemma 4.1 (``) and synchronization under $\phi(t) \to 0$.
* `exists_pos_eigenvalue_lower_bound_laplacianH`, `isHurwitzStable_consensusMatrix_of_riccati`:
  Remark 4.1 algebraic Riccati consensus gain synthesis.

## Source correspondence

* `FMMAS.tex`: `\eqref{eq:T}`–`\eqref{eq:H}` (lines 847–874),
  `\eqref{M}`, `\eqref{dsigma}`–`\eqref{zeta}`, `\eqref{gammazeta}`, lines 965–974, Lemma 4.1
  (``, lines 878–974), Remark 4.1 (lines 976–986), lines 1096–1133, 1202–1211.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_06719

open Filter Matrix Set Topology
open scoped Kronecker Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Directed Spanning Tree and Laplacian H-Matrix Block-Diagonalization -/

/-- Network spanning-tree connectivity coincides with `Digraph.HasSpanningInTree` on the support
digraph of `A`. -/
theorem hasDirectedSpanningTree_iff_hasSpanningInTree {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    HasDirectedSpanningTree A ↔ A.supportDigraph.HasSpanningInTree := by
  rw [hasDirectedSpanningTree_iff, Digraph.hasSpanningInTree_iff]

/-- Any network matrix admitting a directed spanning tree has at least one agent ($1 \le n$). -/
theorem HasDirectedSpanningTree.one_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (htree : HasDirectedSpanningTree A) : 1 ≤ n := by
  by_contra hn
  have : IsEmpty (Fin n) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
  exact Digraph.not_hasSpanningInTree_of_isEmpty A.supportDigraph
    (hasDirectedSpanningTree_iff_hasSpanningInTree.mp htree)

/-- Extract `Matrix.IsNonnegWeightMatrix` from `IsNetworkAdjacency`. -/
theorem IsNetworkAdjacency.isNonnegWeightMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) : A.IsNonnegWeightMatrix :=
  Matrix.isNonnegWeightMatrix_iff.mpr (isNetworkAdjacency_iff.mp hA).1

/-- Similarity block-diagonalization data $(r, W, U)$ for the out-Laplacian $L$ of $A$,
representing $T = \begin{bmatrix} r^\top \\ W \end{bmatrix}$ and
$T^{-1} = \begin{bmatrix} \mathbf{1} & U \end{bmatrix}$. -/
def IsLaplacianHDecomposition {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (W : Matrix (Fin (n - 1)) (Fin n) ℝ) (U : Matrix (Fin n) (Fin (n - 1)) ℝ) : Prop :=
  r ᵥ* A.outLaplacian = 0 ∧ r ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 ∧ W *ᵥ (fun _ ↦ (1 : ℝ)) = 0 ∧
    r ᵥ* U = 0 ∧ W * U = 1 ∧ Matrix.of (fun (_ : Fin n) j ↦ r j) + U * W = 1

theorem isLaplacianHDecomposition_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (W : Matrix (Fin (n - 1)) (Fin n) ℝ) (U : Matrix (Fin n) (Fin (n - 1)) ℝ) :
    IsLaplacianHDecomposition A r W U =
      (r ᵥ* A.outLaplacian = 0 ∧ r ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 ∧ W *ᵥ (fun _ ↦ (1 : ℝ)) = 0 ∧
        r ᵥ* U = 0 ∧ W * U = 1 ∧ Matrix.of (fun (_ : Fin n) j ↦ r j) + U * W = 1) := by rfl

@[simp]
theorem isLaplacianHDecomposition_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℝ}
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} {U : Matrix (Fin n) (Fin (n - 1)) ℝ} :
    IsLaplacianHDecomposition A r W U ↔
      r ᵥ* A.outLaplacian = 0 ∧ r ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 ∧ W *ᵥ (fun _ ↦ (1 : ℝ)) = 0 ∧
        r ᵥ* U = 0 ∧ W * U = 1 ∧ Matrix.of (fun (_ : Fin n) j ↦ r j) + U * W = 1 := by rfl

private lemma outLaplacian_mul_rankOne_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) : A.outLaplacian * Matrix.of (fun (_ : Fin n) j ↦ r j) = 0 := by
  ext i j
  have hL1 : ∑ k : Fin n, A.outLaplacian i k = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun (Matrix.outLaplacian_mulVec_const A (1 : ℝ)) i
  rw [Matrix.mul_apply]; change (∑ k : Fin n, A.outLaplacian i k * r j) = 0
  rw [← Finset.sum_mul, hL1, zero_mul]

private lemma rankOne_mul_outLaplacian_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {r : Fin n → ℝ} (hr : r ᵥ* A.outLaplacian = 0) :
    Matrix.of (fun (_ : Fin n) j ↦ r j) * A.outLaplacian = 0 := by
  ext i j; rw [Matrix.mul_apply]; simpa [Matrix.vecMul, dotProduct] using congrFun hr j

/-- Projection identity $L U W = L$ for a Laplacian $H$-matrix decomposition. -/
theorem IsLaplacianHDecomposition.outLaplacian_mul_U_mul_W {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {r : Fin n → ℝ} {W : Matrix (Fin (n - 1)) (Fin n) ℝ} {U : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hT : IsLaplacianHDecomposition A r W U) : A.outLaplacian * U * W = A.outLaplacian := by
  have hUW := eq_sub_of_add_eq' (isLaplacianHDecomposition_iff.mp hT).2.2.2.2.2
  rw [Matrix.mul_assoc, hUW, Matrix.mul_sub, Matrix.mul_one,
    outLaplacian_mul_rankOne_eq_zero A r, sub_zero]

private lemma outLaplacian_left_proj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℝ}
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} {U : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hT : IsLaplacianHDecomposition A r W U) : U * W * A.outLaplacian = A.outLaplacian := by
  have hT' := isLaplacianHDecomposition_iff.mp hT
  have hUW := eq_sub_of_add_eq' hT'.2.2.2.2.2
  rw [hUW, Matrix.sub_mul, Matrix.one_mul, rankOne_mul_outLaplacian_eq_zero hT'.1, sub_zero]

/-- Intertwining identity $W L = (W L U) W$. -/
theorem IsLaplacianHDecomposition.W_mul_outLaplacian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {r : Fin n → ℝ} {W : Matrix (Fin (n - 1)) (Fin n) ℝ} {U : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hT : IsLaplacianHDecomposition A r W U) :
    W * A.outLaplacian = (W * A.outLaplacian * U) * W := by
  conv_lhs => rw [← hT.outLaplacian_mul_U_mul_W]
  simp only [Matrix.mul_assoc]

/-- Intertwining identity $L U = U (W L U)$. -/
theorem IsLaplacianHDecomposition.outLaplacian_mul_U {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {r : Fin n → ℝ} {W : Matrix (Fin (n - 1)) (Fin n) ℝ} {U : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hT : IsLaplacianHDecomposition A r W U) :
    A.outLaplacian * U = U * (W * A.outLaplacian * U) := by
  conv_lhs => rw [← outLaplacian_left_proj hT]
  simp only [Matrix.mul_assoc]

private lemma toEuclideanLin_mul_apply {α β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] (M : Matrix α β ℝ) (N : Matrix β γ ℝ) (x : EuclideanSpace ℝ γ) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  ext i; change ((M * N) *ᵥ x.ofLp) i = (M *ᵥ (N *ᵥ x.ofLp)) i; rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  ext i; change ((1 : Matrix ι ι ℝ) *ᵥ x.ofLp) i = x.ofLp i; rw [Matrix.one_mulVec]

private lemma one_kronecker_one {α β : Type*} [DecidableEq α] [DecidableEq β] :
    (1 : Matrix α α ℝ) ⊗ₖ (1 : Matrix β β ℝ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Prod.ext_iff]
  split_ifs <;> simp_all

/-- Coordinate reconstruction $\sigma - (\mathbf{1}_n \otimes I_p)\bar\sigma = (U \otimes I_p)\zeta$
from the Laplacian $H$-matrix decomposition. -/
theorem IsLaplacianHDecomposition.stackVec_sub_weightedAvg {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℝ} {W : Matrix (Fin (n - 1)) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin (n - 1)) ℝ} (hT : IsLaplacianHDecomposition A r W U)
    (σ : Fin n → EuclideanSpace ℝ (Fin p)) :
    stackVec (Fin n) p (fun i ↦ σ i - ∑ j : Fin n, r j • σ j) =
      (U ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin
        ((W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (stackVec (Fin n) p σ)) := by
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ j ↦ r j
  let Ip : Matrix (Fin p) (Fin p) ℝ := 1
  have hRUW : R + U * W = 1 := (isLaplacianHDecomposition_iff.mp hT).2.2.2.2.2
  have hsplit : stackVec (Fin n) p σ = (R ⊗ₖ Ip).toEuclideanLin (stackVec (Fin n) p σ) +
      (U ⊗ₖ Ip).toEuclideanLin ((W ⊗ₖ Ip).toEuclideanLin (stackVec (Fin n) p σ)) := by
    calc stackVec (Fin n) p σ
        = ((1 : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ)).toEuclideanLin
            (stackVec (Fin n) p σ) := (toEuclideanLin_one_apply _).symm
      _ = ((R + U * W) ⊗ₖ Ip).toEuclideanLin (stackVec (Fin n) p σ) := by
          rw [hRUW, one_kronecker_one]
      _ = (R ⊗ₖ Ip + (U ⊗ₖ Ip) * (W ⊗ₖ Ip)).toEuclideanLin (stackVec (Fin n) p σ) := by
          rw [Matrix.add_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = (R ⊗ₖ Ip).toEuclideanLin (stackVec (Fin n) p σ) +
            (U ⊗ₖ Ip).toEuclideanLin ((W ⊗ₖ Ip).toEuclideanLin (stackVec (Fin n) p σ)) := by
          rw [map_add, LinearMap.add_apply, toEuclideanLin_mul_apply]
  have hRσ : (R ⊗ₖ Ip).toEuclideanLin (stackVec (Fin n) p σ) =
      stackVec (Fin n) p (fun _ ↦ ∑ j : Fin n, r j • σ j) := by
    rw [toEuclideanLin_kronecker_stackVec]; congr 1; ext i; simp [R, Ip]
  let σc : Fin n → EuclideanSpace ℝ (Fin p) := fun _ ↦ ∑ j : Fin n, r j • σ j
  change stackVec (Fin n) p (σ - σc) = _
  rw [map_sub (stackVec (Fin n) p) σ σc, ← hRσ]
  let v₁ := (R ⊗ₖ Ip).toEuclideanLin (stackVec (Fin n) p σ)
  let v₂ := (U ⊗ₖ Ip).toEuclideanLin ((W ⊗ₖ Ip).toEuclideanLin (stackVec (Fin n) p σ))
  change stackVec (Fin n) p σ - v₁ = v₂
  rw [show stackVec (Fin n) p σ = v₁ + v₂ from hsplit]; exact add_sub_cancel_left v₁ v₂

/-- Pairwise agent disagreement bound $\|\sigma_i - \sigma_j\| \le 2 \|U \otimes I_p\| \|\zeta\|$.
-/
theorem IsLaplacianHDecomposition.norm_sub_le_two_mul_kronecker {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℝ} {W : Matrix (Fin (n - 1)) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin (n - 1)) ℝ} (hT : IsLaplacianHDecomposition A r W U)
    (σ : Fin n → EuclideanSpace ℝ (Fin p)) (i j : Fin n) :
    ‖σ i - σ j‖ ≤ 2 * ‖U ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)‖ *
      ‖(W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (stackVec (Fin n) p σ)‖ := by
  let σBar : EuclideanSpace ℝ (Fin p) := ∑ k : Fin n, r k • σ k
  let ζ := (W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (stackVec (Fin n) p σ)
  have hk (k : Fin n) : ‖σ k - σBar‖ ≤ ‖U ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)‖ * ‖ζ‖ := by
    have h1 := norm_le_norm_stackVec p (fun l ↦ σ l - σBar) k
    rw [hT.stackVec_sub_weightedAvg σ] at h1
    exact h1.trans (norm_toEuclideanLin_le (U ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) ζ)
  rw [show σ i - σ j = (σ i - σBar) - (σ j - σBar) from (sub_sub_sub_cancel_right _ _ _).symm]
  exact (norm_sub_le _ _).trans ((add_le_add (hk i) (hk j)).trans_eq (by ring))

private lemma exists_hMatrix_witness {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) (htree : HasDirectedSpanningTree A) :
    ∃ (r : Fin n → ℝ) (W : Matrix (Fin (n - 1)) (Fin n) ℝ)
      (U : Matrix (Fin n) (Fin (n - 1)) ℝ),
      IsLaplacianHDecomposition A r W U ∧ (∀ i : Fin n, 0 ≤ r i) ∧
        (-(W * A.outLaplacian * U)).IsHurwitzStable := by
  obtain ⟨r, W, U, hrL, hr1, hr_nn, hW1, hrU, hWU, hRUW, -, -, -, hHur⟩ :=
    Matrix.exists_outLaplacian_hMatrix_fin htree.one_le hA.isNonnegWeightMatrix
      (hasDirectedSpanningTree_iff_hasSpanningInTree.mp htree)
  exact ⟨r, W, U, isLaplacianHDecomposition_iff.mpr ⟨hrL, hr1, hW1, hrU, hWU, hRUW⟩, hr_nn, hHur⟩

/-- Canonical nonnegative normalized left zero-eigenvector $r$ of $A.\mathrm{outLaplacian}$. -/
noncomputable def laplacianLeftEigvec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) (htree : HasDirectedSpanningTree A) : Fin n → ℝ :=
  Classical.choose (exists_hMatrix_witness hA htree)

/-- Canonical $(n - 1) \times n$ left reduction matrix $W$ of the out-Laplacian decomposition. -/
noncomputable def laplacianW {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) (htree : HasDirectedSpanningTree A) :
    Matrix (Fin (n - 1)) (Fin n) ℝ :=
  Classical.choose (Classical.choose_spec (exists_hMatrix_witness hA htree))

/-- Canonical $n \times (n - 1)$ right reduction matrix $U$ of the out-Laplacian decomposition. -/
noncomputable def laplacianU {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) (htree : HasDirectedSpanningTree A) :
    Matrix (Fin n) (Fin (n - 1)) ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_hMatrix_witness hA htree)))

/-- Canonical reduced $H$-matrix $H = W L U$ associated with $A$. -/
noncomputable def laplacianH {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) (htree : HasDirectedSpanningTree A) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  laplacianW hA htree * A.outLaplacian * laplacianU hA htree

theorem laplacianH_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) (htree : HasDirectedSpanningTree A) :
    laplacianH hA htree = laplacianW hA htree * A.outLaplacian * laplacianU hA htree := by rfl

/-- Canonical Laplacian H-matrix decomposition properties under `IsNetworkAdjacency A` and
`HasDirectedSpanningTree A`. -/
theorem laplacianHDecomposition_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) (htree : HasDirectedSpanningTree A) :
    IsLaplacianHDecomposition A (laplacianLeftEigvec hA htree)
        (laplacianW hA htree) (laplacianU hA htree) ∧
      (∀ i : Fin n, 0 ≤ laplacianLeftEigvec hA htree i) ∧
      (-laplacianH hA htree).IsHurwitzStable := by
  simpa only [laplacianLeftEigvec, laplacianW, laplacianU, laplacianH] using
    Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (exists_hMatrix_witness hA htree)))

/-! ### 2. Modal Consensus Matrix, ISS Gains, and Stacked Trajectory Identities -/

/-- Modal consensus closed-loop matrix $A_\zeta = I_{n-1} \otimes S - H \otimes BM$. -/
def consensusMatrix {n p m : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin p) ℝ) (H : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) :
    Matrix (Fin (n - 1) × Fin p) (Fin (n - 1) × Fin p) ℝ :=
  (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) ⊗ₖ S - H ⊗ₖ (B * M)

theorem consensusMatrix_def {n p m : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin m) ℝ) (M : Matrix (Fin m) (Fin p) ℝ)
    (H : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) :
    consensusMatrix S B M H = (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) ⊗ₖ S - H ⊗ₖ (B * M) := by
  rfl

/-- Perturbed-consensus gain $\gamma_\zeta = \sqrt{\varpi(Q)} \|Q(W \otimes BM)\|$ where $Q \succ 0$
solves $Q A_\zeta + A_\zeta^\top Q = -2 I$. -/
noncomputable def consensusGainZeta {n p m : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {H : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ} (W : Matrix (Fin (n - 1)) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin m) ℝ) (M : Matrix (Fin m) (Fin p) ℝ)
    (hHurwitz : (consensusMatrix S B M H).IsHurwitzStable) : ℝ :=
  Real.sqrt (hurwitzLyapunovMatrix_posDef hHurwitz).spectralCond *
    ‖hurwitzLyapunovMatrix hHurwitz * (W ⊗ₖ (B * M))‖

theorem consensusGainZeta_def {n p m : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {H : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ} (W : Matrix (Fin (n - 1)) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin m) ℝ) (M : Matrix (Fin m) (Fin p) ℝ)
    (hHurwitz : (consensusMatrix S B M H).IsHurwitzStable) :
    consensusGainZeta W B M hHurwitz =
      Real.sqrt (hurwitzLyapunovMatrix_posDef hHurwitz).spectralCond *
        ‖hurwitzLyapunovMatrix hHurwitz * (W ⊗ₖ (B * M))‖ := by rfl

theorem consensusGainZeta_nonneg {n p m : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {H : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ} (W : Matrix (Fin (n - 1)) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin m) ℝ) (M : Matrix (Fin m) (Fin p) ℝ)
    (hHurwitz : (consensusMatrix S B M H).IsHurwitzStable) :
    0 ≤ consensusGainZeta W B M hHurwitz := by rw [consensusGainZeta_def]; positivity

/-- Perturbed-consensus gain $\gamma_\chi = \|M\| (\|LU\| \gamma_\zeta + 1)$. -/
noncomputable def consensusGainChi {n p m : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {H : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ} (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin (n - 1)) (Fin n) ℝ) (U : Matrix (Fin n) (Fin (n - 1)) ℝ)
    (B : Matrix (Fin p) (Fin m) ℝ) (M : Matrix (Fin m) (Fin p) ℝ)
    (hHurwitz : (consensusMatrix S B M H).IsHurwitzStable) : ℝ :=
  ‖M‖ * (‖A.outLaplacian * U‖ * consensusGainZeta W B M hHurwitz + 1)

theorem consensusGainChi_def {n p m : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {H : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ} (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin (n - 1)) (Fin n) ℝ) (U : Matrix (Fin n) (Fin (n - 1)) ℝ)
    (B : Matrix (Fin p) (Fin m) ℝ) (M : Matrix (Fin m) (Fin p) ℝ)
    (hHurwitz : (consensusMatrix S B M H).IsHurwitzStable) :
    consensusGainChi A W U B M hHurwitz =
      ‖M‖ * (‖A.outLaplacian * U‖ * consensusGainZeta W B M hHurwitz + 1) := by rfl

theorem consensusGainChi_nonneg {n p m : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {H : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ} (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin (n - 1)) (Fin n) ℝ) (U : Matrix (Fin n) (Fin (n - 1)) ℝ)
    (B : Matrix (Fin p) (Fin m) ℝ) (M : Matrix (Fin m) (Fin p) ℝ)
    (hHurwitz : (consensusMatrix S B M H).IsHurwitzStable) :
    0 ≤ consensusGainChi A W U B M hHurwitz := by
  rw [consensusGainChi_def]
  exact mul_nonneg (norm_nonneg _)
    (add_nonneg (mul_nonneg (norm_nonneg _) (consensusGainZeta_nonneg W B M hHurwitz)) zero_le_one)

/-- Express `idealControl` at agent `i` using the $i$-th row of `A.outLaplacian`. -/
theorem idealControl_eq_neg_toEuclideanLin_sum_outLaplacian {n p m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsNonnegWeightMatrix) (M : Matrix (Fin m) (Fin p) ℝ)
    (v : Fin n → EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    idealControl M A v i = -M.toEuclideanLin (∑ j : Fin n, A.outLaplacian i j • v j) := by
  rw [idealControl_def, sum_neighborFinset_smul_eq_sum_univ hA i (fun j ↦ v i - v j)]
  congr 2
  have hsum : ∑ j : Fin n, A.outLaplacian i j • v j =
      (∑ j : Fin n, (if i = j then A.outWeight i else 0) • v j) - ∑ j : Fin n, A i j • v j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.outLaplacian_apply, sub_smul]
  have hdiag : (∑ j : Fin n, (if i = j then A.outWeight i else 0) • v j) =
      A.outWeight i • v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, hdiag, Matrix.outWeight_def, Finset.sum_smul, ← Finset.sum_sub_distrib]
  exact (Finset.sum_congr rfl fun j _ ↦ (smul_sub (A i j) (v i) (v j)).symm).symm

/-- Compact stacked control identity $\chi = -(L \otimes M)\sigma + (I_n \otimes M)\phi$ from
line 965. -/
theorem stackVec_chi_eq {n p m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsNetworkAdjacency A)
    {M : Matrix (Fin m) (Fin p) ℝ} {σ_val ϕ_val : Fin n → EuclideanSpace ℝ (Fin p)}
    {χ_val : Fin n → EuclideanSpace ℝ (Fin m)}
    (hχ : ∀ i : Fin n, χ_val i = idealControl M A σ_val i + M.toEuclideanLin (ϕ_val i)) :
    stackVec (Fin n) m χ_val =
      -(A.outLaplacian ⊗ₖ M).toEuclideanLin (stackVec (Fin n) p σ_val) +
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M).toEuclideanLin (stackVec (Fin n) p ϕ_val) := by
  have hL : stackVec (Fin n) m (idealControl M A σ_val) =
      -(A.outLaplacian ⊗ₖ M).toEuclideanLin (stackVec (Fin n) p σ_val) := by
    rw [toEuclideanLin_kronecker_stackVec, ← map_neg]; congr 1; ext i k
    rw [idealControl_eq_neg_toEuclideanLin_sum_outLaplacian hA.isNonnegWeightMatrix M σ_val i,
      map_sum]
    simp_rw [map_smul]; rfl
  have hI : ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M).toEuclideanLin (stackVec (Fin n) p ϕ_val) =
      stackVec (Fin n) m (fun i ↦ M.toEuclideanLin (ϕ_val i)) := by
    rw [toEuclideanLin_kronecker_stackVec]; congr 1; ext i; simp [Matrix.one_apply]
  let g : Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦ M.toEuclideanLin (ϕ_val i)
  have hsum : stackVec (Fin n) m χ_val = stackVec (Fin n) m (idealControl M A σ_val) +
      stackVec (Fin n) m g := by
    rw [show χ_val = idealControl M A σ_val + g from funext hχ]
    exact map_add (stackVec (Fin n) m) (idealControl M A σ_val) g
  rw [hsum, hL, hI]

/-- Reduced Laplacian Kronecker identity $(L \otimes M)\sigma = (LU \otimes M)\zeta$ from
line 953. -/
theorem toEuclideanLin_outLaplacian_kronecker_eq {n p m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {r : Fin n → ℝ} {W : Matrix (Fin (n - 1)) (Fin n) ℝ} {U : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hT : IsLaplacianHDecomposition A r W U) (M : Matrix (Fin m) (Fin p) ℝ)
    (v : Fin n → EuclideanSpace ℝ (Fin p)) :
    (A.outLaplacian ⊗ₖ M).toEuclideanLin (stackVec (Fin n) p v) =
      ((A.outLaplacian * U) ⊗ₖ M).toEuclideanLin
        ((W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (stackVec (Fin n) p v)) := by
  rw [← toEuclideanLin_mul_apply, ← Matrix.mul_kronecker_mul, hT.outLaplacian_mul_U_mul_W,
    Matrix.mul_one]

private lemma norm_stackVec_const_fin_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖stackVec (Fin 1) d (fun _ ↦ x)‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (norm_nonneg _) <;>
    simp [norm_stackVec_sq]

/-- Per-agent control norm estimate $\|\chi_i\| \le \|L_i U\| \|M\| \|\zeta\| + \|M\| \|\phi_i\|$
from lines 1113–1127. -/
theorem norm_chi_apply_le {n p m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsNetworkAdjacency A)
    {r : Fin n → ℝ} {W : Matrix (Fin (n - 1)) (Fin n) ℝ} {U : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hT : IsLaplacianHDecomposition A r W U) (M : Matrix (Fin m) (Fin p) ℝ)
    (σ_val ϕ_val : Fin n → EuclideanSpace ℝ (Fin p)) (χ_i : EuclideanSpace ℝ (Fin m)) (i : Fin n)
    (hχ : χ_i = idealControl M A σ_val i + M.toEuclideanLin (ϕ_val i)) :
    ‖χ_i‖ ≤ ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ *
        ‖(W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (stackVec (Fin n) p σ_val)‖ +
      ‖M‖ * ‖ϕ_val i‖ := by
  let ζ := (W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (stackVec (Fin n) p σ_val)
  have hideal : ‖idealControl M A σ_val i‖ ≤ ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ * ‖ζ‖ := by
    have hrow : stackVec (Fin 1) m (fun _ ↦ -idealControl M A σ_val i) =
        (rowMatrix A.outLaplacian i ⊗ₖ M).toEuclideanLin (stackVec (Fin n) p σ_val) := by
      rw [toEuclideanLin_kronecker_stackVec]; congr 1; ext _
      rw [idealControl_eq_neg_toEuclideanLin_sum_outLaplacian hA.isNonnegWeightMatrix, neg_neg]
      simp [rowMatrix_apply, map_sum, map_smul]
    have hfac : rowMatrix A.outLaplacian i ⊗ₖ M =
        (rowMatrix (A.outLaplacian * U) i ⊗ₖ M) * (W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, rowMatrix_mul, hT.outLaplacian_mul_U_mul_W]
    calc ‖idealControl M A σ_val i‖
        = ‖stackVec (Fin 1) m (fun _ ↦ -idealControl M A σ_val i)‖ := by
          rw [norm_stackVec_const_fin_one, norm_neg]
      _ = ‖(rowMatrix (A.outLaplacian * U) i ⊗ₖ M).toEuclideanLin ζ‖ := by
          rw [hrow, hfac, toEuclideanLin_mul_apply]
      _ ≤ ‖rowMatrix (A.outLaplacian * U) i ⊗ₖ M‖ * ‖ζ‖ := norm_toEuclideanLin_le _ _
      _ ≤ ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ * ‖ζ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_kronecker _ _).le (norm_nonneg _)
  rw [hχ]; exact (norm_add_le _ _).trans (add_le_add hideal (norm_toEuclideanLin_le M (ϕ_val i)))

private lemma hasDerivWithinAt_toEuclideanLin {r₁ r₂ c₁ c₂ : ℕ}
    (M : Matrix (Fin r₁ × Fin r₂) (Fin c₁ × Fin c₂) ℝ) {f : ℝ → EuclideanSpace ℝ (Fin c₁ × Fin c₂)}
    {f' : EuclideanSpace ℝ (Fin c₁ × Fin c₂)} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun τ ↦ M.toEuclideanLin (f τ)) (M.toEuclideanLin f') s t :=
  (M.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hf : _)

/-- Transformed $\zeta$-dynamics along perturbed consensus trajectories. -/
theorem hasDerivWithinAt_consensusZeta {n p m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) {r : Fin n → ℝ} {W : Matrix (Fin (n - 1)) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin (n - 1)) ℝ} (hT : IsLaplacianHDecomposition A r W U)
    (S : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin p) ℝ)
    {σ ϕ : Fin n → ℝ → EuclideanSpace ℝ (Fin p)} {χ : Fin n → ℝ → EuclideanSpace ℝ (Fin m)}
    (hχ : ∀ i : Fin n, ∀ t ∈ Ici (0 : ℝ),
      χ i t = idealControl M A (fun k ↦ σ k t) i + M.toEuclideanLin (ϕ i t))
    (hσ : ∀ i : Fin n, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (σ i) (S.toEuclideanLin (σ i t) + B.toEuclideanLin (χ i t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt
      (fun τ ↦ (W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin
        (stackVec (Fin n) p (fun i ↦ σ i τ)))
      ((consensusMatrix S B M (W * A.outLaplacian * U)).toEuclideanLin
          ((W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin
            (stackVec (Fin n) p (fun i ↦ σ i t))) +
        (W ⊗ₖ (B * M)).toEuclideanLin (stackVec (Fin n) p (fun i ↦ ϕ i t)))
      (Ici 0) t := by
  let σ_vec : ℝ → EuclideanSpace ℝ (Fin n × Fin p) :=
    fun τ ↦ stackVec (Fin n) p (fun i ↦ σ i τ)
  let ϕ_vec := stackVec (Fin n) p (fun i ↦ ϕ i t)
  let χ_vec := stackVec (Fin n) m (fun i ↦ χ i t)
  have hσ_vec : HasDerivWithinAt σ_vec
      (stackVec (Fin n) p (fun i ↦ S.toEuclideanLin (σ i t) + B.toEuclideanLin (χ i t)))
      (Ici 0) t :=
    (stackVec (Fin n) p).toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
      t (hasDerivWithinAt_pi.mpr fun i ↦ hσ i t ht)
  have hstack_eq :
      stackVec (Fin n) p (fun i ↦ S.toEuclideanLin (σ i t) + B.toEuclideanLin (χ i t)) =
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ S - A.outLaplacian ⊗ₖ (B * M)).toEuclideanLin (σ_vec t) +
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (B * M)).toEuclideanLin ϕ_vec := by
    have hS : stackVec (Fin n) p (fun i ↦ S.toEuclideanLin (σ i t)) =
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ S).toEuclideanLin (σ_vec t) := by
      rw [toEuclideanLin_kronecker_stackVec]; congr 1; ext i; simp [Matrix.one_apply]
    have hB : stackVec (Fin n) p (fun i ↦ B.toEuclideanLin (χ i t)) =
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ B).toEuclideanLin χ_vec := by
      rw [toEuclideanLin_kronecker_stackVec]; congr 1; ext i; simp [Matrix.one_apply]
    have hχ_vec : χ_vec = -(A.outLaplacian ⊗ₖ M).toEuclideanLin (σ_vec t) +
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M).toEuclideanLin ϕ_vec :=
      stackVec_chi_eq hA fun i ↦ hχ i t ht
    let f₁ : Fin n → EuclideanSpace ℝ (Fin p) := fun i ↦ S.toEuclideanLin (σ i t)
    let f₂ : Fin n → EuclideanSpace ℝ (Fin p) := fun i ↦ B.toEuclideanLin (χ i t)
    change stackVec (Fin n) p (f₁ + f₂) = _
    rw [map_add (stackVec (Fin n) p) f₁ f₂, hS, hB, hχ_vec, map_add, map_neg,
      ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, map_sub, LinearMap.sub_apply]
    abel
  refine (hasDerivWithinAt_toEuclideanLin (W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
    (hσ_vec.congr_deriv hstack_eq)).congr_deriv ?_
  have hL_term : (W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin
      (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ S -
        A.outLaplacian ⊗ₖ (B * M)).toEuclideanLin (σ_vec t)) =
      (consensusMatrix S B M (W * A.outLaplacian * U)).toEuclideanLin
        ((W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (σ_vec t)) := by
    simp only [← toEuclideanLin_mul_apply, Matrix.mul_sub, consensusMatrix_def, Matrix.sub_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [← hT.W_mul_outLaplacian]
  have hϕ_term : (W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin
      (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (B * M)).toEuclideanLin ϕ_vec) =
      (W ⊗ₖ (B * M)).toEuclideanLin ϕ_vec := by
    rw [← toEuclideanLin_mul_apply, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [map_add, hL_term, hϕ_term]

/-! ### 3. Finite-Horizon `[0, T]` Bounds and ISS Lyapunov Dissipation -/

private lemma zeta_lyapunov_dissipation {n p m : ℕ} [Nonempty (Fin (n - 1) × Fin p)]
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) {r : Fin n → ℝ} {W : Matrix (Fin (n - 1)) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin (n - 1)) ℝ} (hT : IsLaplacianHDecomposition A r W U)
    {S : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin m) ℝ}
    {M : Matrix (Fin m) (Fin p) ℝ}
    (hHurwitz : (consensusMatrix S B M (W * A.outLaplacian * U)).IsHurwitzStable)
    {σ ϕ : Fin n → ℝ → EuclideanSpace ℝ (Fin p)} {χ : Fin n → ℝ → EuclideanSpace ℝ (Fin m)}
    (hχ : ∀ i : Fin n, ∀ t ∈ Ici (0 : ℝ),
      χ i t = idealControl M A (fun k ↦ σ k t) i + M.toEuclideanLin (ϕ i t))
    (hσ : ∀ i : Fin n, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (σ i) (S.toEuclideanLin (σ i t) + B.toEuclideanLin (χ i t)) (Ici 0) t) :
    let ζ := fun t ↦ (W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin
      (stackVec (Fin n) p (fun i ↦ σ i t))
    let Q := hurwitzLyapunovMatrix hHurwitz
    let hQ := hurwitzLyapunovMatrix_posDef hHurwitz
    let V := fun t ↦ ⟪ζ t, Q.toEuclideanLin (ζ t)⟫
    ∃ V' : ℝ → ℝ,
      (∀ t ∈ Ici (0 : ℝ), hQ.isHermitian.isSymm.minEigenvalue * ‖ζ t‖ ^ 2 ≤ V t ∧
        V t ≤ hQ.isHermitian.isSymm.maxEigenvalue * ‖ζ t‖ ^ 2) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ), V' t ≤ -(1 / hQ.isHermitian.isSymm.maxEigenvalue) * V t +
        ‖Q * (W ⊗ₖ (B * M))‖ ^ 2 * ‖stackVec (Fin n) p (fun i ↦ ϕ i t)‖ ^ 2) := by
  intro ζ Q hQ V
  let A_ζ := consensusMatrix S B M (W * A.outLaplacian * U)
  let K_w := Q * (W ⊗ₖ (B * M))
  let ϕ_vec := fun t ↦ stackVec (Fin n) p (fun i ↦ ϕ i t)
  refine ⟨fun t ↦ 2 * ⟪ζ t, Q.toEuclideanLin
      (A_ζ.toEuclideanLin (ζ t) + (W ⊗ₖ (B * M)).toEuclideanLin (ϕ_vec t))⟫,
    fun t _ ↦ inner_toEuclideanLin_bounds hQ (ζ t),
    fun t ht ↦ hasDerivWithinAt_quadForm_Ici (hurwitzLyapunovMatrix_isSymm hHurwitz)
      (hasDerivWithinAt_consensusZeta hA hT S B M hχ hσ ht),
    fun t _ ↦ ?_⟩
  have hdiss := two_mul_inner_lyapunov_dissipation (hurwitzLyapunovMatrix_isSymm hHurwitz)
    (hurwitzLyapunovMatrix_lyapunov_eq hHurwitz) (ζ t) ((W ⊗ₖ (B * M)).toEuclideanLin (ϕ_vec t))
  have hQ_norm : ‖Q.toEuclideanLin ((W ⊗ₖ (B * M)).toEuclideanLin (ϕ_vec t))‖ ^ 2 ≤
      ‖K_w‖ ^ 2 * ‖ϕ_vec t‖ ^ 2 := by
    rw [← toEuclideanLin_mul_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le K_w (ϕ_vec t)) 2
  have hneg : -(‖ζ t‖ ^ 2) ≤ -(1 / hQ.isHermitian.isSymm.maxEigenvalue) * V t := by
    rw [neg_mul, one_div_mul_eq_div, neg_le_neg_iff, div_le_iff₀ hQ.maxEigenvalue_pos, mul_comm]
    exact (inner_toEuclideanLin_bounds hQ (ζ t)).2
  exact hdiss.trans (add_le_add hneg hQ_norm)

/-- Finite-horizon `[0, T]` bounds on `‖ζ t‖ ^ 2`, `‖ζ t‖`, and `‖χ i t‖` along perturbed consensus
trajectories. -/
theorem consensus_finite_horizon_bound {n p m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) {r : Fin n → ℝ} {W : Matrix (Fin (n - 1)) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin (n - 1)) ℝ} (hT : IsLaplacianHDecomposition A r W U)
    {S : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin m) ℝ}
    {M : Matrix (Fin m) (Fin p) ℝ}
    (hHurwitz : (consensusMatrix S B M (W * A.outLaplacian * U)).IsHurwitzStable)
    {σ ϕ : Fin n → ℝ → EuclideanSpace ℝ (Fin p)} {χ : Fin n → ℝ → EuclideanSpace ℝ (Fin m)}
    (hχ : ∀ i : Fin n, ∀ t ∈ Ici (0 : ℝ),
      χ i t = idealControl M A (fun k ↦ σ k t) i + M.toEuclideanLin (ϕ i t))
    (hσ : ∀ i : Fin n, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (σ i) (S.toEuclideanLin (σ i t) + B.toEuclideanLin (χ i t)) (Ici 0) t)
    {T B_ϕ : ℝ} (hT_nonneg : 0 ≤ T) (hB_nonneg : 0 ≤ B_ϕ)
    (hϕ_bdd : ∀ t ∈ Icc (0 : ℝ) T, ‖stackVec (Fin n) p (fun i ↦ ϕ i t)‖ ≤ B_ϕ) :
    let ζ := fun t ↦ (W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin
      (stackVec (Fin n) p (fun i ↦ σ i t))
    let hQ := hurwitzLyapunovMatrix_posDef hHurwitz
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖ζ t‖ ^ 2 ≤ hQ.spectralCond * ‖ζ 0‖ ^ 2 +
          B_ϕ ^ 2 * (consensusGainZeta W B M hHurwitz) ^ 2 ∧
        ‖ζ t‖ ≤ Real.sqrt hQ.spectralCond * ‖ζ 0‖ +
          B_ϕ * consensusGainZeta W B M hHurwitz ∧
        ∀ i : Fin n, ‖χ i t‖ ≤
          ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ * Real.sqrt hQ.spectralCond * ‖ζ 0‖ +
            ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ * B_ϕ *
              consensusGainZeta W B M hHurwitz + ‖M‖ * ‖ϕ i t‖ := by
  intro ζ hQ t ht
  by_cases hne : Nonempty (Fin (n - 1) × Fin p)
  · let Q := hurwitzLyapunovMatrix hHurwitz
    let V := fun τ ↦ ⟪ζ τ, Q.toEuclideanLin (ζ τ)⟫
    obtain ⟨V', hV_bnd, hVd, hV_le⟩ := zeta_lyapunov_dissipation hA hT hHurwitz hχ hσ
    have hmin : 0 < hQ.isHermitian.isSymm.minEigenvalue := hQ.isSymm_minEigenvalue_pos
    have hmax : 0 < hQ.isHermitian.isSymm.maxEigenvalue := hQ.maxEigenvalue_pos
    have hcond_nn : 0 ≤ hQ.spectralCond := (lt_of_lt_of_le zero_lt_one hQ.one_le_spectralCond).le
    have hV_comp : V t ≤ V 0 + hQ.isHermitian.isSymm.maxEigenvalue *
        (‖Q * (W ⊗ₖ (B * M))‖ ^ 2 * B_ϕ ^ 2) := by
      have hV0 : 0 ≤ V 0 := (mul_nonneg hmin.le (sq_nonneg _)).trans (hV_bnd 0 le_rfl).1
      have hle_Ico : ∀ τ ∈ Ico (0 : ℝ) T, V' τ ≤ -(1 / hQ.isHermitian.isSymm.maxEigenvalue) * V τ +
          ‖Q * (W ⊗ₖ (B * M))‖ ^ 2 * B_ϕ ^ 2 := fun τ hτ ↦ by
        refine (hV_le τ hτ.1).trans ?_
        change -(1 / hQ.isHermitian.isSymm.maxEigenvalue) * V τ +
            ‖Q * (W ⊗ₖ (B * M))‖ ^ 2 * ‖stackVec (Fin n) p (fun i ↦ ϕ i τ)‖ ^ 2 ≤ _
        gcongr; exact hϕ_bdd τ ⟨hτ.1, hτ.2.le⟩
      have hres := le_add_div_of_hasDerivWithinAt_le_Icc_zero hT_nonneg (one_div_pos.mpr hmax)
        (by positivity) hV0 (fun τ hτ ↦ (hVd τ hτ.1).continuousWithinAt.mono Icc_subset_Ici_self)
        (fun τ hτ ↦ hVd τ hτ.1) hle_Ico ht
      exact hres.trans_eq (by rw [div_eq_mul_inv, one_div, inv_inv, mul_comm])
    have hζ_sq : ‖ζ t‖ ^ 2 ≤ hQ.spectralCond * ‖ζ 0‖ ^ 2 +
        B_ϕ ^ 2 * (consensusGainZeta W B M hHurwitz) ^ 2 := by
      have h1 : hQ.isHermitian.isSymm.minEigenvalue * ‖ζ t‖ ^ 2 ≤
          hQ.isHermitian.isSymm.maxEigenvalue * ‖ζ 0‖ ^ 2 +
          hQ.isHermitian.isSymm.maxEigenvalue * (‖Q * (W ⊗ₖ (B * M))‖ ^ 2 * B_ϕ ^ 2) :=
        (hV_bnd t ht.1).1.trans (hV_comp.trans (add_le_add_left (hV_bnd 0 le_rfl).2 _))
      refine ((le_div_iff₀' hmin).mpr h1).trans_eq ?_
      rw [consensusGainZeta_def, mul_pow, Real.sq_sqrt hcond_nn, Matrix.PosDef.spectralCond_def]
      dsimp only [Q]; field_simp [hmin.ne']
    have hζ_norm : ‖ζ t‖ ≤ Real.sqrt hQ.spectralCond * ‖ζ 0‖ +
        B_ϕ * consensusGainZeta W B M hHurwitz := by
      refine le_of_sq_le_sq (hζ_sq.trans ?_) (add_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (mul_nonneg hB_nonneg (consensusGainZeta_nonneg W B M hHurwitz)))
      have ha : (Real.sqrt hQ.spectralCond * ‖ζ 0‖) ^ 2 = hQ.spectralCond * ‖ζ 0‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hcond_nn]
      nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg hQ.spectralCond) (norm_nonneg (ζ 0)))
        (mul_nonneg hB_nonneg (consensusGainZeta_nonneg W B M hHurwitz))]
    refine ⟨hζ_sq, hζ_norm, fun i ↦ ?_⟩
    have hχi := norm_chi_apply_le hA hT M (fun k ↦ σ k t) (fun k ↦ ϕ k t) (χ i t) i (hχ i t ht.1)
    have hcoef : 0 ≤ ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ := by positivity
    calc ‖χ i t‖ ≤ ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ * ‖ζ t‖ + ‖M‖ * ‖ϕ i t‖ := hχi
      _ ≤ ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ *
            (Real.sqrt hQ.spectralCond * ‖ζ 0‖ + B_ϕ * consensusGainZeta W B M hHurwitz) +
          ‖M‖ * ‖ϕ i t‖ := by gcongr
      _ = ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ * Real.sqrt hQ.spectralCond * ‖ζ 0‖ +
            ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ * B_ϕ * consensusGainZeta W B M hHurwitz +
            ‖M‖ * ‖ϕ i t‖ := by ring
  · have : IsEmpty (Fin (n - 1) × Fin p) := not_nonempty_iff.mp hne
    have hζ0 : ∀ s, ζ s = 0 := fun s ↦ Subsingleton.elim _ _
    have hgz := consensusGainZeta_nonneg W B M hHurwitz
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · simp only [hζ0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add]; positivity
    · simp only [hζ0, norm_zero, mul_zero, zero_add]; positivity
    · have hχi := norm_chi_apply_le hA hT M (fun k ↦ σ k t) (fun k ↦ ϕ k t) (χ i t) i (hχ i t ht.1)
      have hζt : ‖ζ t‖ = 0 := by rw [hζ0 t, norm_zero]
      rw [hζt, mul_zero, zero_add] at hχi
      have hnn : 0 ≤ ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ * Real.sqrt hQ.spectralCond *
          ‖ζ 0‖ + ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ * B_ϕ *
          consensusGainZeta W B M hHurwitz := by positivity
      linarith

/-! ### 4. Perturbed Consensus Gain and Riccati Synthesis -/

/-- General perturbed-consensus `limsup` gain and asymptotic synchronization under any $H$-matrix
decomposition $(r, W, U)$ of a directed network adjacency matrix $A$. -/
theorem perturbed_consensus_limsup_le {n p m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) {r : Fin n → ℝ} {W : Matrix (Fin (n - 1)) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin (n - 1)) ℝ} (hT : IsLaplacianHDecomposition A r W U)
    {S : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin m) ℝ}
    {M : Matrix (Fin m) (Fin p) ℝ}
    (hHurwitz : (consensusMatrix S B M (W * A.outLaplacian * U)).IsHurwitzStable)
    {σ ϕ : Fin n → ℝ → EuclideanSpace ℝ (Fin p)} {χ : Fin n → ℝ → EuclideanSpace ℝ (Fin m)}
    (hχ : ∀ i : Fin n, ∀ t ∈ Ici (0 : ℝ),
      χ i t = idealControl M A (fun k ↦ σ k t) i + M.toEuclideanLin (ϕ i t))
    (hσ : ∀ i : Fin n, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (σ i) (S.toEuclideanLin (σ i t) + B.toEuclideanLin (χ i t)) (Ici 0) t)
    (hϕ_bdd : ∃ B_ϕ ≥ 0, ∀ t ∈ Ici (0 : ℝ), ‖stackVec (Fin n) p (fun i ↦ ϕ i t)‖ ≤ B_ϕ) :
    let σ_vec := fun t ↦ stackVec (Fin n) p (fun i ↦ σ i t)
    let ϕ_vec := fun t ↦ stackVec (Fin n) p (fun i ↦ ϕ i t)
    let χ_vec := fun t ↦ stackVec (Fin n) m (fun i ↦ χ i t)
    let ζ := fun t ↦ (W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (σ_vec t)
    Filter.limsup (fun t ↦ ‖ζ t‖) Filter.atTop ≤
        consensusGainZeta W B M hHurwitz * Filter.limsup (fun t ↦ ‖ϕ_vec t‖) Filter.atTop ∧
      Filter.limsup (fun t ↦ ‖χ_vec t‖) Filter.atTop ≤
        consensusGainChi A W U B M hHurwitz * Filter.limsup (fun t ↦ ‖ϕ_vec t‖) Filter.atTop ∧
      (Tendsto (fun t ↦ ‖ϕ_vec t‖) Filter.atTop (𝓝 0) →
        Tendsto (fun t ↦ ‖ζ t‖) Filter.atTop (𝓝 0) ∧ AchievesStateSync σ) := by
  intro σ_vec ϕ_vec χ_vec ζ
  have hχ_le (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      ‖χ_vec t‖ ≤ (‖A.outLaplacian * U‖ * ‖M‖) * ‖ζ t‖ + ‖M‖ * ‖ϕ_vec t‖ := by
    have hcomp := stackVec_chi_eq hA fun i ↦ hχ i t ht
    rw [toEuclideanLin_outLaplacian_kronecker_eq hT M (fun i ↦ σ i t)] at hcomp
    calc ‖χ_vec t‖
        = ‖-((A.outLaplacian * U) ⊗ₖ M).toEuclideanLin (ζ t) +
            ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M).toEuclideanLin (ϕ_vec t)‖ := congrArg norm hcomp
      _ ≤ ‖((A.outLaplacian * U) ⊗ₖ M).toEuclideanLin (ζ t)‖ +
            ‖((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M).toEuclideanLin (ϕ_vec t)‖ := by
          simpa only [norm_neg] using norm_add_le
            (-((A.outLaplacian * U) ⊗ₖ M).toEuclideanLin (ζ t)) _
      _ ≤ ‖(A.outLaplacian * U) ⊗ₖ M‖ * ‖ζ t‖ +
            ‖(1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M‖ * ‖ϕ_vec t‖ :=
          add_le_add (norm_toEuclideanLin_le _ _) (norm_toEuclideanLin_le _ _)
      _ ≤ (‖A.outLaplacian * U‖ * ‖M‖) * ‖ζ t‖ + ‖M‖ * ‖ϕ_vec t‖ := add_le_add
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_kronecker _ _).le (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (l2_opNorm_one_kronecker_le M) (norm_nonneg _))
  obtain ⟨B_ϕ, hBϕ0, hBϕ⟩ := hϕ_bdd
  have hub : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ‖ϕ_vec t‖) :=
    isBoundedUnder_of_eventually_le ((eventually_ge_atTop (0 : ℝ)).mono hBϕ)
  have hζ_main : ∃ B_ζ : ℝ, (∀ᶠ t in atTop, ‖ζ t‖ ≤ B_ζ) ∧
      Filter.limsup (fun t ↦ ‖ζ t‖) atTop ≤
        consensusGainZeta W B M hHurwitz * Filter.limsup (fun t ↦ ‖ϕ_vec t‖) atTop := by
    by_cases hne : Nonempty (Fin (n - 1) × Fin p)
    · let Q := hurwitzLyapunovMatrix hHurwitz
      let hQ := hurwitzLyapunovMatrix_posDef hHurwitz
      obtain ⟨V', hV_bnd, hVd, hV_le⟩ := zeta_lyapunov_dissipation hA hT hHurwitz hχ hσ
      obtain ⟨⟨B_ζ, hBζ⟩, -, -, -, hsup_raw⟩ := iss_limsup_norm_le hQ.isSymm_minEigenvalue_pos
        (one_div_pos.mpr hQ.maxEigenvalue_pos) (sq_nonneg ‖Q * (W ⊗ₖ (B * M))‖)
        (fun t ht ↦ (hV_bnd t ht).1) hVd hV_le ⟨B_ϕ, hBϕ0, hBϕ⟩
      have hcond_nn : 0 ≤ hQ.spectralCond := (lt_of_lt_of_le zero_lt_one hQ.one_le_spectralCond).le
      have hK_eq : Real.sqrt (‖Q * (W ⊗ₖ (B * M))‖ ^ 2 /
          (hQ.isHermitian.isSymm.minEigenvalue * (1 / hQ.isHermitian.isSymm.maxEigenvalue))) =
          consensusGainZeta W B M hHurwitz := by
        rw [show ‖Q * (W ⊗ₖ (B * M))‖ ^ 2 / (hQ.isHermitian.isSymm.minEigenvalue *
              (1 / hQ.isHermitian.isSymm.maxEigenvalue)) =
            hQ.spectralCond * ‖Q * (W ⊗ₖ (B * M))‖ ^ 2 by
          rw [Matrix.PosDef.spectralCond_def]
          field_simp [hQ.isSymm_minEigenvalue_pos.ne', hQ.maxEigenvalue_pos.ne'],
          Real.sqrt_mul hcond_nn, Real.sqrt_sq (norm_nonneg _), consensusGainZeta_def]
      exact ⟨B_ζ, eventually_map.mp hBζ, by rwa [← hK_eq]⟩
    · have : IsEmpty (Fin (n - 1) × Fin p) := not_nonempty_iff.mp hne
      have hζ0 : ∀ t, ‖ζ t‖ = 0 := fun t ↦ by rw [Subsingleton.elim (ζ t) 0, norm_zero]
      have hsup0 : Filter.limsup (fun t ↦ ‖ζ t‖) atTop = 0 := by
        simp_rw [hζ0]; exact Filter.limsup_const (0 : ℝ)
      have hLϕ0 := limsup_nonneg_of_eventually_nonneg
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hub
      exact ⟨0, Filter.Eventually.of_forall fun t ↦ (hζ0 t).le,
        hsup0.le.trans (mul_nonneg (consensusGainZeta_nonneg W B M hHurwitz) hLϕ0)⟩
  obtain ⟨B_ζ, hBζ, hsup_ζ⟩ := hζ_main
  have hzb' : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ‖ζ t‖) := isBoundedUnder_of_eventually_le hBζ
  let c₁ := ‖A.outLaplacian * U‖ * ‖M‖; let c₂ := ‖M‖
  have hfb : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ c₁ * ‖ζ t‖) :=
    isBoundedUnder_of_eventually_le (a := c₁ * B_ζ)
      (hBζ.mono fun _ ht ↦ mul_le_mul_of_nonneg_left ht (by positivity))
  have hgb : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ c₂ * ‖ϕ_vec t‖) :=
    isBoundedUnder_of_eventually_le (a := c₂ * B_ϕ)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        mul_le_mul_of_nonneg_left (hBϕ t ht) (norm_nonneg _))
  have hsum_bdd : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ c₁ * ‖ζ t‖ + c₂ * ‖ϕ_vec t‖) :=
    isBoundedUnder_of_eventually_le (a := c₁ * B_ζ + c₂ * B_ϕ)
      ((hBζ.and (eventually_ge_atTop (0 : ℝ))).mono fun _ h ↦
        add_le_add (mul_le_mul_of_nonneg_left h.1 (by positivity))
          (mul_le_mul_of_nonneg_left (hBϕ _ h.2) (norm_nonneg _)))
  have hsup_χ : Filter.limsup (fun t ↦ ‖χ_vec t‖) atTop ≤
      consensusGainChi A W U B M hHurwitz * Filter.limsup (fun t ↦ ‖ϕ_vec t‖) atTop := by
    calc Filter.limsup (fun t ↦ ‖χ_vec t‖) atTop
        ≤ Filter.limsup (fun t ↦ c₁ * ‖ζ t‖ + c₂ * ‖ϕ_vec t‖) atTop :=
          limsup_mono_of_eventually_le (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            hsum_bdd ((eventually_ge_atTop (0 : ℝ)).mono hχ_le)
      _ ≤ Filter.limsup (fun t ↦ c₁ * ‖ζ t‖) atTop +
            Filter.limsup (fun t ↦ c₂ * ‖ϕ_vec t‖) atTop :=
          limsup_add_le_of_bdd (Filter.Eventually.of_forall fun _ ↦ by positivity) hfb
            (Filter.Eventually.of_forall fun _ ↦ by positivity) hgb
      _ = c₁ * Filter.limsup (fun t ↦ ‖ζ t‖) atTop +
            c₂ * Filter.limsup (fun t ↦ ‖ϕ_vec t‖) atTop := by
          rw [limsup_const_mul_nonneg (by positivity)
              (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hzb',
            limsup_const_mul_nonneg (norm_nonneg _)
              (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hub]
      _ ≤ c₁ * (consensusGainZeta W B M hHurwitz * Filter.limsup (fun t ↦ ‖ϕ_vec t‖) atTop) +
            c₂ * Filter.limsup (fun t ↦ ‖ϕ_vec t‖) atTop := by gcongr
      _ = consensusGainChi A W U B M hHurwitz * Filter.limsup (fun t ↦ ‖ϕ_vec t‖) atTop := by
          rw [consensusGainChi_def]; dsimp [c₁, c₂]; ring
  refine ⟨hsup_ζ, hsup_χ, fun hϕ0 ↦ ?_⟩
  have hζ0 : Tendsto (fun t ↦ ‖ζ t‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_nonneg_of_limsup_le_zero
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hzb' ?_
    rwa [hϕ0.limsup_eq, mul_zero] at hsup_ζ
  refine ⟨hζ0, achievesStateSync_iff.mpr fun i j ↦ squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ hT.norm_sub_le_two_mul_kronecker (fun k ↦ σ k t) i j) ?_⟩
  simpa using hζ0.const_mul (2 * ‖U ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)‖)

/-- Perturbed consensus `limsup` gain with the explicit constant `consensusGainChi` using the
canonical $H$-matrix decomposition of `A`. -/
theorem perturbed_consensus_gain {n p m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) (htree : HasDirectedSpanningTree A)
    {S : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin m) ℝ}
    {M : Matrix (Fin m) (Fin p) ℝ}
    (hHurwitz : (consensusMatrix S B M (laplacianH hA htree)).IsHurwitzStable)
    {σ ϕ : Fin n → ℝ → EuclideanSpace ℝ (Fin p)} {χ : Fin n → ℝ → EuclideanSpace ℝ (Fin m)}
    (hχ : ∀ i : Fin n, ∀ t ∈ Ici (0 : ℝ),
      χ i t = idealControl M A (fun k ↦ σ k t) i + M.toEuclideanLin (ϕ i t))
    (hσ : ∀ i : Fin n, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (σ i) (S.toEuclideanLin (σ i t) + B.toEuclideanLin (χ i t)) (Ici 0) t)
    (hϕ_bdd : ∃ B_ϕ ≥ 0, ∀ t ∈ Ici (0 : ℝ), ‖stackVec (Fin n) p (fun i ↦ ϕ i t)‖ ≤ B_ϕ) :
    Filter.limsup (fun t ↦ ‖stackVec (Fin n) m (fun i ↦ χ i t)‖) Filter.atTop ≤
      consensusGainChi A (laplacianW hA htree) (laplacianU hA htree) B M hHurwitz *
        Filter.limsup (fun t ↦ ‖stackVec (Fin n) p (fun i ↦ ϕ i t)‖) Filter.atTop := by
  have hspec := laplacianHDecomposition_spec hA htree
  have hHurwitz' : (consensusMatrix S B M
      (laplacianW hA htree * A.outLaplacian * laplacianU hA htree)).IsHurwitzStable := by
    simpa [laplacianH_def] using hHurwitz
  exact ((perturbed_consensus_limsup_le hA hspec.1 hHurwitz' hχ hσ hϕ_bdd).2.1).trans_eq (by
    simp only [consensusGainChi_def, consensusGainZeta_def, laplacianH_def])

/-- Existential perturbed-consensus `limsup` gain: under spanning-tree connectivity, if
$A_\zeta = I_{n-1} \otimes S - H \otimes BM$ is Hurwitz stable, there exists $\gamma_\chi \ge 0$
such that $\limsup_{t\to\infty}\|\chi(t)\| \le \gamma_\chi \limsup_{t\to\infty}\|\phi(t)\|$ for
every bounded perturbation $\phi(t)$. -/
theorem exists_perturbed_consensus_gain {n p m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) (htree : HasDirectedSpanningTree A)
    {S : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin m) ℝ}
    {M : Matrix (Fin m) (Fin p) ℝ}
    (hHurwitz : (consensusMatrix S B M (laplacianH hA htree)).IsHurwitzStable) :
    ∃ γ_χ : ℝ, 0 ≤ γ_χ ∧
      ∀ (σ ϕ : Fin n → ℝ → EuclideanSpace ℝ (Fin p))
        (χ : Fin n → ℝ → EuclideanSpace ℝ (Fin m)),
        (∀ i : Fin n, ∀ t ∈ Ici (0 : ℝ),
          χ i t = idealControl M A (fun k ↦ σ k t) i + M.toEuclideanLin (ϕ i t)) →
        (∀ i : Fin n, ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt (σ i) (S.toEuclideanLin (σ i t) + B.toEuclideanLin (χ i t))
            (Ici 0) t) →
        (∃ B_ϕ ≥ 0, ∀ t ∈ Ici (0 : ℝ), ‖stackVec (Fin n) p (fun i ↦ ϕ i t)‖ ≤ B_ϕ) →
        Filter.limsup (fun t ↦ ‖stackVec (Fin n) m (fun i ↦ χ i t)‖) Filter.atTop ≤
          γ_χ * Filter.limsup (fun t ↦ ‖stackVec (Fin n) p (fun i ↦ ϕ i t)‖) Filter.atTop :=
  ⟨consensusGainChi A (laplacianW hA htree) (laplacianU hA htree) B M hHurwitz,
    consensusGainChi_nonneg _ _ _ _ _ _,
    fun _ _ _ hχ hσ hϕ_bdd ↦ perturbed_consensus_gain hA htree hHurwitz hχ hσ hϕ_bdd⟩

/-- Positive lower bound $\lambda^* > 0$ on $\mathrm{Re}(z)$ for all eigenvalues $z$ of the
canonical reduced $H$-matrix `laplacianH hA htree`. -/
theorem exists_pos_eigenvalue_lower_bound_laplacianH {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) (htree : HasDirectedSpanningTree A) :
    ∃ lam_star : ℝ, 0 < lam_star ∧
      ∀ z : ℂ, Polynomial.aeval z (laplacianH hA htree).charpoly = 0 → lam_star ≤ z.re :=
  exists_pos_le_re_of_neg_isHurwitzStable (laplacianHDecomposition_spec hA htree).2.2

/-- Algebraic Riccati consensus gain synthesis: if $G \succ 0$ solves
$S^\top G + G S - \lambda^* G B B^\top G + \varepsilon I = 0$ with $\varepsilon > 0$ and
$\lambda^* \le \mathrm{Re}(z)$ for every eigenvalue $z$ of $H = \mathrm{laplacianH}$, then
$M = \frac{1}{2} B^\top G$ renders $A_\zeta = I_{n-1} \otimes S - H \otimes BM$ Hurwitz stable.
-/
theorem isHurwitzStable_consensusMatrix_of_riccati {n p m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) (htree : HasDirectedSpanningTree A)
    {S : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin m) ℝ}
    {G : Matrix (Fin p) (Fin p) ℝ} {M : Matrix (Fin m) (Fin p) ℝ} {lam_star ε : ℝ}
    (hH_re : ∀ z : ℂ, Polynomial.aeval z (laplacianH hA htree).charpoly = 0 → lam_star ≤ z.re)
    (hG : G.PosDef) (hε : 0 < ε)
    (hricc : Sᵀ * G + G * S - lam_star • (G * B * Bᵀ * G) + ε • 1 = 0)
    (hM : M = (1 / 2 : ℝ) • (Bᵀ * G)) :
    (consensusMatrix S B M (laplacianH hA htree)).IsHurwitzStable := by
  rw [consensusMatrix_def]
  exact isHurwitzStable_kronecker_of_riccati hH_re hG hε hricc hM

end Papers.arxiv_2108_06719
