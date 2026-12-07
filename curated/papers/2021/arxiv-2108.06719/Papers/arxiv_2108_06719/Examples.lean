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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2108_06719.Synchronization

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Numerical Examples: Planar Frequency-Modulated Oscillators and Hindmarsh–Rose Neurons

Formalizes Section VI (``, lines 1539–1713) and Remark 5.2 (lines
1225–1233) of Zhiyong Chen, *Synchronization of Frequency Modulated Multi-Agent Systems*,
`arXiv:2108.06719v1`, under standard Lean axioms.

## Main declarations

* `exampleAdjacency`, `exampleAdjacency_isNetworkAdjacency`,
  `exampleAdjacency_hasDirectedSpanningTree`, `exampleAdjacency_laplacianH_eigenvalues`:
  six-agent directed network adjacency matrix from Fig. `\ref{fig.topo}` (`topo.jpg`),
  spanning-tree connectivity, and exact reduced $H$-matrix eigenvalue spectrum
  $\{2, 3, \frac{3 \pm i\sqrt{3}}{2}\}$.
* `example1S`, `example1B`, `example1E`, `example1OmegaC`, `example1F`, `example1Fo`, `example1M`,
  `example1Ko`, `example1F_contDiff`, `example1F_ne_zero`,
  `example1_observerError_isHurwitzStable`, `example1_consensusMatrix_isHurwitzStable`,
  `example1_joint_synchronization_theorem`: Section VI Example 1 planar frequency-modulated
  sinusoidal oscillators, Hurwitz stability of observer error and $A_\zeta$, and joint
  intended-domain satisfaction of all Theorem 5.1 (``) hypotheses.
* `example1SyncSigma`, `example1SyncPhase`, `example1SyncX`,
  `remark_5_2_freq_sync_without_phase_sync`: Remark 5.2 non-degenerate closed-loop trajectory
  achieving state and frequency synchronization with time-varying frequency while maintaining
  $\|x_1(t) - x_2(t)\| = 2 \not\to 0$.
* `example2S`, `example2B`, `example2E`, `example2OmegaC`, `example2F`, `example2Fo`,
  `example2F_contDiff`, `example2F_norm_ge_two`, `example2F_ne_zero`,
  `example2_consensusMatrix_isHurwitzStable`, `example2_joint_synchronization_theorem`: Section VI
  Example 2 Hindmarsh–Rose neuronal oscillators and joint intended-domain satisfaction of all
  Theorem 5.1 (``) hypotheses.

## Source correspondence

* `FMMAS.tex` and `topo.jpg`:
  - Remark 5.2 (lines 1225–1233): `example1SyncSigma`, `example1SyncPhase`, `example1SyncX`,
    `remark_5_2_freq_sync_without_phase_sync`.
  - Section VI (``, Fig. `\ref{fig.topo}` / `topo.jpg`, lines 1539–1602,
    Example 1): `exampleAdjacency`, `example1S`–`example1Ko`,
    `example1_observerError_isHurwitzStable`, `example1_consensusMatrix_isHurwitzStable`,
    `example1_joint_synchronization_theorem`.
  - Section VI (``, lines 1667–1713, Example 2): `example2S`–`example2Fo`,
    `example2F_contDiff`, `example2F_norm_ge_two`, `example2F_ne_zero`,
    `example2_consensusMatrix_isHurwitzStable`, `example2_joint_synchronization_theorem`.

## Formalization notes

* As noted in `ObserverDesign.lean` and `README.md` (`## Formalization Notes`), the explicit
  observer parameters $K_o = [1.80, 1.76]^\top$ in Example 1 make $S - K_o E$ Hurwitz stable,
  while joint small-gain observer synthesis in `example1_joint_synchronization_theorem` uses
  `exists_observer_lyapunov_planar_scaled` to tune $\|P B\|\sqrt{\varpi(P)} < \gamma_o$.
-/

public section

namespace Papers.arxiv_2108_06719

open Filter Matrix Set Topology
open scoped Kronecker Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Six-Agent Directed Network Topology (`topo.jpg`) and Reduced Spectrum -/

/-- Six-agent directed communication adjacency matrix from Fig. `\ref{fig.topo}` (`topo.jpg`),
with directed information-flow edges `6 → 1`, `2 → 1`, `2 → 6`, `1 → 3`, `3 → 2`, `4 → 2`,
`3 → 4`, `3 → 5`, `4 → 5`, and `5 → 4` in 1-based indexing (`a_{ij} = 1` when agent `i`
receives $x_j$ from neighbor $j \in \mathcal{N}_i$, represented on `Fin 6`). -/
def exampleAdjacency : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![0, 1, 0, 0, 0, 1],
              ![0, 0, 1, 1, 0, 0],
              ![1, 0, 0, 0, 0, 0],
              ![0, 0, 1, 0, 1, 0],
              ![0, 0, 1, 1, 0, 0],
              ![0, 1, 0, 0, 0, 0]]

theorem exampleAdjacency_def :
    exampleAdjacency =
      Matrix.of ![![0, 1, 0, 0, 0, 1],
                  ![0, 0, 1, 1, 0, 0],
                  ![1, 0, 0, 0, 0, 0],
                  ![0, 0, 1, 0, 1, 0],
                  ![0, 0, 1, 1, 0, 0],
                  ![0, 1, 0, 0, 0, 0]] := by rfl

/-- `exampleAdjacency` is a loopless nonnegative weighted adjacency matrix. -/
theorem exampleAdjacency_isNetworkAdjacency : IsNetworkAdjacency exampleAdjacency := by
  rw [isNetworkAdjacency_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩ <;>
    fin_cases i <;> (try fin_cases j) <;> norm_num [exampleAdjacency_def]

/-- `exampleAdjacency` admits a directed spanning in-tree rooted at agent `2` (agent 3 in
1-based indexing: `0 → 1`, `1 → 2`, `3 → 2`, `4 → 2`, `5 → 1`). -/
theorem exampleAdjacency_hasDirectedSpanningTree : HasDirectedSpanningTree exampleAdjacency := by
  rw [hasDirectedSpanningTree_iff]
  let parent : Fin 6 → Fin 6 := ![1, 2, 2, 2, 2, 1]
  let rank : Fin 6 → ℕ := ![2, 1, 0, 1, 1, 2]
  let T : Digraph (Fin 6) := ⟨fun u v ↦ u ≠ 2 ∧ parent u = v⟩
  refine ⟨T, fun u v huv ↦ ?_, Digraph.isInTree_of_parentMap T 2 parent rank
    (fun _ _ ↦ Iff.rfl) fun u hu ↦ ?_⟩
  · rcases huv with ⟨hu, rfl⟩
    rw [Matrix.supportDigraph_adj]
    fin_cases u <;> simp_all [parent, exampleAdjacency_def]
  · fin_cases u <;> simp_all [rank, parent]

private lemma outLaplacian_exampleAdjacency_mulVec (v : Fin 6 → ℂ) :
    ((exampleAdjacency.outLaplacian.map (algebraMap ℝ ℂ)) *ᵥ v) 0 = 2 * v 0 - v 1 - v 5 ∧
    ((exampleAdjacency.outLaplacian.map (algebraMap ℝ ℂ)) *ᵥ v) 1 = 2 * v 1 - v 2 - v 3 ∧
    ((exampleAdjacency.outLaplacian.map (algebraMap ℝ ℂ)) *ᵥ v) 2 = v 2 - v 0 ∧
    ((exampleAdjacency.outLaplacian.map (algebraMap ℝ ℂ)) *ᵥ v) 3 = 2 * v 3 - v 2 - v 4 ∧
    ((exampleAdjacency.outLaplacian.map (algebraMap ℝ ℂ)) *ᵥ v) 4 = 2 * v 4 - v 2 - v 3 ∧
    ((exampleAdjacency.outLaplacian.map (algebraMap ℝ ℂ)) *ᵥ v) 5 = v 5 - v 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.map_apply,
    Matrix.outLaplacian_apply, Matrix.outWeight_def, exampleAdjacency_def]
  norm_num
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Every complex eigenvalue of the canonical reduced $H$-matrix associated with
`exampleAdjacency` satisfies $z = 2$, $z = 3$, or $z^2 - 3z + 3 = 0$. -/
theorem exampleAdjacency_laplacianH_eigenvalues :
    ∀ z : ℂ, Polynomial.aeval z (laplacianH exampleAdjacency_isNetworkAdjacency
      exampleAdjacency_hasDirectedSpanningTree).charpoly = 0 →
      z = 2 ∨ z = 3 ∨ z ^ 2 - 3 * z + 3 = 0 := by
  intro z hz
  let hA := exampleAdjacency_isNetworkAdjacency
  let htree := exampleAdjacency_hasDirectedSpanningTree
  let H := laplacianH hA htree
  let W := laplacianW hA htree
  let U := laplacianU hA htree
  let hspec := laplacianHDecomposition_spec hA htree
  obtain ⟨lam, hlam_pos, hlam_le⟩ := exists_pos_le_re_of_neg_isHurwitzStable hspec.2.2
  have hz_re : 0 < z.re := hlam_pos.trans_le (hlam_le z hz)
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_re
  have heval : (H.map (algebraMap ℝ ℂ)).charpoly.eval z = 0 := by
    rwa [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at heval
  obtain ⟨u, hu, hmv⟩ := heval
  have hHu : (H.map (algebraMap ℝ ℂ)) *ᵥ u = z • u := by
    have hsub : (Matrix.scalar (Fin (6 - 1)) z - H.map (algebraMap ℝ ℂ)) *ᵥ u =
        z • u - (H.map (algebraMap ℝ ℂ)) *ᵥ u := by
      simp [Matrix.sub_mulVec, Matrix.scalar_apply]
    exact (sub_eq_zero.mp (hsub ▸ hmv)).symm
  let φC := algebraMap ℝ ℂ
  let v : Fin 6 → ℂ := (U.map φC) *ᵥ u
  have hWv : (W.map φC) *ᵥ v = u := by
    have hWU : W * U = 1 := (isLaplacianHDecomposition_iff.mp hspec.1).2.2.2.2.1
    have hmul : (W.map φC) * (U.map φC) = 1 := by
      rw [← Matrix.map_mul, hWU]
      ext k l; simp [Matrix.one_apply]
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hv_ne : v ≠ 0 := fun hv0 ↦ hu (by simpa [hv0] using hWv.symm)
  have hLv : (exampleAdjacency.outLaplacian.map φC) *ᵥ v = z • v := by
    have hLU : exampleAdjacency.outLaplacian * U = U * H := by
      dsimp only [H, U, W]
      rw [laplacianH_def]
      exact hspec.1.outLaplacian_mul_U
    have hmul : (exampleAdjacency.outLaplacian.map φC) * (U.map φC) =
        (U.map φC) * (H.map φC) := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hLU]
    rw [Matrix.mulVec_mulVec, hmul, ← Matrix.mulVec_mulVec, hHu, Matrix.mulVec_smul]
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ := outLaplacian_exampleAdjacency_mulVec v
  have hc (k : Fin 6) : ((exampleAdjacency.outLaplacian.map φC) *ᵥ v) k = z * v k := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hLv k
  by_cases hz3 : z = 3
  · exact Or.inr (Or.inl hz3)
  · have h3z : 3 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz3)
    have hv34 : v 3 = v 4 := by
      have h : (3 - z) * (v 3 - v 4) = 0 := by linear_combination (hc 3) - (hc 4) - hr3 + hr4
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h3z)
    by_cases hz2 : z = 2
    · exact Or.inl hz2
    · have h2z : 2 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz2)
      have hv2 : v 2 = (1 - z) * v 3 := by linear_combination hr3 - (hc 3) + hv34
      have hv0 : v 0 = (1 - z) * v 2 := by linear_combination hr2 - (hc 2)
      have hv1 : v 1 = (1 - z) * v 5 := by linear_combination hr5 - (hc 5)
      have hv13 : v 1 = v 3 := by
        have h : (2 - z) * (v 1 - v 3) = 0 := by linear_combination (hc 1) - hr1 + hv2
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2z)
      have hv05 : v 0 = v 5 := by
        have h : (2 - z) * (v 0 - v 5) = 0 := by linear_combination (hc 0) - hr0 + hv1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2z)
      have hv0_ne : v 0 ≠ 0 := fun h0 ↦ hv_ne (funext fun k ↦ by
        have hv5 : v 5 = 0 := hv05.symm.trans h0
        have hv1_0 : v 1 = 0 := by rw [hv1, hv5, mul_zero]
        have hv3_0 : v 3 = 0 := hv13.symm.trans hv1_0
        have hv4_0 : v 4 = 0 := hv34.symm.trans hv3_0
        have hv2_0 : v 2 = 0 := by rw [hv2, hv3_0, mul_zero]
        fin_cases k <;> assumption)
      have hpoly : z * (z ^ 2 - 3 * z + 3) * v 0 = 0 := by
        linear_combination hv0 + (1 - z) * hv2 - (1 - z) ^ 2 * hv13 +
          (1 - z) ^ 2 * hv1 - (1 - z) ^ 3 * hv05
      exact Or.inr (Or.inr ((mul_eq_zero.mp
        ((mul_eq_zero.mp hpoly).resolve_right hv0_ne)).resolve_left hz_ne))

private lemma isHurwitzStable_planar_complex_mode
    {ς m₁ m₂ : ℝ} (hς : 0 < ς) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm_le : m₂ ≤ m₁)
    {z μ : ℂ} (hz : z ^ 2 - 3 * z + 3 = 0) {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (hmv : ((Matrix.of ![![(0 : ℝ), ς], ![-ς, 0]]).map (algebraMap ℝ ℂ) -
      z • ((Matrix.of ![![(1 : ℝ)], ![1]]) *
        Matrix.of ![![m₁, m₂]]).map (algebraMap ℝ ℂ)) *ᵥ v = μ • v) :
    μ.re < 0 := by
  have hz_ri := hz
  simp only [Complex.ext_iff, sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.zero_re, Complex.zero_im] at hz_ri
  have hzim_ne : z.im ≠ 0 := fun h0 ↦ by
    have hre : z.re * z.re - 3 * z.re + 3 = 0 := by
      have h := hz_ri.1
      rw [h0] at h
      linarith
    nlinarith [sq_nonneg (2 * z.re - 3)]
  have hz_re : z.re = 3 / 2 := by
    have hfac : (2 * z.re - 3) * z.im = 0 := by linarith [hz_ri.2]
    linarith [(mul_eq_zero.mp hfac).resolve_right hzim_ne]
  have hz_im_sq : z.im ^ 2 = 3 / 4 := by
    have h := hz_ri.1
    rw [hz_re] at h
    linarith [show z.im ^ 2 = z.im * z.im by ring]
  have hr0 : (-z * (m₁ : ℂ)) * v 0 + ((ς : ℂ) - z * (m₂ : ℂ)) * v 1 = μ * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] using congrFun hmv 0
  have hr1 : (-(ς : ℂ) - z * (m₁ : ℂ)) * v 0 + (-z * (m₂ : ℂ)) * v 1 = μ * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] using congrFun hmv 1
  have hchar : μ ^ 2 + ((m₁ + m₂ : ℝ) : ℂ) * z * μ +
      ((ς ^ 2 : ℝ) + (ς * (m₁ - m₂) : ℝ) * z) = 0 := by
    have hq0 : (μ ^ 2 + ((m₁ + m₂ : ℝ) : ℂ) * z * μ +
        ((ς ^ 2 : ℝ) + (ς * (m₁ - m₂) : ℝ) * z)) * v 0 = 0 := by
      push_cast
      linear_combination (-z * (m₂ : ℂ) - μ) * hr0 - ((ς : ℂ) - z * (m₂ : ℂ)) * hr1
    have hq1 : (μ ^ 2 + ((m₁ + m₂ : ℝ) : ℂ) * z * μ +
        ((ς ^ 2 : ℝ) + (ς * (m₁ - m₂) : ℝ) * z)) * v 1 = 0 := by
      push_cast
      linear_combination (-z * (m₁ : ℂ) - μ) * hr1 + ((ς : ℂ) + z * (m₁ : ℂ)) * hr0
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      exact (mul_eq_zero.mp hq1).resolve_right hv1
    · exact (mul_eq_zero.mp hq0).resolve_right hv0
  let a : ℝ := (m₁ + m₂) * (3 / 2)
  let b : ℝ := (m₁ + m₂) * z.im
  let c : ℝ := ς ^ 2 + ς * (m₁ - m₂) * (3 / 2)
  let d : ℝ := ς * (m₁ - m₂) * z.im
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hc_pos : 0 < c := by
    have hsub : 0 ≤ m₁ - m₂ := sub_nonneg.mpr hm_le
    dsimp [c]; positivity
  have hbd_nn : 0 ≤ b * d := by
    have hsub : 0 ≤ m₁ - m₂ := sub_nonneg.mpr hm_le
    have hprod : b * d = (m₁ + m₂) * ς * (m₁ - m₂) * z.im ^ 2 := by dsimp [b, d]; ring
    rw [hprod]; positivity
  have ha2c_gt_d2 : d ^ 2 < a ^ 2 * c := by
    have hsub : 0 ≤ m₁ - m₂ := sub_nonneg.mpr hm_le
    have hsq_id : (m₁ + m₂) ^ 2 - (m₁ - m₂) ^ 2 = 4 * m₁ * m₂ := by ring
    have hdiff_sq : 0 < (3 / 4 : ℝ) * ς ^ 2 * ((m₁ + m₂) ^ 2 - (m₁ - m₂) ^ 2) := by
      rw [hsq_id]; positivity
    have h1 : d ^ 2 = (3 / 4 : ℝ) * ς ^ 2 * (m₁ - m₂) ^ 2 := by
      dsimp [d]; calc (ς * (m₁ - m₂) * z.im) ^ 2 = ς ^ 2 * (m₁ - m₂) ^ 2 * z.im ^ 2 := by ring
        _ = (3 / 4 : ℝ) * ς ^ 2 * (m₁ - m₂) ^ 2 := by rw [hz_im_sq]; ring
    have h2 : a ^ 2 * c = (3 / 4 : ℝ) * ς ^ 2 * (m₁ + m₂) ^ 2 +
        (3 / 2 : ℝ) * ς ^ 2 * (m₁ + m₂) ^ 2 +
        (27 / 8 : ℝ) * (m₁ + m₂) ^ 2 * ς * (m₁ - m₂) := by
      dsimp [a, c]; ring
    have h3 : 0 ≤ (3 / 2 : ℝ) * ς ^ 2 * (m₁ + m₂) ^ 2 +
        (27 / 8 : ℝ) * (m₁ + m₂) ^ 2 * ς * (m₁ - m₂) := by positivity
    linarith
  have hre_raw := congrArg Complex.re hchar
  have him_raw := congrArg Complex.im hchar
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.zero_im,
    hz_re, zero_mul, sub_zero, add_zero, zero_add] at hre_raw him_raw
  have hre : μ.re ^ 2 - μ.im ^ 2 + a * μ.re - b * μ.im + c = 0 := by
    dsimp [a, b, c]; linarith
  have him : (2 * μ.re + a) * μ.im = -(b * μ.re + d) := by
    dsimp [a, b, d]; linarith
  by_contra! hnonneg
  have h2a_pos : 0 < 2 * μ.re + a := by linarith
  have him_sq : (2 * μ.re + a) ^ 2 * μ.im ^ 2 = (b * μ.re + d) ^ 2 := by
    calc (2 * μ.re + a) ^ 2 * μ.im ^ 2 = ((2 * μ.re + a) * μ.im) ^ 2 := by ring
      _ = (-(b * μ.re + d)) ^ 2 := by rw [him]
      _ = (b * μ.re + d) ^ 2 := by ring
  have him_lin : b * (2 * μ.re + a) ^ 2 * μ.im = -b * (2 * μ.re + a) * (b * μ.re + d) := by
    calc b * (2 * μ.re + a) ^ 2 * μ.im = b * (2 * μ.re + a) * ((2 * μ.re + a) * μ.im) := by ring
      _ = b * (2 * μ.re + a) * (-(b * μ.re + d)) := by rw [him]
      _ = -b * (2 * μ.re + a) * (b * μ.re + d) := by ring
  have hpoly_zero :
      (2 * μ.re + a) ^ 2 * (μ.re ^ 2 + a * μ.re) + b ^ 2 * μ.re * (μ.re + a) +
        4 * c * μ.re ^ 2 + (4 * a * c) * μ.re +
        (a ^ 2 * c + a * b * d - d ^ 2) = 0 := by
    have hmul : (2 * μ.re + a) ^ 2 * (μ.re ^ 2 - μ.im ^ 2 + a * μ.re - b * μ.im + c) = 0 := by
      rw [hre, mul_zero]
    linear_combination hmul + him_sq + him_lin
  have ht1 : 0 ≤ (2 * μ.re + a) ^ 2 * (μ.re ^ 2 + a * μ.re) := by positivity
  have ht2 : 0 ≤ b ^ 2 * μ.re * (μ.re + a) := by positivity
  have ht3 : 0 ≤ 4 * c * μ.re ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hc_pos.le) (sq_nonneg _)
  have ht4 : 0 ≤ (4 * a * c) * μ.re := by positivity
  have habd : 0 ≤ a * (b * d) := mul_nonneg ha_pos.le hbd_nn
  have ht5 : 0 < a ^ 2 * c + a * b * d - d ^ 2 := by linarith
  linarith

private lemma isHurwitzStable_consensus_of_planar
    {ς m₁ m₂ : ℝ} (hς : 0 < ς) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm_le : m₂ ≤ m₁)
    (h2 : ((Matrix.of ![![(0 : ℝ), ς], ![-ς, 0]]) -
      (2 : ℝ) • ((Matrix.of ![![(1 : ℝ)], ![1]]) *
        Matrix.of ![![m₁, m₂]])).IsHurwitzStable)
    (h3 : ((Matrix.of ![![(0 : ℝ), ς], ![-ς, 0]]) -
      (3 : ℝ) • ((Matrix.of ![![(1 : ℝ)], ![1]]) *
        Matrix.of ![![m₁, m₂]])).IsHurwitzStable) :
    (consensusMatrix (Matrix.of ![![(0 : ℝ), ς], ![-ς, 0]])
      (Matrix.of ![![(1 : ℝ)], ![1]]) (Matrix.of ![![m₁, m₂]])
      (laplacianH exampleAdjacency_isNetworkAdjacency
        exampleAdjacency_hasDirectedSpanningTree)).IsHurwitzStable := by
  let S := Matrix.of ![![(0 : ℝ), ς], ![-ς, 0]]
  let B := Matrix.of ![![(1 : ℝ)], ![1]]
  let M := Matrix.of ![![m₁, m₂]]
  rw [consensusMatrix_def]
  refine isHurwitzStable_kronecker_sub_of_eigenvalues S _ (B * M) fun z hz μ v hv hmv ↦ ?_
  have hsub (lam : ℝ) (hlam : z = (lam : ℂ)) (hStab : (S - lam • (B * M)).IsHurwitzStable) :
      μ.re < 0 := by
    have hmap : (S - lam • (B * M)).map (algebraMap ℝ ℂ) =
        S.map (algebraMap ℝ ℂ) - z • (B * M).map (algebraMap ℝ ℂ) := by
      ext i j; simp [hlam]
    exact (Matrix.isHurwitzStable_iff_forall_eigenvector _).mp hStab μ v hv (hmap ▸ hmv)
  rcases exampleAdjacency_laplacianH_eigenvalues z hz with rfl | rfl | hquad
  · exact hsub 2 (by norm_num) h2
  · exact hsub 3 (by norm_num) h3
  · exact isHurwitzStable_planar_complex_mode hς hm₁ hm₂ hm_le hquad hv hmv

private lemma exists_planar_synchronizing_observer {q : ℕ}
    {S : Matrix (Fin 2) (Fin 2) ℝ} {B : Matrix (Fin 2) (Fin 1) ℝ} {E : Matrix (Fin 1) (Fin 2) ℝ}
    {ς e₀ : ℝ} (ω_c : ℝ)
    (f f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    (M : Matrix (Fin 1) (Fin 2) ℝ)
    (hf_diff : ContDiff ℝ 1 f) (hf_ne : ∀ v, v ≠ 0 → f v ≠ 0)
    (hHurwitz : (consensusMatrix S B M (laplacianH exampleAdjacency_isNetworkAdjacency
      exampleAdjacency_hasDirectedSpanningTree)).IsHurwitzStable)
    (hS : S = Matrix.of ![![0, ς], ![-ς, 0]])
    (hB : B = Matrix.of ![![(1 : ℝ)], ![1]]) (hE : E = Matrix.of ![![e₀, 0]])
    (hς : 0 < ς) (he₀ : e₀ ≠ 0)
    {α_low α_high b_o b_ζ : ℝ}
    (hα_low : 0 < α_low) (hα_high : α_low ≤ α_high) (hb_o : 0 < b_o) (hb_ζ : 0 < b_ζ) :
    ∃ (μ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (κ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin q)),
      ∀ (σ : Fin 6 → ℝ → EuclideanSpace ℝ (Fin 2))
        (x : Fin 6 → ℝ → EuclideanSpace ℝ (Fin q))
        (hat_σ : Fin 6 → Fin 6 → ℝ → EuclideanSpace ℝ (Fin 2))
        (hat_x : Fin 6 → Fin 6 → ℝ → EuclideanSpace ℝ (Fin q)),
        IsClosedLoopFMSystem S B E ω_c f f_o exampleAdjacency M μ κ σ x hat_σ hat_x →
        (∀ i : Fin 6, ∀ t ∈ Ici (0 : ℝ), α_low ≤ ‖x i t‖ ∧ ‖x i t‖ ≤ α_high) →
        ‖(laplacianW exampleAdjacency_isNetworkAdjacency
            exampleAdjacency_hasDirectedSpanningTree ⊗ₖ
            (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
          (stackVec (Fin 6) 2 (fun i ↦ σ i 0))‖ ≤ b_ζ →
        (∀ i : Fin 6, ∀ j ∈ neighborFinset exampleAdjacency i,
          ‖hat_σ i j 0 - σ j 0‖ ≤ b_o) →
        AchievesStateSync σ ∧ AchievesFreqSync E ω_c σ := by
  subst hS hB hE
  let hA := exampleAdjacency_isNetworkAdjacency
  let htree := exampleAdjacency_hasDirectedSpanningTree
  let C : ℝ := ‖exampleAdjacency‖ * ‖M‖ *
    (‖exampleAdjacency.outLaplacian * laplacianU hA htree‖ *
      consensusGainZeta (laplacianW hA htree) (Matrix.of ![![(1 : ℝ)], ![1]]) M hHurwitz + 1)
  have hC : 0 ≤ C := by
    have := consensusGainZeta_nonneg (laplacianW hA htree)
      (Matrix.of ![![(1 : ℝ)], ![1]]) M hHurwitz
    positivity
  let γ : ℝ := 1 / (2 * (C + 1))
  have hγ : 0 < γ := div_pos one_pos (by linarith)
  have hSG : γ * C < 1 := by
    dsimp [γ]
    rw [one_div_mul_eq_div, div_lt_one (by linarith)]
    linarith
  let γ_o : ℝ := min (γ / 8) (γ / Real.sqrt (8 * (6 : ℝ)))
  have hγ_o : 0 < γ_o := lt_min (by linarith) (div_pos hγ (Real.sqrt_pos.mpr (by norm_num)))
  obtain ⟨K_o, P, hP, hLyap, hCond⟩ := exists_observer_lyapunov_planar_scaled hς he₀ hγ_o
  exact exists_synchronizing_observer (Matrix.of ![![0, ς], ![-ς, 0]])
    (Matrix.of ![![(1 : ℝ)], ![1]]) (Matrix.of ![![e₀, 0]]) ω_c f_o M hA htree hf_diff hf_ne
    hHurwitz hγ hSG hP hLyap hCond hα_low hα_high hb_o hb_ζ

/-! ### 2. Example 1: Frequency-Modulated Sinusoidal Oscillators and Remark 5.2 -/

/-- Planar exosystem matrix $S_1 = \begin{bmatrix} 0 & 0.1 \\ -0.1 & 0 \end{bmatrix}$ for the
planar sinusoidal oscillator system. -/
noncomputable def example1S : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, (1 : ℝ) / 10], ![-(1 : ℝ) / 10, 0]]

/-- Exosystem input matrix $B_1 = \begin{bmatrix} 1 \\ 1 \end{bmatrix}$ for the planar sinusoidal
oscillator system. -/
def example1B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]

/-- Frequency modulation output row $E_1 = \begin{bmatrix} 4.5 & 0 \end{bmatrix}$ for the planar
sinusoidal oscillator system. -/
noncomputable def example1E : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(9 : ℝ) / 2, 0]]

/-- Base carrier frequency $\omega_{c,1} = 3$ for the planar sinusoidal oscillator system. -/
def example1OmegaC : ℝ := 3

/-- Linear skew-symmetric carrier vector field $f_1(v) = J v$ for the planar sinusoidal oscillator
system. -/
noncomputable def example1F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun v ↦ planarSkewMatrix.toEuclideanLin v

/-- Zero unmodulated drift vector field $f_{o,1}(v) = 0$ for the planar sinusoidal oscillator
system. -/
def example1Fo : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0

/-- Weak distributed coupling matrix $M_1 = \begin{bmatrix} 0.01 & 0.005 \end{bmatrix}$ for the
planar sinusoidal oscillator system. -/
noncomputable def example1M : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ) / 100, (1 : ℝ) / 200]]

/-- Observer gain matrix $K_{o,1} = \begin{bmatrix} 1.80 \\ 1.76 \end{bmatrix}$ for the planar
sinusoidal oscillator system. -/
noncomputable def example1Ko : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![(9 : ℝ) / 5], ![(44 : ℝ) / 25]]

/-- The carrier vector field `example1F` is $C^1$ on $\mathbb{R}^2$. -/
theorem example1F_contDiff : ContDiff ℝ 1 example1F := by
  rw [show example1F = (Matrix.toEuclideanCLM (𝕜 := ℝ) planarSkewMatrix) from
    funext fun v ↦ (Matrix.toEuclideanCLM_apply planarSkewMatrix v).symm]
  exact (ContinuousLinearMap.contDiff _).of_le le_top

/-- The carrier vector field `example1F` vanishes only at $0 \in \mathbb{R}^2$. -/
theorem example1F_ne_zero : ∀ v, v ≠ 0 → example1F v ≠ 0 := by
  intro v hv h0
  apply hv
  have h0' : (planarSkewMatrix.toEuclideanLin v).ofLp 0 = 0 := congrArg (fun u ↦ u.ofLp 0) h0
  have h1' : (planarSkewMatrix.toEuclideanLin v).ofLp 1 = 0 := congrArg (fun u ↦ u.ofLp 1) h0
  change (planarSkewMatrix *ᵥ v.ofLp) 0 = 0 at h0'
  change (planarSkewMatrix *ᵥ v.ofLp) 1 = 0 at h1'
  simp [planarSkewMatrix_def, Matrix.mulVec, dotProduct] at h0' h1'
  ext i; fin_cases i <;> simp [h0', h1']

/-- Hurwitz stability of the planar sinusoidal oscillator observer error matrix
$S_1 - K_{o,1} E_1$. -/
theorem example1_observerError_isHurwitzStable :
    (example1S - example1Ko * example1E).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, example1S, example1Ko,
    example1E, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Hurwitz stability of the planar sinusoidal oscillator modal consensus matrix $A_{\zeta,1}$. -/
theorem example1_consensusMatrix_isHurwitzStable :
    (consensusMatrix example1S example1B example1M (laplacianH exampleAdjacency_isNetworkAdjacency
      exampleAdjacency_hasDirectedSpanningTree)).IsHurwitzStable := by
  have hS : example1S = Matrix.of ![![0, (1 : ℝ) / 10], ![-(1 / 10 : ℝ), 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [example1S]; ring
  rw [hS]
  refine isHurwitzStable_consensus_of_planar (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ <;>
  · rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- Joint intended-domain synchronization for the six-agent planar sinusoidal oscillator system:
all stability, small-gain, and observer Lyapunov hypotheses are jointly satisfied and yield uniform
observer laws $(\mu, \kappa)$ achieving state and frequency synchronization for arbitrary
$\underline\alpha, \bar\alpha, b_o, b_\zeta > 0$. -/
theorem example1_joint_synchronization_theorem {α_low α_high b_o b_ζ : ℝ}
    (hα_low : 0 < α_low) (hα_high : α_low ≤ α_high) (hb_o : 0 < b_o) (hb_ζ : 0 < b_ζ) :
    ∃ (μ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      ∀ (σ : Fin 6 → ℝ → EuclideanSpace ℝ (Fin 2))
        (x : Fin 6 → ℝ → EuclideanSpace ℝ (Fin 2))
        (hat_σ : Fin 6 → Fin 6 → ℝ → EuclideanSpace ℝ (Fin 2))
        (hat_x : Fin 6 → Fin 6 → ℝ → EuclideanSpace ℝ (Fin 2)),
        IsClosedLoopFMSystem example1S example1B example1E example1OmegaC example1F example1Fo
          exampleAdjacency example1M μ κ σ x hat_σ hat_x →
        (∀ i : Fin 6, ∀ t ∈ Ici (0 : ℝ), α_low ≤ ‖x i t‖ ∧ ‖x i t‖ ≤ α_high) →
        ‖(laplacianW exampleAdjacency_isNetworkAdjacency
            exampleAdjacency_hasDirectedSpanningTree ⊗ₖ
            (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
          (stackVec (Fin 6) 2 (fun i ↦ σ i 0))‖ ≤ b_ζ →
        (∀ i : Fin 6, ∀ j ∈ neighborFinset exampleAdjacency i,
          ‖hat_σ i j 0 - σ j 0‖ ≤ b_o) →
        AchievesStateSync σ ∧ AchievesFreqSync example1E example1OmegaC σ :=
  exists_planar_synchronizing_observer example1OmegaC example1F example1Fo example1M
    example1F_contDiff example1F_ne_zero example1_consensusMatrix_isHurwitzStable
    (ς := (1 : ℝ) / 10) (e₀ := (9 : ℝ) / 2)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [example1S]; ring) rfl rfl
    (by norm_num) (by norm_num) hα_low hα_high hb_o hb_ζ

/-- Common synchronized harmonic exosystem trajectory
$\sigma_i(t) = (\cos(t/10), -\sin(t/10))^\top$ for the frequency-without-phase witness. -/
noncomputable def example1SyncSigma : Fin 6 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun _ t ↦ WithLp.toLp 2 ![Real.cos (t / 10), -Real.sin (t / 10)]

/-- Exact integrated time-varying phase $\theta(t) = 45 \sin(t/10) + 3t$ satisfying
$\dot\theta(t) = \frac{9}{2}\cos(t/10) + 3 = E_1 \sigma_i(t) + \omega_{c,1}$. -/
noncomputable def example1SyncPhase : ℝ → ℝ := fun t ↦ 45 * Real.sin (t / 10) + 3 * t

/-- Antiphase closed-loop carrier states $x_0(t) = (\cos\theta(t), -\sin\theta(t))^\top$ and
$x_i(t) = -x_0(t)$ ($i \neq 0$) realizing frequency synchronization without phase consensus. -/
noncomputable def example1SyncX : Fin 6 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun i t ↦
    if i = 0 then
      WithLp.toLp 2 ![Real.cos (example1SyncPhase t), -Real.sin (example1SyncPhase t)]
    else
      WithLp.toLp 2 ![-Real.cos (example1SyncPhase t), Real.sin (example1SyncPhase t)]

private lemma toLp_fin_two_eq (a b : ℝ) :
    WithLp.toLp 2 ![a, b] =
      a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma hasDerivAt_toLp_fin_two {g₀ g₁ : ℝ → ℝ} {g₀' g₁' t : ℝ}
    (hg₀ : HasDerivAt g₀ g₀' t) (hg₁ : HasDerivAt g₁ g₁' t) :
    HasDerivAt (fun τ ↦ WithLp.toLp 2 ![g₀ τ, g₁ τ]) (WithLp.toLp 2 ![g₀', g₁']) t := by
  simp_rw [toLp_fin_two_eq]
  exact (hg₀.smul_const _).add (hg₁.smul_const _)

private lemma hasDerivAt_example1SyncPhase (t : ℝ) :
    HasDerivAt example1SyncPhase ((9 / 2 : ℝ) * Real.cos (t / 10) + 3) t := by
  have hdiv : HasDerivAt (fun τ : ℝ ↦ τ / 10) (1 / 10 : ℝ) t := (hasDerivAt_id t).div_const 10
  have h1 := (hdiv.sin).const_mul 45
  have h2 := (hasDerivAt_id t).const_mul 3
  refine (h1.add h2).congr_deriv ?_
  ring

private lemma example1Sync_carrierFreq (i : Fin 6) (t : ℝ) :
    carrierFreq example1E example1OmegaC (example1SyncSigma i t) =
      (9 / 2 : ℝ) * Real.cos (t / 10) + 3 := by
  rw [carrierFreq_def]
  change (example1E *ᵥ (example1SyncSigma i t).ofLp) 0 + example1OmegaC = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, example1E, example1OmegaC,
    example1SyncSigma, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    WithLp.ofLp_toLp]
  ring

private lemma example1Sync_sigma_deriv (i : Fin 6) (t : ℝ) :
    HasDerivWithinAt (example1SyncSigma i)
      (example1S.toEuclideanLin (example1SyncSigma i t) +
        example1B.toEuclideanLin (distributedControl example1M exampleAdjacency
          (fun k ↦ example1SyncSigma k t) (fun _ j ↦ example1SyncSigma j t) i))
      (Ici 0) t := by
  have hχ : distributedControl example1M exampleAdjacency
      (fun k ↦ example1SyncSigma k t) (fun _ j ↦ example1SyncSigma j t) i = 0 := by
    rw [distributedControl_def]
    have hsum : ∑ j ∈ neighborFinset exampleAdjacency i,
        exampleAdjacency i j • (example1SyncSigma i t - example1SyncSigma j t) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [example1SyncSigma]
    rw [hsum, map_zero, neg_zero]
  rw [hχ, map_zero, add_zero]
  have hdiv : HasDerivAt (fun τ : ℝ ↦ τ / 10) (1 / 10 : ℝ) t := (hasDerivAt_id t).div_const 10
  have hd0 := hdiv.cos
  have hd1 := hdiv.sin.neg
  refine (hasDerivAt_toLp_fin_two hd0 hd1).hasDerivWithinAt.congr_deriv ?_
  ext k
  fin_cases k <;> simp [example1S, example1SyncSigma]; ring

private lemma example1Sync_x_deriv (i : Fin 6) (t : ℝ) :
    HasDerivWithinAt (example1SyncX i)
      (carrierFreq example1E example1OmegaC (example1SyncSigma i t) •
        example1F (example1SyncX i t) + example1Fo (example1SyncX i t))
      (Ici 0) t := by
  have hω := example1Sync_carrierFreq i t
  have hθ := hasDerivAt_example1SyncPhase t
  have hc : HasDerivAt (fun τ ↦ Real.cos (example1SyncPhase τ))
      (-Real.sin (example1SyncPhase t) * ((9 / 2 : ℝ) * Real.cos (t / 10) + 3)) t :=
    (Real.hasDerivAt_cos (example1SyncPhase t)).comp t hθ
  have hs : HasDerivAt (fun τ ↦ Real.sin (example1SyncPhase τ))
      (Real.cos (example1SyncPhase t) * ((9 / 2 : ℝ) * Real.cos (t / 10) + 3)) t :=
    (Real.hasDerivAt_sin (example1SyncPhase t)).comp t hθ
  by_cases hi : i = 0
  · subst hi
    have hfun : example1SyncX 0 =
        fun τ ↦ WithLp.toLp 2 ![Real.cos (example1SyncPhase τ), -Real.sin (example1SyncPhase τ)] :=
      funext fun τ ↦ by simp [example1SyncX]
    rw [hfun]
    refine (hasDerivAt_toLp_fin_two hc hs.neg).hasDerivWithinAt.congr_deriv ?_
    ext k
    change (WithLp.toLp 2 ![-Real.sin (example1SyncPhase t) * ((9 / 2 : ℝ) * Real.cos (t / 10) + 3),
        -(Real.cos (example1SyncPhase t) * ((9 / 2 : ℝ) * Real.cos (t / 10) + 3))]).ofLp k = _
    rw [hω, example1Fo, add_zero]
    change _ = (((9 / 2 : ℝ) * Real.cos (t / 10) + 3) •
      (planarSkewMatrix.toEuclideanLin (WithLp.toLp 2
        ![Real.cos (example1SyncPhase t), -Real.sin (example1SyncPhase t)]))).ofLp k
    fin_cases k <;> simp [planarSkewMatrix_def] <;> ring
  · have hfun : example1SyncX i = fun τ ↦
        WithLp.toLp 2 ![-Real.cos (example1SyncPhase τ), Real.sin (example1SyncPhase τ)] :=
      funext fun τ ↦ by simp [example1SyncX, hi]
    rw [hfun]
    refine (hasDerivAt_toLp_fin_two hc.neg hs).hasDerivWithinAt.congr_deriv ?_
    ext k
    change (WithLp.toLp 2 ![-( -Real.sin (example1SyncPhase t) *
        ((9 / 2 : ℝ) * Real.cos (t / 10) + 3)),
        Real.cos (example1SyncPhase t) * ((9 / 2 : ℝ) * Real.cos (t / 10) + 3)]).ofLp k = _
    rw [hω, example1Fo, add_zero]
    change _ = (((9 / 2 : ℝ) * Real.cos (t / 10) + 3) •
      (planarSkewMatrix.toEuclideanLin (WithLp.toLp 2
        ![-Real.cos (example1SyncPhase t), Real.sin (example1SyncPhase t)]))).ofLp k
    fin_cases k <;> simp [planarSkewMatrix_def] <;> ring

/-- Non-degenerate closed-loop trajectory witness showing that `example1SyncSigma` and
`example1SyncX` satisfy the closed-loop planar FM oscillator dynamics with time-varying carrier
frequency $\frac{9}{2}\cos(t/10) + 3$, achieve exact state and frequency synchronization, and
maintain $\|x_0(t) - x_1(t)\| = 2 \not\to 0$. -/
theorem remark_5_2_freq_sync_without_phase_sync
    (K_o : Matrix (Fin 2) (Fin 1) ℝ) (β : ℝ) :
    IsClosedLoopFMSystem example1S example1B example1E example1OmegaC example1F example1Fo
      exampleAdjacency example1M
      (observerMu example1S example1E example1OmegaC K_o example1F example1Fo β)
      (observerKappa example1E example1OmegaC K_o example1F β)
      example1SyncSigma example1SyncX (fun _ j ↦ example1SyncSigma j)
      (fun _ j ↦ example1SyncX j) ∧
    (∀ i : Fin 6, ∀ t : ℝ, ‖example1SyncX i t‖ = 1) ∧
    (∀ i : Fin 6, ∀ t : ℝ,
      carrierFreq example1E example1OmegaC (example1SyncSigma i t) =
        (9 / 2 : ℝ) * Real.cos (t / 10) + 3) ∧
    (AchievesStateSync example1SyncSigma ∧
      AchievesFreqSync example1E example1OmegaC example1SyncSigma) ∧
    (∀ t : ℝ, ‖example1SyncX 0 t - example1SyncX 1 t‖ = 2) ∧
    ¬ Filter.Tendsto (fun t ↦ ‖example1SyncX 0 t - example1SyncX 1 t‖)
      Filter.atTop (𝓝 0) := by
  have hnorm : ∀ i : Fin 6, ∀ t : ℝ, ‖example1SyncX i t‖ = 1 := fun i t ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    by_cases hi : i = 0
    · subst hi
      simp [example1SyncX, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    · simp [example1SyncX, hi, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  have hcl : IsClosedLoopFMSystem example1S example1B example1E example1OmegaC example1F example1Fo
      exampleAdjacency example1M
      (observerMu example1S example1E example1OmegaC K_o example1F example1Fo β)
      (observerKappa example1E example1OmegaC K_o example1F β)
      example1SyncSigma example1SyncX (fun _ j ↦ example1SyncSigma j)
      (fun _ j ↦ example1SyncX j) := by
    rw [isClosedLoopFMSystem_def]
    refine ⟨fun i ↦ isFMOscillator_iff.mpr ⟨fun t _ ↦ example1Sync_sigma_deriv i t,
        fun t _ ↦ example1Sync_x_deriv i t⟩,
      fun i j _ ↦ isFrequencyObserver_iff.mpr ⟨rfl, fun t _ ↦ ?_, fun t _ ↦ ?_⟩⟩
    · simp only [observerMu_self, add_zero]
      have hd := example1Sync_sigma_deriv j t
      have hχ0 : distributedControl example1M exampleAdjacency
          (fun k ↦ example1SyncSigma k t) (fun _ l ↦ example1SyncSigma l t) j = 0 := by
        rw [distributedControl_def]
        have hsum : ∑ l ∈ neighborFinset exampleAdjacency j,
            exampleAdjacency j l • (example1SyncSigma j t - example1SyncSigma l t) = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by simp [example1SyncSigma]
        rw [hsum, map_zero, neg_zero]
      rwa [hχ0, map_zero, add_zero] at hd
    · simp only [observerKappa_self, add_zero]
      exact example1Sync_x_deriv j t
  have hsync : AchievesStateSync example1SyncSigma := by
    rw [achievesStateSync_iff]
    intro i j
    have h0 : (fun t ↦ ‖example1SyncSigma i t - example1SyncSigma j t‖) = fun _ ↦ 0 := by
      ext t; simp [example1SyncSigma]
    rw [h0]
    exact tendsto_const_nhds
  have hdiff : ∀ t : ℝ, ‖example1SyncX 0 t - example1SyncX 1 t‖ = 2 := fun t ↦ by
    have heq : example1SyncX 0 t - example1SyncX 1 t = (2 : ℝ) • example1SyncX 0 t := by
      ext k; fin_cases k <;> simp [example1SyncX] <;> ring
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num), hnorm 0 t, mul_one]
  refine ⟨hcl, hnorm, example1Sync_carrierFreq, ⟨hsync, hsync.achievesFreqSync⟩, hdiff, ?_⟩
  intro htend
  have heq : (fun t ↦ ‖example1SyncX 0 t - example1SyncX 1 t‖) = fun _ ↦ (2 : ℝ) :=
    funext hdiff
  rw [heq] at htend
  exact absurd (tendsto_nhds_unique htend tendsto_const_nhds) (by norm_num)

/-! ### 3. Example 2: Hindmarsh–Rose Neuronal Oscillators -/

/-- Planar exosystem matrix
$S_2 = \begin{bmatrix} 0 & 0.005\pi \\ -0.005\pi & 0 \end{bmatrix}$ for the Hindmarsh–Rose
neuronal oscillator system. -/
noncomputable def example2S : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, (1 : ℝ) / 200 * Real.pi], ![-(1 : ℝ) / 200 * Real.pi, 0]]

/-- Exosystem input matrix $B_2 = \begin{bmatrix} 1 \\ 1 \end{bmatrix}$ for the Hindmarsh–Rose
neuronal oscillator system. -/
def example2B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]

/-- Frequency modulation output row $E_2 = \begin{bmatrix} 0.4 & 0 \end{bmatrix}$ for the
Hindmarsh–Rose neuronal oscillator system. -/
noncomputable def example2E : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ) / 5, 0]]

/-- Base carrier frequency $\omega_{c,2} = 0.9$ for the Hindmarsh–Rose neuronal oscillator
system. -/
noncomputable def example2OmegaC : ℝ := 9 / 10

/-- Hindmarsh–Rose frequency-modulated vector field
$f_2(v, w, z) = (2, -5v^2 - w + 1, 0)^\top$. -/
noncomputable def example2F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun x ↦ WithLp.toLp 2 ![2, -5 * (x.ofLp 0) ^ 2 - x.ofLp 1 + 1, 0]

/-- Hindmarsh–Rose unmodulated drift vector field
$f_{o,2}(v, w, z) = (3v^2 - v^3 + w - z, 0, 0.005(4(v + 1.5) - z))^\top$. -/
noncomputable def example2Fo : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun x ↦ WithLp.toLp 2 ![3 * (x.ofLp 0) ^ 2 - (x.ofLp 0) ^ 3 + x.ofLp 1 - x.ofLp 2, 0,
    (1 / 200 : ℝ) * (4 * (x.ofLp 0 + 3 / 2) - x.ofLp 2)]

/-- The Hindmarsh–Rose carrier vector field `example2F` is $C^1$ on $\mathbb{R}^3$. -/
theorem example2F_contDiff : ContDiff ℝ 1 example2F := by
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 : ℝ)
  have hproj (i : Fin 3) : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp i) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp i) =
        innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by
      ext x; simp [PiLp.inner_apply, EuclideanSpace.single]
    rw [heq]
    exact (ContinuousLinearMap.contDiff _).of_le le_top
  have heq : example2F = fun x ↦
      (2 : ℝ) • e0 + (-5 * (x.ofLp 0) ^ 2 - x.ofLp 1 + 1) • e1 := by
    ext x k; fin_cases k <;> simp [example2F, e0, e1]
  rw [heq]
  have hcoord : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦
      -5 * (x.ofLp 0) ^ 2 - x.ofLp 1 + 1) :=
    (((contDiff_const.mul ((hproj 0).pow 2)).sub (hproj 1)).add contDiff_const)
  exact ((contDiff_const (c := (2 : ℝ))).smul (contDiff_const (c := e0))).add
    (hcoord.smul (contDiff_const (c := e1)))

/-- Uniform Euclidean norm lower bound $\|f_2(x)\| \ge 2$ on $\mathbb{R}^3$. -/
theorem example2F_norm_ge_two : ∀ x : EuclideanSpace ℝ (Fin 3), 2 ≤ ‖example2F x‖ := by
  intro x
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [example2F, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (-5 * (x.ofLp 0) ^ 2 - x.ofLp 1 + 1)]

/-- The Hindmarsh–Rose carrier vector field `example2F` is nowhere vanishing on $\mathbb{R}^3$. -/
theorem example2F_ne_zero : ∀ x : EuclideanSpace ℝ (Fin 3), example2F x ≠ 0 := fun x h0 ↦ by
  have h := example2F_norm_ge_two x
  rw [h0, norm_zero] at h
  linarith

/-- Hurwitz stability of the Hindmarsh–Rose modal consensus matrix $A_{\zeta,2}$. -/
theorem example2_consensusMatrix_isHurwitzStable :
    (consensusMatrix example2S example2B example1M (laplacianH exampleAdjacency_isNetworkAdjacency
      exampleAdjacency_hasDirectedSpanningTree)).IsHurwitzStable := by
  have hS : example2S =
      Matrix.of ![![0, (1 : ℝ) / 200 * Real.pi], ![-(1 / 200 * Real.pi), 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [example2S]; ring
  rw [hS]
  refine isHurwitzStable_consensus_of_planar
    (mul_pos (by norm_num) Real.pi_pos) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdet : (0 - 2 * (1 * (1 / 100 : ℝ))) * (0 - 2 * (1 * (1 / 200))) -
        (1 / 200 * Real.pi - 2 * (1 * (1 / 200))) *
          (-(1 / 200 * Real.pi) - 2 * (1 * (1 / 100))) =
        (Real.pi / 200) ^ 2 + Real.pi / 20000 := by ring
    refine ⟨by norm_num, ?_⟩
    rw [hdet]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdet : (0 - 3 * (1 * (1 / 100 : ℝ))) * (0 - 3 * (1 * (1 / 200))) -
        (1 / 200 * Real.pi - 3 * (1 * (1 / 200))) *
          (-(1 / 200 * Real.pi) - 3 * (1 * (1 / 100))) =
        (Real.pi / 200) ^ 2 + 3 * Real.pi / 40000 := by ring
    refine ⟨by norm_num, ?_⟩
    rw [hdet]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity

/-- Joint intended-domain synchronization for the six-agent Hindmarsh–Rose neuronal oscillator
system: all stability, small-gain, and observer Lyapunov hypotheses are jointly satisfied and yield
uniform observer laws $(\mu, \kappa)$ achieving state and frequency synchronization for arbitrary
$\underline\alpha, \bar\alpha, b_o, b_\zeta > 0$. -/
theorem example2_joint_synchronization_theorem {α_low α_high b_o b_ζ : ℝ}
    (hα_low : 0 < α_low) (hα_high : α_low ≤ α_high) (hb_o : 0 < b_o) (hb_ζ : 0 < b_ζ) :
    ∃ (μ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      ∀ (σ : Fin 6 → ℝ → EuclideanSpace ℝ (Fin 2))
        (x : Fin 6 → ℝ → EuclideanSpace ℝ (Fin 3))
        (hat_σ : Fin 6 → Fin 6 → ℝ → EuclideanSpace ℝ (Fin 2))
        (hat_x : Fin 6 → Fin 6 → ℝ → EuclideanSpace ℝ (Fin 3)),
        IsClosedLoopFMSystem example2S example2B example2E example2OmegaC example2F example2Fo
          exampleAdjacency example1M μ κ σ x hat_σ hat_x →
        (∀ i : Fin 6, ∀ t ∈ Ici (0 : ℝ), α_low ≤ ‖x i t‖ ∧ ‖x i t‖ ≤ α_high) →
        ‖(laplacianW exampleAdjacency_isNetworkAdjacency
            exampleAdjacency_hasDirectedSpanningTree ⊗ₖ
            (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
          (stackVec (Fin 6) 2 (fun i ↦ σ i 0))‖ ≤ b_ζ →
        (∀ i : Fin 6, ∀ j ∈ neighborFinset exampleAdjacency i,
          ‖hat_σ i j 0 - σ j 0‖ ≤ b_o) →
        AchievesStateSync σ ∧ AchievesFreqSync example2E example2OmegaC σ :=
  exists_planar_synchronizing_observer example2OmegaC example2F example2Fo example1M
    example2F_contDiff (fun x _ ↦ example2F_ne_zero x) example2_consensusMatrix_isHurwitzStable
    (ς := (1 : ℝ) / 200 * Real.pi) (e₀ := (2 : ℝ) / 5)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [example2S]; ring) rfl rfl
    (mul_pos (by norm_num) Real.pi_pos) (by norm_num) hα_low hα_high hb_o hb_ζ

end Papers.arxiv_2108_06719
