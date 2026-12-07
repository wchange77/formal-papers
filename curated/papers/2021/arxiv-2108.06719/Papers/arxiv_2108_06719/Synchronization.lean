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

public import Papers.arxiv_2108_06719.Consensus
public import Papers.arxiv_2108_06719.Observer

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Closed-Loop Synchronization via Small-Gain Observer–Controller Composition

Formalizes Section V, Theorem 5.1 (``, lines 1002–1223) and Remark 5.1 of
Zhiyong Chen, *Synchronization of Frequency Modulated Multi-Agent Systems*, `arXiv:2108.06719v1`,
under standard Lean axioms.

## Main declarations

* `exists_synchronizing_observer_explicit`: explicit uniform observer-parameter form (`observerMu`,
  `observerKappa` with explicit gain `β`) achieving both state and frequency synchronization under
  the small-gain condition `\eqref{gammapf}` and the observer Lyapunov bound `\eqref{PSSP}` with
  $\gamma_o = \min(\gamma / 8, \gamma / \sqrt{8 n})$.
* `exists_synchronizing_observer`: Theorem 5.1 (``) existential `(μ, κ)`
  synchronization theorem.
* `exists_synchronizing_observer_of_lt_inv`: division form `\eqref{gammapf}` when
  $0 < \|A\| \|M\|$.

## Source correspondence

* `FMMAS.tex`, Section V (``,
  lines 1002–1223): Theorem 5.1 (``), `\eqref{gammapf}`, `\eqref{ini}`,
  `\eqref{PBpf}`, `\eqref{hatsigmaT}`, `\eqref{sgpf1}`–`\eqref{sgpf2}`, and Remark 5.1.

## Formalization notes

* Line 1038 writes $\pi_i^a > 0$, whereas $\pi_i^a = 0$ at a directed spanning-tree root `r` where
  row $A_r = 0$ and $L_r U = 0$ (or when $M = 0$); choosing $b_\chi > \max_i (\pi_i^a / \pi_i^b)$
  with $b_\chi \ge 1$ handles $\pi_i^a = 0$ uniformly.
* Lines 1055–1057 write strict inequalities for $\|L_i U\| \le \|L U\|$ and
  $\|A \mathbf{1}\| \le \sqrt{n}\|A\|$, which are non-strict when $A = 0$ (e.g. $n = 1$) or $M = 0$;
  since `\eqref{gammapf}` is strict, $\pi_i^b > 0$ holds unconditionally.
* Lines 1179–1184 pass $\limsup$ through neighbor sums via $\|A\|$; the formalization proves
  `\eqref{sgpf1}` rigorously using Schur-weighted composite observer Lyapunov functions
  (`exists_nonneg_matrix_schur_weights`).
-/

public section

namespace Papers.arxiv_2108_06719

open Filter Matrix Set Topology
open scoped Kronecker Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Network Error Aggregation and Schur-Weighted Small-Gain Helpers -/

private lemma pos_of_hasDirectedSpanningTree {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (htree : HasDirectedSpanningTree A) : 0 < n :=
  htree.one_le

private lemma sum_neighborFinset_eq_toEuclideanLin_onesEuclid {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsNetworkAdjacency A) (i : Fin n) :
    ∑ j ∈ neighborFinset A i, A i j = (A.toEuclideanLin (onesEuclid n)).ofLp i := by
  rw [toEuclideanLin_onesEuclid_ofLp]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [mem_neighborFinset_iff, not_lt] at hj
  exact le_antisymm hj ((isNetworkAdjacency_iff.mp hA).1 i j)

private lemma sum_neighborFinset_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) (i : Fin n) :
    0 ≤ ∑ j ∈ neighborFinset A i, A i j :=
  Finset.sum_nonneg fun j _ ↦ (isNetworkAdjacency_iff.mp hA).1 i j

private lemma sum_neighborFinset_le_norm_ones {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) (i : Fin n) :
    ∑ j ∈ neighborFinset A i, A i j ≤ ‖A.toEuclideanLin (onesEuclid n)‖ ∧
      ‖A.toEuclideanLin (onesEuclid n)‖ ≤ Real.sqrt n * ‖A‖ := by
  refine ⟨?_, norm_toEuclideanLin_onesEuclid_le A⟩
  rw [sum_neighborFinset_eq_toEuclideanLin_onesEuclid hA i]
  exact (le_abs_self _).trans (abs_toEuclideanLin_onesEuclid_le A i)

private lemma norm_cumulError_le {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) {σ : Fin n → EuclideanSpace ℝ (Fin p)}
    {hat_σ : Fin n → Fin n → EuclideanSpace ℝ (Fin p)} {i : Fin n} {B : ℝ}
    (h : ∀ j ∈ neighborFinset A i, ‖hat_σ i j - σ j‖ ≤ B) :
    ‖cumulError A σ hat_σ i‖ ≤ (∑ j ∈ neighborFinset A i, A i j) * B := by
  rw [cumulError_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg ((isNetworkAdjacency_iff.mp hA).1 i j)]
  exact mul_le_mul_of_nonneg_left (h j hj) ((isNetworkAdjacency_iff.mp hA).1 i j)

private lemma norm_stackVec_cumulError_le {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsNetworkAdjacency A) {σ : Fin n → EuclideanSpace ℝ (Fin p)}
    {hat_σ : Fin n → Fin n → EuclideanSpace ℝ (Fin p)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i : Fin n, ∀ j ∈ neighborFinset A i, ‖hat_σ i j - σ j‖ ≤ B) :
    ‖stackVec (Fin n) p (fun i ↦ cumulError A σ hat_σ i)‖ ≤
      ‖A.toEuclideanLin (onesEuclid n)‖ * B := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) hB)
  rw [norm_stackVec_sq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hci := norm_cumulError_le hA (h i)
  rw [sum_neighborFinset_eq_toEuclideanLin_onesEuclid hA i] at hci
  have h0 : 0 ≤ (A.toEuclideanLin (onesEuclid n)).ofLp i * B := by
    rw [← sum_neighborFinset_eq_toEuclideanLin_onesEuclid hA i]
    exact mul_nonneg (sum_neighborFinset_nonneg hA i) hB
  refine ((sq_le_sq₀ (norm_nonneg _) h0).mpr hci).trans_eq ?_
  rw [mul_pow, Real.norm_eq_abs, sq_abs]

private lemma norm_stackVec_le_sqrt_mul {n m : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin m)}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ j : Fin n, ‖v j‖ ≤ B) :
    ‖stackVec (Fin n) m v‖ ≤ Real.sqrt n * B := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hB)
  rw [norm_stackVec_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ j : Fin n, ‖v j‖ ^ 2
      ≤ ∑ _ : Fin n, B ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ (sq_le_sq₀ (norm_nonneg _) hB).mpr (h j)
    _ = (n : ℝ) * B ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma sqrt_add_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg ha hb, ?_⟩
  nlinarith [mul_nonneg ha hb]

private lemma schur_agg_deriv_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j) {V G : Fin n → Fin n → ℝ → ℝ} {μ : ℝ}
    (hV : ∀ i : Fin n, ∀ j ∈ neighborFinset A i, ∃ V' : ℝ → ℝ,
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (V i j) (V' t) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ), V' t ≤ -μ * V i j t + G i j t)) :
    ∃ W' : ℝ → ℝ,
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt
        (fun t ↦ ∑ i : Fin n, ∑ j ∈ neighborFinset A i, w i j * V i j t) (W' t) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ), W' t ≤ -μ * (∑ i : Fin n, ∑ j ∈ neighborFinset A i, w i j * V i j t) +
        ∑ i : Fin n, ∑ j ∈ neighborFinset A i, w i j * G i j t) := by
  classical
  let dV (i j : Fin n) : ℝ → ℝ :=
    if h : j ∈ neighborFinset A i then Classical.choose (hV i j h) else fun _ ↦ 0
  refine ⟨fun t ↦ ∑ i : Fin n, ∑ j ∈ neighborFinset A i, w i j * dV i j t, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · refine HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j hj ↦ ?_
    have hd := HasDerivWithinAt.const_mul (w i j) ((Classical.choose_spec (hV i j hj)).1 t ht)
    have hdv : dV i j = Classical.choose (hV i j hj) := by dsimp only [dV]; split_ifs; rfl
    rwa [hdv]
  · calc ∑ i : Fin n, ∑ j ∈ neighborFinset A i, w i j * dV i j t
        ≤ ∑ i : Fin n, ∑ j ∈ neighborFinset A i, w i j * (-μ * V i j t + G i j t) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ by
            have hle := mul_le_mul_of_nonneg_left
              ((Classical.choose_spec (hV i j hj)).2 t ht) (hw i j)
            have hdv : dV i j = Classical.choose (hV i j hj) := by dsimp only [dV]; split_ifs; rfl
            rwa [hdv]
      _ = -μ * (∑ i : Fin n, ∑ j ∈ neighborFinset A i, w i j * V i j t) +
            ∑ i : Fin n, ∑ j ∈ neighborFinset A i, w i j * G i j t := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          simp_rw [mul_left_comm (w _ _) (-μ), ← Finset.mul_sum]

private lemma norm_sqrt_sum_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (g : Fin n → Fin n → ℝ) (hg : ∀ i j, 0 ≤ g i j) :
    ‖Real.sqrt (∑ i : Fin n, ∑ j ∈ neighborFinset A i, g i j)‖ =
        Real.sqrt (∑ i : Fin n, ∑ j ∈ neighborFinset A i, g i j) ∧
      ‖Real.sqrt (∑ i : Fin n, ∑ j ∈ neighborFinset A i, g i j)‖ ^ 2 =
        ∑ i : Fin n, ∑ j ∈ neighborFinset A i, g i j := by
  have h0 : 0 ≤ ∑ i : Fin n, ∑ j ∈ neighborFinset A i, g i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hg i j
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h0]
  exact ⟨rfl, rfl⟩

private lemma schur_weighted_observer_limsup_le {n p m q : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsNetworkAdjacency A)
    {B : Matrix (Fin p) (Fin m) ℝ} {K_o : Matrix (Fin p) (Fin 1) ℝ}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    {α θ b_K b_χ β γ C_ν : ℝ} (hb_χ : 0 ≤ b_χ) (hγ : 0 < γ) (hbK_pos : 0 < b_K)
    (hCν : 0 ≤ C_ν) (hβ₂ : b_K ^ 2 / 4 + θ ^ 2 * α ^ 2 < β)
    (hCond : ‖P * B‖ * Real.sqrt hP.spectralCond < γ / 8)
    {σ : Fin n → ℝ → EuclideanSpace ℝ (Fin p)} {x : Fin n → ℝ → EuclideanSpace ℝ (Fin q)}
    {hat_σ : Fin n → Fin n → ℝ → EuclideanSpace ℝ (Fin p)}
    {hat_x : Fin n → Fin n → ℝ → EuclideanSpace ℝ (Fin q)}
    {χ : Fin n → ℝ → EuclideanSpace ℝ (Fin m)}
    (hχ_bdd : ∀ j : Fin n, ∀ t ∈ Ici (0 : ℝ), ‖χ j t‖ ≤ b_χ)
    (hK_bnd : ∀ i : Fin n, ∀ j ∈ neighborFinset A i, ∀ t ∈ Ici (0 : ℝ),
      ‖observerGainK K_o f (hat_x i j t)‖ ≤ b_K)
    (hν_bdd : ∀ i : Fin n, ∀ j ∈ neighborFinset A i, ∀ t ∈ Ici (0 : ℝ),
      ‖observerNu K_o f (x j) (σ j) (hat_x i j) (hat_σ i j) t‖ ^ 2 ≤ C_ν)
    (hVobs_d : ∀ i : Fin n, ∀ j ∈ neighborFinset A i,
      ∃ V_obs' : ℝ → ℝ,
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt
          (fun t ↦ observerLyapunovV hP (observerNu K_o f (x j) (σ j) (hat_x i j) (hat_σ i j) t)
            (hat_x i j t - x j t)) (V_obs' t) (Ici 0) t) ∧
        (∀ t ∈ Ici (0 : ℝ),
          V_obs' t ≤ -(1 / (4 * hP.isHermitian.isSymm.maxEigenvalue)) *
              observerLyapunovV hP (observerNu K_o f (x j) (σ j) (hat_x i j) (hat_σ i j) t)
                (hat_x i j t - x j t) +
            2 * ‖P * B‖ ^ 2 * ‖χ j t‖ ^ 2))
    (hV₂_d : ∀ i : Fin n, ∀ j ∈ neighborFinset A i,
      ∃ V₂' : ℝ → ℝ,
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t ↦ (1 / 2 : ℝ) * ‖hat_x i j t - x j t‖ ^ 2)
          (V₂' t) (Ici 0) t) ∧
        (∀ t ∈ Ici (0 : ℝ),
          V₂' t ≤ -2 * (β - θ ^ 2 * α ^ 2) * ((1 / 2 : ℝ) * ‖hat_x i j t - x j t‖ ^ 2) +
            (1 / 4 : ℝ) * ‖observerNu K_o f (x j) (σ j) (hat_x i j) (hat_σ i j) t‖ ^ 2)) :
    Filter.limsup (fun t ↦ ‖stackVec (Fin n) p
        (fun i ↦ cumulError A (fun k ↦ σ k t) (fun i' j' ↦ hat_σ i' j' t) i)‖) Filter.atTop ≤
      γ * ‖A‖ * Filter.limsup (fun t ↦ ‖stackVec (Fin n) m (fun j ↦ χ j t)‖) Filter.atTop := by
  classical
  let ϕ_vec : ℝ → EuclideanSpace ℝ (Fin n × Fin p) := fun t ↦
    stackVec (Fin n) p (fun i ↦ cumulError A (fun k ↦ σ k t) (fun i' j' ↦ hat_σ i' j' t) i)
  let χ_vec : ℝ → EuclideanSpace ℝ (Fin n × Fin m) :=
    fun t ↦ stackVec (Fin n) m (fun j ↦ χ j t)
  let B_χ := Real.sqrt n * b_χ
  have hBχ0 : 0 ≤ B_χ := by positivity
  have hB_χ : ∀ t ∈ Ici (0 : ℝ), ‖χ_vec t‖ ≤ B_χ := fun t ht ↦
    norm_stackVec_le_sqrt_mul hb_χ fun j ↦ hχ_bdd j t ht
  have hχ_hub : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ‖χ_vec t‖) :=
    isBoundedUnder_of_eventually_le ((eventually_ge_atTop (0 : ℝ)).mono hB_χ)
  let L_χ : ℝ := Filter.limsup (fun t ↦ ‖χ_vec t‖) atTop
  have hLχ_nn : 0 ≤ L_χ :=
    limsup_nonneg_of_eventually_nonneg (Eventually.of_forall fun t ↦ norm_nonneg (χ_vec t)) hχ_hub
  by_cases hp : Nonempty (Fin p)
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / (γ * ((n : ℝ) + 1) * (L_χ + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨w, hw_nn, hw_row, hw_col⟩ :=
      exists_nonneg_matrix_schur_weights (p := p) A hA.isNonnegWeightMatrix hε
    let ν (i j : Fin n) (t : ℝ) := observerNu K_o f (x j) (σ j) (hat_x i j) (hat_σ i j) t
    let z (i j : Fin n) (t : ℝ) := pairVec (ν i j t) (hat_x i j t - x j t)
    let V_obs (i j : Fin n) (t : ℝ) := observerLyapunovV hP (ν i j t) (hat_x i j t - x j t)
    let V₂ (i j : Fin n) (t : ℝ) := (1 / 2 : ℝ) * ‖hat_x i j t - x j t‖ ^ 2
    let W_obs (t : ℝ) := ∑ i : Fin n, ∑ j ∈ neighborFinset A i, w i j * V_obs i j t
    let N_z (t : ℝ) := Real.sqrt (∑ i, ∑ j ∈ neighborFinset A i, w i j * ‖z i j t‖ ^ 2)
    let N_ν (t : ℝ) := Real.sqrt (∑ i, ∑ j ∈ neighborFinset A i, w i j * ‖ν i j t‖ ^ 2)
    let N_x (t : ℝ) := Real.sqrt (∑ i, ∑ j ∈ neighborFinset A i, w i j * ‖hat_x i j t - x j t‖ ^ 2)
    let W₂ (t : ℝ) := ∑ i : Fin n, ∑ j ∈ neighborFinset A i, w i j * V₂ i j t
    have hNz_eq (t : ℝ) := norm_sqrt_sum_sq (A := A) (fun i j ↦ w i j * ‖z i j t‖ ^ 2)
      fun i j ↦ mul_nonneg (hw_nn i j) (sq_nonneg _)
    have hNν_eq (t : ℝ) := norm_sqrt_sum_sq (A := A) (fun i j ↦ w i j * ‖ν i j t‖ ^ 2)
      fun i j ↦ mul_nonneg (hw_nn i j) (sq_nonneg _)
    have hNx_eq (t : ℝ) := norm_sqrt_sum_sq (A := A) (fun i j ↦ w i j * ‖hat_x i j t - x j t‖ ^ 2)
      fun i j ↦ mul_nonneg (hw_nn i j) (sq_nonneg _)
    have hNz_norm : (fun t ↦ ‖N_z t‖) = N_z := funext fun t ↦ (hNz_eq t).1
    have hNν_norm : (fun t ↦ ‖N_ν t‖) = N_ν := funext fun t ↦ (hNν_eq t).1
    have hNx_norm : (fun t ↦ ‖N_x t‖) = N_x := funext fun t ↦ (hNx_eq t).1
    have hWobs_low : ∀ t ∈ Ici (0 : ℝ),
        (1 / 2 : ℝ) * hP.isHermitian.isSymm.minEigenvalue * ‖N_z t‖ ^ 2 ≤ W_obs t := by
      intro t _
      rw [(hNz_eq t).2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 := (observerLyapunovV_bounds hP (ν i j t) (hat_x i j t - x j t)).1
      calc (1 / 2 : ℝ) * hP.isHermitian.isSymm.minEigenvalue * (w i j * ‖z i j t‖ ^ 2)
          = w i j * ((1 / 2 : ℝ) * hP.isHermitian.isSymm.minEigenvalue * ‖z i j t‖ ^ 2) := by ring
        _ ≤ w i j * V_obs i j t := mul_le_mul_of_nonneg_left h1 (hw_nn i j)
    obtain ⟨W_obs', hWobs_deriv, hWobs_raw⟩ := schur_agg_deriv_le A w hw_nn
      (V := V_obs) (G := fun _ j t ↦ 2 * ‖P * B‖ ^ 2 * ‖χ j t‖ ^ 2)
      (μ := 1 / (4 * hP.isHermitian.isSymm.maxEigenvalue)) hVobs_d
    have hWobs_ineq : ∀ t ∈ Ici (0 : ℝ),
        W_obs' t ≤ -(1 / (4 * hP.isHermitian.isSymm.maxEigenvalue)) * W_obs t +
          (2 * ‖P * B‖ ^ 2 * (‖A‖ + (n : ℝ) * ε) ^ 2) * ‖χ_vec t‖ ^ 2 := by
      intro t ht
      have hrew : ∑ i : Fin n, ∑ j ∈ neighborFinset A i, w i j * ‖χ j t‖ ^ 2 =
          ∑ j : Fin n, (∑ i ∈ Finset.univ.filter (fun i ↦ j ∈ neighborFinset A i), w i j) *
            ‖χ j t‖ ^ 2 := by
        simp_rw [Finset.sum_mul, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter]; congr 1; ext j; simp
      have hsum_χ : ∑ i : Fin n, ∑ j ∈ neighborFinset A i, w i j * ‖χ j t‖ ^ 2 ≤
          (‖A‖ + (n : ℝ) * ε) ^ 2 * ‖χ_vec t‖ ^ 2 := by
        rw [hrew, norm_stackVec_sq, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hw_col j) (sq_nonneg _)
      have hmul : ∑ i : Fin n, ∑ j ∈ neighborFinset A i,
          w i j * (2 * ‖P * B‖ ^ 2 * ‖χ j t‖ ^ 2) ≤
          (2 * ‖P * B‖ ^ 2 * (‖A‖ + (n : ℝ) * ε) ^ 2) * ‖χ_vec t‖ ^ 2 := by
        simp_rw [mul_left_comm (w _ _) (2 * ‖P * B‖ ^ 2), ← Finset.mul_sum]
        calc 2 * ‖P * B‖ ^ 2 * ∑ i, ∑ j ∈ neighborFinset A i, w i j * ‖χ j t‖ ^ 2
            ≤ 2 * ‖P * B‖ ^ 2 * ((‖A‖ + (n : ℝ) * ε) ^ 2 * ‖χ_vec t‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_χ (by positivity)
          _ = (2 * ‖P * B‖ ^ 2 * (‖A‖ + (n : ℝ) * ε) ^ 2) * ‖χ_vec t‖ ^ 2 := by ring
      exact (hWobs_raw t ht).trans (add_le_add_right hmul _)
    have hc₁ : 0 < (1 / 2 : ℝ) * hP.isHermitian.isSymm.minEigenvalue :=
      mul_pos (by norm_num) hP.isSymm_minEigenvalue_pos
    have hμ₁ : 0 < 1 / (4 * hP.isHermitian.isSymm.maxEigenvalue) :=
      div_pos one_pos (mul_pos (by norm_num) hP.maxEigenvalue_pos)
    obtain ⟨hNz_b, -, -, -, hsup_Nz⟩ := iss_limsup_norm_le hc₁ hμ₁ (by positivity)
      hWobs_low hWobs_deriv hWobs_ineq ⟨B_χ, hBχ0, hB_χ⟩
    have hgain_z : Real.sqrt ((2 * ‖P * B‖ ^ 2 * (‖A‖ + (n : ℝ) * ε) ^ 2) /
        (((1 / 2 : ℝ) * hP.isHermitian.isSymm.minEigenvalue) *
          (1 / (4 * hP.isHermitian.isSymm.maxEigenvalue)))) =
        4 * ‖P * B‖ * Real.sqrt hP.spectralCond * (‖A‖ + (n : ℝ) * ε) := by
      have hmin := hP.isSymm_minEigenvalue_pos.ne'
      have hmax := hP.maxEigenvalue_pos.ne'
      rw [show (2 * ‖P * B‖ ^ 2 * (‖A‖ + (n : ℝ) * ε) ^ 2) /
          (((1 / 2 : ℝ) * hP.isHermitian.isSymm.minEigenvalue) *
            (1 / (4 * hP.isHermitian.isSymm.maxEigenvalue))) =
          (4 * ‖P * B‖ * (‖A‖ + (n : ℝ) * ε)) ^ 2 * hP.spectralCond by
        rw [Matrix.PosDef.spectralCond_def]; field_simp [hmin, hmax]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    have hsup_Nz_le : Filter.limsup N_z atTop ≤ (γ / 2) * (‖A‖ + (n : ℝ) * ε) * L_χ := by
      rw [hNz_norm, hgain_z] at hsup_Nz
      have hcoeff : 4 * ‖P * B‖ * Real.sqrt hP.spectralCond ≤ γ / 2 := by linarith
      refine hsup_Nz.trans ?_
      calc 4 * ‖P * B‖ * Real.sqrt hP.spectralCond * (‖A‖ + (n : ℝ) * ε) * L_χ
          ≤ (γ / 2) * ((‖A‖ + (n : ℝ) * ε) * L_χ) := by
            rw [mul_assoc (4 * ‖P * B‖ * Real.sqrt hP.spectralCond)]
            exact mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (by positivity) hLχ_nn)
        _ = (γ / 2) * (‖A‖ + (n : ℝ) * ε) * L_χ := by ring
    have hNz_b' : IsBoundedUnder (· ≤ ·) atTop N_z := by rwa [← hNz_norm]
    have hsup_Nν_le : Filter.limsup N_ν atTop ≤ (γ / 2) * (‖A‖ + (n : ℝ) * ε) * L_χ := by
      refine (limsup_mono_of_eventually_le (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hNz_b'
        (Eventually.of_forall fun t ↦ Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn i j)))).trans
        hsup_Nz_le
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (norm_fst_le_norm_pairVec (ν i j t) (hat_x i j t - x j t))
    have hW₂_low : ∀ t ∈ Ici (0 : ℝ), (1 / 2 : ℝ) * ‖N_x t‖ ^ 2 ≤ W₂ t := fun t _ ↦ by
      rw [(hNx_eq t).2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ le_of_eq (by dsimp [V₂]; ring)
    obtain ⟨W₂', hW₂_deriv, hW₂_raw⟩ := schur_agg_deriv_le A w hw_nn
      (V := fun i j t ↦ (1 / 2 : ℝ) * ‖hat_x i j t - x j t‖ ^ 2)
      (G := fun i j t ↦ (1 / 4 : ℝ) * ‖ν i j t‖ ^ 2) (μ := 2 * (β - θ ^ 2 * α ^ 2))
      fun i j hj ↦ let ⟨V', hd, hle⟩ := hV₂_d i j hj
        ⟨V', hd, fun t ht ↦ (hle t ht).trans_eq (by dsimp [ν]; ring)⟩
    have hW₂_ineq : ∀ t ∈ Ici (0 : ℝ),
        W₂' t ≤ -(2 * (β - θ ^ 2 * α ^ 2)) * W₂ t + (1 / 4 : ℝ) * ‖N_ν t‖ ^ 2 := fun t ht ↦ by
      refine (hW₂_raw t ht).trans_eq ?_
      rw [(hNν_eq t).2]
      congr 1
      simp_rw [mul_left_comm (w _ _) (1 / 4 : ℝ), ← Finset.mul_sum]
    have hNν_bdd : ∃ B_ν ≥ 0, ∀ t ∈ Ici (0 : ℝ), ‖N_ν t‖ ≤ B_ν := by
      let S_w := ∑ i : Fin n, ∑ j ∈ neighborFinset A i, w i j
      have hS_w : 0 ≤ S_w := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hw_nn i j
      refine ⟨Real.sqrt (S_w * C_ν), Real.sqrt_nonneg _, fun t ht ↦
        le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)⟩
      rw [(hNν_eq t).2, Real.sq_sqrt (mul_nonneg hS_w hCν)]
      calc ∑ i : Fin n, ∑ j ∈ neighborFinset A i, w i j * ‖ν i j t‖ ^ 2
          ≤ ∑ i : Fin n, ∑ j ∈ neighborFinset A i, w i j * C_ν := Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hν_bdd i j hj t ht) (hw_nn i j)
        _ = S_w * C_ν := by simp_rw [← Finset.sum_mul, S_w]
    have hμ₂ : 0 < 2 * (β - θ ^ 2 * α ^ 2) := by linarith [show 0 ≤ b_K ^ 2 / 4 by positivity]
    obtain ⟨hNx_b, -, hNν_b, -, hsup_Nx⟩ := iss_limsup_norm_le (c₁ := (1 / 2 : ℝ))
      (μ := 2 * (β - θ ^ 2 * α ^ 2)) (C := (1 / 4 : ℝ)) (by norm_num) hμ₂ (by norm_num)
      hW₂_low hW₂_deriv hW₂_ineq hNν_bdd
    have hNx_b' : IsBoundedUnder (· ≤ ·) atTop N_x := by rwa [← hNx_norm]
    have hNν_b' : IsBoundedUnder (· ≤ ·) atTop N_ν := by rwa [← hNν_norm]
    have hNν_sup_nn : 0 ≤ Filter.limsup N_ν atTop :=
      limsup_nonneg_of_eventually_nonneg (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hNν_b'
    have hgain_x :
        Real.sqrt ((1 / 4 : ℝ) / ((1 / 2 : ℝ) * (2 * (β - θ ^ 2 * α ^ 2)))) ≤ 1 / b_K := by
      have hfrac : 1 / (4 * (β - θ ^ 2 * α ^ 2)) ≤ (1 / b_K) ^ 2 :=
        _root_.one_div_pow b_K 2 ▸ one_div_le_one_div_of_le (sq_pos_of_pos hbK_pos) (by linarith)
      rw [show (1 / 4 : ℝ) / ((1 / 2 : ℝ) * (2 * (β - θ ^ 2 * α ^ 2))) =
          1 / (4 * (β - θ ^ 2 * α ^ 2)) by field_simp [(by linarith : β - θ ^ 2 * α ^ 2 ≠ 0)]]
      exact (Real.sqrt_le_sqrt hfrac).trans_eq (Real.sqrt_sq (one_div_nonneg.mpr hbK_pos.le))
    have hsup_Nx_le : Filter.limsup N_x atTop ≤ (1 / b_K) * Filter.limsup N_ν atTop := by
      rw [hNx_norm, hNν_norm] at hsup_Nx
      exact hsup_Nx.trans (mul_le_mul_of_nonneg_right hgain_x hNν_sup_nn)
    have hϕ_pw : ∀ t ∈ Ici (0 : ℝ), ‖ϕ_vec t‖ ≤ N_ν t + b_K * N_x t := fun t ht ↦ by
      let u₁ : Fin n → EuclideanSpace ℝ (Fin p) :=
        fun i ↦ ∑ j ∈ neighborFinset A i, A i j • ν i j t
      let u₂ : Fin n → EuclideanSpace ℝ (Fin p) :=
        fun i ↦ ∑ j ∈ neighborFinset A i,
          A i j • observerGainK K_o f (hat_x i j t) (hat_x i j t - x j t)
      have hsplit : ϕ_vec t = stackVec (Fin n) p u₁ + stackVec (Fin n) p u₂ := by
        rw [← map_add (stackVec (Fin n) p) u₁ u₂]
        refine congrArg (stackVec (Fin n) p) (funext fun i ↦ ?_)
        change cumulError A (fun k ↦ σ k t) (fun i' j' ↦ hat_σ i' j' t) i = u₁ i + u₂ i
        rw [cumulError_def, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← smul_add]; congr 1; simp only [ν, observerNu_apply]; abel
      have hu₁ : ‖stackVec (Fin n) p u₁‖ ≤ N_ν t := by
        refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
        rw [norm_stackVec_sq, ← congrFun hNν_norm t, (hNν_eq t).2]
        exact Finset.sum_le_sum fun i _ ↦ hw_row i (fun j ↦ ν i j t)
      have hu₂ : ‖stackVec (Fin n) p u₂‖ ≤ b_K * N_x t := by
        refine le_of_sq_le_sq ?_ (mul_nonneg hbK_pos.le (Real.sqrt_nonneg _))
        rw [norm_stackVec_sq, mul_pow, ← congrFun hNx_norm t, (hNx_eq t).2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ (hw_row i _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hKxt : ‖observerGainK K_o f (hat_x i j t) (hat_x i j t - x j t)‖ ≤
            b_K * ‖hat_x i j t - x j t‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hK_bnd i j hj t ht) (norm_nonneg _))
        calc w i j * ‖observerGainK K_o f (hat_x i j t) (hat_x i j t - x j t)‖ ^ 2
            ≤ w i j * (b_K * ‖hat_x i j t - x j t‖) ^ 2 :=
              mul_le_mul_of_nonneg_left
                ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hKxt) (hw_nn i j)
          _ = b_K ^ 2 * (w i j * ‖hat_x i j t - x j t‖ ^ 2) := by ring
      exact (hsplit ▸ norm_add_le _ _).trans (add_le_add hu₁ hu₂)
    have hbKx_b : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ b_K * N_x t) :=
      let ⟨M, hM⟩ := hNx_b'; ⟨b_K * M, eventually_map.mpr
        ((eventually_map.mp hM).mono fun _ h ↦ mul_le_mul_of_nonneg_left h hbK_pos.le)⟩
    have hsum_b : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ N_ν t + b_K * N_x t) :=
      let ⟨M₁, hM₁⟩ := hNν_b'; let ⟨M₂, hM₂⟩ := hbKx_b
      ⟨M₁ + M₂, eventually_map.mpr ((eventually_map.mp hM₁).mp
        ((eventually_map.mp hM₂).mono fun _ h₂ h₁ ↦ add_le_add h₁ h₂))⟩
    have hsup_ϕ_eps : Filter.limsup (fun t ↦ ‖ϕ_vec t‖) atTop ≤
        γ * (‖A‖ + (n : ℝ) * ε) * L_χ := by
      calc Filter.limsup (fun t ↦ ‖ϕ_vec t‖) atTop
          ≤ Filter.limsup (fun t ↦ N_ν t + b_K * N_x t) atTop :=
            limsup_mono_of_eventually_le (Eventually.of_forall fun _ ↦ norm_nonneg _)
              hsum_b ((eventually_ge_atTop (0 : ℝ)).mono hϕ_pw)
        _ ≤ Filter.limsup N_ν atTop + Filter.limsup (fun t ↦ b_K * N_x t) atTop :=
            limsup_add_le_of_bdd (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hNν_b'
              (Eventually.of_forall fun _ ↦ mul_nonneg hbK_pos.le (Real.sqrt_nonneg _)) hbKx_b
        _ = Filter.limsup N_ν atTop + b_K * Filter.limsup N_x atTop := by
            rw [limsup_const_mul_nonneg hbK_pos.le (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
              hNx_b']
        _ ≤ Filter.limsup N_ν atTop + b_K * ((1 / b_K) * Filter.limsup N_ν atTop) := by gcongr
        _ = 2 * Filter.limsup N_ν atTop := by field_simp [hbK_pos.ne']; ring
        _ ≤ 2 * ((γ / 2) * (‖A‖ + (n : ℝ) * ε) * L_χ) := by gcongr
        _ = γ * (‖A‖ + (n : ℝ) * ε) * L_χ := by ring
    have hdel : γ * ((n : ℝ) * ε) * L_χ ≤ δ := by
      have hn1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hL1 : L_χ / (L_χ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hprod : ((n : ℝ) / ((n : ℝ) + 1)) * (L_χ / (L_χ + 1)) ≤ 1 :=
        (mul_le_mul hn1 hL1 (by positivity) zero_le_one).trans_eq (mul_one 1)
      rw [show γ * ((n : ℝ) * ε) * L_χ = δ * (((n : ℝ) / ((n : ℝ) + 1)) * (L_χ / (L_χ + 1))) by
        dsimp [ε]; field_simp [hγ.ne', (by positivity : (n : ℝ) + 1 ≠ 0),
          (by positivity : L_χ + 1 ≠ 0)]]
      nlinarith [mul_le_mul_of_nonneg_left hprod hδ.le]
    calc Filter.limsup (fun t ↦ ‖ϕ_vec t‖) atTop
        ≤ γ * (‖A‖ + (n : ℝ) * ε) * L_χ := hsup_ϕ_eps
      _ = γ * ‖A‖ * L_χ + γ * ((n : ℝ) * ε) * L_χ := by ring
      _ ≤ γ * ‖A‖ * L_χ + δ := by linarith
  · have : IsEmpty (Fin p) := not_nonempty_iff.mp hp
    have hϕ0 : ∀ t, ‖ϕ_vec t‖ = 0 := fun t ↦ by rw [Subsingleton.elim (ϕ_vec t) 0, norm_zero]
    rw [show (fun t ↦ ‖ϕ_vec t‖) = fun _ ↦ (0 : ℝ) from funext hϕ0, Filter.limsup_const]
    exact mul_nonneg (mul_nonneg hγ.le (norm_nonneg _)) hLχ_nn

/-! ### 2. Section V Synchronization Theorems -/

/-- Closed-loop synchronization of a frequency-modulated multi-agent system with explicit uniform
observer injections `observerMu` and `observerKappa`: under spanning-tree connectivity, bounded
persistently exciting oscillator states $\underline\alpha \le \|x_i(t)\| \le \bar\alpha$, Hurwitz
stability of $A_\zeta$, the small-gain condition
$\gamma \|A\| \|M\| (\|L U\| \gamma_\zeta + 1) < 1$, and a Lyapunov observer solution $(K_o, P)$
with $\|P B\| \sqrt{\varpi(P)} < \min(\gamma / 8, \gamma / \sqrt{8 n})$, there exists a uniform
observer gain parameter $\beta$ guaranteeing both state synchronization and frequency
synchronization for all initial conditions in the $(b_\zeta, b_o)$-ball. -/
theorem exists_synchronizing_observer_explicit {n p m q : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    {A : Matrix (Fin n) (Fin n) ℝ} (M : Matrix (Fin m) (Fin p) ℝ)
    (hA : IsNetworkAdjacency A) (htree : HasDirectedSpanningTree A)
    (hf_diff : ContDiff ℝ 1 f) (hf_ne : ∀ v, v ≠ 0 → f v ≠ 0)
    (hHurwitz : (consensusMatrix S B M (laplacianH hA htree)).IsHurwitzStable)
    {γ α_low α_high b_o b_ζ : ℝ} (hγ : 0 < γ)
    (hSG : γ * (‖A‖ * ‖M‖ * (‖A.outLaplacian * laplacianU hA htree‖ *
      consensusGainZeta (laplacianW hA htree) B M hHurwitz + 1)) < 1)
    {K_o : Matrix (Fin p) (Fin 1) ℝ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosDef) (hLyap : P * (S - K_o * E) + (S - K_o * E)ᵀ * P = -1)
    (hCond : ‖P * B‖ * Real.sqrt hP.spectralCond <
      min (γ / 8) (γ / Real.sqrt (8 * (n : ℝ))))
    (hα_low : 0 < α_low) (hα_high : α_low ≤ α_high) (hb_o : 0 < b_o) (hb_ζ : 0 < b_ζ) :
    ∃ β : ℝ, ∀ (σ : Fin n → ℝ → EuclideanSpace ℝ (Fin p))
      (x : Fin n → ℝ → EuclideanSpace ℝ (Fin q))
      (hat_σ : Fin n → Fin n → ℝ → EuclideanSpace ℝ (Fin p))
      (hat_x : Fin n → Fin n → ℝ → EuclideanSpace ℝ (Fin q)),
      IsClosedLoopFMSystem S B E ω_c f f_o A M
        (observerMu S E ω_c K_o f f_o β) (observerKappa E ω_c K_o f β) σ x hat_σ hat_x →
      (∀ i : Fin n, ∀ t ∈ Ici (0 : ℝ), α_low ≤ ‖x i t‖ ∧ ‖x i t‖ ≤ α_high) →
      ‖(laplacianW hA htree ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin
        (stackVec (Fin n) p (fun i ↦ σ i 0))‖ ≤ b_ζ →
      (∀ i : Fin n, ∀ j ∈ neighborFinset A i, ‖hat_σ i j 0 - σ j 0‖ ≤ b_o) →
      AchievesStateSync σ ∧ AchievesFreqSync E ω_c σ := by
  classical
  obtain ⟨α, θ, b_x, b_K, -, -, hbx_pos, hbK_pos, hbx_le, hAnn₁, hAnn₂⟩ :=
    exists_observer_annulus_bounds hf_diff hf_ne hα_low hα_high E K_o P
  have hn_pos : 0 < n := pos_of_hasDirectedSpanningTree htree
  have hspec := laplacianHDecomposition_spec hA htree
  let W := laplacianW hA htree; let U := laplacianU hA htree
  have hHurwitz' : (consensusMatrix S B M (W * A.outLaplacian * U)).IsHurwitzStable := by
    simpa [laplacianH_def] using hHurwitz
  let hQ' := hurwitzLyapunovMatrix_posDef hHurwitz'
  let γ_ζ' := consensusGainZeta W B M hHurwitz'
  have hγζ_eq : γ_ζ' = consensusGainZeta W B M hHurwitz := by
    simp only [γ_ζ', consensusGainZeta_def, laplacianH_def]
  have hcondP_nn : 0 ≤ hP.spectralCond := by
    by_cases hp : Nonempty (Fin p)
    · exact (lt_of_lt_of_le zero_lt_one hP.one_le_spectralCond).le
    · have : IsEmpty (Fin p) := not_nonempty_iff.mp hp
      rw [Matrix.PosDef.spectralCond_def, Matrix.IsSymm.maxEigenvalue_def,
        Matrix.IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sSup_empty, Real.sInf_empty,
        zero_div]
  have hcondQ_nn : 0 ≤ hQ'.spectralCond := by
    by_cases hnp : Nonempty (Fin (n - 1) × Fin p)
    · exact (lt_of_lt_of_le zero_lt_one hQ'.one_le_spectralCond).le
    · have : IsEmpty (Fin (n - 1) × Fin p) := not_nonempty_iff.mp hnp
      rw [Matrix.PosDef.spectralCond_def, Matrix.IsSymm.maxEigenvalue_def,
        Matrix.IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sSup_empty, Real.sInf_empty,
        zero_div]
  let a_sum : Fin n → ℝ := fun i ↦ ∑ j ∈ neighborFinset A i, A i j
  let a_ones : ℝ := ‖A.toEuclideanLin (onesEuclid n)‖
  let c_i : Fin n → ℝ := fun i ↦
    ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ * a_ones * γ_ζ' + ‖M‖ * a_sum i
  let π_a : Fin n → ℝ := fun i ↦
    ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ * Real.sqrt hQ'.spectralCond * b_ζ +
      c_i i * (Real.sqrt hP.spectralCond * b_o + b_x * b_K)
  let π_b : Fin n → ℝ := fun i ↦
    1 - c_i i * (Real.sqrt 8 * ‖P * B‖ * Real.sqrt hP.spectralCond)
  have hci_nn (i : Fin n) : 0 ≤ c_i i := by
    have := consensusGainZeta_nonneg W B M hHurwitz'
    have := sum_neighborFinset_nonneg hA i
    positivity
  have hπa_nn (i : Fin n) : 0 ≤ π_a i := by
    have := hci_nn i; have := hb_ζ.le; have := hb_o.le; positivity
  have hπb_pos (i : Fin n) : 0 < π_b i := by
    have hrow := l2_opNorm_rowMatrix_le (A.outLaplacian * U) i
    have hasum := (sum_neighborFinset_le_norm_ones hA i).1
    have haones := (sum_neighborFinset_le_norm_ones hA i).2
    have hγζ := consensusGainZeta_nonneg W B M hHurwitz'
    have hci_le : c_i i ≤ Real.sqrt n * (‖A‖ * ‖M‖ * (‖A.outLaplacian * U‖ * γ_ζ' + 1)) := by
      have h1 : ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ * a_ones * γ_ζ' ≤
          ‖A.outLaplacian * U‖ * ‖M‖ * a_ones * γ_ζ' :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hrow (norm_nonneg _)) (norm_nonneg _)) hγζ
      have h2 : ‖M‖ * a_sum i ≤ ‖M‖ * a_ones := mul_le_mul_of_nonneg_left hasum (norm_nonneg _)
      calc c_i i ≤ ‖A.outLaplacian * U‖ * ‖M‖ * a_ones * γ_ζ' + ‖M‖ * a_ones := add_le_add h1 h2
        _ = a_ones * (‖M‖ * (‖A.outLaplacian * U‖ * γ_ζ' + 1)) := by ring
        _ ≤ (Real.sqrt n * ‖A‖) * (‖M‖ * (‖A.outLaplacian * U‖ * γ_ζ' + 1)) :=
            mul_le_mul_of_nonneg_right haones (by positivity)
        _ = Real.sqrt n * (‖A‖ * ‖M‖ * (‖A.outLaplacian * U‖ * γ_ζ' + 1)) := by ring
    let g := Real.sqrt 8 * ‖P * B‖ * Real.sqrt hP.spectralCond
    have hsq8n : Real.sqrt (8 * (n : ℝ)) = Real.sqrt 8 * Real.sqrt n :=
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8) n
    have h8n_pos : 0 < Real.sqrt (8 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hg_lt : Real.sqrt n * g < γ := by
      have hmul := (lt_div_iff₀ h8n_pos).mp (lt_of_lt_of_le hCond (min_le_right _ _))
      rwa [hsq8n, show ‖P * B‖ * Real.sqrt hP.spectralCond * (Real.sqrt 8 * Real.sqrt n) =
        Real.sqrt n * g from by dsimp [g]; ring] at hmul
    have hprod : c_i i * g < 1 := by
      calc c_i i * g
          ≤ Real.sqrt n * (‖A‖ * ‖M‖ * (‖A.outLaplacian * U‖ * γ_ζ' + 1)) * g :=
            mul_le_mul_of_nonneg_right hci_le (by positivity)
        _ = (Real.sqrt n * g) * (‖A‖ * ‖M‖ * (‖A.outLaplacian * U‖ * γ_ζ' + 1)) := by ring
        _ ≤ γ * (‖A‖ * ‖M‖ * (‖A.outLaplacian * U‖ * γ_ζ' + 1)) :=
            mul_le_mul_of_nonneg_right hg_lt.le (by positivity)
        _ < 1 := by rwa [hγζ_eq]
    dsimp [π_b]; linarith
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  let b_χ : ℝ := 1 + Finset.univ.sup' hne fun i ↦ π_a i / π_b i
  have hb_χ_pos : 0 < b_χ := by
    have h0 : 0 ≤ π_a ⟨0, hn_pos⟩ / π_b ⟨0, hn_pos⟩ := div_nonneg (hπa_nn _) (hπb_pos _).le
    have hle := Finset.le_sup' (fun i ↦ π_a i / π_b i) (Finset.mem_univ ⟨0, hn_pos⟩)
    dsimp [b_χ]; linarith
  have hπ_lt (i : Fin n) : π_a i + (1 - π_b i) * b_χ < b_χ := by
    have hle := Finset.le_sup' (fun k ↦ π_a k / π_b k) (Finset.mem_univ i)
    have hmul := (div_lt_iff₀ (hπb_pos i)).mp (by dsimp [b_χ]; linarith : π_a i / π_b i < b_χ)
    linarith
  let C_ν : ℝ := hP.spectralCond * b_o ^ 2 + 8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond
  let b_σ : ℝ := Real.sqrt C_ν + b_x * b_K
  have hCν_nn : 0 ≤ C_ν := by positivity
  have hbσ_pos : 0 < b_σ :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (mul_pos hbx_pos hbK_pos)
  let β : ℝ := observerBeta hP B α θ b_x b_K b_o b_χ
  refine ⟨β, fun σ x hat_σ hat_x hCL hx_ann hζ0 hσ0 ↦ ?_⟩
  rw [isClosedLoopFMSystem_def] at hCL
  rcases hCL with ⟨hOsc_all, hObs_all⟩
  let χ : Fin n → ℝ → EuclideanSpace ℝ (Fin m) :=
    fun i t ↦ distributedControl M A (fun k ↦ σ k t) (fun i' j' ↦ hat_σ i' j' t) i
  let ϕ : Fin n → ℝ → EuclideanSpace ℝ (Fin p) :=
    fun i t ↦ cumulError A (fun k ↦ σ k t) (fun i' j' ↦ hat_σ i' j' t) i
  have hχ_eq : ∀ i : Fin n, ∀ t ∈ Ici (0 : ℝ),
      χ i t = idealControl M A (fun k ↦ σ k t) i + M.toEuclideanLin (ϕ i t) :=
    fun i t _ ↦ distributedControl_eq_ideal_add_perturbation M A _ _ i
  have hσ_d : ∀ i : Fin n, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (σ i) (S.toEuclideanLin (σ i t) + B.toEuclideanLin (χ i t)) (Ici 0) t :=
    fun i t ht ↦ (isFMOscillator_iff.mp (hOsc_all i)).1 t ht
  have hbσ_le : b_σ ≤ Real.sqrt hP.spectralCond * b_o + b_x * b_K +
      Real.sqrt 8 * ‖P * B‖ * Real.sqrt hP.spectralCond * b_χ := by
    have hsq : C_ν = (Real.sqrt hP.spectralCond * b_o) ^ 2 +
        (Real.sqrt 8 * ‖P * B‖ * Real.sqrt hP.spectralCond * b_χ) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt hcondP_nn,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
      dsimp [C_ν]; ring
    have hrt := sqrt_add_sq_le (mul_nonneg (Real.sqrt_nonneg hP.spectralCond) hb_o.le)
      (by positivity : 0 ≤ Real.sqrt 8 * ‖P * B‖ * Real.sqrt hP.spectralCond * b_χ)
    rw [← hsq] at hrt; dsimp [b_σ]; linarith
  have hchi_on_Icc (T : ℝ) (hT : 0 ≤ T)
      (hbnd : ∀ s ∈ Icc (0 : ℝ) T, ∀ i : Fin n, ∀ j ∈ neighborFinset A i,
        ‖hat_σ i j s - σ j s‖ ≤ b_σ) :
      ∀ s ∈ Icc (0 : ℝ) T, ∀ i : Fin n, ‖χ i s‖ ≤ b_χ := by
    have hbσ_nn : 0 ≤ b_σ := by positivity
    have hcon := consensus_finite_horizon_bound hA hspec.1 hHurwitz' hχ_eq hσ_d hT
      (mul_nonneg (norm_nonneg _) hbσ_nn)
      (fun s hs ↦ norm_stackVec_cumulError_le hA hbσ_nn (hbnd s hs))
    intro s hs i
    have hχi := (hcon s hs).2.2 i
    have hϕi : ‖ϕ i s‖ ≤ a_sum i * b_σ := norm_cumulError_le hA (hbnd s hs i)
    have h1 : ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ * Real.sqrt hQ'.spectralCond *
        ‖(W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin
          (stackVec (Fin n) p (fun k ↦ σ k 0))‖ ≤
        ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ * Real.sqrt hQ'.spectralCond * b_ζ := by
      gcongr
    have h2 : ‖M‖ * ‖ϕ i s‖ ≤ ‖M‖ * (a_sum i * b_σ) := mul_le_mul_of_nonneg_left hϕi (norm_nonneg _)
    have h3 : c_i i * b_σ ≤ c_i i * (Real.sqrt hP.spectralCond * b_o + b_x * b_K +
        Real.sqrt 8 * ‖P * B‖ * Real.sqrt hP.spectralCond * b_χ) :=
      mul_le_mul_of_nonneg_left hbσ_le (hci_nn i)
    have hstep1 : ‖χ i s‖ ≤ ‖rowMatrix (A.outLaplacian * U) i‖ * ‖M‖ *
        Real.sqrt hQ'.spectralCond * b_ζ + c_i i * b_σ := by
      dsimp [c_i]; linarith
    have hstep2 : ‖χ i s‖ ≤ π_a i + (1 - π_b i) * b_χ := by
      dsimp [π_a, π_b]; linarith
    exact hstep2.trans (hπ_lt i).le
  have hσ_global : ∀ i : Fin n, ∀ j ∈ neighborFinset A i, ∀ t ∈ Ici (0 : ℝ),
      ‖hat_σ i j t - σ j t‖ < b_σ := by
    by_cases hp : Nonempty (Fin p)
    · by_contra! hnot
      obtain ⟨i₀, j₀, hj₀, t₀, ht₀, hge₀⟩ := hnot
      let S_bad : Set ℝ :=
        {s ∈ Ici (0 : ℝ) | ∃ i : Fin n, ∃ j ∈ neighborFinset A i, b_σ ≤ ‖hat_σ i j s - σ j s‖}
      have hcont (i j : Fin n) (hj : j ∈ neighborFinset A i) :
          ContinuousOn (fun s ↦ hat_σ i j s - σ j s) (Ici 0) := fun s hs ↦
        (((isFrequencyObserver_iff.mp (hObs_all i j hj)).2.1 s hs).continuousWithinAt).sub
          (((isFMOscillator_iff.mp (hOsc_all j)).1 s hs).continuousWithinAt)
      have hS_closed : IsClosed S_bad := by
        rw [show S_bad = ⋃ i : Fin n, ⋃ j ∈ neighborFinset A i,
            (Ici (0 : ℝ) ∩ (fun s ↦ ‖hat_σ i j s - σ j s‖) ⁻¹' Ici b_σ) by ext s; simp [S_bad]]
        exact isClosed_iUnion_of_finite fun i ↦ (neighborFinset A i).finite_toSet.isClosed_biUnion
          fun j hj ↦ (hcont i j hj).norm.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
      let T := sInf S_bad
      have hT_mem : T ∈ S_bad :=
        hS_closed.csInf_mem ⟨t₀, ht₀, i₀, j₀, hj₀, hge₀⟩ ⟨0, fun _ hs ↦ hs.1⟩
      have hbo_lt : b_o < b_σ := by
        have h1 : b_o ^ 2 ≤ C_ν := by
          have := hP.one_le_spectralCond
          have : 0 ≤ 8 * ‖P * B‖ ^ 2 * b_χ ^ 2 * hP.spectralCond := by positivity
          dsimp [C_ν]; nlinarith [sq_nonneg b_o]
        have h2 := le_of_sq_le_sq (h1.trans_eq (Real.sq_sqrt hCν_nn).symm) (Real.sqrt_nonneg _)
        have hbxK : 0 < b_x * b_K := mul_pos hbx_pos hbK_pos
        dsimp [b_σ]; linarith
      have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun h0 ↦ by
        obtain ⟨i₁, j₁, hj₁, hge₁⟩ := hT_mem.2; rw [← h0] at hge₁; linarith [hσ0 i₁ j₁ hj₁]
      have hlt_left : ∀ s ∈ Ico (0 : ℝ) T, ∀ i : Fin n, ∀ j ∈ neighborFinset A i,
          ‖hat_σ i j s - σ j s‖ < b_σ := fun s hs i j hj ↦ by
        by_contra hbad
        exact (not_le_of_gt hs.2)
          (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hs.1, i, j, hj, not_lt.mp hbad⟩)
      have hT_le : ∀ i : Fin n, ∀ j ∈ neighborFinset A i, ‖hat_σ i j T - σ j T‖ ≤ b_σ :=
        fun i j hj ↦ by
          have : (𝓝[Ico 0 T] T).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hT_pos]; infer_instance
          exact le_of_tendsto (((hcont i j hj).norm T hT_mem.1).mono Ico_subset_Ici_self)
            (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_left s hs i j hj).le)
      have hchi_T := hchi_on_Icc T hT_mem.1 fun s hs i j hj ↦
        hs.2.eq_or_lt.elim (fun heq ↦ heq ▸ hT_le i j hj)
          fun hlt ↦ (hlt_left s ⟨hs.1, hlt⟩ i j hj).le
      obtain ⟨i₁, j₁, hj₁, hge₁⟩ := hT_mem.2
      have htube := observer_finite_horizon_tube hf_diff hP hLyap hb_o.le hb_χ_pos.le hT_mem.1
        hbx_pos hbK_pos hbx_le hAnn₁ hAnn₂ (observerBeta_gt_tube hP B α θ b_x b_K b_o b_χ)
        (hOsc_all j₁) (hObs_all i₁ j₁ hj₁) (hx_ann j₁) (hσ0 i₁ j₁ hj₁)
        (fun s hs ↦ hchi_T s hs j₁) T ⟨hT_mem.1, le_rfl⟩
      exact absurd hge₁ (not_le_of_gt htube.2.2.2.2)
    · have : IsEmpty (Fin p) := not_nonempty_iff.mp hp
      intro i j _ t _; rw [Subsingleton.elim (hat_σ i j t - σ j t) 0, norm_zero]
      exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (mul_pos hbx_pos hbK_pos)
  have hχ_global : ∀ j : Fin n, ∀ t ∈ Ici (0 : ℝ), ‖χ j t‖ ≤ b_χ := fun j t ht ↦
    hchi_on_Icc t ht (fun s hs i j' hj' ↦ (hσ_global i j' hj' s hs.1).le) t ⟨ht, le_rfl⟩ j
  have hϕ_global : ∃ B_ϕ ≥ 0, ∀ t ∈ Ici (0 : ℝ), ‖stackVec (Fin n) p (fun i ↦ ϕ i t)‖ ≤ B_ϕ :=
    ⟨a_ones * b_σ, mul_nonneg (norm_nonneg _) (by positivity), fun t ht ↦
      norm_stackVec_cumulError_le hA (by positivity) fun i j hj ↦
        (hσ_global i j hj t ht).le⟩
  have hCond8 : ‖P * B‖ * Real.sqrt hP.spectralCond < γ / 8 :=
    lt_of_lt_of_le hCond (min_le_left _ _)
  have hObs_glob (i j : Fin n) (hj : j ∈ neighborFinset A i) :=
    observer_global_lyapunov_and_gain hf_diff hP hLyap hb_o.le hb_χ_pos.le hγ hbx_pos hbK_pos
      hbx_le hAnn₁ hAnn₂ (observerBeta_gt_tube hP B α θ b_x b_K b_o b_χ)
      (observerBeta_gt_gain hP B α θ b_x b_K b_o b_χ)
      (observerBeta_ge_composite hP B α θ b_x b_K b_o b_χ) hCond8
      (hOsc_all j) (hObs_all i j hj) (hx_ann j) (hσ0 i j hj) (hχ_global j)
  have hsg_obs := schur_weighted_observer_limsup_le hA hP hb_χ_pos.le hγ hbK_pos hCν_nn
    (observerBeta_gt_gain hP B α θ b_x b_K b_o b_χ) hCond8 hχ_global
    (fun i j hj t ht ↦ ((hObs_glob i j hj).1 t ht).2.2.1)
    (fun i j hj t ht ↦ ((hObs_glob i j hj).1 t ht).2.2.2.1)
    (fun i j hj ↦ let ⟨V', hd, hle⟩ := (hObs_glob i j hj).2.2.1; ⟨V', hd, fun t ht ↦ (hle t ht).2⟩)
    (fun i j hj ↦ (hObs_glob i j hj).2.2.2.1)
  have hsg_cons := perturbed_consensus_gain hA htree hHurwitz hχ_eq hσ_d hϕ_global
  have hsg_cond : γ * ‖A‖ * consensusGainChi A W U B M hHurwitz < 1 := by
    rw [consensusGainChi_def]; simpa only [mul_assoc] using hSG
  obtain ⟨B_ϕ, hBϕ0, hBϕ⟩ := hϕ_global
  have hϕ_tendsto : Tendsto (fun t ↦ ‖stackVec (Fin n) p (fun i ↦ ϕ i t)‖) atTop (𝓝 0) :=
    (small_gain_tendsto_zero (B₁ := B_ϕ) (B₂ := Real.sqrt n * b_χ)
      (fun t ht ↦ ⟨norm_nonneg _, hBϕ t ht⟩)
      (fun t ht ↦ ⟨norm_nonneg _, norm_stackVec_le_sqrt_mul hb_χ_pos.le fun j ↦ hχ_global j t ht⟩)
      (mul_nonneg hγ.le (norm_nonneg _)) (consensusGainChi_nonneg _ _ _ _ _ _)
      hsg_cond hsg_obs hsg_cons).1
  have hsync := (perturbed_consensus_limsup_le hA hspec.1 hHurwitz' hχ_eq hσ_d
    ⟨B_ϕ, hBϕ0, hBϕ⟩).2.2 hϕ_tendsto
  exact ⟨hsync.2, hsync.2.achievesFreqSync⟩

/-- Synchronization of a frequency-modulated multi-agent system via existential observer laws
$(\mu, \kappa)$: under spanning-tree connectivity, bounded persistently exciting oscillator states
$\underline\alpha \le \|x_i(t)\| \le \bar\alpha$, Hurwitz stability of $A_\zeta$, the small-gain
condition $\gamma \|A\| \|M\| (\|L U\| \gamma_\zeta + 1) < 1$, and a Lyapunov observer solution
$(K_o, P)$ with $\|P B\| \sqrt{\varpi(P)} < \min(\gamma / 8, \gamma / \sqrt{8 n})$, there exist
observer functions $\mu$ and $\kappa$ achieving both state synchronization and frequency
synchronization for all initial conditions in the $(b_\zeta, b_o)$-ball. -/
theorem exists_synchronizing_observer {n p m q : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    {A : Matrix (Fin n) (Fin n) ℝ} (M : Matrix (Fin m) (Fin p) ℝ)
    (hA : IsNetworkAdjacency A) (htree : HasDirectedSpanningTree A)
    (hf_diff : ContDiff ℝ 1 f) (hf_ne : ∀ v, v ≠ 0 → f v ≠ 0)
    (hHurwitz : (consensusMatrix S B M (laplacianH hA htree)).IsHurwitzStable)
    {γ α_low α_high b_o b_ζ : ℝ} (hγ : 0 < γ)
    (hSG : γ * (‖A‖ * ‖M‖ * (‖A.outLaplacian * laplacianU hA htree‖ *
      consensusGainZeta (laplacianW hA htree) B M hHurwitz + 1)) < 1)
    {K_o : Matrix (Fin p) (Fin 1) ℝ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosDef) (hLyap : P * (S - K_o * E) + (S - K_o * E)ᵀ * P = -1)
    (hCond : ‖P * B‖ * Real.sqrt hP.spectralCond <
      min (γ / 8) (γ / Real.sqrt (8 * (n : ℝ))))
    (hα_low : 0 < α_low) (hα_high : α_low ≤ α_high) (hb_o : 0 < b_o) (hb_ζ : 0 < b_ζ) :
    ∃ (μ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
          EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (κ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
          EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)),
      ∀ (σ : Fin n → ℝ → EuclideanSpace ℝ (Fin p))
        (x : Fin n → ℝ → EuclideanSpace ℝ (Fin q))
        (hat_σ : Fin n → Fin n → ℝ → EuclideanSpace ℝ (Fin p))
        (hat_x : Fin n → Fin n → ℝ → EuclideanSpace ℝ (Fin q)),
        IsClosedLoopFMSystem S B E ω_c f f_o A M μ κ σ x hat_σ hat_x →
        (∀ i : Fin n, ∀ t ∈ Ici (0 : ℝ), α_low ≤ ‖x i t‖ ∧ ‖x i t‖ ≤ α_high) →
        ‖(laplacianW hA htree ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin
          (stackVec (Fin n) p (fun i ↦ σ i 0))‖ ≤ b_ζ →
        (∀ i : Fin n, ∀ j ∈ neighborFinset A i, ‖hat_σ i j 0 - σ j 0‖ ≤ b_o) →
        AchievesStateSync σ ∧ AchievesFreqSync E ω_c σ := by
  obtain ⟨β, hβ⟩ := exists_synchronizing_observer_explicit S B E ω_c f_o M hA htree hf_diff hf_ne
    hHurwitz hγ hSG hP hLyap hCond hα_low hα_high hb_o hb_ζ
  exact ⟨observerMu S E ω_c K_o f f_o β, observerKappa E ω_c K_o f β, hβ⟩

/-- Division-form variant of synchronization via existential observer laws $(\mu, \kappa)$ when
$0 < \|A\| \|M\|$, matching the explicit gain condition
$\gamma < (\|A\| \|M\| (\|L U\| \gamma_\zeta + 1))^{-1}$. -/
theorem exists_synchronizing_observer_of_lt_inv {n p m q : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (E : Matrix (Fin 1) (Fin p) ℝ) (ω_c : ℝ)
    {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (f_o : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q))
    {A : Matrix (Fin n) (Fin n) ℝ} (M : Matrix (Fin m) (Fin p) ℝ)
    (hA : IsNetworkAdjacency A) (htree : HasDirectedSpanningTree A)
    (hf_diff : ContDiff ℝ 1 f) (hf_ne : ∀ v, v ≠ 0 → f v ≠ 0)
    (hHurwitz : (consensusMatrix S B M (laplacianH hA htree)).IsHurwitzStable)
    {γ α_low α_high b_o b_ζ : ℝ} (hγ : 0 < γ) (hAM : 0 < ‖A‖ * ‖M‖)
    (hγ_lt : γ < 1 / (‖A‖ * ‖M‖ * (‖A.outLaplacian * laplacianU hA htree‖ *
      consensusGainZeta (laplacianW hA htree) B M hHurwitz + 1)))
    {K_o : Matrix (Fin p) (Fin 1) ℝ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosDef) (hLyap : P * (S - K_o * E) + (S - K_o * E)ᵀ * P = -1)
    (hCond : ‖P * B‖ * Real.sqrt hP.spectralCond <
      min (γ / 8) (γ / Real.sqrt (8 * (n : ℝ))))
    (hα_low : 0 < α_low) (hα_high : α_low ≤ α_high) (hb_o : 0 < b_o) (hb_ζ : 0 < b_ζ) :
    ∃ (μ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
          EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (κ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) →
          EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)),
      ∀ (σ : Fin n → ℝ → EuclideanSpace ℝ (Fin p))
        (x : Fin n → ℝ → EuclideanSpace ℝ (Fin q))
        (hat_σ : Fin n → Fin n → ℝ → EuclideanSpace ℝ (Fin p))
        (hat_x : Fin n → Fin n → ℝ → EuclideanSpace ℝ (Fin q)),
        IsClosedLoopFMSystem S B E ω_c f f_o A M μ κ σ x hat_σ hat_x →
        (∀ i : Fin n, ∀ t ∈ Ici (0 : ℝ), α_low ≤ ‖x i t‖ ∧ ‖x i t‖ ≤ α_high) →
        ‖(laplacianW hA htree ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin
          (stackVec (Fin n) p (fun i ↦ σ i 0))‖ ≤ b_ζ →
        (∀ i : Fin n, ∀ j ∈ neighborFinset A i, ‖hat_σ i j 0 - σ j 0‖ ≤ b_o) →
        AchievesStateSync σ ∧ AchievesFreqSync E ω_c σ := by
  have hden : 0 < ‖A‖ * ‖M‖ * (‖A.outLaplacian * laplacianU hA htree‖ *
      consensusGainZeta (laplacianW hA htree) B M hHurwitz + 1) := by
    have := consensusGainZeta_nonneg (laplacianW hA htree) B M hHurwitz
    have h2 : 0 < ‖A.outLaplacian * laplacianU hA htree‖ *
        consensusGainZeta (laplacianW hA htree) B M hHurwitz + 1 := by positivity
    simpa only [mul_assoc] using mul_pos hAM h2
  have hSG : γ * (‖A‖ * ‖M‖ * (‖A.outLaplacian * laplacianU hA htree‖ *
      consensusGainZeta (laplacianW hA htree) B M hHurwitz + 1)) < 1 :=
    (lt_div_iff₀ hden).mp hγ_lt
  exact exists_synchronizing_observer S B E ω_c f_o M hA htree hf_diff hf_ne hHurwitz hγ hSG hP
    hLyap hCond hα_low hα_high hb_o hb_ζ

end Papers.arxiv_2108_06719
