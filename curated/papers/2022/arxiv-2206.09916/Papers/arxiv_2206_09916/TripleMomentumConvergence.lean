module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir-Salar Esteki, Hossein Moradian, and Solmaz S. Kia, "The fastest linearly converging
discrete-time average consensus using buffered information", arXiv:2206.09916 (v1),
https://arxiv.org/abs/2206.09916. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_09916.AcceleratedConsensus

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Triple Momentum and NAG-SC Accelerated Average Consensus

Formalization of the Triple Momentum ($O((1 - \sqrt{\lambda_2/\lambda_N})^{2k})$) and Nesterov
strongly convex ($O((1 - \sqrt{\lambda_2/\lambda_N})^k)$, NAG-SC) accelerated average consensus
algorithms, the strict rate hierarchy
$\rho^2 < 1 - \sqrt{\lambda_2/\lambda_N} < 1 - \lambda_2/\lambda_N$, and witnesses on $K_2$
and $P_3$ from Section V of Esteki, Moradian, and Kia, *The fastest linearly
converging discrete-time average consensus using buffered information* (`arXiv:2206.09916v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_09916`:

- **Triple Momentum**: `tmRho`, `tmAlpha`, `tmBeta`, `tmGamma`, `tmDelta`, `tmXi`, `tmY`, `tmX`,
  `tm_modal_decomposition`, `tmX_eq_consensusAvgVec_of_lapLambdaTwo_eq`,
  `exists_consensusPotential_tmX_le_of_two_le`, `exists_consensusPotential_tmX_le`, `tendsto_tmX`.
- **NAG-SC & rates**: `nagScAlpha`, `nagScBeta`, `nagScX`, `nagScY`,
  `consensusPotential_nagScX_le_shift`, `exists_consensusPotential_nagScX_le_of_two_le`,
  `exists_consensusPotential_nagScX_le`, `tendsto_nagScX`, `tmRho_sq_lt_nagSc_and_gd_rate`.
- **Witnesses**: `tmX_completeGraph_two_two`, `nagScX_completeGraph_two_two`,
  `pathGraph_three_adjMatrix_isUndirectedConnectedGraph`, `pathGraph_three_adjMatrix_lapLambdaTwo`,
  `pathGraph_three_adjMatrix_lapLambdaMax`, `pathGraph_three_rate_comparison`.

## Source correspondence

- `main.tex` (`arXiv:2206.09916v1`, Section V, lines 577–635):
  - Eqs. (18), (20a)–(20f), and Theorem V.1 (`main.tex:592-599, 611-630`): `tmRho`, `tmAlpha`,
    `tmBeta`, `tmGamma`, `tmDelta`, `tmXi`, `tmY`, `tmX`, `tm_modal_decomposition`,
    `exists_consensusPotential_tmX_le_of_two_le`, `exists_consensusPotential_tmX_le`, `tendsto_tmX`.
  - Eq. (19) (`main.tex:600-606`): `nagScAlpha`, `nagScBeta`, `nagScX`, `nagScY`,
    `consensusPotential_nagScX_le_shift`, `exists_consensusPotential_nagScX_le`, `tendsto_nagScX`,
    `tmRho_sq_lt_nagSc_and_gd_rate`.

## Formalization Notes

- In `arXiv:2206.09916v1`, Section V, line 599 (below Eq. (18)), the contraction parameter is
  printed with an inverted eigenvalue ratio $\rho = 1 - \sqrt{\lambda_N / \lambda_2}$, whereas
  lines 591 and 629 and Van Scoy et al. (2018) use $\rho = 1 - \sqrt{\lambda_2 / \lambda_N}$ (see
  `README.md#formalization-notes`). In Eqs. (20d)–(20f) (`main.tex:618-621`), $\gamma$ and
  $\delta$ are interchanged and $\mathbf{y}_{2:N}$ is written for $\mathbf{q}_{2:N}$.
-/

public section

namespace Papers.arxiv_2206_09916

open Filter Topology Matrix
open scoped Matrix InnerProductSpace

/-! ### 1. Triple Momentum (TM) Accelerated Average Consensus -/

section TripleMomentum

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- Corrected Triple Momentum contraction factor $\rho = 1 - \sqrt{\lambda_2 / \lambda_N}$. -/
noncomputable def tmRho (A : Matrix V V ℝ) : ℝ :=
  1 - Real.sqrt (lapLambdaTwo A / lapLambdaMax A)
/-- Definitional unfolding of `tmRho`. -/
lemma tmRho_def (A : Matrix V V ℝ) :
    tmRho A = 1 - Real.sqrt (lapLambdaTwo A / lapLambdaMax A) := by rw [tmRho]
/-- Triple Momentum gradient stepsize parameter $\alpha = (1 + \rho) / \lambda_N$. -/
noncomputable def tmAlpha (A : Matrix V V ℝ) : ℝ := (1 + tmRho A) / lapLambdaMax A
/-- Definitional unfolding of `tmAlpha`. -/
lemma tmAlpha_def (A : Matrix V V ℝ) : tmAlpha A = (1 + tmRho A) / lapLambdaMax A := by rw [tmAlpha]
/-- Triple Momentum state-momentum parameter $\beta = \rho^2 / (2 - \rho)$. -/
noncomputable def tmBeta (A : Matrix V V ℝ) : ℝ := tmRho A ^ 2 / (2 - tmRho A)
/-- Definitional unfolding of `tmBeta`. -/
lemma tmBeta_def (A : Matrix V V ℝ) : tmBeta A = tmRho A ^ 2 / (2 - tmRho A) := by rw [tmBeta]
/-- Triple Momentum gradient-extrapolation parameter $\gamma = \rho^2 / ((1 + \rho)(2 - \rho))$. -/
noncomputable def tmGamma (A : Matrix V V ℝ) : ℝ :=
  tmRho A ^ 2 / ((1 + tmRho A) * (2 - tmRho A))
/-- Definitional unfolding of `tmGamma`. -/
lemma tmGamma_def (A : Matrix V V ℝ) :
    tmGamma A = tmRho A ^ 2 / ((1 + tmRho A) * (2 - tmRho A)) := by rw [tmGamma]
/-- Triple Momentum output-extrapolation parameter $\delta = \rho^2 / (1 - \rho^2)$. -/
noncomputable def tmDelta (A : Matrix V V ℝ) : ℝ := tmRho A ^ 2 / (1 - tmRho A ^ 2)
/-- Definitional unfolding of `tmDelta`. -/
lemma tmDelta_def (A : Matrix V V ℝ) : tmDelta A = tmRho A ^ 2 / (1 - tmRho A ^ 2) := by
  rw [tmDelta]

/-- On a connected undirected weighted graph, `0 ≤ tmRho A`. -/
theorem tmRho_nonneg {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A) : 0 ≤ tmRho A := by
  have hmax : 0 < lapLambdaMax A :=
    lt_of_lt_of_le (lapLambdaTwo_pos hA) (lapLambdaTwo_le_lapLambdaMax A)
  rw [tmRho_def]
  linarith [show Real.sqrt (lapLambdaTwo A / lapLambdaMax A) ≤ 1 by
    simpa using Real.sqrt_le_sqrt ((div_le_one hmax).mpr (lapLambdaTwo_le_lapLambdaMax A))]

/-- On a connected undirected weighted graph, `tmRho A < 1`. -/
theorem tmRho_lt_one {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A) : tmRho A < 1 := by
  have htwo : 0 < lapLambdaTwo A := lapLambdaTwo_pos hA
  rw [tmRho_def]; linarith [Real.sqrt_pos.mpr (div_pos htwo (lt_of_lt_of_le htwo
    (lapLambdaTwo_le_lapLambdaMax A)))]

/-- On a connected undirected weighted graph, `tmRho A = 0 ↔ lapLambdaTwo A = lapLambdaMax A`. -/
theorem tmRho_eq_zero_iff {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A) :
    tmRho A = 0 ↔ lapLambdaTwo A = lapLambdaMax A := by
  have htwo : 0 < lapLambdaTwo A := lapLambdaTwo_pos hA
  have hmax : 0 < lapLambdaMax A := lt_of_lt_of_le htwo (lapLambdaTwo_le_lapLambdaMax A)
  rw [tmRho_def, sub_eq_zero, eq_comm]
  refine ⟨fun hsq ↦ ?_, fun heq ↦ by rw [heq, div_self hmax.ne', Real.sqrt_one]⟩
  have h2 := congrArg (· ^ 2) hsq
  rw [Real.sq_sqrt (div_nonneg htwo.le hmax.le), one_pow] at h2
  exact (div_eq_one_iff_eq hmax.ne').mp h2

/-- On a connected undirected weighted graph, `0 < tmRho A ↔ lapLambdaTwo A < lapLambdaMax A`. -/
theorem tmRho_pos_iff {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A) :
    0 < tmRho A ↔ lapLambdaTwo A < lapLambdaMax A := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
  simp [tmRho_nonneg hA, lapLambdaTwo_le_lapLambdaMax A, eq_comm (a := (0 : ℝ)),
    tmRho_eq_zero_iff hA]

/-- Strict positivity of `tmAlpha` on a connected undirected weighted graph. -/
theorem tmAlpha_pos {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A) : 0 < tmAlpha A :=
  div_pos (by linarith [tmRho_nonneg hA])
    (lt_of_lt_of_le (lapLambdaTwo_pos hA) (lapLambdaTwo_le_lapLambdaMax A))
/-- Nonnegativity of `tmBeta` on a connected undirected weighted graph. -/
theorem tmBeta_nonneg {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A) : 0 ≤ tmBeta A :=
  div_nonneg (sq_nonneg _) (by linarith [tmRho_lt_one hA])
/-- Nonnegativity of `tmGamma` on a connected undirected weighted graph. -/
theorem tmGamma_nonneg {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A) : 0 ≤ tmGamma A :=
  div_nonneg (sq_nonneg _)
    (mul_nonneg (by linarith [tmRho_nonneg hA]) (by linarith [tmRho_lt_one hA]))
/-- Nonnegativity of `tmDelta` on a connected undirected weighted graph. -/
theorem tmDelta_nonneg {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A) : 0 ≤ tmDelta A :=
  div_nonneg (sq_nonneg _) (by nlinarith [tmRho_nonneg hA, tmRho_lt_one hA])

/-- Internal momentum trajectory `ξ(k)` of Triple Momentum, initialized at `ξ(0) = ξ(1) = r`. -/
noncomputable def tmXi (A : Matrix V V ℝ) (r : V → ℝ) : ℕ → V → ℝ
  | 0 => r | 1 => r
  | k + 2 =>
    let yk := (1 + tmGamma A) • tmXi A r (k + 1) - tmGamma A • tmXi A r k
    (1 + tmBeta A) • tmXi A r (k + 1) - tmBeta A • tmXi A r k -
      tmAlpha A • (A.outLaplacian *ᵥ yk)
/-- Definitional unfolding of `tmXi`. -/
lemma tmXi_def (A : Matrix V V ℝ) (r : V → ℝ) (k : ℕ) :
    tmXi A r k = match k with
      | 0 => r | 1 => r
      | k + 2 =>
        let yk := (1 + tmGamma A) • tmXi A r (k + 1) - tmGamma A • tmXi A r k
        (1 + tmBeta A) • tmXi A r (k + 1) - tmBeta A • tmXi A r k -
          tmAlpha A • (A.outLaplacian *ᵥ yk) := by rcases k with _ | _ | k <;> rw [tmXi]
/-- Extrapolated gradient-evaluation trajectory `y(k) = (1 + γ) ξ(k) - γ ξ(k - 1)` of TM. -/
noncomputable def tmY (A : Matrix V V ℝ) (r : V → ℝ) (k : ℕ) : V → ℝ :=
  (1 + tmGamma A) • tmXi A r k - tmGamma A • tmXi A r (k - 1)
/-- Definitional unfolding of `tmY`. -/
lemma tmY_def (A : Matrix V V ℝ) (r : V → ℝ) (k : ℕ) :
    tmY A r k = (1 + tmGamma A) • tmXi A r k - tmGamma A • tmXi A r (k - 1) := by rw [tmY]
/-- Output agreement trajectory `x(k) = (1 + δ) ξ(k) - δ ξ(k - 1)` of Triple Momentum. -/
noncomputable def tmX (A : Matrix V V ℝ) (r : V → ℝ) (k : ℕ) : V → ℝ :=
  (1 + tmDelta A) • tmXi A r k - tmDelta A • tmXi A r (k - 1)
/-- Definitional unfolding of `tmX`. -/
lemma tmX_def (A : Matrix V V ℝ) (r : V → ℝ) (k : ℕ) :
    tmX A r k = (1 + tmDelta A) • tmXi A r k - tmDelta A • tmXi A r (k - 1) := by rw [tmX]

@[simp, grind =] lemma tmXi_zero (A : Matrix V V ℝ) (r : V → ℝ) : tmXi A r 0 = r := by rw [tmXi]
@[simp, grind =] lemma tmXi_one (A : Matrix V V ℝ) (r : V → ℝ) : tmXi A r 1 = r := by rw [tmXi]
@[simp, grind =] lemma tmY_zero (A : Matrix V V ℝ) (r : V → ℝ) : tmY A r 0 = r := by
  ext v; simp [tmY_def]; ring
@[simp, grind =] lemma tmY_one (A : Matrix V V ℝ) (r : V → ℝ) : tmY A r 1 = r := by
  ext v; simp [tmY_def]; ring
@[simp, grind =] lemma tmX_zero (A : Matrix V V ℝ) (r : V → ℝ) : tmX A r 0 = r := by
  ext v; simp [tmX_def]; ring
@[simp, grind =] lemma tmX_one (A : Matrix V V ℝ) (r : V → ℝ) : tmX A r 1 = r := by
  ext v; simp [tmX_def]; ring
@[simp, grind =] lemma tmXi_succ_succ (A : Matrix V V ℝ) (r : V → ℝ) (k : ℕ) :
    tmXi A r (k + 2) = (1 + tmBeta A) • tmXi A r (k + 1) - tmBeta A • tmXi A r k -
      tmAlpha A • (A.outLaplacian *ᵥ tmY A r (k + 1)) := by rw [tmXi, tmY_def, Nat.add_sub_cancel]

/-- Triple Momentum state update for `1 ≤ k`: `ξ(k + 1) = (1 + β) ξ(k) - β ξ(k - 1) - α L y(k)`. -/
theorem tmXi_succ_of_pos (A : Matrix V V ℝ) (r : V → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    tmXi A r (k + 1) = (1 + tmBeta A) • tmXi A r k - tmBeta A • tmXi A r (k - 1) -
      tmAlpha A • (A.outLaplacian *ᵥ tmY A r k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩; exact tmXi_succ_succ A r n

private lemma sum_tmXi_eq {A : Matrix V V ℝ} (hbal : A.IsWeightBalanced) (r : V → ℝ) :
    ∀ k : ℕ, ∑ v, tmXi A r k v = ∑ v, r v := by
  have hpair : ∀ k, (∑ v, tmXi A r k v = ∑ v, r v) ∧ (∑ v, tmXi A r (k + 1) v = ∑ v, r v) := by
    intro k; induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      simp only [tmXi_succ_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, sum_outLaplacian_mulVec_eq_zero hbal,
        mul_zero, sub_zero, ih.1, ih.2]; ring
  exact fun k ↦ (hpair k).1

/-- Consensus-average preservation for `tmXi` on any weight-balanced graph. -/
theorem consensusAvgVec_tmXi {A : Matrix V V ℝ} (hbal : A.IsWeightBalanced) (r : V → ℝ) (k : ℕ) :
    consensusAvgVec (tmXi A r k) = consensusAvgVec r := by
  ext v; rw [consensusAvgVec_apply, sum_tmXi_eq hbal, consensusAvgVec_apply]

/-- Consensus-average preservation for `tmY` on any weight-balanced graph. -/
theorem consensusAvgVec_tmY {A : Matrix V V ℝ} (hbal : A.IsWeightBalanced) (r : V → ℝ) (k : ℕ) :
    consensusAvgVec (tmY A r k) = consensusAvgVec r := by
  ext v; rw [consensusAvgVec_apply, consensusAvgVec_apply]; congr 1
  simp only [tmY_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_tmXi_eq hbal]; ring

/-- Consensus-average preservation for `tmX` on any weight-balanced graph. -/
theorem consensusAvgVec_tmX {A : Matrix V V ℝ} (hbal : A.IsWeightBalanced) (r : V → ℝ) (k : ℕ) :
    consensusAvgVec (tmX A r k) = consensusAvgVec r := by
  ext v; rw [consensusAvgVec_apply, consensusAvgVec_apply]; congr 1
  simp only [tmX_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_tmXi_eq hbal]; ring

/-- Modal decoupling of Triple Momentum in `consensusEigenbasis`: mode `0` stays at `r ⬝ᵥ v_0`,
while higher modes satisfy the scalar TM recurrence (`tmY` = `q_{2:N}`, `tmX` = `p_{2:N}`). -/
theorem tm_modal_decomposition {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A)
    (r : V → ℝ) :
    let v0 : V → ℝ := ⇑(consensusEigenbasis A hA ⟨0, Fintype.card_pos⟩)
    (∀ k, tmXi A r k ⬝ᵥ v0 = r ⬝ᵥ v0 ∧ tmY A r k ⬝ᵥ v0 = r ⬝ᵥ v0 ∧ tmX A r k ⬝ᵥ v0 = r ⬝ᵥ v0) ∧
    (∀ m : Fin (Fintype.card V - 1),
      let idx : Fin (Fintype.card V) := ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩
      let vm : V → ℝ := ⇑(consensusEigenbasis A hA idx)
      let lam : ℝ := ascOutLapEigenvalues A idx
      (lapLambdaTwo A ≤ lam ∧ lam ≤ lapLambdaMax A) ∧
      (∀ k, 1 ≤ k → tmXi A r (k + 1) ⬝ᵥ vm =
        (1 + tmBeta A) * (tmXi A r k ⬝ᵥ vm) - tmBeta A * (tmXi A r (k - 1) ⬝ᵥ vm) -
          tmAlpha A * lam * (tmY A r k ⬝ᵥ vm)) ∧
      (∀ k, tmY A r k ⬝ᵥ vm =
        (1 + tmGamma A) * (tmXi A r k ⬝ᵥ vm) - tmGamma A * (tmXi A r (k - 1) ⬝ᵥ vm)) ∧
      (∀ k, tmX A r k ⬝ᵥ vm =
        (1 + tmDelta A) * (tmXi A r k ⬝ᵥ vm) - tmDelta A * (tmXi A r (k - 1) ⬝ᵥ vm))) := by
  intro v0
  have hv0 : ∀ z : V → ℝ, consensusAvgVec z = consensusAvgVec r → z ⬝ᵥ v0 = r ⬝ᵥ v0 :=
    fun z hz ↦ by
      have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have h := congr_fun hz (Classical.arbitrary V)
      simp only [consensusAvgVec_apply, div_left_inj₀ hne] at h
      simp only [v0, dotProduct, consensusEigenbasis_zero_apply, ← Finset.sum_mul, h]
  refine ⟨fun k ↦ ⟨hv0 _ (consensusAvgVec_tmXi hA.isWeightBalanced r k),
    hv0 _ (consensusAvgVec_tmY hA.isWeightBalanced r k),
    hv0 _ (consensusAvgVec_tmX hA.isWeightBalanced r k)⟩, fun m ↦ ?_⟩
  intro idx vm lam
  refine ⟨ascOutLapEigenvalues_mem_Icc A (Nat.succ_pos m.val), fun k hk ↦ ?_, fun k ↦ ?_,
    fun k ↦ ?_⟩
  · rw [tmXi_succ_of_pos A r hk, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, dotProduct_outLaplacian_comm hA.symm,
      outLaplacian_mulVec_consensusEigenbasis A hA idx, dotProduct_smul]
    simp only [smul_eq_mul]; ring
  · rw [tmY_def, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  · rw [tmX_def, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]

/-- Exact finite-step consensus when `lapLambdaTwo A = lapLambdaMax A` (`tmRho = 0`): for all
`2 ≤ k`, `tmX` equals `consensusAvgVec r`. -/
theorem tmX_eq_consensusAvgVec_of_lapLambdaTwo_eq {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (hEq : lapLambdaTwo A = lapLambdaMax A)
    (r : V → ℝ) {k : ℕ} (hk : 2 ≤ k) : tmX A r k = consensusAvgVec r := by
  have hrho : tmRho A = 0 := (tmRho_eq_zero_iff hA).mpr hEq
  have hmax_pos : 0 < lapLambdaMax A :=
    lt_of_lt_of_le (lapLambdaTwo_pos hA) (lapLambdaTwo_le_lapLambdaMax A)
  have halpha : tmAlpha A = 1 / lapLambdaMax A := by rw [tmAlpha_def, hrho, add_zero]
  have hbeta : tmBeta A = 0 := by rw [tmBeta_def, hrho]; norm_num
  have hgamma : tmGamma A = 0 := by rw [tmGamma_def, hrho]; norm_num
  have hdelta : tmDelta A = 0 := by rw [tmDelta_def, hrho]; norm_num
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [show tmX A r (n + 2) = tmXi A r (n + 2) by ext v; simp [tmX_def, hdelta]]
  refine eq_consensusAvgVec_of_modes_zero hA (consensusAvgVec_tmXi hA.isWeightBalanced r _)
    fun m ↦ ?_
  let idx : Fin (Fintype.card V) := ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩
  have hlam : ascOutLapEigenvalues A idx = lapLambdaMax A := by
    linarith [ascOutLapEigenvalues_mem_Icc A (i := idx) (Nat.succ_pos m.val)]
  have hmod := (tm_modal_decomposition hA r).2 m
  induction n with
  | zero =>
    have hstep := hmod.2.1 1 le_rfl; rw [show (1 + 1 : ℕ) = 2 from rfl] at hstep
    rw [hstep, tmXi_one, tmY_one, hbeta, halpha, hlam, one_div_mul_cancel hmax_pos.ne']; ring
  | succ n ih =>
    have hy : tmY A r (n + 2) ⬝ᵥ ⇑(consensusEigenbasis A hA idx) =
        tmXi A r (n + 2) ⬝ᵥ ⇑(consensusEigenbasis A hA idx) := by
      rw [hmod.2.2.1 (n + 2), hgamma]; ring
    rw [hmod.2.1 (n + 2) (by omega), hy, ih (by omega), hbeta]; ring

private lemma exists_complex_roots_quad {B C : ℝ}
    (hB : |B| ≤ 2) (hC_nn : 0 ≤ C) (hC_le : C ≤ 1)
    (hP1 : 0 ≤ 1 - B + C) (hPm1 : 0 ≤ 1 + B + C) :
    ∃ w₁ w₂ : ℂ, w₁ + w₂ = (B : ℂ) ∧ w₁ * w₂ = (C : ℂ) ∧
      ‖w₁‖ ≤ 1 ∧ ‖w₂‖ ≤ Real.sqrt C := by
  obtain ⟨hB_lo, hB_hi⟩ := abs_le.mp hB
  by_cases hdisc : 0 ≤ B ^ 2 - 4 * C
  · let d : ℝ := Real.sqrt (B ^ 2 - 4 * C)
    have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
    have hd_sq : d ^ 2 = B ^ 2 - 4 * C := Real.sq_sqrt hdisc
    have hd_hi : d ≤ 2 - B :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
    have hd_lo : d ≤ 2 + B :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
    let r₁ : ℝ := (B + d) / 2; let r₂ : ℝ := (B - d) / 2
    have hr₁_abs : |r₁| ≤ 1 := abs_le.mpr ⟨by dsimp [r₁]; linarith, by dsimp [r₁]; linarith⟩
    have hr₂_abs : |r₂| ≤ 1 := abs_le.mpr ⟨by dsimp [r₂]; linarith, by dsimp [r₂]; linarith⟩
    have hr_mul : r₁ * r₂ = C := by dsimp [r₁, r₂]; nlinarith [hd_sq]
    have hreal_pair : ∀ {a b : ℝ}, a + b = B → a * b = C → |a| ≤ 1 → |b| ≤ |a| →
        ‖(a : ℂ)‖ ≤ 1 ∧ ‖(b : ℂ)‖ ≤ Real.sqrt C := fun {a b} _ hab ha hba ↦ by
      refine ⟨by simpa [Complex.norm_real, Real.norm_eq_abs] using ha, ?_⟩
      have hsq_le : |b| ^ 2 ≤ C := by
        calc |b| ^ 2 = |b| * |b| := sq _
          _ ≤ |a| * |b| := mul_le_mul_of_nonneg_right hba (abs_nonneg _)
          _ = C := by rw [← abs_mul, hab, abs_of_nonneg hC_nn]
      rw [Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_sq (abs_nonneg b)]
      exact Real.sqrt_le_sqrt hsq_le
    by_cases hcmp : |r₂| ≤ |r₁|
    · have hsum : r₁ + r₂ = B := by dsimp [r₁, r₂]; ring
      obtain ⟨hn1, hn2⟩ := hreal_pair hsum hr_mul hr₁_abs hcmp
      exact ⟨(r₁ : ℂ), (r₂ : ℂ), by exact_mod_cast hsum, by exact_mod_cast hr_mul, hn1, hn2⟩
    · push Not at hcmp
      have hsum : r₂ + r₁ = B := by dsimp [r₁, r₂]; ring
      have hmul : r₂ * r₁ = C := by rw [mul_comm, hr_mul]
      obtain ⟨hn1, hn2⟩ := hreal_pair hsum hmul hr₂_abs hcmp.le
      exact ⟨(r₂ : ℂ), (r₁ : ℂ), by exact_mod_cast hsum, by exact_mod_cast hmul, hn1, hn2⟩
  · push Not at hdisc
    let d : ℝ := Real.sqrt (4 * C - B ^ 2)
    have hd_sq : d ^ 2 = 4 * C - B ^ 2 := Real.sq_sqrt (by linarith)
    let w₁ : ℂ := ((B / 2 : ℝ) : ℂ) + Complex.I * ((d / 2 : ℝ) : ℂ)
    let w₂ : ℂ := ((B / 2 : ℝ) : ℂ) - Complex.I * ((d / 2 : ℝ) : ℂ)
    have hw_mul : w₁ * w₂ = (C : ℂ) := by
      calc w₁ * w₂ = ((B / 2 : ℝ) : ℂ) ^ 2 - Complex.I ^ 2 * ((d / 2 : ℝ) : ℂ) ^ 2 := by
            dsimp [w₁, w₂]; ring
        _ = (((B / 2) ^ 2 + d ^ 2 / 4 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
        _ = (C : ℂ) := by rw [hd_sq]; push_cast; ring
    have hnorm_eq : ‖w₂‖ = ‖w₁‖ := by
      rw [show w₂ = star w₁ by simp [w₁, w₂, sub_eq_add_neg], norm_star]
    have hnorm_sq : ‖w₁‖ ^ 2 = C := by
      have h := congrArg norm hw_mul
      rwa [norm_mul, hnorm_eq, ← sq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC_nn] at h
    have hnorm_w₁ : ‖w₁‖ = Real.sqrt C := by rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
    exact ⟨w₁, w₂, by dsimp [w₁, w₂]; push_cast; ring, hw_mul,
      hnorm_w₁.trans_le (by simpa using Real.sqrt_le_sqrt hC_le), (hnorm_eq.trans hnorm_w₁).le⟩

private lemma complex_two_root_recurrence_bound {w₁ w₂ : ℂ} {r₀ : ℝ}
    (hw₁ : ‖w₁‖ ≤ 1) (hw₂ : ‖w₂‖ ≤ r₀) (hr₀_nn : 0 ≤ r₀) (hr₀_lt : r₀ < 1)
    {u : ℕ → ℂ} (hrec : ∀ n, u (n + 2) = (w₁ + w₂) * u (n + 1) - (w₁ * w₂) * u n) (n : ℕ) :
    ‖u n‖ ≤ ‖u 0‖ + ‖u 1 - w₁ * u 0‖ / (1 - r₀) := by
  let d : ℕ → ℂ := fun k ↦ u (k + 1) - w₁ * u k
  have hd_pow : ∀ k, d k = w₂ ^ k * d 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [show d (k + 1) = w₂ * d k by dsimp [d]; rw [hrec k]; ring, ih, pow_succ',
        mul_assoc]
  have hu_step : ∀ k, ‖u (k + 1)‖ ≤ ‖u k‖ + r₀ ^ k * ‖d 0‖ := fun k ↦ by
    have h1 : ‖u (k + 1)‖ ≤ ‖w₁‖ * ‖u k‖ + ‖w₂‖ ^ k * ‖d 0‖ := by
      rw [show u (k + 1) = w₁ * u k + d k by dsimp [d]; ring]
      simpa [norm_mul, hd_pow k, norm_pow] using norm_add_le (w₁ * u k) (d k)
    linarith [mul_le_mul_of_nonneg_right hw₁ (norm_nonneg (u k)),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw₂ k) (norm_nonneg (d 0))]
  have hu_sum : ∀ m, ‖u m‖ ≤ ‖u 0‖ + (∑ k ∈ Finset.range m, r₀ ^ k) * ‖d 0‖ := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul]; linarith [hu_step k]
  have hgeom_id : ∀ m, (1 - r₀) * ∑ k ∈ Finset.range m, r₀ ^ k = 1 - r₀ ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hgeom_le : ∑ k ∈ Finset.range n, r₀ ^ k ≤ 1 / (1 - r₀) := by
    rw [le_div_iff₀' (by linarith : 0 < 1 - r₀), hgeom_id n]; linarith [pow_nonneg hr₀_nn n]
  calc ‖u n‖ ≤ ‖u 0‖ + (∑ k ∈ Finset.range n, r₀ ^ k) * ‖d 0‖ := hu_sum n
    _ ≤ ‖u 0‖ + (1 / (1 - r₀)) * ‖d 0‖ :=
      add_le_add_right (mul_le_mul_of_nonneg_right hgeom_le (norm_nonneg _)) _
    _ = ‖u 0‖ + ‖u 1 - w₁ * u 0‖ / (1 - r₀) := by dsimp [d]; ring

private lemma tm_scalar_xi_bound {ρ t : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (ht_lo : (1 - ρ) ^ 2 ≤ t) (ht_hi : t ≤ 1) {xi : ℕ → ℝ} (hxi1 : xi 1 = xi 0)
    (hrec : ∀ n, xi (n + 2) =
      ((2 - ρ + ρ ^ 2 - (2 + ρ) * t) / (2 - ρ)) * xi (n + 1) -
        (ρ ^ 2 * (1 - t) / (2 - ρ)) * xi n)
    (n : ℕ) : |xi n| ≤ (1 + (1 + 1 / ρ) / (1 - 1 / Real.sqrt (2 - ρ))) * ρ ^ n * |xi 0| := by
  have h2ρ : 1 < 2 - ρ := by linarith
  have h2ρ_pos : 0 < 2 - ρ := by linarith
  set B : ℝ := (2 - ρ + ρ ^ 2 - (2 + ρ) * t) / (ρ * (2 - ρ))
  set C : ℝ := (1 - t) / (2 - ρ)
  have hρ2ρ : 0 < ρ * (2 - ρ) := mul_pos hρ_pos h2ρ_pos
  have hC_nn : 0 ≤ C := div_nonneg (by linarith) h2ρ_pos.le
  have hC_le_inv : C ≤ 1 / (2 - ρ) :=
    div_le_div_of_nonneg_right (by linarith [(sq_nonneg (1 - ρ)).trans ht_lo]) h2ρ_pos.le
  have hB_abs : |B| ≤ 2 := abs_le.mpr
    ⟨by have : -1 ≤ B := by dsimp [B]; rw [le_div_iff₀ hρ2ρ]; nlinarith
        linarith,
     by have : B ≤ 1 + ρ := by dsimp [B]; rw [div_le_iff₀ hρ2ρ]; nlinarith
        linarith⟩
  have hP1 : 0 ≤ 1 - B + C := by
    rw [show 1 - B + C = 2 * (t - (1 - ρ) ^ 2) / (ρ * (2 - ρ)) by
      dsimp [B, C]; field_simp [hρ_pos.ne', h2ρ_pos.ne']; ring]
    exact div_nonneg (by linarith) hρ2ρ.le
  have hPm1 : 0 ≤ 1 + B + C := by
    rw [show 1 + B + C = 2 * (1 + ρ) * (1 - t) / (ρ * (2 - ρ)) by
      dsimp [B, C]; field_simp [hρ_pos.ne', h2ρ_pos.ne']; ring]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hρ2ρ.le
  obtain ⟨w₁, w₂, hw_sum, hw_mul, hw₁, hw₂_C⟩ := exists_complex_roots_quad hB_abs hC_nn
    (hC_le_inv.trans ((div_le_one h2ρ_pos).mpr h2ρ.le)) hP1 hPm1
  set r₀ : ℝ := 1 / Real.sqrt (2 - ρ)
  have hr₀_lt : r₀ < 1 := (div_lt_one (by positivity)).mpr
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one h2ρ)
  have hw₂ : ‖w₂‖ ≤ r₀ := hw₂_C.trans (by simpa [r₀] using Real.sqrt_le_sqrt hC_le_inv)
  let u : ℕ → ℂ := fun k ↦ ((xi k / ρ ^ k : ℝ) : ℂ)
  have hu_rec : ∀ k, u (k + 2) = (w₁ + w₂) * u (k + 1) - (w₁ * w₂) * u k := fun k ↦ by
    rw [hw_sum, hw_mul]; dsimp [u]; norm_cast; rw [hrec k]; dsimp [B, C]
    have hρk : ρ ^ k ≠ 0 := pow_ne_zero k hρ_pos.ne'
    field_simp [hρ_pos.ne', h2ρ_pos.ne', hρk]; rw [pow_succ, pow_succ]; ring
  have hub := complex_two_root_recurrence_bound hw₁ hw₂ (by positivity) hr₀_lt hu_rec n
  have hu_norm : ∀ k, ‖u k‖ = |xi k| / ρ ^ k := fun k ↦ by
    dsimp [u]; rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hρ_pos k)]
  have hd0 : ‖u 1 - w₁ * u 0‖ ≤ (1 + 1 / ρ) * |xi 0| := by
    have htri := norm_sub_le (u 1) (w₁ * u 0)
    rw [norm_mul, hu_norm 1, hu_norm 0, pow_one, pow_zero, div_one, hxi1] at htri
    have hw_le : ‖w₁‖ * |xi 0| ≤ 1 * |xi 0| := mul_le_mul_of_nonneg_right hw₁ (abs_nonneg _)
    have hring : |xi 0| / ρ + 1 * |xi 0| = (1 + 1 / ρ) * |xi 0| := by ring
    linarith
  rw [hu_norm n, hu_norm 0, pow_zero, div_one] at hub
  have hdiv_le := div_le_div_of_nonneg_right hd0 (by linarith : 0 < 1 - r₀).le
  have hun : |xi n| / ρ ^ n ≤ (1 + (1 + 1 / ρ) / (1 - r₀)) * |xi 0| := by
    have hring : |xi 0| + (1 + 1 / ρ) * |xi 0| / (1 - r₀) =
        (1 + (1 + 1 / ρ) / (1 - r₀)) * |xi 0| := by ring
    linarith
  linarith [(div_le_iff₀ (pow_pos hρ_pos n)).mp hun]

private lemma tm_mode_recurrence_normalized {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (r : V → ℝ) (m : Fin (Fintype.card V - 1)) (n : ℕ) :
    let idx : Fin (Fintype.card V) := ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩
    let vm : V → ℝ := ⇑(consensusEigenbasis A hA idx)
    let t : ℝ := ascOutLapEigenvalues A idx / lapLambdaMax A
    let ρ : ℝ := tmRho A
    tmXi A r (n + 2) ⬝ᵥ vm =
      ((2 - ρ + ρ ^ 2 - (2 + ρ) * t) / (2 - ρ)) * (tmXi A r (n + 1) ⬝ᵥ vm) -
        (ρ ^ 2 * (1 - t) / (2 - ρ)) * (tmXi A r n ⬝ᵥ vm) := by
  intro idx vm t ρ
  have hmax_pos : 0 < lapLambdaMax A :=
    lt_of_lt_of_le (lapLambdaTwo_pos hA) (lapLambdaTwo_le_lapLambdaMax A)
  have h1ρ : 1 + ρ ≠ 0 := by linarith [tmRho_nonneg hA]
  have h2ρ : 2 - ρ ≠ 0 := by linarith [tmRho_lt_one hA]
  have hmod := (tm_modal_decomposition hA r).2 m
  rw [hmod.2.1 (n + 1) (Nat.succ_pos n), hmod.2.2.1 (n + 1),
    show ascOutLapEigenvalues A idx = t * lapLambdaMax A from
      (div_mul_cancel₀ _ hmax_pos.ne').symm, tmAlpha_def, tmBeta_def, tmGamma_def]
  dsimp only [ρ, vm, idx] at h1ρ h2ρ ⊢; rw [Nat.add_sub_cancel]
  field_simp [hmax_pos.ne', h1ρ, h2ρ]; ring

private lemma exists_consensusPotential_tmX_le_shift {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) :
    ∃ C > 0, ∀ r : V → ℝ, ∀ k : ℕ,
      consensusPotential A (tmX A r k) ≤
        C * tmRho A ^ (2 * (k - 1)) * ‖WithLp.toLp 2 (r - consensusAvgVec r)‖ ^ 2 := by
  have hmax_pos : 0 < lapLambdaMax A :=
    lt_of_lt_of_le (lapLambdaTwo_pos hA) (lapLambdaTwo_le_lapLambdaMax A)
  rcases eq_or_lt_of_le (lapLambdaTwo_le_lapLambdaMax A) with hEq | hLt
  · refine ⟨lapLambdaMax A / 2, by positivity, fun r k ↦ ?_⟩
    rcases k with _ | _ | k
    · simpa [tmX_zero] using (consensusPotential_sandwich hA r).2
    · simpa [tmX_one] using (consensusPotential_sandwich hA r).2
    · rw [tmX_eq_consensusAvgVec_of_lapLambdaTwo_eq hA hEq r (by omega),
        consensusPotential_consensusAvgVec]
      exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (tmRho_nonneg hA) _)) (sq_nonneg _)
  · have hρ_pos : 0 < tmRho A := (tmRho_pos_iff hA).mpr hLt
    have hρ_lt : tmRho A < 1 := tmRho_lt_one hA
    set M : ℝ := 1 + (1 + 1 / tmRho A) / (1 - 1 / Real.sqrt (2 - tmRho A))
    have hδ_nn : 0 ≤ tmDelta A := tmDelta_nonneg hA
    set K : ℝ := M * ((1 + tmDelta A) * tmRho A + tmDelta A)
    set C : ℝ := (lapLambdaMax A / 2) * (max 1 K) ^ 2
    refine ⟨C, by positivity, fun r k ↦ ?_⟩
    rcases k with _ | k
    · rw [tmX_zero]; refine ((consensusPotential_sandwich hA r).2).trans ?_
      simp only [Nat.zero_sub, mul_zero, pow_zero, mul_one]
      have h1 : 1 ≤ (max 1 K) ^ 2 := by nlinarith [le_max_left (1 : ℝ) K]
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith) (sq_nonneg _)
    · rw [Nat.add_sub_cancel, consensusPotential_eq_sum_modes hA,
        norm_sq_sub_consensusAvgVec_eq_sum_modes hA, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      let idx : Fin (Fintype.card V) := ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩
      let vm : V → ℝ := ⇑(consensusEigenbasis A hA idx)
      let lam : ℝ := ascOutLapEigenvalues A idx
      have hmem := ascOutLapEigenvalues_mem_Icc A (i := idx) (Nat.succ_pos m.val)
      have ht_lo : (1 - tmRho A) ^ 2 ≤ lam / lapLambdaMax A := by
        rw [show 1 - tmRho A = Real.sqrt (lapLambdaTwo A / lapLambdaMax A) by rw [tmRho_def]; ring,
          Real.sq_sqrt (div_nonneg (lapLambdaTwo_pos hA).le hmax_pos.le)]
        exact div_le_div_of_nonneg_right hmem.1 hmax_pos.le
      have hxi_bound : ∀ n, |tmXi A r n ⬝ᵥ vm| ≤ M * tmRho A ^ n * |r ⬝ᵥ vm| := fun n ↦
        tm_scalar_xi_bound (xi := fun j ↦ tmXi A r j ⬝ᵥ vm) hρ_pos hρ_lt ht_lo
          ((div_le_one hmax_pos).mpr hmem.2) rfl (fun j ↦ tm_mode_recurrence_normalized hA r m j) n
      have hx_abs : |tmX A r (k + 1) ⬝ᵥ vm| ≤ (max 1 K) * tmRho A ^ k * |r ⬝ᵥ vm| := by
        have hx_mod := ((tm_modal_decomposition hA r).2 m).2.2.2 (k + 1)
        rw [Nat.add_sub_cancel] at hx_mod
        calc |tmX A r (k + 1) ⬝ᵥ vm|
            ≤ |(1 + tmDelta A) * (tmXi A r (k + 1) ⬝ᵥ vm)| +
              |tmDelta A * (tmXi A r k ⬝ᵥ vm)| := by rw [hx_mod]; exact abs_sub _ _
          _ = (1 + tmDelta A) * |tmXi A r (k + 1) ⬝ᵥ vm| + tmDelta A * |tmXi A r k ⬝ᵥ vm| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hδ_nn]
          _ ≤ (1 + tmDelta A) * (M * tmRho A ^ (k + 1) * |r ⬝ᵥ vm|) +
              tmDelta A * (M * tmRho A ^ k * |r ⬝ᵥ vm|) :=
              add_le_add (mul_le_mul_of_nonneg_left (hxi_bound (k + 1)) (by linarith))
                (mul_le_mul_of_nonneg_left (hxi_bound k) hδ_nn)
          _ = K * tmRho A ^ k * |r ⬝ᵥ vm| := by dsimp [K]; rw [pow_succ]; ring
          _ ≤ (max 1 K) * tmRho A ^ k * |r ⬝ᵥ vm| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right 1 K) (pow_nonneg hρ_pos.le k))
                (abs_nonneg _)
      have hx_sq : (tmX A r (k + 1) ⬝ᵥ vm) ^ 2 ≤
          (max 1 K) ^ 2 * tmRho A ^ (2 * k) * (r ⬝ᵥ vm) ^ 2 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hx_abs 2; rw [sq_abs] at hsq
        exact hsq.trans_eq (by rw [mul_pow, mul_pow, sq_abs, ← pow_mul, mul_comm k 2])
      calc (1 / 2 : ℝ) * (lam * (tmX A r (k + 1) ⬝ᵥ vm) ^ 2)
          ≤ (1 / 2 : ℝ) * (lapLambdaMax A * ((max 1 K) ^ 2 * tmRho A ^ (2 * k) *
              (r ⬝ᵥ vm) ^ 2)) :=
            mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hmem.2 (sq_nonneg _)).trans
              (mul_le_mul_of_nonneg_left hx_sq hmax_pos.le)) (by positivity)
        _ = C * tmRho A ^ (2 * k) * (r ⬝ᵥ vm) ^ 2 := by dsimp [C]; ring

/-- Exponential $O(\rho^{2k})$ potential decay for Triple Momentum for all `2 ≤ k` on any
nontrivial connected undirected weighted graph. -/
theorem exists_consensusPotential_tmX_le_of_two_le {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) :
    ∃ C > 0, ∀ r : V → ℝ, ∀ k : ℕ, 2 ≤ k →
      consensusPotential A (tmX A r k) ≤
        C * tmRho A ^ (2 * k) * ‖WithLp.toLp 2 (r - consensusAvgVec r)‖ ^ 2 := by
  rcases eq_or_lt_of_le (lapLambdaTwo_le_lapLambdaMax A) with hEq | hLt
  · refine ⟨1, zero_lt_one, fun r k hk ↦ ?_⟩
    rw [tmX_eq_consensusAvgVec_of_lapLambdaTwo_eq hA hEq r hk, consensusPotential_consensusAvgVec]
    exact mul_nonneg (mul_nonneg zero_le_one (pow_nonneg (tmRho_nonneg hA) _)) (sq_nonneg _)
  · have hρ_pos : 0 < tmRho A := (tmRho_pos_iff hA).mpr hLt
    obtain ⟨C₀, hC₀, hbound⟩ := exists_consensusPotential_tmX_le_shift hA
    refine ⟨C₀ / tmRho A ^ 2, div_pos hC₀ (pow_pos hρ_pos 2), fun r k hk ↦ (hbound r k).trans ?_⟩
    rw [show C₀ * tmRho A ^ (2 * (k - 1)) = (C₀ / tmRho A ^ 2) * tmRho A ^ (2 * k) by
      conv_rhs => rw [show 2 * k = 2 * (k - 1) + 2 by omega, pow_add]
      field_simp [hρ_pos.ne']]

/-- Global $O(\rho^{2k})$ potential decay for all `k : ℕ` when `lapLambdaTwo A < lapLambdaMax A`. -/
theorem exists_consensusPotential_tmX_le {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (hLt : lapLambdaTwo A < lapLambdaMax A) :
    ∃ C > 0, ∀ r : V → ℝ, ∀ k : ℕ,
      consensusPotential A (tmX A r k) ≤
        C * tmRho A ^ (2 * k) * ‖WithLp.toLp 2 (r - consensusAvgVec r)‖ ^ 2 := by
  have hρ_pos : 0 < tmRho A := (tmRho_pos_iff hA).mpr hLt
  have hρ_lt : tmRho A < 1 := tmRho_lt_one hA
  obtain ⟨C₀, hC₀, hbound⟩ := exists_consensusPotential_tmX_le_shift hA
  refine ⟨C₀ / tmRho A ^ 2, div_pos hC₀ (pow_pos hρ_pos 2), fun r k ↦ (hbound r k).trans ?_⟩
  rcases k with _ | k
  · simp only [Nat.zero_sub, mul_zero, pow_zero, mul_one]
    have hsq : tmRho A ^ 2 ≤ 1 := by nlinarith [tmRho_nonneg hA, hρ_lt]
    exact mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ (pow_pos hρ_pos 2)]; nlinarith)
      (sq_nonneg _)
  · rw [Nat.add_sub_cancel, show C₀ * tmRho A ^ (2 * k) =
      (C₀ / tmRho A ^ 2) * tmRho A ^ (2 * (k + 1)) by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; field_simp [hρ_pos.ne']]

/-- Asymptotic average consensus of Triple Momentum `tmX` on any nontrivial connected graph. -/
theorem tendsto_tmX {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A)
    (r : V → ℝ) (v : V) :
    Tendsto (fun k ↦ tmX A r k v) atTop (𝓝 ((∑ w, r w) / Fintype.card V)) := by
  obtain ⟨C, _, hbound⟩ := exists_consensusPotential_tmX_le_of_two_le hA
  exact tendsto_apply_of_exp_consensusPotential hA (r₀ := tmRho A ^ 2)
    (D := C * ‖WithLp.toLp 2 (r - consensusAvgVec r)‖ ^ 2) (sq_nonneg _)
    (by nlinarith [tmRho_nonneg hA, tmRho_lt_one hA])
    (fun k ↦ consensusAvgVec_tmX hA.isWeightBalanced r k)
    (fun k hk ↦ (hbound r k hk).trans_eq (by rw [pow_mul]; ring)) v

end TripleMomentum

/-! ### 2. NAG-SC Accelerated Average Consensus and Rate Hierarchy -/

section NAGSC

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- Gradient stepsize parameter $\alpha = 1 / \lambda_N$ of the NAG-SC consensus algorithm. -/
noncomputable def nagScAlpha (A : Matrix V V ℝ) : ℝ := 1 / lapLambdaMax A
/-- Definitional unfolding of `nagScAlpha`. -/
lemma nagScAlpha_def (A : Matrix V V ℝ) : nagScAlpha A = 1 / lapLambdaMax A := by rw [nagScAlpha]

/-- Momentum parameter $\beta = (\sqrt{\lambda_N} - \sqrt{\lambda_2}) /
(\sqrt{\lambda_N} + \sqrt{\lambda_2})$ of the NAG-SC consensus algorithm. -/
noncomputable def nagScBeta (A : Matrix V V ℝ) : ℝ :=
  (Real.sqrt (lapLambdaMax A) - Real.sqrt (lapLambdaTwo A)) /
    (Real.sqrt (lapLambdaMax A) + Real.sqrt (lapLambdaTwo A))
/-- Definitional unfolding of `nagScBeta`. -/
lemma nagScBeta_def (A : Matrix V V ℝ) : nagScBeta A =
    (Real.sqrt (lapLambdaMax A) - Real.sqrt (lapLambdaTwo A)) /
      (Real.sqrt (lapLambdaMax A) + Real.sqrt (lapLambdaTwo A)) := by rw [nagScBeta]

/-- Strict positivity of `nagScAlpha` on a connected undirected weighted graph. -/
theorem nagScAlpha_pos {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A) : 0 < nagScAlpha A :=
  div_pos zero_lt_one (lt_of_lt_of_le (lapLambdaTwo_pos hA) (lapLambdaTwo_le_lapLambdaMax A))

/-- Normalized condition-ratio expression for `nagScBeta`. -/
theorem nagScBeta_eq_div_sqrt_ratio {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A) :
    nagScBeta A = (1 - Real.sqrt (lapLambdaTwo A / lapLambdaMax A)) /
      (1 + Real.sqrt (lapLambdaTwo A / lapLambdaMax A)) := by
  have htwo : 0 < lapLambdaTwo A := lapLambdaTwo_pos hA
  have hmax : 0 < lapLambdaMax A := lt_of_lt_of_le htwo (lapLambdaTwo_le_lapLambdaMax A)
  have hsmax : 0 < Real.sqrt (lapLambdaMax A) := Real.sqrt_pos.mpr hmax
  rw [nagScBeta_def, Real.sqrt_div htwo.le]
  have hden1 : Real.sqrt (lapLambdaMax A) + Real.sqrt (lapLambdaTwo A) ≠ 0 := by positivity
  have hden2 : 1 + Real.sqrt (lapLambdaTwo A) / Real.sqrt (lapLambdaMax A) ≠ 0 := by positivity
  field_simp [hsmax.ne', hden1, hden2]

/-- Primary agreement trajectory `x(k)` of NAG-SC, initialized at `x(0) = x(1) = r`. -/
noncomputable def nagScX (A : Matrix V V ℝ) (r : V → ℝ) : ℕ → V → ℝ
  | 0 => r | 1 => r
  | k + 2 =>
    let yk := (1 + nagScBeta A) • nagScX A r (k + 1) - nagScBeta A • nagScX A r k
    yk - nagScAlpha A • (A.outLaplacian *ᵥ yk)
/-- Definitional unfolding of `nagScX`. -/
lemma nagScX_def (A : Matrix V V ℝ) (r : V → ℝ) (k : ℕ) :
    nagScX A r k = match k with
      | 0 => r | 1 => r
      | k + 2 =>
        let yk := (1 + nagScBeta A) • nagScX A r (k + 1) - nagScBeta A • nagScX A r k
        yk - nagScAlpha A • (A.outLaplacian *ᵥ yk) := by rcases k with _ | _ | k <;> rw [nagScX]
/-- Extrapolated gradient-evaluation trajectory `y(k) = (1 + β) x(k) - β x(k - 1)` of NAG-SC. -/
noncomputable def nagScY (A : Matrix V V ℝ) (r : V → ℝ) (k : ℕ) : V → ℝ :=
  (1 + nagScBeta A) • nagScX A r k - nagScBeta A • nagScX A r (k - 1)
/-- Definitional unfolding of `nagScY`. -/
lemma nagScY_def (A : Matrix V V ℝ) (r : V → ℝ) (k : ℕ) :
    nagScY A r k = (1 + nagScBeta A) • nagScX A r k - nagScBeta A • nagScX A r (k - 1) := by
  rw [nagScY]

@[simp, grind =] lemma nagScX_zero (A : Matrix V V ℝ) (r : V → ℝ) : nagScX A r 0 = r := by
  rw [nagScX]
@[simp, grind =] lemma nagScX_one (A : Matrix V V ℝ) (r : V → ℝ) : nagScX A r 1 = r := by
  rw [nagScX]
@[simp, grind =] lemma nagScY_zero (A : Matrix V V ℝ) (r : V → ℝ) : nagScY A r 0 = r := by
  ext v; simp [nagScY_def]; ring
@[simp, grind =] lemma nagScY_one (A : Matrix V V ℝ) (r : V → ℝ) : nagScY A r 1 = r := by
  ext v; simp [nagScY_def]; ring
@[simp, grind =] lemma nagScX_succ_succ (A : Matrix V V ℝ) (r : V → ℝ) (k : ℕ) :
    nagScX A r (k + 2) =
      nagScY A r (k + 1) - nagScAlpha A • (A.outLaplacian *ᵥ nagScY A r (k + 1)) := by
  rw [nagScX, nagScY_def, Nat.add_sub_cancel]

/-- NAG-SC state update for `1 ≤ k`: `x(k + 1) = y(k) - α L y(k)`. -/
theorem nagScX_succ_of_pos (A : Matrix V V ℝ) (r : V → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    nagScX A r (k + 1) = nagScY A r k - nagScAlpha A • (A.outLaplacian *ᵥ nagScY A r k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩; exact nagScX_succ_succ A r n

private lemma sum_nagScX_eq {A : Matrix V V ℝ} (hbal : A.IsWeightBalanced) (r : V → ℝ) :
    ∀ k : ℕ, ∑ v, nagScX A r k v = ∑ v, r v := by
  have hpair : ∀ k,
      (∑ v, nagScX A r k v = ∑ v, r v) ∧ (∑ v, nagScX A r (k + 1) v = ∑ v, r v) := by
    intro k; induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      simp only [nagScX_succ_succ, nagScY_def, Nat.add_sub_cancel, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_outLaplacian_mulVec_eq_zero hbal,
        mul_zero, sub_zero, ih.1, ih.2]; ring
  exact fun k ↦ (hpair k).1

/-- Consensus-average preservation for `nagScX` on any weight-balanced graph. -/
theorem consensusAvgVec_nagScX {A : Matrix V V ℝ} (hbal : A.IsWeightBalanced) (r : V → ℝ) (k : ℕ) :
    consensusAvgVec (nagScX A r k) = consensusAvgVec r := by
  ext v; rw [consensusAvgVec_apply, sum_nagScX_eq hbal, consensusAvgVec_apply]

/-- Consensus-average preservation for `nagScY` on any weight-balanced graph. -/
theorem consensusAvgVec_nagScY {A : Matrix V V ℝ} (hbal : A.IsWeightBalanced) (r : V → ℝ) (k : ℕ) :
    consensusAvgVec (nagScY A r k) = consensusAvgVec r := by
  ext v; rw [consensusAvgVec_apply, consensusAvgVec_apply]; congr 1
  simp only [nagScY_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_nagScX_eq hbal]; ring

private lemma nagSc_scalar_lyapunov_sub {q : ℝ} (hq : 0 < 1 + q) (a xk xprev : ℝ) :
    let β := (1 - q) / (1 + q)
    let yk := (1 + β) * xk - β * xprev
    let xnext := (1 - a) * yk
    let Vk := a * xk ^ 2 + (xk - (1 - q) * xprev) ^ 2
    let Vnext := a * xnext ^ 2 + (xnext - (1 - q) * xk) ^ 2
    (1 - q) * Vk - Vnext =
      (q * (a - q ^ 2) + a ^ 2 * (1 - a)) * yk ^ 2 +
        β ^ 2 * (1 - q) * (a + q) * (xk - xprev) ^ 2 := by
  intro β yk xnext Vk Vnext; dsimp [Vk, Vnext, xnext, yk, β]; field_simp [hq.ne']; ring

private lemma nagSc_scalar_mode_bound {q a : ℝ} (hq_pos : 0 < q) (hq_le : q ≤ 1)
    (ha_lo : q ^ 2 ≤ a) (ha_hi : a ≤ 1) {x : ℕ → ℝ} (hx1 : x 1 = x 0)
    (hx_step : ∀ n, x (n + 2) =
      (1 - a) * ((1 + (1 - q) / (1 + q)) * x (n + 1) - ((1 - q) / (1 + q)) * x n))
    (n : ℕ) : a * (x (n + 1)) ^ 2 ≤ 2 * (1 - q) ^ n * (x 0) ^ 2 := by
  let V : ℕ → ℝ := fun k ↦ a * (x (k + 1)) ^ 2 + (x (k + 1) - (1 - q) * x k) ^ 2
  have h1q_nn : 0 ≤ 1 - q := sub_nonneg.mpr hq_le
  have hV_pow : ∀ m, V m ≤ (1 - q) ^ m * V 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hid := nagSc_scalar_lyapunov_sub (by linarith : 0 < 1 + q) a (x (m + 1)) (x m)
      dsimp only at hid; rw [← hx_step m] at hid
      have hrhs_nn : 0 ≤ (1 - q) * V m - V (m + 1) := by
        dsimp [V]; rw [hid]
        exact add_nonneg
          (mul_nonneg (add_nonneg (mul_nonneg hq_pos.le (sub_nonneg.mpr ha_lo))
            (mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha_hi))) (sq_nonneg _))
          (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h1q_nn)
            (add_nonneg ((sq_nonneg q).trans ha_lo) hq_pos.le)) (sq_nonneg _))
      calc V (m + 1) ≤ (1 - q) * V m := by linarith
        _ ≤ (1 - q) * ((1 - q) ^ m * V 0) := mul_le_mul_of_nonneg_left ih h1q_nn
        _ = (1 - q) ^ (m + 1) * V 0 := by rw [pow_succ']; ring
  have hq2 : q ^ 2 ≤ 1 := by nlinarith
  have hV0 : V 0 ≤ 2 * (x 0) ^ 2 := by dsimp [V]; rw [hx1]; nlinarith [sq_nonneg (x 0)]
  have hlow : a * (x (n + 1)) ^ 2 ≤ V n := by
    dsimp [V]; linarith [sq_nonneg (x (n + 1) - (1 - q) * x n)]
  calc a * (x (n + 1)) ^ 2 ≤ (1 - q) ^ n * V 0 := hlow.trans (hV_pow n)
    _ ≤ (1 - q) ^ n * (2 * (x 0) ^ 2) := mul_le_mul_of_nonneg_left hV0 (pow_nonneg h1q_nn n)
    _ = 2 * (1 - q) ^ n * (x 0) ^ 2 := by ring

/-- Exact finite-step consensus for `nagScX` when `lapLambdaTwo A = lapLambdaMax A`:
for all `2 ≤ k`, `nagScX A r k = consensusAvgVec r`. -/
theorem nagScX_eq_consensusAvgVec_of_lapLambdaTwo_eq {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (hEq : lapLambdaTwo A = lapLambdaMax A)
    (r : V → ℝ) {k : ℕ} (hk : 2 ≤ k) : nagScX A r k = consensusAvgVec r := by
  have hmax_pos : 0 < lapLambdaMax A :=
    lt_of_lt_of_le (lapLambdaTwo_pos hA) (lapLambdaTwo_le_lapLambdaMax A)
  have hbeta : nagScBeta A = 0 := by rw [nagScBeta_def, hEq, sub_self, zero_div]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  refine eq_consensusAvgVec_of_modes_zero hA (consensusAvgVec_nagScX hA.isWeightBalanced r _)
    fun m ↦ ?_
  let idx : Fin (Fintype.card V) := ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩
  have hlam : ascOutLapEigenvalues A idx = lapLambdaMax A := by
    linarith [ascOutLapEigenvalues_mem_Icc A (i := idx) (Nat.succ_pos m.val)]
  have hy_eq : ∀ j, nagScY A r j = nagScX A r j := fun j ↦ by ext v; simp [nagScY_def, hbeta]
  have hstep : nagScX A r (n + 2) ⬝ᵥ ⇑(consensusEigenbasis A hA idx) =
      (1 - nagScAlpha A * ascOutLapEigenvalues A idx) *
        (nagScX A r (n + 1) ⬝ᵥ ⇑(consensusEigenbasis A hA idx)) := by
    rw [nagScX_succ_succ, hy_eq, sub_dotProduct, smul_dotProduct,
      dotProduct_outLaplacian_comm hA.symm, outLaplacian_mulVec_consensusEigenbasis A hA idx,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hstep, nagScAlpha_def, hlam, one_div_mul_cancel hmax_pos.ne', sub_self, zero_mul]

/-- Explicit global linear convergence bound for `nagScX` on any nontrivial connected
undirected weighted graph, valid for all `k : ℕ`. -/
theorem consensusPotential_nagScX_le_shift {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (r : V → ℝ) (k : ℕ) :
    consensusPotential A (nagScX A r k) ≤
      lapLambdaMax A * (1 - Real.sqrt (lapLambdaTwo A / lapLambdaMax A)) ^ (k - 1) *
        ‖WithLp.toLp 2 (r - consensusAvgVec r)‖ ^ 2 := by
  have htwo_pos : 0 < lapLambdaTwo A := lapLambdaTwo_pos hA
  have hmax_pos : 0 < lapLambdaMax A := lt_of_lt_of_le htwo_pos (lapLambdaTwo_le_lapLambdaMax A)
  rcases k with _ | n
  · rw [nagScX_zero]; refine ((consensusPotential_sandwich hA r).2).trans ?_
    simp only [Nat.zero_sub, pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · rw [Nat.add_sub_cancel, consensusPotential_eq_sum_modes hA,
      norm_sq_sub_consensusAvgVec_eq_sum_modes hA, Finset.mul_sum, Finset.mul_sum]
    set q : ℝ := Real.sqrt (lapLambdaTwo A / lapLambdaMax A)
    have hq_pos : 0 < q := Real.sqrt_pos.mpr (div_pos htwo_pos hmax_pos)
    have hq_le : q ≤ 1 := by
      simpa [q] using Real.sqrt_le_sqrt ((div_le_one hmax_pos).mpr (lapLambdaTwo_le_lapLambdaMax A))
    refine Finset.sum_le_sum fun m _ ↦ ?_
    let idx : Fin (Fintype.card V) := ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩
    let vm : V → ℝ := ⇑(consensusEigenbasis A hA idx)
    let lam : ℝ := ascOutLapEigenvalues A idx
    let a : ℝ := lam / lapLambdaMax A
    have hmem := ascOutLapEigenvalues_mem_Icc A (i := idx) (Nat.succ_pos m.val)
    have ha_lo : q ^ 2 ≤ a := by
      rw [Real.sq_sqrt (div_nonneg htwo_pos.le hmax_pos.le)]
      exact div_le_div_of_nonneg_right hmem.1 hmax_pos.le
    have hstep : ∀ j, nagScX A r (j + 2) ⬝ᵥ vm =
        (1 - a) * ((1 + (1 - q) / (1 + q)) * (nagScX A r (j + 1) ⬝ᵥ vm) -
          ((1 - q) / (1 + q)) * (nagScX A r j ⬝ᵥ vm)) := fun j ↦ by
      rw [nagScX_succ_succ, sub_dotProduct, smul_dotProduct, dotProduct_outLaplacian_comm hA.symm,
        outLaplacian_mulVec_consensusEigenbasis A hA idx, dotProduct_smul, nagScY_def,
        Nat.add_sub_cancel, sub_dotProduct, smul_dotProduct, smul_dotProduct,
        nagScBeta_eq_div_sqrt_ratio hA, nagScAlpha_def]
      simp only [smul_eq_mul]; dsimp [q, a]; field_simp [hmax_pos.ne']; ring
    have hmode := nagSc_scalar_mode_bound hq_pos hq_le ha_lo ((div_le_one hmax_pos).mpr hmem.2)
      (x := fun j ↦ nagScX A r j ⬝ᵥ vm) rfl hstep n
    simp only [nagScX_zero] at hmode
    calc (1 / 2 : ℝ) * (lam * (nagScX A r (n + 1) ⬝ᵥ vm) ^ 2)
        = (lapLambdaMax A / 2) * (a * (nagScX A r (n + 1) ⬝ᵥ vm) ^ 2) := by
            dsimp [a]; field_simp [hmax_pos.ne']
      _ ≤ (lapLambdaMax A / 2) * (2 * (1 - q) ^ n * (r ⬝ᵥ vm) ^ 2) :=
            mul_le_mul_of_nonneg_left hmode (by positivity)
      _ = lapLambdaMax A * (1 - q) ^ n * (r ⬝ᵥ vm) ^ 2 := by ring

/-- Exponential $O((1 - \sqrt{\lambda_2 / \lambda_N})^k)$ potential convergence of `nagScX`
for all `2 ≤ k` on any nontrivial connected undirected weighted graph. -/
theorem exists_consensusPotential_nagScX_le_of_two_le {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) :
    ∃ C > 0, ∀ r : V → ℝ, ∀ k : ℕ, 2 ≤ k →
      consensusPotential A (nagScX A r k) ≤
        C * (1 - Real.sqrt (lapLambdaTwo A / lapLambdaMax A)) ^ k *
          ‖WithLp.toLp 2 (r - consensusAvgVec r)‖ ^ 2 := by
  have hmax_pos : 0 < lapLambdaMax A :=
    lt_of_lt_of_le (lapLambdaTwo_pos hA) (lapLambdaTwo_le_lapLambdaMax A)
  rcases eq_or_lt_of_le (lapLambdaTwo_le_lapLambdaMax A) with hEq | hLt
  · refine ⟨1, zero_lt_one, fun r k hk ↦ ?_⟩
    rw [nagScX_eq_consensusAvgVec_of_lapLambdaTwo_eq hA hEq r hk,
      consensusPotential_consensusAvgVec]
    exact mul_nonneg (mul_nonneg zero_le_one (pow_nonneg (tmRho_nonneg hA) _)) (sq_nonneg _)
  · have hρ_pos : 0 < tmRho A := (tmRho_pos_iff hA).mpr hLt
    refine ⟨lapLambdaMax A / tmRho A, div_pos hmax_pos hρ_pos, fun r k hk ↦ ?_⟩
    refine (consensusPotential_nagScX_le_shift hA r k).trans ?_
    rw [← tmRho_def, show lapLambdaMax A * tmRho A ^ (k - 1) =
      (lapLambdaMax A / tmRho A) * tmRho A ^ k by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      field_simp [hρ_pos.ne']]

/-- Global $O((1 - \sqrt{\lambda_2 / \lambda_N})^k)$ potential convergence of `nagScX` for
all `k : ℕ` when `lapLambdaTwo A < lapLambdaMax A`. -/
theorem exists_consensusPotential_nagScX_le {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (hLt : lapLambdaTwo A < lapLambdaMax A) :
    ∃ C > 0, ∀ r : V → ℝ, ∀ k : ℕ,
      consensusPotential A (nagScX A r k) ≤
        C * (1 - Real.sqrt (lapLambdaTwo A / lapLambdaMax A)) ^ k *
          ‖WithLp.toLp 2 (r - consensusAvgVec r)‖ ^ 2 := by
  have hmax_pos : 0 < lapLambdaMax A := lt_of_lt_of_le (lapLambdaTwo_pos hA) hLt.le
  have hρ_pos : 0 < tmRho A := (tmRho_pos_iff hA).mpr hLt
  have hρ_lt : tmRho A < 1 := tmRho_lt_one hA
  refine ⟨lapLambdaMax A / tmRho A, div_pos hmax_pos hρ_pos, fun r k ↦ ?_⟩
  refine (consensusPotential_nagScX_le_shift hA r k).trans ?_
  rw [← tmRho_def]
  rcases k with _ | k
  · simp only [Nat.zero_sub, pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hρ_pos]; nlinarith) (sq_nonneg _)
  · rw [Nat.add_sub_cancel, show lapLambdaMax A * tmRho A ^ k =
      (lapLambdaMax A / tmRho A) * tmRho A ^ (k + 1) by
      rw [pow_succ]; field_simp [hρ_pos.ne']]

/-- Asymptotic average consensus of NAG-SC `nagScX` on any nontrivial connected graph. -/
theorem tendsto_nagScX {A : Matrix V V ℝ} (hA : IsUndirectedConnectedGraph A)
    (r : V → ℝ) (v : V) :
    Tendsto (fun k ↦ nagScX A r k v) atTop (𝓝 ((∑ w, r w) / Fintype.card V)) := by
  obtain ⟨C, _, hbound⟩ := exists_consensusPotential_nagScX_le_of_two_le hA
  exact tendsto_apply_of_exp_consensusPotential hA (r₀ := tmRho A)
    (D := C * ‖WithLp.toLp 2 (r - consensusAvgVec r)‖ ^ 2) (tmRho_nonneg hA) (tmRho_lt_one hA)
    (fun k ↦ consensusAvgVec_nagScX hA.isWeightBalanced r k)
    (fun k hk ↦ (hbound r k hk).trans_eq (by rw [← tmRho_def]; ring)) v

/-- Strict hierarchy of convergence factors when `lapLambdaTwo A < lapLambdaMax A`:
`tmRho A ^ 2 < 1 - √(λ_2 / λ_N) < 1 - λ_2 / λ_N`. -/
theorem tmRho_sq_lt_nagSc_and_gd_rate {A : Matrix V V ℝ}
    (hA : IsUndirectedConnectedGraph A) (hLt : lapLambdaTwo A < lapLambdaMax A) :
    tmRho A ^ 2 < 1 - Real.sqrt (lapLambdaTwo A / lapLambdaMax A) ∧
      1 - Real.sqrt (lapLambdaTwo A / lapLambdaMax A) <
        1 - lapLambdaTwo A / lapLambdaMax A := by
  have htwo_pos : 0 < lapLambdaTwo A := lapLambdaTwo_pos hA
  have hmax_pos : 0 < lapLambdaMax A := lt_of_lt_of_le htwo_pos hLt.le
  have hρ_pos : 0 < tmRho A := (tmRho_pos_iff hA).mpr hLt
  set q : ℝ := Real.sqrt (lapLambdaTwo A / lapLambdaMax A)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (div_pos htwo_pos hmax_pos)
  have hq_lt : q < 1 := by linarith [tmRho_def A]
  have hq_sq : q ^ 2 = lapLambdaTwo A / lapLambdaMax A :=
    Real.sq_sqrt (div_nonneg htwo_pos.le hmax_pos.le)
  refine ⟨by rw [sq]; nlinarith [tmRho_def A], by rw [← hq_sq]; nlinarith⟩

end NAGSC

/-! ### 3. Concrete Witnesses on $K_2$ and $P_3$ -/

section Witnesses

/-- Concrete finite-step convergence witness on $K_2$: Triple Momentum reaches exact average
consensus in two steps (`k = 2`) for every initial reference vector `r : Fin 2 → ℝ`. -/
theorem tmX_completeGraph_two_two (r : Fin 2 → ℝ) :
    tmX ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ) r 2 = consensusAvgVec r :=
  tmX_eq_consensusAvgVec_of_lapLambdaTwo_eq completeGraph_two_adjMatrix_isUndirectedConnectedGraph
    (completeGraph_two_adjMatrix_lapLambdaTwo.trans completeGraph_two_adjMatrix_lapLambdaMax.symm)
    r le_rfl

/-- Concrete finite-step convergence witness on $K_2$: NAG-SC reaches exact average consensus in
two steps (`k = 2`) for every initial reference vector `r : Fin 2 → ℝ`. -/
theorem nagScX_completeGraph_two_two (r : Fin 2 → ℝ) :
    nagScX ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ) r 2 = consensusAvgVec r :=
  nagScX_eq_consensusAvgVec_of_lapLambdaTwo_eq
    completeGraph_two_adjMatrix_isUndirectedConnectedGraph
    (completeGraph_two_adjMatrix_lapLambdaTwo.trans completeGraph_two_adjMatrix_lapLambdaMax.symm)
    r le_rfl

private lemma lapLambda_fin_three_eq {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsUndirectedConnectedGraph A) {u₁ u₂ : Fin 3 → ℝ} {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (heig₁ : A.outLaplacian *ᵥ u₁ = μ₁ • u₁) (heig₂ : A.outLaplacian *ᵥ u₂ = μ₂ • u₂) :
    lapLambdaTwo A = μ₁ ∧ lapLambdaMax A = μ₂ := by
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have hmem_eig : ∀ {u : Fin 3 → ℝ} {μ : ℝ}, u ≠ 0 → A.outLaplacian *ᵥ u = μ • u →
      ∃ i : Fin (Fintype.card (Fin 3)), ascOutLapEigenvalues A i = μ := fun {u μ} hu heig ↦ by
    by_contra! hne; apply hu
    have hdot0 : ∀ i : Fin (Fintype.card (Fin 3)),
        u ⬝ᵥ ⇑(consensusEigenbasis A hA i) = 0 := fun i ↦ by
      have h1 : (A.outLaplacian *ᵥ u) ⬝ᵥ ⇑(consensusEigenbasis A hA i) =
          μ * (u ⬝ᵥ ⇑(consensusEigenbasis A hA i)) := by rw [heig, smul_dotProduct, smul_eq_mul]
      have h2 : (A.outLaplacian *ᵥ u) ⬝ᵥ ⇑(consensusEigenbasis A hA i) =
          ascOutLapEigenvalues A i * (u ⬝ᵥ ⇑(consensusEigenbasis A hA i)) := by
        rw [dotProduct_outLaplacian_comm hA.symm, outLaplacian_mulVec_consensusEigenbasis A hA i,
          dotProduct_smul, smul_eq_mul]
      exact (mul_eq_zero.mp (by linarith :
        (ascOutLapEigenvalues A i - μ) * (u ⬝ᵥ ⇑(consensusEigenbasis A hA i)) = 0)).resolve_left
        (sub_ne_zero.mpr (hne i))
    have hexp := consensusEigenbasis_expansion A hA u
    rw [hdot0 ⟨0, Fintype.card_pos⟩, zero_smul, zero_add] at hexp
    exact hexp.trans (Finset.sum_eq_zero fun m _ ↦ by rw [hdot0 _, zero_smul])
  obtain ⟨i₁, hi₁⟩ := hmem_eig hu₁ heig₁; obtain ⟨i₂, hi₂⟩ := hmem_eig hu₂ heig₂
  let idx0 : Fin (Fintype.card (Fin 3)) := ⟨0, Fintype.card_pos⟩
  let idx1 : Fin (Fintype.card (Fin 3)) := ⟨1, Fintype.one_lt_card⟩
  let idx2 : Fin (Fintype.card (Fin 3)) :=
    ⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have h0 : ascOutLapEigenvalues A idx0 = 0 := ascOutLapEigenvalues_zero hA
  have h12 : ascOutLapEigenvalues A idx1 ≤ ascOutLapEigenvalues A idx2 :=
    ascOutLapEigenvalues_mono A (by change 1 ≤ Fintype.card (Fin 3) - 1; omega)
  have htri : ∀ j : Fin (Fintype.card (Fin 3)), j = idx0 ∨ j = idx1 ∨ j = idx2 := fun j ↦ by
    have hj := j.isLt; simp only [Fin.ext_iff, idx0, idx1, idx2]; omega
  rw [lapLambdaTwo_def, lapLambdaMax_def]
  change ascOutLapEigenvalues A idx1 = μ₁ ∧ ascOutLapEigenvalues A idx2 = μ₂
  rcases htri i₁ with h1 | h1 | h1 <;> rcases htri i₂ with h2 | h2 | h2 <;>
    rw [h1] at hi₁ <;> rw [h2] at hi₂
  all_goals first | exact ⟨hi₁, hi₂⟩ | linarith

/-- The real adjacency matrix of $P_3$ represents an undirected connected weighted graph. -/
theorem pathGraph_three_adjMatrix_isUndirectedConnectedGraph :
    IsUndirectedConnectedGraph ((SimpleGraph.pathGraph 3).adjMatrix ℝ) := by
  rw [isUndirectedConnectedGraph_iff]
  refine ⟨(SimpleGraph.pathGraph 3).isNonnegWeightMatrix_adjMatrix,
    (SimpleGraph.pathGraph 3).isSymm_adjMatrix, fun i ↦ by simp, ?_⟩
  rw [(SimpleGraph.pathGraph 3).isStronglyConnected_adjMatrix_iff (R := ℝ)]
  intro i j
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by decide
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by decide
  fin_cases i <;> fin_cases j
  exacts [SimpleGraph.Reachable.refl _, h01.reachable, h01.reachable.trans h12.reachable,
    h01.symm.reachable, SimpleGraph.Reachable.refl _, h12.reachable,
    h12.symm.reachable.trans h01.symm.reachable, h12.symm.reachable, SimpleGraph.Reachable.refl _]

private lemma pathGraph_three_lapLambda_pair :
    lapLambdaTwo ((SimpleGraph.pathGraph 3).adjMatrix ℝ) = 1 ∧
      lapLambdaMax ((SimpleGraph.pathGraph 3).adjMatrix ℝ) = 3 := by
  refine lapLambda_fin_three_eq pathGraph_three_adjMatrix_isUndirectedConnectedGraph
    (u₁ := ![(1 : ℝ), 0, -1]) (u₂ := ![(1 : ℝ), -2, 1]) zero_lt_one (by norm_num)
    (fun h ↦ by have := congr_fun h 0; norm_num at this)
    (fun h ↦ by have := congr_fun h 0; norm_num at this) ?_ ?_
  · ext i; rw [outLaplacian_mulVec_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
  · ext i; rw [outLaplacian_mulVec_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj] <;> norm_num

/-- On $P_3$, the algebraic connectivity `lapLambdaTwo` equals `1`. -/
theorem pathGraph_three_adjMatrix_lapLambdaTwo :
    lapLambdaTwo ((SimpleGraph.pathGraph 3).adjMatrix ℝ) = 1 := pathGraph_three_lapLambda_pair.1

/-- On $P_3$, the largest Laplacian eigenvalue `lapLambdaMax` equals `3`. -/
theorem pathGraph_three_adjMatrix_lapLambdaMax :
    lapLambdaMax ((SimpleGraph.pathGraph 3).adjMatrix ℝ) = 3 := pathGraph_three_lapLambda_pair.2

/-- Concrete strict rate-hierarchy witness on $P_3$ ($\lambda_2 = 1 < \lambda_3 = 3$):
`tmRho A ^ 2 < 1 - √(1 / 3) < 2 / 3`. -/
theorem pathGraph_three_rate_comparison :
    let A := (SimpleGraph.pathGraph 3).adjMatrix ℝ
    tmRho A ^ 2 < 1 - Real.sqrt (1 / 3 : ℝ) ∧ 1 - Real.sqrt (1 / 3 : ℝ) < (2 / 3 : ℝ) := by
  intro A
  have h := tmRho_sq_lt_nagSc_and_gd_rate pathGraph_three_adjMatrix_isUndirectedConnectedGraph
    (by rw [pathGraph_three_adjMatrix_lapLambdaTwo, pathGraph_three_adjMatrix_lapLambdaMax]
        norm_num)
  rw [pathGraph_three_adjMatrix_lapLambdaTwo, pathGraph_three_adjMatrix_lapLambdaMax] at h
  exact ⟨h.1, by linarith [h.2]⟩

end Witnesses

end Papers.arxiv_2206_09916
