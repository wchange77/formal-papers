module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liping Zhang, Juanjuan Xu, Huanshui Zhang,
   Lihua Xie, "Distributed Optimal Control and Application to Consensus of Multi-Agent Systems",
   arXiv:2309.12577, https://arxiv.org/abs/2309.12577. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12577.CentralizedLQR
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import PaperLib.Analysis.Complex.UnitDiskStability
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Distributed Relative-Error Consensus, Observer Gain LMI, and Convergence-Rate Bounds

Formalizes the distributed relative-error observer-based consensus controller, closed-loop error
and observer-error dynamics, observer gain LMI, traditional Laplacian consensus, and spectral-radius
and Euclidean norm bounds from `Optimal-Consensus0922.tex` (`arXiv:2309.12577v1`).

## Main declarations

- `Papers.arxiv_2309_12577.distributedErrorControl`,
  `Papers.arxiv_2309_12577.distributedErrorSys`,
  `Papers.arxiv_2309_12577.distributedErrorAgentTraj`,
  `Papers.arxiv_2309_12577.distributedErrorObsTraj`.
- `Papers.arxiv_2309_12577.errorObsTilde`, `Papers.arxiv_2309_12577.stackErrorObsTilde`,
  `Papers.arxiv_2309_12577.tildeAEc`, `Papers.arxiv_2309_12577.omegaE`,
  `Papers.arxiv_2309_12577.barAEc`, `Papers.arxiv_2309_12577.augErrorVec`.
- `Papers.arxiv_2309_12577.theorem1_errorObserver_tendsto`,
  `Papers.arxiv_2309_12577.achievesConsensus_of_preconnected_of_edge_tendsto`,
  `Papers.arxiv_2309_12577.theorem1_errorConsensus`,
  `Papers.arxiv_2309_12577.theorem1_errorConsensus_unique_posDef`,
  `Papers.arxiv_2309_12577.theorem1_errorConsensus_posDef_Q`.
- `Papers.arxiv_2309_12577.observerGainLMI`,
  `Papers.arxiv_2309_12577.posSemidef_neg_observerGainLMI_iff`,
  `Papers.arxiv_2309_12577.isSchurStable_of_observerGainLMI`,
  `Papers.arxiv_2309_12577.traditionalConsensusControl`,
  `Papers.arxiv_2309_12577.spectralRadius_barA_ec`,
  `Papers.arxiv_2309_12577.norm_augErrorVec_succ_le`,
  `Papers.arxiv_2309_12577.exists_augError_geometric_bound`.

## Source correspondence

- `Optimal-Consensus0922.tex` Section 2.1 Eq. (4) (L643–647).
- `Optimal-Consensus0922.tex` Section 3.1 Eq. (13), Eq. (14), Theorem 1 (L750–895, Eq. (15),
  Eq. (16), Eq. (18), Eq. (19), Eq. (21)), and LMIs (22)–(23) (L897–918).
- `Optimal-Consensus0922.tex` Section 3.2 Eq. (30) (L1155–1200) and Theorem 2
  geometric bound (L1058–1067).

## Formalization Notes

- In Theorem 1 (L817, L888), under `Q ⪰ 0` alone, existence of `P_e ≻ 0` solving the error DARE
  does not force Schur stability of `\tilde{A} + \bar{B} K_e` unless `P_e` is stabilizing (e.g.,
  unique positive definite DARE solution as in Lemma 1, or under `Q.PosDef`).
- In LMIs (22)–(23) (L901–917), `L901` writes `ρ > 0` without `ρ < 1`; feasibility of LMI (22)
  certifies Schur stability of `\tilde{A}_{ec}` when `ρ < 1`.
- Eq. (30) (L1161–1169) bounds the one-step Euclidean norm by `\rho(\bar{A}_{ec})`; because
  `\bar{A}_{ec}` has off-diagonal block `\Omega_e`, the sharp one-step factor is
  `‖toEuclideanCLM barAEc‖`, while `\rho(\bar{A}_{ec}) < 1` yields multi-step decay.
-/

public section

open Filter Matrix
open scoped Kronecker Matrix Topology ENNReal

namespace Papers.arxiv_2309_12577

/-! ### Observer gain linear matrix inequality -/

section ObserverGainLMI
variable {d : Type*}

/-- Symmetric block matrix `fromBlocks (-(ρ • 1)) Mᵀ M (-1)` encoding `Mᵀ M ⪯ ρ I` as an LMI. -/
@[nolint defsWithUnderscore]
def observerGainLMI [DecidableEq d] (M : Matrix d d ℝ) (ρ : ℝ) : Matrix (d ⊕ d) (d ⊕ d) ℝ :=
  Matrix.fromBlocks (-(ρ • (1 : Matrix d d ℝ))) Mᵀ M (-(1 : Matrix d d ℝ))
lemma observerGainLMI_def [DecidableEq d] (M : Matrix d d ℝ) (ρ : ℝ) : observerGainLMI M ρ =
    Matrix.fromBlocks (-(ρ • (1 : Matrix d d ℝ))) Mᵀ M (-(1 : Matrix d d ℝ)) := Eq.symm rfl

private lemma dotProduct_neg_observerGainLMI_elim [Fintype d] [DecidableEq d]
    (M : Matrix d d ℝ) (ρ : ℝ) (u v : d → ℝ) :
    Sum.elim u v ⬝ᵥ ((-observerGainLMI M ρ) *ᵥ Sum.elim u v) =
      u ⬝ᵥ ((ρ • (1 : Matrix d d ℝ) - Mᵀ * M) *ᵥ u) + (v - M *ᵥ u) ⬝ᵥ (v - M *ᵥ u) := by
  have hneg : -observerGainLMI M ρ =
      Matrix.fromBlocks (ρ • (1 : Matrix d d ℝ)) (-Mᵀ) (-M) (1 : Matrix d d ℝ) := by
    ext (i | i) (j | j) <;> simp [observerGainLMI]
  have hsum : ∀ x y : d → ℝ, Sum.elim u v ⬝ᵥ Sum.elim x y = u ⬝ᵥ x + v ⬝ᵥ y := fun x y ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  have hMt : u ⬝ᵥ (Mᵀ *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hMtM : u ⬝ᵥ ((Mᵀ * M) *ᵥ u) = (M *ᵥ u) ⬝ᵥ (M *ᵥ u) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hneg, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hsum]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.sub_mulVec,
    dotProduct_add, dotProduct_sub, sub_dotProduct, dotProduct_neg, dotProduct_smul, smul_eq_mul,
    hMt, hMtM, dotProduct_comm (M *ᵥ u) v]; ring

/-- Schur-complement equivalence: `(-observerGainLMI M ρ).PosSemidef ↔ (ρ • 1 - Mᵀ * M).PosSemidef`.
-/
theorem posSemidef_neg_observerGainLMI_iff [Fintype d] [DecidableEq d] (M : Matrix d d ℝ) (ρ : ℝ) :
    (-observerGainLMI M ρ).PosSemidef ↔ (ρ • (1 : Matrix d d ℝ) - Mᵀ * M).PosSemidef := by
  have hL : (-observerGainLMI M ρ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, observerGainLMI_def]
    simp [Matrix.fromBlocks_transpose]
  have hS : (ρ • (1 : Matrix d d ℝ) - Mᵀ * M).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]; simp [Matrix.transpose_sub, transpose_mul]
  refine ⟨fun h ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hS fun u ↦ ?_,
    fun h ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hL fun w ↦ ?_⟩
  · simpa only [star_trivial, dotProduct_neg_observerGainLMI_elim, sub_self, zero_dotProduct,
      add_zero] using h.dotProduct_mulVec_nonneg (Sum.elim u (M *ᵥ u))
  · simp only [star_trivial]; rw [← Sum.elim_comp_inl_inr w, dotProduct_neg_observerGainLMI_elim]
    exact add_nonneg (by simpa only [star_trivial] using h.dotProduct_mulVec_nonneg (w ∘ Sum.inl))
      (dotProduct_self_star_nonneg _)

/-- Quadratic contraction `(M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ ρ * (x ⬝ᵥ x)` from `observerGainLMI`. -/
theorem mulVec_dotProduct_le_of_observerGainLMI [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} {ρ : ℝ} (hlmi : (-observerGainLMI M ρ).PosSemidef) (x : d → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ ρ * (x ⬝ᵥ x) := by
  have hnn : 0 ≤ x ⬝ᵥ ((ρ • (1 : Matrix d d ℝ) - Mᵀ * M) *ᵥ x) := by
    simpa only [star_trivial] using
      ((posSemidef_neg_observerGainLMI_iff M ρ).mp hlmi).dotProduct_mulVec_nonneg x
  have hMtM : x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hMtM] at hnn; linarith

/-- If `ρ < 1` and `(-observerGainLMI M ρ).PosSemidef`, then `M` is Schur stable. -/
theorem isSchurStable_of_observerGainLMI [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} {ρ : ℝ} (hρ : ρ < 1) (hlmi : (-observerGainLMI M ρ).PosSemidef) :
    M.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_eigenvalue_norm_lt_one]
  intro z v hv_ne hMv
  let x : d → ℝ := fun i ↦ (v i).re; let y : d → ℝ := fun i ↦ (v i).im
  have hxy_pos : 0 < x ⬝ᵥ x + y ⬝ᵥ y := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    have hi₀_pos : 0 < (x i₀) ^ 2 + (y i₀) ^ 2 := by
      by_contra! hle
      exact hi₀ (Complex.ext (by simpa [x] using (by nlinarith : x i₀ = 0))
        (by simpa [y] using (by nlinarith : y i₀ = 0)))
    refine hi₀_pos.trans_le ?_; simp only [dotProduct, ← Finset.sum_add_distrib, sq]
    exact Finset.single_le_sum
      (fun i _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Finset.mem_univ i₀)
  have hMx : M *ᵥ x = fun i ↦ (z * v i).re := by
    ext i; simpa [x, Matrix.mulVec, dotProduct, Complex.re_sum] using
      congrArg Complex.re (congrFun hMv i)
  have hMy : M *ᵥ y = fun i ↦ (z * v i).im := by
    ext i; simpa [y, Matrix.mulVec, dotProduct, Complex.im_sum] using
      congrArg Complex.im (congrFun hMv i)
  have heigen_sq : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) + (M *ᵥ y) ⬝ᵥ (M *ᵥ y) = ‖z‖ ^ 2 * (x ⬝ᵥ x + y ⬝ᵥ y) := by
    have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      have h := Complex.normSq_eq_norm_sq z; rwa [Complex.normSq_apply, ← sq, ← sq] at h
    rw [hMx, hMy]; simp only [dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum, ← hns,
      Complex.mul_re, Complex.mul_im]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [x, y]; ring
  have hbound : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) + (M *ᵥ y) ⬝ᵥ (M *ᵥ y) ≤ ρ * (x ⬝ᵥ x + y ⬝ᵥ y) := by
    linarith [mulVec_dotProduct_le_of_observerGainLMI hlmi x,
      mulVec_dotProduct_le_of_observerGainLMI hlmi y]
  have hsq_lt : ‖z‖ ^ 2 < 1 := by nlinarith [heigen_sq, hbound, hxy_pos, hρ]
  nlinarith [norm_nonneg z]
end ObserverGainLMI

/-! ### Distributed relative-error controller and coupling matrices -/

section DistributedControlAndCoupling
variable {V n : Type*} {m : V → Type*}

section ControlLaw
variable {G : Digraph V} [Fintype V] [DecidableRel G.Adj] [Fintype n]
  (Ke : Matrix (Σ i : V, m i) (ErrorEdge G × n) ℝ) (eHat : V → ErrorEdge G × n → ℝ)
/-- Distributed relative-error feedback control `u_i*(k) = K_{ei} \hat{e}_i(k)` for agent `i`. -/
@[nolint defsWithUnderscore]
def distributedErrorControl (i : V) : m i → ℝ := errFeedbackBlock Ke i *ᵥ eHat i
lemma distributedErrorControl_def (i : V) :
    distributedErrorControl Ke eHat i = errFeedbackBlock Ke i *ᵥ eHat i := Eq.symm rfl
@[simp] lemma distributedErrorControl_apply (i : V) (β : m i) :
    distributedErrorControl Ke eHat i β = (errFeedbackBlock Ke i *ᵥ eHat i) β := Eq.symm rfl
lemma stackInput_distributedErrorControl_apply (i : V) (β : m i) :
    stackInput (distributedErrorControl Ke eHat) ⟨i, β⟩ =
      (errFeedbackBlock Ke i *ᵥ eHat i) β := Eq.symm rfl
end ControlLaw

/-- Agent `i`'s input term `\bar{B}_i u_i*(k)` plus emulated remote terms
`∑_{j ≠ i} \bar{B}_j K_{ej} \hat{e}_i(k)` collapses to `(\bar{B} K_e) \hat{e}_i(k)`. -/
theorem barB_agent_add_sum_erase_mulVec [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] [Fintype n] [∀ i, Fintype (m i)] (B : ∀ i : V, Matrix n (m i) ℝ)
    (Ke : Matrix (Σ i : V, m i) (ErrorEdge G × n) ℝ) (eHat : V → ErrorEdge G × n → ℝ) (i : V) :
    barBAgent G B i *ᵥ distributedErrorControl Ke eHat i +
        (∑ j ∈ Finset.univ.erase i, (barBAgent G B j * errFeedbackBlock Ke j) *ᵥ eHat i) =
      (barB G B * Ke) *ᵥ eHat i := by
  rw [distributedErrorControl_def, Matrix.mulVec_mulVec,
    Finset.add_sum_erase Finset.univ
      (fun j ↦ (barBAgent G B j * errFeedbackBlock Ke j) *ᵥ eHat i) (Finset.mem_univ i),
    barB_mul_eq_sum]; ext r
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Under `neighborErrorMeas G i`, `H_i e(k)` extracts local neighbor errors `x_i(k) - x_j(k)`. -/
lemma neighborErrorMeas_mulVec_errorVector_apply [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] [Fintype n] [DecidableEq n] (x : V → n → ℝ) (i : V)
    (j : { j : V // G.Adj j i }) (α : n) :
    (neighborErrorMeas G i *ᵥ errorVector G x) (j, α) = x i α - x j.1 α := by
  rw [neighborErrorMeas_mulVec_apply, errorVector_apply]

section OmegaCoupling
variable [DecidableEq V] (G : Digraph V) [∀ i, Fintype (m i)] (B : ∀ i : V, Matrix n (m i) ℝ)
  (Ke : Matrix (Σ i : V, m i) (ErrorEdge G × n) ℝ)
/-- Row-block coupling matrix `\Omega_e = [-\bar{B}_1 K_{e1} ⋯ -\bar{B}_N K_{eN}]`. -/
@[nolint defsWithUnderscore]
def omegaE : Matrix (ErrorEdge G × n) (V × (ErrorEdge G × n)) ℝ :=
  Matrix.of fun r c ↦ -(barBAgent G B c.1 * errFeedbackBlock Ke c.1) r c.2
lemma omega_e_def : omegaE G B Ke =
    Matrix.of fun r c ↦ -(barBAgent G B c.1 * errFeedbackBlock Ke c.1) r c.2 := Eq.symm rfl
@[simp] lemma omega_e_apply (r : ErrorEdge G × n) (j : V) (c : ErrorEdge G × n) :
    omegaE G B Ke r (j, c) = -(barBAgent G B j * errFeedbackBlock Ke j) r c := Eq.symm rfl
/-- Action of `omegaE` on a stacked vector decomposes into `- ∑ j, (\bar{B}_j K_{ej}) v_j`. -/
theorem omega_e_mulVec [Fintype V] [DecidableRel G.Adj] [Fintype n]
    (v : V × (ErrorEdge G × n) → ℝ) : omegaE G B Ke *ᵥ v =
      ∑ j : V, -((barBAgent G B j * errFeedbackBlock Ke j) *ᵥ fun c ↦ v (j, c)) := by
  ext r; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
end OmegaCoupling
end DistributedControlAndCoupling

section ErrorMatrices
variable {V n : Type*} {m p : V → Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
  [∀ i, Fintype (m i)] [∀ i, Fintype (p i)] (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
  (Ke : Matrix (Σ i : V, m i) (ErrorEdge G × n) ℝ)
  (H : ∀ i : V, Matrix (p i) (ErrorEdge G × n) ℝ)
  (Upsilon : ∀ i : V, Matrix (ErrorEdge G × n) (p i) ℝ)

/-- Global observer-error transition matrix `\tilde{A}_{ec}` with diagonal blocks
`\Theta_i = \tilde{A} + \bar{B} K_e - \bar{B}_i K_{ei} - \Upsilon_i H_i` and off-diagonal blocks
`-\bar{B}_j K_{ej}`. -/
@[nolint defsWithUnderscore]
def tildeAEc : Matrix (V × (ErrorEdge G × n)) (V × (ErrorEdge G × n)) ℝ :=
  Matrix.of fun r c ↦ (if r.1 = c.1 then
      tildeAErr G A + barB G B * Ke - barBAgent G B r.1 * errFeedbackBlock Ke r.1 -
        Upsilon r.1 * H r.1
    else -(barBAgent G B c.1 * errFeedbackBlock Ke c.1)) r.2 c.2
lemma tildeA_ec_def : tildeAEc G A B Ke H Upsilon = Matrix.of fun r c ↦ (if r.1 = c.1 then
      tildeAErr G A + barB G B * Ke - barBAgent G B r.1 * errFeedbackBlock Ke r.1 -
        Upsilon r.1 * H r.1
    else -(barBAgent G B c.1 * errFeedbackBlock Ke c.1)) r.2 c.2 := Eq.symm rfl
@[simp] lemma tildeA_ec_apply (i j : V) (r c : ErrorEdge G × n) :
    tildeAEc G A B Ke H Upsilon (i, r) (j, c) = (if i = j then
        tildeAErr G A + barB G B * Ke - barBAgent G B i * errFeedbackBlock Ke i -
          Upsilon i * H i
      else -(barBAgent G B j * errFeedbackBlock Ke j)) r c := Eq.symm rfl

/-- Block upper-triangular closed-loop transition matrix `\bar{A}_{ec}` for `(e(k), \tilde{e}(k))`.
-/
@[nolint defsWithUnderscore]
def barAEc : Matrix ((ErrorEdge G × n) ⊕ (V × (ErrorEdge G × n)))
    ((ErrorEdge G × n) ⊕ (V × (ErrorEdge G × n))) ℝ :=
  Matrix.fromBlocks (tildeAErr G A + barB G B * Ke) (omegaE G B Ke)
    0 (tildeAEc G A B Ke H Upsilon)
lemma barA_ec_def : barAEc G A B Ke H Upsilon = Matrix.fromBlocks
    (tildeAErr G A + barB G B * Ke) (omegaE G B Ke) 0 (tildeAEc G A B Ke H Upsilon) :=
  Eq.symm rfl
end ErrorMatrices

/-! ### Coupled observer recursion and closed-loop error dynamics -/

section CoupledObserverDynamics
variable {V n : Type*} {m p : V → Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
  [DecidableRel G.Adj] [Fintype n] [∀ i, Fintype (m i)] [∀ i, Fintype (p i)]
  (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
  (Ke : Matrix (Σ i : V, m i) (ErrorEdge G × n) ℝ)
  (H : ∀ i : V, Matrix (p i) (ErrorEdge G × n) ℝ)
  (Upsilon : ∀ i : V, Matrix (ErrorEdge G × n) (p i) ℝ)
  (x₀ : V → n → ℝ) (eHat₀ : V → ErrorEdge G × n → ℝ)

/-- Coupled discrete-time recursion `(x(k), \hat{e}(k))` driven by `u_i*(k) = K_{ei} \hat{e}_i(k)`
and the distributed global-error observer with measurement matrices `H_i` and gains `Upsilon_i`. -/
@[nolint defsWithUnderscore]
def distributedErrorSys : ℕ → (V → n → ℝ) × (V → ErrorEdge G × n → ℝ)
  | 0 => (x₀, eHat₀)
  | k + 1 =>
    let s := distributedErrorSys k; let u := distributedErrorControl Ke s.2
    (fun i ↦ A *ᵥ s.1 i + B i *ᵥ u i,
     fun i ↦ tildeAErr G A *ᵥ s.2 i + barBAgent G B i *ᵥ u i +
       (∑ j ∈ Finset.univ.erase i, (barBAgent G B j * errFeedbackBlock Ke j) *ᵥ s.2 i) +
       Upsilon i *ᵥ (H i *ᵥ errorVector G s.1 - H i *ᵥ s.2 i))
/-- Agent state trajectory projection `x(k)` of the coupled distributed error-observer system. -/
@[nolint defsWithUnderscore]
def distributedErrorAgentTraj (k : ℕ) : V → n → ℝ :=
  (distributedErrorSys G A B Ke H Upsilon x₀ eHat₀ k).1
/-- Per-agent observer estimate trajectory projection `\hat{e}(k)`. -/
@[nolint defsWithUnderscore]
def distributedErrorObsTraj (k : ℕ) : V → ErrorEdge G × n → ℝ :=
  (distributedErrorSys G A B Ke H Upsilon x₀ eHat₀ k).2
lemma distributedErrorAgentTraj_def (k : ℕ) : distributedErrorAgentTraj G A B Ke H Upsilon x₀
    eHat₀ k = (distributedErrorSys G A B Ke H Upsilon x₀ eHat₀ k).1 := Eq.symm rfl
lemma distributedErrorObsTraj_def (k : ℕ) : distributedErrorObsTraj G A B Ke H Upsilon x₀
    eHat₀ k = (distributedErrorSys G A B Ke H Upsilon x₀ eHat₀ k).2 := Eq.symm rfl
@[simp] lemma distributedErrorAgentTraj_zero :
    distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ 0 = x₀ := Eq.symm rfl
@[simp] lemma distributedErrorAgentTraj_succ (k : ℕ) (i : V) :
    distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ (k + 1) i =
      A *ᵥ distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k i +
        B i *ᵥ distributedErrorControl Ke
          (distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ k) i := Eq.symm rfl

/-- `distributedErrorAgentTraj` coincides with `agentTrajectory` under `distributedErrorControl`. -/
theorem distributedErrorAgentTraj_eq_agentTrajectory (k : ℕ) :
    distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k =
      agentTrajectory A B x₀ (fun j ↦ distributedErrorControl Ke
        (distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ j)) k := by
  induction k with
  | zero => simp
  | succ k ih => ext i α; rw [distributedErrorAgentTraj_succ, agentTrajectory_succ, ih]

@[simp] lemma distributedErrorObsTraj_zero :
    distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ 0 = eHat₀ := Eq.symm rfl
@[simp] lemma distributedErrorObsTraj_succ (k : ℕ) (i : V) :
    distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ (k + 1) i =
      tildeAErr G A *ᵥ distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ k i +
        barBAgent G B i *ᵥ distributedErrorControl Ke
          (distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ k) i +
        (∑ j ∈ Finset.univ.erase i, (barBAgent G B j * errFeedbackBlock Ke j) *ᵥ
          distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ k i) +
        Upsilon i *ᵥ (H i *ᵥ errorVector G
          (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k) -
          H i *ᵥ distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ k i) := Eq.symm rfl

/-- Compact observer update
`\hat{e}_i(k+1) = (\tilde{A} + \bar{B} K_e)\hat{e}_i(k) + \Upsilon_i H_i \tilde{e}_i(k)`. -/
theorem distributedErrorObsTraj_succ_simplified (k : ℕ) (i : V) :
    distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ (k + 1) i =
      (tildeAErr G A + barB G B * Ke) *ᵥ
          distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ k i +
        Upsilon i *ᵥ (H i *ᵥ
          (errorVector G (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k) -
            distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ k i)) := by
  rw [distributedErrorObsTraj_succ, add_assoc (tildeAErr G A *ᵥ _),
    barB_agent_add_sum_erase_mulVec, ← Matrix.add_mulVec, ← Matrix.mulVec_sub]

/-- Per-agent observer estimation error `\tilde{e}_i(k) = e(k) - \hat{e}_i(k)`. -/
@[nolint defsWithUnderscore]
def errorObsTilde (k : ℕ) (i : V) : ErrorEdge G × n → ℝ :=
  errorVector G (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k) -
    distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ k i
lemma errorObsTilde_def (k : ℕ) (i : V) : errorObsTilde G A B Ke H Upsilon x₀ eHat₀ k i =
    errorVector G (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k) -
      distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ k i := Eq.symm rfl
@[simp] lemma errorObsTilde_zero (i : V) :
    errorObsTilde G A B Ke H Upsilon x₀ eHat₀ 0 i = errorVector G x₀ - eHat₀ i := Eq.symm rfl

/-- Stacked global observer error vector `\tilde{e}(k)` indexed by `V × (ErrorEdge G × n)`. -/
@[nolint defsWithUnderscore]
def stackErrorObsTilde (k : ℕ) : V × (ErrorEdge G × n) → ℝ :=
  fun q ↦ errorObsTilde G A B Ke H Upsilon x₀ eHat₀ k q.1 q.2
lemma stackErrorObsTilde_def (k : ℕ) : stackErrorObsTilde G A B Ke H Upsilon x₀ eHat₀ k =
    fun q ↦ errorObsTilde G A B Ke H Upsilon x₀ eHat₀ k q.1 q.2 := Eq.symm rfl
@[simp] lemma stackErrorObsTilde_apply (k : ℕ) (i : V) (r : ErrorEdge G × n) :
    stackErrorObsTilde G A B Ke H Upsilon x₀ eHat₀ k (i, r) =
      errorObsTilde G A B Ke H Upsilon x₀ eHat₀ k i r := Eq.symm rfl

/-- Augmented error state `Sum.elim (e(k)) (\tilde{e}(k))`. -/
@[nolint defsWithUnderscore]
def augErrorVec (k : ℕ) : (ErrorEdge G × n) ⊕ (V × (ErrorEdge G × n)) → ℝ :=
  Sum.elim (errorVector G (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k))
    (stackErrorObsTilde G A B Ke H Upsilon x₀ eHat₀ k)
lemma augErrorVec_def (k : ℕ) : augErrorVec G A B Ke H Upsilon x₀ eHat₀ k =
    Sum.elim (errorVector G (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k))
      (stackErrorObsTilde G A B Ke H Upsilon x₀ eHat₀ k) := Eq.symm rfl
@[simp] lemma augErrorVec_inl (k : ℕ) (r : ErrorEdge G × n) :
    augErrorVec G A B Ke H Upsilon x₀ eHat₀ k (Sum.inl r) =
      errorVector G (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k) r := Eq.symm rfl
@[simp] lemma augErrorVec_inr (k : ℕ) (q : V × (ErrorEdge G × n)) :
    augErrorVec G A B Ke H Upsilon x₀ eHat₀ k (Sum.inr q) =
      stackErrorObsTilde G A B Ke H Upsilon x₀ eHat₀ k q := Eq.symm rfl

/-- Closed-loop global error update
`e(k+1) = (\tilde{A}_{\mathrm{err}} + \bar{B} K_e) e(k) + \Omega_e \tilde{e}(k)`. -/
theorem errorVector_distributed_succ (k : ℕ) :
    errorVector G (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ (k + 1)) =
      (tildeAErr G A + barB G B * Ke) *ᵥ
          errorVector G (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k) +
        omegaE G B Ke *ᵥ stackErrorObsTilde G A B Ke H Upsilon x₀ eHat₀ k := by
  let x := distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀
  let eHat := distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀
  let u : ℕ → ∀ i : V, m i → ℝ := fun j ↦ distributedErrorControl Ke (eHat j)
  have hx1 := distributedErrorAgentTraj_eq_agentTrajectory G A B Ke H Upsilon x₀ eHat₀ (k + 1)
  have hx0 := distributedErrorAgentTraj_eq_agentTrajectory G A B Ke H Upsilon x₀ eHat₀ k
  have hstep : errorVector G (x (k + 1)) =
      tildeAErr G A *ᵥ errorVector G (x k) + barB G B *ᵥ stackInput (u k) := by
    rw [show x (k + 1) = _ from hx1, errorVector_agentTrajectory_eq_controlTrajectory,
      Matrix.controlTrajectory_succ, ← errorVector_agentTrajectory_eq_controlTrajectory, ← hx0]
  rw [show distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ = x from rfl, hstep,
    barB_mulVec_stackInput, omega_e_mulVec, Matrix.add_mulVec, add_assoc]; congr 1
  have hterm : ∀ j : V, barBAgent G B j *ᵥ u k j =
      (barBAgent G B j * errFeedbackBlock Ke j) *ᵥ errorVector G (x k) +
        -((barBAgent G B j * errFeedbackBlock Ke j) *ᵥ
          errorObsTilde G A B Ke H Upsilon x₀ eHat₀ k j) := fun j ↦ by
    have heHat : eHat k j = errorVector G (x k) - errorObsTilde G A B Ke H Upsilon x₀ eHat₀ k j :=
      by simp [eHat, x, errorObsTilde_def]
    rw [show u k j = errFeedbackBlock Ke j *ᵥ eHat k j from distributedErrorControl_def _ _ _,
      Matrix.mulVec_mulVec, heHat, Matrix.mulVec_sub, sub_eq_add_neg]
  simp_rw [hterm, Finset.sum_add_distrib, stackErrorObsTilde_apply]; congr 1; rw [barB_mul_eq_sum]
  ext r; simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Autonomous linear evolution `\tilde{e}(k+1) = \tilde{A}_{ec} \tilde{e}(k)` of `\tilde{e}`. -/
theorem stackErrorObsTilde_succ (k : ℕ) :
    stackErrorObsTilde G A B Ke H Upsilon x₀ eHat₀ (k + 1) =
      tildeAEc G A B Ke H Upsilon *ᵥ stackErrorObsTilde G A B Ke H Upsilon x₀ eHat₀ k := by
  ext ⟨i, r⟩; rw [stackErrorObsTilde_apply, errorObsTilde_def, errorVector_distributed_succ,
    distributedErrorObsTraj_succ_simplified]
  have hsub := (errorObsTilde_def G A B Ke H Upsilon x₀ eHat₀ k i).symm
  have hblock : ∀ (j : V) (c : ErrorEdge G × n), tildeAEc G A B Ke H Upsilon (i, r) (j, c) =
      (if i = j then (tildeAErr G A + barB G B * Ke - Upsilon i * H i) r c else 0) -
        (barBAgent G B j * errFeedbackBlock Ke j) r c := fun j c ↦ by
    rw [tildeA_ec_apply]; split_ifs with hij
    · subst hij; simp only [Matrix.sub_apply]; ring
    · simp
  have hrhs : (tildeAEc G A B Ke H Upsilon *ᵥ
      stackErrorObsTilde G A B Ke H Upsilon x₀ eHat₀ k) (i, r) =
      ((tildeAErr G A + barB G B * Ke - Upsilon i * H i) *ᵥ
          errorObsTilde G A B Ke H Upsilon x₀ eHat₀ k i) r +
        (omegaE G B Ke *ᵥ stackErrorObsTilde G A B Ke H Upsilon x₀ eHat₀ k) r := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hblock, omega_e_apply,
      stackErrorObsTilde_apply, sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [sub_eq_add_neg]; congr 1; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hrhs, Matrix.sub_mulVec, hsub, Matrix.mulVec_mulVec _ (Upsilon i) (H i)]
  simp only [Pi.sub_apply, Pi.add_apply, ← hsub, Matrix.mulVec_sub]; ring

/-- One-step augmented evolution `augErrorVec (k + 1) = \bar{A}_{ec} *ᵥ augErrorVec k`. -/
theorem augErrorVec_succ (k : ℕ) :
    augErrorVec G A B Ke H Upsilon x₀ eHat₀ (k + 1) =
      barAEc G A B Ke H Upsilon *ᵥ augErrorVec G A B Ke H Upsilon x₀ eHat₀ k := by
  rw [augErrorVec_def, augErrorVec_def, barA_ec_def, Matrix.fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add,
    errorVector_distributed_succ, stackErrorObsTilde_succ]
end CoupledObserverDynamics

/-! ### Matrix powers, Schur stability, and distributed consensus theorems -/

section ConsensusPropagate
variable {V n : Type*}
/-- If `G.toSimpleGraphInclusive` is preconnected and `x_i(k) - x_j(k) → 0` along every directed
arc `G.Adj j i`, then `x` achieves pairwise consensus across all pairs of agents. -/
theorem achievesConsensus_of_preconnected_of_edge_tendsto {G : Digraph V}
    (hG : G.toSimpleGraphInclusive.Preconnected) {x : ℕ → V → n → ℝ}
    (hedge : ∀ i j : V, G.Adj j i → Tendsto (fun k ↦ x k i - x k j) atTop (𝓝 0)) :
    AchievesConsensus x := by
  intro i j; obtain ⟨w⟩ := hG i j
  induction w with
  | nil => simp
  | @cons a b c hab _ ih =>
    have hstep : Tendsto (fun k ↦ x k a - x k b) atTop (𝓝 0) :=
      hab.2.elim (fun h ↦ by simpa only [neg_sub, neg_zero] using (hedge b a h).neg) (hedge a b)
    simpa [sub_add_sub_cancel] using hstep.add ih
end ConsensusPropagate

section PowersAndSeparation
variable {V n : Type*} {m p : V → Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
  [DecidableRel G.Adj] [Fintype n] [DecidableEq n] [∀ i, Fintype (m i)] [∀ i, Fintype (p i)]
  (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
  (Ke : Matrix (Σ i : V, m i) (ErrorEdge G × n) ℝ)
  (H : ∀ i : V, Matrix (p i) (ErrorEdge G × n) ℝ)
  (Upsilon : ∀ i : V, Matrix (ErrorEdge G × n) (p i) ℝ)

/-- `\bar{A}_{ec}` is Schur stable iff both `\tilde{A}_{\mathrm{err}} + \bar{B} K_e` and
`\tilde{A}_{ec}` are Schur stable. -/
theorem isSchurStable_barA_ec_iff :
    (barAEc G A B Ke H Upsilon).IsSchurStable ↔
      (tildeAErr G A + barB G B * Ke).IsSchurStable ∧
        (tildeAEc G A B Ke H Upsilon).IsSchurStable := by
  rw [barA_ec_def]; exact Matrix.isSchurStable_fromBlocks_zero₂₁ _ _ _

/-- Matrix-power formula `\tilde{e}(k) = (\tilde{A}_{ec} ^ k) \tilde{e}(0)`. -/
theorem stackErrorObsTilde_eq_pow (x₀ : V → n → ℝ) (eHat₀ : V → ErrorEdge G × n → ℝ) (k : ℕ) :
    stackErrorObsTilde G A B Ke H Upsilon x₀ eHat₀ k =
      (tildeAEc G A B Ke H Upsilon ^ k) *ᵥ stackErrorObsTilde G A B Ke H Upsilon x₀ eHat₀ 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [stackErrorObsTilde_succ, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Matrix-power formula `augErrorVec k = (\bar{A}_{ec} ^ k) *ᵥ augErrorVec 0`. -/
theorem augErrorVec_eq_pow (x₀ : V → n → ℝ) (eHat₀ : V → ErrorEdge G × n → ℝ) (k : ℕ) :
    augErrorVec G A B Ke H Upsilon x₀ eHat₀ k =
      (barAEc G A B Ke H Upsilon ^ k) *ᵥ augErrorVec G A B Ke H Upsilon x₀ eHat₀ 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [augErrorVec_succ, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Sharp one-step Euclidean `ℓ²` operator-norm bound:
`‖augErrorVec (k + 1)‖₂ ≤ ‖toEuclideanCLM barAEc‖ * ‖augErrorVec k‖₂`. -/
theorem norm_augErrorVec_succ_le (x₀ : V → n → ℝ) (eHat₀ : V → ErrorEdge G × n → ℝ) (k : ℕ) :
    ‖WithLp.toLp 2 (augErrorVec G A B Ke H Upsilon x₀ eHat₀ (k + 1))‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (barAEc G A B Ke H Upsilon)‖ *
        ‖WithLp.toLp 2 (augErrorVec G A B Ke H Upsilon x₀ eHat₀ k)‖ := by
  rw [augErrorVec_succ, ← Matrix.toEuclideanCLM_toLp]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (barAEc G A B Ke H Upsilon)).le_opNorm _
end PowersAndSeparation

section ErrorConsensusTheorems
variable {V n : Type*} {m p : V → Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
  [DecidableRel G.Adj] [Fintype n] [DecidableEq n] [∀ i, Fintype (m i)] [∀ i, Fintype (p i)]
  {A : Matrix n n ℝ} {B : ∀ i : V, Matrix n (m i) ℝ}
  {Ke : Matrix (Σ i : V, m i) (ErrorEdge G × n) ℝ}
  {H : ∀ i : V, Matrix (p i) (ErrorEdge G × n) ℝ}
  {Upsilon : ∀ i : V, Matrix (ErrorEdge G × n) (p i) ℝ}

/-- If `\tilde{A}_{ec}` is Schur stable, every agent's distributed observer estimate `\hat{e}_i(k)`
converges to `e(k)` both coordinatewise and in Euclidean `ℓ²` norm. -/
theorem theorem1_errorObserver_tendsto (hAec : (tildeAEc G A B Ke H Upsilon).IsSchurStable)
    (x₀ : V → n → ℝ) (eHat₀ : V → ErrorEdge G × n → ℝ) (i : V) :
    Tendsto (fun k ↦ distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ k i -
        errorVector G (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖WithLp.toLp 2 (distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ k i -
        errorVector G (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k))‖) atTop (𝓝 0) := by
  have hstack : Tendsto (stackErrorObsTilde G A B Ke H Upsilon x₀ eHat₀) atTop (𝓝 0) :=
    (tendsto_pow_mulVec_zero_of_isSchurStable hAec
      (stackErrorObsTilde G A B Ke H Upsilon x₀ eHat₀ 0)).congr
      fun k ↦ (stackErrorObsTilde_eq_pow G A B Ke H Upsilon x₀ eHat₀ k).symm
  have htilde_i : Tendsto (fun k ↦ errorObsTilde G A B Ke H Upsilon x₀ eHat₀ k i) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds] at hstack ⊢; exact fun r ↦ by simpa using hstack (i, r)
  have hdiff : Tendsto (fun k ↦ distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ k i -
      errorVector G (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k)) atTop (𝓝 0) := by
    have hneg := htilde_i.neg; rw [neg_zero] at hneg
    exact hneg.congr fun k ↦ by simp [errorObsTilde_def]
  refine ⟨hdiff, ?_⟩
  let e := (WithLp.linearEquiv 2 ℝ (ErrorEdge G × n → ℝ)).toContinuousLinearEquiv
  have hlp := (e.symm.continuous.tendsto 0).comp hdiff; rw [map_zero] at hlp
  exact tendsto_zero_iff_norm_tendsto_zero.mp hlp

/-- Uniform geometric Euclidean `ℓ²` decay of `augErrorVec` when `\bar{A}_{ec}` is Schur stable. -/
theorem exists_augError_geometric_bound (hbar : (barAEc G A B Ke H Upsilon).IsSchurStable) :
    ∃ a > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (x₀ : V → n → ℝ) (eHat₀ : V → ErrorEdge G × n → ℝ) (k : ℕ),
        ‖WithLp.toLp 2 (augErrorVec G A B Ke H Upsilon x₀ eHat₀ k)‖ ≤
          a * γ ^ k * ‖WithLp.toLp 2 (augErrorVec G A B Ke H Upsilon x₀ eHat₀ 0)‖ := by
  obtain ⟨a, ha, γ, hγ, hbound⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hbar
  exact ⟨a, ha, γ, hγ, fun x₀ eHat₀ k ↦ by
    rw [augErrorVec_eq_pow]; exact hbound k (augErrorVec G A B Ke H Upsilon x₀ eHat₀ 0)⟩

section WithGain
variable [DecidableEq (Σ i, m i)] {Q : Matrix n n ℝ} {R : ∀ i : V, Matrix (m i) (m i) ℝ}
  {Pe : Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ}

/-- Distributed relative-error consensus under a stabilizing DARE solution `Pe` and Schur-stable
`\tilde{A}_{ec}`: `\bar{A}_{ec}` is Schur stable, `e(k) → 0`, and consensus holds whenever
`G.toSimpleGraphInclusive` is preconnected (in particular when `G.IsStronglyConnected`). -/
theorem theorem1_errorConsensus
    (hDARE : Matrix.IsStabilizingDARE (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe)
    (hKe : Ke = centralizedErrorGain G A B R Pe)
    (hAec : (tildeAEc G A B Ke H Upsilon).IsSchurStable) :
    (barAEc G A B Ke H Upsilon).IsSchurStable ∧
      (∀ x₀ eHat₀, Tendsto (fun k ↦ errorVector G
        (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k)) atTop (𝓝 0)) ∧
      (G.toSimpleGraphInclusive.Preconnected → ∀ x₀ eHat₀,
        AchievesConsensus (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀)) ∧
      (G.IsStronglyConnected → ∀ x₀ eHat₀,
        AchievesConsensus (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀)) := by
  have hcl : (tildeAErr G A + barB G B * Ke).IsSchurStable := by
    rw [hKe, centralizedErrorGain_def, add_mul_dareFeedbackGain]
    exact (Matrix.isStabilizingDARE_iff.mp hDARE).2.2
  have hbar := (isSchurStable_barA_ec_iff G A B Ke H Upsilon).mpr ⟨hcl, hAec⟩
  have herr : ∀ x₀ eHat₀, Tendsto (fun k ↦ errorVector G
      (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k)) atTop (𝓝 0) := fun x₀ eHat₀ ↦ by
    have haug := (tendsto_pow_mulVec_zero_of_isSchurStable hbar
      (augErrorVec G A B Ke H Upsilon x₀ eHat₀ 0)).congr
      fun k ↦ (augErrorVec_eq_pow G A B Ke H Upsilon x₀ eHat₀ k).symm
    rw [tendsto_pi_nhds] at haug ⊢; exact fun r ↦ by simpa using haug (Sum.inl r)
  have hpre : G.toSimpleGraphInclusive.Preconnected → ∀ x₀ eHat₀,
      AchievesConsensus (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀) :=
    fun hG x₀ eHat₀ ↦ achievesConsensus_of_preconnected_of_edge_tendsto hG fun i j hij ↦ by
      have he := herr x₀ eHat₀; rw [tendsto_pi_nhds] at he ⊢
      exact fun α ↦ by simpa [errorVector_apply] using he (⟨(i, j), hij⟩, α)
  exact ⟨hbar, herr, hpre, fun hG ↦ hpre hG.preconnected⟩

/-- Distributed relative-error consensus when `G` is strongly connected, `Pe` is the unique
positive definite solution of the error DARE (`Q ⪰ 0`, `R_i ≻ 0`), and `\tilde{A}_{ec}` is Schur
stable. -/
theorem theorem1_errorConsensus_unique_posDef
    (hG : G.IsStronglyConnected) (hQ : Q.PosSemidef) (hR : ∀ i, (R i).PosDef) (hPe : Pe.PosDef)
    (hdare : Matrix.riccatiStep (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe = Pe)
    (huniq : ∀ P' : Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ, P'.PosDef →
      Matrix.riccatiStep (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) P' = P' → P' = Pe)
    (hKe : Ke = centralizedErrorGain G A B R Pe)
    (hAec : (tildeAEc G A B Ke H Upsilon).IsSchurStable) :
    (barAEc G A B Ke H Upsilon).IsSchurStable ∧
      (∀ x₀ eHat₀,
        (∀ i : V, Tendsto (fun k ↦ distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ k i -
            errorVector G (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k)) atTop (𝓝 0)) ∧
        Tendsto (fun k ↦ errorVector G
          (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k)) atTop (𝓝 0) ∧
        AchievesConsensus (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀)) := by
  have hDARE := isStabilizingDARE_of_unique_posDef_dare
    (posSemidef_tildeQ_err G hQ) (posDef_R_diag hR) hPe hdare huniq
  obtain ⟨hbar, herr, -, hcons⟩ := theorem1_errorConsensus G hDARE hKe hAec
  exact ⟨hbar, fun x₀ eHat₀ ↦ ⟨fun i ↦ (theorem1_errorObserver_tendsto G hAec x₀ eHat₀ i).1,
    herr x₀ eHat₀, hcons hG x₀ eHat₀⟩⟩

/-- When `Q.PosDef` and each `(R i).PosDef`, any positive definite DARE solution `Pe` is
automatically stabilizing without a separate uniqueness hypothesis, yielding observer convergence
and consensus when `\tilde{A}_{ec}` is Schur stable and `G` is strongly connected. -/
theorem theorem1_errorConsensus_posDef_Q
    (hG : G.IsStronglyConnected) (hQ : Q.PosDef) (hR : ∀ i, (R i).PosDef) (hPe : Pe.PosDef)
    (hdare : Matrix.riccatiStep (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe = Pe)
    (hKe : Ke = centralizedErrorGain G A B R Pe)
    (hAec : (tildeAEc G A B Ke H Upsilon).IsSchurStable) :
    Matrix.IsStabilizingDARE (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe ∧
      (barAEc G A B Ke H Upsilon).IsSchurStable ∧
      (∀ x₀ eHat₀,
        (∀ i : V, Tendsto (fun k ↦ distributedErrorObsTraj G A B Ke H Upsilon x₀ eHat₀ k i -
            errorVector G (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k)) atTop (𝓝 0)) ∧
        Tendsto (fun k ↦ errorVector G
          (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀ k)) atTop (𝓝 0) ∧
        AchievesConsensus (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀)) := by
  have hDARE := isStabilizingDARE_of_posDef_of_posDef_Q
    (posDef_tildeQ_err G hQ) (posDef_R_diag hR) hPe hdare
  obtain ⟨hbar, herr, -, hcons⟩ := theorem1_errorConsensus G hDARE hKe hAec
  exact ⟨hDARE, hbar, fun x₀ eHat₀ ↦ ⟨fun i ↦ (theorem1_errorObserver_tendsto G hAec x₀ eHat₀ i).1,
    herr x₀ eHat₀, hcons hG x₀ eHat₀⟩⟩

/-- Distributed relative-error consensus certified via the observer gain LMI
`(-observerGainLMI (tildeAEc G A B Ke H Upsilon) ρ).PosSemidef` with `ρ < 1`. -/
theorem theorem1_errorConsensus_of_observerGainLMI {ρ : ℝ}
    (hDARE : Matrix.IsStabilizingDARE (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe)
    (hKe : Ke = centralizedErrorGain G A B R Pe) (hρ : ρ < 1)
    (hlmi : (-observerGainLMI (tildeAEc G A B Ke H Upsilon) ρ).PosSemidef) :
    (barAEc G A B Ke H Upsilon).IsSchurStable ∧
      (G.IsStronglyConnected → ∀ x₀ eHat₀,
        AchievesConsensus (distributedErrorAgentTraj G A B Ke H Upsilon x₀ eHat₀)) := by
  obtain ⟨hbar, -, -, hcons⟩ :=
    theorem1_errorConsensus G hDARE hKe (isSchurStable_of_observerGainLMI hρ hlmi)
  exact ⟨hbar, hcons⟩
end WithGain
end ErrorConsensusTheorems

section NeighborErrorSpecialization
variable {V n : Type*} {m : V → Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
  [DecidableRel G.Adj] [Fintype n] [DecidableEq n] [∀ i, Fintype (m i)] [DecidableEq (Σ i, m i)]
  {A : Matrix n n ℝ} {B : ∀ i : V, Matrix n (m i) ℝ} {Q : Matrix n n ℝ}
  {R : ∀ i : V, Matrix (m i) (m i) ℝ} {Pe : Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ}
  {Ke : Matrix (Σ i : V, m i) (ErrorEdge G × n) ℝ}
  {Upsilon : ∀ i : V, Matrix (ErrorEdge G × n) ({ j : V // G.Adj j i } × n) ℝ}

/-- Specialization of distributed relative-error consensus to `neighborErrorMeas G`. -/
theorem theorem1_errorConsensus_neighborErrorMeas
    (hG : G.IsStronglyConnected) (hQ : Q.PosSemidef) (hR : ∀ i, (R i).PosDef) (hPe : Pe.PosDef)
    (hdare : Matrix.riccatiStep (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) Pe = Pe)
    (huniq : ∀ P' : Matrix (ErrorEdge G × n) (ErrorEdge G × n) ℝ, P'.PosDef →
      Matrix.riccatiStep (tildeAErr G A) (barB G B) (tildeQErr G Q) (rDiag R) P' = P' → P' = Pe)
    (hKe : Ke = centralizedErrorGain G A B R Pe)
    (hAec : (tildeAEc G A B Ke (neighborErrorMeas G) Upsilon).IsSchurStable) :
    (barAEc G A B Ke (neighborErrorMeas G) Upsilon).IsSchurStable ∧
      ∀ x₀ eHat₀, AchievesConsensus
        (distributedErrorAgentTraj G A B Ke (neighborErrorMeas G) Upsilon x₀ eHat₀) := by
  obtain ⟨hbar, htraj⟩ := theorem1_errorConsensus_unique_posDef G hG hQ hR hPe hdare huniq hKe hAec
  exact ⟨hbar, fun x₀ eHat₀ ↦ (htraj x₀ eHat₀).2.2⟩
end NeighborErrorSpecialization

/-! ### Traditional Laplacian consensus and spectral-radius identity -/

section ComparisonAndRates
variable {V n m₀ : Type*} {m p : V → Type*}

/-- Classical weighted neighbor-difference consensus `u_i(k) = F ∑_j W_{ij} (x_j(k) - x_i(k))`. -/
@[nolint defsWithUnderscore]
def traditionalConsensusControl [Fintype V] [Fintype n]
    (W : Matrix V V ℝ) (F : Matrix m₀ n ℝ) (x : V → n → ℝ) (i : V) : m₀ → ℝ :=
  F *ᵥ ∑ j : V, W i j • (x j - x i)
lemma traditionalConsensusControl_def [Fintype V] [Fintype n]
    (W : Matrix V V ℝ) (F : Matrix m₀ n ℝ) (x : V → n → ℝ) (i : V) :
    traditionalConsensusControl W F x i = F *ᵥ ∑ j : V, W i j • (x j - x i) := Eq.symm rfl
@[simp] lemma traditionalConsensusControl_apply [Fintype V] [Fintype n]
    (W : Matrix V V ℝ) (F : Matrix m₀ n ℝ) (x : V → n → ℝ) (i : V) (β : m₀) :
    traditionalConsensusControl W F x i β = (F *ᵥ ∑ j : V, W i j • (x j - x i)) β := Eq.symm rfl

/-- Restriction of `traditionalConsensusControl` to `{j | G.Adj j i}` when `W` is supported on `G`.
-/
theorem traditionalConsensusControl_eq_filter_adj [Fintype V] [Fintype n] (G : Digraph V)
    [DecidableRel G.Adj] (W : Matrix V V ℝ) (hW : ∀ i j : V, ¬ G.Adj j i → W i j = 0)
    (F : Matrix m₀ n ℝ) (x : V → n → ℝ) (i : V) :
    traditionalConsensusControl W F x i =
      F *ᵥ ∑ j ∈ Finset.univ.filter (fun j ↦ G.Adj j i), W i j • (x j - x i) := by
  rw [traditionalConsensusControl_def]; congr 1; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h <;> [rfl; simp [hW i j h]]

/-- Graph out-Laplacian representation:
`traditionalConsensusControl W F x i = -(F *ᵥ fun α ↦ (W.outLaplacian *ᵥ fun j ↦ x j α) i)`. -/
theorem traditionalConsensusControl_eq_neg_outLaplacian [Fintype V] [DecidableEq V] [Fintype n]
    (W : Matrix V V ℝ) (F : Matrix m₀ n ℝ) (x : V → n → ℝ) (i : V) :
    traditionalConsensusControl W F x i =
      -(F *ᵥ fun α ↦ (W.outLaplacian *ᵥ fun j ↦ x j α) i) := by
  rw [traditionalConsensusControl_def, ← Matrix.mulVec_neg]; congr 1; ext α
  rw [Pi.neg_apply, Finset.sum_apply, Matrix.outLaplacian_mulVec_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

private lemma mem_spectrum_map_ofReal_iff_aeval_charpoly {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (M.map Complex.ofRealHom) ↔ Polynomial.aeval z M.charpoly = 0 := by
  have hhom : (Complex.ofRealHom : ℝ →+* ℂ) = algebraMap ℝ ℂ := rfl
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hhom, Matrix.charpoly_map,
    Polynomial.eval_map_algebraMap]

private lemma spectralRadius_fromBlocks_zero₂₁ {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (M₁₁ : Matrix d₁ d₁ ℝ) (M₁₂ : Matrix d₁ d₂ ℝ) (M₂₂ : Matrix d₂ d₂ ℝ) :
    spectralRadius ℂ ((Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂).map Complex.ofRealHom) =
      max (spectralRadius ℂ (M₁₁.map Complex.ofRealHom))
        (spectralRadius ℂ (M₂₂.map Complex.ofRealHom)) := by
  classical
  have hspec : spectrum ℂ ((Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂).map Complex.ofRealHom) =
      spectrum ℂ (M₁₁.map Complex.ofRealHom) ∪ spectrum ℂ (M₂₂.map Complex.ofRealHom) := by
    ext z; rw [Set.mem_union, mem_spectrum_map_ofReal_iff_aeval_charpoly,
      mem_spectrum_map_ofReal_iff_aeval_charpoly, mem_spectrum_map_ofReal_iff_aeval_charpoly,
      Matrix.charpoly_fromBlocks_zero₂₁, map_mul, mul_eq_zero]
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]
  simp only [Set.mem_union, iSup_or, iSup_sup_eq]

/-- Spectral radius of `\bar{A}_{ec}` equals the maximum of the spectral radii of
`\tilde{A}_{\mathrm{err}} + \bar{B} K_e` and `\tilde{A}_{ec}`. -/
theorem spectralRadius_barA_ec [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] [Fintype n] [∀ i, Fintype (m i)] [∀ i, Fintype (p i)]
    (A : Matrix n n ℝ) (B : ∀ i : V, Matrix n (m i) ℝ)
    (Ke : Matrix (Σ i : V, m i) (ErrorEdge G × n) ℝ)
    (H : ∀ i : V, Matrix (p i) (ErrorEdge G × n) ℝ)
    (Upsilon : ∀ i : V, Matrix (ErrorEdge G × n) (p i) ℝ) :
    spectralRadius ℂ ((barAEc G A B Ke H Upsilon).map Complex.ofRealHom) =
      max (spectralRadius ℂ ((tildeAErr G A + barB G B * Ke).map Complex.ofRealHom))
        (spectralRadius ℂ ((tildeAEc G A B Ke H Upsilon).map Complex.ofRealHom)) := by
  rw [barA_ec_def]; exact spectralRadius_fromBlocks_zero₂₁ _ _ _
end ComparisonAndRates

end Papers.arxiv_2309_12577
