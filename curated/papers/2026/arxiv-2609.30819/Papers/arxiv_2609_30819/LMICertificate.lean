module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangyi Wang, Jiaxu Liu, Song Chen, Chao
   Xu, Shengze Cai, "Learning Provable Neural Network Observer for Uncertain Dynamical Systems",
   arXiv:2609.30819 (v2), https://arxiv.org/abs/2609.30819. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2609_30819.ObserverSystem
public import Papers.arxiv_2609_30819.PointwiseStability
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Global LMI Stability Certificates and Remark 3 Margin Analysis

Formalization of the global LMI stability certificate for `Real.tanh` residual neural network
observers (Lemma `thm-LMI` and Appendix `apd-observer-param`), closed-loop exponential decay and
input-to-state ultimate boundedness under disturbance derivatives, and the Remark 3 analysis
relating `Θ_LMI` and `Θ_point` (both a concrete non-degenerate counterexample showing
`Θ_LMI ⊈ Θ_point` under nonzero disturbance or origin inclusion and the sharp margin-and-ball
inclusion theorem) from `arXiv:2609.30819v2` (*Learning Provable Neural Network Observer for
Uncertain Dynamical Systems* by Zhangyi Wang, Jiaxu Liu, Song Chen, Chao Xu, and Shengze Cai).

## Main declarations

- `tanh_sector_nonneg`, `tanhPsi`, `gainMatrixM`, `quadForm_tanhPsi_gainMatrixM_eq`,
  `quadForm_tanhPsi_gainMatrixM_nonneg`: global `[0, 1]`-sector inequality
  `(x - tanh x) tanh x ≥ 0` and nonnegativity of the sector quadratic form under
  `Ψ = [[I, -I], [O, I]]` and `M = [[O, Λ], [Λ, O]]`.
- `ObserverHiddenIdx`, `obsIsolationNνx`, `obsIsolationNνs`, `obsIsolationNξx`, `obsIsolationNξs`,
  `obsPreActivationStack`, `obsActivationStack`, `obsIsolation_eval_eq`,
  `obsIsolation_preActivation_eq`: exact linear isolation of the two-subnetwork observer
  nonlinearity `ν(η, θ)` with `C` absorbed into the input columns (Appendix `apd-observer-param`).
- `lmiCertificateMatrix`, `observerLmiMatrix`, `isHermitian_lmiCertificateMatrix`,
  `observer_lmi_implies_quadratic_decrease`, `observer_lmi_exp_decay_of_undisturbed`,
  `observer_lmi_uub_of_disturbed`: Lemma `thm-LMI` sufficiency for quadratic decrease,
  undisturbed global exponential decay, and disturbed ultimate boundedness `O(ε M_w)`.
- `remark3Obs`, `remark3P`, `remark3Lam`, `remark3Lmi_posDef`, `remark3_not_thetaPoint_origin`,
  `remark3_not_thetaPoint_nonzero`, `thetaLmi_subset_thetaPoint_undisturbed`,
  `thetaLmi_subset_thetaPoint_outside_ball`: concrete non-degenerate `Real.tanh` observer in
  `Θ_LMI` failing strict decrease on `X` (both at `η = 0` and at a nonzero error state `η ≠ 0`
  when `M_w > 0`), paired with the sharp repaired inclusions under `ρ ‖P‖ < α` and outside the
  disturbance ball `R_dist = (2 ε M_w ‖P‖) / (α - ρ ‖P‖)`.

## Source correspondence

- `main.tex`, Section `sec-pro` (Lemma `thm-LMI`, Eq. (5) `eqn-LMI`),
  Section `sec-method` (Stage II LMI fine-tuning), Section `sec-analysis` (Remark 3), and
  Appendix `apd-observer-param` (Eqs. (15)–(21)).

## Formalization Notes

- Remark 3 in Section `sec-analysis` states `Θ_LMI ⊆ Θ_point` without restricting `ρ`, `M_w`, or
  a neighborhood of `η = 0`. See `remark3_not_thetaPoint_origin`,
  `remark3_not_thetaPoint_nonzero`, `thetaLmi_subset_thetaPoint_undisturbed`,
  `thetaLmi_subset_thetaPoint_outside_ball`, and `Papers/arxiv-2609.30819/README.md`
  (`#formalization-notes`).
-/

@[expose] public section

open Filter Set
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2609_30819

private lemma dotProduct_sum_elim {α β : Type*} [Fintype α] [Fintype β]
    (a c : α → ℝ) (b d : β → ℝ) :
    dotProduct (Sum.elim a b) (Sum.elim c d) = dotProduct a c + dotProduct b d := by
  simp [dotProduct, Fintype.sum_sum_type]

/-! ### 1. Hyperbolic Tangent Sector Boundedness and Sector Quadratic Form -/

/-- Global `[0, 1]`-sector condition for hyperbolic tangent: `(x - tanh x) * tanh x ≥ 0` for
every `x : ℝ`. -/
theorem tanh_sector_nonneg (x : ℝ) : 0 ≤ (x - Real.tanh x) * Real.tanh x := by
  by_cases hx : 0 ≤ x
  · have htanh_nonneg : 0 ≤ Real.tanh x := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le
    have hnorm := lipschitzWith_tanh.norm_sub_le x 0
    simp only [Real.tanh_zero, sub_zero, NNReal.coe_one, one_mul, Real.norm_eq_abs] at hnorm
    have htanh_le : Real.tanh x ≤ x := by
      rw [abs_of_nonneg htanh_nonneg, abs_of_nonneg hx] at hnorm
      exact hnorm
    exact mul_nonneg (sub_nonneg.mpr htanh_le) htanh_nonneg
  · have hx_nonpos : x ≤ 0 := le_of_not_ge hx
    have htanh_nonpos : Real.tanh x ≤ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.mpr hx_nonpos)
        (Real.cosh_pos x).le
    have hnorm := lipschitzWith_tanh.norm_sub_le 0 x
    simp only [Real.tanh_zero, zero_sub, NNReal.coe_one, one_mul, Real.norm_eq_abs,
      abs_neg] at hnorm
    have hx_le : x ≤ Real.tanh x := by
      rw [abs_of_nonpos htanh_nonpos, abs_of_nonpos hx_nonpos] at hnorm
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx_le) htanh_nonpos

/-- Sector-boundedness block matrix `Ψ = [[I, -I], [O, I]]` for `Real.tanh` from Lemma `thm-LMI`
(Equation `eqn-LMI`). -/
def tanhPsi (κ : Type*) [DecidableEq κ] : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ :=
  Matrix.fromBlocks 1 (-1) 0 1

/-- Sector gain matrix `M = [[O, Λ], [Λ, O]]` with diagonal `Λ = diag(λ)` from Lemma
`thm-LMI`. -/
def gainMatrixM {κ : Type*} [DecidableEq κ] (lam : κ → ℝ) :
    Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ :=
  Matrix.fromBlocks 0 (Matrix.diagonal lam) (Matrix.diagonal lam) 0

/-- Exact algebraic expansion of the sector quadratic form
`[ξ, s]ᵀ Ψᵀ M Ψ [ξ, s] = 2 ∑_k λ_k (ξ_k - s_k) s_k`. -/
theorem quadForm_tanhPsi_gainMatrixM_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (lam ξ s : κ → ℝ) :
    dotProduct (Sum.elim ξ s)
        (((tanhPsi κ)ᵀ * gainMatrixM lam * tanhPsi κ) *ᵥ Sum.elim ξ s) =
      2 * ∑ k : κ, lam k * ((ξ k - s k) * s k) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  have hpsi : tanhPsi κ *ᵥ Sum.elim ξ s = Sum.elim (ξ - s) s := by
    simp only [tanhPsi, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec,
      Matrix.zero_mulVec, zero_add]
    rfl
  have hgain : gainMatrixM lam *ᵥ Sum.elim (ξ - s) s =
      Sum.elim (Matrix.diagonal lam *ᵥ s) (Matrix.diagonal lam *ᵥ (ξ - s)) := by
    simp only [gainMatrixM, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, add_zero,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [← Matrix.mulVec_mulVec, hpsi, hgain, dotProduct_sum_elim]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Nonnegativity of the sector quadratic form `[ξ, s]ᵀ Ψᵀ M Ψ [ξ, s] ≥ 0` whenever `λ_k ≥ 0`
and `(ξ_k - s_k) s_k ≥ 0` for all `k`. -/
theorem quadForm_tanhPsi_gainMatrixM_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    {lam ξ s : κ → ℝ} (hlam : ∀ k, 0 ≤ lam k) (hsec : ∀ k, 0 ≤ (ξ k - s k) * s k) :
    0 ≤ dotProduct (Sum.elim ξ s)
        (((tanhPsi κ)ᵀ * gainMatrixM lam * tanhPsi κ) *ᵥ Sum.elim ξ s) := by
  rw [quadForm_tanhPsi_gainMatrixM_eq]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam k) (hsec k))

/-! ### 2. Global LMI Certificate Matrix and Lemma `thm-LMI` -/

section LMICertificate

/-- Symmetric block quadratic kernel `[[A_εᵀ P + P A_ε, -P], [-P, O]]` appearing in the LMI
`H(θ)` of Lemma `thm-LMI` (Equation `eqn-LMI`). -/
def lmiQuadraticKernel {ι : Type*} [Fintype ι] (Aε P : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (Aεᵀ * P + P * Aε) (-P) (-P) 0

/-- Global LMI matrix `H(θ)` from Equation `eqn-LMI`:
`H(θ) = R̂_πᵀ [[A_εᵀ P + P A_ε, -P], [-P, O]] R̂_π + R̂_ξᵀ Ψᵀ M Ψ R̂_ξ`,
where `R̂_π = [[I, O], [N_{ν x}, N_{ν s}]]` and `R̂_ξ = [[N_{ξ x}, N_{ξ s}], [O, I]]`. -/
def lmiCertificateMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (Aε P : Matrix ι ι ℝ) (Nνx : Matrix ι ι ℝ) (Nνs : Matrix ι κ ℝ)
    (Nξx : Matrix κ ι ℝ) (Nξs : Matrix κ κ ℝ) (lam : κ → ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  let Rpi : Matrix (ι ⊕ ι) (ι ⊕ κ) ℝ := Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 Nνx Nνs
  let Rxi : Matrix (κ ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks Nξx Nξs 0 (1 : Matrix κ κ ℝ)
  Rpiᵀ * lmiQuadraticKernel Aε P * Rpi +
    Rxiᵀ * ((tanhPsi κ)ᵀ * gainMatrixM lam * tanhPsi κ) * Rxi

private lemma isHermitian_lmiQuadraticKernel {ι : Type*} [Fintype ι]
    (Aε : Matrix ι ι ℝ) {P : Matrix ι ι ℝ} (hP : P.IsHermitian) :
    (lmiQuadraticKernel Aε P).IsHermitian := by
  ext a b
  have hp : ∀ i j : ι, P i j = P j i := fun i j ↦ by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrArg (fun M : Matrix ι ι ℝ ↦ M j i) hP.eq
  rcases a with i | i <;> rcases b with j | j
  · simp only [lmiQuadraticKernel, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, star_trivial]
    rw [add_comm (∑ k, Aε k j * P k i)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_comm, hp j k]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_comm, hp k i]
  · simp [lmiQuadraticKernel, hp j i]
  · simp [lmiQuadraticKernel, hp j i]
  · simp [lmiQuadraticKernel]

private lemma isHermitian_conj_transpose {m n : Type*} [Fintype m]
    (B : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.IsHermitian) :
    (Bᵀ * S * B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.conjTranspose_eq_transpose_of_trivial S, hS.eq, Matrix.mul_assoc]

private lemma isHermitian_sectorKernel {κ : Type*} [Fintype κ] [DecidableEq κ] (lam : κ → ℝ) :
    ((tanhPsi κ)ᵀ * gainMatrixM lam * tanhPsi κ).IsHermitian := by
  refine isHermitian_conj_transpose (tanhPsi κ) ?_
  ext a b
  rcases a with i | i <;> rcases b with j | j
  · simp [gainMatrixM]
  · by_cases h : i = j
    · subst h; simp [gainMatrixM]
    · simp [gainMatrixM, Matrix.diagonal_apply_ne lam h, Matrix.diagonal_apply_ne lam (Ne.symm h)]
  · by_cases h : i = j
    · subst h; simp [gainMatrixM]
    · simp [gainMatrixM, Matrix.diagonal_apply_ne lam h, Matrix.diagonal_apply_ne lam (Ne.symm h)]
  · simp [gainMatrixM]

/-- The LMI matrix `H(θ)` is symmetric (`IsHermitian`) whenever `P` is symmetric. -/
theorem isHermitian_lmiCertificateMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (Aε : Matrix ι ι ℝ) {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    (Nνx : Matrix ι ι ℝ) (Nνs : Matrix ι κ ℝ)
    (Nξx : Matrix κ ι ℝ) (Nξs : Matrix κ κ ℝ) (lam : κ → ℝ) :
    (lmiCertificateMatrix Aε P Nνx Nνs Nξx Nξs lam).IsHermitian :=
  (isHermitian_conj_transpose _ (isHermitian_lmiQuadraticKernel Aε hP)).add
    (isHermitian_conj_transpose _ (isHermitian_sectorKernel lam))

/-- Exact quadratic form expansion of `H(θ)` on `[η, s]ᵀ`:
`[η, s]ᵀ H(θ) [η, s] = ηᵀ (A_εᵀ P + P A_ε) η - 2 νᵀ P η + 2 ∑_k λ_k (ξ_k - s_k) s_k`
where `ν = N_{ν x} η + N_{ν s} s` and `ξ = N_{ξ x} η + N_{ξ s} s`. -/
theorem quadForm_lmiCertificateMatrix_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (Aε : Matrix ι ι ℝ) {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    (Nνx : Matrix ι ι ℝ) (Nνs : Matrix ι κ ℝ)
    (Nξx : Matrix κ ι ℝ) (Nξs : Matrix κ κ ℝ) (lam : κ → ℝ)
    (η : ι → ℝ) (s : κ → ℝ) :
    let ν : ι → ℝ := Nνx *ᵥ η + Nνs *ᵥ s
    let ξ : κ → ℝ := Nξx *ᵥ η + Nξs *ᵥ s
    dotProduct (Sum.elim η s)
        (lmiCertificateMatrix Aε P Nνx Nνs Nξx Nξs lam *ᵥ Sum.elim η s) =
      dotProduct η ((Aεᵀ * P + P * Aε) *ᵥ η) - 2 * dotProduct ν (P *ᵥ η) +
        2 * ∑ k : κ, lam k * ((ξ k - s k) * s k) := by
  intro ν ξ
  rw [lmiCertificateMatrix, Matrix.add_mulVec, dotProduct_add]
  let Rpi : Matrix (ι ⊕ ι) (ι ⊕ κ) ℝ := Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 Nνx Nνs
  let Rxi : Matrix (κ ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks Nξx Nξs 0 (1 : Matrix κ κ ℝ)
  have hpi_term :
      dotProduct (Sum.elim η s) ((Rpiᵀ * lmiQuadraticKernel Aε P * Rpi) *ᵥ Sum.elim η s) =
      dotProduct η ((Aεᵀ * P + P * Aε) *ᵥ η) - 2 * dotProduct ν (P *ᵥ η) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    have hrpi : Rpi *ᵥ Sum.elim η s = Sum.elim η ν := by
      simp only [Rpi, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero,
        Sum.elim_comp_inl, Sum.elim_comp_inr]
      rfl
    have hker : lmiQuadraticKernel Aε P *ᵥ Sum.elim η ν =
        Sum.elim ((Aεᵀ * P + P * Aε) *ᵥ η - P *ᵥ ν) (-(P *ᵥ η)) := by
      simp only [lmiQuadraticKernel, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec,
        Matrix.zero_mulVec, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr]
      rfl
    rw [← Matrix.mulVec_mulVec, hrpi, hker, dotProduct_sum_elim, dotProduct_sub, dotProduct_neg]
    have hsym : dotProduct η (P *ᵥ ν) = dotProduct ν (P *ᵥ η) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ← Matrix.conjTranspose_eq_transpose_of_trivial P, hP.eq]
    rw [hsym]
    ring
  have hxi_term :
      dotProduct (Sum.elim η s)
        ((Rxiᵀ * ((tanhPsi κ)ᵀ * gainMatrixM lam * tanhPsi κ) * Rxi) *ᵥ Sum.elim η s) =
      2 * ∑ k : κ, lam k * ((ξ k - s k) * s k) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    have hrxi : Rxi *ᵥ Sum.elim η s = Sum.elim ξ s := by
      simp only [Rxi, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add,
        Sum.elim_comp_inl, Sum.elim_comp_inr]
      rfl
    rw [← Matrix.mulVec_mulVec, hrxi, quadForm_tanhPsi_gainMatrixM_eq]
  rw [hpi_term, hxi_term]

/-- **Lemma `thm-LMI` (Explicit-margin form)**: if `zᵀ H(θ) z ≤ -α ‖z‖²` for all `z`, `λ_k ≥ 0`,
and `(ξ_k - s_k) s_k ≥ 0`, then `ηᵀ (A_εᵀ P + P A_ε) η - 2 νᵀ P η ≤ -α ‖η‖²`. -/
theorem lyapunov_quadratic_le_of_lmi_margin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (Aε : Matrix ι ι ℝ) {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    (Nνx : Matrix ι ι ℝ) (Nνs : Matrix ι κ ℝ)
    (Nξx : Matrix κ ι ℝ) (Nξs : Matrix κ κ ℝ) (lam : κ → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) {α : ℝ} (hα : 0 ≤ α)
    (hlmi : ∀ z : EuclideanSpace ℝ (ι ⊕ κ),
      dotProduct z.ofLp (lmiCertificateMatrix Aε P Nνx Nνs Nξx Nξs lam *ᵥ z.ofLp) ≤
        -α * ‖z‖ ^ 2)
    (η : EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ κ)
    (hsec : ∀ k, 0 ≤ ((Nξx *ᵥ η.ofLp + Nξs *ᵥ s.ofLp) k - s.ofLp k) * s.ofLp k) :
    let ν : EuclideanSpace ℝ ι :=
      (EuclideanSpace.equiv ι ℝ).symm (Nνx *ᵥ η.ofLp + Nνs *ᵥ s.ofLp)
    ⟪η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Aεᵀ * P + P * Aε)) η⟫_ℝ -
        2 * ⟪ν, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η⟫_ℝ ≤
      -α * ‖η‖ ^ 2 := by
  intro ν
  let z : EuclideanSpace ℝ (ι ⊕ κ) :=
    (EuclideanSpace.equiv (ι ⊕ κ) ℝ).symm (Sum.elim η.ofLp s.ofLp)
  have hz_norm : ‖z‖ ^ 2 = ‖η‖ ^ 2 + ‖s‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]
    rfl
  have hquad := quadForm_lmiCertificateMatrix_eq Aε hP Nνx Nνs Nξx Nξs lam η.ofLp s.ofLp
  have hsec_nonneg : 0 ≤ 2 * ∑ k : κ,
      lam k * (((Nξx *ᵥ η.ofLp + Nξs *ᵥ s.ofLp) k - s.ofLp k) * s.ofLp k) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam k) (hsec k))
  have hlmi_z := hlmi z
  rw [hz_norm] at hlmi_z
  have hinner1 : ⟪η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Aεᵀ * P + P * Aε)) η⟫_ℝ =
      dotProduct η.ofLp ((Aεᵀ * P + P * Aε) *ᵥ η.ofLp) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanCLM_apply,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply, star_trivial, dotProduct_comm]
  have hinner2 : ⟪ν, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η⟫_ℝ =
      dotProduct ν.ofLp (P *ᵥ η.ofLp) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanCLM_apply,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply, star_trivial, dotProduct_comm]
  have hs_nonneg : 0 ≤ α * ‖s‖ ^ 2 := mul_nonneg hα (sq_nonneg _)
  have hz_eq : dotProduct z.ofLp (lmiCertificateMatrix Aε P Nνx Nνs Nξx Nξs lam *ᵥ z.ofLp) =
      dotProduct η.ofLp ((Aεᵀ * P + P * Aε) *ᵥ η.ofLp) -
        2 * dotProduct ν.ofLp (P *ᵥ η.ofLp) +
        2 * ∑ k : κ, lam k * (((Nξx *ᵥ η.ofLp + Nξs *ᵥ s.ofLp) k - s.ofLp k) * s.ofLp k) :=
    hquad
  rw [hinner1, hinner2]
  linarith

/-- **Lemma `thm-LMI` (Negative-definite `H(θ) ≺ O` form)**: if `(-H(θ)).PosDef`, `λ_k ≥ 0`,
and `(ξ_k - s_k) s_k ≥ 0`, then there exists `α > 0` such that
`ηᵀ (A_εᵀ P + P A_ε) η - 2 νᵀ P η ≤ -α ‖η‖²` for all `η`. -/
theorem lyapunov_quadratic_le_of_lmiNegDef {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (Aε : Matrix ι ι ℝ) {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    (Nνx : Matrix ι ι ℝ) (Nνs : Matrix ι κ ℝ)
    (Nξx : Matrix κ ι ℝ) (Nξs : Matrix κ κ ℝ) (lam : κ → ℝ)
    (hlam : ∀ k, 0 ≤ lam k)
    (hNegDef : (-lmiCertificateMatrix Aε P Nνx Nνs Nξx Nξs lam).PosDef) :
    ∃ α > 0, ∀ (η : EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ κ),
      (∀ k, 0 ≤ ((Nξx *ᵥ η.ofLp + Nξs *ᵥ s.ofLp) k - s.ofLp k) * s.ofLp k) →
      let ν : EuclideanSpace ℝ ι :=
        (EuclideanSpace.equiv ι ℝ).symm (Nνx *ᵥ η.ofLp + Nνs *ᵥ s.ofLp)
      ⟪η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Aεᵀ * P + P * Aε)) η⟫_ℝ -
          2 * ⟪ν, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η⟫_ℝ ≤
        -α * ‖η‖ ^ 2 := by
  by_cases hne : Nonempty (ι ⊕ κ)
  · let H := lmiCertificateMatrix Aε P Nνx Nνs Nξx Nξs lam
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty hNegDef.isHermitian.eigenvalues
    have hα_pos : 0 < α := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hNegDef.eigenvalues_pos i
    refine ⟨α, hα_pos, fun η s hsec ↦ ?_⟩
    refine lyapunov_quadratic_le_of_lmi_margin Aε hP Nνx Nνs Nξx Nξs lam hlam hα_pos.le
      (fun z ↦ ?_) η s hsec
    have hmin := min_eigenvalue_mul_norm_sq_le_quadLyapunov hNegDef z
    have hquad_neg : quadLyapunov (-H) z = -dotProduct z.ofLp (H *ᵥ z.ofLp) := by
      simp [quadLyapunov_apply, Matrix.neg_mulVec, dotProduct_neg]
    change α * ‖z‖ ^ 2 ≤ quadLyapunov (-H) z at hmin
    rw [hquad_neg] at hmin
    linarith
  · have hemp : IsEmpty (ι ⊕ κ) := not_nonempty_iff.mp hne
    have hemp_i : IsEmpty ι := ⟨fun i ↦ hemp.false (Sum.inl i)⟩
    refine ⟨1, zero_lt_one, fun η s _ ↦ ?_⟩
    have hη0 : η = 0 := Subsingleton.elim η 0
    subst hη0
    simp

end LMICertificate

/-! ### 3. Two-Subnetwork Observer LMI Lifting and Global Stability Theorems -/

section ObserverLMI

/-- Stacked hidden-neuron index type `obs.stateNet.HiddenIdx ⊕ obs.distNet.HiddenIdx` for an
`ObserverConfig`. -/
abbrev ObserverHiddenIdx {nIn nU nOut nDist : ℕ} (obs : ObserverConfig nIn nU nOut nDist) :
    Type :=
  obs.stateNet.HiddenIdx ⊕ obs.distNet.HiddenIdx

/-- Input vector `C η_1` cast to `Fin obs.stateNet.inDim`. -/
noncomputable def stateNetInputVec {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist)
    (η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist)) :
    EuclideanSpace ℝ (Fin obs.stateNet.inDim) :=
  (EuclideanSpace.equiv (Fin obs.stateNet.inDim) ℝ).symm
    (fun k ↦ (obs.plant.C *ᵥ (fun r ↦ η.ofLp (Sum.inl r))) (Fin.cast obs.stateNet_in k))

/-- Input vector `C η_1` cast to `Fin obs.distNet.inDim`. -/
noncomputable def distNetInputVec {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist)
    (η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist)) :
    EuclideanSpace ℝ (Fin obs.distNet.inDim) :=
  (EuclideanSpace.equiv (Fin obs.distNet.inDim) ℝ).symm
    (fun k ↦ (obs.plant.C *ᵥ (fun r ↦ η.ofLp (Sum.inl r))) (Fin.cast obs.distNet_in k))

/-- Stacked pre-activation vector `ξ_σ(η)` of the two observer subnetworks on `C η_1`. -/
noncomputable def obsPreActivationStack {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist)
    (η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist)) :
    EuclideanSpace ℝ (ObserverHiddenIdx obs) :=
  (EuclideanSpace.equiv (ObserverHiddenIdx obs) ℝ).symm
    (Sum.elim
      (obs.stateNet.preActivationStack (stateNetInputVec obs η)).ofLp
      (obs.distNet.preActivationStack (distNetInputVec obs η)).ofLp)

/-- Stacked post-activation vector `s_σ(η)` of the two observer subnetworks on `C η_1`. -/
noncomputable def obsActivationStack {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist)
    (η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist)) :
    EuclideanSpace ℝ (ObserverHiddenIdx obs) :=
  (EuclideanSpace.equiv (ObserverHiddenIdx obs) ℝ).symm
    (Sum.elim
      (obs.stateNet.activationStack (stateNetInputVec obs η)).ofLp
      (obs.distNet.activationStack (distNetInputVec obs η)).ofLp)

@[simp]
theorem obsPreActivationStack_inl {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist)
    (η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist)) (p : obs.stateNet.HiddenIdx) :
    (obsPreActivationStack obs η).ofLp (Sum.inl p) =
      (obs.stateNet.preActivationStack (stateNetInputVec obs η)).ofLp p := rfl

@[simp]
theorem obsPreActivationStack_inr {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist)
    (η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist)) (p : obs.distNet.HiddenIdx) :
    (obsPreActivationStack obs η).ofLp (Sum.inr p) =
      (obs.distNet.preActivationStack (distNetInputVec obs η)).ofLp p := rfl

@[simp]
theorem obsActivationStack_inl {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist)
    (η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist)) (p : obs.stateNet.HiddenIdx) :
    (obsActivationStack obs η).ofLp (Sum.inl p) =
      (obs.stateNet.activationStack (stateNetInputVec obs η)).ofLp p := rfl

@[simp]
theorem obsActivationStack_inr {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist)
    (η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist)) (p : obs.distNet.HiddenIdx) :
    (obsActivationStack obs η).ofLp (Sum.inr p) =
      (obs.distNet.activationStack (distNetInputVec obs η)).ofLp p := rfl

/-- When both subnetworks use `Real.tanh`, every stacked hidden neuron of `obs` satisfies the
`[0, 1]`-sector condition `(ξ_k - s_k) s_k ≥ 0`. -/
theorem obs_tanh_sector_nonneg {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist)
    (h1 : obs.stateNet.activation = Real.tanh)
    (h2 : obs.distNet.activation = Real.tanh)
    (η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist)) (k : ObserverHiddenIdx obs) :
    0 ≤ ((obsPreActivationStack obs η).ofLp k - (obsActivationStack obs η).ofLp k) *
      (obsActivationStack obs η).ofLp k := by
  rcases k with p | p
  · simp only [obsPreActivationStack_inl, obsActivationStack_inl,
      ResidualNetwork.activationStack_eq_activation_preActivationStack, h1]
    exact tanh_sector_nonneg _
  · simp only [obsPreActivationStack_inr, obsActivationStack_inr,
      ResidualNetwork.activationStack_eq_activation_preActivationStack, h2]
    exact tanh_sector_nonneg _

/-- Matrix reindexing along index equivalences. -/
def reindexMatrix {m₁ n₁ m₂ n₂ : Type*} (em : m₁ ≃ m₂) (en : n₁ ≃ n₂)
    (M : Matrix m₁ n₁ ℝ) : Matrix m₂ n₂ ℝ :=
  Matrix.of fun i j ↦ M (em.symm i) (en.symm j)

theorem reindexMatrix_mulVec {m₁ n₁ m₂ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (em : m₁ ≃ m₂) (en : n₁ ≃ n₂) (M : Matrix m₁ n₁ ℝ) (v : n₂ → ℝ) :
    reindexMatrix em en M *ᵥ v = fun i ↦ (M *ᵥ (fun j ↦ v (en j))) (em.symm i) := by
  ext i
  simp only [reindexMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  simpa using (Equiv.sum_comp en fun j ↦ M (em.symm i) (en.symm j) * v j).symm

/-- Index equivalence induced by `a = b` on `Fin`. -/
def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl

/-- Observer linear isolation matrix `N_{ν η}` obtained by absorbing `C` into the shortcut
weights of `stateNet` and `distNet` (Appendix `apd-observer-param`). -/
def obsIsolationNνx {nIn nU nOut nDist : ℕ} (obs : ObserverConfig nIn nU nOut nDist) :
    Matrix (Fin nIn ⊕ Fin nDist) (Fin nIn ⊕ Fin nDist) ℝ :=
  let N1 := reindexMatrix (finCastEquiv obs.stateNet_out) (finCastEquiv obs.stateNet_in)
    obs.stateNet.isolationNpiX
  let N2 := reindexMatrix (finCastEquiv obs.distNet_out) (finCastEquiv obs.distNet_in)
    obs.distNet.isolationNpiX
  Matrix.fromBlocks (N1 * obs.plant.C) 0 (N2 * obs.plant.C) 0

/-- Definitional equality for `obsIsolationNνx`. -/
theorem obsIsolationNνx_def {nIn nU nOut nDist : ℕ} (obs : ObserverConfig nIn nU nOut nDist) :
    obsIsolationNνx obs =
      Matrix.fromBlocks
        (reindexMatrix (finCastEquiv obs.stateNet_out) (finCastEquiv obs.stateNet_in)
          obs.stateNet.isolationNpiX * obs.plant.C)
        0
        (reindexMatrix (finCastEquiv obs.distNet_out) (finCastEquiv obs.distNet_in)
          obs.distNet.isolationNpiX * obs.plant.C)
        0 := rfl

/-- Observer linear isolation matrix `N_{ν s}` obtained by block-diagonal stacking of
`stateNet.isolationNpiS` and `distNet.isolationNpiS`. -/
def obsIsolationNνs {nIn nU nOut nDist : ℕ} (obs : ObserverConfig nIn nU nOut nDist) :
    Matrix (Fin nIn ⊕ Fin nDist) (ObserverHiddenIdx obs) ℝ :=
  let S1 := reindexMatrix (finCastEquiv obs.stateNet_out) (Equiv.refl _)
    obs.stateNet.isolationNpiS
  let S2 := reindexMatrix (finCastEquiv obs.distNet_out) (Equiv.refl _)
    obs.distNet.isolationNpiS
  Matrix.fromBlocks S1 0 0 S2

/-- Definitional equality for `obsIsolationNνs`. -/
theorem obsIsolationNνs_def {nIn nU nOut nDist : ℕ} (obs : ObserverConfig nIn nU nOut nDist) :
    obsIsolationNνs obs =
      Matrix.fromBlocks
        (reindexMatrix (finCastEquiv obs.stateNet_out) (Equiv.refl _)
          obs.stateNet.isolationNpiS)
        0 0
        (reindexMatrix (finCastEquiv obs.distNet_out) (Equiv.refl _)
          obs.distNet.isolationNpiS) := rfl

/-- Observer pre-activation isolation matrix `N_{ξ η}` obtained by absorbing `C` into the first
hidden-layer weights of `stateNet` and `distNet`. -/
def obsIsolationNξx {nIn nU nOut nDist : ℕ} (obs : ObserverConfig nIn nU nOut nDist) :
    Matrix (ObserverHiddenIdx obs) (Fin nIn ⊕ Fin nDist) ℝ :=
  let X1 := reindexMatrix (Equiv.refl _) (finCastEquiv obs.stateNet_in)
    obs.stateNet.isolationNxiX
  let X2 := reindexMatrix (Equiv.refl _) (finCastEquiv obs.distNet_in)
    obs.distNet.isolationNxiX
  Matrix.fromBlocks (X1 * obs.plant.C) 0 (X2 * obs.plant.C) 0

/-- Definitional equality for `obsIsolationNξx`. -/
theorem obsIsolationNξx_def {nIn nU nOut nDist : ℕ} (obs : ObserverConfig nIn nU nOut nDist) :
    obsIsolationNξx obs =
      Matrix.fromBlocks
        (reindexMatrix (Equiv.refl _) (finCastEquiv obs.stateNet_in)
          obs.stateNet.isolationNxiX * obs.plant.C)
        0
        (reindexMatrix (Equiv.refl _) (finCastEquiv obs.distNet_in)
          obs.distNet.isolationNxiX * obs.plant.C)
        0 := rfl

/-- Observer pre-activation shift matrix `N_{ξ s}` obtained by block-diagonal stacking of
`stateNet.isolationNxiS` and `distNet.isolationNxiS`. -/
def obsIsolationNξs {nIn nU nOut nDist : ℕ} (obs : ObserverConfig nIn nU nOut nDist) :
    Matrix (ObserverHiddenIdx obs) (ObserverHiddenIdx obs) ℝ :=
  Matrix.fromBlocks obs.stateNet.isolationNxiS 0 0 obs.distNet.isolationNxiS

/-- Definitional equality for `obsIsolationNξs`. -/
theorem obsIsolationNξs_def {nIn nU nOut nDist : ℕ} (obs : ObserverConfig nIn nU nOut nDist) :
    obsIsolationNξs obs =
      Matrix.fromBlocks obs.stateNet.isolationNxiS 0 0 obs.distNet.isolationNxiS := rfl

/-- Exact linear isolation of the observer nonlinearity `ν(η, θ) = N_{ν η} η + N_{ν s} s_σ(η)`
when both subnetworks have at least one hidden layer (Appendix `apd-observer-param`). -/
theorem obsIsolation_eval_eq {nIn nU nOut nDist : ℕ} (obs : ObserverConfig nIn nU nOut nDist)
    (hL1 : 0 < obs.stateNet.numHidden) (hL2 : 0 < obs.distNet.numHidden)
    (η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist)) :
    obsIsolationNνx obs *ᵥ η.ofLp + obsIsolationNνs obs *ᵥ (obsActivationStack obs η).ofLp =
      (observerNonlinearity obs η).ofLp := by
  have h1 := obs.stateNet.isolation_eval_eq hL1 (stateNetInputVec obs η)
  have h2 := obs.distNet.isolation_eval_eq hL2 (distNetInputVec obs η)
  ext idx
  rcases idx with i | j
  · simp only [Pi.add_apply, obsIsolationNνx, obsIsolationNνs,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Sum.elim_inl,
      ← Matrix.mulVec_mulVec]
    rw [reindexMatrix_mulVec, reindexMatrix_mulVec]
    exact congrFun h1 (Fin.cast obs.stateNet_out.symm i)
  · simp only [Pi.add_apply, obsIsolationNνx, obsIsolationNνs,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_inr,
      ← Matrix.mulVec_mulVec]
    rw [reindexMatrix_mulVec, reindexMatrix_mulVec]
    exact congrFun h2 (Fin.cast obs.distNet_out.symm j)

/-- Exact linear isolation of the observer stacked pre-activations
`ξ_σ(η) = N_{ξ η} η + N_{ξ s} s_σ(η)` (Appendix `apd-observer-param`). -/
theorem obsIsolation_preActivation_eq {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist) (η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist)) :
    obsIsolationNξx obs *ᵥ η.ofLp + obsIsolationNξs obs *ᵥ (obsActivationStack obs η).ofLp =
      (obsPreActivationStack obs η).ofLp := by
  have h1 := obs.stateNet.isolation_preActivation_eq (stateNetInputVec obs η)
  have h2 := obs.distNet.isolation_preActivation_eq (distNetInputVec obs η)
  ext idx
  rcases idx with p | p
  · simp only [Pi.add_apply, obsIsolationNξx, obsIsolationNξs,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Sum.elim_inl,
      ← Matrix.mulVec_mulVec]
    rw [reindexMatrix_mulVec]
    exact congrFun h1 p
  · simp only [Pi.add_apply, obsIsolationNξx, obsIsolationNξs,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_inr,
      ← Matrix.mulVec_mulVec]
    rw [reindexMatrix_mulVec]
    exact congrFun h2 p

/-- Global LMI matrix `H(θ)` for an `ObserverConfig` (Equation `eqn-LMI` of Lemma `thm-LMI`). -/
def observerLmiMatrix {nIn nU nOut nDist : ℕ} (obs : ObserverConfig nIn nU nOut nDist)
    (P : Matrix (Fin nIn ⊕ Fin nDist) (Fin nIn ⊕ Fin nDist) ℝ)
    (lam : ObserverHiddenIdx obs → ℝ) :
    Matrix ((Fin nIn ⊕ Fin nDist) ⊕ ObserverHiddenIdx obs)
      ((Fin nIn ⊕ Fin nDist) ⊕ ObserverHiddenIdx obs) ℝ :=
  lmiCertificateMatrix (errorStateMatrix obs) P
    (obsIsolationNνx obs) (obsIsolationNνs obs)
    (obsIsolationNξx obs) (obsIsolationNξs obs) lam

/-- Symmetry (`IsHermitian`) of `observerLmiMatrix` whenever `P` is symmetric. -/
theorem isHermitian_observerLmiMatrix {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist)
    {P : Matrix (Fin nIn ⊕ Fin nDist) (Fin nIn ⊕ Fin nDist) ℝ} (hP : P.IsHermitian)
    (lam : ObserverHiddenIdx obs → ℝ) :
    (observerLmiMatrix obs P lam).IsHermitian :=
  isHermitian_lmiCertificateMatrix (errorStateMatrix obs) hP
    (obsIsolationNνx obs) (obsIsolationNνs obs)
    (obsIsolationNξx obs) (obsIsolationNξs obs) lam

/-- **Lemma `thm-LMI` (Quadratic decrease margin from LMI feasibility)**: if `obs` uses `Real.tanh`
activations, `0 < obs.stateNet.numHidden`, `0 < obs.distNet.numHidden`, `P` is symmetric,
`λ_k ≥ 0`, and `(-observerLmiMatrix obs P lam).PosDef`, then there exists `α > 0` such that
`ηᵀ (A_εᵀ P + P A_ε) η - 2 ν(η, θ)ᵀ P η ≤ -α ‖η‖²` for all `η`. -/
theorem observer_lmi_implies_quadratic_decrease {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist)
    (hL1 : 0 < obs.stateNet.numHidden) (hL2 : 0 < obs.distNet.numHidden)
    (hact1 : obs.stateNet.activation = Real.tanh) (hact2 : obs.distNet.activation = Real.tanh)
    {P : Matrix (Fin nIn ⊕ Fin nDist) (Fin nIn ⊕ Fin nDist) ℝ} (hP : P.IsHermitian)
    {lam : ObserverHiddenIdx obs → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (hlmi : (-observerLmiMatrix obs P lam).PosDef) :
    ∃ α > 0, ∀ η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist),
      ⟪η, (Matrix.toEuclideanCLM (n := Fin nIn ⊕ Fin nDist) (𝕜 := ℝ)
          ((errorStateMatrix obs)ᵀ * P + P * errorStateMatrix obs)) η⟫_ℝ -
        2 * ⟪observerNonlinearity obs η,
          (Matrix.toEuclideanCLM (n := Fin nIn ⊕ Fin nDist) (𝕜 := ℝ) P) η⟫_ℝ ≤
        -α * ‖η‖ ^ 2 := by
  obtain ⟨α, hα, hquad⟩ := lyapunov_quadratic_le_of_lmiNegDef (errorStateMatrix obs) hP
    (obsIsolationNνx obs) (obsIsolationNνs obs)
    (obsIsolationNξx obs) (obsIsolationNξs obs) lam hlam hlmi
  refine ⟨α, hα, fun η ↦ ?_⟩
  have hsec : ∀ k : ObserverHiddenIdx obs,
      0 ≤ ((obsIsolationNξx obs *ᵥ η.ofLp +
          obsIsolationNξs obs *ᵥ (obsActivationStack obs η).ofLp) k -
        (obsActivationStack obs η).ofLp k) * (obsActivationStack obs η).ofLp k := by
    intro k
    rw [obsIsolation_preActivation_eq obs η]
    exact obs_tanh_sector_nonneg obs hact1 hact2 η k
  have hν : (EuclideanSpace.equiv (Fin nIn ⊕ Fin nDist) ℝ).symm
      (obsIsolationNνx obs *ᵥ η.ofLp + obsIsolationNνs obs *ᵥ (obsActivationStack obs η).ofLp) =
      observerNonlinearity obs η := by
    ext idx
    exact congrFun (obsIsolation_eval_eq obs hL1 hL2 η) idx
  have hres := hquad η (obsActivationStack obs η) hsec
  rwa [hν] at hres

/-- Upper bound on `lyapunovUpperBound` in terms of the LMI margin `α > 0`. -/
theorem lyapunovUpperBound_le_of_lmi_margin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Aε : Matrix ι ι ℝ) {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    (ν : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {ρ ε Mw α : ℝ}
    (hε : 0 ≤ ε) (hMw : 0 ≤ Mw) (hρ : 0 ≤ ρ)
    (hmargin : ∀ η : EuclideanSpace ℝ ι,
      ⟪η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Aεᵀ * P + P * Aε)) η⟫_ℝ -
        2 * ⟪ν η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η⟫_ℝ ≤ -α * ‖η‖ ^ 2)
    (η : EuclideanSpace ℝ ι) :
    lyapunovUpperBound Aε P ν ρ ε Mw η ≤
      -(α - ρ * ‖P‖) * ‖η‖ ^ 2 + 2 * ε * Mw * ‖P‖ * ‖η‖ := by
  rw [lyapunovUpperBound_eq_of_isHermitian Aε hP ν ρ ε Mw η]
  have hlin : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Aεᵀ * P + P * Aε + ρ • P)) η =
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Aεᵀ * P + P * Aε)) η +
        ρ • (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η := by
    ext i
    simp
  have hV_le : ρ * ⟪η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η⟫_ℝ ≤
      ρ * ‖P‖ * ‖η‖ ^ 2 := by
    have hq : ⟪η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η⟫_ℝ ≤ ‖P‖ * ‖η‖ ^ 2 :=
      quadLyapunov_le_opNorm_mul_norm_sq P η
    calc ρ * ⟪η, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η⟫_ℝ
        ≤ ρ * (‖P‖ * ‖η‖ ^ 2) := mul_le_mul_of_nonneg_left hq hρ
      _ = ρ * ‖P‖ * ‖η‖ ^ 2 := by ring
  have hPη : 2 * ε * Mw * ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η‖ ≤
      2 * ε * Mw * ‖P‖ * ‖η‖ := by
    have hle : ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η‖ ≤ ‖P‖ * ‖η‖ := by
      simpa [Matrix.l2_opNorm_toEuclideanCLM] using
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P).le_opNorm η
    have hcoeff : 0 ≤ 2 * ε * Mw := by positivity
    calc 2 * ε * Mw * ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P) η‖
        ≤ (2 * ε * Mw) * (‖P‖ * ‖η‖) := mul_le_mul_of_nonneg_left hle hcoeff
      _ = 2 * ε * Mw * ‖P‖ * ‖η‖ := by ring
  rw [hlin, inner_add_right, inner_smul_right]
  have hm := hmargin η
  linarith

/-- **Undisturbed global exponential stability from LMI feasibility (Lemma `thm-LMI` + Lemma
`thm-lyapunov`)**: when `(-observerLmiMatrix obs P lam).PosDef` holds with margin `α > 0` and
`0 < ρ ≤ α / ‖P‖` in the disturbance-free regime (`M_w = 0`), `F_V(η, θ) ≤ 0` holds globally for
all `η` and `V(η(τ)) ≤ V(η(τ₀)) exp(-ρ (τ - τ₀))` for all `τ ≥ τ₀`. -/
theorem observer_lmi_exp_decay_of_undisturbed {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist) (heps : 0 ≤ obs.eps)
    (hL1 : 0 < obs.stateNet.numHidden) (hL2 : 0 < obs.distNet.numHidden)
    (hact1 : obs.stateNet.activation = Real.tanh) (hact2 : obs.distNet.activation = Real.tanh)
    {P : Matrix (Fin nIn ⊕ Fin nDist) (Fin nIn ⊕ Fin nDist) ℝ} (hP : P.IsHermitian)
    {lam : ObserverHiddenIdx obs → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (hlmi : (-observerLmiMatrix obs P lam).PosDef) :
    ∃ α > 0, ∀ {ρ : ℝ}, 0 ≤ ρ → ρ * ‖P‖ ≤ α →
      (∀ η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist),
        lyapunovUpperBound (errorStateMatrix obs) P (observerNonlinearity obs) ρ obs.eps 0 η ≤ 0) ∧
      (∀ {η w : ℝ → EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist)} {τ₀ τ : ℝ},
        (∀ s ≥ τ₀, HasDerivAt η
          ((EuclideanSpace.equiv (Fin nIn ⊕ Fin nDist) ℝ).symm
            (errorStateMatrix obs *ᵥ (η s).ofLp) -
            observerNonlinearity obs (η s) + obs.eps • w s) s) →
        (∀ s ≥ τ₀, ‖w s‖ ≤ 0) →
        τ₀ ≤ τ →
        quadLyapunov P (η τ) ≤ quadLyapunov P (η τ₀) * Real.exp (-ρ * (τ - τ₀))) := by
  obtain ⟨α, hα, hmargin⟩ :=
    observer_lmi_implies_quadratic_decrease obs hL1 hL2 hact1 hact2 hP hlam hlmi
  refine ⟨α, hα, fun {ρ} hρ hρP ↦ ?_⟩
  have hFV : ∀ η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist),
      lyapunovUpperBound (errorStateMatrix obs) P (observerNonlinearity obs) ρ obs.eps 0 η ≤ 0 := by
    intro η
    have hbd := lyapunovUpperBound_le_of_lmi_margin (errorStateMatrix obs) hP
      (observerNonlinearity obs) heps le_rfl hρ hmargin η
    have h1 : 0 ≤ (α - ρ * ‖P‖) * ‖η‖ ^ 2 := mul_nonneg (sub_nonneg.mpr hρP) (sq_nonneg _)
    linarith
  refine ⟨hFV, fun {η w τ₀ τ} hη hw hτ ↦ ?_⟩
  exact quadLyapunov_exp_decay_of_pointwise (errorStateMatrix obs) hP
    (observerNonlinearity obs) ρ obs.eps 0 heps (fun _ _ ↦ Set.mem_univ _) hη hw
    (fun z _ ↦ hFV z) hτ

/-- **Disturbed Input-to-State Ultimate Boundedness from LMI feasibility (Section `sec-method`
& Lemma `thm-LMI`)**: under `(-observerLmiMatrix obs P lam).PosDef` with margin `α > 0`, symmetric
`P` with `0 < ‖P‖`, and bounded disturbance derivative `‖w(s)‖ ≤ M_w`, any solution of the
stretched-time observer error dynamics satisfies
`V(η(τ)) ≤ V(η(τ₀)) exp(-(α / (2 ‖P‖)) (τ - τ₀)) + 4 ε² M_w² ‖P‖³ / α²`
for all `τ ≥ τ₀`. -/
theorem observer_lmi_uub_of_disturbed {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist) (heps : 0 ≤ obs.eps)
    (hL1 : 0 < obs.stateNet.numHidden) (hL2 : 0 < obs.distNet.numHidden)
    (hact1 : obs.stateNet.activation = Real.tanh) (hact2 : obs.distNet.activation = Real.tanh)
    {P : Matrix (Fin nIn ⊕ Fin nDist) (Fin nIn ⊕ Fin nDist) ℝ} (hP : P.IsHermitian)
    (hP_norm : 0 < ‖P‖)
    {lam : ObserverHiddenIdx obs → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (hlmi : (-observerLmiMatrix obs P lam).PosDef) :
    ∃ α > 0, ∀ {Mw : ℝ}, 0 ≤ Mw →
      ∀ {η w : ℝ → EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist)} {τ₀ τ : ℝ},
        (∀ s ≥ τ₀, HasDerivAt η
          ((EuclideanSpace.equiv (Fin nIn ⊕ Fin nDist) ℝ).symm
            (errorStateMatrix obs *ᵥ (η s).ofLp) -
            observerNonlinearity obs (η s) + obs.eps • w s) s) →
        (∀ s ≥ τ₀, ‖w s‖ ≤ Mw) →
        τ₀ ≤ τ →
        quadLyapunov P (η τ) ≤
          quadLyapunov P (η τ₀) * Real.exp (-(α / (2 * ‖P‖)) * (τ - τ₀)) +
            4 * obs.eps ^ 2 * Mw ^ 2 * ‖P‖ ^ 3 / α ^ 2 := by
  obtain ⟨α, hα, hmargin⟩ :=
    observer_lmi_implies_quadratic_decrease obs hL1 hL2 hact1 hact2 hP hlam hlmi
  refine ⟨α, hα, fun {Mw} hMw {η w τ₀ τ} hη hw hτ ↦ ?_⟩
  let μ : ℝ := α / (2 * ‖P‖)
  let C : ℝ := 2 * obs.eps ^ 2 * Mw ^ 2 * ‖P‖ ^ 2 / α
  have hμ_pos : 0 < μ := by positivity
  have hC_nonneg : 0 ≤ C := by positivity
  let W : ℝ → ℝ := fun s ↦ quadLyapunov P (η s) - C / μ
  let dV : ℝ → ℝ := fun s ↦
    ((2 : ℝ) • innerSL ℝ ((Matrix.toEuclideanCLM (n := Fin nIn ⊕ Fin nDist) (𝕜 := ℝ) P) (η s)))
      ((EuclideanSpace.equiv (Fin nIn ⊕ Fin nDist) ℝ).symm
        (errorStateMatrix obs *ᵥ (η s).ofLp) -
        observerNonlinearity obs (η s) + obs.eps • w s)
  have hW_deriv : ∀ s ∈ Ici τ₀, HasDerivAt W (dV s) s := fun s hs ↦ by
    simpa [W, dV] using
      ((hasFDerivAt_quadLyapunov hP (η s)).comp_hasDerivAt s (hη s hs)).sub_const (C / μ)
  have hW_cont : ContinuousOn W (Ici τ₀) := fun s hs ↦
    (hW_deriv s hs).continuousAt.continuousWithinAt
  have hW_within : ∀ s ∈ Ici τ₀, HasDerivWithinAt W (dV s) (Ici s) s := fun s hs ↦
    (hW_deriv s hs).hasDerivWithinAt
  have hW_le : ∀ s ∈ Ici τ₀, dV s ≤ -μ * W s := by
    intro s hs
    obtain ⟨dV0, hdV0, hle⟩ := hasDerivAt_quadLyapunov_along_errorDynamics
      (errorStateMatrix obs) hP (observerNonlinearity obs) 0 obs.eps Mw heps (hη s hs) (hw s hs)
    have hdV_eq : dV s = dV0 := (hW_deriv s hs).unique (hdV0.sub_const (C / μ))
    have hbd := lyapunovUpperBound_le_of_lmi_margin (errorStateMatrix obs) hP
      (observerNonlinearity obs) heps hMw le_rfl hmargin (η s)
    simp only [zero_mul, sub_zero, neg_zero, zero_add] at hle hbd
    have hyoung : 2 * obs.eps * Mw * ‖P‖ * ‖η s‖ ≤ (α / 2) * ‖η s‖ ^ 2 + C := by
      have hsq : 0 ≤ (α * ‖η s‖ - 2 * obs.eps * Mw * ‖P‖) ^ 2 := sq_nonneg _
      have hC_eq : 2 * α * C = 4 * obs.eps ^ 2 * Mw ^ 2 * ‖P‖ ^ 2 := by
        dsimp only [C]; field_simp [hα.ne']; ring
      have hmul : 2 * α * (2 * obs.eps * Mw * ‖P‖ * ‖η s‖) ≤
          2 * α * ((α / 2) * ‖η s‖ ^ 2 + C) := by
        nlinarith [hsq, hC_eq]
      exact le_of_mul_le_mul_left hmul (by positivity)
    have hV_norm : μ * quadLyapunov P (η s) ≤ (α / 2) * ‖η s‖ ^ 2 := by
      have hq := quadLyapunov_le_opNorm_mul_norm_sq P (η s)
      calc μ * quadLyapunov P (η s)
          ≤ μ * (‖P‖ * ‖η s‖ ^ 2) := mul_le_mul_of_nonneg_left hq hμ_pos.le
        _ = (α / 2) * ‖η s‖ ^ 2 := by
            dsimp only [μ]; field_simp [hP_norm.ne']
    have hCμ : μ * (C / μ) = C := mul_div_cancel₀ C hμ_pos.ne'
    dsimp only [W]
    linarith
  have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_cont hW_within hW_le hτ
  have hCμ_nonneg : 0 ≤ C / μ := div_nonneg hC_nonneg hμ_pos.le
  have hexp_pos : 0 < Real.exp (-μ * (τ - τ₀)) := Real.exp_pos _
  have hW0_le : W τ₀ * Real.exp (-μ * (τ - τ₀)) ≤
      quadLyapunov P (η τ₀) * Real.exp (-μ * (τ - τ₀)) := by
    refine mul_le_mul_of_nonneg_right ?_ hexp_pos.le
    dsimp only [W]
    linarith
  have hratio : C / μ = 4 * obs.eps ^ 2 * Mw ^ 2 * ‖P‖ ^ 3 / α ^ 2 := by
    dsimp only [C, μ]
    field_simp [hα.ne', hP_norm.ne']
    ring
  have hfinal : quadLyapunov P (η τ) ≤
      quadLyapunov P (η τ₀) * Real.exp (-μ * (τ - τ₀)) + C / μ := by
    dsimp only [W] at hcomp
    linarith
  simpa [μ, hratio] using hfinal

end ObserverLMI

/-! ### 4. Remark 3 Counterexample (`Θ_LMI ⊈ Θ_point`) and Sharp Repaired Inclusion -/

section Remark3Analysis

/-- Non-degenerate uncertain plant (`n_in = 1, n_u = 1, n_out = 1, n_ω = 1`) for the Remark 3
counterexample. -/
def remark3Plant : UncertainPlant 1 1 1 1 where
  A := !![-2]
  B := !![1]
  C := !![1]
  Bω := !![1]

/-- Non-degenerate 1-hidden-layer `Real.tanh` state subnetwork `π_{θ_1}(y) = tanh(y) + 2 y`. -/
noncomputable def remark3StateNet : ResidualNetwork where
  inDim := 1
  outDim := 1
  numHidden := 1
  widths := fun _ ↦ 1
  hiddenWeights := fun _ ↦ Matrix.of fun _ _ ↦ 1
  outputWeight := !![1]
  shortcutWeight := !![2]
  activation := Real.tanh

/-- Non-degenerate 1-hidden-layer `Real.tanh` disturbance subnetwork
`π_{θ_2}(y) = -(1/4) tanh(y) + y`. -/
noncomputable def remark3DistNet : ResidualNetwork where
  inDim := 1
  outDim := 1
  numHidden := 1
  widths := fun _ ↦ 1
  hiddenWeights := fun _ ↦ Matrix.of fun _ _ ↦ 1
  outputWeight := !![-(1 / 4 : ℝ)]
  shortcutWeight := !![1]
  activation := Real.tanh

/-- Non-degenerate neural observer configuration `obs` in `Θ_LMI` for Remark 3. -/
noncomputable def remark3Obs : ObserverConfig 1 1 1 1 where
  plant := remark3Plant
  eps := 1
  stateNet := remark3StateNet
  distNet := remark3DistNet
  stateNet_in := rfl
  stateNet_out := rfl
  distNet_in := rfl
  distNet_out := rfl

/-- Symmetric positive-definite Lyapunov matrix `P = [[2, -1], [-1, 2]]`. -/
def remark3P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks !![2] !![-1] !![-1] !![2]

/-- Strictly positive diagonal sector multiplier `Λ = diag(2, 1/4)`. -/
noncomputable def remark3Lam : ObserverHiddenIdx remark3Obs → ℝ :=
  Sum.elim (fun _ ↦ 2) (fun _ ↦ 1 / 4)

/-- `remark3Lam` is strictly positive on every hidden neuron. -/
theorem remark3Lam_pos : ∀ k : ObserverHiddenIdx remark3Obs, 0 < remark3Lam k := by
  intro k
  rcases k with p | p <;> norm_num [remark3Lam]

/-- `remark3P = [[2, -1], [-1, 2]]` is symmetric positive definite (`P.PosDef`). -/
theorem remark3P_posDef : remark3P.PosDef := by
  have hHerm : remark3P.IsHermitian := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [remark3P]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x hx ↦ ?_⟩
  set x1 := x (Sum.inl 0)
  set x2 := x (Sum.inr 0)
  have hne : x1 ≠ 0 ∨ x2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext a
    rcases a with i | i <;> fin_cases i <;> simp [x1, x2, h.1, h.2]
  have hid : dotProduct x (remark3P *ᵥ x) = x1 ^ 2 + x2 ^ 2 + (x1 - x2) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, remark3P, Fintype.sum_sum_type, x1, x2]
    ring
  simp only [star_trivial]
  rw [hid]
  rcases hne with h1 | h2
  · have h1sq : 0 < x1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg x2, sq_nonneg (x1 - x2)]
  · have h2sq : 0 < x2 ^ 2 := sq_pos_of_ne_zero h2
    nlinarith [sq_nonneg x1, sq_nonneg (x1 - x2)]

private lemma fin_sum_of_eq_one {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    (∑ j : Fin n, f j) = f ⟨0, hn.symm ▸ Nat.one_pos⟩ := by
  subst hn
  simp

private lemma remark3StateNet_hidden_eq (x : remark3Obs.stateNet.HiddenIdx) :
    x = ⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩ := by
  rcases x with ⟨⟨l, hl⟩, ⟨j, hj⟩⟩
  obtain rfl : l = 0 := Nat.lt_one_iff.mp hl
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  rfl

private lemma remark3DistNet_hidden_eq (x : remark3Obs.distNet.HiddenIdx) :
    x = ⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩ := by
  rcases x with ⟨⟨l, hl⟩, ⟨j, hj⟩⟩
  obtain rfl : l = 0 := Nat.lt_one_iff.mp hl
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  rfl

/-- Explicit coordinate evaluation of `remark3P *ᵥ η`. -/
theorem remark3P_mulVec_eval (η : Fin 1 ⊕ Fin 1 → ℝ) :
    (remark3P *ᵥ η) (Sum.inl 0) = 2 * η (Sum.inl 0) - η (Sum.inr 0) ∧
      (remark3P *ᵥ η) (Sum.inr 0) = -η (Sum.inl 0) + 2 * η (Sum.inr 0) := by
  constructor <;>
    · simp only [remark3P, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      ring

private lemma remark3A_mulVec_eval (η : Fin 1 ⊕ Fin 1 → ℝ) :
    (errorStateMatrix remark3Obs *ᵥ η) (Sum.inl 0) = -2 * η (Sum.inl 0) + η (Sum.inr 0) ∧
      (errorStateMatrix remark3Obs *ᵥ η) (Sum.inr 0) = 0 := by
  rw [errorStateMatrix_def]
  constructor <;>
    simp [remark3Obs, remark3Plant, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma remark3Nν_mulVec_eval (η : Fin 1 ⊕ Fin 1 → ℝ)
    (s : ObserverHiddenIdx remark3Obs → ℝ) :
    let p1 : remark3Obs.stateNet.HiddenIdx := ⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩
    let p2 : remark3Obs.distNet.HiddenIdx := ⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩
    (obsIsolationNνx remark3Obs *ᵥ η + obsIsolationNνs remark3Obs *ᵥ s) (Sum.inl 0) =
        2 * η (Sum.inl 0) + s (Sum.inl p1) ∧
      (obsIsolationNνx remark3Obs *ᵥ η + obsIsolationNνs remark3Obs *ᵥ s) (Sum.inr 0) =
        η (Sum.inl 0) - (1 / 4 : ℝ) * s (Sum.inr p2) := by
  intro p1 p2
  constructor
  · simp only [Pi.add_apply, obsIsolationNνx, obsIsolationNνs,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Sum.elim_inl,
      ← Matrix.mulVec_mulVec]
    rw [reindexMatrix_mulVec, reindexMatrix_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    rw [fin_sum_of_eq_one remark3Obs.stateNet_in, fin_sum_of_eq_one rfl]
    rw [Finset.sum_eq_single p1
      (fun x _ hx ↦ absurd (remark3StateNet_hidden_eq x) hx)
      (fun h ↦ absurd (Finset.mem_univ p1) h)]
    have h1 : remark3Obs.stateNet.isolationNpiX
        ((finCastEquiv remark3Obs.stateNet_out).symm 0)
        ⟨0, remark3Obs.stateNet_in.symm ▸ Nat.one_pos⟩ = 2 := rfl
    have h2 : remark3Obs.plant.C
        ((finCastEquiv remark3Obs.stateNet_in)
          ⟨0, remark3Obs.stateNet_in.symm ▸ Nat.one_pos⟩)
        ⟨0, Nat.one_pos⟩ = 1 := rfl
    have h3 : remark3Obs.stateNet.isolationNpiS
        ((finCastEquiv remark3Obs.stateNet_out).symm 0) p1 = 1 := rfl
    rw [h1, h2, h3]
    simp only [Function.comp_apply, Equiv.refl_apply]
    have h0 : (⟨0, Nat.one_pos⟩ : Fin 1) = 0 := rfl
    rw [h0]
    ring
  · simp only [Pi.add_apply, obsIsolationNνx, obsIsolationNνs,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_inr,
      ← Matrix.mulVec_mulVec]
    rw [reindexMatrix_mulVec, reindexMatrix_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    rw [fin_sum_of_eq_one remark3Obs.distNet_in, fin_sum_of_eq_one rfl]
    rw [Finset.sum_eq_single p2
      (fun x _ hx ↦ absurd (remark3DistNet_hidden_eq x) hx)
      (fun h ↦ absurd (Finset.mem_univ p2) h)]
    have h1 : remark3Obs.distNet.isolationNpiX
        ((finCastEquiv remark3Obs.distNet_out).symm 0)
        ⟨0, remark3Obs.distNet_in.symm ▸ Nat.one_pos⟩ = 1 := rfl
    have h2 : remark3Obs.plant.C
        ((finCastEquiv remark3Obs.distNet_in)
          ⟨0, remark3Obs.distNet_in.symm ▸ Nat.one_pos⟩)
        ⟨0, Nat.one_pos⟩ = 1 := rfl
    have h3 : remark3Obs.distNet.isolationNpiS
        ((finCastEquiv remark3Obs.distNet_out).symm 0) p2 = -(1 / 4 : ℝ) := rfl
    rw [h1, h2, h3]
    simp only [Function.comp_apply, Equiv.refl_apply]
    have h0 : (⟨0, Nat.one_pos⟩ : Fin 1) = 0 := rfl
    rw [h0]
    ring

private lemma remark3Nξ_mulVec_eval (η : Fin 1 ⊕ Fin 1 → ℝ)
    (s : ObserverHiddenIdx remark3Obs → ℝ) :
    let p1 : remark3Obs.stateNet.HiddenIdx := ⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩
    let p2 : remark3Obs.distNet.HiddenIdx := ⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩
    (obsIsolationNξx remark3Obs *ᵥ η + obsIsolationNξs remark3Obs *ᵥ s) (Sum.inl p1) =
        η (Sum.inl 0) ∧
      (obsIsolationNξx remark3Obs *ᵥ η + obsIsolationNξs remark3Obs *ᵥ s) (Sum.inr p2) =
        η (Sum.inl 0) := by
  intro p1 p2
  constructor
  · simp only [Pi.add_apply, obsIsolationNξx, obsIsolationNξs,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Sum.elim_inl,
      ← Matrix.mulVec_mulVec]
    rw [reindexMatrix_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    rw [fin_sum_of_eq_one remark3Obs.stateNet_in, fin_sum_of_eq_one rfl]
    rw [Finset.sum_eq_single p1
      (fun x _ hx ↦ absurd (remark3StateNet_hidden_eq x) hx)
      (fun h ↦ absurd (Finset.mem_univ p1) h)]
    have h1 : remark3Obs.stateNet.isolationNxiX
        ((Equiv.refl remark3Obs.stateNet.HiddenIdx).symm p1)
        ⟨0, remark3Obs.stateNet_in.symm ▸ Nat.one_pos⟩ = 1 := rfl
    have h2 : remark3Obs.plant.C
        ((finCastEquiv remark3Obs.stateNet_in)
          ⟨0, remark3Obs.stateNet_in.symm ▸ Nat.one_pos⟩)
        ⟨0, Nat.one_pos⟩ = 1 := rfl
    have h3 : remark3Obs.stateNet.isolationNxiS p1 p1 = 0 := rfl
    rw [h1, h2, h3]
    simp only [Function.comp_apply]
    have h0 : (⟨0, Nat.one_pos⟩ : Fin 1) = 0 := rfl
    rw [h0]
    ring
  · simp only [Pi.add_apply, obsIsolationNξx, obsIsolationNξs,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_inr,
      ← Matrix.mulVec_mulVec]
    rw [reindexMatrix_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    rw [fin_sum_of_eq_one remark3Obs.distNet_in, fin_sum_of_eq_one rfl]
    rw [Finset.sum_eq_single p2
      (fun x _ hx ↦ absurd (remark3DistNet_hidden_eq x) hx)
      (fun h ↦ absurd (Finset.mem_univ p2) h)]
    have h1 : remark3Obs.distNet.isolationNxiX
        ((Equiv.refl remark3Obs.distNet.HiddenIdx).symm p2)
        ⟨0, remark3Obs.distNet_in.symm ▸ Nat.one_pos⟩ = 1 := rfl
    have h2 : remark3Obs.plant.C
        ((finCastEquiv remark3Obs.distNet_in)
          ⟨0, remark3Obs.distNet_in.symm ▸ Nat.one_pos⟩)
        ⟨0, Nat.one_pos⟩ = 1 := rfl
    have h3 : remark3Obs.distNet.isolationNxiS p2 p2 = 0 := rfl
    rw [h1, h2, h3]
    simp only [Function.comp_apply]
    have h0 : (⟨0, Nat.one_pos⟩ : Fin 1) = 0 := rfl
    rw [h0]
    ring

/-- Explicit coordinate evaluation of `observerNonlinearity remark3Obs` on any error vector `η`. -/
theorem remark3_observerNonlinearity_eval
    (η : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    (observerNonlinearity remark3Obs η).ofLp (Sum.inl 0) =
        Real.tanh (η.ofLp (Sum.inl 0)) + 2 * η.ofLp (Sum.inl 0) ∧
      (observerNonlinearity remark3Obs η).ofLp (Sum.inr 0) =
        -(1 / 4 : ℝ) * Real.tanh (η.ofLp (Sum.inl 0)) + η.ofLp (Sum.inl 0) := by
  let x1 : EuclideanSpace ℝ (Fin remark3Obs.stateNet.inDim) :=
    (EuclideanSpace.equiv (Fin remark3Obs.stateNet.inDim) ℝ).symm
      (fun k ↦ (remark3Obs.plant.C *ᵥ (fun r ↦ η.ofLp (Sum.inl r)))
        (Fin.cast remark3Obs.stateNet_in k))
  let x2 : EuclideanSpace ℝ (Fin remark3Obs.distNet.inDim) :=
    (EuclideanSpace.equiv (Fin remark3Obs.distNet.inDim) ℝ).symm
      (fun k ↦ (remark3Obs.plant.C *ᵥ (fun r ↦ η.ofLp (Sum.inl r)))
        (Fin.cast remark3Obs.distNet_in k))
  let ix1 : Fin remark3Obs.stateNet.inDim := ⟨0, remark3Obs.stateNet_in.symm ▸ Nat.one_pos⟩
  let ix2 : Fin remark3Obs.distNet.inDim := ⟨0, remark3Obs.distNet_in.symm ▸ Nat.one_pos⟩
  have hx1_0 : x1.ofLp ix1 = η.ofLp (Sum.inl 0) := by
    change (∑ j : Fin 1, remark3Obs.plant.C (Fin.cast remark3Obs.stateNet_in ix1) j *
        η.ofLp (Sum.inl j)) = η.ofLp (Sum.inl 0)
    rw [fin_sum_of_eq_one rfl]
    have hC : remark3Obs.plant.C (Fin.cast remark3Obs.stateNet_in ix1)
        ⟨0, Nat.one_pos⟩ = 1 := rfl
    have h0 : (⟨0, Nat.one_pos⟩ : Fin 1) = 0 := rfl
    rw [hC, h0, one_mul]
  have hx2_0 : x2.ofLp ix2 = η.ofLp (Sum.inl 0) := by
    change (∑ j : Fin 1, remark3Obs.plant.C (Fin.cast remark3Obs.distNet_in ix2) j *
        η.ofLp (Sum.inl j)) = η.ofLp (Sum.inl 0)
    rw [fin_sum_of_eq_one rfl]
    have hC : remark3Obs.plant.C (Fin.cast remark3Obs.distNet_in ix2)
        ⟨0, Nat.one_pos⟩ = 1 := rfl
    have h0 : (⟨0, Nat.one_pos⟩ : Fin 1) = 0 := rfl
    rw [hC, h0, one_mul]
  let l0_1 : Fin remark3Obs.stateNet.numHidden := ⟨0, Nat.one_pos⟩
  let i0_1 : Fin (remark3Obs.stateNet.widths l0_1) := ⟨0, Nat.one_pos⟩
  let l0_2 : Fin remark3Obs.distNet.numHidden := ⟨0, Nat.one_pos⟩
  let i0_2 : Fin (remark3Obs.distNet.widths l0_2) := ⟨0, Nat.one_pos⟩
  have hl1 : (remark3Obs.stateNet.layerOutputNat x1 (l0_1.val + 1)).ofLp
      (Fin.cast (stageDimNat_succ_of_lt remark3Obs.stateNet.inDim remark3Obs.stateNet.widths
        l0_1.isLt).symm i0_1) = Real.tanh (η.ofLp (Sum.inl 0)) := by
    rw [ResidualNetwork.layerOutputNat_succ_apply]
    have hact1 : remark3Obs.stateNet.activation = Real.tanh := rfl
    have hmul1 : (remark3Obs.stateNet.hiddenWeights l0_1 *ᵥ
        (remark3Obs.stateNet.layerOutputNat x1 l0_1.val).ofLp) i0_1 = η.ofLp (Sum.inl 0) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [fin_sum_of_eq_one (stageDimNat_zero remark3Obs.stateNet.inDim
        remark3Obs.stateNet.widths)]
      have hw : remark3Obs.stateNet.hiddenWeights l0_1 i0_1
          ⟨0, (stageDimNat_zero remark3Obs.stateNet.inDim
            remark3Obs.stateNet.widths).symm ▸ Nat.one_pos⟩ = 1 := rfl
      have hx_layer : (remark3Obs.stateNet.layerOutputNat x1 l0_1.val).ofLp
          ⟨0, (stageDimNat_zero remark3Obs.stateNet.inDim
            remark3Obs.stateNet.widths).symm ▸ Nat.one_pos⟩ = x1.ofLp ix1 := rfl
      rw [hw, hx_layer, hx1_0, one_mul]
    rw [hact1, hmul1]
  have hl2 : (remark3Obs.distNet.layerOutputNat x2 (l0_2.val + 1)).ofLp
      (Fin.cast (stageDimNat_succ_of_lt remark3Obs.distNet.inDim remark3Obs.distNet.widths
        l0_2.isLt).symm i0_2) = Real.tanh (η.ofLp (Sum.inl 0)) := by
    rw [ResidualNetwork.layerOutputNat_succ_apply]
    have hact2 : remark3Obs.distNet.activation = Real.tanh := rfl
    have hmul2 : (remark3Obs.distNet.hiddenWeights l0_2 *ᵥ
        (remark3Obs.distNet.layerOutputNat x2 l0_2.val).ofLp) i0_2 = η.ofLp (Sum.inl 0) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [fin_sum_of_eq_one (stageDimNat_zero remark3Obs.distNet.inDim
        remark3Obs.distNet.widths)]
      have hw : remark3Obs.distNet.hiddenWeights l0_2 i0_2
          ⟨0, (stageDimNat_zero remark3Obs.distNet.inDim
            remark3Obs.distNet.widths).symm ▸ Nat.one_pos⟩ = 1 := rfl
      have hx_layer : (remark3Obs.distNet.layerOutputNat x2 l0_2.val).ofLp
          ⟨0, (stageDimNat_zero remark3Obs.distNet.inDim
            remark3Obs.distNet.widths).symm ▸ Nat.one_pos⟩ = x2.ofLp ix2 := rfl
      rw [hw, hx_layer, hx2_0, one_mul]
    rw [hact2, hmul2]
  change (remark3Obs.stateNet.eval x1).ofLp (Fin.cast remark3Obs.stateNet_out.symm 0) = _ ∧
    (remark3Obs.distNet.eval x2).ofLp (Fin.cast remark3Obs.distNet_out.symm 0) = _
  constructor
  · rw [ResidualNetwork.eval_apply]
    simp only [Matrix.mulVec, dotProduct]
    have hdim1 : stageDimNat remark3Obs.stateNet.inDim remark3Obs.stateNet.widths
        remark3Obs.stateNet.numHidden = 1 := rfl
    rw [fin_sum_of_eq_one hdim1, fin_sum_of_eq_one remark3Obs.stateNet_in]
    let j0 : Fin (stageDimNat remark3Obs.stateNet.inDim remark3Obs.stateNet.widths
        remark3Obs.stateNet.numHidden) := ⟨0, hdim1.symm ▸ Nat.one_pos⟩
    have hout : remark3Obs.stateNet.outputWeight (Fin.cast remark3Obs.stateNet_out.symm 0) j0 =
        1 := rfl
    have hshort : remark3Obs.stateNet.shortcutWeight (Fin.cast remark3Obs.stateNet_out.symm 0)
        ix1 = 2 := rfl
    have hlayer_eq : (remark3Obs.stateNet.layerOutputNat x1 remark3Obs.stateNet.numHidden).ofLp j0 =
        (remark3Obs.stateNet.layerOutputNat x1 (l0_1.val + 1)).ofLp
          (Fin.cast (stageDimNat_succ_of_lt remark3Obs.stateNet.inDim remark3Obs.stateNet.widths
            l0_1.isLt).symm i0_1) := rfl
    change remark3Obs.stateNet.outputWeight (Fin.cast remark3Obs.stateNet_out.symm 0) j0 *
        (remark3Obs.stateNet.layerOutputNat x1 remark3Obs.stateNet.numHidden).ofLp j0 +
      remark3Obs.stateNet.shortcutWeight (Fin.cast remark3Obs.stateNet_out.symm 0) ix1 *
        x1.ofLp ix1 = _
    rw [hout, hlayer_eq, hl1, hshort, hx1_0]
    ring
  · rw [ResidualNetwork.eval_apply]
    simp only [Matrix.mulVec, dotProduct]
    have hdim2 : stageDimNat remark3Obs.distNet.inDim remark3Obs.distNet.widths
        remark3Obs.distNet.numHidden = 1 := rfl
    rw [fin_sum_of_eq_one hdim2, fin_sum_of_eq_one remark3Obs.distNet_in]
    let j0 : Fin (stageDimNat remark3Obs.distNet.inDim remark3Obs.distNet.widths
        remark3Obs.distNet.numHidden) := ⟨0, hdim2.symm ▸ Nat.one_pos⟩
    have hout : remark3Obs.distNet.outputWeight (Fin.cast remark3Obs.distNet_out.symm 0) j0 =
        -(1 / 4 : ℝ) := rfl
    have hshort : remark3Obs.distNet.shortcutWeight (Fin.cast remark3Obs.distNet_out.symm 0)
        ix2 = 1 := rfl
    have hlayer_eq : (remark3Obs.distNet.layerOutputNat x2 remark3Obs.distNet.numHidden).ofLp j0 =
        (remark3Obs.distNet.layerOutputNat x2 (l0_2.val + 1)).ofLp
          (Fin.cast (stageDimNat_succ_of_lt remark3Obs.distNet.inDim remark3Obs.distNet.widths
            l0_2.isLt).symm i0_2) := rfl
    change remark3Obs.distNet.outputWeight (Fin.cast remark3Obs.distNet_out.symm 0) j0 *
        (remark3Obs.distNet.layerOutputNat x2 remark3Obs.distNet.numHidden).ofLp j0 +
      remark3Obs.distNet.shortcutWeight (Fin.cast remark3Obs.distNet_out.symm 0) ix2 *
        x2.ofLp ix2 = _
    rw [hout, hlayer_eq, hl2, hshort, hx2_0]
    ring

/-- Explicit coordinate evaluation of the quadratic form
`ηᵀ (A_εᵀ P + P A_ε + ρ P) η` for `remark3Obs` and `remark3P`. -/
theorem remark3_quad_eval (ρ : ℝ) (η : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    ⟪η, (Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ)
        ((errorStateMatrix remark3Obs)ᵀ * remark3P + remark3P * errorStateMatrix remark3Obs +
          ρ • remark3P)) η⟫_ℝ =
      2 * ((-2 * η.ofLp (Sum.inl 0) + η.ofLp (Sum.inr 0)) *
            (2 * η.ofLp (Sum.inl 0) - η.ofLp (Sum.inr 0))) +
        ρ * (η.ofLp (Sum.inl 0) * (2 * η.ofLp (Sum.inl 0) - η.ofLp (Sum.inr 0)) +
          η.ofLp (Sum.inr 0) * (-η.ofLp (Sum.inl 0) + 2 * η.ofLp (Sum.inr 0))) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanCLM_apply,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply, star_trivial]
  rw [dotProduct_comm, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  obtain ⟨hP1, hP2⟩ := remark3P_mulVec_eval η.ofLp
  obtain ⟨hA1, hA2⟩ := remark3A_mulVec_eval η.ofLp
  have h1 : dotProduct (errorStateMatrix remark3Obs *ᵥ η.ofLp) (remark3P *ᵥ η.ofLp) =
      (-2 * η.ofLp (Sum.inl 0) + η.ofLp (Sum.inr 0)) *
        (2 * η.ofLp (Sum.inl 0) - η.ofLp (Sum.inr 0)) := by
    simp [dotProduct, Fintype.sum_sum_type, hA1, hA2, hP1, hP2]
  have h2 : dotProduct η.ofLp (remark3P *ᵥ (errorStateMatrix remark3Obs *ᵥ η.ofLp)) =
      (-2 * η.ofLp (Sum.inl 0) + η.ofLp (Sum.inr 0)) *
        (2 * η.ofLp (Sum.inl 0) - η.ofLp (Sum.inr 0)) := by
    rw [Matrix.dotProduct_mulVec]
    nth_rw 1 [remark3P_posDef.isHermitian.eq.symm]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.vecMul_transpose, dotProduct_comm]
    exact h1
  have h3 : dotProduct η.ofLp (remark3P *ᵥ η.ofLp) =
      η.ofLp (Sum.inl 0) * (2 * η.ofLp (Sum.inl 0) - η.ofLp (Sum.inr 0)) +
        η.ofLp (Sum.inr 0) * (-η.ofLp (Sum.inl 0) + 2 * η.ofLp (Sum.inr 0)) := by
    simp [dotProduct, Fintype.sum_sum_type, hP1, hP2]
  rw [h1, h2, h3]
  ring

/-- Explicit coordinate evaluation of `‖P η‖²` for `remark3P`. -/
theorem remark3_Pη_norm_eval (η : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    ‖(Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ) remark3P) η‖ ^ 2 =
      (2 * η.ofLp (Sum.inl 0) - η.ofLp (Sum.inr 0)) ^ 2 +
        (-η.ofLp (Sum.inl 0) + 2 * η.ofLp (Sum.inr 0)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  obtain ⟨hP1, hP2⟩ := remark3P_mulVec_eval η.ofLp
  simp [Matrix.toEuclideanCLM_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, hP1, hP2]

/-- `remark3Obs` strictly satisfies the global LMI `H(θ) ≺ O` (`(-H(θ)).PosDef`), so
`θ ∈ Θ_LMI`. -/
theorem remark3Lmi_posDef :
    (-observerLmiMatrix remark3Obs remark3P remark3Lam).PosDef := by
  have hHerm : (-observerLmiMatrix remark3Obs remark3P remark3Lam).IsHermitian :=
    (isHermitian_observerLmiMatrix remark3Obs remark3P_posDef.isHermitian remark3Lam).neg
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun z hz ↦ ?_⟩
  let η : Fin 1 ⊕ Fin 1 → ℝ := fun i ↦ z (Sum.inl i)
  let s : ObserverHiddenIdx remark3Obs → ℝ := fun k ↦ z (Sum.inr k)
  have hz_eq : z = Sum.elim η s := by
    ext a
    rcases a with i | k <;> rfl
  rw [hz_eq, Matrix.neg_mulVec, dotProduct_neg]
  have hquad := quadForm_lmiCertificateMatrix_eq (errorStateMatrix remark3Obs)
    remark3P_posDef.isHermitian (obsIsolationNνx remark3Obs) (obsIsolationNνs remark3Obs)
    (obsIsolationNξx remark3Obs) (obsIsolationNξs remark3Obs) remark3Lam η s
  change 0 < -dotProduct (Sum.elim η s)
      (lmiCertificateMatrix (errorStateMatrix remark3Obs) remark3P
        (obsIsolationNνx remark3Obs) (obsIsolationNνs remark3Obs)
        (obsIsolationNξx remark3Obs) (obsIsolationNξs remark3Obs) remark3Lam *ᵥ
        Sum.elim η s)
  rw [hquad]
  let p1 : remark3Obs.stateNet.HiddenIdx := ⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩
  let p2 : remark3Obs.distNet.HiddenIdx := ⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩
  set η1 := η (Sum.inl 0)
  set η2 := η (Sum.inr 0)
  set s1 := s (Sum.inl p1)
  set s2 := s (Sum.inr p2)
  have hne : η1 ≠ 0 ∨ η2 ≠ 0 ∨ s1 ≠ 0 ∨ s2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    ext a
    rcases a with (i | i) | (p | p)
    · fin_cases i; exact h.1
    · fin_cases i; exact h.2.1
    · rw [remark3StateNet_hidden_eq p]; exact h.2.2.1
    · rw [remark3DistNet_hidden_eq p]; exact h.2.2.2
  have hA_sym : dotProduct η (((errorStateMatrix remark3Obs)ᵀ * remark3P +
      remark3P * errorStateMatrix remark3Obs) *ᵥ η) =
      2 * dotProduct (errorStateMatrix remark3Obs *ᵥ η) (remark3P *ᵥ η) := by
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hp : dotProduct η (remark3P *ᵥ (errorStateMatrix remark3Obs *ᵥ η)) =
        dotProduct (errorStateMatrix remark3Obs *ᵥ η) (remark3P *ᵥ η) := by
      rw [Matrix.dotProduct_mulVec]
      nth_rw 1 [remark3P_posDef.isHermitian.eq.symm]
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.vecMul_transpose, dotProduct_comm]
    rw [hp, two_mul]
  obtain ⟨hP1, hP2⟩ := remark3P_mulVec_eval η
  obtain ⟨hA1, hA2⟩ := remark3A_mulVec_eval η
  obtain ⟨hNν1, hNν2⟩ := remark3Nν_mulVec_eval η s
  obtain ⟨hNξ1, hNξ2⟩ := remark3Nξ_mulVec_eval η s
  have hterm1 : dotProduct η (((errorStateMatrix remark3Obs)ᵀ * remark3P +
      remark3P * errorStateMatrix remark3Obs) *ᵥ η) =
      2 * ((-2 * η1 + η2) * (2 * η1 - η2)) := by
    rw [hA_sym]
    simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hA1, hA2, hP1, hP2]
    dsimp only [η1, η2]
    ring
  have hterm2 : dotProduct (obsIsolationNνx remark3Obs *ᵥ η + obsIsolationNνs remark3Obs *ᵥ s)
      (remark3P *ᵥ η) =
      (2 * η1 + s1) * (2 * η1 - η2) + (η1 - (1 / 4 : ℝ) * s2) * (-η1 + 2 * η2) := by
    rw [dotProduct, Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [hNν1, hNν2, hP1, hP2]
  have hterm3 : ∑ k : ObserverHiddenIdx remark3Obs,
      remark3Lam k * (((obsIsolationNξx remark3Obs *ᵥ η +
        obsIsolationNξs remark3Obs *ᵥ s) k - s k) * s k) =
      2 * ((η1 - s1) * s1) + (1 / 4 : ℝ) * ((η1 - s2) * s2) := by
    rw [Fintype.sum_sum_type]
    rw [Finset.sum_eq_single p1
      (fun x _ hx ↦ absurd (remark3StateNet_hidden_eq x) hx)
      (fun h ↦ absurd (Finset.mem_univ p1) h)]
    rw [Finset.sum_eq_single p2
      (fun x _ hx ↦ absurd (remark3DistNet_hidden_eq x) hx)
      (fun h ↦ absurd (Finset.mem_univ p2) h)]
    change remark3Lam (Sum.inl p1) * (((obsIsolationNξx remark3Obs *ᵥ η +
        obsIsolationNξs remark3Obs *ᵥ s) (Sum.inl p1) - s1) * s1) +
      remark3Lam (Sum.inr p2) * (((obsIsolationNξx remark3Obs *ᵥ η +
        obsIsolationNξs remark3Obs *ᵥ s) (Sum.inr p2) - s2) * s2) = _
    rw [hNξ1, hNξ2]
    simp only [remark3Lam, Sum.elim_inl, Sum.elim_inr]
    rfl
  have hpoly :
      -(dotProduct η (((errorStateMatrix remark3Obs)ᵀ * remark3P +
            remark3P * errorStateMatrix remark3Obs) *ᵥ η) -
          2 * dotProduct (obsIsolationNνx remark3Obs *ᵥ η + obsIsolationNνs remark3Obs *ᵥ s)
            (remark3P *ᵥ η) +
          2 * ∑ k : ObserverHiddenIdx remark3Obs,
            remark3Lam k * (((obsIsolationNξx remark3Obs *ᵥ η +
              obsIsolationNξs remark3Obs *ᵥ s) k - s k) * s k)) =
        (6 / 5 : ℝ) * η1 ^ 2 + (5 / 4 : ℝ) * (η2 - (16 / 5 : ℝ) * η1) ^ 2 +
          4 * (s1 - (1 / 4 : ℝ) * η2) ^ 2 + (1 / 2 : ℝ) * (s2 - η2) ^ 2 := by
    rw [hterm1, hterm2, hterm3]
    ring
  rw [hpoly]
  by_contra hle
  push Not at hle
  have ha0 : 0 ≤ (6 / 5 : ℝ) * η1 ^ 2 := by positivity
  have hb0 : 0 ≤ (5 / 4 : ℝ) * (η2 - (16 / 5 : ℝ) * η1) ^ 2 := by positivity
  have hc0 : 0 ≤ (4 : ℝ) * (s1 - (1 / 4 : ℝ) * η2) ^ 2 := by positivity
  have hd0 : 0 ≤ (1 / 2 : ℝ) * (s2 - η2) ^ 2 := by positivity
  have ha : (6 / 5 : ℝ) * η1 ^ 2 = 0 := by linarith
  have hb : (5 / 4 : ℝ) * (η2 - (16 / 5 : ℝ) * η1) ^ 2 = 0 := by linarith
  have hc : (4 : ℝ) * (s1 - (1 / 4 : ℝ) * η2) ^ 2 = 0 := by linarith
  have hd : (1 / 2 : ℝ) * (s2 - η2) ^ 2 = 0 := by linarith
  have h1 : η1 = 0 := by simpa using ha
  have h2 : η2 = 0 := by
    have h2' : η2 - (16 / 5 : ℝ) * η1 = 0 := by simpa using hb
    linarith
  have h3 : s1 = 0 := by
    have h3' : s1 - (1 / 4 : ℝ) * η2 = 0 := by simpa using hc
    linarith
  have h4 : s2 = 0 := by
    have h4' : s2 - η2 = 0 := by simpa using hd
    linarith
  rcases hne with h | h | h | h <;> exact h ‹_›

/-- **Remark 3 counterexample at the origin**: for `X = closedBall 0 1`, `0 ∈ X` and
`F_V(0, θ) = 0`, contradicting strict inequality `F_V(η, θ) < 0` on `X` for `remark3Obs ∈ Θ_LMI`. -/
theorem remark3_not_thetaPoint_origin (ρ Mw : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1 ∧
      lyapunovUpperBound (errorStateMatrix remark3Obs) remark3P
        (observerNonlinearity remark3Obs) ρ remark3Obs.eps Mw 0 = 0 := by
  refine ⟨Metric.mem_closedBall_self zero_le_one, ?_⟩
  simp [lyapunovUpperBound_def]

/-- **Remark 3 counterexample at a nonzero error state**: even away from the origin (`η ≠ 0`) and
even for weak inequality (`F_V(η, θ) ≤ 0`), with `ρ = 1/2 > 0` and `M_w = 1 > 0`, the point
`η₀ = (0, 1/10) ∈ closedBall 0 1` satisfies `η₀ ≠ 0` and `0 < F_V(η₀, θ)`, proving
`remark3Obs ∈ Θ_LMI` yet `remark3Obs ∉ Θ_point`. -/
theorem remark3_not_thetaPoint_nonzero :
    ∃ η₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1,
      η₀ ≠ 0 ∧
      0 < lyapunovUpperBound (errorStateMatrix remark3Obs) remark3P
        (observerNonlinearity remark3Obs) (1 / 2) remark3Obs.eps 1 η₀ := by
  let η₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    (EuclideanSpace.equiv (Fin 1 ⊕ Fin 1) ℝ).symm (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1 / 10))
  refine ⟨η₀, ?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fintype.sum_sum_type]
    have hsum : (∑ i : Fin 1, ‖η₀.ofLp (Sum.inl i)‖ ^ 2 +
        ∑ j : Fin 1, ‖η₀.ofLp (Sum.inr j)‖ ^ 2) = (1 / 10 : ℝ) ^ 2 := by
      simp [η₀]
    rw [hsum, Real.sqrt_sq (by norm_num)]
    norm_num
  · intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ v.ofLp (Sum.inr 0)) h0
    simp [η₀] at hval
  · rw [lyapunovUpperBound_eq_of_isHermitian (errorStateMatrix remark3Obs)
      remark3P_posDef.isHermitian (observerNonlinearity remark3Obs) (1 / 2) remark3Obs.eps 1 η₀]
    obtain ⟨hnonlin1, hnonlin2⟩ := remark3_observerNonlinearity_eval η₀
    have hη0_1 : η₀.ofLp (Sum.inl 0) = 0 := rfl
    have hη0_2 : η₀.ofLp (Sum.inr 0) = 1 / 10 := rfl
    have hν0 : observerNonlinearity remark3Obs η₀ = 0 := by
      ext idx
      rcases idx with i | i <;> fin_cases i <;>
        simp [hnonlin1, hnonlin2, hη0_1]
    have hq_val : ⟪η₀, (Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ)
        ((errorStateMatrix remark3Obs)ᵀ * remark3P + remark3P * errorStateMatrix remark3Obs +
          (1 / 2 : ℝ) • remark3P)) η₀⟫_ℝ = -(1 / 100 : ℝ) := by
      rw [remark3_quad_eval, hη0_1, hη0_2]
      norm_num
    have hPη_norm : (2 / 10 : ℝ) ≤ ‖(Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ)
        remark3P) η₀‖ := by
      have hsq : (2 / 10 : ℝ) ^ 2 ≤
          ‖(Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ) remark3P) η₀‖ ^ 2 := by
        rw [remark3_Pη_norm_eval, hη0_1, hη0_2]
        norm_num
      have hle := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by norm_num), Real.sqrt_sq (norm_nonneg _)] at hle
    have hν_inner : ⟪observerNonlinearity remark3Obs η₀,
        (Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 1) (𝕜 := ℝ) remark3P) η₀⟫_ℝ = 0 := by
      rw [hν0, inner_zero_left]
    have heps_eq : remark3Obs.eps = 1 := rfl
    rw [hq_val, hν_inner, heps_eq]
    linarith

/-- **Sharp Repaired Remark 3 Inclusion (Undisturbed regime `M_w = 0`)**: if `obs` has `Real.tanh`
activations, `0 < obs.stateNet.numHidden`, `0 < obs.distNet.numHidden`, `P` is symmetric,
`λ_k ≥ 0`, and `(-observerLmiMatrix obs P lam).PosDef`, then for `α = λ_min(-H(θ)) > 0` and any
decay rate `0 ≤ ρ` with `ρ * ‖P‖ < α`, `F_V(η, θ) < 0` holds strictly for every nonzero
`η ∈ X \ {0}` (and `F_V(η, θ) ≤ 0` on all of `X`). -/
theorem thetaLmi_subset_thetaPoint_undisturbed {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist) (heps : 0 ≤ obs.eps)
    (hL1 : 0 < obs.stateNet.numHidden) (hL2 : 0 < obs.distNet.numHidden)
    (hact1 : obs.stateNet.activation = Real.tanh) (hact2 : obs.distNet.activation = Real.tanh)
    {P : Matrix (Fin nIn ⊕ Fin nDist) (Fin nIn ⊕ Fin nDist) ℝ} (hP : P.IsHermitian)
    {lam : ObserverHiddenIdx obs → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (hlmi : (-observerLmiMatrix obs P lam).PosDef) :
    ∃ α > 0, ∀ {ρ : ℝ}, 0 ≤ ρ → ρ * ‖P‖ < α →
      ∀ (X : Set (EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist))),
        (∀ η ∈ X, lyapunovUpperBound (errorStateMatrix obs) P
          (observerNonlinearity obs) ρ obs.eps 0 η ≤ 0) ∧
        (∀ η ∈ X, η ≠ 0 → lyapunovUpperBound (errorStateMatrix obs) P
          (observerNonlinearity obs) ρ obs.eps 0 η < 0) := by
  obtain ⟨α, hα, hmargin⟩ :=
    observer_lmi_implies_quadratic_decrease obs hL1 hL2 hact1 hact2 hP hlam hlmi
  refine ⟨α, hα, fun {ρ} hρ hρP X ↦ ?_⟩
  have hbd : ∀ η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist),
      lyapunovUpperBound (errorStateMatrix obs) P (observerNonlinearity obs) ρ obs.eps 0 η ≤
        -(α - ρ * ‖P‖) * ‖η‖ ^ 2 := fun η ↦ by
    have h := lyapunovUpperBound_le_of_lmi_margin (errorStateMatrix obs) hP
      (observerNonlinearity obs) heps le_rfl hρ hmargin η
    linarith
  refine ⟨fun η _ ↦ ?_, fun η _ hη ↦ ?_⟩
  · have hpos : 0 ≤ (α - ρ * ‖P‖) * ‖η‖ ^ 2 := mul_nonneg (sub_nonneg.mpr hρP.le) (sq_nonneg _)
    linarith [hbd η]
  · have hpos : 0 < (α - ρ * ‖P‖) * ‖η‖ ^ 2 :=
      mul_pos (sub_pos.mpr hρP) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hη))
    linarith [hbd η]

/-- **Sharp Repaired Remark 3 Inclusion (Disturbed regime `M_w ≥ 0`)**: under
`(-observerLmiMatrix obs P lam).PosDef` with margin `α > 0`, for any `0 ≤ ρ` with `ρ * ‖P‖ < α`
and any disturbance bound `M_w ≥ 0`, setting the critical ball radius
`R_dist = (2 ε M_w ‖P‖) / (α - ρ ‖P‖)`, we have `F_V(η, θ) < 0` for every `η ∈ X` strictly
outside `closedBall 0 R_dist` (and `F_V(η, θ) ≤ 0` for all `η ∈ X` with `R_dist ≤ ‖η‖`). -/
theorem thetaLmi_subset_thetaPoint_outside_ball {nIn nU nOut nDist : ℕ}
    (obs : ObserverConfig nIn nU nOut nDist) (heps : 0 ≤ obs.eps)
    (hL1 : 0 < obs.stateNet.numHidden) (hL2 : 0 < obs.distNet.numHidden)
    (hact1 : obs.stateNet.activation = Real.tanh) (hact2 : obs.distNet.activation = Real.tanh)
    {P : Matrix (Fin nIn ⊕ Fin nDist) (Fin nIn ⊕ Fin nDist) ℝ} (hP : P.IsHermitian)
    {lam : ObserverHiddenIdx obs → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (hlmi : (-observerLmiMatrix obs P lam).PosDef) :
    ∃ α > 0, ∀ {ρ Mw : ℝ}, 0 ≤ ρ → ρ * ‖P‖ < α → 0 ≤ Mw →
      let R_dist := (2 * obs.eps * Mw * ‖P‖) / (α - ρ * ‖P‖)
      ∀ (X : Set (EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist))),
        (∀ η ∈ X, R_dist ≤ ‖η‖ → lyapunovUpperBound (errorStateMatrix obs) P
          (observerNonlinearity obs) ρ obs.eps Mw η ≤ 0) ∧
        (∀ η ∈ X, R_dist < ‖η‖ → lyapunovUpperBound (errorStateMatrix obs) P
          (observerNonlinearity obs) ρ obs.eps Mw η < 0) := by
  obtain ⟨α, hα, hmargin⟩ :=
    observer_lmi_implies_quadratic_decrease obs hL1 hL2 hact1 hact2 hP hlam hlmi
  refine ⟨α, hα, fun {ρ Mw} hρ hρP hMw X ↦ ?_⟩
  have hden : 0 < α - ρ * ‖P‖ := sub_pos.mpr hρP
  have hbd : ∀ η : EuclideanSpace ℝ (Fin nIn ⊕ Fin nDist),
      lyapunovUpperBound (errorStateMatrix obs) P (observerNonlinearity obs) ρ obs.eps Mw η ≤
        -(α - ρ * ‖P‖) * ‖η‖ ^ 2 + 2 * obs.eps * Mw * ‖P‖ * ‖η‖ :=
    lyapunovUpperBound_le_of_lmi_margin (errorStateMatrix obs) hP
      (observerNonlinearity obs) heps hMw hρ hmargin
  refine ⟨fun η _ hR ↦ ?_, fun η _ hR ↦ ?_⟩
  · have hmul : 2 * obs.eps * Mw * ‖P‖ ≤ (α - ρ * ‖P‖) * ‖η‖ := by
      have h := (div_le_iff₀' hden).mp hR
      linarith
    have hquad : -(α - ρ * ‖P‖) * ‖η‖ ^ 2 + 2 * obs.eps * Mw * ‖P‖ * ‖η‖ ≤ 0 := by
      have h1 : 2 * obs.eps * Mw * ‖P‖ * ‖η‖ ≤ ((α - ρ * ‖P‖) * ‖η‖) * ‖η‖ :=
        mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
      linarith
    exact (hbd η).trans hquad
  · have hη_pos : 0 < ‖η‖ := lt_of_le_of_lt (div_nonneg (by positivity) hden.le) hR
    have hmul : 2 * obs.eps * Mw * ‖P‖ < (α - ρ * ‖P‖) * ‖η‖ := by
      have h := (div_lt_iff₀' hden).mp hR
      linarith
    have hquad : -(α - ρ * ‖P‖) * ‖η‖ ^ 2 + 2 * obs.eps * Mw * ‖P‖ * ‖η‖ < 0 := by
      have h1 : 2 * obs.eps * Mw * ‖P‖ * ‖η‖ < ((α - ρ * ‖P‖) * ‖η‖) * ‖η‖ :=
        mul_lt_mul_of_pos_right hmul hη_pos
      linarith
    exact (hbd η).trans_lt hquad

end Remark3Analysis

end Papers.arxiv_2609_30819
