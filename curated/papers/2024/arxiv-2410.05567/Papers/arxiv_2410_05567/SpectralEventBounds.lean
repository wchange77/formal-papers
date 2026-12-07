module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifeng Zhang, Peng Ding, Wen Zhou, Haonan
   Wang, "With random regressors, least squares inference is robust to correlated errors with
   unknown correlation structure", arXiv:2410.05567, https://arxiv.org/abs/2410.05567v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05567.LinearRegression
public import Papers.arxiv_2410_05567.SubgaussianConcentration
public import Papers.arxiv_2410_05567.SubgaussianMatrix

import PaperLib.Analysis.Matrix.HermitianInverse

/-!
# Spectral Good-Event Algebraic and Probability Bounds for $Z$

Shared deterministic spectral bounds and high-probability complement estimates on the good
$Z$-event (`(Zᵀ Z)⁻¹` eigenvalue brackets together with `vᵀ Z Zᵀ v ≤ d + κ`) used by both
`Coverage.lean` (Theorem 2.1) and `Power.lean` (Lemma S.20 and Theorem 3.1).

## Main declarations

- `goodZ_approx_bounds`: deterministic control of `vᵀ (I - P_Z) v`, `(n * uᵀ (Zᵀ Z)⁻¹ u)^(-1/2)`,
  and `|T_j - uᵀ Zᵀ v|` on the good $Z$-event.
- `prob_goodZ_compl_le`: complement probability bound `4 exp(-c̃_1 α^2) + exp(-c̃_2 α^2)` via
  Lemmas S.9 and S.10.

## Source correspondence

From `ArxivVersionFinal.tex` (`arXiv:2410.05567v1`):
- Lines 2368--2468 (Proof of Theorem 2.1, Step 2 good-event estimates).
- Lines 2744--2863 (Proof of Lemma S.20).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2410_05567

local instance instNonUnitalCFCMatrixSEB {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  open scoped Matrix.Norms.L2Operator in
  infer_instance

section SpectralGoodEvents

/-- Purely algebraic helper: on `[0, 1/4]`, `(1 - δ)^(-2) ≤ 1 + 4 δ`. -/
private lemma inv_sq_one_sub_le {δ : ℝ} (h0 : 0 ≤ δ) (h14 : δ ≤ 1 / 4) :
    ((1 - δ) ^ 2)⁻¹ ≤ 1 + 4 * δ := by
  have hpos : 0 < (1 - δ) ^ 2 := by nlinarith
  rw [← one_div, div_le_iff₀ hpos]
  nlinarith [sq_nonneg δ]

/-- Purely algebraic helper: on `[0, 1/2]`, `(1 - r)^(-1/2) ≤ 1 + r`. -/
private lemma inv_sqrt_one_sub_le {r : ℝ} (h0 : 0 ≤ r) (h12 : r ≤ 1 / 2) :
    (Real.sqrt (1 - r))⁻¹ ≤ 1 + r := by
  have hpos : 0 < Real.sqrt (1 - r) := Real.sqrt_pos.mpr (by linarith)
  rw [← one_div, div_le_iff₀ hpos, mul_comm]
  have hsq : 1 ≤ (1 + r) ^ 2 * (1 - r) := by
    have hfac : (1 + r) ^ 2 * (1 - r) - 1 = r * (1 - r - r ^ 2) := by ring
    have hnonneg : 0 ≤ 1 - r - r ^ 2 := by nlinarith
    linarith [mul_nonneg h0 hnonneg]
  calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt ((1 + r) ^ 2 * (1 - r)) := Real.sqrt_le_sqrt hsq
    _ = (1 + r) * Real.sqrt (1 - r) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    _ = Real.sqrt (1 - r) * (1 + r) := mul_comm _ _

/-- Purely algebraic helper: `1 - x ≤ √(1 - x)` for `x ∈ [0, 1]`. -/
private lemma one_sub_le_sqrt_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x ≤ Real.sqrt (1 - x) := by
  have hsq : (1 - x) ^ 2 ≤ 1 - x := by nlinarith
  calc
    1 - x = Real.sqrt ((1 - x) ^ 2) := (Real.sqrt_sq (by linarith)).symm
    _ ≤ Real.sqrt (1 - x) := Real.sqrt_le_sqrt hsq

/-- Spectral lower/upper bounds on `uᵀ (Zᵀ Z)⁻¹ u` and `(n * uᵀ (Zᵀ Z)⁻¹ u)^(-1/2)`. -/
private lemma goodZ_nu_bounds {n d : ℕ} [NeZero d] (hd : d < n)
    {Z : Matrix (Fin n) (Fin d) ℝ} {SigmaX : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaX.PosDef)
    (_hZ : IsUnit (ProbabilityTheory.gramMatrix Z)) (j : Fin d) {C_tilde α : ℝ}
    (hC : 0 ≤ C_tilde) (hα : 0 ≤ α) (hL_pos : 0 < Real.sqrt n - C_tilde * Real.sqrt d - α)
    (hmin_eig : (Real.sqrt n + C_tilde * Real.sqrt d + α) ^ (-2 : ℝ) ≤
      (isHermitian_inv_gramMatrix Z).minEigenvalue)
    (hmax_eig : (isHermitian_inv_gramMatrix Z).maxEigenvalue ≤
      (Real.sqrt n - C_tilde * Real.sqrt d - α) ^ (-2 : ℝ)) :
    let L := Real.sqrt n - C_tilde * Real.sqrt d - α
    let U := Real.sqrt n + C_tilde * Real.sqrt d + α
    let u := unitCovariateDir SigmaX j
    let Ginv := (ProbabilityTheory.gramMatrix Z)⁻¹
    let δ_low := (C_tilde * Real.sqrt d + α) / Real.sqrt n
    0 < u ⬝ᵥ (Ginv *ᵥ u) ∧ L ≤ (Real.sqrt (u ⬝ᵥ (Ginv *ᵥ u)))⁻¹ ∧
      (Real.sqrt (u ⬝ᵥ (Ginv *ᵥ u)))⁻¹ ≤ U ∧
      1 - δ_low ≤ (Real.sqrt ((n : ℝ) * (u ⬝ᵥ (Ginv *ᵥ u))))⁻¹ ∧
      (Real.sqrt ((n : ℝ) * (u ⬝ᵥ (Ginv *ᵥ u))))⁻¹ ≤ 1 + δ_low := by
  dsimp only
  set L := Real.sqrt n - C_tilde * Real.sqrt d - α
  set U := Real.sqrt n + C_tilde * Real.sqrt d + α
  set u := unitCovariateDir SigmaX j
  set Ginv := (ProbabilityTheory.gramMatrix Z)⁻¹
  set δ_low := (C_tilde * Real.sqrt d + α) / Real.sqrt n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le d) hd)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hU_pos : 0 < U := by positivity
  have hGinv_herm : Ginv.IsHermitian := isHermitian_inv_gramMatrix Z
  have hu_dot : u ⬝ᵥ u = 1 := by
    have := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 u)
    rw [norm_unitCovariateDir hSigma j, one_pow] at this
    simpa [PiLp.toLp_apply, dotProduct, sq] using this.symm
  have huGu_lo : U ^ (-2 : ℝ) ≤ u ⬝ᵥ (Ginv *ᵥ u) := by
    refine hmin_eig.trans ?_
    simpa [hu_dot] using hGinv_herm.minEigenvalue_mul_dotProduct_le u
  have huGu_hi : u ⬝ᵥ (Ginv *ᵥ u) ≤ L ^ (-2 : ℝ) := by
    refine (hGinv_herm.dotProduct_le_maxEigenvalue_mul u).trans ?_
    simpa [hu_dot] using hmax_eig
  have huGu_pos : 0 < u ⬝ᵥ (Ginv *ᵥ u) := lt_of_lt_of_le (by positivity) huGu_lo
  have hsq_uGu_lo : U⁻¹ ≤ Real.sqrt (u ⬝ᵥ (Ginv *ᵥ u)) := by
    rw [Real.rpow_neg hU_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      at huGu_lo
    simpa [Real.sqrt_inv, Real.sqrt_sq hU_pos.le] using Real.sqrt_le_sqrt huGu_lo
  have hsq_uGu_hi : Real.sqrt (u ⬝ᵥ (Ginv *ᵥ u)) ≤ L⁻¹ := by
    rw [Real.rpow_neg hL_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      at huGu_hi
    simpa [Real.sqrt_inv, Real.sqrt_sq hL_pos.le] using Real.sqrt_le_sqrt huGu_hi
  have hinv_uGu_lo : L ≤ (Real.sqrt (u ⬝ᵥ (Ginv *ᵥ u)))⁻¹ := by
    simpa using (inv_le_inv₀ (inv_pos.mpr hL_pos) (Real.sqrt_pos.mpr huGu_pos)).2 hsq_uGu_hi
  have hinv_uGu_hi : (Real.sqrt (u ⬝ᵥ (Ginv *ᵥ u)))⁻¹ ≤ U := by
    simpa using (inv_le_inv₀ (Real.sqrt_pos.mpr huGu_pos) (inv_pos.mpr hU_pos)).2 hsq_uGu_lo
  have hnu_lo : 1 - δ_low ≤ (Real.sqrt ((n : ℝ) * (u ⬝ᵥ (Ginv *ᵥ u))))⁻¹ := by
    rw [Real.sqrt_mul hn_pos.le, mul_inv, show 1 - δ_low = (Real.sqrt n)⁻¹ * L by
      dsimp only [δ_low, L]; field_simp [hsn_pos.ne']; ring]
    exact mul_le_mul_of_nonneg_left hinv_uGu_lo (inv_nonneg.mpr hsn_pos.le)
  have hnu_hi : (Real.sqrt ((n : ℝ) * (u ⬝ᵥ (Ginv *ᵥ u))))⁻¹ ≤ 1 + δ_low := by
    rw [Real.sqrt_mul hn_pos.le, mul_inv, show 1 + δ_low = (Real.sqrt n)⁻¹ * U by
      dsimp only [δ_low, U]; field_simp [hsn_pos.ne']; ring]
    exact mul_le_mul_of_nonneg_left hinv_uGu_hi (inv_nonneg.mpr hsn_pos.le)
  exact ⟨huGu_pos, hinv_uGu_lo, hinv_uGu_hi, hnu_lo, hnu_hi⟩

/-- Residual projection bounds `1 - r ≤ vᵀ (I - P_Z) v ≤ 1`. -/
private lemma goodZ_res_bounds {n d : ℕ} [NeZero d] {Z : Matrix (Fin n) (Fin d) ℝ}
    (hZ : IsUnit (ProbabilityTheory.gramMatrix Z)) {ε : Fin n → ℝ} (hε : ε ≠ 0)
    {L κ : ℝ} (hL_pos : 0 < L)
    (hmax_eig : (isHermitian_inv_gramMatrix Z).maxEigenvalue ≤ L ^ (-2 : ℝ))
    (hvtZZtv : selfNormErrorVec ε ⬝ᵥ ((Z * Zᵀ) *ᵥ selfNormErrorVec ε) ≤ (d : ℝ) + κ) :
    let v := selfNormErrorVec ε
    let r := ((d : ℝ) + κ) / L ^ 2
    (Zᵀ *ᵥ v) ⬝ᵥ (Zᵀ *ᵥ v) = v ⬝ᵥ ((Z * Zᵀ) *ᵥ v) ∧
      1 - r ≤ v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v) ∧ v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v) ≤ 1 := by
  dsimp only
  set v := selfNormErrorVec ε
  set Ginv := (ProbabilityTheory.gramMatrix Z)⁻¹
  set r := ((d : ℝ) + κ) / L ^ 2
  have hG_posDef : (ProbabilityTheory.gramMatrix Z).PosDef :=
    (ProbabilityTheory.posDef_gramMatrix_iff_injective Z).mpr
      ((ProbabilityTheory.isUnit_det_gramMatrix_iff_injective Z).mp
        ((Matrix.isUnit_iff_isUnit_det _).mp hZ))
  have hGinv_herm : Ginv.IsHermitian := isHermitian_inv_gramMatrix Z
  have hv_dot : v ⬝ᵥ v = 1 := by
    have := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)
    rw [norm_selfNormErrorVec hε, one_pow] at this
    simpa [PiLp.toLp_apply, dotProduct, sq] using this.symm
  have hquad_proj : v ⬝ᵥ (colProjMatrix Z *ᵥ v) = (Zᵀ *ᵥ v) ⬝ᵥ (Ginv *ᵥ (Zᵀ *ᵥ v)) := by
    rw [colProjMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hquad_nn : 0 ≤ v ⬝ᵥ (colProjMatrix Z *ᵥ v) := by
    rw [hquad_proj]
    simpa only [star_trivial] using hG_posDef.inv.posSemidef.dotProduct_mulVec_nonneg _
  have hquad_ZZ : (Zᵀ *ᵥ v) ⬝ᵥ (Zᵀ *ᵥ v) = v ⬝ᵥ ((Z * Zᵀ) *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  have hquad_le_r : v ⬝ᵥ (colProjMatrix Z *ᵥ v) ≤ r := by
    rw [hquad_proj]
    calc
      (Zᵀ *ᵥ v) ⬝ᵥ (Ginv *ᵥ (Zᵀ *ᵥ v))
          ≤ hGinv_herm.maxEigenvalue * ((Zᵀ *ᵥ v) ⬝ᵥ (Zᵀ *ᵥ v)) :=
            hGinv_herm.dotProduct_le_maxEigenvalue_mul _
      _ ≤ L ^ (-2 : ℝ) * ((d : ℝ) + κ) :=
            mul_le_mul hmax_eig (hquad_ZZ ▸ hvtZZtv)
              (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (by positivity)
      _ = r := by
            dsimp only [r]
            rw [Real.rpow_neg hL_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, inv_mul_eq_div]
  have hres_eq : v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v) = 1 - v ⬝ᵥ (colProjMatrix Z *ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hv_dot]
  exact ⟨hquad_ZZ, by linarith, by linarith⟩

/-- Pure-scalar upper bound helper for `s * λ_max((Zᵀ Z)⁻¹)` avoiding matrix local unfolding. -/
private lemma scalar_max_eig_step {sn L U δ r s maxEig : ℝ} (hsn_pos : 0 < sn)
    (hL_pos : 0 < L) (hU_pos : 0 < U) (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ 1 / 4) (hr_nn : 0 ≤ r)
    (hL_eq : L = sn * (1 - δ)) (hU_eq : U = sn * (1 + δ))
    (hs_le : s ≤ (sn * U) * (1 + r)) (hmax_nn : 0 ≤ maxEig) (hmax_le : maxEig ≤ L ^ (-2 : ℝ)) :
    s * maxEig ≤ 1 + 6 * δ + 3 * r := by
  have h1m_pos : 0 < 1 - δ := by linarith
  have h1m_ne : 1 - δ ≠ 0 := h1m_pos.ne'
  have h1 : (sn * U) * L ^ (-2 : ℝ) = (1 + δ) * ((1 - δ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hL_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      hL_eq, hU_eq, mul_pow]
    have hsn_ne : sn ≠ 0 := hsn_pos.ne'
    field_simp [hsn_ne, h1m_ne]
  have halg (a b c : ℝ) : (a * b) * c = a * c * b := by ring
  calc
    s * maxEig
        ≤ ((sn * U) * (1 + r)) * L ^ (-2 : ℝ) :=
          mul_le_mul hs_le hmax_le hmax_nn (mul_nonneg (mul_nonneg hsn_pos.le hU_pos.le)
            (by linarith))
    _ = (1 + δ) * ((1 - δ) ^ 2)⁻¹ * (1 + r) := by rw [halg, h1]
    _ ≤ (1 + δ) * (1 + 4 * δ) * (1 + r) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (inv_sq_one_sub_le hδ_nn hδ_le) (by linarith))
            (by linarith)
    _ ≤ 1 + 6 * δ + 3 * r := by nlinarith [sq_nonneg δ, mul_nonneg hδ_nn hr_nn]

private lemma scalar_min_eig_step {sn L U δ dn s minEig : ℝ} (hsn_pos : 0 < sn)
    (hU_pos : 0 < U) (hδ_nn : 0 ≤ δ) (hdn_nn : 0 ≤ dn) (hdn_le : dn ≤ 1 / 4)
    (hL_eq : L = sn * (1 - δ)) (hU_eq : U = sn * (1 + δ))
    (hs_pos : 0 < s) (hs_ge : (sn * (1 - dn)) * L * 1 ≤ s) (hmin_le : U ^ (-2 : ℝ) ≤ minEig) :
    1 - (3 * δ + dn) ≤ s * minEig := by
  have h1p_ne : 1 + δ ≠ 0 := by linarith
  have h2 : (sn * L) * U ^ (-2 : ℝ) = (1 - δ) / (1 + δ) ^ 2 := by
    rw [Real.rpow_neg hU_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      hL_eq, hU_eq, mul_pow]
    have hsn_ne : sn ≠ 0 := hsn_pos.ne'
    field_simp [hsn_ne, h1p_ne]
  have h_quot : 1 - 3 * δ ≤ (1 - δ) / (1 + δ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg δ]
  have halg (a b c e : ℝ) : a * (b * c * e) = (b * a * c * 1) * e := by ring
  calc
    1 - (3 * δ + dn)
        ≤ (1 - dn) * (1 - 3 * δ) := by nlinarith [mul_nonneg hδ_nn hdn_nn]
    _ ≤ (1 - dn) * ((1 - δ) / (1 + δ) ^ 2) :=
          mul_le_mul_of_nonneg_left h_quot (by linarith)
    _ = ((sn * (1 - dn)) * L * 1) * U ^ (-2 : ℝ) := by
          rw [← h2]; exact halg (1 - dn) sn L (U ^ (-2 : ℝ))
    _ ≤ s * minEig :=
          mul_le_mul hs_ge hmin_le (Real.rpow_nonneg hU_pos.le _) hs_pos.le

/-- Eigenvalue bounds for `s • (Zᵀ Z)⁻¹` on the good spectral event. -/
private lemma goodZ_s_eig_bounds {n d : ℕ} [NeZero d] (hd : d < n)
    {Z : Matrix (Fin n) (Fin d) ℝ} {SigmaX : Matrix (Fin d) (Fin d) ℝ}
    (hZ : IsUnit (ProbabilityTheory.gramMatrix Z)) {ε : Fin n → ℝ} (j : Fin d)
    {C_tilde α κ : ℝ} (hC : 0 ≤ C_tilde) (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (hL_pos : 0 < Real.sqrt n - C_tilde * Real.sqrt d - α)
    (hδ_low : (C_tilde * Real.sqrt d + α) / Real.sqrt n ≤ 1 / 4)
    (hr : ((d : ℝ) + κ) / (Real.sqrt n - C_tilde * Real.sqrt d - α) ^ 2 ≤ 1 / 4)
    (hdn : (d : ℝ) / n ≤ 1 / 4)
    (hmin_eig : (Real.sqrt n + C_tilde * Real.sqrt d + α) ^ (-2 : ℝ) ≤
      (isHermitian_inv_gramMatrix Z).minEigenvalue)
    (hmax_eig : (isHermitian_inv_gramMatrix Z).maxEigenvalue ≤
      (Real.sqrt n - C_tilde * Real.sqrt d - α) ^ (-2 : ℝ))
    (huGu_lo : Real.sqrt n - C_tilde * Real.sqrt d - α ≤
      (Real.sqrt (unitCovariateDir SigmaX j ⬝ᵥ
        ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ unitCovariateDir SigmaX j)))⁻¹)
    (huGu_hi : (Real.sqrt (unitCovariateDir SigmaX j ⬝ᵥ
        ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ unitCovariateDir SigmaX j)))⁻¹ ≤
      Real.sqrt n + C_tilde * Real.sqrt d + α)
    (hres_lo : 1 - ((d : ℝ) + κ) / (Real.sqrt n - C_tilde * Real.sqrt d - α) ^ 2 ≤
      selfNormErrorVec ε ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ selfNormErrorVec ε))
    (hres_hi : selfNormErrorVec ε ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ selfNormErrorVec ε) ≤ 1) :
    let Ginv := (ProbabilityTheory.gramMatrix Z)⁻¹
    let u := unitCovariateDir SigmaX j
    let v := selfNormErrorVec ε
    let s := Real.sqrt ((n : ℝ) - d) / Real.sqrt (u ⬝ᵥ (Ginv *ᵥ u)) /
      Real.sqrt (v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v))
    let δ_low := (C_tilde * Real.sqrt d + α) / Real.sqrt n
    let r := ((d : ℝ) + κ) / (Real.sqrt n - C_tilde * Real.sqrt d - α) ^ 2
    0 < s ∧ s * (isHermitian_inv_gramMatrix Z).maxEigenvalue ≤ 1 + 6 * δ_low + 3 * r ∧
      1 - (3 * δ_low + (d : ℝ) / n) ≤ s * (isHermitian_inv_gramMatrix Z).minEigenvalue := by
  dsimp only
  set L := Real.sqrt n - C_tilde * Real.sqrt d - α
  set U := Real.sqrt n + C_tilde * Real.sqrt d + α
  set Ginv := (ProbabilityTheory.gramMatrix Z)⁻¹
  set u := unitCovariateDir SigmaX j
  set v := selfNormErrorVec ε
  set δ_low := (C_tilde * Real.sqrt d + α) / Real.sqrt n
  set r := ((d : ℝ) + κ) / L ^ 2
  set s := Real.sqrt ((n : ℝ) - d) / Real.sqrt (u ⬝ᵥ (Ginv *ᵥ u)) /
    Real.sqrt (v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le d) hd)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hU_pos : 0 < U := by positivity
  have hr_nn : 0 ≤ r := div_nonneg (by positivity) (sq_nonneg L)
  have hδ_nn : 0 ≤ δ_low := div_nonneg (by positivity) hsn_pos.le
  have hres_pos : 0 < v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v) := by linarith
  have hGinv_herm : Ginv.IsHermitian := isHermitian_inv_gramMatrix Z
  have hGinv_posDef : Ginv.PosDef :=
    ((ProbabilityTheory.posDef_gramMatrix_iff_injective Z).mpr
      ((ProbabilityTheory.isUnit_det_gramMatrix_iff_injective Z).mp
        ((Matrix.isUnit_iff_isUnit_det _).mp hZ))).inv
  have hmin_pos : 0 < hGinv_herm.minEigenvalue := hGinv_posDef.minEigenvalue_pos
  have hL_eq : L = Real.sqrt n * (1 - δ_low) := by
    dsimp only [L, δ_low]; field_simp [hsn_pos.ne']; ring
  have hU_eq : U = Real.sqrt n * (1 + δ_low) := by
    dsimp only [U, δ_low]; field_simp [hsn_pos.ne']; ring
  have hs_pos : 0 < s := by
    have hnd_pos : 0 < (n : ℝ) - d := by
      have : (d : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hd; linarith
    have hu_sq_pos : 0 < Real.sqrt (u ⬝ᵥ (Ginv *ᵥ u)) := by
      by_contra hle
      have h0 : Real.sqrt (u ⬝ᵥ (Ginv *ᵥ u)) = 0 :=
        le_antisymm (not_lt.1 hle) (Real.sqrt_nonneg _)
      rw [h0, inv_zero] at huGu_lo
      linarith
    exact div_pos (div_pos (Real.sqrt_pos.mpr hnd_pos) hu_sq_pos) (Real.sqrt_pos.mpr hres_pos)
  have hinv_res_lo : 1 ≤ (Real.sqrt (v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v)))⁻¹ :=
    one_le_inv_iff₀.mpr ⟨Real.sqrt_pos.mpr hres_pos, Real.sqrt_le_one.mpr hres_hi⟩
  have hinv_res_hi : (Real.sqrt (v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v)))⁻¹ ≤ 1 + r :=
    (inv_le_inv₀ (Real.sqrt_pos.mpr hres_pos) (Real.sqrt_pos.mpr (by linarith))).2
      (Real.sqrt_le_sqrt hres_lo) |>.trans (inv_sqrt_one_sub_le hr_nn (by linarith))
  have hs_eq : s = Real.sqrt ((n : ℝ) - d) * (Real.sqrt (u ⬝ᵥ (Ginv *ᵥ u)))⁻¹ *
      (Real.sqrt (v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v)))⁻¹ := by
    dsimp only [s]; ring
  have hnd_le : Real.sqrt ((n : ℝ) - d) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  have h_s_le : s ≤ (Real.sqrt n * U) * (1 + r) := by
    rw [hs_eq]
    exact mul_le_mul
      (mul_le_mul hnd_le huGu_hi (inv_nonneg.mpr (Real.sqrt_nonneg _)) hsn_pos.le)
      hinv_res_hi (inv_nonneg.mpr (Real.sqrt_nonneg _)) (mul_nonneg hsn_pos.le hU_pos.le)
  have hs_max : s * hGinv_herm.maxEigenvalue ≤ 1 + 6 * δ_low + 3 * r :=
    scalar_max_eig_step hsn_pos hL_pos hU_pos hδ_nn hδ_low hr_nn hL_eq hU_eq h_s_le
      (lt_of_lt_of_le hmin_pos hGinv_herm.minEigenvalue_le_maxEigenvalue).le hmax_eig
  have hnd_eq : Real.sqrt ((n : ℝ) - d) = Real.sqrt n * Real.sqrt (1 - (d : ℝ) / n) := by
    rw [← Real.sqrt_mul hn_pos.le, mul_sub, mul_one, mul_div_cancel₀ _ hn_pos.ne']
  have hnd_lo : Real.sqrt n * (1 - (d : ℝ) / n) ≤ Real.sqrt ((n : ℝ) - d) := by
    rw [hnd_eq]
    exact mul_le_mul_of_nonneg_left (one_sub_le_sqrt_one_sub (by positivity) (by linarith))
      hsn_pos.le
  have h_s_ge : (Real.sqrt n * (1 - (d : ℝ) / n)) * L * 1 ≤ s := by
    rw [hs_eq]
    exact mul_le_mul (mul_le_mul hnd_lo huGu_lo hL_pos.le (Real.sqrt_nonneg _))
      hinv_res_lo zero_le_one
      (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have hs_min : 1 - (3 * δ_low + (d : ℝ) / n) ≤ s * hGinv_herm.minEigenvalue :=
    scalar_min_eig_step hsn_pos hU_pos hδ_nn (by positivity) hdn hL_eq hU_eq hs_pos
      h_s_ge hmin_eig
  exact ⟨hs_pos, hs_max, hs_min⟩

/-- Shared good-event algebraic bounds for `(S.22)` (`|T_j - uᵀ Zᵀ v|`) and `(S.23)`
(`|β_j / L_j - h / √δ|`): given spectral control on `(Zᵀ Z)⁻¹` and `vᵀ Z Zᵀ v ≤ d + κ`,
we obtain residual positivity `1 - r ≤ vᵀ (I - P_Z) v` together with explicit deterministic
error bounds. -/
lemma goodZ_approx_bounds {n d : ℕ} [NeZero d] (hd : d < n)
    {Z : Matrix (Fin n) (Fin d) ℝ} {SigmaX : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaX.PosDef)
    (hZ : IsUnit (ProbabilityTheory.gramMatrix Z)) {ε : Fin n → ℝ} (hε : ε ≠ 0) (j : Fin d)
    {C_tilde α κ : ℝ} (hC : 0 ≤ C_tilde) (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (hL_pos : 0 < Real.sqrt n - C_tilde * Real.sqrt d - α)
    (hδ_low : (C_tilde * Real.sqrt d + α) / Real.sqrt n ≤ 1 / 4)
    (hr : ((d : ℝ) + κ) / (Real.sqrt n - C_tilde * Real.sqrt d - α) ^ 2 ≤ 1 / 4)
    (hdn : (d : ℝ) / n ≤ 1 / 4)
    (hmin_eig : (Real.sqrt n + C_tilde * Real.sqrt d + α) ^ (-2 : ℝ) ≤
      (isHermitian_inv_gramMatrix Z).minEigenvalue)
    (hmax_eig : (isHermitian_inv_gramMatrix Z).maxEigenvalue ≤
      (Real.sqrt n - C_tilde * Real.sqrt d - α) ^ (-2 : ℝ))
    (hvtZZtv : selfNormErrorVec ε ⬝ᵥ ((Z * Zᵀ) *ᵥ selfNormErrorVec ε) ≤ (d : ℝ) + κ) :
    let u := unitCovariateDir SigmaX j
    let v := selfNormErrorVec ε
    let δ_low := (C_tilde * Real.sqrt d + α) / Real.sqrt n
    let r := ((d : ℝ) + κ) / (Real.sqrt n - C_tilde * Real.sqrt d - α) ^ 2
    1 - r ≤ v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v) ∧
      v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v) ≤ 1 ∧
      1 - δ_low ≤ (Real.sqrt ((n : ℝ) * (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u))))⁻¹ ∧
      (Real.sqrt ((n : ℝ) * (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u))))⁻¹ ≤ 1 + δ_low ∧
      (|u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ (Zᵀ *ᵥ v)) *
          (Real.sqrt ((n : ℝ) - d) /
            Real.sqrt (u ⬝ᵥ ((ProbabilityTheory.gramMatrix Z)⁻¹ *ᵥ u))) /
          Real.sqrt (v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v)) - u ⬝ᵥ (Zᵀ *ᵥ v)| ≤
        (6 * δ_low + 3 * r + (d : ℝ) / n) * Real.sqrt ((d : ℝ) + κ)) := by
  dsimp only
  obtain ⟨_, huGu_lo, huGu_hi, hnu_lo, hnu_hi⟩ :=
    goodZ_nu_bounds hd hSigma hZ j hC hα hL_pos hmin_eig hmax_eig
  obtain ⟨hquad_ZZ, hres_lo, hres_hi⟩ := goodZ_res_bounds hZ hε hL_pos hmax_eig hvtZZtv
  obtain ⟨hs_pos, hs_max, hs_min⟩ := goodZ_s_eig_bounds hd hZ j hC hα hκ hL_pos hδ_low hr hdn
    hmin_eig hmax_eig huGu_lo huGu_hi hres_lo hres_hi
  refine ⟨hres_lo, hres_hi, hnu_lo, hnu_hi, ?_⟩
  set u := unitCovariateDir SigmaX j
  set v := selfNormErrorVec ε
  set Ginv := (ProbabilityTheory.gramMatrix Z)⁻¹
  set δ_low := (C_tilde * Real.sqrt d + α) / Real.sqrt n
  set r := ((d : ℝ) + κ) / (Real.sqrt n - C_tilde * Real.sqrt d - α) ^ 2
  set s := Real.sqrt ((n : ℝ) - d) / Real.sqrt (u ⬝ᵥ (Ginv *ᵥ u)) /
    Real.sqrt (v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v))
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr
    (lt_of_le_of_lt (Nat.zero_le d) hd))
  have hGinv_herm : Ginv.IsHermitian := isHermitian_inv_gramMatrix Z
  let B : Matrix (Fin d) (Fin d) ℝ := s • Ginv - 1
  have hB_herm : B.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, show Ginvᵀ = Ginv from
        (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans hGinv_herm.eq]
  set M := 6 * δ_low + 3 * r + (d : ℝ) / n
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ δ_low := div_nonneg (by positivity) hsn_pos.le
    have : 0 ≤ r := div_nonneg (by positivity) (sq_nonneg _)
    positivity
  have hB_max : hB_herm.maxEigenvalue ≤ M := by
    refine maxEigenvalue_le_of_forall_dotProduct hB_herm fun x ↦ ?_
    have hxd : x ⬝ᵥ (B *ᵥ x) = s * (x ⬝ᵥ (Ginv *ᵥ x)) - (x ⬝ᵥ x) := by
      simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
    have hdot_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hle : s * (x ⬝ᵥ (Ginv *ᵥ x)) ≤ (s * hGinv_herm.maxEigenvalue) * (x ⬝ᵥ x) := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (hGinv_herm.dotProduct_le_maxEigenvalue_mul x) hs_pos.le
    have h1 : (s * hGinv_herm.maxEigenvalue) * (x ⬝ᵥ x) ≤ (1 + M) * (x ⬝ᵥ x) := by
      refine mul_le_mul_of_nonneg_right (hs_max.trans ?_) hdot_nn
      dsimp only [M]
      linarith [show (0 : ℝ) ≤ (d : ℝ) / n by positivity]
    linarith
  have hB_min : -M ≤ hB_herm.minEigenvalue := by
    refine minEigenvalue_ge_of_forall_dotProduct hB_herm fun x ↦ ?_
    have hxd : x ⬝ᵥ (B *ᵥ x) = s * (x ⬝ᵥ (Ginv *ᵥ x)) - (x ⬝ᵥ x) := by
      simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
    have hdot_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hge : (s * hGinv_herm.minEigenvalue) * (x ⬝ᵥ x) ≤ s * (x ⬝ᵥ (Ginv *ᵥ x)) := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (hGinv_herm.minEigenvalue_mul_dotProduct_le x) hs_pos.le
    have h1 : (1 - M) * (x ⬝ᵥ x) ≤ (s * hGinv_herm.minEigenvalue) * (x ⬝ᵥ x) := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hs_min) hdot_nn
      dsimp only [M]
      linarith [show (0 : ℝ) ≤ δ_low by positivity, show (0 : ℝ) ≤ r by positivity]
    linarith
  have hB_spec : Matrix.spectralNorm B ≤ M := by
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.spectralNorm_eq_l2OpNorm, hB_herm.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
    refine max_le (abs_le.2 ⟨hB_min, (hB_herm.minEigenvalue_le_maxEigenvalue.trans hB_max).trans
      (by linarith)⟩) (abs_le.2 ⟨by linarith [hB_herm.minEigenvalue_le_maxEigenvalue], hB_max⟩)
  have hdiff_eq : u ⬝ᵥ (Ginv *ᵥ (Zᵀ *ᵥ v)) *
        (Real.sqrt ((n : ℝ) - d) / Real.sqrt (u ⬝ᵥ (Ginv *ᵥ u))) /
        Real.sqrt (v ⬝ᵥ ((1 - colProjMatrix Z) *ᵥ v)) - u ⬝ᵥ (Zᵀ *ᵥ v) =
      u ⬝ᵥ (B *ᵥ (Zᵀ *ᵥ v)) := by
    simp only [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, s]
    ring
  rw [hdiff_eq]
  have h_in : u ⬝ᵥ (B *ᵥ (Zᵀ *ᵥ v)) =
      ⟪WithLp.toLp 2 u, B.toEuclideanLin (WithLp.toLp 2 (Zᵀ *ᵥ v))⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hZtv_norm : ‖WithLp.toLp 2 (Zᵀ *ᵥ v)‖ ≤ Real.sqrt ((d : ℝ) + κ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    have hdot : (∑ i : Fin d, ((WithLp.toLp 2 (Zᵀ *ᵥ v)) i) ^ 2) = (Zᵀ *ᵥ v) ⬝ᵥ (Zᵀ *ᵥ v) := by
      simp [dotProduct, sq]
    rw [hdot, hquad_ZZ]
    exact hvtZZtv
  rw [h_in]
  calc
    |⟪WithLp.toLp 2 u, B.toEuclideanLin (WithLp.toLp 2 (Zᵀ *ᵥ v))⟫_ℝ|
        ≤ ‖WithLp.toLp 2 u‖ * ‖B.toEuclideanLin (WithLp.toLp 2 (Zᵀ *ᵥ v))‖ :=
          abs_real_inner_le_norm _ _
    _ = ‖B.toEuclideanLin (WithLp.toLp 2 (Zᵀ *ᵥ v))‖ := by
          rw [norm_unitCovariateDir hSigma j, one_mul]
    _ ≤ Matrix.spectralNorm B * ‖WithLp.toLp 2 (Zᵀ *ᵥ v)‖ :=
          Matrix.norm_toEuclideanLin_le_spectralNorm B _
    _ ≤ M * Real.sqrt ((d : ℝ) + κ) :=
          mul_le_mul hB_spec hZtv_norm (norm_nonneg _) hM_nn

/-- Complement probability bound for the good `Z`-event at level `α ≥ 0` with
`κ := α * max (√d) α`:
`P(¬ goodZ α) ≤ 4 exp(-c̃_1 α^2) + exp(-c̃_2 α^2)`. -/
theorem prob_goodZ_compl_le {n d : ℕ} [NeZero d] (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Matrix (Fin n) (Fin d) ℝ} {K_z : ℝ}
    (hKz : 0 < K_z) (hZ_meas : Measurable Z)
    (hZ_indep : iIndepFun (fun p : Fin n × Fin d ↦ fun ω ↦ Z ω p.1 p.2) P)
    (hZ_mean : ∀ i j, ∫ ω, Z ω i j ∂P = 0)
    (hZ_var : ∀ i j, Var[fun ω ↦ Z ω i j; P] = 1)
    (hZ_psi2 : ∀ i j, eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ Z ω i j) P ≤ ENNReal.ofReal K_z)
    (hZ_nonsing : P {ω | ¬ IsUnit (ProbabilityTheory.gramMatrix (Z ω))} = 0)
    {v₀ : Fin n → ℝ} (hv₀ : ‖WithLp.toLp 2 v₀‖ = 1) {α : ℝ} (hα0 : 0 ≤ α)
    (hα_lt : α < Real.sqrt n - matSingValConst K_z * Real.sqrt d) :
    let L := Real.sqrt n - matSingValConst K_z * Real.sqrt d - α
    let U := Real.sqrt n + matSingValConst K_z * Real.sqrt d + α
    let κ := α * max (Real.sqrt d) α
    P.real {ω | ¬ (IsUnit (ProbabilityTheory.gramMatrix (Z ω)) ∧
        U ^ (-2 : ℝ) ≤ (isHermitian_inv_gramMatrix (Z ω)).minEigenvalue ∧
        (isHermitian_inv_gramMatrix (Z ω)).maxEigenvalue ≤ L ^ (-2 : ℝ) ∧
        v₀ ⬝ᵥ ((Z ω * (Z ω)ᵀ) *ᵥ v₀) ≤ (d : ℝ) + κ)} ≤
      4 * Real.exp (-matSingValExpConst K_z * α ^ 2) +
        Real.exp (-vtZZtvExpConst K_z * α ^ 2) := by
  dsimp only
  set L := Real.sqrt n - matSingValConst K_z * Real.sqrt d - α
  set U := Real.sqrt n + matSingValConst K_z * Real.sqrt d + α
  set κ := α * max (Real.sqrt d) α
  have hκ0 : 0 ≤ κ := mul_nonneg hα0 (le_max_of_le_right hα0)
  have hmin_κ : min (κ ^ 2 / (d : ℝ)) κ = α ^ 2 := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    dsimp only [κ]
    rcases le_or_gt α (Real.sqrt d) with hle | hgt
    · rw [max_eq_left hle]
      have h1 : (α * Real.sqrt d) ^ 2 / (d : ℝ) = α ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']
      rw [h1]
      exact min_eq_left (by nlinarith [mul_nonneg hα0 (Real.sqrt_nonneg d)])
    · rw [max_eq_right hgt.le, show α * α = α ^ 2 by ring]
      have hsq : (d : ℝ) ≤ α ^ 2 := by
        simpa [Real.sq_sqrt hd_pos.le] using pow_le_pow_left₀ (Real.sqrt_nonneg d) hgt.le 2
      have hge : α ^ 2 ≤ (α ^ 2) ^ 2 / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        nlinarith [sq_nonneg α]
      exact min_eq_right hge
  have hsub :
      {ω | ¬ (IsUnit (ProbabilityTheory.gramMatrix (Z ω)) ∧
        U ^ (-2 : ℝ) ≤ (isHermitian_inv_gramMatrix (Z ω)).minEigenvalue ∧
        (isHermitian_inv_gramMatrix (Z ω)).maxEigenvalue ≤ L ^ (-2 : ℝ) ∧
        v₀ ⬝ᵥ ((Z ω * (Z ω)ᵀ) *ᵥ v₀) ≤ (d : ℝ) + κ)} ⊆
      ({ω | ¬ IsUnit (ProbabilityTheory.gramMatrix (Z ω))} ∪
        {ω | (isHermitian_inv_gramMatrix (Z ω)).minEigenvalue < U ^ (-2 : ℝ)}) ∪
      ({ω | L ^ (-2 : ℝ) < (isHermitian_inv_gramMatrix (Z ω)).maxEigenvalue} ∪
        {ω | (d : ℝ) + κ < v₀ ⬝ᵥ ((Z ω * (Z ω)ᵀ) *ᵥ v₀)}) := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_and, not_le] at hω ⊢
    by_cases h1 : IsUnit (ProbabilityTheory.gramMatrix (Z ω))
    · by_cases h2 : U ^ (-2 : ℝ) ≤ (isHermitian_inv_gramMatrix (Z ω)).minEigenvalue
      · by_cases h3 : (isHermitian_inv_gramMatrix (Z ω)).maxEigenvalue ≤ L ^ (-2 : ℝ)
        · exact Or.inr (Or.inr (hω h1 h2 h3))
        · exact Or.inr (Or.inl (not_le.1 h3))
      · exact Or.inl (Or.inr (not_le.1 h2))
    · exact Or.inl (Or.inl h1)
  have hm0 : P.real {ω | ¬ IsUnit (ProbabilityTheory.gramMatrix (Z ω))} = 0 := by
    rw [Measure.real, hZ_nonsing]; simp
  have hm1 := prob_minEigenvalue_inv_gramMatrix_lt hn hKz hZ_meas hZ_indep hZ_mean hZ_var
    hZ_psi2 hZ_nonsing hα0
  have hm2 := prob_maxEigenvalue_inv_gramMatrix_gt hn hKz hZ_meas hZ_indep hZ_mean hZ_var
    hZ_psi2 hZ_nonsing hα0 hα_lt
  have hm3 := prob_quadForm_Z_mul_transpose_gt (NeZero.pos d) hKz hZ_meas hZ_indep hZ_mean
    hZ_var hZ_psi2 aemeasurable_const (ae_of_all _ fun _ ↦ hv₀) (indepFun_const_right Z v₀) hκ0
  rw [hmin_κ] at hm3
  have hm_u1 := measureReal_union_le
    {ω | ¬ IsUnit (ProbabilityTheory.gramMatrix (Z ω))}
    {ω | (isHermitian_inv_gramMatrix (Z ω)).minEigenvalue < U ^ (-2 : ℝ)} (μ := P)
  have hm_u2 := measureReal_union_le
    {ω | L ^ (-2 : ℝ) < (isHermitian_inv_gramMatrix (Z ω)).maxEigenvalue}
    {ω | (d : ℝ) + κ < v₀ ⬝ᵥ ((Z ω * (Z ω)ᵀ) *ᵥ v₀)} (μ := P)
  have hm_u := measureReal_union_le
    ({ω | ¬ IsUnit (ProbabilityTheory.gramMatrix (Z ω))} ∪
      {ω | (isHermitian_inv_gramMatrix (Z ω)).minEigenvalue < U ^ (-2 : ℝ)})
    ({ω | L ^ (-2 : ℝ) < (isHermitian_inv_gramMatrix (Z ω)).maxEigenvalue} ∪
      {ω | (d : ℝ) + κ < v₀ ⬝ᵥ ((Z ω * (Z ω)ᵀ) *ᵥ v₀)}) (μ := P)
  linarith [measureReal_mono hsub (measure_ne_top P _)]

end SpectralGoodEvents

end Papers.arxiv_2410_05567
