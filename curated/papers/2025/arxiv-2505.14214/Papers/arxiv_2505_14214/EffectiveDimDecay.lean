module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Nicole Mücke, Dimitri
   Meunier, Arthur Gretton, "Regularized least squares learning with heavy-tailed noise is
   minimax optimal", arXiv:2505.14214 (v1), https://arxiv.org/abs/2505.14214. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14214.Defs

import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Effective Dimension Decay Under Eigenvalue Decay

This module formalizes the exact singular-value series representation and polynomial
eigenvalue-decay upper bound for the kernel effective dimension `N(α)` from `arXiv:2505.14214v1`.

## Main declarations

- `evdEffDimConst`, `evdEffDimConst_def`, `evdEffDimConst_pos`: explicit positive constant
  `D ^ p / (1 - p)` in the polynomial effective-dimension bound.
- `effectiveDim_eq_tsum_singularValue`, `effectiveDim_le_of_eigenvalueDecay`,
  `exists_effectiveDim_le_of_eigenvalueDecay`: exact singular-value series formula and polynomial
  decay upper bound for the effective dimension `N(α)`.

## Source correspondence (`arXiv:2505.14214v1`)

- `\label{lem:evd_new}` (`appendix.tex:719–734`): `evdEffDimConst`, `evdEffDimConst_pos`,
  `effectiveDim_eq_tsum_singularValue`, `effectiveDim_le_of_eigenvalueDecay`,
  `exists_effectiveDim_le_of_eigenvalueDecay`.

All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_14214

open TopologicalSpace MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology BigOperators

/-! ### Effective Dimension Series and Eigenvalue-Decay Bound -/

section EffectiveDimDecay

/-- Explicit positive constant `D ^ p / (1 - p)` in the polynomial effective-dimension bound
`N(α) ≤ evdEffDimConst D p * α ^ (-p)` under `μ_i ≤ D * (i + 1) ^ (-1 / p)`. -/
noncomputable def evdEffDimConst (D p : ℝ) : ℝ := D ^ p / (1 - p)

/-- Definitional formula for `evdEffDimConst`. -/
theorem evdEffDimConst_def (D p : ℝ) : evdEffDimConst D p = D ^ p / (1 - p) := by rfl

/-- Positivity of `evdEffDimConst D p` for `D > 0` and `p ∈ (0, 1)`. -/
theorem evdEffDimConst_pos {D p : ℝ} (hD : 0 < D) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < evdEffDimConst D p := by
  rw [evdEffDimConst_def]
  exact div_pos (Real.rpow_pos_of_pos hD p) (sub_pos.mpr hp.2)

private theorem div_add_mono_nonneg {α x y : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / (x + α) ≤ y / (y + α) := by
  have hxα : 0 < x + α := by linarith
  have hyα : 0 < y + α := by linarith
  rw [div_le_div_iff₀ hxα hyα]
  nlinarith

private theorem inclusionOp_comp_regInv_eq {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]
    {π : Measure X} [IsFiniteMeasure π] {κ : ℝ} (hK : KernelAssumption H π κ) {α : ℝ}
    (hα : 0 < α) :
    inclusionOp H π hK ∘L ((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) =
      ((integralOp H π hK + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) ^ (-1 : ℝ)) ∘L
        inclusionOp H π hK := by
  let I := inclusionOp H π hK
  let C := covOp H π hK
  let T := integralOp H π hK
  let A := C + α • ContinuousLinearMap.id ℝ H
  let B := T + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)
  have hinter : I ∘L A = B ∘L I := by
    ext f
    simp [I, A, B, C, T, covOp_def, integralOp_def]
  calc
    I ∘L (A ^ (-1 : ℝ))
        = (ContinuousLinearMap.id ℝ (Lp ℝ 2 π) ∘L I) ∘L (A ^ (-1 : ℝ)) := by
          rw [ContinuousLinearMap.id_comp]
    _ = (((B ^ (-1 : ℝ)) ∘L B) ∘L I) ∘L (A ^ (-1 : ℝ)) := by
          rw [rpow_neg_one_comp_add_smul_id (integralOp_nonneg hK) hα]
    _ = (B ^ (-1 : ℝ)) ∘L ((B ∘L I) ∘L (A ^ (-1 : ℝ))) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = (B ^ (-1 : ℝ)) ∘L ((I ∘L A) ∘L (A ^ (-1 : ℝ))) := by rw [← hinter]
    _ = (B ^ (-1 : ℝ)) ∘L (I ∘L (A ∘L (A ^ (-1 : ℝ)))) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = (B ^ (-1 : ℝ)) ∘L I := by
          rw [comp_rpow_neg_one_add_smul_id (covOp_nonneg hK) hα, ContinuousLinearMap.comp_id]

/-- Exact singular-value series formula for the effective dimension: for `α > 0`,
`effectiveDim H π hK α = ∑' i : ℕ, μ_i / (μ_i + α)`, where `μ_i` is the `i`-th singular value
of `integralOp H π hK`. -/
theorem effectiveDim_eq_tsum_singularValue {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]
    {π : Measure X} [IsFiniteMeasure π] {κ : ℝ} (hK : KernelAssumption H π κ) {α : ℝ}
    (hα : 0 < α) :
    effectiveDim H π hK α =
      ∑' i : ℕ, ((integralOp H π hK).singularValue i : ℝ) /
        (((integralOp H π hK).singularValue i : ℝ) + α) := by
  let I := inclusionOp H π hK
  let C := covOp H π hK
  let T := integralOp H π hK
  let A := C + α • ContinuousLinearMap.id ℝ H
  let B := T + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)
  have htr_eq : effectiveDim H π hK α = ((B ^ (-1 : ℝ)) ∘L T).operatorTrace := by
    rw [effectiveDim_def, show covOp H π hK ∘L (A ^ (-1 : ℝ)) = (I† ∘L I) ∘L (A ^ (-1 : ℝ)) by
      rw [covOp_def hK], ContinuousLinearMap.comp_assoc,
      (isHilbertSchmidt_inclusionOp_adjoint hK).operatorTrace_comp_comm
        ((isHilbertSchmidt_inclusionOp hK).comp_right (A ^ (-1 : ℝ))),
      inclusionOp_comp_regInv_eq hK hα, ContinuousLinearMap.comp_assoc]
    rw [← integralOp_def hK]
  have hT_tc := integralOp_mem_traceClass hK
  have hT_nuc : T.nuclearENorm < ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] using hT_tc
  have hT_comp : IsCompactOperator T :=
    ContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top hT_nuc.ne
  have hT_symm : (T : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_integralOp hK)
  obtain ⟨s, b, μ, hb_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hT_comp hT_symm
  have hTb (i : s) : T (b i) = μ i • b i := by
    have h1 := (hev i).apply_eq_smul
    rw [hb_coe]; exact h1
  have hμ_nn (i : s) : 0 ≤ μ i := by
    have hpos :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (integralOp_nonneg hK)).inner_nonneg_left
        (b i)
    rw [hTb i, inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at hpos
    simpa using hpos
  have hnorm_Tb (i : s) : ‖T (b i)‖ = μ i := by
    rw [hTb i, norm_smul, Real.norm_of_nonneg (hμ_nn i), b.orthonormal.1 i, mul_one]
  have hpair : Pairwise fun i j : s ↦ ⟪T (b i), T (b j)⟫_ℝ = 0 := by
    intro i j hij
    rw [hTb i, hTb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij]
    simp
  have hsing (n : ℕ) : (T.singularValue n : ℝ) = TauCeti.decreasingRearrangement μ n := by
    rw [b.singularValue_eq_decreasingRearrangement hpair n]
    exact congrArg (fun f ↦ TauCeti.decreasingRearrangement f n) (funext hnorm_Tb)
  have hμ_null : Tendsto μ cofinite (𝓝 0) :=
    (b.orthonormal.tendsto_norm_apply_cofinite hT_comp).congr hnorm_Tb
  have hBinv_b (i : s) : (B ^ (-1 : ℝ)) (b i) = (μ i + α)⁻¹ • b i := by
    have hBb : B (b i) = (μ i + α) • b i := by
      simp [B, hTb i, add_smul]
    have hid : ((B ^ (-1 : ℝ)) ∘L B) (b i) = b i := by
      rw [rpow_neg_one_comp_add_smul_id (integralOp_nonneg hK) hα, ContinuousLinearMap.id_apply]
    rw [ContinuousLinearMap.comp_apply, hBb, map_smul] at hid
    have hpos : μ i + α ≠ 0 := by linarith [hμ_nn i]
    have h2 := congrArg ((μ i + α)⁻¹ • ·) hid
    simpa [smul_smul, inv_mul_cancel₀ hpos] using h2
  have hBT_tc : (B ^ (-1 : ℝ)) ∘L T ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge (Lp ℝ 2 π)
        (Lp ℝ 2 π)).finiteSubmodule :=
    ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hT_nuc _
  have hdiag (i : s) : ⟪b i, ((B ^ (-1 : ℝ)) ∘L T) (b i)⟫_ℝ = μ i / (μ i + α) := by
    rw [ContinuousLinearMap.comp_apply, hTb i, map_smul, hBinv_b i, smul_smul, inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    simp [div_eq_mul_inv]
  have htr_sum : ((B ^ (-1 : ℝ)) ∘L T).operatorTrace = ∑' i : s, μ i / (μ i + α) := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hBT_tc b]
    exact tsum_congr hdiag
  have hsum_s : Summable (fun i : s ↦ μ i / (μ i + α)) := by
    have h := ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hBT_tc b
    refine h.congr fun i ↦ ?_
    rw [hdiag i, Real.norm_of_nonneg (div_nonneg (hμ_nn i) (by linarith [hμ_nn i]))]
  let Φ : ℝ≥0∞ → ℝ≥0∞ := fun x ↦
    if x = ∞ then 1 else ENNReal.ofReal (x.toReal / (x.toReal + α))
  have hΦ_eval {r : ℝ} (hr : 0 ≤ r) : Φ (ENNReal.ofReal r) = ENNReal.ofReal (r / (r + α)) := by
    simp [Φ, ENNReal.toReal_ofReal hr]
  have hΦ_zero : Φ 0 = 0 := by simp [Φ]
  have hΦ_mono : Monotone Φ := by
    intro x y hxy
    by_cases hy : y = ∞
    · subst hy
      by_cases hx : x = ∞
      · simp [Φ, hx]
      · simp only [Φ, hx, ↓reduceIte]
        have hx0 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((div_le_one (by linarith)).mpr (by linarith))
    · have hx : x ≠ ∞ := ne_top_of_le_ne_top hy hxy
      simp only [Φ, hx, hy, ↓reduceIte]
      exact ENNReal.ofReal_le_ofReal
        (div_add_mono_nonneg hα ENNReal.toReal_nonneg (ENNReal.toReal_mono hy hxy))
  have heq_enn := TauCeti.tsum_comp_ofReal_decreasingRearrangement hμ_nn hμ_null hΦ_mono hΦ_zero
  have hnn_sing (n : ℕ) : 0 ≤ (T.singularValue n : ℝ) := NNReal.coe_nonneg _
  have hrearr_nn (n : ℕ) : 0 ≤ TauCeti.decreasingRearrangement μ n := by
    rw [← hsing n]; exact hnn_sing n
  simp_rw [hΦ_eval (hrearr_nn _), hΦ_eval (hμ_nn _), ← hsing] at heq_enn
  have hsum_nat : Summable (fun n : ℕ ↦
      (T.singularValue n : ℝ) / ((T.singularValue n : ℝ) + α)) := by
    have hne_top : (∑' n : ℕ,
        ENNReal.ofReal ((T.singularValue n : ℝ) / ((T.singularValue n : ℝ) + α))) ≠ ∞ := by
      rw [heq_enn]
      exact hsum_s.tsum_ofReal_ne_top
    exact (ENNReal.summable_toReal hne_top).congr fun n ↦
      ENNReal.toReal_ofReal (div_nonneg (hnn_sing n) (by linarith [hnn_sing n]))
  have hs_nn : ∀ i : s, 0 ≤ μ i / (μ i + α) :=
    fun i ↦ div_nonneg (hμ_nn i) (by linarith [hμ_nn i])
  have hn_nn : ∀ n : ℕ, 0 ≤ (T.singularValue n : ℝ) / ((T.singularValue n : ℝ) + α) :=
    fun n ↦ div_nonneg (hnn_sing n) (by linarith [hnn_sing n])
  rw [htr_eq, htr_sum]
  refine (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hs_nn) (tsum_nonneg hn_nn)).mp ?_
  rw [ENNReal.ofReal_tsum_of_nonneg hs_nn hsum_s, ENNReal.ofReal_tsum_of_nonneg hn_nn hsum_nat]
  exact heq_enn.symm

private theorem sum_range_evd_term_le {D p α : ℝ} (hD : 0 < D) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 < α) (N : ℕ) :
    ∑ k ∈ Finset.range N, D / (D + α * ((k : ℝ) + 1) ^ (1 / p)) ≤
      evdEffDimConst D p * α ^ (-p) := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hinv_p : 0 < 1 / p := one_div_pos.mpr hp0
  let f : ℝ → ℝ := fun x ↦ D / (D + α * x ^ (1 / p))
  have hf_cont : ContinuousOn f (Set.Ici (0 : ℝ)) := by
    refine continuousOn_const.div ?_ fun x hx ↦ ?_
    · exact continuousOn_const.add
        (continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hinv_p.le).continuousOn)
    · have : 0 ≤ x ^ (1 / p) := Real.rpow_nonneg hx (1 / p)
      linarith [mul_nonneg hα.le this]
  have hf_int (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
    (hf_cont.mono (by rw [Set.uIcc_of_le hab]; exact fun x hx ↦ ha.trans hx.1)).intervalIntegrable
  have hstep (k : ℕ) :
      f ((k : ℝ) + 1) ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x := by
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hconst : f ((k : ℝ) + 1) = ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), f ((k : ℝ) + 1) := by
      simp [Nat.cast_add]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hk_le intervalIntegrable_const
      (hf_int k (k + 1 : ℕ) (Nat.cast_nonneg k) hk_le) fun x hx ↦ ?_
    have hx0 : 0 ≤ x := (Nat.cast_nonneg k).trans hx.1
    have hx_le : x ≤ (k : ℝ) + 1 := by simpa [Nat.cast_add] using hx.2
    have hpow : x ^ (1 / p) ≤ ((k : ℝ) + 1) ^ (1 / p) :=
      Real.rpow_le_rpow hx0 hx_le hinv_p.le
    have hden_pos : 0 < D + α * x ^ (1 / p) := by
      linarith [mul_nonneg hα.le (Real.rpow_nonneg hx0 (1 / p))]
    exact div_le_div_of_nonneg_left hD.le hden_pos
      (by linarith [mul_le_mul_of_nonneg_left hpow hα.le])
  have hsum_le :
      ∑ k ∈ Finset.range N, f ((k : ℝ) + 1) ≤ ∫ x in (0 : ℝ)..(N : ℝ), f x := by
    calc
      ∑ k ∈ Finset.range N, f ((k : ℝ) + 1)
          ≤ ∑ k ∈ Finset.range N, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x :=
            Finset.sum_le_sum fun k _ ↦ hstep k
      _ = ∫ x in (0 : ℝ)..(N : ℝ), f x := by
            simpa using intervalIntegral.sum_integral_adjacent_intervals
              (a := fun k : ℕ ↦ (k : ℝ)) (n := N) fun k _ ↦
                hf_int k (k + 1 : ℕ) (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k)
  let M : ℝ := (D / α) ^ p
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (div_pos hD hα) p
  have hM_eq : M = D ^ p * α ^ (-p) := by
    dsimp [M]
    rw [Real.div_rpow hD.le hα.le, div_eq_mul_inv, ← Real.rpow_neg hα.le]
  have hf_le_one {x : ℝ} (hx : 0 ≤ x) : f x ≤ 1 := by
    have hden : D ≤ D + α * x ^ (1 / p) := by
      linarith [mul_nonneg hα.le (Real.rpow_nonneg hx (1 / p))]
    exact (div_le_one (hD.trans_le hden)).mpr hden
  have hint_le : ∫ x in (0 : ℝ)..(N : ℝ), f x ≤ M / (1 - p) := by
    rcases le_or_gt (N : ℝ) M with hNM | hMN
    · have h1 : ∫ x in (0 : ℝ)..(N : ℝ), f x ≤ ∫ _ in (0 : ℝ)..(N : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_mono_on (Nat.cast_nonneg N)
          (hf_int 0 N le_rfl (Nat.cast_nonneg N)) intervalIntegrable_const fun x hx ↦
            hf_le_one hx.1
      have hM_le : M ≤ M / (1 - p) :=
        (le_div_iff₀ h1mp).mpr (by nlinarith)
      have hconst : ∫ _ in (0 : ℝ)..(N : ℝ), (1 : ℝ) = (N : ℝ) := by simp
      exact (h1.trans_eq hconst).trans (hNM.trans hM_le)
    · have hsplit :
          ∫ x in (0 : ℝ)..(N : ℝ), f x =
            (∫ x in (0 : ℝ)..M, f x) + ∫ x in M..(N : ℝ), f x :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hf_int 0 M le_rfl hM_pos.le) (hf_int M N hM_pos.le hMN.le)).symm
      have hleft : ∫ x in (0 : ℝ)..M, f x ≤ M := by
        have h1 : ∫ x in (0 : ℝ)..M, f x ≤ ∫ _ in (0 : ℝ)..M, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hM_pos.le (hf_int 0 M le_rfl hM_pos.le)
            intervalIntegrable_const fun x hx ↦ hf_le_one hx.1
        simpa using h1
      have hpow_int :
          IntervalIntegrable (fun x : ℝ ↦ (D / α) * x ^ (-(1 / p))) volume M N := by
        have hcont : ContinuousOn (fun x : ℝ ↦ (D / α) * x ^ (-(1 / p))) (Set.Icc M N) :=
          continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦
            Or.inl (hM_pos.trans_le hx.1).ne')
        exact (Set.uIcc_of_le hMN.le ▸ hcont).intervalIntegrable
      have hright_mono :
          ∫ x in M..(N : ℝ), f x ≤ ∫ x in M..(N : ℝ), (D / α) * x ^ (-(1 / p)) := by
        refine intervalIntegral.integral_mono_on hMN.le (hf_int M N hM_pos.le hMN.le) hpow_int
          fun x hx ↦ ?_
        have hx_pos : 0 < x := hM_pos.trans_le hx.1
        have hx_pow_pos : 0 < x ^ (1 / p) := Real.rpow_pos_of_pos hx_pos _
        calc
          f x ≤ D / (α * x ^ (1 / p)) :=
            div_le_div_of_nonneg_left hD.le (mul_pos hα hx_pow_pos) (by linarith)
          _ = (D / α) * x ^ (-(1 / p)) := by
            rw [Real.rpow_neg hx_pos.le, div_mul_eq_div_div, div_eq_mul_inv]
      have hnot0 : (0 : ℝ) ∉ Set.uIcc M (N : ℝ) := by
        rw [Set.uIcc_of_le hMN.le]
        intro h0
        linarith [h0.1]
      have hne_neg1 : -(1 / p) ≠ (-1 : ℝ) := by
        intro heq
        have : 1 / p = 1 := by linarith
        have : p = 1 := by field_simp [hp0.ne'] at this; linarith
        linarith
      have hrpow_eval :
          ∫ x in M..(N : ℝ), (D / α) * x ^ (-(1 / p)) =
            (D / α) * (((N : ℝ) ^ (-(1 / p) + 1) - M ^ (-(1 / p) + 1)) / (-(1 / p) + 1)) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hne_neg1, hnot0⟩)]
      have h1_sub_invp : -(1 / p) + 1 = -((1 - p) / p) := by field_simp [hp0.ne']; ring
      have hdenom_pos : 0 < (1 - p) / p := div_pos h1mp hp0
      have hfrac_le :
          ((N : ℝ) ^ (-(1 / p) + 1) - M ^ (-(1 / p) + 1)) / (-(1 / p) + 1) ≤
            M ^ (-(1 / p) + 1) / ((1 - p) / p) := by
        rw [h1_sub_invp, div_neg, ← neg_div, neg_sub]
        have hN_nn : 0 ≤ (N : ℝ) ^ (-((1 - p) / p)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
        exact div_le_div_of_nonneg_right (by linarith) hdenom_pos.le
      have hDM_eq : (D / α) * M ^ (-(1 / p) + 1) = M := by
        dsimp [M]
        rw [← Real.rpow_mul (div_pos hD hα).le]
        have hexp : p * (-(1 / p) + 1) = p - 1 := by field_simp [hp0.ne']; ring
        rw [hexp]
        conv_lhs => lhs; rw [← Real.rpow_one (D / α)]
        rw [← Real.rpow_add (div_pos hD hα)]
        ring_nf
      have hright : ∫ x in M..(N : ℝ), f x ≤ (p / (1 - p)) * M := by
        calc
          ∫ x in M..(N : ℝ), f x ≤
              (D / α) *
                (((N : ℝ) ^ (-(1 / p) + 1) - M ^ (-(1 / p) + 1)) / (-(1 / p) + 1)) := by
            rw [← hrpow_eval]; exact hright_mono
          _ ≤ (D / α) * (M ^ (-(1 / p) + 1) / ((1 - p) / p)) :=
            mul_le_mul_of_nonneg_left hfrac_le (div_pos hD hα).le
          _ = ((D / α) * M ^ (-(1 / p) + 1)) / ((1 - p) / p) := by rw [mul_div_assoc]
          _ = (p / (1 - p)) * M := by rw [hDM_eq]; field_simp [hp0.ne', h1mp.ne']
      rw [hsplit]
      have hcomb : M + (p / (1 - p)) * M = M / (1 - p) := by field_simp [h1mp.ne']; ring
      linarith
  refine hsum_le.trans (hint_le.trans_eq ?_)
  rw [hM_eq, evdEffDimConst_def, div_mul_eq_mul_div]

/-- Effective-dimension decay bound under polynomial eigenvalue decay: if
`EigenvalueDecay H π hK D p`, then `effectiveDim H π hK α ≤ evdEffDimConst D p * α ^ (-p)`
for all `α > 0`. -/
theorem effectiveDim_le_of_eigenvalueDecay {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]
    {π : Measure X} [IsFiniteMeasure π] {κ : ℝ} {hK : KernelAssumption H π κ} {D p : ℝ}
    (hEVD : EigenvalueDecay H π hK D p) {α : ℝ} (hα : 0 < α) :
    effectiveDim H π hK α ≤ evdEffDimConst D p * α ^ (-p) := by
  rw [effectiveDim_eq_tsum_singularValue hK hα]
  have hterm (k : ℕ) :
      ((integralOp H π hK).singularValue k : ℝ) /
        (((integralOp H π hK).singularValue k : ℝ) + α) ≤
        D / (D + α * ((k : ℝ) + 1) ^ (1 / p)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpow_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ (1 / p) := Real.rpow_pos_of_pos hk_pos _
    have hle := div_add_mono_nonneg hα (NNReal.coe_nonneg _) (hEVD.singularValue_le k)
    refine hle.trans_eq ?_
    rw [Real.rpow_neg hk_pos.le]
    field_simp [hpow_pos.ne']
  have hsum_bound (N : ℕ) :
      ∑ k ∈ Finset.range N,
        ((integralOp H π hK).singularValue k : ℝ) /
          (((integralOp H π hK).singularValue k : ℝ) + α) ≤
        evdEffDimConst D p * α ^ (-p) :=
    (Finset.sum_le_sum fun k _ ↦ hterm k).trans
      (sum_range_evd_term_le hEVD.D_pos hEVD.p_mem_Ioo hα N)
  have hnn_term (k : ℕ) :
      0 ≤ ((integralOp H π hK).singularValue k : ℝ) /
        (((integralOp H π hK).singularValue k : ℝ) + α) :=
    div_nonneg (NNReal.coe_nonneg _)
      (by linarith [NNReal.coe_nonneg ((integralOp H π hK).singularValue k)])
  exact Real.tsum_le_of_sum_range_le hnn_term hsum_bound

/-- Existential form of the effective-dimension eigenvalue-decay bound: under
`EigenvalueDecay H π hK D p`, there exists `Dtilde > 0` such that
`effectiveDim H π hK α ≤ Dtilde * α ^ (-p)` for all `α > 0`. -/
theorem exists_effectiveDim_le_of_eigenvalueDecay {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]
    {π : Measure X} [IsFiniteMeasure π] {κ : ℝ} {hK : KernelAssumption H π κ} {D p : ℝ}
    (hEVD : EigenvalueDecay H π hK D p) :
    ∃ Dtilde > 0, ∀ α > 0, effectiveDim H π hK α ≤ Dtilde * α ^ (-p) :=
  ⟨evdEffDimConst D p, evdEffDimConst_pos hEVD.D_pos hEVD.p_mem_Ioo,
    fun _ hα ↦ effectiveDim_le_of_eigenvalueDecay hEVD hα⟩

end EffectiveDimDecay

end Papers.arxiv_2505_14214
end
