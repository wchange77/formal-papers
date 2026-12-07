module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neriah Ben David, Ori Meir, Or Ordentlich,
   "OSFP4: Joint Optimization of Diagonal Smoothing and Block Scales for NVFP4 Quantization",
   arXiv:2610.08231 (v1), https://arxiv.org/abs/2610.08231. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Independence.Integration
public import PaperLib.Optimization.FirstOrder.Adam
public import Papers.arxiv_2610_08231.Defs

/-!
# OSFP4 Scale Optimization, E4M3 Selection, and SIC Algorithms (`arXiv:2610.08231v1`)

Formalization of the OSFP4 optimization and quantization pipeline from Section 2.2, Section 3,
Appendix B, Appendix C, and Appendix I of `arXiv:2610.08231v1`.

## Main declarations

- `Papers.arxiv_2610_08231.isMinOn_lossWRTN_iff`, `isMinOn_lossWSIC_iff`,
  `isMinOn_lossWRTN_XRTN_iff`, `isMinOn_lossWSIC_XRTN_iff`: block-decoupling optimality across all
  four OSFP4 configurations.
- `Papers.arxiv_2610_08231.normObjWeightBlock`, `normObjActBlock`, `expScaleVec`,
  `absmaxWeightScaleInit`, `absmaxActScaleInit`, `phiTableStep`, `phiTableGrid`, `lerpCell`,
  `osfp4AdamParams`, `osfp4AdamRun`, `groupGeomScale`, `canonicalizeGroupScales`,
  `activationCalibMax`, `activationGlobalMult`, `activationGlobalScale`: Appendix B continuous
  scale optimization, lookup-table chain rule, Adam rollout, gauge canonicalization, and global
  FP32 activation multiplier recovery.
- `Papers.arxiv_2610_08231.Icc_two_mul_subset_search_interval`, `cScalePlus_nonempty`,
  `rtnRowScaleLoss`, `selectGammaFinalRTN`, `rtnQuantizeWeightBlock`: E4M3 search window coverage
  and deterministic RTN scale selection.
- `Papers.arxiv_2610_08231.nvfp4SICState`, `nvfp4SIC`, `nvfp4SICDequant`, `nvfp4SIC_residual_eq`,
  `nvfp4SIC_causal_decomp`, `sicHighResDequant`, `highRes_sic_expected_loss_eq`: Algorithm 2 and
  high-resolution randomized SIC loss derivation.
- `Papers.arxiv_2610_08231.uBlock`, `uBlockCausal`, `yBlockApprox`, `sicBlockScaleLoss`,
  `alg1BlockStartState`, `nvfp4SICWithE4M3Opt`, `nvfp4SICOptDequant`,
  `nvfp4SICWithE4M3Opt_yApprox_eq`, `osfp4_joint_pipeline_nonvacuous`: Algorithm 1, intra-block
  causal cancellation, and joint non-vacuous instantiation.

## Source correspondence

- `\label{eq:PrdictedLossWRTN}`–`\label{eq:PrdictedLossWSICXRTN}`
  (`OSFP4_Arxiv_main.tex:233-242`, `255`, `1274-1283`): block-decoupling optimality.
- `\label{app:scale-optimization}` (`OSFP4_Arxiv_main.tex:397-492`): normalized objectives,
  logarithmic coordinates, lookup-table chain rule, Adam iterations, canonicalization, and global
  activation multiplier.
- `\label{app:projection-mse}`,
  `\label{alg:NVFP4SICwithE4M3Optimization}` (`OSFP4_Arxiv_main.tex:512-558`): E4M3 search window,
  RTN scale selection, and Algorithm 1.
- `\label{alg:NVFP4SIC}`, `\label{derivation:eq:LWSIC}` (`OSFP4_Arxiv_main.tex:1238-1271`):
  Algorithm 2 and high-resolution SIC expectation.

## Formalization Notes

None in the sections formalized in this module (see `README.md#formalization-notes` for the
Cholesky conditioning index-direction note in Section 2.2 / Appendix I).
-/

public section

namespace Papers.arxiv_2610_08231

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### 1. Block-Decoupling Optimality for All Four OSFP4 Configurations -/

private theorem isMinOn_sum_univ_pi_iff {ι : Type*} [Fintype ι] {β : ι → Type*}
    (f : ∀ i, β i → ℝ) (S : ∀ i, Set (β i)) (x : ∀ i, β i) (hx : x ∈ Set.univ.pi S) :
    IsMinOn (fun y : ∀ i, β i ↦ ∑ i : ι, f i (y i)) (Set.univ.pi S) x ↔
      ∀ i : ι, IsMinOn (f i) (S i) (x i) := by
  classical
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ_pi] at hx ⊢
  refine ⟨fun hmin i yi hyi ↦ ?_, fun hmin y hy ↦ Finset.sum_le_sum fun i _ ↦ hmin i (y i) (hy i)⟩
  let y : ∀ j, β j := Function.update x i yi
  have hy : ∀ j, y j ∈ S j := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa [y] using hyi
    · simpa [y, hj] using hx j
  have hsum : (∑ j : ι, f j (y j)) - (∑ j : ι, f j (x j)) = f i yi - f i (x i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hj ↦ by simp [y, hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [y]
  linarith [hmin y hy]

/-- Block-decoupling optimality for `L^{W-RTN}`. -/
theorem isMinOn_lossWRTN_iff {m L : ℕ} (k : ℕ) (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (SigmaX : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (S : Fin L → Set ((Fin m → ℝ) × (Fin 16 → ℝ)))
    (ΓW : Fin L → Fin m → ℝ) (α : Fin L → Fin 16 → ℝ) (hmem : ∀ ℓ, (ΓW ℓ, α ℓ) ∈ S ℓ) :
    IsMinOn (fun p : (Fin L → Fin m → ℝ) × (Fin L → Fin 16 → ℝ) ↦ lossWRTN k W SigmaX p.1 p.2)
      {p | ∀ ℓ, (p.1 ℓ, p.2 ℓ) ∈ S ℓ} (ΓW, α) ↔
      ∀ ℓ, IsMinOn (fun q : (Fin m → ℝ) × (Fin 16 → ℝ) ↦
          lossWRTNBlock k (weightBlock W ℓ)
            (fun r ↦ SigmaX (blockIdx ℓ r) (blockIdx ℓ r)) q.1 q.2) (S ℓ) (ΓW ℓ, α ℓ) := by
  rw [← isMinOn_sum_univ_pi_iff _ S (fun ℓ ↦ (ΓW ℓ, α ℓ)) (by simpa using hmem)]
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_ofPred_eq,
    Set.mem_univ_pi, lossWRTN_def]
  exact ⟨fun h y hy ↦ by simpa using h (fun ℓ ↦ (y ℓ).1, fun ℓ ↦ (y ℓ).2) hy,
    fun h p hp ↦ h (fun ℓ ↦ (p.1 ℓ, p.2 ℓ)) hp⟩

/-- Block-decoupling optimality for `L^{W-SIC}`. -/
theorem isMinOn_lossWSIC_iff {m L : ℕ} (k : ℕ) (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (S : Fin L → Set ((Fin m → ℝ) × (Fin 16 → ℝ)))
    (ΓW : Fin L → Fin m → ℝ) (α : Fin L → Fin 16 → ℝ) (hmem : ∀ ℓ, (ΓW ℓ, α ℓ) ∈ S ℓ) :
    IsMinOn (fun p : (Fin L → Fin m → ℝ) × (Fin L → Fin 16 → ℝ) ↦ lossWSIC k W U p.1 p.2)
      {p | ∀ ℓ, (p.1 ℓ, p.2 ℓ) ∈ S ℓ} (ΓW, α) ↔
      ∀ ℓ, IsMinOn (fun q : (Fin m → ℝ) × (Fin 16 → ℝ) ↦
          lossWSICBlock k (weightBlock W ℓ) (choleskyBlockDiag U ℓ) q.1 q.2) (S ℓ) (ΓW ℓ, α ℓ) := by
  rw [← isMinOn_sum_univ_pi_iff _ S (fun ℓ ↦ (ΓW ℓ, α ℓ)) (by simpa using hmem)]
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_ofPred_eq,
    Set.mem_univ_pi, lossWSIC_def]
  exact ⟨fun h y hy ↦ by simpa using h (fun ℓ ↦ (y ℓ).1, fun ℓ ↦ (y ℓ).2) hy,
    fun h p hp ↦ h (fun ℓ ↦ (p.1 ℓ, p.2 ℓ)) hp⟩

/-- Block-decoupling optimality for `L^{W-RTN, X-RTN}`. -/
theorem isMinOn_lossWRTN_XRTN_iff {m L k : ℕ} (kCal : ℕ)
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (SigmaX : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (S : Fin L → Set ((Fin m → ℝ) × (Fin k → ℝ) × (Fin 16 → ℝ)))
    (ΓW : Fin L → Fin m → ℝ) (ΓX : Fin L → Fin k → ℝ) (α : Fin L → Fin 16 → ℝ)
    (hmem : ∀ ℓ, (ΓW ℓ, ΓX ℓ, α ℓ) ∈ S ℓ) :
    IsMinOn (fun p : (Fin L → Fin m → ℝ) × (Fin L → Fin k → ℝ) × (Fin L → Fin 16 → ℝ) ↦
        lossWRTN_XRTN kCal W SigmaX X p.1 p.2.1 p.2.2)
      {p | ∀ ℓ, (p.1 ℓ, p.2.1 ℓ, p.2.2 ℓ) ∈ S ℓ} (ΓW, ΓX, α) ↔
      ∀ ℓ, IsMinOn (fun q : (Fin m → ℝ) × (Fin k → ℝ) × (Fin 16 → ℝ) ↦
          lossWRTNBlock kCal (weightBlock W ℓ)
            (fun r ↦ SigmaX (blockIdx ℓ r) (blockIdx ℓ r)) q.1 q.2.2 +
            lossXRTNBlock (weightBlock W ℓ) (actBlock X ℓ) q.2.1 q.2.2)
        (S ℓ) (ΓW ℓ, ΓX ℓ, α ℓ) := by
  rw [← isMinOn_sum_univ_pi_iff _ S (fun ℓ ↦ (ΓW ℓ, ΓX ℓ, α ℓ)) (by simpa using hmem)]
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_ofPred_eq,
    Set.mem_univ_pi, lossWRTN_XRTN_def]
  exact ⟨fun h y hy ↦ by
      simpa using h (fun ℓ ↦ (y ℓ).1, fun ℓ ↦ (y ℓ).2.1, fun ℓ ↦ (y ℓ).2.2) hy,
    fun h p hp ↦ h (fun ℓ ↦ (p.1 ℓ, p.2.1 ℓ, p.2.2 ℓ)) hp⟩

/-- Block-decoupling optimality for `L^{W-SIC, X-RTN}`. -/
theorem isMinOn_lossWSIC_XRTN_iff {m L k : ℕ} (kCal : ℕ)
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (X : Matrix (Fin (16 * L)) (Fin k) ℝ)
    (S : Fin L → Set ((Fin m → ℝ) × (Fin k → ℝ) × (Fin 16 → ℝ)))
    (ΓW : Fin L → Fin m → ℝ) (ΓX : Fin L → Fin k → ℝ) (α : Fin L → Fin 16 → ℝ)
    (hmem : ∀ ℓ, (ΓW ℓ, ΓX ℓ, α ℓ) ∈ S ℓ) :
    IsMinOn (fun p : (Fin L → Fin m → ℝ) × (Fin L → Fin k → ℝ) × (Fin L → Fin 16 → ℝ) ↦
        lossWSIC_XRTN kCal W U X p.1 p.2.1 p.2.2)
      {p | ∀ ℓ, (p.1 ℓ, p.2.1 ℓ, p.2.2 ℓ) ∈ S ℓ} (ΓW, ΓX, α) ↔
      ∀ ℓ, IsMinOn (fun q : (Fin m → ℝ) × (Fin k → ℝ) × (Fin 16 → ℝ) ↦
          lossWSICBlock kCal (weightBlock W ℓ) (choleskyBlockDiag U ℓ) q.1 q.2.2 +
            lossXRTNBlock (weightBlock W ℓ) (actBlock X ℓ) q.2.1 q.2.2)
        (S ℓ) (ΓW ℓ, ΓX ℓ, α ℓ) := by
  rw [← isMinOn_sum_univ_pi_iff _ S (fun ℓ ↦ (ΓW ℓ, ΓX ℓ, α ℓ)) (by simpa using hmem)]
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_ofPred_eq,
    Set.mem_univ_pi, lossWSIC_XRTN_def]
  exact ⟨fun h y hy ↦ by
      simpa using h (fun ℓ ↦ (y ℓ).1, fun ℓ ↦ (y ℓ).2.1, fun ℓ ↦ (y ℓ).2.2) hy,
    fun h p hp ↦ h (fun ℓ ↦ (p.1 ℓ, p.2.1 ℓ, p.2.2 ℓ)) hp⟩

/-! ### 2. Normalized Objectives, Log-Scale Surrogate, Adam, and Gauge Canonicalization -/

/-- Normalized per-group weight objective `J_{W_ℓ}`. -/
noncomputable def normObjWeightBlock {m : ℕ} (dℓ : Fin 16 → ℝ)
    (Wℓ : Matrix (Fin m) (Fin 16) ℝ) (αℓ : Fin 16 → ℝ) (γW : Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ r : Fin 16, ∑ i : Fin m, dℓ r * (Wℓ i r) ^ 2 * phi (Wℓ i r / (αℓ r * γW i))

/-- Definitional unfolding of `normObjWeightBlock`. -/
theorem normObjWeightBlock_def {m : ℕ} (dℓ : Fin 16 → ℝ) (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (αℓ : Fin 16 → ℝ) (γW : Fin m → ℝ) :
    normObjWeightBlock dℓ Wℓ αℓ γW =
      (m : ℝ)⁻¹ * ∑ r : Fin 16, ∑ i : Fin m, dℓ r * (Wℓ i r) ^ 2 * phi (Wℓ i r / (αℓ r * γW i)) :=
  by rfl

/-- Normalized per-group activation objective `J_{X_ℓ}`. -/
noncomputable def normObjActBlock {m k : ℕ} (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (Xℓ : Matrix (Fin 16) (Fin k) ℝ) (αℓ : Fin 16 → ℝ) (γX : Fin k → ℝ) : ℝ :=
  ((m : ℝ) * (k : ℝ))⁻¹ * ∑ r : Fin 16, ∑ j : Fin k,
    (∑ i : Fin m, (Wℓ i r) ^ 2) * (Xℓ r j) ^ 2 * phi (αℓ r * Xℓ r j / γX j)

/-- Definitional unfolding of `normObjActBlock`. -/
theorem normObjActBlock_def {m k : ℕ} (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (Xℓ : Matrix (Fin 16) (Fin k) ℝ) (αℓ : Fin 16 → ℝ) (γX : Fin k → ℝ) :
    normObjActBlock Wℓ Xℓ αℓ γX =
      ((m : ℝ) * (k : ℝ))⁻¹ * ∑ r : Fin 16, ∑ j : Fin k,
        (∑ i : Fin m, (Wℓ i r) ^ 2) * (Xℓ r j) ^ 2 * phi (αℓ r * Xℓ r j / γX j) := by rfl

private theorem normObjWeightBlock_eq_div_aux {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (dℓ : Fin 16 → ℝ) (Wℓ : Matrix (Fin m) (Fin 16) ℝ) (αℓ : Fin 16 → ℝ) (γW : Fin m → ℝ) :
    normObjWeightBlock dℓ Wℓ αℓ γW =
      ((k : ℝ) * ∑ r : Fin 16, dℓ r * ∑ i : Fin m, (Wℓ i r) ^ 2 * phi (Wℓ i r / (γW i * αℓ r))) /
        ((m : ℝ) * (k : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [normObjWeightBlock, eq_div_iff (mul_ne_zero hm_ne hk_ne)]
  have hsum : (∑ r : Fin 16, ∑ i : Fin m, dℓ r * (Wℓ i r) ^ 2 * phi (Wℓ i r / (αℓ r * γW i))) =
      ∑ r : Fin 16, dℓ r * ∑ i : Fin m, (Wℓ i r) ^ 2 * phi (Wℓ i r / (γW i * αℓ r)) :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (αℓ r), mul_assoc]
  rw [hsum]; field_simp [hm_ne]

/-- Normalization identity `J_{W_ℓ} = L^{RTN}_{W_ℓ} / (m k)` for `0 < m` and `0 < k`. -/
theorem normObjWeightBlock_eq_lossWRTNBlock_div {m L k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (SigmaX : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ) (ℓ : Fin L)
    (Wℓ : Matrix (Fin m) (Fin 16) ℝ) (αℓ : Fin 16 → ℝ) (γW : Fin m → ℝ) :
    normObjWeightBlock (fun r ↦ SigmaX (blockIdx ℓ r) (blockIdx ℓ r)) Wℓ αℓ γW =
      lossWRTNBlock k Wℓ (fun r ↦ SigmaX (blockIdx ℓ r) (blockIdx ℓ r)) γW αℓ /
        ((m : ℝ) * (k : ℝ)) := by
  rw [lossWRTNBlock_def]; exact normObjWeightBlock_eq_div_aux hm hk _ Wℓ αℓ γW

/-- Normalization identity `J_{W_ℓ} = L^{SIC}_{W_ℓ} / (m k)` for `0 < m` and `0 < k`. -/
theorem normObjWeightBlock_eq_lossWSICBlock_div {m L k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ) (ℓ : Fin L)
    (Wℓ : Matrix (Fin m) (Fin 16) ℝ) (αℓ : Fin 16 → ℝ) (γW : Fin m → ℝ) :
    normObjWeightBlock (fun r ↦ (choleskyBlockDiag U ℓ r) ^ 2) Wℓ αℓ γW =
      lossWSICBlock k Wℓ (choleskyBlockDiag U ℓ) γW αℓ / ((m : ℝ) * (k : ℝ)) := by
  rw [lossWSICBlock_def]; exact normObjWeightBlock_eq_div_aux hm hk _ Wℓ αℓ γW

/-- Normalization identity `J_{X_ℓ} = L^{RTN}_{X_ℓ} / (m k)` for `0 < m` and `0 < k`. -/
theorem normObjActBlock_eq_lossXRTNBlock_div {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (Wℓ : Matrix (Fin m) (Fin 16) ℝ) (Xℓ : Matrix (Fin 16) (Fin k) ℝ)
    (αℓ : Fin 16 → ℝ) (γX : Fin k → ℝ) :
    normObjActBlock Wℓ Xℓ αℓ γX = lossXRTNBlock Wℓ Xℓ γX αℓ / ((m : ℝ) * (k : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [normObjActBlock, lossXRTNBlock_def, eq_div_iff (mul_ne_zero hm_ne hk_ne)]
  have hsum : (m : ℝ) * (∑ r : Fin 16, sigmaWBlockSq Wℓ r *
        ∑ j : Fin k, (Xℓ r j) ^ 2 * phi ((αℓ r / γX j) * Xℓ r j)) =
      ∑ r : Fin 16, ∑ j : Fin k,
        (∑ i : Fin m, (Wℓ i r) ^ 2) * (Xℓ r j) ^ 2 * phi (αℓ r * Xℓ r j / γX j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sigmaWBlockSq_def, ← mul_assoc, mul_div_cancel₀ _ hm_ne, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [div_mul_eq_mul_div, mul_assoc]
  rw [hsum]; field_simp [hm_ne, hk_ne]

/-- Exponential scale reconstruction `θ ↦ exp ∘ θ`. -/
noncomputable def expScaleVec {ι : Type*} (logθ : ι → ℝ) (i : ι) : ℝ := Real.exp (logθ i)

@[simp]
theorem expScaleVec_apply {ι : Type*} (logθ : ι → ℝ) (i : ι) :
    expScaleVec logθ i = Real.exp (logθ i) := by rfl

/-- Strict positivity of scales reconstructed via `expScaleVec`. -/
theorem expScaleVec_pos {ι : Type*} (logθ : ι → ℝ) (i : ι) : 0 < expScaleVec logθ i :=
  Real.exp_pos (logθ i)

/-- Absmax-to-6 weight scale initializer with positive floor `εFloor` (`OSFP4_Arxiv_main.tex:407`).
-/
noncomputable def absmaxWeightScaleInit {m : ℕ} (εFloor : ℝ)
    (Wℓ : Matrix (Fin m) (Fin 16) ℝ) (i : Fin m) : ℝ :=
  max εFloor ((Finset.univ.sup' Finset.univ_nonempty fun r : Fin 16 ↦ |Wℓ i r|) / 6)

/-- Absmax-to-6 activation scale initializer with positive floor `εFloor`
(`OSFP4_Arxiv_main.tex:407`). -/
noncomputable def absmaxActScaleInit {k : ℕ} (εFloor : ℝ)
    (Xℓ : Matrix (Fin 16) (Fin k) ℝ) (j : Fin k) : ℝ :=
  max εFloor ((Finset.univ.sup' Finset.univ_nonempty fun r : Fin 16 ↦ |Xℓ r j|) / 6)

/-- Strict positivity and absmax-to-6 bound for `absmaxWeightScaleInit` and `absmaxActScaleInit`. -/
theorem absmaxScaleInit_spec {m k : ℕ} {εFloor : ℝ} (hε : 0 < εFloor)
    (Wℓ : Matrix (Fin m) (Fin 16) ℝ) (Xℓ : Matrix (Fin 16) (Fin k) ℝ) (i : Fin m) (j : Fin k) :
    0 < absmaxWeightScaleInit εFloor Wℓ i ∧
      (∀ r, |Wℓ i r| ≤ 6 * absmaxWeightScaleInit εFloor Wℓ i) ∧
      0 < absmaxActScaleInit εFloor Xℓ j ∧
      (∀ r, |Xℓ r j| ≤ 6 * absmaxActScaleInit εFloor Xℓ j) := by
  refine ⟨lt_of_lt_of_le hε (le_max_left _ _), fun r ↦ ?_,
    lt_of_lt_of_le hε (le_max_left _ _), fun r ↦ ?_⟩
  · have h1 := Finset.le_sup' (fun s : Fin 16 ↦ |Wℓ i s|) (Finset.mem_univ r)
    have h2 : (Finset.univ.sup' Finset.univ_nonempty fun s : Fin 16 ↦ |Wℓ i s|) / 6 ≤
        absmaxWeightScaleInit εFloor Wℓ i := le_max_right _ _
    linarith
  · have h1 := Finset.le_sup' (fun s : Fin 16 ↦ |Xℓ s j|) (Finset.mem_univ r)
    have h2 : (Finset.univ.sup' Finset.univ_nonempty fun s : Fin 16 ↦ |Xℓ s j|) / 6 ≤
        absmaxActScaleInit εFloor Xℓ j := le_max_right _ _
    linarith

/-- Lookup-table spacing `h = 2⁻¹²` on `[-4, 8]` (`OSFP4_Arxiv_main.tex:443`). -/
noncomputable def phiTableStep : ℝ := (2 : ℝ) ^ (-12 : ℤ)

/-- Lookup-table grid points `t_q = -4 + q · h` (`OSFP4_Arxiv_main.tex:443`). -/
noncomputable def phiTableGrid (q : ℤ) : ℝ := -4 + (q : ℝ) * phiTableStep

/-- Linear cell interpolation `y₀ + ((y₁ - y₀) / h) · (t - t₀)` (`OSFP4_Arxiv_main.tex:449`). -/
noncomputable def lerpCell (y₀ y₁ t₀ h t : ℝ) : ℝ := y₀ + ((y₁ - y₀) / h) * (t - t₀)

/-- Definitional unfolding of `lerpCell`. -/
theorem lerpCell_def (y₀ y₁ t₀ h t : ℝ) :
    lerpCell y₀ y₁ t₀ h t = y₀ + ((y₁ - y₀) / h) * (t - t₀) := by rfl

/-- Affine log₂ identity for weight quantizer inputs (`OSFP4_Arxiv_main.tex:449`). -/
theorem logb_two_abs_weight_exp {w : ℝ} (hw : w ≠ 0) (a b : ℝ) :
    Real.logb 2 |w / (Real.exp a * Real.exp b)| = Real.logb 2 |w| - (a + b) / Real.log 2 := by
  rw [abs_div, abs_of_pos (mul_pos (Real.exp_pos a) (Real.exp_pos b)), ← Real.exp_add,
    Real.logb, Real.logb, Real.log_div (abs_ne_zero.mpr hw) (Real.exp_ne_zero _), Real.log_exp,
    sub_div]

/-- Affine log₂ identity for activation quantizer inputs (`OSFP4_Arxiv_main.tex:449`). -/
theorem logb_two_abs_act_exp {x : ℝ} (hx : x ≠ 0) (a c : ℝ) :
    Real.logb 2 |Real.exp a * x / Real.exp c| = Real.logb 2 |x| + (a - c) / Real.log 2 := by
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos a), abs_of_pos (Real.exp_pos c),
    Real.logb, Real.logb,
    Real.log_div (mul_ne_zero (Real.exp_ne_zero a) (abs_ne_zero.mpr hx)) (Real.exp_ne_zero c),
    Real.log_mul (Real.exp_ne_zero a) (abs_ne_zero.mpr hx), Real.log_exp, Real.log_exp]; ring

private theorem hasDerivAt_lerpCell_affine (y₀ y₁ t₀ h c₀ c₁ z : ℝ) :
    HasDerivAt (fun u ↦ lerpCell y₀ y₁ t₀ h (c₀ + c₁ * u)) (((y₁ - y₀) / h) * c₁) z := by
  unfold lerpCell
  simpa using ((((hasDerivAt_id z).const_mul c₁).const_add c₀).sub_const t₀
    |>.const_mul ((y₁ - y₀) / h)).const_add y₀

/-- Chain-rule derivative of `lerpCell` wrt log-smoothing `a` on weight inputs (`w ≠ 0`). -/
theorem hasDerivAt_lerpCell_weight_logA {w : ℝ} (hw : w ≠ 0) (y₀ y₁ t₀ h a b : ℝ) :
    HasDerivAt (fun a' ↦ lerpCell y₀ y₁ t₀ h (Real.logb 2 |w / (Real.exp a' * Real.exp b)|))
      (-(((y₁ - y₀) / h) / Real.log 2)) a := by
  have heq : (fun a' ↦ lerpCell y₀ y₁ t₀ h (Real.logb 2 |w / (Real.exp a' * Real.exp b)|)) =
      fun a' ↦ lerpCell y₀ y₁ t₀ h
        ((Real.logb 2 |w| - b / Real.log 2) + (-(1 / Real.log 2)) * a') :=
    funext fun a' ↦ by rw [logb_two_abs_weight_exp hw]; ring_nf
  rw [heq]; simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    hasDerivAt_lerpCell_affine y₀ y₁ t₀ h (Real.logb 2 |w| - b / Real.log 2) (-(1 / Real.log 2)) a

/-- Chain-rule derivative of `lerpCell` wrt log-weight-scale `b` (`w ≠ 0`). -/
theorem hasDerivAt_lerpCell_weight_logB {w : ℝ} (hw : w ≠ 0) (y₀ y₁ t₀ h a b : ℝ) :
    HasDerivAt (fun b' ↦ lerpCell y₀ y₁ t₀ h (Real.logb 2 |w / (Real.exp a * Real.exp b')|))
      (-(((y₁ - y₀) / h) / Real.log 2)) b := by
  have heq : (fun b' ↦ lerpCell y₀ y₁ t₀ h (Real.logb 2 |w / (Real.exp a * Real.exp b')|)) =
      fun b' ↦ lerpCell y₀ y₁ t₀ h
        ((Real.logb 2 |w| - a / Real.log 2) + (-(1 / Real.log 2)) * b') :=
    funext fun b' ↦ by rw [logb_two_abs_weight_exp hw]; ring_nf
  rw [heq]; simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    hasDerivAt_lerpCell_affine y₀ y₁ t₀ h (Real.logb 2 |w| - a / Real.log 2) (-(1 / Real.log 2)) b

/-- Chain-rule derivative of `lerpCell` wrt log-smoothing `a` on activation inputs (`x ≠ 0`). -/
theorem hasDerivAt_lerpCell_act_logA {x : ℝ} (hx : x ≠ 0) (y₀ y₁ t₀ h a c : ℝ) :
    HasDerivAt (fun a' ↦ lerpCell y₀ y₁ t₀ h (Real.logb 2 |Real.exp a' * x / Real.exp c|))
      (((y₁ - y₀) / h) / Real.log 2) a := by
  have heq : (fun a' ↦ lerpCell y₀ y₁ t₀ h (Real.logb 2 |Real.exp a' * x / Real.exp c|)) =
      fun a' ↦ lerpCell y₀ y₁ t₀ h
        ((Real.logb 2 |x| - c / Real.log 2) + (1 / Real.log 2) * a') :=
    funext fun a' ↦ by rw [logb_two_abs_act_exp hx]; ring_nf
  rw [heq]; simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    hasDerivAt_lerpCell_affine y₀ y₁ t₀ h (Real.logb 2 |x| - c / Real.log 2) (1 / Real.log 2) a

/-- Chain-rule derivative of `lerpCell` wrt log-activation-scale `c` (`x ≠ 0`). -/
theorem hasDerivAt_lerpCell_act_logC {x : ℝ} (hx : x ≠ 0) (y₀ y₁ t₀ h a c : ℝ) :
    HasDerivAt (fun c' ↦ lerpCell y₀ y₁ t₀ h (Real.logb 2 |Real.exp a * x / Real.exp c'|))
      (-(((y₁ - y₀) / h) / Real.log 2)) c := by
  have heq : (fun c' ↦ lerpCell y₀ y₁ t₀ h (Real.logb 2 |Real.exp a * x / Real.exp c'|)) =
      fun c' ↦ lerpCell y₀ y₁ t₀ h
        ((Real.logb 2 |x| + a / Real.log 2) + (-(1 / Real.log 2)) * c') :=
    funext fun c' ↦ by rw [logb_two_abs_act_exp hx]; ring_nf
  rw [heq]; simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    hasDerivAt_lerpCell_affine y₀ y₁ t₀ h (Real.logb 2 |x| + a / Real.log 2) (-(1 / Real.log 2)) c

/-- OSFP4 Adam hyperparameters (`η = 0.12`, `β₁ = 0.9`, `β₂ = 0.999`, `ε = 10⁻⁸`). -/
noncomputable def osfp4AdamParams : Optimization.AdamParams :=
  { lr := 12 / 100, beta1 := 9 / 10, beta2 := 999 / 1000, eps := 1 / 100000000 }

/-- Number of OSFP4 Adam iterations (`80`). -/
def osfp4AdamIters : ℕ := 80

/-- Admissibility of `osfp4AdamParams`. -/
theorem osfp4AdamParams_isAdmissible : osfp4AdamParams.IsAdmissible := by
  rw [Optimization.AdamParams.isAdmissible_iff]; norm_num [osfp4AdamParams]

/-- Autonomous 80-step OSFP4 Adam trajectory from `θ₀`. -/
noncomputable def osfp4AdamRun {ι : Type*} (grad : (ι → ℝ) → (ι → ℝ)) (θ₀ : ι → ℝ) :
    Optimization.AdamState ι :=
  Optimization.adamFeedback osfp4AdamParams grad osfp4AdamIters θ₀

@[simp]
theorem osfp4AdamRun_step {ι : Type*} (grad : (ι → ℝ) → (ι → ℝ)) (θ₀ : ι → ℝ) :
    (osfp4AdamRun grad θ₀).step = 80 := by simp [osfp4AdamRun, osfp4AdamIters]

/-- Bias-corrected second-moment nonnegativity, denominator positivity, and exact update formula
matching Eq. `eq:optimization-adam` (`OSFP4_Arxiv_main.tex:454-461`). -/
theorem osfp4AdamRun_invariants_and_step {ι : Type*} (grad : (ι → ℝ) → (ι → ℝ)) (θ₀ : ι → ℝ)
    (j : ι) (s : ℕ) :
    0 ≤ Optimization.adamSecondMomentHat osfp4AdamParams (osfp4AdamRun grad θ₀) j ∧
      0 < Real.sqrt (Optimization.adamSecondMomentHat osfp4AdamParams
            (Optimization.adamFeedback osfp4AdamParams grad (s + 1) θ₀) j) +
          osfp4AdamParams.eps ∧
      (Optimization.adamFeedback osfp4AdamParams grad (s + 1) θ₀).params j =
        (Optimization.adamFeedback osfp4AdamParams grad s θ₀).params j -
          osfp4AdamParams.lr *
            (Optimization.adamFirstMomentHat osfp4AdamParams
                (Optimization.adamFeedback osfp4AdamParams grad (s + 1) θ₀) j /
              (Real.sqrt (Optimization.adamSecondMomentHat osfp4AdamParams
                  (Optimization.adamFeedback osfp4AdamParams grad (s + 1) θ₀) j) +
                osfp4AdamParams.eps)) := by
  have hadm := osfp4AdamParams_isAdmissible
  refine ⟨?_, Optimization.sqrt_adamSecondMomentHat_add_eps_pos _ _ j hadm.eps_pos,
    by rw [Optimization.adamFeedback_succ, Optimization.adamStep_params_eq_hat]⟩
  rw [osfp4AdamRun, Optimization.adamFeedback_def]
  exact Optimization.adamSecondMomentHat_rollout_init_nonneg osfp4AdamParams (fun _ ↦ grad)
    osfp4AdamIters θ₀ j hadm.beta2_nonneg hadm.beta2_lt_one (by simp [osfp4AdamIters])

/-- Group rescaling `(α_ℓ, γ_W, γ_X) ↦ (s • α_ℓ, s⁻¹ • γ_W, s • γ_X)` for `s > 0` preserves
scaled quantizer inputs and leaves all five per-group objectives strictly invariant. -/
theorem group_rescale_invariance {m k : ℕ} (kCal : ℕ) {s : ℝ} (hs : 0 < s)
    (dℓ σXSq uDiag : Fin 16 → ℝ) (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (Xℓ : Matrix (Fin 16) (Fin k) ℝ) (αℓ : Fin 16 → ℝ) (γW : Fin m → ℝ) (γX : Fin k → ℝ) :
    (∀ i r, Wℓ i r / ((s • αℓ) r * (s⁻¹ • γW) i) = Wℓ i r / (αℓ r * γW i)) ∧
      (∀ r j, (s • αℓ) r * Xℓ r j / (s • γX) j = αℓ r * Xℓ r j / γX j) ∧
      normObjWeightBlock dℓ Wℓ (s • αℓ) (s⁻¹ • γW) = normObjWeightBlock dℓ Wℓ αℓ γW ∧
      normObjActBlock Wℓ Xℓ (s • αℓ) (s • γX) = normObjActBlock Wℓ Xℓ αℓ γX ∧
      lossWRTNBlock kCal Wℓ σXSq (s⁻¹ • γW) (s • αℓ) = lossWRTNBlock kCal Wℓ σXSq γW αℓ ∧
      lossWSICBlock kCal Wℓ uDiag (s⁻¹ • γW) (s • αℓ) = lossWSICBlock kCal Wℓ uDiag γW αℓ ∧
      lossXRTNBlock Wℓ Xℓ (s • γX) (s • αℓ) = lossXRTNBlock Wℓ Xℓ γX αℓ := by
  have hs_ne : s ≠ 0 := hs.ne'
  have hw : ∀ i r, (s • αℓ) r * (s⁻¹ • γW) i = αℓ r * γW i := fun i r ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hs_ne]
  have hw' : ∀ i r, (s⁻¹ • γW) i * (s • αℓ) r = γW i * αℓ r := fun i r ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hs_ne]
  have hx : ∀ r j, (s • αℓ) r * Xℓ r j / (s • γX) j = αℓ r * Xℓ r j / γX j := fun r j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hs_ne]
  have hx' : ∀ r j, (s • αℓ) r / (s • γX) j = αℓ r / γX j := fun r j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hs_ne]
  simp only [normObjWeightBlock, normObjActBlock, lossWRTNBlock_def, lossWSICBlock_def,
    lossXRTNBlock_def, hw, hw', hx, hx', implies_true, and_self]

/-- Geometric mean `s_ℓ = exp((1 / m) ∑_i log γ_{W_ℓ}^{(i)})`. -/
noncomputable def groupGeomScale {m : ℕ} (γW : Fin m → ℝ) : ℝ :=
  Real.exp ((∑ i : Fin m, Real.log (γW i)) / (m : ℝ))

/-- Strict positivity of `groupGeomScale`. -/
theorem groupGeomScale_pos {m : ℕ} (γW : Fin m → ℝ) : 0 < groupGeomScale γW := Real.exp_pos _

/-- Geometric-mean group scale canonicalization `(s_ℓ • α_ℓ, s_ℓ⁻¹ • γ_W, s_ℓ • γ_X)`. -/
noncomputable def canonicalizeGroupScales {m k : ℕ}
    (αℓ : Fin 16 → ℝ) (γW : Fin m → ℝ) (γX : Fin k → ℝ) :
    (Fin 16 → ℝ) × (Fin m → ℝ) × (Fin k → ℝ) :=
  (groupGeomScale γW • αℓ, (groupGeomScale γW)⁻¹ • γW, groupGeomScale γW • γX)

/-- Positivity, objective invariance, zero log-mean, and unit geometric mean of
`canonicalizeGroupScales` when `0 < m` (`OSFP4_Arxiv_main.tex:468-475`). -/
theorem canonicalizeGroupScales_spec {m k : ℕ} (hm : 0 < m) (kCal : ℕ)
    (dℓ σXSq uDiag : Fin 16 → ℝ) (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (Xℓ : Matrix (Fin 16) (Fin k) ℝ)
    {αℓ : Fin 16 → ℝ} {γW : Fin m → ℝ} {γX : Fin k → ℝ}
    (hα : ∀ r, 0 < αℓ r) (hγW : ∀ i, 0 < γW i) (hγX : ∀ j, 0 < γX j) :
    let c := canonicalizeGroupScales αℓ γW γX
    (∀ r, 0 < c.1 r) ∧ (∀ i, 0 < c.2.1 i) ∧ (∀ j, 0 < c.2.2 j) ∧
      normObjWeightBlock dℓ Wℓ c.1 c.2.1 = normObjWeightBlock dℓ Wℓ αℓ γW ∧
      normObjActBlock Wℓ Xℓ c.1 c.2.2 = normObjActBlock Wℓ Xℓ αℓ γX ∧
      lossWRTNBlock kCal Wℓ σXSq c.2.1 c.1 = lossWRTNBlock kCal Wℓ σXSq γW αℓ ∧
      lossWSICBlock kCal Wℓ uDiag c.2.1 c.1 = lossWSICBlock kCal Wℓ uDiag γW αℓ ∧
      lossXRTNBlock Wℓ Xℓ c.2.2 c.1 = lossXRTNBlock Wℓ Xℓ γX αℓ ∧
      (∑ i : Fin m, Real.log (c.2.1 i)) / (m : ℝ) = 0 ∧
      (∏ i : Fin m, c.2.1 i) ^ (1 / (m : ℝ)) = 1 := by
  dsimp only [canonicalizeGroupScales]
  have hs : 0 < groupGeomScale γW := groupGeomScale_pos γW
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hinv := group_rescale_invariance kCal hs dℓ σXSq uDiag Wℓ Xℓ αℓ γW γX
  have hpos_γW' : ∀ i : Fin m, 0 < ((groupGeomScale γW)⁻¹ • γW) i := fun i ↦
    mul_pos (inv_pos.mpr hs) (hγW i)
  have hlog_sum : (∑ i : Fin m, Real.log (((groupGeomScale γW)⁻¹ • γW) i)) = 0 := by
    have hterm : ∀ i : Fin m, Real.log (((groupGeomScale γW)⁻¹ • γW) i) =
        Real.log (γW i) - (∑ j : Fin m, Real.log (γW j)) / (m : ℝ) := fun i ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, groupGeomScale]
      rw [Real.log_mul (inv_ne_zero (Real.exp_ne_zero _)) (hγW i).ne', Real.log_inv, Real.log_exp]
      ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hm_ne, sub_self]
  have hgeom : (∏ i : Fin m, ((groupGeomScale γW)⁻¹ • γW) i) ^ (1 / (m : ℝ)) = 1 := by
    rw [Real.rpow_def_of_pos (Finset.prod_pos fun i _ ↦ hpos_γW' i),
      Real.log_prod fun i _ ↦ (hpos_γW' i).ne', hlog_sum, zero_mul, Real.exp_zero]
  exact ⟨fun r ↦ mul_pos hs (hα r), hpos_γW', fun j ↦ mul_pos hs (hγX j),
    hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1, hinv.2.2.2.2.2.2,
    by rw [hlog_sum, zero_div], hgeom⟩

/-- Coordinatewise `ℓ_∞` norm `max_t |v(t)|` on `Fin n → ℝ` (`0` when `n = 0`). -/
noncomputable def vecInfNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  if hn : 0 < n then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun t : Fin n ↦ |v t|)
  else 0

/-- Calibration activation maximum `M_X = max_{1 ≤ j ≤ k₁} ‖A_* x_j‖_∞`. -/
noncomputable def activationCalibMax {n k₁ : ℕ} (αVec : Fin n → ℝ)
    (Xcal : Matrix (Fin n) (Fin k₁) ℝ) : ℝ :=
  if hk₁ : 0 < k₁ then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk₁⟩⟩)
      (fun j : Fin k₁ ↦ vecInfNorm (Matrix.diagonal αVec *ᵥ fun t ↦ Xcal t j))
  else 0

/-- Saved FP32 global activation multiplier `g_X = (448 · 6) / M_X` (safeguarded to `1` if
`M_X ≤ 0`). -/
noncomputable def activationGlobalMult (mX : ℝ) : ℝ :=
  if 0 < mX then (448 * 6 : ℝ) / mX else 1

/-- FP32 global activation dequantization scale `s_X = g_X⁻¹`. -/
noncomputable def activationGlobalScale (mX : ℝ) : ℝ := (activationGlobalMult mX)⁻¹

private theorem sup'_const_mul {ι : Type*} [Fintype ι] (hne : (Finset.univ : Finset ι).Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) :
    (Finset.univ.sup' hne fun i ↦ c * f i) = c * Finset.univ.sup' hne f := by
  refine le_antisymm (Finset.sup'_le hne _ fun i _ ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_univ i)) hc) ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne f
  rw [hi₀]; exact Finset.le_sup' (fun i ↦ c * f i) (Finset.mem_univ i₀)

/-- Exact recovery of `M_X` from per-channel maxima `max_t (|α_*(t)| · max_j |x_j(t)|)` when
`0 < n` and `0 < k₁` (`OSFP4_Arxiv_main.tex:485`). -/
theorem activationCalibMax_eq_channel_max {n k₁ : ℕ} (hn : 0 < n) (hk₁ : 0 < k₁)
    (αVec : Fin n → ℝ) (Xcal : Matrix (Fin n) (Fin k₁) ℝ) :
    activationCalibMax αVec Xcal =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun t : Fin n ↦
        |αVec t| * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk₁⟩⟩) fun j : Fin k₁ ↦
          |Xcal t j| := by
  have hne_n : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hne_k : (Finset.univ : Finset (Fin k₁)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk₁⟩⟩
  simp only [activationCalibMax, hk₁, ↓reduceDIte, vecInfNorm, hn, Matrix.mulVec_diagonal, abs_mul]
  refine le_antisymm (Finset.sup'_le hne_k _ fun j _ ↦ Finset.sup'_le hne_n _ fun t _ ↦ le_trans
    (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun j' : Fin k₁ ↦ |Xcal t j'|) (Finset.mem_univ j)) (abs_nonneg _))
    (Finset.le_sup'
      (fun t' : Fin n ↦ |αVec t'| * Finset.univ.sup' hne_k fun j' : Fin k₁ ↦ |Xcal t' j'|)
      (Finset.mem_univ t))) (Finset.sup'_le hne_n _ fun t _ ↦ ?_)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne_k (fun j : Fin k₁ ↦ |Xcal t j|)
  rw [hj₀]
  exact le_trans (Finset.le_sup' (fun t' : Fin n ↦ |αVec t'| * |Xcal t' j₀|) (Finset.mem_univ t))
    (Finset.le_sup'
      (fun j : Fin k₁ ↦ Finset.univ.sup' hne_n fun t' : Fin n ↦ |αVec t'| * |Xcal t' j|)
      (Finset.mem_univ j₀))

/-- When `0 < activationCalibMax αVec Xcal`, `g_X · s_X = 1` and `max_j ‖g_X · A_* x_j‖_∞ = 448 · 6`
(`OSFP4_Arxiv_main.tex:487-490`). -/
theorem activationGlobalMult_spec {n k₁ : ℕ} (αVec : Fin n → ℝ)
    (Xcal : Matrix (Fin n) (Fin k₁) ℝ) (hmX : 0 < activationCalibMax αVec Xcal) :
    let mX := activationCalibMax αVec Xcal
    let gX := activationGlobalMult mX
    let sX := activationGlobalScale mX
    gX * sX = 1 ∧ activationCalibMax (gX • αVec) Xcal = 448 * 6 := by
  dsimp only; set mX := activationCalibMax αVec Xcal
  have hgX : activationGlobalMult mX = (448 * 6 : ℝ) / mX := by simp [activationGlobalMult, hmX]
  have hgX_pos : 0 < activationGlobalMult mX := by rw [hgX]; positivity
  have hk₁ : 0 < k₁ := by
    by_contra h; simp only [mX, activationCalibMax, h, ↓reduceDIte, lt_self_iff_false] at hmX
  have hn : 0 < n := by
    by_contra h
    simp only [mX, activationCalibMax, hk₁, ↓reduceDIte, vecInfNorm, h, Finset.sup'_const,
      lt_self_iff_false] at hmX
  refine ⟨mul_inv_cancel₀ hgX_pos.ne', ?_⟩
  let c := activationGlobalMult mX
  have hc_pos : 0 < c := hgX_pos
  have hsmul : activationCalibMax (c • αVec) Xcal = c * mX := by
    simp only [mX, activationCalibMax, hk₁, ↓reduceDIte, vecInfNorm, hn, Matrix.mulVec_diagonal,
      Pi.smul_apply, smul_eq_mul, mul_assoc, abs_mul, abs_of_pos hc_pos]
    rw [← sup'_const_mul _ hc_pos.le]
    exact Finset.sup'_congr _ rfl fun j _ ↦ sup'_const_mul _ hc_pos.le _
  rw [hsmul]; dsimp [c]; rw [hgX, div_mul_cancel₀ _ hmX.ne']

/-! ### 3. E4M3 Search Window Coverage and Deterministic RTN Scale Selection -/

/-- `[γ, 2γ] ⊆ [γ / 1.2, γ / 0.3]` whenever `0 ≤ γ` (`OSFP4_Arxiv_main.tex:263-264`). -/
theorem Icc_two_mul_subset_search_interval {γ : ℝ} (hγ : 0 ≤ γ) :
    Set.Icc γ (2 * γ) ⊆ Set.Icc (γ / 1.2) (γ / 0.3) := by
  rintro x ⟨h1, h2⟩; norm_num; constructor <;> linarith

private theorem zpow_two_mem_e4m3PosConstellation {z : ℤ} (hlo : -9 ≤ z) (hhi : z ≤ 8) :
    (2 : ℝ) ^ z ∈ e4m3PosConstellation := by
  rw [e4m3PosConstellation_def, Finset.mem_union]
  by_cases hz : z ≤ -7
  · left
    rcases (by omega : z = -9 ∨ z = -8 ∨ z = -7) with rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨1, by simp, by norm_num⟩
    · exact Finset.mem_image.mpr ⟨2, by simp, by norm_num⟩
    · exact Finset.mem_image.mpr ⟨4, by simp, by norm_num⟩
  · right
    refine Finset.mem_image.mpr ⟨((z + 7).toNat, 0),
      by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]; omega,
      ?_⟩
    have hcast : (((z + 7).toNat : ℕ) : ℤ) - 7 = z := by omega
    rw [hcast]; norm_num

/-- Nonemptiness of `cScalePlus γ = C_scale ∩ [γ / 1.2, γ / 0.3]` across
`[0.3 · 2⁻⁹, 1.2 · 448]` (`OSFP4_Arxiv_main.tex:263-264`, `:515`). -/
theorem cScalePlus_nonempty {γ : ℝ} (hlo : (3 / 10 : ℝ) * (2 : ℝ) ^ (-9 : ℤ) ≤ γ)
    (hhi : γ ≤ (6 / 5 : ℝ) * 448) : (cScalePlus γ).Nonempty := by
  by_cases hlow : γ < (6 / 5 : ℝ) * (2 : ℝ) ^ (-9 : ℤ)
  · refine ⟨(2 : ℝ) ^ (-9 : ℤ), mem_cScalePlus_iff.mpr ⟨zpow_two_mem_e4m3PosConstellation
      (by omega) (by omega), ?_, ?_⟩⟩ <;> (norm_num at hlo hlow ⊢; linarith)
  · by_cases htop : (6 / 5 : ℝ) * 128 ≤ γ
    · refine ⟨448, mem_cScalePlus_iff.mpr ⟨max_val_mem_e4m3PosConstellation, ?_, ?_⟩⟩ <;>
        (norm_num at hhi htop ⊢; linarith)
    · push Not at hlow htop
      let y : ℝ := (5 / 3 : ℝ) * γ
      have hy_pos : 0 < y := by dsimp [y]; norm_num at hlow; linarith
      let z : ℤ := ⌊Real.logb 2 y⌋
      have hz_le : (2 : ℝ) ^ z ≤ y := by
        rw [← Real.rpow_intCast]
        exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _))
          (Real.rpow_logb (by norm_num) (by norm_num) hy_pos).le
      have hy_lt : y < 2 * (2 : ℝ) ^ z := by
        have hstep : (2 : ℝ) ^ ((z : ℝ) + 1) = 2 * (2 : ℝ) ^ z := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_intCast]; ring
        rw [← hstep, ← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hy_pos]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Int.lt_floor_add_one _)
      have hz_lo : -9 ≤ z := by
        have h1 : (2 : ℝ) ^ (-8 : ℤ) ≤ y := by dsimp [y]; norm_num at hlow ⊢; linarith
        by_contra hlt
        have h2 : (2 : ℝ) ^ z ≤ (2 : ℝ) ^ (-10 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        norm_num at h1 h2; linarith
      have hz_hi : z ≤ 8 := by
        have h1 : y < (2 : ℝ) ^ (8 : ℤ) := by dsimp [y]; norm_num; linarith
        by_contra hgt
        have h2 : (2 : ℝ) ^ (9 : ℤ) ≤ (2 : ℝ) ^ z := zpow_le_zpow_right₀ (by norm_num) (by omega)
        norm_num at h1 h2; linarith
      refine ⟨(2 : ℝ) ^ z, mem_cScalePlus_iff.mpr ⟨zpow_two_mem_e4m3PosConstellation hz_lo hz_hi,
        by dsimp [y] at hy_lt; norm_num; linarith, by dsimp [y] at hz_le; norm_num; linarith⟩⟩

/-- Deterministic RTN row-scale objective. -/
noncomputable def rtnRowScaleLoss {m : ℕ} (σXSq : Fin 16 → ℝ) (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (αℓ : Fin 16 → ℝ) (i : Fin m) (γ : ℝ) : ℝ :=
  ∑ r : Fin 16, σXSq r * (Wℓ i r - γ * αℓ r * qFP4 (Wℓ i r / (γ * αℓ r))) ^ 2

/-- Definitional unfolding of `rtnRowScaleLoss`. -/
theorem rtnRowScaleLoss_def {m : ℕ} (σXSq : Fin 16 → ℝ) (Wℓ : Matrix (Fin m) (Fin 16) ℝ)
    (αℓ : Fin 16 → ℝ) (i : Fin m) (γ : ℝ) :
    rtnRowScaleLoss σXSq Wℓ αℓ i γ =
      ∑ r : Fin 16, σXSq r * (Wℓ i r - γ * αℓ r * qFP4 (Wℓ i r / (γ * αℓ r))) ^ 2 := by rfl

private noncomputable def argminOnCScalePlus (f : ℝ → ℝ) (γ₀ : ℝ) : ℝ := by
  classical
  exact if h : (cScalePlus γ₀).Nonempty then
    Classical.choose ((cScalePlus γ₀).exists_min_image f h)
  else 1

private theorem argminOnCScalePlus_spec {f : ℝ → ℝ} {γ₀ : ℝ} (hne : (cScalePlus γ₀).Nonempty) :
    argminOnCScalePlus f γ₀ ∈ cScalePlus γ₀ ∧
      IsMinOn f (cScalePlus γ₀ : Set ℝ) (argminOnCScalePlus f γ₀) := by
  classical
  have hdef : argminOnCScalePlus f γ₀ =
      Classical.choose ((cScalePlus γ₀).exists_min_image f hne) := by simp [argminOnCScalePlus, hne]
  rcases Classical.choose_spec ((cScalePlus γ₀).exists_min_image f hne) with ⟨hmem, hmin⟩
  rw [hdef]; exact ⟨hmem, fun c hc ↦ hmin c hc⟩

/-- Fine-grained E4M3 RTN scale selector. -/
noncomputable def selectGammaFinalRTN {m : ℕ} (σXSq : Fin 16 → ℝ)
    (Wℓ : Matrix (Fin m) (Fin 16) ℝ) (αℓ : Fin 16 → ℝ) (γW : Fin m → ℝ) (i : Fin m) : ℝ :=
  argminOnCScalePlus (rtnRowScaleLoss σXSq Wℓ αℓ i) (γW i)

/-- Deterministic NVFP4 RTN quantized weight block (`OSFP4_Arxiv_main.tex:525`). -/
noncomputable def rtnQuantizeWeightBlock {m : ℕ} (σXSq : Fin 16 → ℝ)
    (Wℓ : Matrix (Fin m) (Fin 16) ℝ) (αℓ : Fin 16 → ℝ) (γW : Fin m → ℝ) :
    Matrix (Fin m) (Fin 16) ℝ :=
  fun i r ↦ qFP4 (Wℓ i r / (selectGammaFinalRTN σXSq Wℓ αℓ γW i * αℓ r))

/-- Optimality and constellation membership of `selectGammaFinalRTN` and `rtnQuantizeWeightBlock`
(`OSFP4_Arxiv_main.tex:520-526`). -/
theorem selectGammaFinalRTN_spec {m L : ℕ}
    (σXSq : Fin L → Fin 16 → ℝ) (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ)
    (hne : ∀ ℓ i, (cScalePlus (ΓW ℓ i)).Nonempty) :
    (∀ ℓ i, selectGammaFinalRTN (σXSq ℓ) (weightBlock W ℓ) (α ℓ) (ΓW ℓ) i ∈
        cScalePlus (ΓW ℓ i)) ∧
      (∀ ℓ i, selectGammaFinalRTN (σXSq ℓ) (weightBlock W ℓ) (α ℓ) (ΓW ℓ) i ∈
        e4m3PosConstellation) ∧
      (∀ ℓ i, IsMinOn (rtnRowScaleLoss (σXSq ℓ) (weightBlock W ℓ) (α ℓ) i)
        (cScalePlus (ΓW ℓ i) : Set ℝ)
        (selectGammaFinalRTN (σXSq ℓ) (weightBlock W ℓ) (α ℓ) (ΓW ℓ) i)) ∧
      IsMinOn (fun Γ : Fin L → Fin m → ℝ ↦
          ∑ ℓ : Fin L, ∑ i : Fin m, rtnRowScaleLoss (σXSq ℓ) (weightBlock W ℓ) (α ℓ) i (Γ ℓ i))
        {Γ | ∀ ℓ i, Γ ℓ i ∈ (cScalePlus (ΓW ℓ i) : Set ℝ)}
        (fun ℓ i ↦ selectGammaFinalRTN (σXSq ℓ) (weightBlock W ℓ) (α ℓ) (ΓW ℓ) i) ∧
      (∀ ℓ i r, rtnQuantizeWeightBlock (σXSq ℓ) (weightBlock W ℓ) (α ℓ) (ΓW ℓ) i r ∈
        fp4Constellation) := by
  have hrow := fun ℓ i ↦
    argminOnCScalePlus_spec (f := rtnRowScaleLoss (σXSq ℓ) (weightBlock W ℓ) (α ℓ) i) (hne ℓ i)
  exact ⟨fun ℓ i ↦ (hrow ℓ i).1, fun ℓ i ↦ (mem_cScalePlus_iff.mp (hrow ℓ i).1).1,
    fun ℓ i ↦ (hrow ℓ i).2, fun Γ hΓ ↦ Finset.sum_le_sum fun ℓ _ ↦
      Finset.sum_le_sum fun i _ ↦ (hrow ℓ i).2 (hΓ ℓ i), fun _ _ _ ↦ qFP4_mem _⟩

/-! ### 4. Algorithm 2 (`nvfp4SIC`) and High-Resolution Randomized SIC Derivation -/

private noncomputable def sicStepFromTop {m L : ℕ} (q : ℝ → ℝ)
    (Y : Matrix (Fin (16 * L)) (Fin m) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ) :
    ℕ → Matrix (Fin (16 * L)) (Fin m) ℝ
  | 0 => Y
  | k + 1 =>
    let Ycur := sicStepFromTop q Y U α ΓW k
    if hk : k < 16 * L then
      let t : Fin (16 * L) := ⟨16 * L - 1 - k, by omega⟩
      let p := (blockEquiv L).symm t
      fun a i ↦ Ycur a i - α p.1 p.2 * U a t *
        (q (Ycur t i / (ΓW p.1 i * α p.1 p.2 * U t t)) * ΓW p.1 i)
    else Ycur

/-- Running residual matrix `Y^{(s)}` (`0 ≤ s ≤ 16 * L`) of Algorithm 2. -/
noncomputable def nvfp4SICState {m L : ℕ} (q : ℝ → ℝ)
    (Y : Matrix (Fin (16 * L)) (Fin m) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ) (s : ℕ) :
    Matrix (Fin (16 * L)) (Fin m) ℝ :=
  sicStepFromTop q Y U α ΓW (16 * L - s)

/-- Algorithm 2: backward successive interference cancellation output
`W_SIC : Matrix (Fin (16 * L)) (Fin m) ℝ` parameterized by scalar quantizer `q : ℝ → ℝ`. -/
noncomputable def nvfp4SIC {m L : ℕ} (q : ℝ → ℝ)
    (Y : Matrix (Fin (16 * L)) (Fin m) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ) :
    Matrix (Fin (16 * L)) (Fin m) ℝ :=
  fun t i ↦
    let p := (blockEquiv L).symm t
    q (nvfp4SICState q Y U α ΓW (t.val + 1) t i / (ΓW p.1 i * α p.1 p.2 * U t t))

/-- Dequantized weight matrix `Ŵ : Matrix (Fin m) (Fin (16 * L)) ℝ` induced by `nvfp4SIC`. -/
noncomputable def nvfp4SICDequant {m L : ℕ} (q : ℝ → ℝ)
    (Y : Matrix (Fin (16 * L)) (Fin m) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ) :
    Matrix (Fin m) (Fin (16 * L)) ℝ :=
  fun i t ↦ ΓW ((blockEquiv L).symm t).1 i * nvfp4SIC q Y U α ΓW t i

/-- Under `q = qFP4`, every entry of `nvfp4SIC` lies in `fp4Constellation`. -/
theorem nvfp4SIC_mem_fp4Constellation {m L : ℕ}
    (Y : Matrix (Fin (16 * L)) (Fin m) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ) (t : Fin (16 * L)) (i : Fin m) :
    nvfp4SIC qFP4 Y U α ΓW t i ∈ fp4Constellation := qFP4_mem _

private theorem smoothingVec_eq_symm {L : ℕ} (α : Fin L → Fin 16 → ℝ) (t : Fin (16 * L)) :
    smoothingVec α t = α ((blockEquiv L).symm t).1 ((blockEquiv L).symm t).2 := by
  have ht : t = blockIdx ((blockEquiv L).symm t).1 ((blockEquiv L).symm t).2 := by
    rw [← blockEquiv_apply, (blockEquiv L).apply_symm_apply]
  conv_lhs => rw [ht]
  exact smoothingVec_blockIdx α _ _

private theorem sicStepFromTop_eq_sub_sum {m L : ℕ} (q : ℝ → ℝ)
    (Y : Matrix (Fin (16 * L)) (Fin m) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ) :
    ∀ {k : ℕ}, k ≤ 16 * L → ∀ (a : Fin (16 * L)) (i : Fin m),
      sicStepFromTop q Y U α ΓW k a i =
        Y a i - ∑ t ∈ Finset.univ.filter (fun t : Fin (16 * L) ↦ 16 * L - k ≤ t.val),
          U a t * smoothingVec α t * nvfp4SICDequant q Y U α ΓW i t
  | 0, _, a, i => by
    have hempty : Finset.univ.filter (fun t : Fin (16 * L) ↦ 16 * L ≤ t.val) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [Nat.sub_zero, hempty]; simp [sicStepFromTop]
  | k + 1, hk, a, i => by
    have hk_lt : k < 16 * L := by omega
    let t₀ : Fin (16 * L) := ⟨16 * L - 1 - k, by omega⟩
    have hidx : 16 * L - (t₀.val + 1) = k := by dsimp [t₀]; omega
    have ih := sicStepFromTop_eq_sub_sum q Y U α ΓW hk_lt.le a i
    have hfilt : Finset.univ.filter (fun t : Fin (16 * L) ↦ 16 * L - (k + 1) ≤ t.val) =
        insert t₀ (Finset.univ.filter (fun t : Fin (16 * L) ↦ 16 * L - k ≤ t.val)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, t₀]; omega
    have hnotmem : t₀ ∉ Finset.univ.filter (fun t : Fin (16 * L) ↦ 16 * L - k ≤ t.val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, t₀]; omega
    simp only [sicStepFromTop, hk_lt, ↓reduceDIte]
    change sicStepFromTop q Y U α ΓW k a i -
        α ((blockEquiv L).symm t₀).1 ((blockEquiv L).symm t₀).2 * U a t₀ *
          (q (sicStepFromTop q Y U α ΓW k t₀ i /
            (ΓW ((blockEquiv L).symm t₀).1 i *
              α ((blockEquiv L).symm t₀).1 ((blockEquiv L).symm t₀).2 * U t₀ t₀)) *
            ΓW ((blockEquiv L).symm t₀).1 i) = _
    have hdeq : q (sicStepFromTop q Y U α ΓW k t₀ i /
          (ΓW ((blockEquiv L).symm t₀).1 i *
            α ((blockEquiv L).symm t₀).1 ((blockEquiv L).symm t₀).2 * U t₀ t₀)) *
          ΓW ((blockEquiv L).symm t₀).1 i =
        nvfp4SICDequant q Y U α ΓW i t₀ := by
      simp only [nvfp4SICDequant, nvfp4SIC, nvfp4SICState, hidx]; ring
    rw [ih, hfilt, Finset.sum_insert hnotmem, hdeq, smoothingVec_eq_symm α t₀]; ring

/-- Running state invariant of `nvfp4SICState` for any `s ≤ 16 * L`. -/
theorem nvfp4SICState_eq {m L : ℕ} (q : ℝ → ℝ)
    (Y : Matrix (Fin (16 * L)) (Fin m) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ) {s : ℕ} (hs : s ≤ 16 * L)
    (a : Fin (16 * L)) (i : Fin m) :
    nvfp4SICState q Y U α ΓW s a i =
      Y a i - ∑ t ∈ Finset.univ.filter (fun t : Fin (16 * L) ↦ s ≤ t.val),
        U a t * smoothingVec α t * nvfp4SICDequant q Y U α ΓW i t := by
  rw [nvfp4SICState, sicStepFromTop_eq_sub_sum q Y U α ΓW (by omega) a i]
  have hsub : 16 * L - (16 * L - s) = s := by omega
  simp [hsub]

/-- Exact final residual identity of Algorithm 2:
`Y^{(0)} = Y - U * smoothingMatrix α * (nvfp4SICDequant q Y U α ΓW)ᵀ`
(`OSFP4_Arxiv_main.tex:1233-1253`). -/
theorem nvfp4SIC_residual_eq {m L : ℕ} (q : ℝ → ℝ)
    (Y : Matrix (Fin (16 * L)) (Fin m) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ) :
    nvfp4SICState q Y U α ΓW 0 =
      Y - U * smoothingMatrix α * (nvfp4SICDequant q Y U α ΓW)ᵀ := by
  ext a i
  rw [nvfp4SICState_eq q Y U α ΓW (Nat.zero_le _) a i]
  have hfilt : Finset.univ.filter (fun t : Fin (16 * L) ↦ 0 ≤ t.val) = Finset.univ := by simp
  rw [hfilt, Matrix.sub_apply, Matrix.mul_apply, smoothingMatrix_def]
  exact congrArg (Y a i - ·) (Finset.sum_congr rfl fun t _ ↦ by simp [Matrix.mul_diagonal])

/-- Exact upper-triangular causal decomposition of `nvfp4SICState` right before step `t`
(`OSFP4_Arxiv_main.tex:1259-1262`). -/
theorem nvfp4SIC_causal_decomp {m L : ℕ} (q : ℝ → ℝ)
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ)
    (hU : U.BlockTriangular id) (hα : ∀ ℓ r, α ℓ r ≠ 0) (t : Fin (16 * L)) (i : Fin m) :
    nvfp4SICState q (U * Wᵀ) U α ΓW (t.val + 1) t i =
      U t t * W i t - ∑ s ∈ Finset.univ.filter (fun s : Fin (16 * L) ↦ t < s),
        U t s * smoothingVec α s *
          (nvfp4SICDequant q (U * Wᵀ) U α ΓW i s - W i s / smoothingVec α s) := by
  rw [nvfp4SICState_eq q (U * Wᵀ) U α ΓW (Nat.succ_le_of_lt t.isLt) t i]
  have hfilt : Finset.univ.filter (fun s : Fin (16 * L) ↦ t.val + 1 ≤ s.val) =
      Finset.univ.filter (fun s : Fin (16 * L) ↦ t < s) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
  rw [hfilt]
  have hy : (U * Wᵀ) t i = U t t * W i t +
      ∑ s ∈ Finset.univ.filter (fun s : Fin (16 * L) ↦ t < s), U t s * W i s := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
    simp only [Matrix.transpose_apply]; congr 1; symm
    refine Finset.sum_subset (fun s hs ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hs).2.ne',
      Finset.mem_univ s⟩) fun s hs hnot ↦ ?_
    rw [hU (lt_of_le_of_ne (not_lt.mp fun hgt ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hgt⟩)) (Finset.mem_erase.mp hs).1), zero_mul]
  have hsum_eq :
      (∑ s ∈ Finset.univ.filter (fun s : Fin (16 * L) ↦ t < s),
          U t s * smoothingVec α s *
            (nvfp4SICDequant q (U * Wᵀ) U α ΓW i s - W i s / smoothingVec α s)) =
        (∑ s ∈ Finset.univ.filter (fun s : Fin (16 * L) ↦ t < s),
          U t s * smoothingVec α s * nvfp4SICDequant q (U * Wᵀ) U α ΓW i s) -
        ∑ s ∈ Finset.univ.filter (fun s : Fin (16 * L) ↦ t < s), U t s * W i s := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hαs : smoothingVec α s ≠ 0 := by rw [smoothingVec_eq_symm]; exact hα _ _
    field_simp [hαs]
  linarith

private theorem phi_nonneg_local (x : ℝ) : 0 ≤ phi x := by
  rw [phi_def]; split_ifs with hx
  · norm_num
  · exact div_nonneg (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

/-- High-resolution randomized SIC dequantized entry evaluated at `Y^{(t)}(t, i) = U(t, t) W(i, t)`
(`OSFP4_Arxiv_main.tex:1250`, `:1261-1266`). -/
noncomputable def sicHighResDequant {m L : ℕ} {Ω : Type*}
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (ΓW : Fin L → Fin m → ℝ) (α : Fin L → Fin 16 → ℝ)
    (Z : Fin L → Fin m → Fin 16 → Ω → ℝ) (ω : Ω) (t : Fin (16 * L)) (i : Fin m) : ℝ :=
  let p := (blockEquiv L).symm t
  let y := (U t t * W i t) / (ΓW p.1 i * α p.1 p.2 * U t t)
  ΓW p.1 i * (y + Real.sqrt (y ^ 2 * phi y) * Z p.1 i p.2 ω)

private theorem sicHighRes_residual_eq {m L : ℕ} {Ω : Type*}
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (ΓW : Fin L → Fin m → ℝ) (α : Fin L → Fin 16 → ℝ) (Z : Fin L → Fin m → Fin 16 → Ω → ℝ)
    (hΓ : ∀ ℓ i, 0 < ΓW ℓ i) (hα : ∀ ℓ r, 0 < α ℓ r) (hU : ∀ t, 0 < U t t)
    (ω : Ω) (t : Fin (16 * L)) (i : Fin m) :
    U t t * W i t - smoothingVec α t * U t t * sicHighResDequant W U ΓW α Z ω t i =
      -(U t t * Real.sqrt ((W i t) ^ 2 * phi (W i t / (ΓW ((blockEquiv L).symm t).1 i *
          α ((blockEquiv L).symm t).1 ((blockEquiv L).symm t).2))) *
        Z ((blockEquiv L).symm t).1 i ((blockEquiv L).symm t).2 ω) := by
  rw [smoothingVec_eq_symm, sicHighResDequant]
  set p := (blockEquiv L).symm t
  have hγ_pos := hΓ p.1 i; have hα_pos := hα p.1 p.2; have hu_pos := hU t
  have hγa_pos : 0 < ΓW p.1 i * α p.1 p.2 := mul_pos hγ_pos hα_pos
  have hy : (U t t * W i t) / (ΓW p.1 i * α p.1 p.2 * U t t) = W i t / (ΓW p.1 i * α p.1 p.2) := by
    field_simp [hγ_pos.ne', hα_pos.ne', hu_pos.ne']
  have hsqrt : ΓW p.1 i * α p.1 p.2 *
      Real.sqrt ((W i t / (ΓW p.1 i * α p.1 p.2)) ^ 2 * phi (W i t / (ΓW p.1 i * α p.1 p.2))) =
      Real.sqrt ((W i t) ^ 2 * phi (W i t / (ΓW p.1 i * α p.1 p.2))) := by
    have hsq_eq : (ΓW p.1 i * α p.1 p.2) ^ 2 *
        ((W i t / (ΓW p.1 i * α p.1 p.2)) ^ 2 * phi (W i t / (ΓW p.1 i * α p.1 p.2))) =
        (W i t) ^ 2 * phi (W i t / (ΓW p.1 i * α p.1 p.2)) := by
      rw [← mul_assoc]; congr 1; field_simp [hγa_pos.ne']
    rw [← hsq_eq, Real.sqrt_mul (sq_nonneg (ΓW p.1 i * α p.1 p.2)), Real.sqrt_sq hγa_pos.le]
  have hmain : α p.1 p.2 * U t t * (ΓW p.1 i * (W i t / (ΓW p.1 i * α p.1 p.2))) = U t t * W i t :=
    by field_simp [hγ_pos.ne', hα_pos.ne']
  change U t t * W i t - α p.1 p.2 * U t t *
      (ΓW p.1 i * ((U t t * W i t) / (ΓW p.1 i * α p.1 p.2 * U t t) +
        Real.sqrt (((U t t * W i t) / (ΓW p.1 i * α p.1 p.2 * U t t)) ^ 2 *
          phi ((U t t * W i t) / (ΓW p.1 i * α p.1 p.2 * U t t))) * Z p.1 i p.2 ω)) = _
  rw [hy]
  calc U t t * W i t - α p.1 p.2 * U t t *
        (ΓW p.1 i * (W i t / (ΓW p.1 i * α p.1 p.2) +
          Real.sqrt ((W i t / (ΓW p.1 i * α p.1 p.2)) ^ 2 *
            phi (W i t / (ΓW p.1 i * α p.1 p.2))) * Z p.1 i p.2 ω))
      = U t t * W i t - α p.1 p.2 * U t t * (ΓW p.1 i * (W i t / (ΓW p.1 i * α p.1 p.2))) -
          U t t * (ΓW p.1 i * α p.1 p.2 *
            Real.sqrt ((W i t / (ΓW p.1 i * α p.1 p.2)) ^ 2 *
              phi (W i t / (ΓW p.1 i * α p.1 p.2)))) * Z p.1 i p.2 ω := by ring
    _ = -(U t t * Real.sqrt ((W i t) ^ 2 * phi (W i t / (ΓW p.1 i * α p.1 p.2))) *
          Z p.1 i p.2 ω) := by rw [hmain, hsqrt]; ring

/-- High-resolution randomized SIC derivation (`\label{derivation:eq:LWSIC}`,
`OSFP4_Arxiv_main.tex:1261-1270`): under independent zero-mean unit-variance `MemLp 2` noise `Z`,
`sicHighResDequant` is unbiased, distinct residuals are uncorrelated, and the expected scaled
squared Frobenius residual equals `lossWSIC k W U ΓW α`. -/
theorem highRes_sic_expected_loss_eq {m L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ)
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (ΓW : Fin L → Fin m → ℝ) (α : Fin L → Fin 16 → ℝ) (Z : Fin L → Fin m → Fin 16 → Ω → ℝ)
    (hΓ : ∀ ℓ i, 0 < ΓW ℓ i) (hα : ∀ ℓ r, 0 < α ℓ r) (hU : ∀ t, 0 < U t t)
    (hLp : ∀ ℓ i r, MemLp (Z ℓ i r) 2 P)
    (hmean : ∀ ℓ i r, ∫ ω, Z ℓ i r ω ∂P = 0) (hvar : ∀ ℓ i r, ∫ ω, (Z ℓ i r ω) ^ 2 ∂P = 1)
    (hindep : iIndepFun (fun q : Fin L × Fin m × Fin 16 ↦ Z q.1 q.2.1 q.2.2) P) :
    (∀ t i, ∫ ω, sicHighResDequant W U ΓW α Z ω t i ∂P = W i t / smoothingVec α t) ∧
      (∀ t i t' i', (t, i) ≠ (t', i') →
        ∫ ω, (U t t * W i t - smoothingVec α t * U t t * sicHighResDequant W U ΓW α Z ω t i) *
            (U t' t' * W i' t' -
              smoothingVec α t' * U t' t' * sicHighResDequant W U ΓW α Z ω t' i') ∂P = 0) ∧
      (k : ℝ) * (∫ ω, ∑ t : Fin (16 * L), ∑ i : Fin m,
          (U t t * W i t - smoothingVec α t * U t t * sicHighResDequant W U ΓW α Z ω t i) ^ 2 ∂P) =
        lossWSIC k W U ΓW α := by
  have hint1 : ∀ ℓ i r, Integrable (Z ℓ i r) P := fun ℓ i r ↦ (hLp ℓ i r).integrable one_le_two
  have hint2 : ∀ ℓ i r, Integrable (fun ω ↦ (Z ℓ i r ω) ^ 2) P := fun ℓ i r ↦
    (hLp ℓ i r).integrable_sq
  refine ⟨fun t i ↦ ?_, fun t i t' i' hne ↦ ?_, ?_⟩
  · rw [smoothingVec_eq_symm]; dsimp only [sicHighResDequant]
    set p := (blockEquiv L).symm t; set y := (U t t * W i t) / (ΓW p.1 i * α p.1 p.2 * U t t)
    have hfun : (fun ω ↦ ΓW p.1 i * (y + Real.sqrt (y ^ 2 * phi y) * Z p.1 i p.2 ω)) =
        fun ω ↦ ΓW p.1 i * y + (ΓW p.1 i * Real.sqrt (y ^ 2 * phi y)) * Z p.1 i p.2 ω :=
      funext fun ω ↦ by ring
    rw [hfun, integral_add (integrable_const _) ((hint1 p.1 i p.2).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hmean, mul_zero, add_zero]
    dsimp [y]; field_simp [(hΓ p.1 i).ne', (hα p.1 p.2).ne', (hU t).ne']
  · simp only [sicHighRes_residual_eq W U ΓW α Z hΓ hα hU]
    set p := (blockEquiv L).symm t; set p' := (blockEquiv L).symm t'
    have hp_ne : (p.1, i, p.2) ≠ (p'.1, i', p'.2) := fun heq ↦ by
      rcases Prod.mk.inj heq with ⟨h1, h2⟩; rcases Prod.mk.inj h2 with ⟨hi_eq, h3⟩
      exact hne (Prod.ext ((blockEquiv L).symm.injective (Prod.ext h1 h3)) hi_eq)
    let c₁ := U t t * Real.sqrt ((W i t) ^ 2 * phi (W i t / (ΓW p.1 i * α p.1 p.2)))
    let c₂ := U t' t' * Real.sqrt ((W i' t') ^ 2 * phi (W i' t' / (ΓW p'.1 i' * α p'.1 p'.2)))
    have hrew : (fun ω ↦ -(c₁ * Z p.1 i p.2 ω) * -(c₂ * Z p'.1 i' p'.2 ω)) =
        fun ω ↦ (c₁ * c₂) * (Z p.1 i p.2 ω * Z p'.1 i' p'.2 ω) := funext fun ω ↦ by ring
    change ∫ ω, -(c₁ * Z p.1 i p.2 ω) * -(c₂ * Z p'.1 i' p'.2 ω) ∂P = 0
    rw [hrew, integral_const_mul,
      (hindep.indepFun hp_ne).integral_fun_mul_eq_mul_integral
        (hint1 p.1 i p.2).aestronglyMeasurable (hint1 p'.1 i' p'.2).aestronglyMeasurable,
      hmean, zero_mul, mul_zero]
  · have hsq : ∀ ω (t : Fin (16 * L)) (i : Fin m),
        (U t t * W i t - smoothingVec α t * U t t * sicHighResDequant W U ΓW α Z ω t i) ^ 2 =
          (U t t) ^ 2 * (W i t) ^ 2 *
            phi (W i t / (ΓW ((blockEquiv L).symm t).1 i *
              α ((blockEquiv L).symm t).1 ((blockEquiv L).symm t).2)) *
            (Z ((blockEquiv L).symm t).1 i ((blockEquiv L).symm t).2 ω) ^ 2 := fun ω t i ↦ by
      rw [sicHighRes_residual_eq W U ΓW α Z hΓ hα hU ω t i]
      set p := (blockEquiv L).symm t
      have hnonneg : 0 ≤ (W i t) ^ 2 * phi (W i t / (ΓW p.1 i * α p.1 p.2)) :=
        mul_nonneg (sq_nonneg _) (phi_nonneg_local _)
      calc (-(U t t * Real.sqrt ((W i t) ^ 2 * phi (W i t / (ΓW p.1 i * α p.1 p.2))) *
              Z p.1 i p.2 ω)) ^ 2
          = (U t t) ^ 2 * (Real.sqrt ((W i t) ^ 2 * phi (W i t / (ΓW p.1 i * α p.1 p.2)))) ^ 2 *
              (Z p.1 i p.2 ω) ^ 2 := by ring
        _ = (U t t) ^ 2 * (W i t) ^ 2 * phi (W i t / (ΓW p.1 i * α p.1 p.2)) *
              (Z p.1 i p.2 ω) ^ 2 := by rw [Real.sq_sqrt hnonneg]; ring
    simp only [hsq]
    rw [integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun i _ ↦ (hint2 _ i _).const_mul _]
    have hinner : ∀ t : Fin (16 * L),
        (∫ ω, ∑ i : Fin m, (U t t) ^ 2 * (W i t) ^ 2 *
            phi (W i t / (ΓW ((blockEquiv L).symm t).1 i *
              α ((blockEquiv L).symm t).1 ((blockEquiv L).symm t).2)) *
            (Z ((blockEquiv L).symm t).1 i ((blockEquiv L).symm t).2 ω) ^ 2 ∂P) =
          (U t t) ^ 2 * ∑ i : Fin m, (W i t) ^ 2 *
            phi (W i t / (ΓW ((blockEquiv L).symm t).1 i *
              α ((blockEquiv L).symm t).1 ((blockEquiv L).symm t).2)) := fun t ↦ by
      rw [integral_finsetSum _ fun i _ ↦ (hint2 _ i _).const_mul _, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hvar, mul_one, mul_assoc]
    simp only [hinner]
    rw [← (blockEquiv L).sum_comp, Fintype.sum_prod_type, Finset.mul_sum, lossWSIC_def]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [lossWSICBlock_def]; congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by simp [choleskyBlockDiag_apply, weightBlock_apply]

/-! ### 5. Algorithm 1 (`nvfp4SICWithE4M3Opt`) and Intra-Block Causal Cancellation -/

/-- Diagonal `16 × 16` block `U(I_ℓ, I_ℓ)` of `U` in Algorithm 1 (`OSFP4_Arxiv_main.tex:542`). -/
def uBlock {L : ℕ} (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ) (ℓ : Fin L) :
    Matrix (Fin 16) (Fin 16) ℝ := fun a b ↦ U (blockIdx ℓ a) (blockIdx ℓ b)

@[simp]
theorem uBlock_apply {L : ℕ} (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ) (ℓ : Fin L)
    (a b : Fin 16) : uBlock U ℓ a b = U (blockIdx ℓ a) (blockIdx ℓ b) := by rfl

/-- Off-diagonal causal block `U_block - diag(U_block)` in Algorithm 1
(`OSFP4_Arxiv_main.tex:543`). -/
def uBlockCausal {L : ℕ} (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ) (ℓ : Fin L) :
    Matrix (Fin 16) (Fin 16) ℝ := uBlock U ℓ - Matrix.diagonal (Matrix.diag (uBlock U ℓ))

/-- Blockwise approximated quantizer input `Y_block - U_block^causal W_ℓᵀ` in Algorithm 1
(`OSFP4_Arxiv_main.tex:545`). -/
def yBlockApprox {m L : ℕ} (Ycur : Matrix (Fin (16 * L)) (Fin m) ℝ)
    (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ) (W : Matrix (Fin m) (Fin (16 * L)) ℝ)
    (ℓ : Fin L) : Matrix (Fin 16) (Fin m) ℝ :=
  Matrix.of (fun a i ↦ Ycur (blockIdx ℓ a) i) - uBlockCausal U ℓ * (weightBlock W ℓ)ᵀ

/-- Row-wise E4M3 scale objective minimized on line 547 of Algorithm 1. -/
noncomputable def sicBlockScaleLoss {m : ℕ} (yApprox : Matrix (Fin 16) (Fin m) ℝ)
    (uBlk : Matrix (Fin 16) (Fin 16) ℝ) (αℓ : Fin 16 → ℝ) (i : Fin m) (γ : ℝ) : ℝ :=
  ∑ a : Fin 16,
    (yApprox a i - γ * αℓ a * uBlk a a * qFP4 (yApprox a i / (γ * αℓ a * uBlk a a))) ^ 2

private noncomputable def alg1InnerStep {m L : ℕ} (Ycur : Matrix (Fin (16 * L)) (Fin m) ℝ)
    (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ) (ℓ : Fin L) (αℓ : Fin 16 → ℝ)
    (γFinal : Fin m → ℝ) : ℕ → Matrix (Fin (16 * L)) (Fin m) ℝ
  | 0 => Ycur
  | k + 1 =>
    let Yc := alg1InnerStep Ycur U ℓ αℓ γFinal k
    if hk : k < 16 then
      let r : Fin 16 := ⟨15 - k, by omega⟩
      let t := blockIdx ℓ r
      fun a i ↦ Yc a i - αℓ r * U a t * (qFP4 (Yc t i / (γFinal i * αℓ r * U t t)) * γFinal i)
    else Yc

private noncomputable def alg1OuterState {m L : ℕ}
    (Y : Matrix (Fin (16 * L)) (Fin m) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ) :
    ℕ → Matrix (Fin (16 * L)) (Fin m) ℝ
  | 0 => Y
  | b + 1 =>
    let Ycur := alg1OuterState Y U W α ΓW b
    if hb : b < L then
      let ℓ : Fin L := ⟨L - 1 - b, by omega⟩
      let γFinal : Fin m → ℝ := fun i ↦
        argminOnCScalePlus (sicBlockScaleLoss (yBlockApprox Ycur U W ℓ) (uBlock U ℓ) (α ℓ) i)
          (ΓW ℓ i)
      alg1InnerStep Ycur U ℓ (α ℓ) γFinal 16
    else Ycur

/-- Running residual matrix `Y^{(16 ℓ)}` at the start of block `ℓ` in Algorithm 1. -/
noncomputable def alg1BlockStartState {m L : ℕ}
    (Y : Matrix (Fin (16 * L)) (Fin m) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ)
    (ℓ : Fin L) : Matrix (Fin (16 * L)) (Fin m) ℝ :=
  alg1OuterState Y U W α ΓW (L - 1 - ℓ.val)

/-- Algorithm 1: blockwise SIC with E4M3 scale
optimization, returning `(W_SIC, Γ_final)`. -/
noncomputable def nvfp4SICWithE4M3Opt {m L : ℕ}
    (Y : Matrix (Fin (16 * L)) (Fin m) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ) :
    Matrix (Fin (16 * L)) (Fin m) ℝ × (Fin L → Fin m → ℝ) :=
  let ΓFinal : Fin L → Fin m → ℝ := fun ℓ i ↦
    argminOnCScalePlus
      (sicBlockScaleLoss (yBlockApprox (alg1BlockStartState Y U W α ΓW ℓ) U W ℓ)
        (uBlock U ℓ) (α ℓ) i) (ΓW ℓ i)
  let WSIC : Matrix (Fin (16 * L)) (Fin m) ℝ := fun t i ↦
    let p := (blockEquiv L).symm t
    let Yinner := alg1InnerStep (alg1BlockStartState Y U W α ΓW p.1) U p.1 (α p.1)
      (ΓFinal p.1) (15 - p.2.val)
    qFP4 (Yinner t i / (ΓFinal p.1 i * α p.1 p.2 * U t t))
  (WSIC, ΓFinal)

/-- Dequantized weight matrix `Ŵ : Matrix (Fin m) (Fin (16 * L)) ℝ` produced by Algorithm 1. -/
noncomputable def nvfp4SICOptDequant {m L : ℕ}
    (Y : Matrix (Fin (16 * L)) (Fin m) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ) :
    Matrix (Fin m) (Fin (16 * L)) ℝ :=
  let out := nvfp4SICWithE4M3Opt Y U W α ΓW
  fun i t ↦ out.2 ((blockEquiv L).symm t).1 i * out.1 t i

/-- Constellation membership and blockwise E4M3 scale optimality of `nvfp4SICWithE4M3Opt`
(`OSFP4_Arxiv_main.tex:546-552`). -/
theorem nvfp4SICWithE4M3Opt_spec {m L : ℕ}
    (Y : Matrix (Fin (16 * L)) (Fin m) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ)
    (hne : ∀ ℓ i, (cScalePlus (ΓW ℓ i)).Nonempty) :
    let out := nvfp4SICWithE4M3Opt Y U W α ΓW
    (∀ t i, out.1 t i ∈ fp4Constellation) ∧
      (∀ ℓ i, out.2 ℓ i ∈ cScalePlus (ΓW ℓ i)) ∧
      (∀ ℓ i, out.2 ℓ i ∈ e4m3PosConstellation) ∧
      (∀ ℓ i, IsMinOn
        (sicBlockScaleLoss (yBlockApprox (alg1BlockStartState Y U W α ΓW ℓ) U W ℓ)
          (uBlock U ℓ) (α ℓ) i)
        (cScalePlus (ΓW ℓ i) : Set ℝ) (out.2 ℓ i)) := by
  dsimp only [nvfp4SICWithE4M3Opt]
  have hmin := fun ℓ i ↦ argminOnCScalePlus_spec
    (f := sicBlockScaleLoss (yBlockApprox (alg1BlockStartState Y U W α ΓW ℓ) U W ℓ)
      (uBlock U ℓ) (α ℓ) i) (hne ℓ i)
  exact ⟨fun _ _ ↦ qFP4_mem _, fun ℓ i ↦ (hmin ℓ i).1,
    fun ℓ i ↦ (mem_cScalePlus_iff.mp (hmin ℓ i).1).1, fun ℓ i ↦ (hmin ℓ i).2⟩

/-- Strict upper-triangularity of `uBlockCausal U ℓ` whenever `U.BlockTriangular id`
(`OSFP4_Arxiv_main.tex:543`). -/
theorem uBlockCausal_strictlyUpperTriangular {L : ℕ}
    {U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ} (hU : U.BlockTriangular id)
    (ℓ : Fin L) {a b : Fin 16} (hba : b ≤ a) : uBlockCausal U ℓ a b = 0 := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simp [uBlockCausal]
  · have hlt' : blockIdx ℓ b < blockIdx ℓ a := by simp only [Fin.lt_def, val_blockIdx]; omega
    simp [uBlockCausal, uBlock, hlt.ne', hU hlt']

private theorem alg1InnerStep_eq_sub_sum {m L : ℕ}
    (Y : Matrix (Fin (16 * L)) (Fin m) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ)
    (ℓ : Fin L) :
    let Ystart := alg1BlockStartState Y U W α ΓW ℓ
    let γF := (nvfp4SICWithE4M3Opt Y U W α ΓW).2 ℓ
    ∀ {k : ℕ}, k ≤ 16 → ∀ (a : Fin (16 * L)) (i : Fin m),
      alg1InnerStep Ystart U ℓ (α ℓ) γF k a i =
        Ystart a i - ∑ r ∈ Finset.univ.filter (fun r : Fin 16 ↦ 16 - k ≤ r.val),
          U a (blockIdx ℓ r) * smoothingVec α (blockIdx ℓ r) *
            nvfp4SICOptDequant Y U W α ΓW i (blockIdx ℓ r) := by
  intro Ystart γF k hk a i
  induction k with
  | zero =>
    have hempty : Finset.univ.filter (fun r : Fin 16 ↦ 16 ≤ r.val) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [Nat.sub_zero, hempty]; simp [alg1InnerStep]
  | succ k ih =>
    have hk_lt : k < 16 := by omega
    let r₀ : Fin 16 := ⟨15 - k, by omega⟩
    have hr₀_sub : 15 - r₀.val = k := by dsimp [r₀]; omega
    have hfilt : Finset.univ.filter (fun r : Fin 16 ↦ 16 - (k + 1) ≤ r.val) =
        insert r₀ (Finset.univ.filter (fun r : Fin 16 ↦ 16 - k ≤ r.val)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, r₀]; omega
    have hnotmem : r₀ ∉ Finset.univ.filter (fun r : Fin 16 ↦ 16 - k ≤ r.val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, r₀]; omega
    simp only [alg1InnerStep, hk_lt, ↓reduceDIte]
    change alg1InnerStep Ystart U ℓ (α ℓ) γF k a i -
        α ℓ r₀ * U a (blockIdx ℓ r₀) *
          (qFP4 (alg1InnerStep Ystart U ℓ (α ℓ) γF k (blockIdx ℓ r₀) i /
            (γF i * α ℓ r₀ * U (blockIdx ℓ r₀) (blockIdx ℓ r₀))) * γF i) = _
    have hdeq : qFP4 (alg1InnerStep Ystart U ℓ (α ℓ) γF k (blockIdx ℓ r₀) i /
          (γF i * α ℓ r₀ * U (blockIdx ℓ r₀) (blockIdx ℓ r₀))) * γF i =
        nvfp4SICOptDequant Y U W α ΓW i (blockIdx ℓ r₀) := by
      simp only [nvfp4SICOptDequant, nvfp4SICWithE4M3Opt, blockEquiv_symm_blockIdx, Ystart, γF,
        hr₀_sub]; ring
    rw [ih hk_lt.le, hfilt, Finset.sum_insert hnotmem, hdeq, smoothingVec_blockIdx]; ring

private theorem alg1OuterState_eq_sub_sum {m L : ℕ}
    (Y : Matrix (Fin (16 * L)) (Fin m) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ) :
    ∀ {b : ℕ}, b ≤ L → ∀ (a : Fin (16 * L)) (i : Fin m),
      alg1OuterState Y U W α ΓW b a i =
        Y a i - ∑ s ∈ Finset.univ.filter (fun s : Fin (16 * L) ↦ 16 * (L - b) ≤ s.val),
          U a s * smoothingVec α s * nvfp4SICOptDequant Y U W α ΓW i s
  | 0, _, a, i => by
    have hempty : Finset.univ.filter (fun s : Fin (16 * L) ↦ 16 * L ≤ s.val) = ∅ := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [Nat.sub_zero, hempty]; simp [alg1OuterState]
  | b + 1, hb, a, i => by
    have hb_lt : b < L := by omega
    let ℓ₀ : Fin L := ⟨L - 1 - b, by omega⟩
    have hb_eq : L - 1 - ℓ₀.val = b := by dsimp [ℓ₀]; omega
    have ih := alg1OuterState_eq_sub_sum Y U W α ΓW hb_lt.le a i
    have hbeq : alg1OuterState Y U W α ΓW b = alg1BlockStartState Y U W α ΓW ℓ₀ := by
      simp [alg1BlockStartState, hb_eq]
    have hstep : alg1OuterState Y U W α ΓW (b + 1) =
        alg1InnerStep (alg1BlockStartState Y U W α ΓW ℓ₀) U ℓ₀ (α ℓ₀)
          ((nvfp4SICWithE4M3Opt Y U W α ΓW).2 ℓ₀) 16 := by
      rw [alg1OuterState]; simp only [hb_lt, ↓reduceDIte]
      change alg1InnerStep (alg1OuterState Y U W α ΓW b) U ℓ₀ (α ℓ₀)
          (fun i' ↦ argminOnCScalePlus
            (sicBlockScaleLoss (yBlockApprox (alg1OuterState Y U W α ΓW b) U W ℓ₀)
              (uBlock U ℓ₀) (α ℓ₀) i') (ΓW ℓ₀ i')) 16 = _
      rw [hbeq]; rfl
    rw [hbeq] at ih
    rw [hstep, alg1InnerStep_eq_sub_sum Y U W α ΓW ℓ₀ (le_rfl : 16 ≤ 16) a i, ih]
    have h16 : Finset.univ.filter (fun r : Fin 16 ↦ 16 - 16 ≤ r.val) = Finset.univ := by simp
    rw [h16]
    have hsplit :
        (∑ s ∈ Finset.univ.filter (fun s : Fin (16 * L) ↦ 16 * (L - (b + 1)) ≤ s.val),
            U a s * smoothingVec α s * nvfp4SICOptDequant Y U W α ΓW i s) =
          (∑ s ∈ Finset.univ.filter (fun s : Fin (16 * L) ↦ 16 * (L - b) ≤ s.val),
            U a s * smoothingVec α s * nvfp4SICOptDequant Y U W α ΓW i s) +
          ∑ r : Fin 16, U a (blockIdx ℓ₀ r) * smoothingVec α (blockIdx ℓ₀ r) *
            nvfp4SICOptDequant Y U W α ΓW i (blockIdx ℓ₀ r) := by
      have hdisj : Disjoint (Finset.univ.filter (fun s : Fin (16 * L) ↦ 16 * (L - b) ≤ s.val))
          (Finset.univ.image (blockIdx ℓ₀)) := by
        rw [Finset.disjoint_left]; intro s hs1 hs2
        rcases Finset.mem_image.mp hs2 with ⟨r, _, rfl⟩
        have hs1' := (Finset.mem_filter.mp hs1).2; simp only [val_blockIdx, ℓ₀] at hs1'; omega
      have hunion : Finset.univ.filter (fun s : Fin (16 * L) ↦ 16 * (L - (b + 1)) ≤ s.val) =
          Finset.univ.filter (fun s : Fin (16 * L) ↦ 16 * (L - b) ≤ s.val) ∪
            Finset.univ.image (blockIdx ℓ₀) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image]
        refine ⟨fun hs ↦ ?_, ?_⟩
        · by_cases hhi : 16 * (L - b) ≤ s.val
          · exact Or.inl hhi
          · exact Or.inr ⟨⟨s.val % 16, by omega⟩, by ext; simp [val_blockIdx, ℓ₀]; omega⟩
        · rintro (hs | ⟨r, rfl⟩)
          · omega
          · simp only [val_blockIdx, ℓ₀]; omega
      rw [hunion, Finset.sum_union hdisj, Finset.sum_image]
      intro r₁ _ r₂ _ heq
      have hv := congrArg Fin.val heq; simp only [val_blockIdx] at hv; ext; omega
    linarith

/-- Intra-block causal cancellation identity of Algorithm 1 (`OSFP4_Arxiv_main.tex:545`): when `U`
is upper triangular (`U.BlockTriangular id`), `Y = U * Wᵀ`, and `∀ ℓ' r', α ℓ' r' ≠ 0`,
`yBlockApprox` at the start of block `ℓ` cancels all intra-block future columns `a < b ≤ 15`
exact-by-construction. -/
theorem nvfp4SICWithE4M3Opt_yApprox_eq {m L : ℕ}
    (W : Matrix (Fin m) (Fin (16 * L)) ℝ) (U : Matrix (Fin (16 * L)) (Fin (16 * L)) ℝ)
    (α : Fin L → Fin 16 → ℝ) (ΓW : Fin L → Fin m → ℝ)
    (hU : U.BlockTriangular id) (hα : ∀ ℓ' r', α ℓ' r' ≠ 0)
    (ℓ : Fin L) (a : Fin 16) (i : Fin m) :
    yBlockApprox (alg1BlockStartState (U * Wᵀ) U W α ΓW ℓ) U W ℓ a i =
      uBlock U ℓ a a * weightBlock W ℓ i a -
        ∑ s ∈ Finset.univ.filter (fun s : Fin (16 * L) ↦ blockIdx ℓ 15 < s),
          U (blockIdx ℓ a) s * smoothingVec α s *
            (nvfp4SICOptDequant (U * Wᵀ) U W α ΓW i s - W i s / smoothingVec α s) := by
  have hstart := alg1OuterState_eq_sub_sum (U * Wᵀ) U W α ΓW
    (by omega : L - 1 - ℓ.val ≤ L) (blockIdx ℓ a) i
  have hfilt_gt : Finset.univ.filter
        (fun s : Fin (16 * L) ↦ 16 * (L - (L - 1 - ℓ.val)) ≤ s.val) =
      Finset.univ.filter (fun s : Fin (16 * L) ↦ blockIdx ℓ 15 < s) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, val_blockIdx]; omega
  rw [hfilt_gt] at hstart
  have hcausal : (uBlockCausal U ℓ * (weightBlock W ℓ)ᵀ) a i =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (16 * L) ↦ blockIdx ℓ a < s ∧ s ≤ blockIdx ℓ 15),
        U (blockIdx ℓ a) s * W i s := by
    rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun b : Fin 16 ↦ a < b)]
    have hzero : (∑ b ∈ Finset.univ.filter (fun b : Fin 16 ↦ ¬a < b),
        uBlockCausal U ℓ a b * (weightBlock W ℓ)ᵀ b i) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        rw [uBlockCausal_strictlyUpperTriangular hU ℓ (not_lt.mp (Finset.mem_filter.mp hb).2),
          zero_mul]
    rw [hzero, add_zero]
    have himg : Finset.univ.filter (fun s : Fin (16 * L) ↦ blockIdx ℓ a < s ∧ s ≤ blockIdx ℓ 15) =
        (Finset.univ.filter (fun b : Fin 16 ↦ a < b)).image (blockIdx ℓ) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.lt_def,
        Fin.le_def, val_blockIdx]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨s.val % 16, by omega⟩, by dsimp; omega, by ext; simp; omega⟩, ?_⟩
      rintro ⟨b, hb, rfl⟩; simp only [val_blockIdx]; omega
    rw [himg, Finset.sum_image]
    · exact Finset.sum_congr rfl fun b hb ↦ by
        simp [uBlockCausal, uBlock, (Finset.mem_filter.mp hb).2.ne]
    · intro b₁ _ b₂ _ heq
      have hv := congrArg Fin.val heq; simp only [val_blockIdx] at hv; ext; omega
  have hy_split : (U * Wᵀ) (blockIdx ℓ a) i =
      uBlock U ℓ a a * weightBlock W ℓ i a +
        (∑ s ∈ Finset.univ.filter (fun s : Fin (16 * L) ↦ blockIdx ℓ a < s ∧ s ≤ blockIdx ℓ 15),
          U (blockIdx ℓ a) s * W i s) +
        ∑ s ∈ Finset.univ.filter (fun s : Fin (16 * L) ↦ blockIdx ℓ 15 < s),
          U (blockIdx ℓ a) s * W i s := by
    rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : Fin (16 * L) ↦ blockIdx ℓ 15 < s)]
    have hlow : (∑ s ∈ Finset.univ.filter (fun s : Fin (16 * L) ↦ ¬blockIdx ℓ 15 < s),
        U (blockIdx ℓ a) s * Wᵀ s i) =
        uBlock U ℓ a a * weightBlock W ℓ i a +
          ∑ s ∈ Finset.univ.filter (fun s : Fin (16 * L) ↦ blockIdx ℓ a < s ∧ s ≤ blockIdx ℓ 15),
            U (blockIdx ℓ a) s * W i s := by
      have hmem_a : blockIdx ℓ a ∈
          Finset.univ.filter (fun s : Fin (16 * L) ↦ ¬blockIdx ℓ 15 < s) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, val_blockIdx]; omega
      rw [← Finset.add_sum_erase _ _ hmem_a]
      simp only [Matrix.transpose_apply, uBlock, weightBlock_apply]; congr 1; symm
      refine Finset.sum_subset (fun s hs ↦ ?_) fun s hs hnot ↦ ?_
      · rcases (Finset.mem_filter.mp hs).2 with ⟨hgt, hle⟩
        exact Finset.mem_erase.mpr ⟨hgt.ne', Finset.mem_filter.mpr ⟨Finset.mem_univ s,
          not_lt.mpr hle⟩⟩
      · rcases Finset.mem_erase.mp hs with ⟨hne, hle15⟩
        rw [hU (lt_of_le_of_ne (not_lt.mp fun hgt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ s,
          hgt, not_lt.mp (Finset.mem_filter.mp hle15).2⟩)) hne), zero_mul]
    rw [hlow]; simp only [Matrix.transpose_apply]; ring
  have htail :
      (∑ s ∈ Finset.univ.filter (fun s : Fin (16 * L) ↦ blockIdx ℓ 15 < s),
          U (blockIdx ℓ a) s * smoothingVec α s *
            (nvfp4SICOptDequant (U * Wᵀ) U W α ΓW i s - W i s / smoothingVec α s)) =
        (∑ s ∈ Finset.univ.filter (fun s : Fin (16 * L) ↦ blockIdx ℓ 15 < s),
          U (blockIdx ℓ a) s * smoothingVec α s * nvfp4SICOptDequant (U * Wᵀ) U W α ΓW i s) -
        ∑ s ∈ Finset.univ.filter (fun s : Fin (16 * L) ↦ blockIdx ℓ 15 < s),
          U (blockIdx ℓ a) s * W i s := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hαs : smoothingVec α s ≠ 0 := by rw [smoothingVec_eq_symm]; exact hα _ _
    field_simp [hαs]
  have hy_app : yBlockApprox (alg1BlockStartState (U * Wᵀ) U W α ΓW ℓ) U W ℓ a i =
      alg1OuterState (U * Wᵀ) U W α ΓW (L - 1 - ℓ.val) (blockIdx ℓ a) i -
        (uBlockCausal U ℓ * (weightBlock W ℓ)ᵀ) a i := by simp [yBlockApprox, alg1BlockStartState]
  linarith

/-! ### 6. Joint Non-Vacuous End-to-End OSFP4 Pipeline Instantiation -/

/-- Explicit non-degenerate weight matrix (`m = 2`, `L = 1`) with distinct nonzero magnitudes. -/
noncomputable def exampleW : Matrix (Fin 2) (Fin (16 * 1)) ℝ :=
  fun i t ↦ ((i.val + 1 : ℝ) * (t.val + 1 : ℝ)) / 4

/-- Explicit non-degenerate calibration activation matrix (`L = 1`, `k = 2`). -/
noncomputable def exampleX : Matrix (Fin (16 * 1)) (Fin 2) ℝ :=
  fun t j ↦ ((j.val + 1 : ℝ) * (t.val + 1 : ℝ)) / 8

/-- Explicit non-diagonal upper-triangular Cholesky factor `U` with unit diagonal (`U(t,t) = 1`). -/
def exampleU : Matrix (Fin (16 * 1)) (Fin (16 * 1)) ℝ := fun s t ↦ if s ≤ t then 1 else 0

/-- Explicit positive smoothing vector (`α = 1`). -/
def exampleAlpha : Fin 1 → Fin 16 → ℝ := fun _ _ ↦ 1

/-- Explicit continuous weight scale guess (`Γ_W(0) = 1`, `Γ_W(1) = 2`). -/
def exampleGammaW : Fin 1 → Fin 2 → ℝ := fun _ i ↦ if i.val = 0 then 1 else 2

/-- Explicit activation absmax-to-6 quantized block on `A X`. -/
noncomputable def exampleActQuantBlock : Matrix (Fin 16) (Fin 2) ℝ :=
  fun r j ↦ qFP4 ((exampleAlpha 0 r * actBlock exampleX 0 r j) /
    absmaxActScaleInit (1 / 1000) (actBlock exampleX 0) j)

/-- Joint non-vacuous end-to-end verification on `(exampleW, exampleX, exampleU, exampleAlpha,
exampleGammaW)`: all standing hypotheses hold simultaneously and all four OSFP4 quantization
configurations produce valid `fp4Constellation` codes and positive `e4m3PosConstellation` scales. -/
theorem osfp4_joint_pipeline_nonvacuous :
    exampleW ≠ 0 ∧ exampleX ≠ 0 ∧ exampleW 0 0 ≠ exampleW 1 1 ∧ exampleX 0 0 ≠ exampleX 1 1 ∧
      (∀ ℓ i, (cScalePlus (exampleGammaW ℓ i)).Nonempty) ∧
      (∀ ℓ r, 0 < exampleAlpha ℓ r) ∧
      exampleU.BlockTriangular id ∧ (∀ t, 0 < exampleU t t) ∧
      (∀ ℓ i, selectGammaFinalRTN (sigmaXBlockSq (actBlock exampleX ℓ))
          (weightBlock exampleW ℓ) (exampleAlpha ℓ) (exampleGammaW ℓ) i ∈ e4m3PosConstellation) ∧
      (∀ ℓ i r, rtnQuantizeWeightBlock (sigmaXBlockSq (actBlock exampleX ℓ))
          (weightBlock exampleW ℓ) (exampleAlpha ℓ) (exampleGammaW ℓ) i r ∈ fp4Constellation) ∧
      (∀ t i, (nvfp4SICWithE4M3Opt (exampleU * exampleWᵀ) exampleU exampleW
          exampleAlpha exampleGammaW).1 t i ∈ fp4Constellation) ∧
      (∀ ℓ i, (nvfp4SICWithE4M3Opt (exampleU * exampleWᵀ) exampleU exampleW
          exampleAlpha exampleGammaW).2 ℓ i ∈ e4m3PosConstellation) ∧
      (∀ t i, nvfp4SIC qFP4 (exampleU * exampleWᵀ) exampleU exampleAlpha
          (nvfp4SICWithE4M3Opt (exampleU * exampleWᵀ) exampleU exampleW
            exampleAlpha exampleGammaW).2 t i ∈ fp4Constellation) ∧
      (∀ r j, exampleActQuantBlock r j ∈ fp4Constellation) := by
  have hW_ne : exampleW ≠ 0 := fun h ↦ by
    have h00 : exampleW 0 0 = 0 := by rw [h]; rfl
    norm_num [exampleW] at h00
  have hX_ne : exampleX ≠ 0 := fun h ↦ by
    have h00 : exampleX 0 0 = 0 := by rw [h]; rfl
    norm_num [exampleX] at h00
  have hne : ∀ ℓ i, (cScalePlus (exampleGammaW ℓ i)).Nonempty := fun ℓ i ↦ by
    fin_cases i <;> exact cScalePlus_nonempty (by norm_num [exampleGammaW])
      (by norm_num [exampleGammaW])
  have hU_tri : exampleU.BlockTriangular id := fun s t hts ↦ by
    change t < s at hts; simp [exampleU, not_le.mpr hts]
  have hrtn := selectGammaFinalRTN_spec (fun ℓ ↦ sigmaXBlockSq (actBlock exampleX ℓ))
    exampleW exampleAlpha exampleGammaW hne
  have hsic := nvfp4SICWithE4M3Opt_spec (exampleU * exampleWᵀ) exampleU exampleW
    exampleAlpha exampleGammaW hne
  exact ⟨hW_ne, hX_ne, by norm_num [exampleW], by norm_num [exampleX], hne,
    fun _ _ ↦ by norm_num [exampleAlpha], hU_tri, fun t ↦ by simp [exampleU],
    hrtn.2.1, hrtn.2.2.2.2, hsic.1, hsic.2.2.1,
    fun t i ↦ nvfp4SIC_mem_fp4Constellation _ _ _ _ t i, fun _ _ ↦ qFP4_mem _⟩

end Papers.arxiv_2610_08231
