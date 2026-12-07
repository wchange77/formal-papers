module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Evangelista, Elena Morotti, Elena
   Loli Piccolomini, James Nagy, "Ambiguity in solving imaging inverse problems with deep
   learning based operators", arXiv:2305.19774 (v1), https://arxiv.org/abs/2305.19774. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19774.TradeOff

/-!
# Stabilized and Filtered Neural Network Reconstructors

This module formalizes Section 4 of `arXiv:2305.19774v1`:

1. **General `δ`-stabilizers and composite bounds** (`stabilizers.tex`, Definition 4.1
   `\label{def:stabilizers}`, Equation (11), and Proposition 4.2, Equation (12)):
   totalization guards (`stabilizerStabilityConstant_of_nonpos`,
   `stabilizerStabilityConstantEReal`), minimality
   `isLeast_hasStabilizerConstant_stabilizerStabilityConstant`, and the composite bounds
   `stabilityConstant_stabilizedReconstructor_le`,
   `stabilityConstant_stabilizedReconstructor_lt_of_isDeltaStabilizer`, and
   `stabilityConstant_stabilizedReconstructor_le_of_gammaLocalLipConst`.
2. **Model-based iterative StNN pre-processors** (`stabilizers.tex`, Section 4.1,
   `\eqref{eq:iterative_algorithm}`, Equations (13)–(14)):
   `iterativeTrajectory`, `iterativeStabilizer`, `stnnReconstructor`, with contraction stability
   (`norm_iterativeStabilizer_sub_le`, `hasStabilizerConstant_iterativeStabilizer`,
   `isDeltaStabilizer_iterativeStabilizer`). (Tikhonov and CGLS stabilizers live in
   `Papers/arxiv_2305_19774/TikhonovCGLS.lean`.)
3. **Filtered Neural Networks (FiNN)** (`stabilizers.tex`, Section 4.2, Equation (16)):
   `finnReconstructor`, `finn_noisy_decomposition`, `stabilizerResidual_linear_eq`, and the
   lower bounds `one_le_of_hasStabilizerConstant_of_norm_eq`,
   `stabilizerStabilityConstant_eq_one_of_norm_eq`, and `not_isDeltaStabilizer_of_norm_eq`.

## Main declarations

* `Papers.arxiv_2305_19774.isLeast_hasStabilizerConstant_stabilizerStabilityConstant`,
  `Papers.arxiv_2305_19774.stabilityConstant_stabilizedReconstructor_le`,
  `Papers.arxiv_2305_19774.stabilityConstant_stabilizedReconstructor_lt_of_isDeltaStabilizer`,
  `Papers.arxiv_2305_19774.stabilityConstant_stabilizedReconstructor_le_of_gammaLocalLipConst`.
* `Papers.arxiv_2305_19774.iterativeTrajectory`,
  `Papers.arxiv_2305_19774.iterativeStabilizer`, `Papers.arxiv_2305_19774.stnnReconstructor`,
  `Papers.arxiv_2305_19774.isDeltaStabilizer_iterativeStabilizer`.
* `Papers.arxiv_2305_19774.finnReconstructor`,
  `Papers.arxiv_2305_19774.finn_noisy_decomposition`,
  `Papers.arxiv_2305_19774.one_le_of_hasStabilizerConstant_of_norm_eq`,
  `Papers.arxiv_2305_19774.stabilizerStabilityConstant_eq_one_of_norm_eq`,
  `Papers.arxiv_2305_19774.not_isDeltaStabilizer_of_norm_eq`.

## Source correspondence

* `stabilizers.tex`:
  Definition 4.1 (`\label{def:stabilizers}`, `\eqref{eq:stabilizer_constant}` = Equation (11)),
  Proposition 4.2 (Equation (12)), Section 4.1 (`\eqref{eq:iterative_algorithm}`, Equations
  (13)–(14)), and Section 4.2 (Equation (16)).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2305_19774

/-! ### General `δ`-stabilizers and composite stability bounds -/

section Stabilizers

variable {n : ℕ}

/-- If `ψ` is a continuous reconstructor and `φ` is continuous, then `ψ̄ = ψ ∘ φ` is a continuous
reconstructor. -/
theorem IsReconstructor.stabilizedReconstructor
    {ψ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hψ : IsReconstructor ψ) (hφ : Continuous φ) :
    IsReconstructor (Papers.arxiv_2305_19774.stabilizedReconstructor ψ φ) := by
  rw [isReconstructor_iff] at hψ ⊢
  rw [stabilizedReconstructor_def]
  exact hψ.comp hφ

@[simp, grind =]
theorem stabilizerRatioSet_eq_empty_of_nonpos
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (hδ : δ ≤ 0)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    stabilizerRatioSet X K δ φ = ∅ := by
  ext r
  simp only [mem_stabilizerRatioSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro x _ e he_pos he_le _
  linarith

@[simp, grind =]
theorem stabilizerStabilityConstant_of_nonpos
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (hδ : δ ≤ 0)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    stabilizerStabilityConstant X K δ φ = 0 := by
  rw [stabilizerStabilityConstant_def, stabilizerRatioSet_eq_empty_of_nonpos X K hδ φ,
    Real.sSup_empty]

@[simp, grind =]
theorem stabilizerStabilityConstantEReal_of_nonpos
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (hδ : δ ≤ 0)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    stabilizerStabilityConstantEReal X K δ φ = ⊥ := by
  rw [stabilizerStabilityConstantEReal_def, stabilizerRatioSet_eq_empty_of_nonpos X K hδ φ,
    Set.image_empty, sSup_empty]

/-- Every constant `L` satisfying `HasStabilizerConstant X K δ φ L` is an upper bound on
`stabilizerRatioSet X K δ φ`. -/
theorem HasStabilizerConstant.mem_upperBounds
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : HasStabilizerConstant X K δ φ L) :
    L ∈ upperBounds (stabilizerRatioSet X K δ φ) := by
  rw [hasStabilizerConstant_iff] at hL
  rintro r hr
  rw [mem_stabilizerRatioSet_iff] at hr
  rcases hr with ⟨x, hx, e, he_pos, he_le, rfl⟩
  rw [div_le_iff₀ he_pos]
  exact hL.2 x hx e he_le

/-- The stability constant `C^δ_φ` is always nonnegative whenever `stabilizerRatioSet X K δ φ` is
bounded above. -/
theorem stabilizerStabilityConstant_nonneg
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hbdd : BddAbove (stabilizerRatioSet X K δ φ)) :
    0 ≤ stabilizerStabilityConstant X K δ φ := by
  rw [stabilizerStabilityConstant_def]
  by_cases hne : (stabilizerRatioSet X K δ φ).Nonempty
  · rcases hne with ⟨r, hr⟩
    rw [mem_stabilizerRatioSet_iff] at hr
    rcases hr with ⟨x, hx, e, he_pos, he_le, rfl⟩
    exact le_trans (div_nonneg (norm_nonneg _) he_pos.le)
      (le_csSup hbdd (mem_stabilizerRatioSet_iff.mpr ⟨x, hx, e, he_pos, he_le, rfl⟩))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- When `stabilizerRatioSet X K δ φ` is nonempty and bounded above,
`stabilizerStabilityConstantEReal` agrees with `stabilizerStabilityConstant`. -/
theorem stabilizerStabilityConstantEReal_eq_coe
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hne : (stabilizerRatioSet X K δ φ).Nonempty)
    (hbdd : BddAbove (stabilizerRatioSet X K δ φ)) :
    stabilizerStabilityConstantEReal X K δ φ =
      (stabilizerStabilityConstant X K δ φ : EReal) := by
  rw [stabilizerStabilityConstantEReal_def, stabilizerStabilityConstant_def]
  obtain ⟨r₀, hr₀⟩ := hne
  obtain ⟨M, hM⟩ := hbdd
  have hbot : sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilizerRatioSet X K δ φ) ≠ ⊥ := by
    have hle : (r₀ : EReal) ≤ sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilizerRatioSet X K δ φ) :=
      le_sSup ⟨r₀, hr₀, rfl⟩
    intro h
    rw [h] at hle
    exact not_lt_of_ge hle (EReal.bot_lt_coe r₀)
  have htop : sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilizerRatioSet X K δ φ) ≠ ⊤ := by
    have hle : sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilizerRatioSet X K δ φ) ≤ (M : EReal) := by
      refine sSup_le ?_
      rintro _ ⟨r, hr, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hM hr)
    intro h
    rw [h] at hle
    exact not_lt_of_ge hle (EReal.coe_lt_top M)
  have hcoe : sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilizerRatioSet X K δ φ) =
      ((sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilizerRatioSet X K δ φ)).toReal : EReal) :=
    (EReal.coe_toReal htop hbot).symm
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨r, hr, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup ⟨M, hM⟩ hr)
  · have hle_real : sSup (stabilizerRatioSet X K δ φ) ≤
        (sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilizerRatioSet X K δ φ)).toReal := by
      refine csSup_le ⟨r₀, hr₀⟩ fun r hr ↦ ?_
      have hre : (r : EReal) ≤
          sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilizerRatioSet X K δ φ) := le_sSup ⟨r, hr, rfl⟩
      rw [hcoe] at hre
      exact EReal.coe_le_coe_iff.mp hre
    rw [hcoe]
    exact EReal.coe_le_coe_iff.mpr hle_real

/-- When `stabilizerRatioSet X K δ φ` is unbounded above, `stabilizerStabilityConstantEReal`
equals `⊤`. -/
theorem stabilizerStabilityConstantEReal_eq_top_of_not_bddAbove
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hunbdd : ¬ BddAbove (stabilizerRatioSet X K δ φ)) :
    stabilizerStabilityConstantEReal X K δ φ = ⊤ := by
  rw [stabilizerStabilityConstantEReal_def]
  by_contra htop
  rcases eq_or_ne (sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilizerRatioSet X K δ φ)) ⊥ with
    hbot | hbot
  · apply hunbdd
    refine ⟨0, fun r hr ↦ ?_⟩
    have hre : (r : EReal) ≤ ⊥ := hbot ▸ le_sSup ⟨r, hr, rfl⟩
    exact False.elim (not_lt_of_ge hre (EReal.bot_lt_coe r))
  · have hcoe : sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilizerRatioSet X K δ φ) =
        ((sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilizerRatioSet X K δ φ)).toReal : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    apply hunbdd
    refine ⟨(sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilizerRatioSet X K δ φ)).toReal,
      fun r hr ↦ ?_⟩
    have hre : (r : EReal) ≤
        ((sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilizerRatioSet X K δ φ)).toReal : EReal) :=
      hcoe ▸ le_sSup ⟨r, hr, rfl⟩
    exact EReal.coe_le_coe_iff.mp hre

/-- **Minimality of `C^δ_φ`:**
whenever `φ` admits at least one finite stabilizer bound `L₀`, the stability constant
`C^δ_φ = stabilizerStabilityConstant X K δ φ` is the smallest constant `L` for which
`HasStabilizerConstant X K δ φ L` holds. -/
theorem isLeast_hasStabilizerConstant_stabilizerStabilityConstant
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L₀ : ℝ}
    (hL₀ : HasStabilizerConstant X K δ φ L₀) :
    IsLeast {L : ℝ | HasStabilizerConstant X K δ φ L}
      (stabilizerStabilityConstant X K δ φ) := by
  have hbdd : BddAbove (stabilizerRatioSet X K δ φ) := ⟨L₀, hL₀.mem_upperBounds⟩
  refine ⟨?_, ?_⟩
  · rw [Set.mem_ofPred_eq, hasStabilizerConstant_iff]
    refine ⟨stabilizerStabilityConstant_nonneg hbdd, fun x hx e he ↦ ?_⟩
    by_cases he0 : e = 0
    · simp [he0]
    · have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he0
      have hle : ‖φ (noisyObservation K x e) - φ (K x)‖ / ‖e‖ ≤
          stabilizerStabilityConstant X K δ φ := by
        rw [stabilizerStabilityConstant_def]
        exact le_csSup hbdd (mem_stabilizerRatioSet_iff.mpr ⟨x, hx, e, he_pos, he, rfl⟩)
      exact (div_le_iff₀ he_pos).mp hle
  · intro L hL
    rw [stabilizerStabilityConstant_def]
    by_cases hne : (stabilizerRatioSet X K δ φ).Nonempty
    · exact csSup_le hne hL.mem_upperBounds
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact (hasStabilizerConstant_iff.mp hL).1

/-- **Composite Stabilized Reconstructor Bound:**
if `ψ̄_θ = ψ_θ ∘ φ` is an `η̄⁻¹`-accurate stabilized reconstructor, `ψ_θ` has local Lipschitz
constant `L^δ_{ψ_θ} ≥ 0` on `φ(Y^δ)`, and `φ` has stabilizer bound `L^δ_φ ≥ 0` on `(X, K, δ)`,
then the `δ`-stability constant of `ψ̄_θ` satisfies `C^δ_{ψ̄_θ} ≤ L^δ_{ψ_θ} L^δ_φ`. -/
theorem stabilityConstant_stabilizedReconstructor_le
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {η_bar δ L_ψ L_φ : ℝ}
    (hL_ψ : 0 ≤ L_ψ)
    (hacc_bar : IsAccurateReconstructor X K (stabilizedReconstructor ψ φ) η_bar)
    (hlip_ψ : ∀ x ∈ X, ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ ≤ δ →
      ‖ψ (φ (noisyObservation K x e)) - ψ (φ (K x))‖ ≤
        L_ψ * ‖φ (noisyObservation K x e) - φ (K x)‖)
    (hφ : HasStabilizerConstant X K δ φ L_φ) :
    stabilityConstant X K (stabilizedReconstructor ψ φ) η_bar δ ≤ L_ψ * L_φ := by
  rw [hasStabilizerConstant_iff] at hφ
  refine stabilityConstant_le_of_local_lipschitz (mul_nonneg hL_ψ hφ.1) hacc_bar.error_le
    fun x hx e he ↦ ?_
  calc ‖stabilizedReconstructor ψ φ (noisyObservation K x e) -
          stabilizedReconstructor ψ φ (K x)‖
      = ‖ψ (φ (noisyObservation K x e)) - ψ (φ (K x))‖ := by
          simp [stabilizedReconstructor_apply]
    _ ≤ L_ψ * ‖φ (noisyObservation K x e) - φ (K x)‖ := hlip_ψ x hx e he
    _ ≤ L_ψ * (L_φ * ‖e‖) := mul_le_mul_of_nonneg_left (hφ.2 x hx e he) hL_ψ
    _ = (L_ψ * L_φ) * ‖e‖ := (mul_assoc L_ψ L_φ ‖e‖).symm

/-- **Strict Stability Improvement Under a `δ`-Stabilizer:**
if `φ` is a `δ`-stabilizer with constant `L^δ_φ ∈ [0, 1)` and `ψ_θ` has positive local Lipschitz
constant `L^δ_{ψ_θ} > 0`, then `C^δ_{ψ̄_θ} ≤ L^δ_{ψ_θ} L^δ_φ < L^δ_{ψ_θ}`. -/
theorem stabilityConstant_stabilizedReconstructor_lt_of_isDeltaStabilizer
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {η_bar δ L_ψ L_φ : ℝ}
    (hL_ψ : 0 < L_ψ)
    (hacc_bar : IsAccurateReconstructor X K (stabilizedReconstructor ψ φ) η_bar)
    (hlip_ψ : ∀ x ∈ X, ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ ≤ δ →
      ‖ψ (φ (noisyObservation K x e)) - ψ (φ (K x))‖ ≤
        L_ψ * ‖φ (noisyObservation K x e) - φ (K x)‖)
    (hφ : IsDeltaStabilizerWith X K δ φ L_φ) :
    stabilityConstant X K (stabilizedReconstructor ψ φ) η_bar δ < L_ψ := by
  have hle := stabilityConstant_stabilizedReconstructor_le hL_ψ.le hacc_bar hlip_ψ
    hφ.hasStabilizerConstant
  have hlt : L_ψ * L_φ < L_ψ * 1 := mul_lt_mul_of_pos_left hφ.constant_mem_Ico.2 hL_ψ
  linarith

/-- **Local Lipschitz Constant Composite Stability Bound** expressed directly via
`Metric.gammaLocalLipConst`: if `φ` has stabilizer bound `L_φ` on `(X, K, δ)` and `ψ` has
`γ`-local Lipschitz constant at most `L_ψ ≥ 0` on `closedBall (φ (K x)) (L_φ * δ)` for every
`x ∈ X`, then `C^δ_{ψ ∘ φ} ≤ L_ψ * L_φ`. -/
theorem stabilityConstant_stabilizedReconstructor_le_of_gammaLocalLipConst
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {η_bar δ L_ψ L_φ : ℝ}
    (hL_ψ : 0 ≤ L_ψ)
    (hacc_bar : IsAccurateReconstructor X K (stabilizedReconstructor ψ φ) η_bar)
    (hlip_ψ : ∀ x ∈ X, Metric.gammaLocalLipConst ψ (φ (K x)) (L_φ * δ) ≤ ENNReal.ofReal L_ψ)
    (hφ : HasStabilizerConstant X K δ φ L_φ) :
    stabilityConstant X K (stabilizedReconstructor ψ φ) η_bar δ ≤ L_ψ * L_φ := by
  refine stabilityConstant_stabilizedReconstructor_le hL_ψ hacc_bar (fun x hx e he ↦ ?_) hφ
  have hφ_le := (hasStabilizerConstant_iff.mp hφ).2 x hx e he
  have hmem : φ (noisyObservation K x e) ∈ Metric.closedBall (φ (K x)) (L_φ * δ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hφ_le.trans (mul_le_mul_of_nonneg_left he (hasStabilizerConstant_iff.mp hφ).1)
  have hle := (Metric.gammaLocalLipConst_le_iff.mp (hlip_ψ x hx))
    (φ (noisyObservation K x e)) hmem
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hL_ψ] at hle
  have hdist := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL_ψ dist_nonneg)).mp hle
  simpa only [dist_eq_norm] using hdist

end Stabilizers

/-! ### Section 4.1: Stabilized Neural Network (StNN) based on the imaging model -/

section StNN

variable {n : ℕ}

/-- Iterative trajectory `x^{(0)}, x^{(1)}, ..., x^{(k)}` solving a regularized inverse problem:
`x^{(0)} = x₀` and `x^{(k+1)} = T_k(x^{(k)}; y^δ)`. -/
def iterativeTrajectory
    (T : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ y_delta : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => T k (iterativeTrajectory T x₀ y_delta k) y_delta

@[simp, grind =]
theorem iterativeTrajectory_zero
    (T : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ y_delta : EuclideanSpace ℝ (Fin n)) :
    iterativeTrajectory T x₀ y_delta 0 = x₀ := (rfl)

@[simp, grind =]
theorem iterativeTrajectory_succ
    (T : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ y_delta : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    iterativeTrajectory T x₀ y_delta (k + 1) =
      T k (iterativeTrajectory T x₀ y_delta k) y_delta := (rfl)

/-- The `M`-step iterative pre-processor `φ_M(y^δ) = ◯_{k=0}^{M-1} T_k(x^{(k)}; y^δ)` mapping a
corrupted image `y_delta` to the `M`-th iterate `x^{(M)}` starting from `x₀`. -/
def iterativeStabilizer
    (T : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (M : ℕ) (y_delta : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  iterativeTrajectory T x₀ y_delta M

theorem iterativeStabilizer_def
    (T : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (M : ℕ) (y_delta : EuclideanSpace ℝ (Fin n)) :
    iterativeStabilizer T x₀ M y_delta = iterativeTrajectory T x₀ y_delta M := (rfl)

/-- The **Stabilized Neural Network (StNN)** reconstructor `ψ̄_θ = ψ_θ ∘ φ_M`. -/
def stnnReconstructor
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (M : ℕ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  stabilizedReconstructor ψ (iterativeStabilizer T x₀ M)

theorem stnnReconstructor_def
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (M : ℕ) :
    stnnReconstructor ψ T x₀ M = stabilizedReconstructor ψ (iterativeStabilizer T x₀ M) := (rfl)

@[simp, grind =]
theorem stnnReconstructor_apply
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (M : ℕ) (y_delta : EuclideanSpace ℝ (Fin n)) :
    stnnReconstructor ψ T x₀ M y_delta = ψ (iterativeStabilizer T x₀ M y_delta) := by
  rw [stnnReconstructor_def, stabilizedReconstructor_apply]

/-- Quantitative data-perturbation bound for the `M`-step iterative operator `φ_M`: if each step
`T_k` has state contraction factor `q ≥ 0` and data Lipschitz factor `β ≥ 0`, then
`‖φ_M(y₁) - φ_M(y₂)‖ ≤ (β ∑_{k=0}^{M-1} q^k) ‖y₁ - y₂‖`. -/
theorem norm_iterativeStabilizer_sub_le
    (T : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) {q β : ℝ} (hq : 0 ≤ q)
    (hT : ∀ k x₁ x₂ y₁ y₂,
      ‖T k x₁ y₁ - T k x₂ y₂‖ ≤ q * ‖x₁ - x₂‖ + β * ‖y₁ - y₂‖)
    (M : ℕ) (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    ‖iterativeStabilizer T x₀ M y₁ - iterativeStabilizer T x₀ M y₂‖ ≤
      (β * ∑ k ∈ Finset.range M, q ^ k) * ‖y₁ - y₂‖ := by
  induction M with
  | zero =>
    simp [iterativeStabilizer_def]
  | succ m ih =>
    rw [iterativeStabilizer_def, iterativeStabilizer_def] at ih ⊢
    rw [iterativeTrajectory_succ, iterativeTrajectory_succ, Finset.sum_range_succ]
    have hstep := hT m (iterativeTrajectory T x₀ y₁ m) (iterativeTrajectory T x₀ y₂ m) y₁ y₂
    have hq_ih : q * ‖iterativeTrajectory T x₀ y₁ m - iterativeTrajectory T x₀ y₂ m‖ ≤
        q * ((β * ∑ k ∈ Finset.range m, q ^ k) * ‖y₁ - y₂‖) :=
      mul_le_mul_of_nonneg_left ih hq
    have hgeom : (∑ k ∈ Finset.range m, q ^ k) + q ^ m =
        q * ∑ k ∈ Finset.range m, q ^ k + 1 := by
      have h1 : (∑ k ∈ Finset.range m, q ^ k) + q ^ m = ∑ k ∈ Finset.range (m + 1), q ^ k :=
        (Finset.sum_range_succ _ m).symm
      rw [h1, Finset.sum_range_succ', pow_zero]
      simp_rw [pow_succ', ← Finset.mul_sum]
    rw [hgeom]
    linarith

/-- Any `M`-step iterative operator `φ_M` whose step maps `T_k` satisfy
`‖T_k(x₁, y₁) - T_k(x₂, y₂)‖ ≤ q ‖x₁ - x₂‖ + β ‖y₁ - y₂‖` has stabilizer constant
`L^δ_{φ_M} = β ∑_{k=0}^{M-1} q^k`. -/
theorem hasStabilizerConstant_iterativeStabilizer
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (T : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) {q β : ℝ} (hq : 0 ≤ q) (hβ : 0 ≤ β)
    (hT : ∀ k x₁ x₂ y₁ y₂,
      ‖T k x₁ y₁ - T k x₂ y₂‖ ≤ q * ‖x₁ - x₂‖ + β * ‖y₁ - y₂‖) (M : ℕ) :
    HasStabilizerConstant X K δ (iterativeStabilizer T x₀ M)
      (β * ∑ k ∈ Finset.range M, q ^ k) := by
  rw [hasStabilizerConstant_iff]
  refine ⟨mul_nonneg hβ (Finset.sum_nonneg fun k _ ↦ pow_nonneg hq k), fun x _ e _ ↦ ?_⟩
  rw [noisyObservation_def]
  simpa using norm_iterativeStabilizer_sub_le T x₀ hq hT M (K x + e) (K x)

/-- Whenever `β ∑_{k=0}^{M-1} q^k < 1`, the `M`-step iterative operator `φ_M` is a continuous
`δ`-stabilizer with constant `L^δ_{φ_M} = β ∑_{k=0}^{M-1} q^k ∈ [0, 1)`. -/
theorem isDeltaStabilizer_iterativeStabilizer
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (T : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) {q β : ℝ} (hq : 0 ≤ q) (hβ : 0 ≤ β)
    (hT : ∀ k x₁ x₂ y₁ y₂,
      ‖T k x₁ y₁ - T k x₂ y₂‖ ≤ q * ‖x₁ - x₂‖ + β * ‖y₁ - y₂‖)
    (M : ℕ) (hM : β * ∑ k ∈ Finset.range M, q ^ k < 1) :
    IsDeltaStabilizerWith X K δ (iterativeStabilizer T x₀ M)
      (β * ∑ k ∈ Finset.range M, q ^ k) where
  continuous_stabilizer := by
    let C_lip : ℝ≥0 :=
      ⟨β * ∑ k ∈ Finset.range M, q ^ k,
        mul_nonneg hβ (Finset.sum_nonneg fun k _ ↦ pow_nonneg hq k)⟩
    have hlip : LipschitzWith C_lip (iterativeStabilizer T x₀ M) := by
      rw [lipschitzWith_iff_norm_sub_le]
      exact norm_iterativeStabilizer_sub_le T x₀ hq hT M
    exact hlip.continuous
  constant_mem_Ico :=
    ⟨mul_nonneg hβ (Finset.sum_nonneg fun k _ ↦ pow_nonneg hq k), hM⟩
  hasStabilizerConstant :=
    hasStabilizerConstant_iterativeStabilizer X K δ T x₀ hq hβ hT M

end StNN

/-! ### Section 4.2: Filtered Neural Network (FiNN) -/

section FiNN

variable {n : ℕ}

/-- The **Filtered Neural Network (FiNN)** reconstructor `ψ̄_θ = ψ_θ ∘ φ_G` associated with a
linear denoising filter `φ_G : ℝ^n →ₗ[ℝ] ℝ^n`. -/
def finnReconstructor
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ_G : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  stabilizedReconstructor ψ φ_G

theorem finnReconstructor_def
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ_G : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    finnReconstructor ψ φ_G = stabilizedReconstructor ψ φ_G := (rfl)

@[simp, grind =]
theorem finnReconstructor_apply
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ_G : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (y_delta : EuclideanSpace ℝ (Fin n)) :
    finnReconstructor ψ φ_G y_delta = ψ (φ_G y_delta) := by
  rw [finnReconstructor_def, stabilizedReconstructor_apply]

/-- **Additive Noise Decomposition for Linear Filters:** by linearity of `φ_G`,
`φ_G(K x + e) = φ_G(K x) + φ_G(e)`. -/
@[simp, grind =]
theorem finn_noisy_decomposition
    (φ_G K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x e : EuclideanSpace ℝ (Fin n)) :
    φ_G (noisyObservation K x e) = φ_G (K x) + φ_G e := by
  rw [noisyObservation_def, map_add]

@[simp, grind =]
theorem stabilizerResidual_linear_eq
    (φ_G K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x e : EuclideanSpace ℝ (Fin n)) :
    stabilizerResidual φ_G K x e = φ_G e := by
  rw [stabilizerResidual_def, finn_noisy_decomposition, add_sub_cancel_left]

/-- **Lower Bound `L^δ_{φ_G} ≥ 1` for Mode-Preserving Linear Filters:** if a linear filter `φ_G`
preserves the norm of at least one nonzero vector `e₀ ≠ 0`, then on any nonempty domain `X` with
`δ > 0`, any stabilizer constant `L` for `φ_G` satisfies `1 ≤ L`. -/
theorem one_le_of_hasStabilizerConstant_of_norm_eq
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Nonempty)
    (K φ_G : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (hδ : 0 < δ)
    {e₀ : EuclideanSpace ℝ (Fin n)} (he₀_ne : e₀ ≠ 0) (he₀_norm : ‖φ_G e₀‖ = ‖e₀‖)
    {L : ℝ} (hL : HasStabilizerConstant X K δ φ_G L) :
    1 ≤ L := by
  obtain ⟨x, hx⟩ := hX
  rw [hasStabilizerConstant_iff] at hL
  have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀_ne
  let e : EuclideanSpace ℝ (Fin n) := (δ / ‖e₀‖) • e₀
  have he_norm : ‖e‖ = δ := by
    dsimp [e]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le he₀_pos.le),
      div_mul_cancel₀ δ he₀_pos.ne']
  have hφe_norm : ‖φ_G e‖ = δ := by
    dsimp [e]
    rw [map_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le he₀_pos.le), he₀_norm,
      div_mul_cancel₀ δ he₀_pos.ne']
  have hbound := hL.2 x hx e he_norm.le
  rw [finn_noisy_decomposition, add_sub_cancel_left, hφe_norm, he_norm] at hbound
  nlinarith

/-- If a nonexpansive linear filter `φ_G` (`∀ e, ‖φ_G e‖ ≤ ‖e‖`) preserves the norm of at least
one nonzero vector `e₀ ≠ 0`, then its stability constant is `C^δ_{φ_G} = 1`. -/
theorem stabilizerStabilityConstant_eq_one_of_norm_eq
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Nonempty)
    (K φ_G : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (hδ : 0 < δ)
    (hnonexp : ∀ e : EuclideanSpace ℝ (Fin n), ‖φ_G e‖ ≤ ‖e‖)
    {e₀ : EuclideanSpace ℝ (Fin n)} (he₀_ne : e₀ ≠ 0) (he₀_norm : ‖φ_G e₀‖ = ‖e₀‖) :
    stabilizerStabilityConstant X K δ φ_G = 1 := by
  have hL1 : HasStabilizerConstant X K δ φ_G 1 := by
    rw [hasStabilizerConstant_iff]
    refine ⟨zero_le_one, fun x _ e _ ↦ ?_⟩
    rw [finn_noisy_decomposition, add_sub_cancel_left, one_mul]
    exact hnonexp e
  have hleast := isLeast_hasStabilizerConstant_stabilizerStabilityConstant hL1
  apply le_antisymm
  · exact hleast.2 hL1
  · exact one_le_of_hasStabilizerConstant_of_norm_eq hX K φ_G hδ he₀_ne he₀_norm hleast.1

/-- Consequently, a linear filter `φ_G` preserving the norm of at least one nonzero vector `e₀ ≠ 0`
cannot be a `δ`-stabilizer (`L^δ_{φ_G} < 1` is impossible for `δ > 0` and nonempty `X`). -/
theorem not_isDeltaStabilizer_of_norm_eq
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Nonempty)
    (K φ_G : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (hδ : 0 < δ)
    {e₀ : EuclideanSpace ℝ (Fin n)} (he₀_ne : e₀ ≠ 0) (he₀_norm : ‖φ_G e₀‖ = ‖e₀‖) :
    ¬ IsDeltaStabilizer X K δ φ_G := by
  intro h
  rw [isDeltaStabilizer_iff] at h
  rcases h with ⟨L, hL⟩
  rw [isDeltaStabilizerWith_iff] at hL
  have h1 : 1 ≤ L := one_le_of_hasStabilizerConstant_of_norm_eq hX K φ_G hδ he₀_ne he₀_norm hL.2.2
  linarith [hL.2.1.2]

end FiNN

end Papers.arxiv_2305_19774
