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

public import Papers.arxiv_2305_19774.Reconstructors
public import Papers.arxiv_2305_19774.StabilityDefs

/-!
# Stability Constants, Noise Amplification, and Totalization Guards

This module establishes the stability-constant bounds, `EReal` totalization guards, and noise
amplification inequality of `arXiv:2305.19774v1` (Section 2.4):

1. **Stability ratio bounds and `EReal` totalization guards** (`reconstructors.tex`,
   Definitions 2.4–2.5, `\eqref{eq:stability_constant}`):
   `stabilityRatioSet_eq_empty_of_nonpos`, `stabilityConstant_of_nonpos`,
   `stabilityConstantEReal_eq_coe`, `stabilityConstantEReal_eq_top_of_not_bddAbove`,
   `stabilityConstant_le_of_local_lipschitz`, and the negative totalization-guard witness
   `not_isDeltaStable_sqrtNorm_finTwo`.
2. **Noise amplification inequality** (`reconstructors.tex`, Equation (7), lines 76–78):
   `reconstructingError_le_add_stabilityConstant_mul_norm`, `norm_reconstructor_noisy_sub_le`,
   `reconstructingError_le_add_stabilityConstantEReal_mul_norm`, and
   `IsDeltaStable.reconstructingError_lt`.

## Main declarations

* `Papers.arxiv_2305_19774.stabilityConstant_le_of_local_lipschitz`,
  `Papers.arxiv_2305_19774.stabilityConstantEReal_eq_coe`,
  `Papers.arxiv_2305_19774.reconstructingError_le_add_stabilityConstant_mul_norm`,
  `Papers.arxiv_2305_19774.IsDeltaStable.reconstructingError_lt`,
  `Papers.arxiv_2305_19774.not_isDeltaStable_sqrtNorm_finTwo`.

## Source correspondence

* `reconstructors.tex`: Definitions 2.4–2.5 (lines 67–83) and
  Equation (7) (lines 76–78).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2305_19774

/-! ### Stability constants and `EReal` totalization guards -/

section StabilityBounds

variable {n : ℕ}

@[simp, grind =]
theorem stabilityRatioSet_eq_empty_of_nonpos
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (η : ℝ) {δ : ℝ} (hδ : δ ≤ 0) :
    stabilityRatioSet X K ψ η δ = ∅ := by
  ext r
  simp only [mem_stabilityRatioSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro x_gt _ e he_pos he_le _
  linarith

@[simp, grind =]
theorem stabilityConstant_of_nonpos
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (η : ℝ) {δ : ℝ} (hδ : δ ≤ 0) :
    stabilityConstant X K ψ η δ = 0 := by
  rw [stabilityConstant_def, stabilityRatioSet_eq_empty_of_nonpos X K ψ η hδ, Real.sSup_empty]

@[simp, grind =]
theorem stabilityConstantEReal_of_nonpos
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (η : ℝ) {δ : ℝ} (hδ : δ ≤ 0) :
    stabilityConstantEReal X K ψ η δ = ⊥ := by
  rw [stabilityConstantEReal_def, stabilityRatioSet_eq_empty_of_nonpos X K ψ η hδ,
    Set.image_empty, sSup_empty]

/-- Whenever `0 < n`, `X.Nonempty`, and `0 < δ`, the stability ratio set is nonempty. -/
theorem stabilityRatioSet_nonempty_of_pos (hn : 0 < n)
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : X.Nonempty)
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (η : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (stabilityRatioSet X K ψ η δ).Nonempty := by
  obtain ⟨x_gt, hx_gt⟩ := hX
  let e : EuclideanSpace ℝ (Fin n) := δ • EuclideanSpace.single ⟨0, hn⟩ 1
  have he_norm : ‖e‖ = δ := by
    dsimp [e]
    rw [norm_smul, Real.norm_of_nonneg hδ.le, PiLp.norm_single, norm_one, mul_one]
  refine ⟨_, mem_stabilityRatioSet_iff.mpr ⟨x_gt, hx_gt, e, he_norm.symm ▸ hδ, he_norm.le, rfl⟩⟩

/-- If `ψ` has noiseless error `≤ η` on `X` and local Lipschitz bound `L` on `Y^δ`, then every
stability ratio lies below `L`. -/
theorem stabilityRatio_le_of_local_lipschitz
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ L : ℝ}
    (hacc : ∀ x_gt ∈ X, reconstructingError ψ x_gt (K x_gt) ≤ η)
    (hlip : ∀ x_gt ∈ X, ∀ e : EuclideanSpace ℝ (Fin n),
      ‖e‖ ≤ δ → ‖ψ (noisyObservation K x_gt e) - ψ (K x_gt)‖ ≤ L * ‖e‖)
    {r : ℝ} (hr : r ∈ stabilityRatioSet X K ψ η δ) :
    r ≤ L := by
  rw [mem_stabilityRatioSet_iff] at hr
  rcases hr with ⟨x_gt, hx_gt, e, he_pos, he_le, rfl⟩
  rw [div_le_iff₀ he_pos]
  have herr0 : ‖ψ (K x_gt) - x_gt‖ ≤ η := by
    simpa [reconstructingError_def] using hacc x_gt hx_gt
  have htri : ‖ψ (noisyObservation K x_gt e) - x_gt‖ ≤
      ‖ψ (noisyObservation K x_gt e) - ψ (K x_gt)‖ + ‖ψ (K x_gt) - x_gt‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hlip_e := hlip x_gt hx_gt e he_le
  rw [reconstructingError_def]
  linarith

/-- Under a local Lipschitz bound `L` on `(X, K, δ)`, `stabilityRatioSet` is bounded above. -/
theorem bddAbove_stabilityRatioSet_of_local_lipschitz
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ L : ℝ}
    (hacc : ∀ x_gt ∈ X, reconstructingError ψ x_gt (K x_gt) ≤ η)
    (hlip : ∀ x_gt ∈ X, ∀ e : EuclideanSpace ℝ (Fin n),
      ‖e‖ ≤ δ → ‖ψ (noisyObservation K x_gt e) - ψ (K x_gt)‖ ≤ L * ‖e‖) :
    BddAbove (stabilityRatioSet X K ψ η δ) :=
  ⟨L, fun _ hr ↦ stabilityRatio_le_of_local_lipschitz hacc hlip hr⟩

/-- If `ψ` is locally `L`-Lipschitz with `0 ≤ L` and `E_ψ(x, K x) ≤ η` on `X`, then
`C^δ_ψ ≤ L`. -/
theorem stabilityConstant_le_of_local_lipschitz
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ L : ℝ}
    (hL : 0 ≤ L)
    (hacc : ∀ x_gt ∈ X, reconstructingError ψ x_gt (K x_gt) ≤ η)
    (hlip : ∀ x_gt ∈ X, ∀ e : EuclideanSpace ℝ (Fin n),
      ‖e‖ ≤ δ → ‖ψ (noisyObservation K x_gt e) - ψ (K x_gt)‖ ≤ L * ‖e‖) :
    stabilityConstant X K ψ η δ ≤ L := by
  rw [stabilityConstant_def]
  by_cases hne : (stabilityRatioSet X K ψ η δ).Nonempty
  · exact csSup_le hne fun r hr ↦ stabilityRatio_le_of_local_lipschitz hacc hlip hr
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hL

/-- Any individual difference quotient `(E_ψ(x^{gt}, K x^{gt} + e) - η) / ‖e‖` is bounded above
by `C^δ_ψ` when `stabilityRatioSet` is bounded above. -/
theorem div_le_stabilityConstant
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ}
    (hbdd : BddAbove (stabilityRatioSet X K ψ η δ))
    {x_gt : EuclideanSpace ℝ (Fin n)} (hx_gt : x_gt ∈ X)
    {e : EuclideanSpace ℝ (Fin n)} (he_pos : 0 < ‖e‖) (he_le : ‖e‖ ≤ δ) :
    (reconstructingError ψ x_gt (noisyObservation K x_gt e) - η) / ‖e‖ ≤
      stabilityConstant X K ψ η δ := by
  rw [stabilityConstant_def]
  exact le_csSup hbdd (mem_stabilityRatioSet_iff.mpr ⟨x_gt, hx_gt, e, he_pos, he_le, rfl⟩)

/-- Unconditionally (without `BddAbove`), every difference quotient is bounded above in `EReal` by
`stabilityConstantEReal X K ψ η δ`. -/
theorem div_le_stabilityConstantEReal
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ}
    {x_gt : EuclideanSpace ℝ (Fin n)} (hx_gt : x_gt ∈ X)
    {e : EuclideanSpace ℝ (Fin n)} (he_pos : 0 < ‖e‖) (he_le : ‖e‖ ≤ δ) :
    (((reconstructingError ψ x_gt (noisyObservation K x_gt e) - η) / ‖e‖ : ℝ) : EReal) ≤
      stabilityConstantEReal X K ψ η δ := by
  rw [stabilityConstantEReal_def]
  exact le_sSup ⟨_, mem_stabilityRatioSet_iff.mpr ⟨x_gt, hx_gt, e, he_pos, he_le, rfl⟩, rfl⟩

/-- When `stabilityRatioSet` is nonempty and bounded above, `stabilityConstantEReal` is the
coe-image of `stabilityConstant`. -/
theorem stabilityConstantEReal_eq_coe
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ}
    (hne : (stabilityRatioSet X K ψ η δ).Nonempty)
    (hbdd : BddAbove (stabilityRatioSet X K ψ η δ)) :
    stabilityConstantEReal X K ψ η δ = (stabilityConstant X K ψ η δ : EReal) := by
  rw [stabilityConstantEReal_def, stabilityConstant_def]
  obtain ⟨r₀, hr₀⟩ := hne
  obtain ⟨M, hM⟩ := hbdd
  have hbot : sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilityRatioSet X K ψ η δ) ≠ ⊥ := by
    have hle : (r₀ : EReal) ≤ sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilityRatioSet X K ψ η δ) :=
      le_sSup ⟨r₀, hr₀, rfl⟩
    intro h
    rw [h] at hle
    exact not_lt_of_ge hle (EReal.bot_lt_coe r₀)
  have htop : sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilityRatioSet X K ψ η δ) ≠ ⊤ := by
    have hle : sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilityRatioSet X K ψ η δ) ≤ (M : EReal) := by
      refine sSup_le ?_
      rintro _ ⟨r, hr, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hM hr)
    intro h
    rw [h] at hle
    exact not_lt_of_ge hle (EReal.coe_lt_top M)
  have hcoe : sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilityRatioSet X K ψ η δ) =
      ((sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilityRatioSet X K ψ η δ)).toReal : EReal) :=
    (EReal.coe_toReal htop hbot).symm
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨r, hr, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup ⟨M, hM⟩ hr)
  · have hle_real : sSup (stabilityRatioSet X K ψ η δ) ≤
        (sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilityRatioSet X K ψ η δ)).toReal := by
      refine csSup_le ⟨r₀, hr₀⟩ fun r hr ↦ ?_
      have hre : (r : EReal) ≤
          sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilityRatioSet X K ψ η δ) := le_sSup ⟨r, hr, rfl⟩
      rw [hcoe] at hre
      exact EReal.coe_le_coe_iff.mp hre
    rw [hcoe]
    exact EReal.coe_le_coe_iff.mpr hle_real

/-- When `stabilityRatioSet` is unbounded above, `stabilityConstantEReal` equals `⊤`. -/
theorem stabilityConstantEReal_eq_top_of_not_bddAbove
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ}
    (hunbdd : ¬ BddAbove (stabilityRatioSet X K ψ η δ)) :
    stabilityConstantEReal X K ψ η δ = ⊤ := by
  rw [stabilityConstantEReal_def]
  by_contra htop
  rcases eq_or_ne (sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilityRatioSet X K ψ η δ)) ⊥ with
    hbot | hbot
  · apply hunbdd
    refine ⟨0, fun r hr ↦ ?_⟩
    have hre : (r : EReal) ≤ ⊥ := hbot ▸ le_sSup ⟨r, hr, rfl⟩
    exact False.elim (not_lt_of_ge hre (EReal.bot_lt_coe r))
  · have hcoe : sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilityRatioSet X K ψ η δ) =
        ((sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilityRatioSet X K ψ η δ)).toReal : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    apply hunbdd
    refine ⟨(sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilityRatioSet X K ψ η δ)).toReal,
      fun r hr ↦ ?_⟩
    have hre : (r : EReal) ≤
        ((sSup ((fun r : ℝ ↦ (r : EReal)) '' stabilityRatioSet X K ψ η δ)).toReal : EReal) :=
      hcoe ▸ le_sSup ⟨r, hr, rfl⟩
    exact EReal.coe_le_coe_iff.mp hre

/-- **Noise amplification inequality:**
for any `η⁻¹`-accurate reconstructor `ψ` with bounded stability ratios on `Y^δ`, every `x ∈ X`,
and every noise vector `e ∈ ℝ^n` with `‖e‖ ≤ δ`,
`E_ψ(x, K x + e) = ‖ψ(K x + e) - x‖ ≤ η + C^δ_ψ ‖e‖`. -/
theorem reconstructingError_le_add_stabilityConstant_mul_norm
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ}
    (hacc : IsAccurateReconstructor X K ψ η)
    (hbdd : BddAbove (stabilityRatioSet X K ψ η δ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ ≤ δ) :
    reconstructingError ψ x (noisyObservation K x e) ≤
      η + stabilityConstant X K ψ η δ * ‖e‖ := by
  by_cases he0 : e = 0
  · subst he0
    simpa [noisyObservation_zero_noise] using hacc.error_le x hx
  · have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he0
    have hdiv := div_le_stabilityConstant hbdd hx he_pos he
    rw [div_le_iff₀ he_pos] at hdiv
    linarith

/-- Norm form of the noise amplification inequality:
`‖ψ(K x + e) - x‖ ≤ η + C^δ_ψ ‖e‖` for all `x ∈ X` and `‖e‖ ≤ δ`. -/
theorem norm_reconstructor_noisy_sub_le
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ}
    (hacc : IsAccurateReconstructor X K ψ η)
    (hbdd : BddAbove (stabilityRatioSet X K ψ η δ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ ≤ δ) :
    ‖ψ (K x + e) - x‖ ≤ η + stabilityConstant X K ψ η δ * ‖e‖ := by
  simpa only [reconstructingError_def, noisyObservation_def] using
    reconstructingError_le_add_stabilityConstant_mul_norm hacc hbdd hx he

/-- Unconditional extended-real noise amplification inequality without `BddAbove`:
`E_ψ(x, K x + e) ≤ η + C^δ_ψ ‖e‖` in `EReal`. -/
theorem reconstructingError_le_add_stabilityConstantEReal_mul_norm
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ}
    (hacc : IsAccurateReconstructor X K ψ η)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ ≤ δ) :
    (reconstructingError ψ x (noisyObservation K x e) : EReal) ≤
      (η : EReal) + stabilityConstantEReal X K ψ η δ * (‖e‖ : EReal) := by
  by_cases he0 : e = 0
  · subst he0
    simp only [noisyObservation_zero_noise, norm_zero, EReal.coe_zero, mul_zero, add_zero]
    exact EReal.coe_le_coe_iff.mpr (hacc.error_le x hx)
  · have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he0
    by_cases hbdd : BddAbove (stabilityRatioSet X K ψ η δ)
    · have hne : (stabilityRatioSet X K ψ η δ).Nonempty :=
        ⟨_, mem_stabilityRatioSet_iff.mpr ⟨x, hx, e, he_pos, he, rfl⟩⟩
      rw [stabilityConstantEReal_eq_coe hne hbdd, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      exact reconstructingError_le_add_stabilityConstant_mul_norm hacc hbdd hx he
    · rw [stabilityConstantEReal_eq_top_of_not_bddAbove hbdd,
        EReal.top_mul_of_pos (EReal.coe_pos.mpr he_pos),
        EReal.coe_add_top]
      exact le_top

/-- If an `η⁻¹`-accurate reconstructor `ψ` is `δ`-stable, then every nonzero noise perturbation
`0 < ‖e‖ ≤ δ` produces reconstructing error strictly smaller than `η + ‖e‖`. -/
theorem IsDeltaStable.reconstructingError_lt
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {η δ : ℝ}
    (hstab : IsDeltaStable X K ψ η δ)
    (hacc : IsAccurateReconstructor X K ψ η)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X)
    {e : EuclideanSpace ℝ (Fin n)} (he_pos : 0 < ‖e‖) (he_le : ‖e‖ ≤ δ) :
    reconstructingError ψ x (noisyObservation K x e) < η + ‖e‖ := by
  rw [isDeltaStable_iff] at hstab
  have hle := reconstructingError_le_add_stabilityConstant_mul_norm hacc hstab.1 hx he_le
  have hlt : stabilityConstant X K ψ η δ * ‖e‖ < 1 * ‖e‖ :=
    mul_lt_mul_of_pos_right hstab.2.2 he_pos
  linarith

/-- **Totalization guard witness for `IsDeltaStable`.**
On the compact convex unit ball `X = closedBall 0 1 ⊆ ℝ^2` with coordinate projection
`K(x₀, x₁) = (x₀, 0)` and continuous reconstructor `ψ(y₀, y₁) = (y₀, -√|y₁|)`, `ψ` is
`1⁻¹`-accurate on `(X, K)` (`η = 1`), yet its `δ = 1` stability ratios blow up as `‖e‖ → 0⁺`:
`stabilityRatioSet` is unbounded above, real `sSup` totalizes `stabilityConstant` to `0 ∈ [0, 1)`,
while `stabilityConstantEReal = ⊤` and `¬ IsDeltaStable X K ψ 1 1`. -/
theorem not_isDeltaStable_sqrtNorm_finTwo :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2)))
      (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsCompact X ∧ Convex ℝ X ∧
      IsAccurateReconstructor X K ψ 1 ∧
      ¬ BddAbove (stabilityRatioSet X K ψ 1 1) ∧
      stabilityConstant X K ψ 1 1 = 0 ∧
      stabilityConstantEReal X K ψ 1 1 = ⊤ ∧
      ¬ IsDeltaStable X K ψ 1 1 := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ x 0 • e₀
      map_add' := fun x y ↦ by simp [add_smul]
      map_smul' := fun c x ↦ by simp [smul_smul] }
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ y 0 • e₀ - Real.sqrt |y 1| • e₁
  have he₀_apply : ∀ i : Fin 2, e₀ i = if i = 0 then 1 else 0 := by
    intro i; fin_cases i <;> simp [e₀]
  have he₁_apply : ∀ i : Fin 2, e₁ i = if i = 1 then 1 else 0 := by
    intro i; fin_cases i <;> simp [e₁]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hK_apply : ∀ x : EuclideanSpace ℝ (Fin 2), K x = x 0 • e₀ := fun _ ↦ rfl
  have hψ_cont : Continuous ψ :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).smul continuous_const).sub
      ((Real.continuous_sqrt.comp (continuous_abs.comp
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))).smul continuous_const)
  have hψK_sub : ∀ x : EuclideanSpace ℝ (Fin 2), ψ (K x) - x = -(x 1 • e₁) := by
    intro x
    ext i
    fin_cases i <;> simp [ψ, hK_apply, he₀_apply, he₁_apply]
  have hnorm_ψK : ∀ x : EuclideanSpace ℝ (Fin 2), reconstructingError ψ x (K x) = |x 1| := by
    intro x
    rw [reconstructingError_def, hψK_sub, norm_neg, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one]
  have hx₁_mem : e₁ ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right, he₁_norm]
  have hη_eq : accuracyMeasure X K ψ = 1 := by
    rw [accuracyMeasure_def]
    apply le_antisymm
    · refine csSup_le ⟨reconstructingError ψ e₁ (K e₁), ⟨e₁, hx₁_mem, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [hnorm_ψK]
      have hx_norm : ‖x‖ ≤ 1 := by simpa [X, Metric.mem_closedBall, dist_zero_right] using hx
      exact (PiLp.norm_apply_le x 1).trans (by simpa [Real.norm_eq_abs] using hx_norm)
    · refine le_csSup (bddAbove_noiselessError_image_of_isCompact (isCompact_closedBall 0 1) K
        hψ_cont) ?_
      refine ⟨e₁, hx₁_mem, ?_⟩
      dsimp only
      rw [hnorm_ψK]
      simp [he₁_apply]
  have hacc : IsAccurateReconstructor X K ψ 1 := by
    rw [← hη_eq]
    exact isAccurateReconstructor_of_isCompact (isCompact_closedBall 0 1) K hψ_cont
  have hunbdd : ¬ BddAbove (stabilityRatioSet X K ψ 1 1) := by
    rintro ⟨B, hB⟩
    obtain ⟨m, hm⟩ := exists_nat_gt B
    let t : ℝ := 1 / ((m : ℝ) + 1) ^ 2
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    let em : EuclideanSpace ℝ (Fin 2) := t • e₁
    have hem_norm : ‖em‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he₁_norm, mul_one]
    have hKe₁ : K e₁ = 0 := by
      ext i; fin_cases i <;> simp [hK_apply, he₁_apply]
    have hobs : noisyObservation K e₁ em = em := by
      rw [noisyObservation_def, hKe₁, zero_add]
    have hψ_em : ψ em = -(1 / ((m : ℝ) + 1)) • e₁ := by
      have hem0 : em 0 = 0 := by simp [em, he₁_apply]
      have hem1 : em 1 = t := by simp [em, he₁_apply]
      have hsqrt : Real.sqrt |t| = 1 / ((m : ℝ) + 1) := by
        rw [abs_of_pos ht_pos, show t = (1 / ((m : ℝ) + 1)) ^ 2 by
          dsimp [t]; rw [one_div_pow], Real.sqrt_sq (by positivity)]
      simp only [ψ, hem0, zero_smul, zero_sub, hem1, hsqrt, neg_smul]
    have herr : reconstructingError ψ e₁ (noisyObservation K e₁ em) = 1 + 1 / ((m : ℝ) + 1) := by
      rw [reconstructingError_def, hobs, hψ_em]
      have hsub : -(1 / ((m : ℝ) + 1)) • e₁ - e₁ = -(1 + 1 / ((m : ℝ) + 1)) • e₁ := by
        module
      rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), he₁_norm, mul_one]
    have hratio : (reconstructingError ψ e₁ (noisyObservation K e₁ em) - 1) / ‖em‖ =
        (m : ℝ) + 1 := by
      rw [herr, hem_norm]
      simp only [t]
      field_simp
      ring
    have hmem : (m : ℝ) + 1 ∈ stabilityRatioSet X K ψ 1 1 :=
      mem_stabilityRatioSet_iff.mpr ⟨e₁, hx₁_mem, em, hem_norm.symm ▸ ht_pos,
        hem_norm.symm ▸ ht_le, hratio.symm⟩
    have hle := hB hmem
    linarith
  have hsSup_zero : stabilityConstant X K ψ 1 1 = 0 := by
    rw [stabilityConstant_def, Real.sSup_of_not_bddAbove hunbdd]
  refine ⟨X, K, ψ, isCompact_closedBall 0 1, convex_closedBall 0 1, hacc, hunbdd, hsSup_zero,
    stabilityConstantEReal_eq_top_of_not_bddAbove hunbdd, ?_⟩
  intro hstab
  rw [isDeltaStable_iff] at hstab
  exact hunbdd hstab.1

end StabilityBounds

end Papers.arxiv_2305_19774
