

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terry Lyons, Andrew D. McLeod, "Higher
   Order Lipschitz Sandwich Theorems", arXiv:2404.06849, https://arxiv.org/abs/2404.06849.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2404_06849.SteinJetCore

/-!
# Stein–Whitney $\mathrm{Lip}(\gamma, S, W)$ Spaces, Norm, and Regularity

This module formalizes the Stein–Whitney jet predicates `IsSteinLipWith` and `IsSteinLip`, the
attained infimum norm `steinLipNorm`, the bundled normed vector space `SteinLipSpace`, $C^0$ and
proposal-approximation estimates, continuity of `evalZero`, degree-0 Hölder equivalence, and
interior first-order Fréchet differentiability `hasFDerivAt_of_mem_interior`.

## Main declarations

- `SteinJet.IsSteinLipWith`, `SteinJet.IsSteinLip`, `SteinJet.steinLipNorm`: Stein–Whitney
  `Lip(γ, S, W)` regularity predicate, attained infimum norm, module closure, restriction,
  `norm_evalZero_le_steinLipNorm`, `norm_evalZero_sub_proposalPoly_le`,
  `exists_ball_subset_norm_evalZero_sub_proposalPoly_le`, `continuous_evalZero`,
  `isSteinLipWith_ofFun_iff`, and `hasFDerivAt_of_mem_interior`.
- `steinLipSubmodule`, `SteinLipSpace`: bundled submodule and normed vector space structure
  (`NormedAddCommGroup`, `NormedSpace ℝ`) on `Lip(γ, S, W)` jets.

## Source correspondence

- `main.tex`, Section 2 Part B (lines 1060–1182, 1343–1372):
  - `\label{lip_k_def}`, `\label{lip_k_bdd}`, `\label{lip_k_remain_holder}`:
    `SteinJet.IsSteinLipWith`, `SteinJet.IsSteinLip`, `SteinJet.steinLipNorm`, `SteinLipSpace`.
  - `\label{lip_k_proposal_diff_bd}`: `SteinJet.norm_evalZero_sub_proposalPoly_le`,
    `SteinJet.exists_ball_subset_norm_evalZero_sub_proposalPoly_le`.
  - Interior regularity: `SteinJet.continuous_evalZero`, `SteinJet.hasFDerivAt_of_mem_interior`.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2404_06849

section SteinLip

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace SteinJet

variable {ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)} {S : Set V} {k : ℕ}

/-- A `k`-jet `ψ : SteinJet ν S W k` satisfies `IsSteinLipWith hν γ M` if `0 ≤ M`, all jet
components satisfy `‖ψ.deriv l x‖ ≤ M` for `l ≤ k`, and all Taylor remainders satisfy
`‖ψ.taylorRemainder hν l x y‖ ≤ M * ‖(y : V) - (x : V)‖ ^ (γ - l)` for `l ≤ k` and `x, y : S`. -/
def IsSteinLipWith (hν : TensorPower.IsAdmissibleNorm ν) (γ M : ℝ)
    (ψ : SteinJet ν S W k) : Prop :=
  0 ≤ M ∧
    (∀ l ≤ k, ∀ x : S, ‖ψ.deriv l x‖ ≤ M) ∧
    (∀ l ≤ k, ∀ x y : S, ‖ψ.taylorRemainder hν l x y‖ ≤ M * ‖(y : V) - (x : V)‖ ^ (γ - (l : ℝ)))

/-- Definitional unfolding of `SteinJet.IsSteinLipWith`. -/
theorem isSteinLipWith_def (hν : TensorPower.IsAdmissibleNorm ν) (γ M : ℝ)
    (ψ : SteinJet ν S W k) :
    ψ.IsSteinLipWith hν γ M =
      (0 ≤ M ∧ (∀ l ≤ k, ∀ x : S, ‖ψ.deriv l x‖ ≤ M) ∧
        (∀ l ≤ k, ∀ x y : S,
          ‖ψ.taylorRemainder hν l x y‖ ≤ M * ‖(y : V) - (x : V)‖ ^ (γ - (l : ℝ)))) := rfl

@[simp, grind =]
theorem isSteinLipWith_iff (hν : TensorPower.IsAdmissibleNorm ν) (γ M : ℝ)
    (ψ : SteinJet ν S W k) :
    ψ.IsSteinLipWith hν γ M ↔
      0 ≤ M ∧ (∀ l ≤ k, ∀ x : S, ‖ψ.deriv l x‖ ≤ M) ∧
        (∀ l ≤ k, ∀ x y : S,
          ‖ψ.taylorRemainder hν l x y‖ ≤ M * ‖(y : V) - (x : V)‖ ^ (γ - (l : ℝ))) := Iff.rfl

/-- A `k`-jet `ψ` belongs to `Lip(γ, S, W)` (`IsSteinLip hν γ`) if there exists `M : ℝ` such that
`ψ.IsSteinLipWith hν γ M`. -/
def IsSteinLip (hν : TensorPower.IsAdmissibleNorm ν) (γ : ℝ) (ψ : SteinJet ν S W k) : Prop :=
  ∃ M : ℝ, ψ.IsSteinLipWith hν γ M

/-- Definitional unfolding of `SteinJet.IsSteinLip`. -/
theorem isSteinLip_def (hν : TensorPower.IsAdmissibleNorm ν) (γ : ℝ) (ψ : SteinJet ν S W k) :
    ψ.IsSteinLip hν γ = ∃ M : ℝ, ψ.IsSteinLipWith hν γ M := rfl

@[simp, grind =]
theorem isSteinLip_iff (hν : TensorPower.IsAdmissibleNorm ν) (γ : ℝ) (ψ : SteinJet ν S W k) :
    ψ.IsSteinLip hν γ ↔ ∃ M : ℝ, ψ.IsSteinLipWith hν γ M := Iff.rfl

/-- The Stein–Whitney `Lip(γ, S, W)` norm of `ψ`, defined as the infimum of all admissible
constants `M` with `ψ.IsSteinLipWith hν γ M`. -/
noncomputable def steinLipNorm (hν : TensorPower.IsAdmissibleNorm ν) (γ : ℝ)
    (ψ : SteinJet ν S W k) : ℝ :=
  sInf { M : ℝ | ψ.IsSteinLipWith hν γ M }

/-- Definitional unfolding of `SteinJet.steinLipNorm`. -/
theorem steinLipNorm_def (hν : TensorPower.IsAdmissibleNorm ν) (γ : ℝ) (ψ : SteinJet ν S W k) :
    ψ.steinLipNorm hν γ = sInf { M : ℝ | ψ.IsSteinLipWith hν γ M } := rfl

/-- `SteinJet.steinLipNorm` is unconditionally nonnegative. -/
theorem steinLipNorm_nonneg (hν : TensorPower.IsAdmissibleNorm ν) (γ : ℝ) (ψ : SteinJet ν S W k) :
    0 ≤ ψ.steinLipNorm hν γ := by
  rw [steinLipNorm_def]; exact Real.sInf_nonneg fun _ hM ↦ hM.1

/-- Monotonicity of `IsSteinLipWith` in the constant `M`. -/
theorem IsSteinLipWith.mono {hν : TensorPower.IsAdmissibleNorm ν} {γ M M' : ℝ}
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLipWith hν γ M) (hMM' : M ≤ M') :
    ψ.IsSteinLipWith hν γ M' :=
  ⟨hψ.1.trans hMM', fun l hl x ↦ (hψ.2.1 l hl x).trans hMM',
    fun l hl x y ↦ (hψ.2.2 l hl x y).trans
      (mul_le_mul_of_nonneg_right hMM' (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-- The infimum defining `SteinJet.steinLipNorm` is attained whenever `ψ.IsSteinLip hν γ`. -/
theorem isSteinLipWith_steinLipNorm {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ}
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ) :
    ψ.IsSteinLipWith hν γ (ψ.steinLipNorm hν γ) := by
  refine ⟨ψ.steinLipNorm_nonneg hν γ, fun l hl x ↦ le_csInf hψ fun M hM ↦ hM.2.1 l hl x,
    fun l hl x y ↦ ?_⟩
  by_cases hpow : ‖(y : V) - (x : V)‖ ^ (γ - (l : ℝ)) = 0
  · obtain ⟨M, hM⟩ := hψ
    have hrem := hM.2.2 l hl x y
    rw [hpow, mul_zero] at hrem ⊢; exact hrem
  · have hpos : 0 < ‖(y : V) - (x : V)‖ ^ (γ - (l : ℝ)) :=
      lt_of_le_of_ne (Real.rpow_nonneg (norm_nonneg _) _) (Ne.symm hpow)
    rw [← div_le_iff₀ hpos]
    exact le_csInf hψ fun M hM ↦ (div_le_iff₀ hpos).mpr (hM.2.2 l hl x y)

/-- Characterization `ψ.steinLipNorm hν γ ≤ M ↔ ψ.IsSteinLipWith hν γ M` when
`ψ.IsSteinLip hν γ`. -/
theorem steinLipNorm_le_iff {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ}
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ) {M : ℝ} :
    ψ.steinLipNorm hν γ ≤ M ↔ ψ.IsSteinLipWith hν γ M :=
  ⟨fun h ↦ (isSteinLipWith_steinLipNorm hψ).mono h, fun h ↦ csInf_le ⟨0, fun _ hN ↦ hN.1⟩ h⟩

/-- Operator-norm bound for components of `ψ` in terms of `steinLipNorm`. -/
theorem norm_deriv_le_steinLipNorm {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ}
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ) {l : ℕ} (hl : l ≤ k) (x : S) :
    ‖ψ.deriv l x‖ ≤ ψ.steinLipNorm hν γ := (isSteinLipWith_steinLipNorm hψ).2.1 l hl x

/-- Remainder bound for `ψ` in terms of `steinLipNorm`. -/
theorem norm_taylorRemainder_le_steinLipNorm {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ}
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ) {l : ℕ} (hl : l ≤ k) (x y : S) :
    ‖ψ.taylorRemainder hν l x y‖ ≤ ψ.steinLipNorm hν γ * ‖(y : V) - (x : V)‖ ^ (γ - (l : ℝ)) :=
  (isSteinLipWith_steinLipNorm hψ).2.2 l hl x y

/-- Zero jet satisfies `IsSteinLipWith hν γ 0`. -/
theorem isSteinLipWith_zero (hν : TensorPower.IsAdmissibleNorm ν) (γ : ℝ) :
    (0 : SteinJet ν S W k).IsSteinLipWith hν γ 0 :=
  ⟨le_rfl, fun _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩

/-- Zero jet satisfies `IsSteinLip hν γ`. -/
theorem isSteinLip_zero (hν : TensorPower.IsAdmissibleNorm ν) (γ : ℝ) :
    (0 : SteinJet ν S W k).IsSteinLip hν γ := ⟨0, isSteinLipWith_zero hν γ⟩

@[simp, grind =]
theorem steinLipNorm_zero (hν : TensorPower.IsAdmissibleNorm ν) (γ : ℝ) :
    (0 : SteinJet ν S W k).steinLipNorm hν γ = 0 :=
  le_antisymm ((steinLipNorm_le_iff (isSteinLip_zero hν γ)).mpr (isSteinLipWith_zero hν γ))
    (steinLipNorm_nonneg hν γ _)

/-- Triangle-inequality closure for `IsSteinLipWith`. -/
theorem IsSteinLipWith.add {hν : TensorPower.IsAdmissibleNorm ν} {γ M₁ M₂ : ℝ}
    {ψ₁ ψ₂ : SteinJet ν S W k} (h₁ : ψ₁.IsSteinLipWith hν γ M₁) (h₂ : ψ₂.IsSteinLipWith hν γ M₂) :
    (ψ₁ + ψ₂).IsSteinLipWith hν γ (M₁ + M₂) :=
  ⟨add_nonneg h₁.1 h₂.1,
    fun l hl x ↦ by
      rw [deriv_add]
      exact (norm_add_le _ _).trans (add_le_add (h₁.2.1 l hl x) (h₂.2.1 l hl x)),
    fun l hl x y ↦ by
      rw [taylorRemainder_add]
      exact (norm_add_le _ _).trans ((add_le_add (h₁.2.2 l hl x y) (h₂.2.2 l hl x y)).trans_eq
        (add_mul _ _ _).symm)⟩

/-- Closure of `IsSteinLip` under addition. -/
theorem IsSteinLip.add {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ}
    {ψ₁ ψ₂ : SteinJet ν S W k} (h₁ : ψ₁.IsSteinLip hν γ) (h₂ : ψ₂.IsSteinLip hν γ) :
    (ψ₁ + ψ₂).IsSteinLip hν γ :=
  let ⟨M₁, h₁⟩ := h₁; let ⟨M₂, h₂⟩ := h₂; ⟨M₁ + M₂, h₁.add h₂⟩

/-- Subadditivity of `SteinJet.steinLipNorm`. -/
theorem steinLipNorm_add_le {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ}
    {ψ₁ ψ₂ : SteinJet ν S W k} (h₁ : ψ₁.IsSteinLip hν γ) (h₂ : ψ₂.IsSteinLip hν γ) :
    (ψ₁ + ψ₂).steinLipNorm hν γ ≤ ψ₁.steinLipNorm hν γ + ψ₂.steinLipNorm hν γ :=
  (steinLipNorm_le_iff (h₁.add h₂)).mpr
    ((isSteinLipWith_steinLipNorm h₁).add (isSteinLipWith_steinLipNorm h₂))

/-- Negation invariance of `IsSteinLipWith`. -/
theorem IsSteinLipWith.neg {hν : TensorPower.IsAdmissibleNorm ν} {γ M : ℝ}
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLipWith hν γ M) : (-ψ).IsSteinLipWith hν γ M :=
  ⟨hψ.1, fun l hl x ↦ by simpa only [deriv_neg, norm_neg] using hψ.2.1 l hl x,
    fun l hl x y ↦ by simpa only [taylorRemainder_neg, norm_neg] using hψ.2.2 l hl x y⟩

/-- Closure of `IsSteinLip` under negation. -/
theorem IsSteinLip.neg {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ}
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ) : (-ψ).IsSteinLip hν γ :=
  let ⟨M, hM⟩ := hψ; ⟨M, hM.neg⟩

@[simp, grind =]
theorem steinLipNorm_neg (hν : TensorPower.IsAdmissibleNorm ν) (γ : ℝ) (ψ : SteinJet ν S W k) :
    (-ψ).steinLipNorm hν γ = ψ.steinLipNorm hν γ := by
  rw [steinLipNorm_def, steinLipNorm_def]
  congr 1; ext M
  change (-ψ).IsSteinLipWith hν γ M ↔ ψ.IsSteinLipWith hν γ M
  exact ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Closure of `IsSteinLip` under subtraction. -/
theorem IsSteinLip.sub {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ}
    {ψ₁ ψ₂ : SteinJet ν S W k} (h₁ : ψ₁.IsSteinLip hν γ) (h₂ : ψ₂.IsSteinLip hν γ) :
    (ψ₁ - ψ₂).IsSteinLip hν γ := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Triangle inequality for `SteinJet.steinLipNorm` under subtraction. -/
theorem steinLipNorm_sub_le {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ}
    {ψ₁ ψ₂ : SteinJet ν S W k} (h₁ : ψ₁.IsSteinLip hν γ) (h₂ : ψ₂.IsSteinLip hν γ) :
    (ψ₁ - ψ₂).steinLipNorm hν γ ≤ ψ₁.steinLipNorm hν γ + ψ₂.steinLipNorm hν γ := by
  rw [sub_eq_add_neg]
  exact (steinLipNorm_add_le h₁ h₂.neg).trans_eq (by rw [steinLipNorm_neg])

/-- Scalar multiplication rule for `IsSteinLipWith`. -/
theorem IsSteinLipWith.smul {hν : TensorPower.IsAdmissibleNorm ν} {γ M : ℝ}
    (c : ℝ) {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLipWith hν γ M) :
    (c • ψ).IsSteinLipWith hν γ (|c| * M) :=
  ⟨mul_nonneg (abs_nonneg c) hψ.1,
    fun l hl x ↦ by
      rw [deriv_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hψ.2.1 l hl x) (abs_nonneg c),
    fun l hl x y ↦ by
      rw [taylorRemainder_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hψ.2.2 l hl x y) (abs_nonneg c)⟩

/-- Closure of `IsSteinLip` under scalar multiplication. -/
theorem IsSteinLip.smul {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ}
    (c : ℝ) {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ) :
    (c • ψ).IsSteinLip hν γ := let ⟨M, hM⟩ := hψ; ⟨|c| * M, hM.smul c⟩

@[simp, grind =]
theorem steinLipNorm_smul (hν : TensorPower.IsAdmissibleNorm ν) (γ c : ℝ) (ψ : SteinJet ν S W k) :
    (c • ψ).steinLipNorm hν γ = |c| * ψ.steinLipNorm hν γ := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    by_cases hψ : ψ.IsSteinLip hν γ
    · refine le_antisymm ?_ ?_
      · exact (steinLipNorm_le_iff (hψ.smul c)).mpr
          ((isSteinLipWith_steinLipNorm hψ).smul c)
      · have hinv := (steinLipNorm_le_iff hψ).mpr
            (by simpa only [inv_smul_smul₀ hc] using
              (isSteinLipWith_steinLipNorm (hψ.smul c)).smul c⁻¹)
        rw [abs_inv] at hinv
        have hmul := mul_le_mul_of_nonneg_left hinv hc_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul
    · have hnot : ¬ (c • ψ).IsSteinLip hν γ := fun h ↦
        hψ (by simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹)
      have h1 : { M : ℝ | ψ.IsSteinLipWith hν γ M } = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun M hM ↦ hψ ⟨M, hM⟩
      have h2 : { M : ℝ | (c • ψ).IsSteinLipWith hν γ M } = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun M hM ↦ hnot ⟨M, hM⟩
      rw [steinLipNorm_def, steinLipNorm_def, h1, h2, Real.sInf_empty, mul_zero]

/-- Definiteness of `SteinJet.steinLipNorm` for `ψ.IsSteinLip hν γ`. -/
theorem steinLipNorm_eq_zero_iff {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ}
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ) :
    ψ.steinLipNorm hν γ = 0 ↔ ψ = 0 := by
  refine ⟨fun h ↦ ext_deriv fun l hl x ↦ ?_, fun h ↦ h ▸ steinLipNorm_zero hν γ⟩
  have hle := norm_deriv_le_steinLipNorm hψ hl x
  rw [h] at hle
  have hnorm : ‖ψ.deriv l x‖ = 0 := le_antisymm hle (norm_nonneg _)
  ext v
  have hv := (ψ.deriv l x).norm_evalTensor_le v
  rw [hnorm, zero_mul] at hv
  rw [deriv_zero, TensorPower.SymmetricCLM.evalTensor_zero]
  exact norm_eq_zero.mp (le_antisymm hv (norm_nonneg _))

/-- Restriction to a subset `T ⊆ S` preserves `IsSteinLipWith`. -/
theorem IsSteinLipWith.restrict {hν : TensorPower.IsAdmissibleNorm ν} {γ M : ℝ}
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLipWith hν γ M) {T : Set V} (hTS : T ⊆ S) :
    (ψ.restrict hTS).IsSteinLipWith hν γ M :=
  ⟨hψ.1,
    fun l hl x ↦ by simpa only [deriv_restrict] using hψ.2.1 l hl ⟨x.1, hTS x.2⟩,
    fun l hl x y ↦ by
      simpa only [taylorRemainder_restrict] using hψ.2.2 l hl ⟨x.1, hTS x.2⟩ ⟨y.1, hTS y.2⟩⟩

/-- Restriction to a subset `T ⊆ S` preserves `IsSteinLip`. -/
theorem IsSteinLip.restrict {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ}
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ) {T : Set V} (hTS : T ⊆ S) :
    (ψ.restrict hTS).IsSteinLip hν γ := let ⟨M, hM⟩ := hψ; ⟨M, hM.restrict hTS⟩

/-- Restriction to a subset `T ⊆ S` does not increase `steinLipNorm`. -/
theorem steinLipNorm_restrict_le {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ}
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ) {T : Set V} (hTS : T ⊆ S) :
    (ψ.restrict hTS).steinLipNorm hν γ ≤ ψ.steinLipNorm hν γ :=
  (steinLipNorm_le_iff (hψ.restrict hTS)).mpr
    ((isSteinLipWith_steinLipNorm hψ).restrict hTS)

/-- $C^0$ pointwise bound on `ψ.evalZero` by `ψ.steinLipNorm hν γ`. -/
theorem norm_evalZero_le_steinLipNorm {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ}
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ) (x : S) :
    ‖ψ.evalZero x‖ ≤ ψ.steinLipNorm hν γ := by
  rw [norm_evalZero hν]; exact norm_deriv_le_steinLipNorm hψ (Nat.zero_le k) x

/-- Proposal approximation bound: `‖ψ.evalZero y - ψ.proposalPoly x y‖ ≤ ‖ψ‖ * ‖y - x‖ ^ γ`. -/
theorem norm_evalZero_sub_proposalPoly_le {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ}
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ) (x y : S) :
    ‖ψ.evalZero y - ψ.proposalPoly x (y : V)‖ ≤
      ψ.steinLipNorm hν γ * ‖(y : V) - (x : V)‖ ^ γ := by
  rw [norm_evalZero_sub_proposalPoly hν]
  simpa only [Nat.cast_zero, sub_zero] using
    norm_taylorRemainder_le_steinLipNorm hψ (Nat.zero_le k) x y

/-- Neighbourhood approximation corollary: for any `ε > 0` and nonzero jet `ψ`, taking
`δ := (ε / ‖ψ‖) ^ (1 / γ)` yields `‖ψ.evalZero y - ψ.proposalPoly x y‖ ≤ ε` on `closedBall x δ ∩ S`.
-/
theorem exists_ball_subset_norm_evalZero_sub_proposalPoly_le
    {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ} (hγ : 0 < γ)
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ) (hψ0 : ψ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ = (ε / ψ.steinLipNorm hν γ) ^ (1 / γ) ∧
      ∀ x y : S, dist (y : V) (x : V) ≤ δ → ‖ψ.evalZero y - ψ.proposalPoly x (y : V)‖ ≤ ε := by
  have hnorm_pos : 0 < ψ.steinLipNorm hν γ :=
    lt_of_le_of_ne (ψ.steinLipNorm_nonneg hν γ) fun h ↦
      hψ0 ((steinLipNorm_eq_zero_iff hψ).mp h.symm)
  let δ : ℝ := (ε / ψ.steinLipNorm hν γ) ^ (1 / γ)
  refine ⟨δ, Real.rpow_pos_of_pos (div_pos hε hnorm_pos) _, rfl, fun x y hyx ↦ ?_⟩
  have hpow : ‖(y : V) - (x : V)‖ ^ γ ≤ ε / ψ.steinLipNorm hν γ := by
    have h1 := Real.rpow_le_rpow (norm_nonneg _) (by rwa [dist_eq_norm] at hyx : _ ≤ δ) hγ.le
    dsimp only [δ] at h1
    rwa [← Real.rpow_mul (div_pos hε hnorm_pos).le, one_div_mul_cancel hγ.ne', Real.rpow_one] at h1
  exact (norm_evalZero_sub_proposalPoly_le hψ x y).trans
    ((mul_le_mul_of_nonneg_left hpow hnorm_pos.le).trans_eq (mul_div_cancel₀ ε hnorm_pos.ne'))

private lemma tprodPow_zero_eq_gOne' (x : V) :
    TensorPower.tprodPow ℝ 0 x = GradedMonoid.GOne.one (A := fun n ↦ ⨂[ℝ]^n V) := by
  rw [TensorPower.tprodPow_def, TensorPower.gOne_def]
  congr 1; exact Subsingleton.elim _ _

/-- Bound on the truncated Taylor tail sum `∑_{s=a}^k (1/s!) ψ^{(s)}(x)[h^{⊗ s}]` when `‖h‖ ≤ 1`.
-/
theorem norm_sum_Ico_deriv_tprodPow_le {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ}
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ) (a : ℕ) (x : S) {h : V} (hh : ‖h‖ ≤ 1) :
    ‖∑ s ∈ Finset.Ico a (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s x).evalTensor (TensorPower.tprodPow ℝ s h)‖ ≤
      (ψ.steinLipNorm hν γ * ∑ s ∈ Finset.Ico a (k + 1), ((s.factorial : ℝ)⁻¹)) * ‖h‖ ^ a := by
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ s ∈ Finset.Ico a (k + 1),
        ‖((s.factorial : ℝ)⁻¹) • (ψ.deriv s x).evalTensor (TensorPower.tprodPow ℝ s h)‖
      ≤ ∑ s ∈ Finset.Ico a (k + 1), ((s.factorial : ℝ)⁻¹) * ψ.steinLipNorm hν γ * ‖h‖ ^ s := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2
        calc
          ((s.factorial : ℝ)⁻¹) * ‖(ψ.deriv s x).evalTensor (TensorPower.tprodPow ℝ s h)‖
            ≤ ((s.factorial : ℝ)⁻¹) * (‖ψ.deriv s x‖ * ‖h‖ ^ s) := by
              have hle := (ψ.deriv s x).norm_evalTensor_le (TensorPower.tprodPow ℝ s h)
              rw [hν.tprodPow_eq] at hle
              exact mul_le_mul_of_nonneg_left hle (by positivity)
          _ ≤ ((s.factorial : ℝ)⁻¹) * (ψ.steinLipNorm hν γ * ‖h‖ ^ s) := by
              gcongr; exact norm_deriv_le_steinLipNorm hψ hs_le x
          _ = ((s.factorial : ℝ)⁻¹) * ψ.steinLipNorm hν γ * ‖h‖ ^ s := by ring
    _ ≤ ∑ s ∈ Finset.Ico a (k + 1), ((s.factorial : ℝ)⁻¹) * ψ.steinLipNorm hν γ * ‖h‖ ^ a := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hpow : ‖h‖ ^ s ≤ ‖h‖ ^ a :=
          pow_le_pow_of_le_one (norm_nonneg _) hh (Finset.mem_Ico.mp hs).1
        have := ψ.steinLipNorm_nonneg hν γ
        gcongr
    _ = (ψ.steinLipNorm hν γ * ∑ s ∈ Finset.Ico a (k + 1), ((s.factorial : ℝ)⁻¹)) * ‖h‖ ^ a := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Continuity of `ψ.evalZero` on `S` when `ψ.IsSteinLip hν γ` and `γ > k`. -/
theorem continuous_evalZero {hν : TensorPower.IsAdmissibleNorm ν} {γ : ℝ} (hγ : (k : ℝ) < γ)
    {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ) :
    Continuous ψ.evalZero := by
  have hγ_pos : 0 < γ := lt_of_le_of_lt (Nat.cast_nonneg k) hγ
  rw [Metric.continuous_iff]
  intro x ε hε
  let M := ψ.steinLipNorm hν γ
  have hM : 0 ≤ M := ψ.steinLipNorm_nonneg hν γ
  let B : ℝ := M * ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹)
  have hB : 0 ≤ B := mul_nonneg hM (Finset.sum_nonneg fun _ _ ↦ by positivity)
  let δ : ℝ := min 1 (min (ε / (2 * (B + 1))) ((ε / (2 * (M + 1))) ^ (1 / γ)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (div_pos hε (by positivity))
    (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _))
  refine ⟨δ, hδ_pos, fun y hyx ↦ ?_⟩
  have hdyx : ‖(y : V) - (x : V)‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hyx
  have h_poly_sub : ψ.proposalPoly x (y : V) - ψ.evalZero x =
      ∑ s ∈ Finset.Ico 1 (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s x).evalTensor (TensorPower.tprodPow ℝ s ((y : V) - (x : V))) := by
    rw [proposalPoly_def, evalZero_def]
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun s ↦ ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s x).evalTensor (TensorPower.tprodPow ℝ s ((y : V) - (x : V))))
      (show 1 ≤ k + 1 by omega)
    rw [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_smul, tprodPow_zero_eq_gOne'] at hsplit
    rw [← hsplit]; abel
  have h_poly_norm : ‖ψ.proposalPoly x (y : V) - ψ.evalZero x‖ ≤ B * ‖(y : V) - (x : V)‖ := by
    rw [h_poly_sub]
    simpa only [pow_one] using norm_sum_Ico_deriv_tprodPow_le hψ 1 x
      (hdyx.le.trans (min_le_left _ _))
  have hpow : ‖(y : V) - (x : V)‖ ^ γ ≤ ε / (2 * (M + 1)) := by
    have h1 := Real.rpow_le_rpow (norm_nonneg _)
      (hdyx.le.trans ((min_le_right _ _).trans (min_le_right _ _))) hγ_pos.le
    rwa [← Real.rpow_mul (div_pos hε (by positivity)).le, one_div_mul_cancel hγ_pos.ne',
      Real.rpow_one] at h1
  have h1 : ‖ψ.evalZero y - ψ.proposalPoly x (y : V)‖ < ε / 2 := calc
    ‖ψ.evalZero y - ψ.proposalPoly x (y : V)‖
      ≤ M * ‖(y : V) - (x : V)‖ ^ γ := norm_evalZero_sub_proposalPoly_le hψ x y
    _ ≤ M * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hpow hM
    _ < (M + 1) * (ε / (2 * (M + 1))) :=
        mul_lt_mul_of_pos_right (lt_add_one M) (div_pos hε (by positivity))
    _ = ε / 2 := by field_simp
  have h2 : ‖ψ.proposalPoly x (y : V) - ψ.evalZero x‖ < ε / 2 := calc
    ‖ψ.proposalPoly x (y : V) - ψ.evalZero x‖
      ≤ B * ‖(y : V) - (x : V)‖ := h_poly_norm
    _ ≤ B * (ε / (2 * (B + 1))) :=
        mul_le_mul_of_nonneg_left (hdyx.le.trans ((min_le_right _ _).trans (min_le_left _ _))) hB
    _ < (B + 1) * (ε / (2 * (B + 1))) :=
        mul_lt_mul_of_pos_right (lt_add_one B) (div_pos hε (by positivity))
    _ = ε / 2 := by field_simp
  rw [dist_eq_norm, show ψ.evalZero y - ψ.evalZero x =
    (ψ.evalZero y - ψ.proposalPoly x (y : V)) + (ψ.proposalPoly x (y : V) - ψ.evalZero x) by abel]
  exact ((norm_add_le _ _).trans_lt (add_lt_add h1 h2)).trans_eq (add_halves ε)

/-- Degree-0 characterization: `ofFun hν f` lies in `Lip(γ, S, W)` with constant `M` iff
`0 ≤ M`, `∀ x, ‖f x‖ ≤ M`, and `∀ x y, ‖f y - f x‖ ≤ M * ‖y - x‖ ^ γ`. -/
theorem isSteinLipWith_ofFun_iff (hν : TensorPower.IsAdmissibleNorm ν) (f : S → W)
    {γ M : ℝ} :
    (ofFun hν f).IsSteinLipWith hν γ M ↔
      0 ≤ M ∧ (∀ x : S, ‖f x‖ ≤ M) ∧ (∀ x y : S, ‖f y - f x‖ ≤ M * ‖(y : V) - (x : V)‖ ^ γ) := by
  have hrem : ∀ x y : S, ‖(ofFun hν f).taylorRemainder hν 0 x y‖ = ‖f y - f x‖ := fun x y ↦ by
    rw [← norm_evalZero_sub_proposalPoly hν, evalZero_ofFun, proposalPoly_def, Finset.range_one,
      Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      tprodPow_zero_eq_gOne', ← evalZero_def, evalZero_ofFun]
  rw [isSteinLipWith_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine ⟨fun h x ↦ ?_, fun h l hl x ↦ ?_⟩
    · have hx := h 0 le_rfl x; rwa [← norm_evalZero hν, evalZero_ofFun] at hx
    · obtain rfl : l = 0 := Nat.le_zero.mp hl
      rw [← norm_evalZero hν, evalZero_ofFun]; exact h x
  · refine ⟨fun h x y ↦ ?_, fun h l hl x y ↦ ?_⟩
    · simpa only [Nat.cast_zero, sub_zero, hrem] using h 0 le_rfl x y
    · obtain rfl : l = 0 := Nat.le_zero.mp hl
      simpa only [Nat.cast_zero, sub_zero, hrem] using h x y

/-- Interior first-order Fréchet differentiability: when `1 ≤ k`, `γ > k`, `ψ.IsSteinLip hν γ`,
`x : S` satisfies `(x : V) ∈ interior S`, and `f : V → W` agrees with `ψ.evalZero` on `S`, then
`HasFDerivAt f (levelOneLinearIsometryEquiv hν (ψ.deriv 1 x)) x`. -/
theorem hasFDerivAt_of_mem_interior {hν : TensorPower.IsAdmissibleNorm ν} (hk : 1 ≤ k)
    {γ : ℝ} (hγ : (k : ℝ) < γ) {ψ : SteinJet ν S W k} (hψ : ψ.IsSteinLip hν γ)
    {f : V → W} (hf : ∀ y : S, f (y : V) = ψ.evalZero y) (x : S) (hx : (x : V) ∈ interior S) :
    HasFDerivAt f (TensorPower.SymmetricCLM.levelOneLinearIsometryEquiv hν (ψ.deriv 1 x))
      (x : V) := by
  let L : V →L[ℝ] W := TensorPower.SymmetricCLM.levelOneLinearIsometryEquiv hν (ψ.deriv 1 x)
  have h1_lt_γ : (1 : ℝ) < γ := lt_of_le_of_lt (by exact_mod_cast hk) hγ
  let M : ℝ := ψ.steinLipNorm hν γ
  have hM : 0 ≤ M := ψ.steinLipNorm_nonneg hν γ
  let B : ℝ := M * ∑ s ∈ Finset.Ico 2 (k + 1), ((s.factorial : ℝ)⁻¹)
  have hB : 0 ≤ B := mul_nonneg hM (Finset.sum_nonneg fun _ _ ↦ by positivity)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let δ : ℝ := min 1 (min r (min (c / (2 * (B + 1))) ((c / (2 * (M + 1))) ^ (1 / (γ - 1)))))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hr_pos (lt_min (div_pos hc (by positivity))
    (Real.rpow_pos_of_pos (div_pos hc (by positivity)) _)))
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hx_mem : (x : V) + h ∈ S := hr_ball <| by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using
      hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  let y : S := ⟨(x : V) + h, hx_mem⟩
  have hyx : (y : V) - (x : V) = h := by simp [y]
  rw [hf y, hf x]
  have h_poly_sub : ψ.proposalPoly x (y : V) - ψ.evalZero x - L h =
      ∑ s ∈ Finset.Ico 2 (k + 1), ((s.factorial : ℝ)⁻¹) •
        (ψ.deriv s x).evalTensor (TensorPower.tprodPow ℝ s h) := by
    rw [proposalPoly_def, evalZero_def, hyx]
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun s ↦ ((s.factorial : ℝ)⁻¹) • (ψ.deriv s x).evalTensor (TensorPower.tprodPow ℝ s h))
      (show 2 ≤ k + 1 by omega)
    have hr2 : Finset.range 2 = {0, 1} := by decide
    rw [hr2, Finset.sum_pair (by decide), Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      Nat.factorial_one, Nat.cast_one, inv_one, one_smul, tprodPow_zero_eq_gOne'] at hsplit
    have h1 : (ψ.deriv 1 x).evalTensor (TensorPower.tprodPow ℝ 1 h) = L h := by simp [L]
    rw [h1] at hsplit
    rw [← hsplit]; abel
  have h_poly_bound : ‖ψ.proposalPoly x (y : V) - ψ.evalZero x - L h‖ ≤ B * ‖h‖ ^ 2 := by
    rw [h_poly_sub]; exact norm_sum_Ico_deriv_tprodPow_le hψ 2 x (hh.le.trans (min_le_left _ _))
  have h_rem_bound : ‖ψ.evalZero y - ψ.proposalPoly x (y : V)‖ ≤ M * ‖h‖ ^ γ := by
    simpa only [hyx] using norm_evalZero_sub_proposalPoly_le hψ x y
  have h_rem_c : M * ‖h‖ ^ γ ≤ (c / 2) * ‖h‖ := by
    by_cases hh0 : ‖h‖ = 0
    · rw [hh0, Real.zero_rpow (by linarith), mul_zero, mul_zero]
    · have hhpos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)
      have hpow : ‖h‖ ^ (γ - 1) ≤ c / (2 * (M + 1)) := by
        have h1 := Real.rpow_le_rpow (norm_nonneg h)
          (hh.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
          (sub_pos.mpr h1_lt_γ).le
        rwa [← Real.rpow_mul (div_pos hc (by positivity)).le,
          one_div_mul_cancel (sub_pos.mpr h1_lt_γ).ne', Real.rpow_one] at h1
      calc
        M * ‖h‖ ^ γ = M * (‖h‖ ^ (γ - 1) * ‖h‖) := by
            congr 1; rw [← Real.rpow_add_one hhpos.ne' (γ - 1), sub_add_cancel]
        _ ≤ M * (c / (2 * (M + 1)) * ‖h‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (norm_nonneg h)) hM
        _ ≤ (M + 1) * (c / (2 * (M + 1)) * ‖h‖) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) (norm_nonneg h))
        _ = (c / 2) * ‖h‖ := by field_simp
  have h_poly_c : B * ‖h‖ ^ 2 ≤ (c / 2) * ‖h‖ := by
    have hle1 : ‖h‖ ≤ c / (2 * (B + 1)) :=
      hh.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc
      B * ‖h‖ ^ 2 = B * ‖h‖ * ‖h‖ := by ring
      _ ≤ B * (c / (2 * (B + 1))) * ‖h‖ := by gcongr
      _ ≤ (B + 1) * (c / (2 * (B + 1))) * ‖h‖ := by gcongr; linarith
      _ = (c / 2) * ‖h‖ := by field_simp
  rw [show ψ.evalZero y - ψ.evalZero x - L h =
    (ψ.evalZero y - ψ.proposalPoly x (y : V)) +
      (ψ.proposalPoly x (y : V) - ψ.evalZero x - L h) by abel]
  calc
    ‖(ψ.evalZero y - ψ.proposalPoly x (y : V)) +
        (ψ.proposalPoly x (y : V) - ψ.evalZero x - L h)‖
      ≤ ‖ψ.evalZero y - ψ.proposalPoly x (y : V)‖ +
          ‖ψ.proposalPoly x (y : V) - ψ.evalZero x - L h‖ := norm_add_le _ _
    _ ≤ M * ‖h‖ ^ γ + B * ‖h‖ ^ 2 := add_le_add h_rem_bound h_poly_bound
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := add_le_add h_rem_c h_poly_c
    _ = c * ‖h‖ := by ring

end SteinJet

end SteinLip

/-! ### Bundled normed vector space `SteinLipSpace` -/

section SteinLipSpaceSection

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (ν : ∀ n : ℕ, Seminorm ℝ (⨂[ℝ]^n V)) (hν : TensorPower.IsAdmissibleNorm ν)
  (S : Set V) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (k : ℕ) (γ : ℝ)

/-- Submodule of `SteinJet ν S W k` consisting of jets satisfying `SteinJet.IsSteinLip hν γ`. -/
def steinLipSubmodule : Submodule ℝ (SteinJet ν S W k) where
  carrier := { ψ : SteinJet ν S W k | ψ.IsSteinLip hν γ }
  zero_mem' := SteinJet.isSteinLip_zero hν γ
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

@[simp, grind =]
theorem mem_steinLipSubmodule_iff (ψ : SteinJet ν S W k) :
    ψ ∈ steinLipSubmodule ν hν S W k γ ↔ ψ.IsSteinLip hν γ := Iff.rfl

/-- The normed vector space `Lip(γ, S, W)` of Stein–Whitney jets on `S : Set V` with values in `W`.
-/
abbrev SteinLipSpace : Type _ :=
  ↥(steinLipSubmodule ν hν S W k γ)

namespace SteinLipSpace

variable {ν hν S W k γ}

noncomputable instance : Norm (SteinLipSpace ν hν S W k γ) where
  norm ψ := ψ.1.steinLipNorm hν γ

/-- Norm formula on `SteinLipSpace`: `‖ψ‖ = ψ.1.steinLipNorm hν γ`. -/
@[simp, grind =]
theorem norm_def (ψ : SteinLipSpace ν hν S W k γ) :
    ‖ψ‖ = ψ.1.steinLipNorm hν γ := rfl

/-- Normed space core data for `SteinLipSpace`. -/
theorem normSpaceCore :
    NormedSpace.Core ℝ (SteinLipSpace ν hν S W k γ) where
  norm_nonneg ψ := ψ.1.steinLipNorm_nonneg hν γ
  norm_eq_zero_iff ψ := by
    simpa only [norm_def, Subtype.ext_iff, ZeroMemClass.coe_zero] using
      SteinJet.steinLipNorm_eq_zero_iff ψ.2
  norm_smul c ψ := by
    simpa only [norm_def, Real.norm_eq_abs, SetLike.val_smul] using
      SteinJet.steinLipNorm_smul hν γ c ψ.1
  norm_triangle ψ₁ ψ₂ := by
    simpa only [norm_def, Submodule.coe_add] using
      SteinJet.steinLipNorm_add_le ψ₁.2 ψ₂.2

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (SteinLipSpace ν hν S W k γ) :=
  NormedAddCommGroup.ofCore normSpaceCore

noncomputable instance instNormedSpace :
    NormedSpace ℝ (SteinLipSpace ν hν S W k γ) :=
  NormedSpace.ofCore normSpaceCore

end SteinLipSpace

end SteinLipSpaceSection

end Papers.arxiv_2404_06849
