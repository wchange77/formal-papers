module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clauson Carvalho da Silva, Christian
   Lessig, "Variational symplectic diagonally implicit Runge-Kutta methods for isospectral
   systems", arXiv:2112.13721v1, https://arxiv.org/abs/2112.13721v1, DOI:
   https://doi.org/10.1007/s10543-022-00932-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.SymplecticDIRK
public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator
public import Papers.arxiv_2112_13721.LiePoisson
public import Papers.arxiv_2112_13721.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Variational Symplectic Diagonally Implicit Runge--Kutta Methods (`arXiv:2112.13721`, Section 4)

Formalization of the discrete variational principle and discrete Euler--Poincar\'e theorem of
Section 4 (`variational.tex`, lines 9--190), proving all results
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Quadratic full-step
coadjoint agreement with Section 3, continuous vs. discrete similarity invariants, and the Gawlik
et al. half-step comparison are proved in `Papers.«arxiv-2112.13721».VariationalComparison`.

## Main declarations
* Frobenius adjoint & coadjoint action: `frobeniusAdjoint`, `adConjCLM`, `coadjointAction`.
* Reduced Lagrangian, discrete action & flattening: `reducedLagrangian`, `sdirkDiscreteAction`,
  `flattenMacroTrajectory`, `sdirkDiscreteAction_eq_discreteActionSum`,
  `isFixedEndpointVariation_flattenMacroTrajectory`.
* Variational SDIRK theorem: `IsSDIRKStageUpdate`, `IsDiscreteEulerPoincare`,
  `sdirk_summation_by_parts`, `hasDerivAt_sdirkDiscreteAction_general`,
  `variational_generalSDIRK_retraction_iff`, `variational_generalSDIRK_scaledCayley_iff`.

## Source correspondence
* `variational.tex`, Theorem `\label{th:variational_generalSDIRK}`
  (`eq:group_update_generalSDIRK`, `eq:discrete_euler_poincare`, and summation-by-parts proof).

## Formalization notes
* Theorem `\label{th:variational_generalSDIRK}`: repaired with Frobenius self-adjoint `M`
  (`B⁻¹(ξᴴ) = M ξ`), cf. Erratum 4a in `Papers.«arxiv-2112.13721».ErrataVariational`, together
  with the tacit non-degeneracy conditions `h ≠ 0` and `∀ i, b i ≠ 0`.
-/

public section

namespace Papers.arxiv_2112_13721

open Filter Matrix Topology
open scoped Matrix Matrix.Norms.Frobenius

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Frobenius Adjoint and Coadjoint Action -/

section FrobeniusAdjoint

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

private lemma real_inner_single (A : Matrix n n 𝕜) (i j : n) (c : 𝕜) :
    inner ℝ A (Matrix.single i j c) = RCLike.re (star (A i j) * c) := by
  rw [Matrix.frobeniusRealInner_eq_trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i] <;> simp_all [eq_comm]

private lemma matrix_eq_sum_re_im_single (η : Matrix n n 𝕜) :
    η = ∑ i : n, ∑ j : n, (RCLike.re (η i j) • Matrix.single i j (1 : 𝕜) +
      RCLike.im (η i j) • Matrix.single i j (RCLike.I : 𝕜)) := by
  ext a b; simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
    RCLike.real_smul_eq_coe_mul]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b] <;> simp_all [RCLike.re_add_im]

/-- Adjoint `L† : M_n(𝕜) →L[ℝ] M_n(𝕜)` of an `ℝ`-linear map with respect to `⟪A, B⟫_ℝ`. -/
noncomputable def frobeniusAdjoint (L : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) :
    Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun μ ↦ Matrix.of fun i j ↦
        (inner ℝ μ (L (Matrix.single i j (1 : 𝕜))) : 𝕜) +
          (inner ℝ μ (L (Matrix.single i j (RCLike.I : 𝕜))) : 𝕜) * (RCLike.I : 𝕜)
      map_add' := fun _ _ ↦ by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply, inner_add_left, RCLike.ofReal_add]
        ring
      map_smul' := fun _ _ ↦ by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, frobInnerSmulLeft,
          RCLike.ofReal_mul, RCLike.real_smul_eq_coe_mul, RingHom.id_apply]; ring }

/-- Definitional unfolding of `frobeniusAdjoint`. -/
theorem frobeniusAdjoint_def (L : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) :
    frobeniusAdjoint L = LinearMap.toContinuousLinearMap
      { toFun := fun μ ↦ Matrix.of fun i j ↦
          (inner ℝ μ (L (Matrix.single i j (1 : 𝕜))) : 𝕜) +
            (inner ℝ μ (L (Matrix.single i j (RCLike.I : 𝕜))) : 𝕜) * (RCLike.I : 𝕜)
        map_add' := fun _ _ ↦ by
          ext i j; simp only [Matrix.of_apply, Matrix.add_apply, inner_add_left, RCLike.ofReal_add]
          ring
        map_smul' := fun _ _ ↦ by
          ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, frobInnerSmulLeft,
            RCLike.ofReal_mul, RCLike.real_smul_eq_coe_mul, RingHom.id_apply]; ring } := by rfl

/-- Entrywise evaluation of `frobeniusAdjoint L μ`. -/
@[simp, grind =]
theorem frobeniusAdjoint_apply (L : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) (μ : Matrix n n 𝕜) (i j : n) :
    frobeniusAdjoint L μ i j =
      (inner ℝ μ (L (Matrix.single i j (1 : 𝕜))) : 𝕜) +
        (inner ℝ μ (L (Matrix.single i j (RCLike.I : 𝕜))) : 𝕜) * (RCLike.I : 𝕜) := by rfl

/-- Defining adjoint property `⟪L† μ, η⟫_ℝ = ⟪μ, L η⟫_ℝ`. -/
theorem frobeniusRealInner_frobeniusAdjoint_left (L : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜)
    (μ η : Matrix n n 𝕜) : inner ℝ (frobeniusAdjoint L μ) η = inner ℝ μ (L η) := by
  have h1 (i j : n) : inner ℝ (frobeniusAdjoint L μ) (Matrix.single i j (1 : 𝕜)) =
      inner ℝ μ (L (Matrix.single i j (1 : 𝕜))) := by
    rw [real_inner_single, frobeniusAdjoint_apply]; simp [RCLike.star_def, RCLike.mul_re]
  have hI (i j : n) : inner ℝ (frobeniusAdjoint L μ) (Matrix.single i j (RCLike.I : 𝕜)) =
      inner ℝ μ (L (Matrix.single i j (RCLike.I : 𝕜))) := by
    rw [real_inner_single, frobeniusAdjoint_apply]
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h1'
    · simp [RCLike.star_def, h0]
    · simp [RCLike.star_def, RCLike.mul_im, h1']
  conv_lhs => rw [matrix_eq_sum_re_im_single η]
  conv_rhs => rw [matrix_eq_sum_re_im_single η]
  simp only [map_sum, map_add, map_smul, inner_sum, inner_add_right, frobInnerSmulRight, h1, hI]

/-- Uniqueness of the Frobenius adjoint. -/
theorem frobeniusAdjoint_eq_of_inner (L : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜)
    {μ v : Matrix n n 𝕜} (hv : ∀ η : Matrix n n 𝕜, inner ℝ v η = inner ℝ μ (L η)) :
    frobeniusAdjoint L μ = v :=
  ext_inner_right ℝ fun η ↦ (frobeniusRealInner_frobeniusAdjoint_left L μ η).trans (hv η).symm

/-- The Frobenius adjoint of `dScaledCayleyInvCLM X` is `dScaledCayleyInvCLM Xᴴ`. -/
theorem frobeniusAdjoint_dScaledCayleyInvCLM (X : Matrix n n 𝕜) :
    frobeniusAdjoint (dScaledCayleyInvCLM X) = dScaledCayleyInvCLM Xᴴ := by
  ext μ : 1; refine frobeniusAdjoint_eq_of_inner (dScaledCayleyInvCLM X) fun η ↦ ?_
  rw [dScaledCayleyInvCLM_apply, dScaledCayleyInvCLM_apply,
    Matrix.frobeniusRealInner_dScaledCayleyInv_left, Matrix.conjTranspose_conjTranspose]

/-- Pointwise evaluation `frobeniusAdjoint (dScaledCayleyInvCLM X) μ = dScaledCayleyInv Xᴴ μ`. -/
@[simp, grind =]
theorem frobeniusAdjoint_dScaledCayleyInvCLM_apply (X μ : Matrix n n 𝕜) :
    frobeniusAdjoint (dScaledCayleyInvCLM X) μ = dScaledCayleyInv Xᴴ μ := by
  rw [frobeniusAdjoint_dScaledCayleyInvCLM, dScaledCayleyInvCLM_apply]

/-- Adjoint conjugation operator `Ad_Q(η) = Q * η * Q⁻¹` as an `ℝ`-continuous linear map. -/
noncomputable def adConjCLM (Q : Matrix n n 𝕜) : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun η ↦ Q * η * Q⁻¹
      map_add' := fun _ _ ↦ by noncomm_ring
      map_smul' := fun _ _ ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

/-- Definitional unfolding of `adConjCLM`. -/
theorem adConjCLM_def (Q : Matrix n n 𝕜) :
    adConjCLM Q = LinearMap.toContinuousLinearMap
      { toFun := fun η ↦ Q * η * Q⁻¹
        map_add' := fun _ _ ↦ by noncomm_ring
        map_smul' := fun _ _ ↦ by
          simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] } := by rfl

/-- Evaluation of `adConjCLM Q`. -/
@[simp, grind =]
theorem adConjCLM_apply (Q η : Matrix n n 𝕜) : adConjCLM Q η = Q * η * Q⁻¹ := by rfl

/-- Frobenius coadjoint action `Ad^*_P μ = (Pᴴ)⁻¹ * μ * Pᴴ` on `M_n(𝕜)`. -/
noncomputable def coadjointAction (P μ : Matrix n n 𝕜) : Matrix n n 𝕜 := (Pᴴ)⁻¹ * μ * Pᴴ

/-- Definitional unfolding of `coadjointAction`. -/
theorem coadjointAction_def (P μ : Matrix n n 𝕜) : coadjointAction P μ = (Pᴴ)⁻¹ * μ * Pᴴ := by rfl

/-- The Frobenius adjoint of `adConjCLM Q` is `Qᴴ * μ * (Qᴴ)⁻¹`. -/
@[simp, grind =]
theorem frobeniusAdjoint_adConjCLM_apply (Q μ : Matrix n n 𝕜) :
    frobeniusAdjoint (adConjCLM Q) μ = Qᴴ * μ * (Qᴴ)⁻¹ :=
  frobeniusAdjoint_eq_of_inner (adConjCLM Q) fun η ↦ by
    rw [adConjCLM_apply, Matrix.frobeniusRealInner_ad_conj, Matrix.conjTranspose_conjTranspose]

/-- For invertible `Q`, `(Ad_Q)^* μ = Qᴴ * μ * (Qᴴ)⁻¹ = coadjointAction Q⁻¹ μ`. -/
theorem frobeniusAdjoint_adConjCLM_eq_coadjointAction_inv {Q : Matrix n n 𝕜} (hQ : IsUnit Q)
    (μ : Matrix n n 𝕜) : frobeniusAdjoint (adConjCLM Q) μ = coadjointAction Q⁻¹ μ := by
  have hdQ : IsUnit (Qᴴ).det := by
    rw [Matrix.det_conjTranspose]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hQ).star
  rw [frobeniusAdjoint_adConjCLM_apply, coadjointAction_def, conjTranspose_nonsing_inv,
    nonsing_inv_nonsing_inv Qᴴ hdQ]

end FrobeniusAdjoint

/-! ### 2. Reduced Lagrangian, Doubly-Indexed Discrete Action & Flattening Bridge -/

section ReducedLagrangian

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- Left-trivialized quadratic reduced Lagrangian `ℓ(ξ) = (1 / 2) * ⟪B⁻¹(ξᴴ), ξ⟫_ℝ`. -/
noncomputable def reducedLagrangian (Binv : Matrix n n 𝕜 → Matrix n n 𝕜) (ξ : Matrix n n 𝕜) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ (Binv ξᴴ) ξ

/-- Definitional unfolding of `reducedLagrangian`. -/
theorem reducedLagrangian_def (Binv : Matrix n n 𝕜 → Matrix n n 𝕜) (ξ : Matrix n n 𝕜) :
    reducedLagrangian Binv ξ = (1 / 2 : ℝ) * inner ℝ (Binv ξᴴ) ξ := by rfl

/-- Fr\'echet derivative of `reducedLagrangian Binv` when `Binv Xᴴ = M X` with `M` self-adjoint. -/
theorem hasFDerivAt_reducedLagrangian {Binv : Matrix n n 𝕜 → Matrix n n 𝕜}
    (M : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜) (hBM : ∀ X : Matrix n n 𝕜, Binv Xᴴ = M X)
    (hM : ∀ u v : Matrix n n 𝕜, inner ℝ (M u) v = inner ℝ u (M v)) (ξ : Matrix n n 𝕜) :
    HasFDerivAt (reducedLagrangian Binv) (frobeniusRealDualCLM (Binv ξᴴ)) ξ := by
  rw [show reducedLagrangian Binv = fun Y ↦ (1 / 2 : ℝ) * inner ℝ (M Y) Y from
    funext fun Y ↦ by rw [reducedLagrangian_def, hBM], hBM]
  exact hasFDerivAt_quadraticForm M hM ξ

end ReducedLagrangian

section Flattening

variable {α : Type*} {N s : ℕ}

/-- Doubly-indexed SDIRK discrete action `∑_{m=0}^{N-1} ∑_{i=0}^{s-1} (h * b_i) ℓ(ξ_{m,i})`. -/
def sdirkDiscreteAction (h : ℝ) (b : Fin s → ℝ) (ℓ : α → ℝ) (ξ : Fin N → Fin s → α) : ℝ :=
  ∑ m : Fin N, ∑ i : Fin s, (h * b i) * ℓ (ξ m i)

/-- Definitional unfolding of `sdirkDiscreteAction`. -/
theorem sdirkDiscreteAction_def (h : ℝ) (b : Fin s → ℝ) (ℓ : α → ℝ) (ξ : Fin N → Fin s → α) :
    sdirkDiscreteAction h b ℓ ξ = ∑ m : Fin N, ∑ i : Fin s, (h * b i) * ℓ (ξ m i) := by rfl

/-- Flattening a doubly-indexed trajectory `g : Fin N → Fin (s + 1) → α` to `Fin (N * s + 1)`. -/
def flattenMacroTrajectory (hN : 0 < N) (hs : 0 < s) (g : Fin N → Fin (s + 1) → α)
    (k : Fin (N * s + 1)) : α :=
  if hk : k.1 < N * s then
    g ⟨k.1 / s, (Nat.div_lt_iff_lt_mul hs).mpr hk⟩ ⟨k.1 % s, Nat.lt_succ_of_lt (Nat.mod_lt k.1 hs)⟩
  else g ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last s)

/-- Macro-step continuity condition `g_{m+1, 0} = g_{m, s}`. -/
def IsMacroContinuous (g : Fin N → Fin (s + 1) → α) : Prop :=
  ∀ (m : Fin N) (hm : m.1 + 1 < N), g ⟨m.1 + 1, hm⟩ 0 = g m (Fin.last s)

/-- Definitional unfolding of `IsMacroContinuous`. -/
theorem isMacroContinuous_def (g : Fin N → Fin (s + 1) → α) :
    IsMacroContinuous g =
      ∀ (m : Fin N) (hm : m.1 + 1 < N), g ⟨m.1 + 1, hm⟩ 0 = g m (Fin.last s) := by rfl

/-- Characterization of `IsMacroContinuous`. -/
@[simp, grind =]
theorem isMacroContinuous_iff {g : Fin N → Fin (s + 1) → α} :
    IsMacroContinuous g ↔
      ∀ (m : Fin N) (hm : m.1 + 1 < N), g ⟨m.1 + 1, hm⟩ 0 = g m (Fin.last s) := by rfl

/-- Initial value of `flattenMacroTrajectory`. -/
@[simp]
theorem flattenMacroTrajectory_zero (hN : 0 < N) (hs : 0 < s) (g : Fin N → Fin (s + 1) → α) :
    flattenMacroTrajectory hN hs g 0 = g ⟨0, hN⟩ 0 := by simp [flattenMacroTrajectory, hN, hs]

/-- Terminal value of `flattenMacroTrajectory`. -/
@[simp]
theorem flattenMacroTrajectory_last (hN : 0 < N) (hs : 0 < s) (g : Fin N → Fin (s + 1) → α) :
    flattenMacroTrajectory hN hs g (Fin.last (N * s)) =
      g ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last s) := by simp [flattenMacroTrajectory]

/-- On every stage `(m, i)`, `flattenMacroTrajectory` recovers `(g m i.castSucc, g m i.succ)`. -/
theorem flattenMacroTrajectory_stage_pair (hN : 0 < N) (hs : 0 < s)
    {g : Fin N → Fin (s + 1) → α} (hg : IsMacroContinuous g) (m : Fin N) (i : Fin s) :
    flattenMacroTrajectory hN hs g ⟨m.1 * s + i.1, by nlinarith [m.2, i.2]⟩ = g m i.castSucc ∧
      flattenMacroTrajectory hN hs g ⟨m.1 * s + i.1 + 1, by nlinarith [m.2, i.2]⟩ = g m i.succ := by
  have hk0 : m.1 * s + i.1 < N * s := by nlinarith [m.2, i.2]
  have hd0 : (m.1 * s + i.1) / s = m.1 := by
    rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt i.2, add_zero]
  have hm0 : (m.1 * s + i.1) % s = i.1 := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  refine ⟨by simp only [flattenMacroTrajectory, hk0, ↓reduceDIte]
             congr 1 <;> exact Fin.ext (by assumption), ?_⟩
  by_cases his : i.1 + 1 < s
  · have hk1 : m.1 * s + i.1 + 1 < N * s := by nlinarith [m.2]
    have hd1 : (m.1 * s + i.1 + 1) / s = m.1 := by
      rw [add_assoc, mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt his, add_zero]
    have hm1 : (m.1 * s + i.1 + 1) % s = i.1 + 1 := by
      rw [add_assoc, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt his]
    simp only [flattenMacroTrajectory, hk1, ↓reduceDIte]; congr 1 <;> exact Fin.ext (by assumption)
  · have hidx : m.1 * s + i.1 + 1 = (m.1 + 1) * s := by nlinarith [i.2]
    rw [show i.succ = Fin.last s from Fin.ext (by dsimp; have := i.2; omega)]
    by_cases hm1 : m.1 + 1 < N
    · have hk1 : m.1 * s + i.1 + 1 < N * s := by rw [hidx]; exact Nat.mul_lt_mul_of_pos_right hm1 hs
      have hd1 : (m.1 * s + i.1 + 1) / s = m.1 + 1 := by rw [hidx, Nat.mul_div_cancel _ hs]
      have hm1' : (m.1 * s + i.1 + 1) % s = 0 := by rw [hidx, Nat.mul_mod_left]
      simp only [flattenMacroTrajectory, hk1, ↓reduceDIte]
      have heq : g ⟨(m.1 * s + i.1 + 1) / s, (Nat.div_lt_iff_lt_mul hs).mpr hk1⟩
          ⟨(m.1 * s + i.1 + 1) % s, Nat.lt_succ_of_lt (Nat.mod_lt _ hs)⟩ =
          g ⟨m.1 + 1, hm1⟩ 0 := by congr 1 <;> exact Fin.ext (by assumption)
      rw [heq, hg m hm1]
    · have hnotlt : ¬(m.1 * s + i.1 + 1 < N * s) := by
        rw [hidx, show m.1 + 1 = N by have := m.2; omega]; exact lt_irrefl _
      simp only [flattenMacroTrajectory, hnotlt, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; have := m.2; omega)

private lemma flattenMacroTrajectory_node (hN : 0 < N) (hs : 0 < s)
    {g : Fin N → Fin (s + 1) → α} (hg : IsMacroContinuous g) (m : Fin N) (r : Fin (s + 1)) :
    flattenMacroTrajectory hN hs g ⟨m.1 * s + r.1, by nlinarith [m.2, r.2]⟩ = g m r := by
  cases r using Fin.lastCases with
  | cast r' => simpa using (flattenMacroTrajectory_stage_pair hN hs hg m r').1
  | last =>
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      rw [show (Fin.last s'.succ : Fin (s'.succ + 1)) = (Fin.last s').succ from rfl]
      convert (flattenMacroTrajectory_stage_pair hN hs hg m (Fin.last s')).2 using 2
      ext; dsimp; ring

/-- Bridge from `sdirkDiscreteAction` to `VariationalIntegrator.discreteActionSum`. -/
theorem sdirkDiscreteAction_eq_discreteActionSum {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] (hN : 0 < N) (hs : 0 < s) {h : ℝ} (hh : h ≠ 0) {b : Fin s → ℝ} (hb : ∀ i, b i ≠ 0)
    (ℓ : Matrix n n 𝕜 → ℝ) (τ τInv : Matrix n n 𝕜 → Matrix n n 𝕜)
    (g : Fin N → Fin (s + 1) → Matrix n n 𝕜) (ξ : Fin N → Fin s → Matrix n n 𝕜)
    (hg_cont : IsMacroContinuous g) (hu : ∀ (m : Fin N) (i : Fin s), IsUnit (g m i.castSucc))
    (hstep : ∀ (m : Fin N) (i : Fin s), g m i.succ = g m i.castSucc * τ ((h * b i) • ξ m i))
    (hτInv : ∀ (m : Fin N) (i : Fin s), τInv (τ ((h * b i) • ξ m i)) = (h * b i) • ξ m i) :
    let Ld : (Matrix n n 𝕜 × ℝ) → (Matrix n n 𝕜 × ℝ) → ℝ :=
      fun p₀ p₁ ↦ (p₁.2 - p₀.2) * ℓ ((p₁.2 - p₀.2)⁻¹ • τInv (p₀.1⁻¹ * p₁.1))
    let q : Fin (N * s + 1) → Matrix n n 𝕜 × ℝ := fun k ↦
      (flattenMacroTrajectory hN hs g k,
        ∑ r ∈ Finset.Iio k, h * b ⟨r.1 % s, Nat.mod_lt r.1 hs⟩)
    sdirkDiscreteAction h b ℓ ξ = VariationalIntegrator.discreteActionSum Ld q := by
  intro Ld q; rw [sdirkDiscreteAction_def, VariationalIntegrator.discreteActionSum_def]
  have hpanel (k : Fin (N * s)) :
      Ld (q k.castSucc) (q k.succ) =
        (h * b ⟨k.1 % s, Nat.mod_lt k.1 hs⟩) *
          ℓ (ξ ⟨k.1 / s, (Nat.div_lt_iff_lt_mul hs).mpr k.2⟩ ⟨k.1 % s, Nat.mod_lt k.1 hs⟩) := by
    set m : Fin N := ⟨k.1 / s, (Nat.div_lt_iff_lt_mul hs).mpr k.2⟩
    set i : Fin s := ⟨k.1 % s, Nat.mod_lt k.1 hs⟩
    have hdt : (q k.succ).2 - (q k.castSucc).2 = h * b i := by
      have hIio : Finset.Iio k.succ = insert k.castSucc (Finset.Iio k.castSucc) := by
        ext r; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.val_succ,
          Fin.val_castSucc, Fin.ext_iff]; omega
      dsimp only [q]; rw [hIio, Finset.sum_insert (by simp)]; simp [i]
    obtain ⟨hp0, hp1⟩ := flattenMacroTrajectory_stage_pair hN hs hg_cont m i
    rw [show (⟨m.1 * s + i.1, by nlinarith [m.2, i.2]⟩ : Fin (N * s + 1)) = k.castSucc from
      Fin.ext (by dsimp [m, i]; rw [mul_comm]; exact Nat.div_add_mod k.1 s)] at hp0
    rw [show (⟨m.1 * s + i.1 + 1, by nlinarith [m.2, i.2]⟩ : Fin (N * s + 1)) = k.succ from
      Fin.ext (by dsimp [m, i]; rw [mul_comm]; have := Nat.div_add_mod k.1 s; omega)] at hp1
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp (hu m i)
    dsimp only [Ld]; rw [hdt]
    change (h * b i) * ℓ ((h * b i)⁻¹ •
      τInv ((flattenMacroTrajectory hN hs g k.castSucc)⁻¹ *
        flattenMacroTrajectory hN hs g k.succ)) = _
    rw [hp0, hp1, hstep m i, ← Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.one_mul, hτInv m i,
      smul_smul, inv_mul_cancel₀ (mul_ne_zero hh (hb i)), one_smul]
  simp_rw [hpanel]
  let e : Fin (N * s) ≃ Fin N × Fin s :=
    { toFun := fun k ↦ (⟨k.1 / s, (Nat.div_lt_iff_lt_mul hs).mpr k.2⟩,
        ⟨k.1 % s, Nat.mod_lt k.1 hs⟩)
      invFun := fun p ↦ ⟨p.1.1 * s + p.2.1, by nlinarith [p.1.2, p.2.2]⟩
      left_inv := fun k ↦ Fin.ext (by dsimp; rw [mul_comm]; exact Nat.div_add_mod k.1 s)
      right_inv := fun p ↦ Prod.ext
        (Fin.ext (by dsimp; rw [mul_comm p.1.1 s, Nat.mul_add_div hs, Nat.div_eq_of_lt p.2.2,
          add_zero]))
        (Fin.ext (by dsimp; rw [mul_comm p.1.1 s, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2])) }
  symm; rw [← Fintype.sum_prod_type (fun p : Fin N × Fin s ↦ (h * b p.2) * ℓ (ξ p.1 p.2))]
  exact Equiv.sum_comp e fun p : Fin N × Fin s ↦ (h * b p.2) * ℓ (ξ p.1 p.2)

/-- Fixed-endpoint perturbations induce `VariationalIntegrator.IsFixedEndpointVariation`. -/
theorem isFixedEndpointVariation_flattenMacroTrajectory [AddGroup α] (hN : 0 < N) (hs : 0 < s)
    {g g' : Fin N → Fin (s + 1) → α} (h0 : g' ⟨0, hN⟩ 0 = g ⟨0, hN⟩ 0)
    (hlast : g' ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last s) =
      g ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last s)) :
    VariationalIntegrator.IsFixedEndpointVariation
      (flattenMacroTrajectory hN hs g' - flattenMacroTrajectory hN hs g) := by
  rw [VariationalIntegrator.isFixedEndpointVariation_iff]
  simp [flattenMacroTrajectory_zero, flattenMacroTrajectory_last, h0, hlast]

end Flattening

/-! ### 3. Variational SDIRK Principle (General Retraction & Scaled Cayley) -/

section StageUpdateDefs

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] {N s : ℕ}

/-- Stagewise left-invariant retraction update `g_{m, i+1} = g_{m, i} * τ((h * b_i) • ξ_{m, i})`. -/
def IsSDIRKStageUpdate (τ : Matrix n n 𝕜 → Matrix n n 𝕜) (h : ℝ) (b : Fin s → ℝ)
    (g : Fin N → Fin (s + 1) → Matrix n n 𝕜) (ξ : Fin N → Fin s → Matrix n n 𝕜) : Prop :=
  ∀ (m : Fin N) (i : Fin s), g m i.succ = g m i.castSucc * τ ((h * b i) • ξ m i)

/-- Definitional unfolding of `IsSDIRKStageUpdate`. -/
theorem isSDIRKStageUpdate_def (τ : Matrix n n 𝕜 → Matrix n n 𝕜) (h : ℝ) (b : Fin s → ℝ)
    (g : Fin N → Fin (s + 1) → Matrix n n 𝕜) (ξ : Fin N → Fin s → Matrix n n 𝕜) :
    IsSDIRKStageUpdate τ h b g ξ =
      ∀ (m : Fin N) (i : Fin s), g m i.succ = g m i.castSucc * τ ((h * b i) • ξ m i) := by rfl

/-- Characterization of `IsSDIRKStageUpdate`. -/
@[simp, grind =]
theorem isSDIRKStageUpdate_iff {τ : Matrix n n 𝕜 → Matrix n n 𝕜} {h : ℝ} {b : Fin s → ℝ}
    {g : Fin N → Fin (s + 1) → Matrix n n 𝕜} {ξ : Fin N → Fin s → Matrix n n 𝕜} :
    IsSDIRKStageUpdate τ h b g ξ ↔
      ∀ (m : Fin N) (i : Fin s), g m i.succ = g m i.castSucc * τ ((h * b i) • ξ m i) := by rfl

end StageUpdateDefs

section VariationalTheorem

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {N s : ℕ}

/-- Projected discrete Euler--Poincar\'e equations on `g_alg`. -/
def IsDiscreteEulerPoincare (g_alg : LieSubalgebra ℝ (Matrix n n 𝕜))
    (dτInv_pos dτInv_neg : Fin N → Fin s → (Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜))
    (μ : Fin N → Fin s → Matrix n n 𝕜) : Prop :=
  (∀ (m : Fin N) (i : Fin s) (hi : i.1 + 1 < s),
    frobeniusProj g_alg (frobeniusAdjoint (dτInv_pos m ⟨i.1 + 1, hi⟩) (μ m ⟨i.1 + 1, hi⟩)) =
      frobeniusProj g_alg (frobeniusAdjoint (dτInv_neg m i) (μ m i))) ∧
  (∀ (m : Fin N) (hm : m.1 + 1 < N) (hs : 0 < s),
    frobeniusProj g_alg (frobeniusAdjoint (dτInv_pos ⟨m.1 + 1, hm⟩ ⟨0, hs⟩)
      (μ ⟨m.1 + 1, hm⟩ ⟨0, hs⟩)) =
      frobeniusProj g_alg (frobeniusAdjoint (dτInv_neg m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)
        (μ m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)))

/-- Definitional unfolding of `IsDiscreteEulerPoincare`. -/
theorem isDiscreteEulerPoincare_def (g_alg : LieSubalgebra ℝ (Matrix n n 𝕜))
    (dτInv_pos dτInv_neg : Fin N → Fin s → (Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜))
    (μ : Fin N → Fin s → Matrix n n 𝕜) :
    IsDiscreteEulerPoincare g_alg dτInv_pos dτInv_neg μ =
      ((∀ (m : Fin N) (i : Fin s) (hi : i.1 + 1 < s),
        frobeniusProj g_alg (frobeniusAdjoint (dτInv_pos m ⟨i.1 + 1, hi⟩) (μ m ⟨i.1 + 1, hi⟩)) =
          frobeniusProj g_alg (frobeniusAdjoint (dτInv_neg m i) (μ m i))) ∧
      (∀ (m : Fin N) (hm : m.1 + 1 < N) (hs : 0 < s),
        frobeniusProj g_alg (frobeniusAdjoint (dτInv_pos ⟨m.1 + 1, hm⟩ ⟨0, hs⟩)
          (μ ⟨m.1 + 1, hm⟩ ⟨0, hs⟩)) =
          frobeniusProj g_alg (frobeniusAdjoint (dτInv_neg m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)
            (μ m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)))) := by rfl

/-- Characterization of `IsDiscreteEulerPoincare`. -/
@[simp, grind =]
theorem isDiscreteEulerPoincare_iff {g_alg : LieSubalgebra ℝ (Matrix n n 𝕜)}
    {dτInv_pos dτInv_neg : Fin N → Fin s → (Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜)}
    {μ : Fin N → Fin s → Matrix n n 𝕜} :
    IsDiscreteEulerPoincare g_alg dτInv_pos dτInv_neg μ ↔
      (∀ (m : Fin N) (i : Fin s) (hi : i.1 + 1 < s),
        frobeniusProj g_alg (frobeniusAdjoint (dτInv_pos m ⟨i.1 + 1, hi⟩) (μ m ⟨i.1 + 1, hi⟩)) =
          frobeniusProj g_alg (frobeniusAdjoint (dτInv_neg m i) (μ m i))) ∧
      (∀ (m : Fin N) (hm : m.1 + 1 < N) (hs : 0 < s),
        frobeniusProj g_alg (frobeniusAdjoint (dτInv_pos ⟨m.1 + 1, hm⟩ ⟨0, hs⟩)
          (μ ⟨m.1 + 1, hm⟩ ⟨0, hs⟩)) =
          frobeniusProj g_alg (frobeniusAdjoint (dτInv_neg m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)
            (μ m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩))) := by rfl

/-- Doubly-indexed summation by parts for left-trivialized SDIRK variations. -/
theorem sdirk_summation_by_parts (hN : 0 < N) (hs : 0 < s)
    (dτInv_pos dτInv_neg : Fin N → Fin s → (Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜))
    (μ : Fin N → Fin s → Matrix n n 𝕜) (η : Fin N → Fin (s + 1) → Matrix n n 𝕜)
    (hη_cont : IsMacroContinuous η) (hη0 : η ⟨0, hN⟩ 0 = 0)
    (hηN : η ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last s) = 0) :
    (∑ m : Fin N, ∑ i : Fin s,
      inner ℝ (μ m i) (-dτInv_pos m i (η m i.castSucc) + dτInv_neg m i (η m i.succ))) =
      (∑ m : Fin N, ∑ i : Fin (s - 1),
        inner ℝ
          (frobeniusAdjoint (dτInv_neg m ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le s 1)⟩)
              (μ m ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le s 1)⟩) -
            frobeniusAdjoint (dτInv_pos m ⟨i.1 + 1, by omega⟩) (μ m ⟨i.1 + 1, by omega⟩))
          (η m ⟨i.1 + 1, by omega⟩)) +
      (∑ m : Fin (N - 1),
        inner ℝ
          (frobeniusAdjoint
              (dτInv_neg ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le N 1)⟩
                ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)
              (μ ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le N 1)⟩
                ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩) -
            frobeniusAdjoint (dτInv_pos ⟨m.1 + 1, by omega⟩ ⟨0, hs⟩)
              (μ ⟨m.1 + 1, by omega⟩ ⟨0, hs⟩))
          (η ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le N 1)⟩ (Fin.last s))) := by
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let a (m : Fin (N' + 1)) (i : Fin (s' + 1)) : ℝ :=
    inner ℝ (frobeniusAdjoint (dτInv_pos m i) (μ m i)) (η m i.castSucc)
  let c (m : Fin (N' + 1)) (i : Fin (s' + 1)) : ℝ :=
    inner ℝ (frobeniusAdjoint (dτInv_neg m i) (μ m i)) (η m i.succ)
  have hterm (m) (i) : inner ℝ (μ m i) (-dτInv_pos m i (η m i.castSucc) +
      dτInv_neg m i (η m i.succ)) = -a m i + c m i := by
    rw [inner_add_right, inner_neg_right, ← frobeniusRealInner_frobeniusAdjoint_left,
      ← frobeniusRealInner_frobeniusAdjoint_left]
  have hinner (m : Fin (N' + 1)) : (∑ i : Fin (s' + 1), (-a m i + c m i)) =
      (-a m 0 + c m (Fin.last s')) + ∑ i : Fin s', (c m i.castSucc - a m i.succ) := by
    rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib]; ring
  simp_rw [hterm]; simp_rw [hinner]; rw [Finset.sum_add_distrib]
  have houter : (∑ m : Fin (N' + 1), (-a m 0 + c m (Fin.last s'))) =
      -a 0 0 + c (Fin.last N') (Fin.last s') +
        ∑ k : Fin N', (c k.castSucc (Fin.last s') - a k.succ 0) := by
    rw [Finset.sum_add_distrib]; conv_lhs => arg 1; rw [Fin.sum_univ_succ]
    conv_lhs => arg 2; rw [Fin.sum_univ_castSucc]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib]; ring
  have ha0 : a 0 0 = 0 := by
    dsimp only [a]; rw [Fin.castSucc_zero, show (0 : Fin N'.succ) = ⟨0, hN⟩ from rfl, hη0,
      inner_zero_right]
  have hcN : c (Fin.last N') (Fin.last s') = 0 := by
    dsimp only [c]; rw [Fin.succ_last,
      show (Fin.last N' : Fin N'.succ) = ⟨N'.succ - 1, Nat.sub_lt hN zero_lt_one⟩ from rfl, hηN,
      inner_zero_right]
  have hcross (k : Fin N') : c k.castSucc (Fin.last s') - a k.succ 0 =
      inner ℝ (frobeniusAdjoint (dτInv_neg k.castSucc (Fin.last s')) (μ k.castSucc (Fin.last s')) -
        frobeniusAdjoint (dτInv_pos k.succ 0) (μ k.succ 0)) (η k.castSucc (Fin.last (s' + 1))) := by
    dsimp only [a, c]; rw [Fin.castSucc_zero, Fin.succ_last]
    have hk := hη_cont k.castSucc (by dsimp; omega)
    rw [show (⟨k.castSucc.1 + 1, by dsimp; omega⟩ : Fin (N' + 1)) = k.succ from Fin.ext rfl] at hk
    rw [hk, inner_sub_left]
  have hwithin (m : Fin (N' + 1)) (i : Fin s') : c m i.castSucc - a m i.succ =
      inner ℝ (frobeniusAdjoint (dτInv_neg m i.castSucc) (μ m i.castSucc) -
        frobeniusAdjoint (dτInv_pos m i.succ) (μ m i.succ)) (η m i.castSucc.succ) := by
    dsimp only [a, c]; rw [Fin.succ_castSucc, inner_sub_left]
  rw [houter, ha0, hcN]; simp only [neg_zero, zero_add]; simp_rw [hwithin, hcross]
  rw [add_comm]; rfl

/-- First-variation derivative of `sdirkDiscreteAction` along smooth fixed-endpoint variations. -/
theorem hasDerivAt_sdirkDiscreteAction_general (hN : 0 < N) (hs : 0 < s)
    {h : ℝ} (hh : h ≠ 0) {b : Fin s → ℝ} (hb : ∀ i, b i ≠ 0)
    (ℓ : Matrix n n 𝕜 → ℝ) (μ : Fin N → Fin s → Matrix n n 𝕜) (τ : Matrix n n 𝕜 → Matrix n n 𝕜)
    (dτ_pos dτInv_pos dτInv_neg : Fin N → Fin s → (Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜))
    (g : Fin N → Fin (s + 1) → Matrix n n 𝕜) (ξ : Fin N → Fin s → Matrix n n 𝕜)
    (hu : ∀ m r, IsUnit (g m r)) (huτ : ∀ m i, IsUnit (τ ((h * b i) • ξ m i)))
    (hℓ : ∀ m i, HasFDerivAt ℓ (frobeniusRealDualCLM (μ m i)) (ξ m i))
    (hτ : ∀ m i, HasFDerivAt τ
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip (τ ((h * b i) • ξ m i)) ∘L dτ_pos m i)
      ((h * b i) • ξ m i))
    (hinv_pos : ∀ m i v, dτInv_pos m i (dτ_pos m i v) = v)
    (hconj : ∀ m i η,
      dτInv_pos m i (τ ((h * b i) • ξ m i) * η * (τ ((h * b i) • ξ m i))⁻¹) = dτInv_neg m i η)
    (g_var : ℝ → Fin N → Fin (s + 1) → Matrix n n 𝕜)
    (ξ_var : ℝ → Fin N → Fin s → Matrix n n 𝕜) (δg : Fin N → Fin (s + 1) → Matrix n n 𝕜)
    (hg0 : g_var 0 = g) (hξ0 : ξ_var 0 = ξ)
    (hg_deriv : ∀ m r, HasDerivAt (fun ε ↦ g_var ε m r) (δg m r) 0)
    (hξ_diff : ∀ m i, DifferentiableAt ℝ (fun ε ↦ ξ_var ε m i) 0)
    (hrel : ∀ᶠ ε in 𝓝 (0 : ℝ), IsSDIRKStageUpdate τ h b (g_var ε) (ξ_var ε))
    (hvar_cont : ∀ᶠ ε in 𝓝 (0 : ℝ), IsMacroContinuous (g_var ε))
    (hfix0 : ∀ᶠ ε in 𝓝 (0 : ℝ), g_var ε ⟨0, hN⟩ 0 = g ⟨0, hN⟩ 0)
    (hfixN : ∀ᶠ ε in 𝓝 (0 : ℝ),
      g_var ε ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last s) =
        g ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last s)) :
    let η : Fin N → Fin (s + 1) → Matrix n n 𝕜 := fun m r ↦ (g m r)⁻¹ * δg m r
    HasDerivAt (fun ε ↦ sdirkDiscreteAction h b ℓ (ξ_var ε))
      ((∑ m : Fin N, ∑ i : Fin (s - 1),
        inner ℝ
          (frobeniusAdjoint (dτInv_neg m ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le s 1)⟩)
              (μ m ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le s 1)⟩) -
            frobeniusAdjoint (dτInv_pos m ⟨i.1 + 1, by omega⟩) (μ m ⟨i.1 + 1, by omega⟩))
          (η m ⟨i.1 + 1, by omega⟩)) +
      (∑ m : Fin (N - 1),
        inner ℝ
          (frobeniusAdjoint
              (dτInv_neg ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le N 1)⟩
                ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)
              (μ ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le N 1)⟩
                ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩) -
            frobeniusAdjoint (dτInv_pos ⟨m.1 + 1, by omega⟩ ⟨0, hs⟩)
              (μ ⟨m.1 + 1, by omega⟩ ⟨0, hs⟩))
          (η ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le N 1)⟩ (Fin.last s)))) 0 := by
  intro η
  have hη_cont : IsMacroContinuous η := fun m hm ↦ by
    have hd := ((hg_deriv ⟨m.1 + 1, hm⟩ 0).congr_of_eventuallyEq
      (hvar_cont.mono fun _ hε ↦ (hε m hm).symm)).unique (hg_deriv m (Fin.last s))
    have h0 := hvar_cont.self_of_nhds m hm; rw [hg0] at h0; dsimp only [η]; rw [h0, hd]
  have hη0 : η ⟨0, hN⟩ 0 = 0 := by
    simp [η, ((hg_deriv ⟨0, hN⟩ 0).congr_of_eventuallyEq
      (hfix0.mono fun _ h ↦ h.symm)).unique (hasDerivAt_const 0 _)]
  have hηN : η ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last s) = 0 := by
    simp [η, ((hg_deriv ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last s)).congr_of_eventuallyEq
      (hfixN.mono fun _ h ↦ h.symm)).unique (hasDerivAt_const 0 _)]
  have hstage (m) (i) : HasDerivAt (fun ε ↦ (h * b i) * ℓ (ξ_var ε m i))
      (inner ℝ (μ m i) (-dτInv_pos m i (η m i.castSucc) + dτInv_neg m i (η m i.succ))) 0 := by
    have hξ0_mi : ξ_var 0 m i = ξ m i := congrFun (congrFun hξ0 m) i
    have hg0_cs : g_var 0 m i.castSucc = g m i.castSucc := congrFun (congrFun hg0 m) i.castSucc
    have hg0_sc : g_var 0 m i.succ = g m i.succ := congrFun (congrFun hg0 m) i.succ
    have hvar := Matrix.left_retraction_variation_eq (τ := τ) (dτ_pos := dτ_pos m i)
      (dτInv_pos := dτInv_pos m i) (dτInv_neg := dτInv_neg m i)
      (g₀ := fun ε ↦ g_var ε m i.castSucc) (g₁ := fun ε ↦ g_var ε m i.succ)
      (ξc := fun ε ↦ ξ_var ε m i) (h := h * b i) (mul_ne_zero hh (hb i))
      (hg_deriv m i.castSucc) (hg_deriv m i.succ) (hξ_diff m i).hasDerivAt
      (hg0_cs ▸ hu m i.castSucc) (by simpa [hξ0_mi] using huτ m i)
      (hrel.mono fun ε hε ↦ hε m i) (by simpa [hξ0_mi] using hτ m i)
      (hinv_pos m i) (by simpa [hξ0_mi] using hconj m i)
    rw [hg0_cs, hg0_sc] at hvar
    refine (((hℓ m i).comp_hasDerivAt_of_eq 0 (hξ_diff m i).hasDerivAt
      hξ0_mi.symm).const_mul (h * b i)).congr_deriv ?_
    rw [hvar, frobeniusRealDualCLM_apply, frobInnerSmulRight, ← mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero hh (hb i)), one_mul]
  have hsum : HasDerivAt (fun ε ↦ sdirkDiscreteAction h b ℓ (ξ_var ε))
      (∑ m : Fin N, ∑ i : Fin s,
        inner ℝ (μ m i) (-dτInv_pos m i (η m i.castSucc) + dτInv_neg m i (η m i.succ))) 0 :=
    HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun i _ ↦ hstage m i
  rwa [sdirk_summation_by_parts hN hs dτInv_pos dτInv_neg μ η hη_cont hη0 hηN] at hsum

private lemma frobeniusProj_eq_iff_forall_inner_sub_eq_zero
    (g_alg : LieSubalgebra ℝ (Matrix n n 𝕜)) (A B : Matrix n n 𝕜) :
    frobeniusProj g_alg A = frobeniusProj g_alg B ↔ ∀ η ∈ g_alg, inner ℝ (A - B) η = 0 := by
  refine ⟨fun heq η hη ↦ ?_, fun hinner ↦
    (Matrix.frobeniusProj_eq_iff g_alg).mpr ⟨Matrix.frobeniusProj_mem g_alg B, fun η hη ↦ ?_⟩⟩
  · have h1 := Matrix.frobeniusRealInner_sub_frobeniusProj_eq_zero g_alg hη A
    have h2 := Matrix.frobeniusRealInner_sub_frobeniusProj_eq_zero g_alg hη B
    rw [heq, inner_sub_right] at h1; rw [inner_sub_right] at h2
    rw [real_inner_comm, inner_sub_right]; linarith
  · have hB := Matrix.frobeniusRealInner_sub_frobeniusProj_eq_zero g_alg hη B
    have hAB : inner ℝ η (B - A) = 0 := by
      rw [real_inner_comm, ← neg_sub, inner_neg_left, hinner η hη, neg_zero]
    rw [show frobeniusProj g_alg B - A = (frobeniusProj g_alg B - B) + (B - A) by abel,
      inner_add_right, hB, hAB, add_zero]

private lemma stage_flat_idx_lt (m : Fin N) (r : Fin (s + 1)) :
    m.1 * s + r.1 < N * s + 1 := by nlinarith [m.2, r.2]

private lemma bump_variation_retraction_props (hN : 0 < N) (hs : 0 < s)
    {h : ℝ} (hh : h ≠ 0) {b : Fin s → ℝ} (hb : ∀ i, b i ≠ 0)
    (G : Subgroup (GL n 𝕜)) (g_alg : LieSubalgebra ℝ (Matrix n n 𝕜))
    (τ τInv : Matrix n n 𝕜 → Matrix n n 𝕜)
    (g : Fin N → Fin (s + 1) → Matrix n n 𝕜) (ξ : Fin N → Fin s → Matrix n n 𝕜)
    (hu : ∀ m r, IsUnit (g m r)) (hg_mem : ∀ m r, (hu m r).unit ∈ G)
    (hg_cont : IsMacroContinuous g) (hstep : IsSDIRKStageUpdate τ h b g ξ)
    (hτ_zero : τ 0 = 1)
    (hτ_deriv_zero : HasFDerivAt τ (ContinuousLinearMap.id ℝ (Matrix n n 𝕜)) 0)
    (hτ_mem : ∀ η ∈ g_alg, ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∃ u : GL n 𝕜, (u : Matrix n n 𝕜) = τ (ε • η) ∧ u ∈ G)
    (hτ_inv_near : ∀ m i, ∀ᶠ Q in 𝓝 (τ ((h * b i) • ξ m i)),
      τ (τInv Q) = Q ∧ DifferentiableAt ℝ τInv Q)
    (hτInv_left : ∀ m i, τInv (τ ((h * b i) • ξ m i)) = (h * b i) • ξ m i)
    {k₀ : Fin (N * s + 1)} (hk0 : 0 < k₀.1) (hkN : k₀.1 < N * s)
    {η : Matrix n n 𝕜} (hη : η ∈ g_alg) :
    let q := flattenMacroTrajectory hN hs g
    let q_var : ℝ → Fin (N * s + 1) → Matrix n n 𝕜 := fun ε k ↦
      if k = k₀ then q k₀ * τ (ε • η) else q k
    let g_var : ℝ → Fin N → Fin (s + 1) → Matrix n n 𝕜 := fun ε m r ↦
      q_var ε ⟨m.1 * s + r.1, stage_flat_idx_lt m r⟩
    let ξ_var : ℝ → Fin N → Fin s → Matrix n n 𝕜 := fun ε m i ↦
      (h * b i)⁻¹ • τInv ((g_var ε m i.castSucc)⁻¹ * g_var ε m i.succ)
    let δg : Fin N → Fin (s + 1) → Matrix n n 𝕜 := fun m r ↦
      if (⟨m.1 * s + r.1, stage_flat_idx_lt m r⟩ : Fin (N * s + 1)) = k₀ then q k₀ * η else 0
    g_var 0 = g ∧ ξ_var 0 = ξ ∧ (∀ m r, HasDerivAt (fun ε ↦ g_var ε m r) (δg m r) 0) ∧
      (∀ m i, DifferentiableAt ℝ (fun ε ↦ ξ_var ε m i) 0) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), IsSDIRKStageUpdate τ h b (g_var ε) (ξ_var ε)) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), IsMacroContinuous (g_var ε)) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), ∀ m r, ∃ u : GL n 𝕜, (u : Matrix n n 𝕜) = g_var ε m r ∧ u ∈ G) ∧
      (∀ m r, (g m r)⁻¹ * δg m r ∈ g_alg) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), g_var ε ⟨0, hN⟩ 0 = g ⟨0, hN⟩ 0) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), g_var ε ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last s) =
        g ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last s)) := by
  intro q q_var g_var ξ_var δg
  have hτ_curve : HasDerivAt (fun ε : ℝ ↦ τ (ε • η)) η 0 := by
    simpa [Function.comp_def] using hτ_deriv_zero.comp_hasDerivAt_of_eq 0
      (((hasDerivAt_id (0 : ℝ)).smul_const η).congr_deriv (one_smul ℝ η)) (zero_smul ℝ η).symm
  have hg_deriv (m) (r) : HasDerivAt (fun ε ↦ g_var ε m r) (δg m r) 0 := by
    dsimp only [g_var, q_var, δg]; split_ifs
    · refine ((hasDerivAt_const (0 : ℝ) (q k₀)).mul hτ_curve).congr_deriv ?_; simp [hτ_zero]
    · exact hasDerivAt_const 0 _
  have hg0 : g_var 0 = g := by
    ext m r : 2; dsimp only [g_var, q_var]; split_ifs with hk
    · rw [zero_smul, hτ_zero, Matrix.mul_one, ← hk]
      exact flattenMacroTrajectory_node hN hs hg_cont m r
    · exact flattenMacroTrajectory_node hN hs hg_cont m r
  have hξ0 : ξ_var 0 = ξ := by
    ext m i : 2; have hd := (Matrix.isUnit_iff_isUnit_det _).mp (hu m i.castSucc)
    dsimp only [ξ_var]; rw [hg0, hstep m i, ← Matrix.mul_assoc, nonsing_inv_mul _ hd,
      Matrix.one_mul, hτInv_left m i, smul_smul, inv_mul_cancel₀ (mul_ne_zero hh (hb i)), one_smul]
  have hq_mem (k : Fin (N * s + 1)) : ∃ u : GL n 𝕜, (u : Matrix n n 𝕜) = q k ∧ u ∈ G := by
    dsimp only [q, flattenMacroTrajectory]; split_ifs <;> exact ⟨_, rfl, hg_mem _ _⟩
  have hg_mem_var : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ m r, ∃ u : GL n 𝕜,
      (u : Matrix n n 𝕜) = g_var ε m r ∧ u ∈ G := by
    filter_upwards [hτ_mem η hη] with ε ⟨uτ, huτ_eq, huτ_mem⟩ m r
    dsimp only [g_var, q_var]; split_ifs
    · obtain ⟨uq, huq_eq, huq_mem⟩ := hq_mem k₀
      exact ⟨uq * uτ, by simp [huq_eq, huτ_eq], G.mul_mem huq_mem huτ_mem⟩
    · exact hq_mem _
  have hev_stage (m) (i) : ∀ᶠ ε in 𝓝 (0 : ℝ),
      g_var ε m i.succ = g_var ε m i.castSucc * τ ((h * b i) • ξ_var ε m i) ∧
      DifferentiableAt ℝ (fun ε ↦ (g_var ε m i.castSucc)⁻¹ * g_var ε m i.succ) 0 ∧
      DifferentiableAt ℝ τInv ((g_var 0 m i.castSucc)⁻¹ * g_var 0 m i.succ) := by
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp (hu m i.castSucc)
    have hq0_eq : (g_var 0 m i.castSucc)⁻¹ * g_var 0 m i.succ = τ ((h * b i) • ξ m i) := by
      rw [hg0, hstep m i, ← Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.one_mul]
    have hinv_d := hasDerivAt_inv_apply (hg_deriv m i.castSucc)
      (by rw [hg0]; exact hu m i.castSucc)
    have hq_cont : ContinuousAt (fun ε ↦ (g_var ε m i.castSucc)⁻¹ * g_var ε m i.succ) 0 :=
      hinv_d.continuousAt.mul (hg_deriv m i.succ).continuousAt
    have hq_diff : DifferentiableAt ℝ (fun ε ↦ (g_var ε m i.castSucc)⁻¹ * g_var ε m i.succ) 0 :=
      hinv_d.differentiableAt.mul (hg_deriv m i.succ).differentiableAt
    have hτInv_diff : DifferentiableAt ℝ τInv ((g_var 0 m i.castSucc)⁻¹ * g_var 0 m i.succ) :=
      (hq0_eq ▸ (hτ_inv_near m i).self_of_nhds).2
    filter_upwards [hq_cont.eventually (hq0_eq ▸ hτ_inv_near m i), hg_mem_var] with
      ε ⟨hε_inv, _⟩ hmem_eps
    obtain ⟨u, hu_eq, _⟩ := hmem_eps m i.castSucc
    have hd_eps := (Matrix.isUnit_iff_isUnit_det _).mp (hu_eq ▸ u.isUnit)
    refine ⟨?_, hq_diff, hτInv_diff⟩; dsimp only [ξ_var]
    rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero hh (hb i)), one_smul, hε_inv,
      ← Matrix.mul_assoc, mul_nonsing_inv _ hd_eps, Matrix.one_mul]
  refine ⟨hg0, hξ0, hg_deriv, fun m i ↦ ?_,
    eventually_all.mpr fun m ↦ eventually_all.mpr fun i ↦ (hev_stage m i).mono fun _ hε ↦ hε.1,
    Eventually.of_forall fun ε m hm ↦ by dsimp only [g_var]; congr 1; exact Fin.ext (by simp; ring),
    hg_mem_var, fun m r ↦ ?_, Eventually.of_forall fun ε ↦ ?_, Eventually.of_forall fun ε ↦ ?_⟩
  · obtain ⟨_, hq_diff, hτInv_diff⟩ := (hev_stage m i).self_of_nhds
    exact (hτInv_diff.comp (0 : ℝ) hq_diff).const_smul (h * b i)⁻¹
  · have hd := (Matrix.isUnit_iff_isUnit_det _).mp (hu m r)
    dsimp only [δg]; split_ifs with hk
    · dsimp only [q]; rw [← hk, flattenMacroTrajectory_node hN hs hg_cont, ← Matrix.mul_assoc,
        nonsing_inv_mul _ hd, Matrix.one_mul]; exact hη
    · rw [Matrix.mul_zero]; exact g_alg.zero_mem
  · have hne : (⟨(⟨0, hN⟩ : Fin N).1 * s + (0 : Fin (s + 1)).1,
        stage_flat_idx_lt ⟨0, hN⟩ 0⟩ : Fin (N * s + 1)) ≠ k₀ := fun heq ↦ by
      have hv := congrArg Fin.val heq; simp at hv; omega
    dsimp only [g_var, q_var, q]; rw [ite_eq_right hne]
    exact flattenMacroTrajectory_node hN hs hg_cont ⟨0, hN⟩ 0
  · have hval : (N - 1) * s + s = N * s := by
      obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'; simp; ring
    have hne : (⟨(⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).1 * s + (Fin.last s).1,
        stage_flat_idx_lt ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last s)⟩ :
        Fin (N * s + 1)) ≠ k₀ := fun heq ↦ by
      have hv := congrArg Fin.val heq; dsimp at hv; rw [hval] at hv; omega
    dsimp only [g_var, q_var, q]; rw [ite_eq_right hne]
    exact flattenMacroTrajectory_node hN hs hg_cont ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last s)

/-- Variational SDIRK theorem for a general local retraction `τ`: stationarity of
`sdirkDiscreteAction h b ℓ` under all smooth fixed-endpoint group variations in `G` holds
if and only if `μ` satisfies `IsDiscreteEulerPoincare g_alg dτInv_pos dτInv_neg μ`. -/
theorem variational_generalSDIRK_retraction_iff (hN : 0 < N) (hs : 0 < s)
    {h : ℝ} (hh : h ≠ 0) {b : Fin s → ℝ} (hb : ∀ i, b i ≠ 0)
    (G : Subgroup (GL n 𝕜)) (g_alg : LieSubalgebra ℝ (Matrix n n 𝕜))
    (ℓ : Matrix n n 𝕜 → ℝ) (μ : Fin N → Fin s → Matrix n n 𝕜)
    (τ τInv : Matrix n n 𝕜 → Matrix n n 𝕜)
    (dτ_pos dτInv_pos dτInv_neg : Fin N → Fin s → (Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜))
    (g : Fin N → Fin (s + 1) → Matrix n n 𝕜) (ξ : Fin N → Fin s → Matrix n n 𝕜)
    (hu : ∀ m r, IsUnit (g m r)) (hg_mem : ∀ m r, (hu m r).unit ∈ G)
    (huτ : ∀ m i, IsUnit (τ ((h * b i) • ξ m i)))
    (hg_cont : IsMacroContinuous g) (hstep : IsSDIRKStageUpdate τ h b g ξ)
    (hℓ : ∀ m i, HasFDerivAt ℓ (frobeniusRealDualCLM (μ m i)) (ξ m i))
    (hτ_zero : τ 0 = 1)
    (hτ_deriv_zero : HasFDerivAt τ (ContinuousLinearMap.id ℝ (Matrix n n 𝕜)) 0)
    (hτ_mem : ∀ η ∈ g_alg, ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∃ u : GL n 𝕜, (u : Matrix n n 𝕜) = τ (ε • η) ∧ u ∈ G)
    (hτ_inv_near : ∀ m i, ∀ᶠ Q in 𝓝 (τ ((h * b i) • ξ m i)),
      τ (τInv Q) = Q ∧ DifferentiableAt ℝ τInv Q)
    (hτInv_left : ∀ m i, τInv (τ ((h * b i) • ξ m i)) = (h * b i) • ξ m i)
    (hτ : ∀ m i, HasFDerivAt τ
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip (τ ((h * b i) • ξ m i)) ∘L dτ_pos m i)
      ((h * b i) • ξ m i))
    (hinv_pos : ∀ m i v, dτInv_pos m i (dτ_pos m i v) = v)
    (hconj : ∀ m i η,
      dτInv_pos m i (τ ((h * b i) • ξ m i) * η * (τ ((h * b i) • ξ m i))⁻¹) = dτInv_neg m i η) :
    (∀ (g_var : ℝ → Fin N → Fin (s + 1) → Matrix n n 𝕜)
      (ξ_var : ℝ → Fin N → Fin s → Matrix n n 𝕜) (δg : Fin N → Fin (s + 1) → Matrix n n 𝕜),
      g_var 0 = g → ξ_var 0 = ξ →
      (∀ m r, HasDerivAt (fun ε ↦ g_var ε m r) (δg m r) 0) →
      (∀ m i, DifferentiableAt ℝ (fun ε ↦ ξ_var ε m i) 0) →
      (∀ᶠ ε in 𝓝 (0 : ℝ), IsSDIRKStageUpdate τ h b (g_var ε) (ξ_var ε)) →
      (∀ᶠ ε in 𝓝 (0 : ℝ), IsMacroContinuous (g_var ε)) →
      (∀ᶠ ε in 𝓝 (0 : ℝ), ∀ m r, ∃ u : GL n 𝕜, (u : Matrix n n 𝕜) = g_var ε m r ∧ u ∈ G) →
      (∀ m r, (g m r)⁻¹ * δg m r ∈ g_alg) →
      (∀ᶠ ε in 𝓝 (0 : ℝ), g_var ε ⟨0, hN⟩ 0 = g ⟨0, hN⟩ 0) →
      (∀ᶠ ε in 𝓝 (0 : ℝ), g_var ε ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last s) =
        g ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last s)) →
      HasDerivAt (fun ε ↦ sdirkDiscreteAction h b ℓ (ξ_var ε)) 0 0) ↔
    IsDiscreteEulerPoincare g_alg dτInv_pos dτInv_neg μ := by
  constructor
  · intro hstat
    have hbump {k₀ : Fin (N * s + 1)} (hk0 : 0 < k₀.1) (hkN : k₀.1 < N * s)
        {η : Matrix n n 𝕜} (hη : η ∈ g_alg) :
        let η_node : Fin N → Fin (s + 1) → Matrix n n 𝕜 := fun m' r' ↦
          (g m' r')⁻¹ * (if (⟨m'.1 * s + r'.1, stage_flat_idx_lt m' r'⟩ : Fin (N * s + 1)) = k₀
            then flattenMacroTrajectory hN hs g k₀ * η else 0)
        (∑ m' : Fin N, ∑ j : Fin (s - 1), inner ℝ
            (frobeniusAdjoint (dτInv_neg m' ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le s 1)⟩)
                (μ m' ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le s 1)⟩) -
              frobeniusAdjoint (dτInv_pos m' ⟨j.1 + 1, by omega⟩) (μ m' ⟨j.1 + 1, by omega⟩))
            (η_node m' ⟨j.1 + 1, by omega⟩)) +
        (∑ m' : Fin (N - 1), inner ℝ
            (frobeniusAdjoint (dτInv_neg ⟨m'.1, Nat.lt_of_lt_of_le m'.2 (Nat.sub_le N 1)⟩
                ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)
                (μ ⟨m'.1, Nat.lt_of_lt_of_le m'.2 (Nat.sub_le N 1)⟩
                  ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩) -
              frobeniusAdjoint (dτInv_pos ⟨m'.1 + 1, by omega⟩ ⟨0, hs⟩)
                (μ ⟨m'.1 + 1, by omega⟩ ⟨0, hs⟩))
            (η_node ⟨m'.1, Nat.lt_of_lt_of_le m'.2 (Nat.sub_le N 1)⟩ (Fin.last s))) = 0 := by
      obtain ⟨hg0, hξ0, hgd, hξd, hrelv, hcontv, hmemv, halgv, hf0, hfN⟩ :=
        bump_variation_retraction_props hN hs hh hb G g_alg τ τInv g ξ hu hg_mem hg_cont hstep
          hτ_zero hτ_deriv_zero hτ_mem hτ_inv_near hτInv_left hk0 hkN hη
      exact (hasDerivAt_sdirkDiscreteAction_general hN hs hh hb ℓ μ τ dτ_pos dτInv_pos dτInv_neg
        g ξ hu huτ hℓ hτ hinv_pos hconj _ _ _ hg0 hξ0 hgd hξd hrelv hcontv hf0 hfN).unique
        (hstat _ _ _ hg0 hξ0 hgd hξd hrelv hcontv hmemv halgv hf0 hfN)
    refine ⟨fun m i hi ↦ (frobeniusProj_eq_iff_forall_inner_sub_eq_zero g_alg _ _).mpr
        fun η hη ↦ ?_,
      fun m hm _ ↦ (frobeniusProj_eq_iff_forall_inner_sub_eq_zero g_alg _ _).mpr fun η hη ↦ ?_⟩
    · let k₀ : Fin (N * s + 1) := ⟨m.1 * s + (i.1 + 1), by nlinarith [m.2, hi]⟩
      have heq0 := hbump (k₀ := k₀) (by dsimp [k₀]; omega) (by dsimp [k₀]; nlinarith [m.2, hi]) hη
      dsimp only at heq0
      have h0_unflat := flattenMacroTrajectory_node hN hs hg_cont m ⟨i.1 + 1, Nat.lt_succ_of_lt hi⟩
      have hidx_iff (m' : Fin N) (r' : Fin (s + 1)) :
          ((⟨m'.1 * s + r'.1, stage_flat_idx_lt m' r'⟩ : Fin (N * s + 1)) = k₀) ↔
            m' = m ∧ r' = ⟨i.1 + 1, Nat.lt_succ_of_lt hi⟩ :=
        ⟨fun heq ↦ by
          have hv := congrArg Fin.val heq; dsimp [k₀] at hv
          have hr'_lt : r'.1 < s := by
            by_contra hge; have hrs : r'.1 = s := by have := r'.2; omega
            have hmod := congrArg (· % s) hv
            simp [hrs, mul_comm m.1 s, Nat.mod_eq_of_lt hi] at hmod
          have hm' : m'.1 = m.1 := by
            have h1 := congrArg (· / s) hv
            rw [mul_comm m'.1 s, Nat.mul_add_div hs, Nat.div_eq_of_lt hr'_lt, add_zero,
              mul_comm m.1 s, Nat.mul_add_div hs, Nat.div_eq_of_lt hi, add_zero] at h1; exact h1
          have hr' : r'.1 = i.1 + 1 := by
            have h2 := congrArg (· % s) hv
            rw [mul_comm m'.1 s, Nat.mul_add_mod, Nat.mod_eq_of_lt hr'_lt,
              mul_comm m.1 s, Nat.mul_add_mod, Nat.mod_eq_of_lt hi] at h2; exact h2
          exact ⟨Fin.ext hm', Fin.ext hr'⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
      have hη_at (m' : Fin N) (r' : Fin (s + 1)) :
          (g m' r')⁻¹ * (if (⟨m'.1 * s + r'.1, stage_flat_idx_lt m' r'⟩ : Fin (N * s + 1)) = k₀
            then flattenMacroTrajectory hN hs g k₀ * η else 0) =
            if m' = m ∧ r' = ⟨i.1 + 1, Nat.lt_succ_of_lt hi⟩ then η else 0 := by
        by_cases h1 : m' = m ∧ r' = ⟨i.1 + 1, Nat.lt_succ_of_lt hi⟩
        · have h1' := (hidx_iff m' r').mpr h1; obtain ⟨hm_eq, hr_eq⟩ := h1
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1' h),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hm_eq, hr_eq⟩ h), hm_eq, hr_eq, h0_unflat,
            ← Matrix.mul_assoc, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
              (hu m ⟨i.1 + 1, Nat.lt_succ_of_lt hi⟩)), Matrix.one_mul]
        · rw [ite_eq_right (fun h ↦ h1 ((hidx_iff m' r').mp h)), ite_eq_right h1, Matrix.mul_zero]
      simp_rw [hη_at] at heq0
      have hlast_ne : (Fin.last s : Fin (s + 1)) ≠ ⟨i.1 + 1, Nat.lt_succ_of_lt hi⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [hlast_ne, and_false, ↓reduceIte, inner_zero_right, Finset.sum_const_zero,
        add_zero] at heq0
      rw [Finset.sum_eq_single m] at heq0
      · rw [Finset.sum_eq_single ⟨i.1, by omega⟩] at heq0
        · simp only [true_and, ↓reduceIte] at heq0
          rw [← neg_sub, inner_neg_left, neg_eq_zero] at heq0; exact heq0
        · intro j _ hj
          have hne : ¬(m = m ∧ (⟨j.1 + 1, by omega⟩ : Fin (s + 1)) =
              ⟨i.1 + 1, Nat.lt_succ_of_lt hi⟩) := by
            rintro ⟨-, hj_eq⟩; exact hj (Fin.ext (Nat.succ.inj (congrArg Fin.val hj_eq)))
          rw [ite_eq_right hne, inner_zero_right]
        · exact fun hi0 ↦ absurd (Finset.mem_univ _) hi0
      · exact fun m' _ hm' ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [ite_eq_right (fun h ↦ hm' h.1), inner_zero_right]
      · exact fun hm0 ↦ absurd (Finset.mem_univ m) hm0
    · let k₀ : Fin (N * s + 1) := ⟨(m.1 + 1) * s, by nlinarith [hm]⟩
      have heq0 := hbump (k₀ := k₀) (Nat.mul_pos (Nat.succ_pos _) hs)
        (Nat.mul_lt_mul_of_pos_right hm hs) hη
      dsimp only at heq0
      have h0_unflat : flattenMacroTrajectory hN hs g k₀ = g m (Fin.last s) := by
        rw [show k₀ = ⟨m.1 * s + (Fin.last s).1, stage_flat_idx_lt m (Fin.last s)⟩ from
          Fin.ext (by dsimp [k₀]; ring)]
        exact flattenMacroTrajectory_node hN hs hg_cont m (Fin.last s)
      have hη_int : ∀ (m' : Fin N) (j : Fin (s - 1)),
          (g m' ⟨j.1 + 1, by omega⟩)⁻¹ *
            (if (⟨m'.1 * s + (⟨j.1 + 1, by omega⟩ : Fin (s + 1)).1,
                stage_flat_idx_lt m' ⟨j.1 + 1, by omega⟩⟩ : Fin (N * s + 1)) = k₀ then
              flattenMacroTrajectory hN hs g k₀ * η else 0) = 0 := fun m' j ↦ by
        have hj_lt : j.1 + 1 < s := by have := j.2; omega
        have hne : (⟨m'.1 * s + (⟨j.1 + 1, by omega⟩ : Fin (s + 1)).1,
            stage_flat_idx_lt m' ⟨j.1 + 1, by omega⟩⟩ : Fin (N * s + 1)) ≠ k₀ := fun heq ↦ by
          have hmod := congrArg (fun x : Fin (N * s + 1) ↦ x.1 % s) heq
          dsimp [k₀] at hmod
          rw [mul_comm m'.1 s, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt, Nat.mul_mod_left] at hmod
          omega
        rw [ite_eq_right hne, Matrix.mul_zero]
      have hidx_iff (m' : Fin (N - 1)) :
          ((⟨m'.1 * s + (Fin.last s).1, stage_flat_idx_lt
            ⟨m'.1, Nat.lt_of_lt_of_le m'.2 (Nat.sub_le N 1)⟩ (Fin.last s)⟩ : Fin (N * s + 1)) = k₀)
            ↔ m'.1 = m.1 :=
        ⟨fun heq ↦ by
          have hv := congrArg Fin.val heq; dsimp [k₀] at hv
          exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hs (by linarith)),
        fun hm' ↦ Fin.ext (by dsimp [k₀]; rw [hm']; ring)⟩
      have hη_bnd (m' : Fin (N - 1)) :
          (g ⟨m'.1, Nat.lt_of_lt_of_le m'.2 (Nat.sub_le N 1)⟩ (Fin.last s))⁻¹ *
            (if (⟨(⟨m'.1, Nat.lt_of_lt_of_le m'.2 (Nat.sub_le N 1)⟩ : Fin N).1 * s +
                (Fin.last s).1, stage_flat_idx_lt
                  ⟨m'.1, Nat.lt_of_lt_of_le m'.2 (Nat.sub_le N 1)⟩ (Fin.last s)⟩ :
                Fin (N * s + 1)) = k₀
              then flattenMacroTrajectory hN hs g k₀ * η else 0) =
            if m'.1 = m.1 then η else 0 := by
        by_cases h1 : m'.1 = m.1
        · have h1' := (hidx_iff m').mpr h1
          have hm_eq : (⟨m'.1, Nat.lt_of_lt_of_le m'.2 (Nat.sub_le N 1)⟩ : Fin N) = m := Fin.ext h1
          have hd' := (Matrix.isUnit_iff_isUnit_det _).mp (hu m (Fin.last s))
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1' h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), hm_eq, h0_unflat, ← Matrix.mul_assoc,
            nonsing_inv_mul _ hd', Matrix.one_mul]
        · rw [ite_eq_right (fun h ↦ h1 ((hidx_iff m').mp h)), ite_eq_right h1, Matrix.mul_zero]
      simp_rw [hη_int, hη_bnd] at heq0
      simp only [inner_zero_right, Finset.sum_const_zero, zero_add] at heq0
      rw [Finset.sum_eq_single ⟨m.1, by omega⟩] at heq0
      · simp only [↓reduceIte] at heq0
        rw [← neg_sub, inner_neg_left, neg_eq_zero] at heq0; exact heq0
      · exact fun m' _ hm' ↦ by rw [ite_eq_right (fun h1 ↦ hm' (Fin.ext h1)), inner_zero_right]
      · exact fun hm0 ↦ absurd (Finset.mem_univ _) hm0
  · rintro ⟨hwithin, hcross⟩ g_var ξ_var δg hg0 hξ0 hg_deriv hξ_diff hrel hvar_cont _ hδg_alg
      hfix0 hfixN
    refine (hasDerivAt_sdirkDiscreteAction_general hN hs hh hb ℓ μ τ dτ_pos dτInv_pos dτInv_neg
      g ξ hu huτ hℓ hτ hinv_pos hconj g_var ξ_var δg hg0 hξ0 hg_deriv hξ_diff hrel hvar_cont
      hfix0 hfixN).congr_deriv ?_
    have hw0 (m : Fin N) (i : Fin (s - 1)) :
        inner ℝ (frobeniusAdjoint (dτInv_neg m ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le s 1)⟩)
            (μ m ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le s 1)⟩) -
          frobeniusAdjoint (dτInv_pos m ⟨i.1 + 1, by omega⟩) (μ m ⟨i.1 + 1, by omega⟩))
          ((g m ⟨i.1 + 1, by omega⟩)⁻¹ * δg m ⟨i.1 + 1, by omega⟩) = 0 := by
      rw [← neg_sub, inner_neg_left, neg_eq_zero]
      exact (frobeniusProj_eq_iff_forall_inner_sub_eq_zero g_alg _ _).mp
        (hwithin m ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le s 1)⟩ (by have := i.2; dsimp; omega)) _
        (hδg_alg m ⟨i.1 + 1, by omega⟩)
    have hc0 (m : Fin (N - 1)) :
        inner ℝ (frobeniusAdjoint (dτInv_neg ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le N 1)⟩
              ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)
            (μ ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le N 1)⟩
              ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩) -
          frobeniusAdjoint (dτInv_pos ⟨m.1 + 1, by omega⟩ ⟨0, hs⟩)
            (μ ⟨m.1 + 1, by omega⟩ ⟨0, hs⟩))
          ((g ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le N 1)⟩ (Fin.last s))⁻¹ *
            δg ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le N 1)⟩ (Fin.last s)) = 0 := by
      rw [← neg_sub, inner_neg_left, neg_eq_zero]
      exact (frobeniusProj_eq_iff_forall_inner_sub_eq_zero g_alg _ _).mp
        (hcross ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le N 1)⟩ (by have := m.2; dsimp; omega) hs) _
        (hδg_alg ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le N 1)⟩ (Fin.last s))
    simp_rw [hw0, hc0]; simp

/-- Variational SDIRK theorem specialized to `Matrix.scaledCayley` on
`Matrix.quadraticSubgroup J`. -/
theorem variational_generalSDIRK_scaledCayley_iff (hN : 0 < N) (hs : 0 < s)
    {h : ℝ} (hh : h ≠ 0) {b : Fin s → ℝ} (hb : ∀ i, b i ≠ 0)
    (J : Matrix n n 𝕜) (Binv : Matrix n n 𝕜 → Matrix n n 𝕜) (M : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜)
    (hBM : ∀ X : Matrix n n 𝕜, Binv Xᴴ = M X)
    (hM : ∀ u v : Matrix n n 𝕜, inner ℝ (M u) v = inner ℝ u (M v))
    (g : Fin N → Fin (s + 1) → Matrix n n 𝕜) (ξ : Fin N → Fin s → Matrix n n 𝕜)
    (hu : ∀ m r, IsUnit (g m r)) (hg_mem : ∀ m r, (hu m r).unit ∈ quadraticSubgroup J)
    (hsub : ∀ m i, IsUnit (1 - (1 / 2 : ℝ) • ((h * b i) • ξ m i)))
    (hadd : ∀ m i, IsUnit (1 + (1 / 2 : ℝ) • ((h * b i) • ξ m i)))
    (hg_cont : IsMacroContinuous g) (hstep : IsSDIRKStageUpdate scaledCayley h b g ξ) :
    (∀ (g_var : ℝ → Fin N → Fin (s + 1) → Matrix n n 𝕜)
      (ξ_var : ℝ → Fin N → Fin s → Matrix n n 𝕜) (δg : Fin N → Fin (s + 1) → Matrix n n 𝕜),
      g_var 0 = g → ξ_var 0 = ξ →
      (∀ m r, HasDerivAt (fun ε ↦ g_var ε m r) (δg m r) 0) →
      (∀ m i, DifferentiableAt ℝ (fun ε ↦ ξ_var ε m i) 0) →
      (∀ᶠ ε in 𝓝 (0 : ℝ), IsSDIRKStageUpdate scaledCayley h b (g_var ε) (ξ_var ε)) →
      (∀ᶠ ε in 𝓝 (0 : ℝ), IsMacroContinuous (g_var ε)) →
      (∀ᶠ ε in 𝓝 (0 : ℝ), ∀ m r,
        ∃ u : GL n 𝕜, (u : Matrix n n 𝕜) = g_var ε m r ∧ u ∈ quadraticSubgroup J) →
      (∀ m r, (g m r)⁻¹ * δg m r ∈ quadraticLieSubalgebra J) →
      (∀ᶠ ε in 𝓝 (0 : ℝ), g_var ε ⟨0, hN⟩ 0 = g ⟨0, hN⟩ 0) →
      (∀ᶠ ε in 𝓝 (0 : ℝ), g_var ε ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last s) =
        g ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last s)) →
      HasDerivAt (fun ε ↦ sdirkDiscreteAction h b (reducedLagrangian Binv) (ξ_var ε)) 0 0) ↔
    let μ : Fin N → Fin s → Matrix n n 𝕜 := fun m i ↦ Binv (ξ m i)ᴴ
    (∀ (m : Fin N) (i : Fin s) (hi : i.1 + 1 < s),
      frobeniusProj (quadraticLieSubalgebra J)
          (dScaledCayleyInv ((h * b ⟨i.1 + 1, hi⟩) • (ξ m ⟨i.1 + 1, hi⟩)ᴴ) (μ m ⟨i.1 + 1, hi⟩)) =
        frobeniusProj (quadraticLieSubalgebra J)
          (dScaledCayleyInv (-(h * b i) • (ξ m i)ᴴ) (μ m i))) ∧
    (∀ (m : Fin N) (hm : m.1 + 1 < N),
      frobeniusProj (quadraticLieSubalgebra J)
          (dScaledCayleyInv ((h * b ⟨0, hs⟩) • (ξ ⟨m.1 + 1, hm⟩ ⟨0, hs⟩)ᴴ)
            (μ ⟨m.1 + 1, hm⟩ ⟨0, hs⟩)) =
        frobeniusProj (quadraticLieSubalgebra J)
          (dScaledCayleyInv (-(h * b ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩) •
            (ξ m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩)ᴴ)
            (μ m ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩))) := by
  have hiff := variational_generalSDIRK_retraction_iff hN hs hh hb (quadraticSubgroup J)
    (quadraticLieSubalgebra J) (reducedLagrangian Binv) (fun m i ↦ Binv (ξ m i)ᴴ)
    scaledCayley scaledCayleyInv (fun m i ↦ dScaledCayleyCLM ((h * b i) • ξ m i))
    (fun m i ↦ dScaledCayleyInvCLM ((h * b i) • ξ m i))
    (fun m i ↦ dScaledCayleyInvCLM (-((h * b i) • ξ m i)))
    g ξ hu hg_mem (fun m i ↦ isUnit_scaledCayley (hsub m i) (hadd m i)) hg_cont hstep
    (fun m i ↦ hasFDerivAt_reducedLagrangian M hBM hM (ξ m i))
    scaledCayley_zero hasFDerivAt_scaledCayley_zero
    (fun η hη ↦ by
      have det_ev {f : ℝ → Matrix n n 𝕜} (hf : ContinuousAt f 0) (hu0 : IsUnit (f 0)) :
          ∀ᶠ ε in 𝓝 (0 : ℝ), IsUnit (f ε) :=
        ((continuous_id.matrix_det.continuousAt.comp hf).eventually_ne
          ((Matrix.isUnit_iff_isUnit_det _).mp hu0).ne_zero).mono fun _ h ↦
            (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
      have hsc : ContinuousAt (fun ε : ℝ ↦ ε • η) 0 :=
        continuous_id.continuousAt.smul continuousAt_const
      filter_upwards [det_ev ((continuousAt_const (y := (1 : Matrix n n 𝕜))).sub
            ((continuousAt_const (y := (1 / 2 : ℝ))).smul hsc)) (by simp),
        det_ev ((continuousAt_const (y := (1 : Matrix n n 𝕜))).add
            ((continuousAt_const (y := (1 / 2 : ℝ))).smul hsc)) (by simp)] with ε hs' ha'
      exact ⟨(isUnit_scaledCayley hs' ha').unit, rfl,
        scaledCayley_mem_quadraticSubgroup ((quadraticLieSubalgebra J).smul_mem ε hη) hs' ha'⟩)
    (fun m i ↦ by
      have hd :=
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_scaledCayley (hsub m i))).ne_zero
      filter_upwards [(continuous_id.matrix_det.continuousAt.comp
        (continuousAt_const.add continuousAt_id)).eventually_ne hd] with Q hQ0
      have hQ : IsUnit (1 + Q) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hQ0)
      exact ⟨scaledCayley_scaledCayleyInv hQ, differentiableAt_scaledCayleyInv hQ⟩)
    (fun m i ↦ scaledCayleyInv_scaledCayley (hsub m i))
    (fun m i ↦ hasFDerivAt_scaledCayley_rightTriv (hsub m i) (hadd m i))
    (fun m i v ↦ dScaledCayleyInv_dScaledCayley (hsub m i) (hadd m i) v)
    (fun m i η ↦ dScaledCayleyInv_conj_scaledCayley (hsub m i) (hadd m i) η)
  rw [hiff, isDiscreteEulerPoincare_iff]
  have hcs (r : ℝ) (X : Matrix n n 𝕜) : (r • X)ᴴ = r • Xᴴ := by ext a b; simp [star_smul]
  refine ⟨fun h1 ↦ ⟨fun m i hi ↦ ?_, fun m hm ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun m i hi ↦ ?_, fun m hm _ ↦ ?_⟩⟩
  · simpa only [frobeniusAdjoint_dScaledCayleyInvCLM_apply, Matrix.conjTranspose_neg, hcs,
      neg_smul] using h1.1 m i hi
  · simpa only [frobeniusAdjoint_dScaledCayleyInvCLM_apply, Matrix.conjTranspose_neg, hcs,
      neg_smul] using h1.2 m hm hs
  · simpa only [frobeniusAdjoint_dScaledCayleyInvCLM_apply, Matrix.conjTranspose_neg, hcs,
      neg_smul] using h1 m i hi
  · simpa only [frobeniusAdjoint_dScaledCayleyInvCLM_apply, Matrix.conjTranspose_neg, hcs,
      neg_smul] using h2 m hm

end VariationalTheorem

end Papers.arxiv_2112_13721

end
