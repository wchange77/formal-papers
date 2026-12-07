module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru Wang, Chengchang Liu, John C. S. Lui,
   "On the Convergence of Stochastic Low-Rank Adaptation", arXiv:2607.21975 (v1),
   https://arxiv.org/abs/2607.21975v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_21975.Deterministic
public import Papers.arxiv_2607_21975.FactorGeometry
public import Papers.arxiv_2607_21975.StochasticProduct

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# LoRA-NSGDM Algorithm, Local Control, Tracking, and Descent

Formalization of Algorithm 2 (`LoRA-NSGDM`, `alg:lora-nsgdm`), Lemmas 4.2–4.4
(`lem:nsgdm-local-control`, `lem:nsgdm-tracking`, `lem:nsgdm-descent`) from Ru Wang, Chengchang
Liu, and John C. S. Lui, *On the Convergence of Stochastic Low-Rank Adaptation*
(`arXiv:2607.21975v1`), proved under standard Lean axioms.

## Main declarations

* `nsgdmAlpha`, `nsgdmGamma`, `nsgdmRadius`, `nsgdmLocalLip`: horizon-dependent momentum weight
  `α = T⁻¹/²`, normalized step length `γ = T⁻⁷/⁸`, deterministic trajectory radius
  `R_T = ‖V₀‖_F + T γ`, and local smoothness scale `L_T = ‖∇ f(0)‖_F + (3 / 2) ρ R_T^2`.
* `nsgdmState`, `nsgdmIterate`, `nsgdmMomentum`, `nsgdmStatePrefix`: stacked LoRA-NSGDM updates
  `M_t = (1 - α) M_{t-1} + α G(V_t; ξ_t)` and `V_{t+1} = V_t - γ M_t / ‖M_t‖_F` from Algorithm 2.
* `nsgdm_step_norm_le`, `nsgdm_norm_iterate_le_linear`, `nsgdm_norm_iterate_le`,
  `nsgdm_norm_prefix_le`, `nsgdm_segment_norm_le`, `nsgdm_local_smoothness`,
  `nsgdm_oracle_control`: Lemma 4.2 (`lem:nsgdm-local-control`).
* `nsgdm_tracking`: Lemma 4.3 (`lem:nsgdm-tracking`) bounding the time-averaged momentum tracking
  error `T⁻¹ ∑_{t < T} 𝔼‖M_t - ∇ J(V_t)‖_F`.
* `nsgdm_descent`: Lemma 4.4 (`lem:nsgdm-descent`) establishing one-step objective descent up to
  momentum tracking error and quadratic step size.

## Source correspondence

From `main.tex` (`arXiv:2607.21975v1`):

* Section `\label{sec:stochastic}`, Algorithm `\label{alg:lora-nsgdm}`, Equations
  `\label{eq:nsgdm-scales}`–`\label{eq:nsgdm-descent}`:
  `nsgdmAlpha`, `nsgdmGamma`, `nsgdmRadius`, `nsgdmLocalLip`, `nsgdmState`, `nsgdmIterate`,
  `nsgdmMomentum`, `nsgdm_norm_iterate_le`, `nsgdm_tracking`, `nsgdm_descent`.
* Appendix `\label{app:stochastic}`, Proofs of Lemmas `\ref{lem:nsgdm-local-control}`,
  `\ref{lem:nsgdm-tracking}`, and `\ref{lem:nsgdm-descent}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2607_21975

/-- Entrywise product `MeasurableSpace` structure on real matrices. -/
local instance instMeasurableSpaceMatrix {p q : Type*} :
    MeasurableSpace (Matrix p q ℝ) :=
  (inferInstance : MeasurableSpace (p → q → ℝ))

local instance instSecondCountableTopologyMatrix {p q : Type*} [Finite p] [Finite q] :
    SecondCountableTopology (Matrix p q ℝ) :=
  (inferInstance : SecondCountableTopology (p → q → ℝ))

local instance instBorelSpaceMatrix {p q : Type*} [Finite p] [Finite q] :
    BorelSpace (Matrix p q ℝ) := by
  have := @Finite.to_countable p _; have := @Finite.to_countable q _
  exact (inferInstance : BorelSpace (p → q → ℝ))

local instance instPseudoMetrizableSpaceMatrix {p q : Type*} [Finite p] [Finite q] :
    TopologicalSpace.PseudoMetrizableSpace (Matrix p q ℝ) := by
  have := @Finite.to_countable p _; have := @Finite.to_countable q _
  exact (inferInstance : TopologicalSpace.PseudoMetrizableSpace (p → q → ℝ))

local instance instOpensMeasurableSpaceMatrixFrob {p q : Type*} [Fintype p] [Fintype q] :
    @OpensMeasurableSpace (Matrix p q ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
      instMeasurableSpaceMatrix where
  borel_le := instBorelSpaceMatrix.measurable_eq.ge

local instance instPseudoMetrizableSpaceMatrixFrob {p q : Type*} [Fintype p] [Fintype q] :
    @TopologicalSpace.PseudoMetrizableSpace (Matrix p q ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace := by
  have := @Finite.to_countable p _; have := @Finite.to_countable q _
  exact (inferInstance : TopologicalSpace.PseudoMetrizableSpace (p → q → ℝ))

/-! ### Algorithm 2 (LoRA-NSGDM) Definitions and Scales -/

@[expose] section Definitions

variable {m n r Ξ : Type*} [Fintype m] [Fintype n] [Fintype r]

/-- Momentum averaging parameter `α = T⁻¹/²` in Algorithm 2 (`alg:lora-nsgdm`). -/
def nsgdmAlpha (T : ℕ) : ℝ :=
  (T : ℝ) ^ (-(1 / 2 : ℝ))

/-- Defining formula for `nsgdmAlpha`. -/
theorem nsgdmAlpha_def (T : ℕ) : nsgdmAlpha T = (T : ℝ) ^ (-(1 / 2 : ℝ)) := rfl

/-- Normalized step length `γ = T⁻⁷/⁸` in Algorithm 2 (`alg:lora-nsgdm`). -/
def nsgdmGamma (T : ℕ) : ℝ :=
  (T : ℝ) ^ (-(7 / 8 : ℝ))

/-- Defining formula for `nsgdmGamma`. -/
theorem nsgdmGamma_def (T : ℕ) : nsgdmGamma T = (T : ℝ) ^ (-(7 / 8 : ℝ)) := rfl

/-- Deterministic trajectory radius `R_T = ‖V₀‖_F + T γ` from `\eqref{eq:nsgdm-scales}`. -/
def nsgdmRadius (normV₀ : ℝ) (T : ℕ) : ℝ :=
  normV₀ + (T : ℝ) * nsgdmGamma T

/-- Defining formula for `nsgdmRadius`. -/
theorem nsgdmRadius_def (normV₀ : ℝ) (T : ℕ) :
    nsgdmRadius normV₀ T = normV₀ + (T : ℝ) * nsgdmGamma T := rfl

/-- Local Lipschitz constant `L_T = ‖∇ f(0)‖_F + (3 / 2) ρ R_T^2` from `\eqref{eq:nsgdm-scales}`. -/
def nsgdmLocalLip (ρ normGradF0 normV₀ : ℝ) (T : ℕ) : ℝ :=
  normGradF0 + 3 * ρ * (nsgdmRadius normV₀ T) ^ 2 / 2

/-- Defining formula for `nsgdmLocalLip`. -/
theorem nsgdmLocalLip_def (ρ normGradF0 normV₀ : ℝ) (T : ℕ) :
    nsgdmLocalLip ρ normGradF0 normV₀ T =
      normGradF0 + 3 * ρ * (nsgdmRadius normV₀ T) ^ 2 / 2 := rfl

/-- Joint state `(V_t, M_{t-1})` of Algorithm 2 (`alg:lora-nsgdm`) along trajectory `ω : ℕ → Ξ`,
initialized at `(V₀, 0)`. When `M_t = 0`, `nsgdmGamma T / ‖M_t‖ = 0` so `V_{t+1} = V_t`. -/
def nsgdmState (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) :
    ℕ → Matrix (m ⊕ n) r ℝ × Matrix (m ⊕ n) r ℝ
  | 0 => (V₀, 0)
  | t + 1 =>
      let st := nsgdmState gradStoch V₀ T ω t
      let M :=
        (1 - nsgdmAlpha T) • st.2 + nsgdmAlpha T • factorStochGrad gradStoch st.1 (ω t)
      (st.1 - (nsgdmGamma T / ‖M‖) • M, M)

/-- Factor iterate `V_t` generated by Algorithm 2 (`alg:lora-nsgdm`). -/
def nsgdmIterate (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) (t : ℕ) : Matrix (m ⊕ n) r ℝ :=
  (nsgdmState gradStoch V₀ T ω t).1

/-- Defining formula for `nsgdmIterate`. -/
theorem nsgdmIterate_def (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) (t : ℕ) :
    nsgdmIterate gradStoch V₀ T ω t = (nsgdmState gradStoch V₀ T ω t).1 := rfl

/-- Momentum estimator `M_t = (1 - α) M_{t-1} + α G(V_t; ξ_t)` at step `t ≥ 0` in Algorithm 2. -/
def nsgdmMomentum (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) (t : ℕ) : Matrix (m ⊕ n) r ℝ :=
  (1 - nsgdmAlpha T) • (nsgdmState gradStoch V₀ T ω t).2 +
    nsgdmAlpha T • factorStochGrad gradStoch (nsgdmIterate gradStoch V₀ T ω t) (ω t)

/-- Defining formula for `nsgdmMomentum`. -/
theorem nsgdmMomentum_def (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) (t : ℕ) :
    nsgdmMomentum gradStoch V₀ T ω t =
      (1 - nsgdmAlpha T) • (nsgdmState gradStoch V₀ T ω t).2 +
        nsgdmAlpha T • factorStochGrad gradStoch (nsgdmIterate gradStoch V₀ T ω t) (ω t) := rfl

/-- Initial momentum `M_0 = α G(V_0; ξ_0)` at step `0`. -/
@[simp]
theorem nsgdmMomentum_zero (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) :
    nsgdmMomentum gradStoch V₀ T ω 0 =
      nsgdmAlpha T • factorStochGrad gradStoch V₀ (ω 0) := by
  simp [nsgdmMomentum, nsgdmState, nsgdmIterate]

/-- Finite-prefix version of `nsgdmState` depending only on `(ω 0, …, ω (t - 1))`. -/
def nsgdmStatePrefix (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) :
    (t : ℕ) → (Fin t → Ξ) → Matrix (m ⊕ n) r ℝ × Matrix (m ⊕ n) r ℝ
  | 0, _ => (V₀, 0)
  | t + 1, p =>
      let st := nsgdmStatePrefix gradStoch V₀ T t (fun j : Fin t ↦ p j.castSucc)
      let M :=
        (1 - nsgdmAlpha T) • st.2 +
          nsgdmAlpha T • factorStochGrad gradStoch st.1 (p (Fin.last t))
      (st.1 - (nsgdmGamma T / ‖M‖) • M, M)

@[simp]
theorem nsgdmIterate_zero (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) :
    nsgdmIterate gradStoch V₀ T ω 0 = V₀ := rfl

@[simp]
theorem nsgdmIterate_succ (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) (t : ℕ) :
    nsgdmIterate gradStoch V₀ T ω (t + 1) =
      nsgdmIterate gradStoch V₀ T ω t -
        (nsgdmGamma T / ‖nsgdmMomentum gradStoch V₀ T ω t‖) •
          nsgdmMomentum gradStoch V₀ T ω t := rfl

@[simp]
theorem nsgdmState_snd_succ (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) (t : ℕ) :
    (nsgdmState gradStoch V₀ T ω (t + 1)).2 = nsgdmMomentum gradStoch V₀ T ω t := rfl

theorem nsgdmState_eq_prefix (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) (t : ℕ) :
    nsgdmState gradStoch V₀ T ω t = nsgdmStatePrefix gradStoch V₀ T t (pastSamples t ω) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [nsgdmState, nsgdmStatePrefix, ih]; rfl

end Definitions

/-! ### Helper Bounds on `α`, `γ`, Measurability, and Product Integrability -/

section Helpers

theorem nsgdmAlpha_pos {T : ℕ} (hT : 1 ≤ T) : 0 < nsgdmAlpha T :=
  Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.succ_le_iff.1 hT)) _

theorem nsgdmAlpha_le_one {T : ℕ} (hT : 1 ≤ T) : nsgdmAlpha T ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 hT) (by norm_num)

theorem nsgdmGamma_pos {T : ℕ} (hT : 1 ≤ T) : 0 < nsgdmGamma T :=
  Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.succ_le_iff.1 hT)) _

theorem nsgdmGamma_le_one {T : ℕ} (hT : 1 ≤ T) : nsgdmGamma T ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 hT) (by norm_num)

theorem nsgdmRadius_nonneg {normV₀ : ℝ} (hV₀ : 0 ≤ normV₀) {T : ℕ} (hT : 1 ≤ T) :
    0 ≤ nsgdmRadius normV₀ T := by
  have hγ := (nsgdmGamma_pos hT).le; rw [nsgdmRadius_def]; positivity

theorem nsgdmLocalLip_nonneg {ρ normGradF0 normV₀ : ℝ} (hρ : 0 ≤ ρ)
    (hG0 : 0 ≤ normGradF0) (hV₀ : 0 ≤ normV₀) {T : ℕ} (hT : 1 ≤ T) :
    0 ≤ nsgdmLocalLip ρ normGradF0 normV₀ T := by
  have hR := nsgdmRadius_nonneg hV₀ hT; rw [nsgdmLocalLip_def]; positivity

theorem one_sub_nsgdmAlpha_nonneg {T : ℕ} (hT : 1 ≤ T) : 0 ≤ 1 - nsgdmAlpha T :=
  sub_nonneg.2 (nsgdmAlpha_le_one hT)

theorem one_sub_nsgdmAlpha_lt_one {T : ℕ} (hT : 1 ≤ T) : 1 - nsgdmAlpha T < 1 :=
  sub_lt_self 1 (nsgdmAlpha_pos hT)

private lemma geom_sum_le_inv_of_nonneg_lt_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    ∑ i ∈ range k, q ^ i ≤ (1 - q)⁻¹ := by
  have hpos : 0 < 1 - q := sub_pos.2 hq1; rw [geom_sum_eq hq1.ne]
  have hnum : 1 - q ^ k ≤ 1 := sub_le_self 1 (pow_nonneg hq0 k)
  have heq : (q ^ k - 1) / (q - 1) = (1 - q ^ k) / (1 - q) := by
    rw [div_eq_div_iff (sub_ne_zero.2 hq1.ne) hpos.ne']; ring
  calc (q ^ k - 1) / (q - 1) = (1 - q ^ k) / (1 - q) := heq
    _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right hnum hpos.le
    _ = (1 - q)⁻¹ := one_div _

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α]
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_loraProduct {m n r : Type*} [Fintype r] :
    Continuous (loraProduct : Matrix (m ⊕ n) r ℝ → Matrix m n ℝ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [loraProduct_def, Matrix.mul_apply]
  refine continuous_sum_finset Finset.univ fun l _ ↦ Continuous.mul ?_ ?_
  · exact (continuous_apply l).comp (continuous_apply (Sum.inl i))
  · exact (continuous_apply l).comp (continuous_apply (Sum.inr j))

variable {m n r Ξ : Type*} [Fintype m] [Fintype n] [Fintype r]

private def liftFactorGrad (V : Matrix (m ⊕ n) r ℝ) (G : Matrix m n ℝ) : Matrix (m ⊕ n) r ℝ :=
  Matrix.fromRows (G * (bottomFactor V)ᵀ) (Gᵀ * topFactor V)

omit [Fintype r] in
private lemma continuous_liftFactorGrad_pair :
    Continuous (fun q : Matrix (m ⊕ n) r ℝ × Matrix m n ℝ ↦ liftFactorGrad q.1 q.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun k ↦ ?_
  rcases i with i | j
  · simp only [liftFactorGrad, Matrix.fromRows_apply_inl, Matrix.mul_apply,
      Matrix.transpose_apply]
    refine continuous_sum_finset Finset.univ fun l _ ↦ Continuous.mul ?_ ?_
    · exact (continuous_apply l).comp ((continuous_apply i).comp continuous_snd)
    · exact (continuous_apply k).comp ((continuous_apply (Sum.inr l)).comp continuous_fst)
  · simp only [liftFactorGrad, Matrix.fromRows_apply_inr, Matrix.mul_apply,
      Matrix.transpose_apply]
    refine continuous_sum_finset Finset.univ fun l _ ↦ Continuous.mul ?_ ?_
    · exact (continuous_apply j).comp ((continuous_apply l).comp continuous_snd)
    · exact (continuous_apply k).comp ((continuous_apply (Sum.inl l)).comp continuous_fst)

theorem continuous_loraGrad {ρ : ℝ}
    {f : Matrix m n ℝ → ℝ} {gradF : Matrix m n ℝ → Matrix m n ℝ}
    (hf : TauCeti.HasLipschitzGrad ρ f gradF) :
    Continuous (loraGrad (r := r) gradF) := by
  have heq : (loraGrad (r := r) gradF) =
      fun V ↦ liftFactorGrad V (gradF (loraProduct V)) := by
    ext V i k
    rw [loraGrad_def]
    rfl
  rw [heq]
  exact continuous_liftFactorGrad_pair.comp
    (continuous_id.prodMk (hf.continuous_grad.comp continuous_loraProduct))

theorem measurable_uncurry_factorStochGrad [MeasurableSpace Ξ]
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ}
    (hMeas : Measurable (Function.uncurry gradStoch)) :
    Measurable (Function.uncurry (factorStochGrad (r := r) gradStoch)) := by
  have heq : Function.uncurry (factorStochGrad (r := r) gradStoch) =
      fun q : Matrix (m ⊕ n) r ℝ × Ξ ↦
        liftFactorGrad q.1 (Function.uncurry gradStoch (loraProduct q.1, q.2)) := by
    ext ⟨V, ξ⟩ i k; rw [Function.uncurry_apply_pair, factorStochGrad_def]; rfl
  rw [heq]
  exact continuous_liftFactorGrad_pair.measurable.comp
    (measurable_fst.prodMk
      (hMeas.comp ((continuous_loraProduct.measurable.comp measurable_fst).prodMk measurable_snd)))

theorem measurable_nsgdmStatePrefix [MeasurableSpace Ξ]
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ}
    (hMeas : Measurable (Function.uncurry gradStoch))
    (V₀ : Matrix (m ⊕ n) r ℝ) (T t : ℕ) :
    Measurable (nsgdmStatePrefix gradStoch V₀ T t) := by
  have hfsg := measurable_uncurry_factorStochGrad (r := r) hMeas
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hprev : Measurable (fun p : Fin (t + 1) → Ξ ↦
        nsgdmStatePrefix gradStoch V₀ T t (fun j : Fin t ↦ p j.castSucc)) :=
      ih.comp (measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.castSucc)
    have hgrad : Measurable (fun p : Fin (t + 1) → Ξ ↦
        factorStochGrad gradStoch
          (nsgdmStatePrefix gradStoch V₀ T t (fun j : Fin t ↦ p j.castSucc)).1
          (p (Fin.last t))) := by
      have heq_grad : (fun p : Fin (t + 1) → Ξ ↦
          factorStochGrad gradStoch
            (nsgdmStatePrefix gradStoch V₀ T t (fun j : Fin t ↦ p j.castSucc)).1
            (p (Fin.last t))) =
          Function.uncurry (factorStochGrad gradStoch) ∘
            (fun p : Fin (t + 1) → Ξ ↦
              ((nsgdmStatePrefix gradStoch V₀ T t (fun j : Fin t ↦ p j.castSucc)).1,
                p (Fin.last t))) := rfl
      rw [heq_grad]
      exact hfsg.comp ((measurable_fst.comp hprev).prodMk (measurable_pi_apply (Fin.last t)))
    have hM : Measurable (fun p : Fin (t + 1) → Ξ ↦
        (1 - nsgdmAlpha T) •
          (nsgdmStatePrefix gradStoch V₀ T t (fun j : Fin t ↦ p j.castSucc)).2 +
          nsgdmAlpha T •
            factorStochGrad gradStoch
              (nsgdmStatePrefix gradStoch V₀ T t (fun j : Fin t ↦ p j.castSucc)).1
              (p (Fin.last t))) :=
      ((measurable_snd.comp hprev).const_smul (1 - nsgdmAlpha T)).add
        (hgrad.const_smul (nsgdmAlpha T))
    exact ((measurable_fst.comp hprev).sub
      ((measurable_const.div (continuous_norm.measurable.comp hM)).smul hM)).prodMk hM

theorem measurable_nsgdmIterate [MeasurableSpace Ξ]
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ}
    (hMeas : Measurable (Function.uncurry gradStoch))
    (V₀ : Matrix (m ⊕ n) r ℝ) (T t : ℕ) :
    Measurable (fun ω ↦ nsgdmIterate gradStoch V₀ T ω t) := by
  have heq : (fun ω ↦ nsgdmIterate gradStoch V₀ T ω t) =
      fun ω ↦ (nsgdmStatePrefix gradStoch V₀ T t (pastSamples t ω)).1 := by
    ext ω; simp [nsgdmIterate, nsgdmState_eq_prefix]
  rw [heq]
  exact measurable_fst.comp
    ((measurable_nsgdmStatePrefix hMeas V₀ T t).comp (measurable_pastSamples t))

theorem measurable_nsgdmMomentum [MeasurableSpace Ξ]
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ}
    (hMeas : Measurable (Function.uncurry gradStoch))
    (V₀ : Matrix (m ⊕ n) r ℝ) (T t : ℕ) :
    Measurable (fun ω ↦ nsgdmMomentum gradStoch V₀ T ω t) := by
  have heq : (fun ω ↦ nsgdmMomentum gradStoch V₀ T ω t) =
      fun ω ↦ (nsgdmStatePrefix gradStoch V₀ T (t + 1) (pastSamples (t + 1) ω)).2 := by
    ext ω; rw [← nsgdmState_snd_succ, nsgdmState_eq_prefix]
  rw [heq]
  exact measurable_snd.comp
    ((measurable_nsgdmStatePrefix hMeas V₀ T (t + 1)).comp (measurable_pastSamples (t + 1)))

/-- Product-space integrability from measurability, nonnegativity, fiberwise integrability, and a
uniform bound on fiberwise integrals. -/
theorem integrable_prod_of_bound_integral_nonneg {P Ξ : Type*} [MeasurableSpace P]
    [MeasurableSpace Ξ] {μ : Measure P} [IsProbabilityMeasure μ]
    {ν : Measure Ξ} [IsFiniteMeasure ν] {g : P → Ξ → ℝ}
    (hgm : Measurable (Function.uncurry g))
    (hgnn : ∀ p ξ, 0 ≤ g p ξ)
    (hgInt : ∀ p, Integrable (g p) ν)
    {B : ℝ}
    (hgB : ∀ p, ∫ ξ, g p ξ ∂ν ≤ B) :
    Integrable (Function.uncurry g) (μ.prod ν) := by
  rw [integrable_prod_iff hgm.aestronglyMeasurable]
  refine ⟨ae_of_all _ hgInt, ?_⟩
  have haesm : AEStronglyMeasurable (fun p ↦ ∫ ξ, ‖Function.uncurry g (p, ξ)‖ ∂ν) μ :=
    hgm.norm.aestronglyMeasurable.integral_prod_right'
  refine (integrable_const B).mono' haesm (ae_of_all _ fun p ↦ ?_)
  have heq : (fun ξ ↦ ‖Function.uncurry g (p, ξ)‖) = g p := by
    ext ξ; exact Real.norm_of_nonneg (hgnn p ξ)
  rw [heq, Real.norm_of_nonneg (integral_nonneg (hgnn p))]
  exact hgB p

end Helpers

/-! ### Lemma 4.2: Trajectory Radius, Local Smoothness, and Oracle Control -/

section LocalControl

variable {m n r Ξ : Type*} [Fintype m] [Fintype n] [Fintype r]

private lemma norm_normalized_step_le (γ : ℝ) (hγ : 0 ≤ γ) (M : Matrix (m ⊕ n) r ℝ) :
    ‖(γ / ‖M‖) • M‖ ≤ γ := by
  by_cases hM : M = 0
  · simp [hM, hγ]
  · have hMpos : 0 < ‖M‖ := norm_pos_iff.2 hM
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hγ hMpos.le), div_mul_cancel₀ γ hMpos.ne']

/-- Step bound `‖V_{t+1} - V_t‖_F ≤ γ` for Algorithm 2 (`alg:lora-nsgdm`). -/
theorem nsgdm_step_norm_le (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT : 1 ≤ T) (ω : ℕ → Ξ) (t : ℕ) :
    ‖nsgdmIterate gradStoch V₀ T ω (t + 1) - nsgdmIterate gradStoch V₀ T ω t‖ ≤
      nsgdmGamma T := by
  rw [nsgdmIterate_succ, sub_sub_cancel_left, norm_neg]
  exact norm_normalized_step_le (nsgdmGamma T) (nsgdmGamma_pos hT).le _

/-- Pointwise norm bound `‖V_t‖_F ≤ ‖V₀‖_F + t γ` for `t ≤ T`. -/
theorem nsgdm_norm_iterate_le_linear (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT : 1 ≤ T) (ω : ℕ → Ξ) (t : ℕ) :
    ‖nsgdmIterate gradStoch V₀ T ω t‖ ≤ ‖V₀‖ + (t : ℝ) * nsgdmGamma T := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := nsgdm_step_norm_le gradStoch V₀ hT ω t
    have htri : ‖nsgdmIterate gradStoch V₀ T ω (t + 1)‖ ≤
        ‖nsgdmIterate gradStoch V₀ T ω t‖ +
          ‖nsgdmIterate gradStoch V₀ T ω (t + 1) - nsgdmIterate gradStoch V₀ T ω t‖ := by
      simpa only [add_sub_cancel] using norm_add_le (nsgdmIterate gradStoch V₀ T ω t)
        (nsgdmIterate gradStoch V₀ T ω (t + 1) - nsgdmIterate gradStoch V₀ T ω t)
    push_cast; linarith

/-- Lemma 4.2 (`lem:nsgdm-local-control`), Part 1: every iterate `V_t` (`t ≤ T`) lies in
`ℬ_{R_T} = {V : ‖V‖_F ≤ R_T}`. -/
theorem nsgdm_norm_iterate_le (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT : 1 ≤ T) (ω : ℕ → Ξ) {t : ℕ} (ht : t ≤ T) :
    ‖nsgdmIterate gradStoch V₀ T ω t‖ ≤ nsgdmRadius ‖V₀‖ T := by
  have h1 := nsgdm_norm_iterate_le_linear gradStoch V₀ hT ω t
  have hγ := (nsgdmGamma_pos hT).le
  have htR : (t : ℝ) ≤ T := Nat.cast_le.2 ht
  rw [nsgdmRadius_def]; nlinarith

/-- Prefix version of `nsgdm_norm_iterate_le` for `p : Fin t → Ξ` (`t ≤ T`). -/
theorem nsgdm_norm_prefix_le (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT : 1 ≤ T) {t : ℕ} (ht : t ≤ T) (p : Fin t → Ξ) :
    ‖(nsgdmStatePrefix gradStoch V₀ T t p).1‖ ≤ nsgdmRadius ‖V₀‖ T := by
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · simp only [nsgdmStatePrefix]
    have hγ := (nsgdmGamma_pos hT).le
    rw [nsgdmRadius_def]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hγ]
  · let ω : ℕ → Ξ := fun k ↦ if hk : k < t then p ⟨k, hk⟩ else p ⟨0, ht0⟩
    have hp : pastSamples t ω = p := by ext ⟨k, hk⟩; simp [ω, hk]
    have hst : (nsgdmStatePrefix gradStoch V₀ T t p).1 = nsgdmIterate gradStoch V₀ T ω t := by
      rw [← hp, nsgdmIterate, nsgdmState_eq_prefix]
    rw [hst]; exact nsgdm_norm_iterate_le gradStoch V₀ hT ω ht

/-- Lemma 4.2 (`lem:nsgdm-local-control`), Part 1b: every line segment between consecutive
iterates `V_t` and `V_{t+1}` (`t < T`) stays in `ℬ_{R_T}`. -/
theorem nsgdm_segment_norm_le (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT : 1 ≤ T) (ω : ℕ → Ξ) {t : ℕ} (ht : t < T)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ‖(1 - lam) • nsgdmIterate gradStoch V₀ T ω t +
        lam • nsgdmIterate gradStoch V₀ T ω (t + 1)‖ ≤ nsgdmRadius ‖V₀‖ T := by
  have hVt := nsgdm_norm_iterate_le gradStoch V₀ hT ω (Nat.le_of_lt ht)
  have hVt1 := nsgdm_norm_iterate_le gradStoch V₀ hT ω (Nat.succ_le_of_lt ht)
  calc ‖(1 - lam) • nsgdmIterate gradStoch V₀ T ω t +
          lam • nsgdmIterate gradStoch V₀ T ω (t + 1)‖
      ≤ ‖(1 - lam) • nsgdmIterate gradStoch V₀ T ω t‖ +
          ‖lam • nsgdmIterate gradStoch V₀ T ω (t + 1)‖ := norm_add_le _ _
    _ = (1 - lam) * ‖nsgdmIterate gradStoch V₀ T ω t‖ +
          lam * ‖nsgdmIterate gradStoch V₀ T ω (t + 1)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hlam1),
          Real.norm_of_nonneg hlam0]
    _ ≤ (1 - lam) * nsgdmRadius ‖V₀‖ T + lam * nsgdmRadius ‖V₀‖ T := by gcongr
    _ = nsgdmRadius ‖V₀‖ T := by ring

/-- Lemma 4.2 (`lem:nsgdm-local-control`), Part 2 (`\eqref{eq:nsgdm-local-smoothness}`):
`∇ J` is `L_T`-Lipschitz on `ℬ_{R_T}`. -/
theorem nsgdm_local_smoothness {ρ : ℝ} {f : Matrix m n ℝ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} (hf : TauCeti.HasLipschitzGrad ρ f gradF)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) {U V : Matrix (m ⊕ n) r ℝ}
    (hU : ‖U‖ ≤ nsgdmRadius ‖V₀‖ T) (hV : ‖V‖ ≤ nsgdmRadius ‖V₀‖ T) :
    ‖loraGrad gradF V - loraGrad gradF U‖ ≤ nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T * ‖V - U‖ :=
  norm_loraGrad_sub_le_on_closedBall hf hU hV

/-- Lemma 4.2 (`lem:nsgdm-local-control`), Part 3 (`\eqref{eq:nsgdm-noise-scale}`):
unbiasedness and `σ^2 R_T^2` conditional variance bound for the factor gradient oracle at
`V_t` (`t < T`). -/
theorem nsgdm_oracle_control [MeasurableSpace Ξ] (μ₀ : Measure Ξ)
    {gradF : Matrix m n ℝ → Matrix m n ℝ}
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ} {σ : ℝ}
    (hInt : ∀ W, Integrable (gradStoch W) μ₀)
    (hUnb : ∀ W, ∫ ξ, gradStoch W ξ ∂μ₀ = gradF W)
    (hIntSq : ∀ W, Integrable (fun ξ ↦ ‖gradStoch W ξ - gradF W‖ ^ 2) μ₀)
    (hVar : ∀ W, ∫ ξ, ‖gradStoch W ξ - gradF W‖ ^ 2 ∂μ₀ ≤ σ ^ 2)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT : 1 ≤ T) {t : ℕ} (ht : t < T) (p : Fin t → Ξ) :
    let Vp := (nsgdmStatePrefix gradStoch V₀ T t p).1
    (∫ ξ, factorStochGrad gradStoch Vp ξ ∂μ₀ = loraGrad gradF Vp) ∧
      (∫ ξ, ‖factorStochGrad gradStoch Vp ξ - loraGrad gradF Vp‖ ^ 2 ∂μ₀ ≤
        σ ^ 2 * (nsgdmRadius ‖V₀‖ T) ^ 2) := by
  intro Vp
  have hunb_p := (integral_factorStochGrad_eq μ₀ Vp
    (hInt (loraProduct Vp)) (hUnb (loraProduct Vp))).2
  have hvar_p := (integral_norm_factorStochGrad_sub_sq_le μ₀ Vp
    (hInt (loraProduct Vp)) (hIntSq (loraProduct Vp)) (hVar (loraProduct Vp))).2
  have hVp_norm := nsgdm_norm_prefix_le gradStoch V₀ hT (Nat.le_of_lt ht) p
  have hR := nsgdmRadius_nonneg (norm_nonneg V₀) hT
  refine ⟨hunb_p, hvar_p.trans ?_⟩
  have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
  gcongr

end LocalControl

/-! ### Lemma 4.3: Momentum Tracking Bound -/

section Tracking

variable {m n r Ξ : Type*} [Fintype m] [Fintype n] [Fintype r]

private def nsgdmErrorUnrolled (gradF : Matrix m n ℝ → Matrix m n ℝ)
    (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) (t : ℕ) : Matrix (m ⊕ n) r ℝ :=
  let α := nsgdmAlpha T
  let q := 1 - α
  let G : ℕ → Matrix (m ⊕ n) r ℝ := fun s ↦ loraGrad gradF (nsgdmIterate gradStoch V₀ T ω s)
  let Z : ℕ → Matrix (m ⊕ n) r ℝ := fun s ↦
    factorStochGrad gradStoch (nsgdmIterate gradStoch V₀ T ω s) (ω s) - G s
  (-(q ^ (t + 1)) • G 0) +
    q • (∑ s ∈ Icc 1 t, (q ^ (t - s)) • (G (s - 1) - G s)) +
    α • (∑ s ∈ range (t + 1), (q ^ (t - s)) • Z s)

private lemma nsgdm_error_eq_unrolled (gradF : Matrix m n ℝ → Matrix m n ℝ)
    (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) (T : ℕ) (ω : ℕ → Ξ) (t : ℕ) :
    nsgdmMomentum gradStoch V₀ T ω t - loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t) =
      nsgdmErrorUnrolled gradF gradStoch V₀ T ω t := by
  let α := nsgdmAlpha T
  let q := 1 - α
  let G : ℕ → Matrix (m ⊕ n) r ℝ := fun s ↦ loraGrad gradF (nsgdmIterate gradStoch V₀ T ω s)
  let Z : ℕ → Matrix (m ⊕ n) r ℝ := fun s ↦
    factorStochGrad gradStoch (nsgdmIterate gradStoch V₀ T ω s) (ω s) - G s
  induction t with
  | zero =>
    have hIcc : (Icc 1 0 : Finset ℕ) = ∅ := by simp
    have hM0 : nsgdmMomentum gradStoch V₀ T ω 0 =
        α • factorStochGrad gradStoch V₀ (ω 0) := by
      simp [nsgdmMomentum, nsgdmState, α]
    dsimp only [nsgdmErrorUnrolled, G, Z, q]
    rw [hIcc, sum_empty, sum_range_one, tsub_self, pow_zero, pow_one, one_smul, smul_zero,
      add_zero, nsgdmIterate_zero, hM0, smul_sub, neg_sub, sub_smul, one_smul]
    abel
  | succ t ih =>
    have hrec :
        nsgdmMomentum gradStoch V₀ T ω (t + 1) - G (t + 1) =
          q • (nsgdmMomentum gradStoch V₀ T ω t - G t) +
            q • (G t - G (t + 1)) + α • Z (t + 1) := by
      have hM : nsgdmMomentum gradStoch V₀ T ω (t + 1) =
          q • nsgdmMomentum gradStoch V₀ T ω t + α • (Z (t + 1) + G (t + 1)) := by
        simp [nsgdmMomentum, q, α, Z, G]
      rw [hM, smul_sub, smul_sub, smul_add]
      have h1 : q • G (t + 1) + α • G (t + 1) = G (t + 1) := by
        dsimp only [q]; rw [sub_smul, one_smul]; abel
      have h2 : α • Z (t + 1) + α • G (t + 1) - G (t + 1) =
          α • Z (t + 1) - q • G (t + 1) := by
        calc α • Z (t + 1) + α • G (t + 1) - G (t + 1)
            = α • Z (t + 1) + α • G (t + 1) - (q • G (t + 1) + α • G (t + 1)) := by rw [h1]
          _ = α • Z (t + 1) - q • G (t + 1) := by abel
      rw [add_sub_assoc, h2]; abel
    rw [hrec, ih]; dsimp only [nsgdmErrorUnrolled]
    have hterm1 : q • (-(q ^ (t + 1)) • G 0) = -(q ^ (t + 1 + 1)) • G 0 := by
      rw [← mul_smul, mul_neg, ← pow_succ']
    have hterm2 :
        q • (q • ∑ s ∈ Icc 1 t, (q ^ (t - s)) • (G (s - 1) - G s)) + q • (G t - G (t + 1)) =
          q • ∑ s ∈ Icc 1 (t + 1), (q ^ (t + 1 - s)) • (G (s - 1) - G s) := by
      have hIcc : Icc 1 (t + 1) = insert (t + 1) (Icc 1 t) := by
        ext s; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp), tsub_self, pow_zero, one_smul, smul_add, add_comm]
      congr 1; simp_rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hst : s ≤ t := (mem_Icc.1 hs).2
      have hsub : t + 1 - s = (t - s) + 1 := by omega
      rw [hsub, pow_succ', mul_smul]
    have hterm3 :
        q • (α • ∑ s ∈ range (t + 1), (q ^ (t - s)) • Z s) + α • Z (t + 1) =
          α • ∑ s ∈ range (t + 1 + 1), (q ^ (t + 1 - s)) • Z s := by
      conv_rhs => rw [sum_range_succ]
      rw [tsub_self, pow_zero, one_smul, smul_add, smul_comm q α]
      congr 1; simp_rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hst : s ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hs)
      have hsub : t + 1 - s = (t - s) + 1 := by omega
      rw [hsub, pow_succ', mul_smul]
    rw [smul_add, smul_add, ← hterm1, ← hterm2, ← hterm3]; abel

private lemma nsgdm_drift_norm_le {ρ : ℝ} {f : Matrix m n ℝ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} (hf : TauCeti.HasLipschitzGrad ρ f gradF)
    (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT : 1 ≤ T) (ω : ℕ → Ξ) {t : ℕ} (ht : t < T) :
    let α := nsgdmAlpha T
    let q := 1 - α
    let G : ℕ → Matrix (m ⊕ n) r ℝ := fun s ↦ loraGrad gradF (nsgdmIterate gradStoch V₀ T ω s)
    ‖q • ∑ s ∈ Icc 1 t, (q ^ (t - s)) • (G (s - 1) - G s)‖ ≤
      nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T * nsgdmGamma T / α := by
  intro α q G
  have hα0 : 0 < α := nsgdmAlpha_pos hT
  have hq0 : 0 ≤ q := one_sub_nsgdmAlpha_nonneg hT
  have hq1 : q < 1 := one_sub_nsgdmAlpha_lt_one hT
  have hL0 : 0 ≤ nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T :=
    nsgdmLocalLip_nonneg hf.nonneg (norm_nonneg _) (norm_nonneg _) hT
  have hγ0 : 0 ≤ nsgdmGamma T := (nsgdmGamma_pos hT).le
  have hstep_grad : ∀ s ∈ Icc 1 t,
      ‖G (s - 1) - G s‖ ≤ nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T * nsgdmGamma T := by
    intro s hs
    rcases mem_Icc.1 hs with ⟨hs1, hst⟩
    have hs_eq : s = (s - 1) + 1 := (Nat.sub_add_cancel hs1).symm
    have hV1 := nsgdm_norm_iterate_le gradStoch V₀ hT ω (by omega : s - 1 ≤ T)
    have hV2 := nsgdm_norm_iterate_le gradStoch V₀ hT ω (by omega : s ≤ T)
    have hlip := nsgdm_local_smoothness hf V₀ T hV2 hV1
    have hstep := nsgdm_step_norm_le gradStoch V₀ hT ω (s - 1)
    rw [← hs_eq] at hstep
    have hstep' : ‖nsgdmIterate gradStoch V₀ T ω (s - 1) -
        nsgdmIterate gradStoch V₀ T ω s‖ ≤ nsgdmGamma T := by
      simpa [norm_sub_rev] using hstep
    exact hlip.trans (mul_le_mul_of_nonneg_left hstep' hL0)
  have hsum_le :
      ‖∑ s ∈ Icc 1 t, (q ^ (t - s)) • (G (s - 1) - G s)‖ ≤
        (nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T * nsgdmGamma T) * ∑ s ∈ Icc 1 t, q ^ (t - s) := by
    calc
      ‖∑ s ∈ Icc 1 t, (q ^ (t - s)) • (G (s - 1) - G s)‖
        ≤ ∑ s ∈ Icc 1 t, ‖(q ^ (t - s)) • (G (s - 1) - G s)‖ := norm_sum_le _ _
      _ = ∑ s ∈ Icc 1 t, q ^ (t - s) * ‖G (s - 1) - G s‖ := by
          refine sum_congr rfl fun s _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hq0 _)]
      _ ≤ ∑ s ∈ Icc 1 t,
            q ^ (t - s) * (nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T * nsgdmGamma T) :=
          sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left (hstep_grad s hs) (pow_nonneg hq0 _)
      _ = (nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T * nsgdmGamma T) * ∑ s ∈ Icc 1 t, q ^ (t - s) := by
          rw [← sum_mul, mul_comm]
  have hgeom : ∑ s ∈ Icc 1 t, q ^ (t - s) ≤ α⁻¹ := by
    have hinj : ∑ s ∈ Icc 1 t, q ^ (t - s) = ∑ k ∈ range t, q ^ k :=
      Finset.sum_bij (fun s _ ↦ t - s)
        (fun s hs ↦ mem_range.2 (by have := mem_Icc.1 hs; omega))
        (fun s₁ hs₁ s₂ hs₂ h ↦ by
          have := mem_Icc.1 hs₁; have := mem_Icc.1 hs₂; omega)
        (fun k hk ↦ ⟨t - k, mem_Icc.2 ⟨by have := mem_range.1 hk; omega, by omega⟩,
          by have := mem_range.1 hk; omega⟩)
        (fun _ _ ↦ rfl)
    have h1q : 1 - q = α := by dsimp only [q]; ring
    exact hinj.le.trans (by simpa [h1q] using geom_sum_le_inv_of_nonneg_lt_one hq0 hq1 t)
  have hbound :
      ‖∑ s ∈ Icc 1 t, (q ^ (t - s)) • (G (s - 1) - G s)‖ ≤
        (nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T * nsgdmGamma T) * α⁻¹ :=
    hsum_le.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
  calc
    ‖q • ∑ s ∈ Icc 1 t, (q ^ (t - s)) • (G (s - 1) - G s)‖
      = q * ‖∑ s ∈ Icc 1 t, (q ^ (t - s)) • (G (s - 1) - G s)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hq0]
    _ ≤ 1 * ((nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T * nsgdmGamma T) * α⁻¹) :=
        mul_le_mul hq1.le hbound (norm_nonneg _) zero_le_one
    _ = nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T * nsgdmGamma T / α := by rw [one_mul, div_eq_mul_inv]

private lemma nsgdm_tracking_step [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {ρ σ : ℝ} (hσ : 0 ≤ σ) {f : Matrix m n ℝ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} (hf : TauCeti.HasLipschitzGrad ρ f gradF)
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ}
    (hMeas : Measurable (Function.uncurry gradStoch))
    (hInt : ∀ W, Integrable (gradStoch W) μ₀)
    (hUnb : ∀ W, ∫ ξ, gradStoch W ξ ∂μ₀ = gradF W)
    (hIntSq : ∀ W, Integrable (fun ξ ↦ ‖gradStoch W ξ - gradF W‖ ^ 2) μ₀)
    (hVar : ∀ W, ∫ ξ, ‖gradStoch W ξ - gradF W‖ ^ 2 ∂μ₀ ≤ σ ^ 2)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT : 1 ≤ T) {t : ℕ} (htT : t < T) :
    ∫ ω,
        ‖nsgdmMomentum gradStoch V₀ T ω t -
          loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖
        ∂iidProductMeasure μ₀ ≤
      (1 - nsgdmAlpha T) ^ (t + 1) * ‖loraGrad gradF V₀‖ +
        nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T * nsgdmGamma T / nsgdmAlpha T +
        σ * nsgdmRadius ‖V₀‖ T * Real.sqrt (nsgdmAlpha T) := by
  set α := nsgdmAlpha T
  set q := 1 - α
  set RT := nsgdmRadius ‖V₀‖ T
  set LT := nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T
  have hα0 : 0 < α := nsgdmAlpha_pos hT
  have hq0 : 0 ≤ q := one_sub_nsgdmAlpha_nonneg hT
  have hq1 : q < 1 := one_sub_nsgdmAlpha_lt_one hT
  have hRT0 : 0 ≤ RT := nsgdmRadius_nonneg (norm_nonneg V₀) hT
  let Zpref : (s : ℕ) → (Fin s → Ξ) → Ξ → Matrix (m ⊕ n) r ℝ := fun s p ξ ↦
    let Vp := (nsgdmStatePrefix gradStoch V₀ T s p).1
    factorStochGrad gradStoch Vp ξ - loraGrad gradF Vp
  have hcont_grad : Continuous (loraGrad (r := r) gradF) := continuous_loraGrad hf
  have hZm : ∀ s, Measurable (Function.uncurry (Zpref s)) := by
    intro s
    have hp : Measurable (fun q' : (Fin s → Ξ) × Ξ ↦
        (nsgdmStatePrefix gradStoch V₀ T s q'.1).1) :=
      measurable_fst.comp ((measurable_nsgdmStatePrefix hMeas V₀ T s).comp measurable_fst)
    have hfsg : Measurable (fun q' : (Fin s → Ξ) × Ξ ↦
        factorStochGrad gradStoch (nsgdmStatePrefix gradStoch V₀ T s q'.1).1 q'.2) := by
      have heq : (fun q' : (Fin s → Ξ) × Ξ ↦
          factorStochGrad gradStoch (nsgdmStatePrefix gradStoch V₀ T s q'.1).1 q'.2) =
          Function.uncurry (factorStochGrad gradStoch) ∘
            (fun q' : (Fin s → Ξ) × Ξ ↦
              ((nsgdmStatePrefix gradStoch V₀ T s q'.1).1, q'.2)) := rfl
      rw [heq]
      exact (measurable_uncurry_factorStochGrad (r := r) hMeas).comp (hp.prodMk measurable_snd)
    exact hfsg.sub (hcont_grad.measurable.comp hp)
  have hZ2 : ∀ s < T, Integrable (fun r' : (Fin s → Ξ) × Ξ ↦ ‖Zpref s r'.1 r'.2‖ ^ 2)
      ((Measure.pi fun _ : Fin s ↦ μ₀).prod μ₀) := by
    intro s hs
    have hm2 : Measurable (Function.uncurry (fun p ξ ↦ ‖Zpref s p ξ‖ ^ 2)) := by
      have heq : Function.uncurry (fun p ξ ↦ ‖Zpref s p ξ‖ ^ 2) =
          fun q' : (Fin s → Ξ) × Ξ ↦ ‖Function.uncurry (Zpref s) q'‖ ^ 2 := rfl
      rw [heq]
      exact (continuous_norm.pow 2).measurable.comp (hZm s)
    refine integrable_prod_of_bound_integral_nonneg (g := fun p ξ ↦ ‖Zpref s p ξ‖ ^ 2)
      hm2
      (fun _ _ ↦ sq_nonneg _)
      (fun p ↦ (integral_norm_factorStochGrad_sub_sq_le μ₀ _ (hInt _) (hIntSq _) (hVar _)).1)
      (fun p ↦ (nsgdm_oracle_control μ₀ hInt hUnb hIntSq hVar V₀ hT hs p).2)
  have hZ0 : ∀ s p, ∫ ξ, Zpref s p ξ ∂μ₀ = 0 := by
    intro s p
    dsimp only [Zpref]
    have h1 := integral_factorStochGrad_eq μ₀ (nsgdmStatePrefix gradStoch V₀ T s p).1
      (hInt _) (hUnb _)
    rw [integral_sub h1.1 (integrable_const _), h1.2, integral_const]; simp
  let X1 : (ℕ → Ξ) → ℝ := fun _ ↦ q ^ (t + 1) * ‖loraGrad gradF V₀‖
  let X2 : (ℕ → Ξ) → ℝ := fun _ ↦ LT * nsgdmGamma T / α
  let S : (ℕ → Ξ) → Matrix (m ⊕ n) r ℝ := fun ω ↦
    ∑ s ∈ range (t + 1), (q ^ (t - s)) • Zpref s (pastSamples s ω) (ω s)
  let X3 : (ℕ → Ξ) → ℝ := fun ω ↦ α * ‖S ω‖
  have hSm : Measurable S := by
    refine Finset.measurable_sum (range (t + 1)) fun s _ ↦ ?_
    have heq : (fun ω ↦ (q ^ (t - s)) • Zpref s (pastSamples s ω) (ω s)) =
        fun ω ↦ (q ^ (t - s)) • Function.uncurry (Zpref s) (pastSamples s ω, ω s) := rfl
    rw [heq]
    exact ((hZm s).comp ((measurable_pastSamples s).prodMk (measurable_pi_apply s))).const_smul
      (q ^ (t - s))
  have hS2 : Integrable (fun ω ↦ ‖S ω‖ ^ 2) (iidProductMeasure μ₀) := by
    have hsq_le : ∀ ω, ‖S ω‖ ^ 2 ≤
        ((t + 1 : ℝ) *
          ∑ s ∈ range (t + 1), (q ^ (t - s)) ^ 2 * ‖Zpref s (pastSamples s ω) (ω s)‖ ^ 2) := by
      intro ω
      have htri :
          ‖S ω‖ ≤ ∑ s ∈ range (t + 1), q ^ (t - s) * ‖Zpref s (pastSamples s ω) (ω s)‖ := by
        calc
          ‖S ω‖ ≤ ∑ s ∈ range (t + 1), ‖(q ^ (t - s)) • Zpref s (pastSamples s ω) (ω s)‖ :=
            norm_sum_le _ _
          _ = ∑ s ∈ range (t + 1), q ^ (t - s) * ‖Zpref s (pastSamples s ω) (ω s)‖ := by
            refine sum_congr rfl fun s _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hq0 _)]
      have hcs := sum_mul_sq_le_sq_mul_sq (range (t + 1)) (fun _ ↦ (1 : ℝ))
        (fun s ↦ q ^ (t - s) * ‖Zpref s (pastSamples s ω) (ω s)‖)
      simp only [one_mul, one_pow, sum_const, card_range, Nat.cast_add, Nat.cast_one,
        nsmul_eq_mul, mul_one] at hcs
      have hsq1 : ‖S ω‖ ^ 2 ≤
          (∑ s ∈ range (t + 1), q ^ (t - s) * ‖Zpref s (pastSamples s ω) (ω s)‖) ^ 2 := by
        nlinarith [norm_nonneg (S ω), htri]
      have hsq2 :
          (∑ s ∈ range (t + 1), (q ^ (t - s) * ‖Zpref s (pastSamples s ω) (ω s)‖) ^ 2) =
          ∑ s ∈ range (t + 1), (q ^ (t - s)) ^ 2 * ‖Zpref s (pastSamples s ω) (ω s)‖ ^ 2 :=
        sum_congr rfl fun s _ ↦ by ring
      rw [hsq2] at hcs; exact hsq1.trans hcs
    have hIntSum : Integrable (fun ω ↦
        (t + 1 : ℝ) * ∑ s ∈ range (t + 1),
          (q ^ (t - s)) ^ 2 * ‖Zpref s (pastSamples s ω) (ω s)‖ ^ 2) (iidProductMeasure μ₀) := by
      refine Integrable.const_mul ?_ _
      refine integrable_finsetSum (range (t + 1)) fun s hs ↦ ?_
      have hsT : s < T := by have := mem_range.1 hs; omega
      exact (integrable_step_iidProduct μ₀ s
        (Φ := fun p ξ ↦ ‖Zpref s p ξ‖ ^ 2) (hZ2 s hsT)).const_mul _
    refine hIntSum.mono' ((continuous_norm.pow 2).measurable.comp hSm).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_le ω
  have hX1_int : Integrable X1 (iidProductMeasure μ₀) := integrable_const _
  have hX2_int : Integrable X2 (iidProductMeasure μ₀) := integrable_const _
  have hX3_int : Integrable X3 (iidProductMeasure μ₀) :=
    (integrable_norm_of_integrable_norm_sq μ₀ hSm.aestronglyMeasurable hS2).const_mul α
  have hdom : ∀ ω, ‖nsgdmMomentum gradStoch V₀ T ω t -
      loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖ ≤ X1 ω + X2 ω + X3 ω := by
    intro ω; rw [nsgdm_error_eq_unrolled]; dsimp only [nsgdmErrorUnrolled]
    have hZeq : (∑ s ∈ range (t + 1), (q ^ (t - s)) •
        (factorStochGrad gradStoch (nsgdmIterate gradStoch V₀ T ω s) (ω s) -
          loraGrad gradF (nsgdmIterate gradStoch V₀ T ω s))) = S ω :=
      sum_congr rfl fun s _ ↦ by simp [Zpref, nsgdmIterate, nsgdmState_eq_prefix]
    rw [hZeq]
    have htri1 :
        ‖-(q ^ (t + 1)) • loraGrad gradF (nsgdmIterate gradStoch V₀ T ω 0) +
            q • ∑ s ∈ Icc 1 t, (q ^ (t - s)) •
                (loraGrad gradF (nsgdmIterate gradStoch V₀ T ω (s - 1)) -
                  loraGrad gradF (nsgdmIterate gradStoch V₀ T ω s)) +
            α • S ω‖ ≤
          ‖-(q ^ (t + 1)) • loraGrad gradF (nsgdmIterate gradStoch V₀ T ω 0)‖ +
            ‖q • ∑ s ∈ Icc 1 t, (q ^ (t - s)) •
                (loraGrad gradF (nsgdmIterate gradStoch V₀ T ω (s - 1)) -
                  loraGrad gradF (nsgdmIterate gradStoch V₀ T ω s))‖ + ‖α • S ω‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have ht1 : ‖-(q ^ (t + 1)) • loraGrad gradF (nsgdmIterate gradStoch V₀ T ω 0)‖ = X1 ω := by
      rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (pow_nonneg hq0 _),
        nsgdmIterate_zero]
    have ht2 := nsgdm_drift_norm_le hf gradStoch V₀ hT ω htT
    have ht3 : ‖α • S ω‖ = X3 ω := by rw [norm_smul, Real.norm_of_nonneg hα0.le]
    linarith
  have hLhs_m : AEStronglyMeasurable
      (fun ω ↦ ‖nsgdmMomentum gradStoch V₀ T ω t -
        loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖) (iidProductMeasure μ₀) :=
    ((measurable_nsgdmMomentum hMeas V₀ T t).sub
      (hcont_grad.measurable.comp
        (measurable_nsgdmIterate hMeas V₀ T t))).norm.aestronglyMeasurable
  have hLhs_int : Integrable
      (fun ω ↦ ‖nsgdmMomentum gradStoch V₀ T ω t -
        loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖) (iidProductMeasure μ₀) := by
    refine ((hX1_int.add hX2_int).add hX3_int).mono' hLhs_m (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdom ω
  have hpyth :
      ∫ ω, ‖S ω‖ ^ 2 ∂iidProductMeasure μ₀ ≤
        (∑ s ∈ range (t + 1), (q ^ (t - s)) ^ 2) * (σ ^ 2 * RT ^ 2) := by
    let Zext : (s : ℕ) → (Fin s → Ξ) → Ξ → Matrix (m ⊕ n) r ℝ :=
      fun s p ξ ↦ if s < T then Zpref s p ξ else 0
    have hZext_m : ∀ s, AEStronglyMeasurable (Function.uncurry (Zext s))
        ((Measure.pi fun _ : Fin s ↦ μ₀).prod μ₀) := fun s ↦ by
      by_cases hs : s < T
      · simp only [Zext, hs, ↓reduceIte]; exact (hZm s).aestronglyMeasurable
      · simp only [Zext, hs, ↓reduceIte]; exact aestronglyMeasurable_const
    have hZext_2 : ∀ s, Integrable (fun r' : (Fin s → Ξ) × Ξ ↦ ‖Zext s r'.1 r'.2‖ ^ 2)
        ((Measure.pi fun _ : Fin s ↦ μ₀).prod μ₀) := fun s ↦ by
      by_cases hs : s < T
      · simp only [Zext, hs, ↓reduceIte]; exact hZ2 s hs
      · simp only [Zext, hs, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
        exact integrable_zero _ _ _
    have hZext_0 : ∀ s p, ∫ ξ, Zext s p ξ ∂μ₀ = 0 := fun s p ↦ by
      by_cases hs : s < T
      · simp only [Zext, hs, ↓reduceIte]; exact hZ0 s p
      · simp [Zext, hs]
    have hsmul_eq : ∀ (c : ℝ) (x : Matrix (m ⊕ n) r ℝ),
        (@InnerProductSpace.toNormedSpace ℝ (Matrix (m ⊕ n) r ℝ) _ _
          (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (m := m ⊕ n) (n := r)
            (E := ℝ))).toSMul.smul c x = c • x := fun c x ↦ by
      refine ext_inner_right ℝ fun y ↦ ?_
      have h1 := (@InnerProductSpace.smul_left ℝ (Matrix (m ⊕ n) r ℝ) _ _
        (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (m := m ⊕ n) (n := r) (E := ℝ))) x y c
      have h2 := Matrix.frobenius_inner_smul_left (E := ℝ) c x y
      rw [conj_trivial] at h1 h2
      exact h1.trans h2.symm
    have hns :
        (@InnerProductSpace.toNormedSpace ℝ (Matrix (m ⊕ n) r ℝ) _ _
          (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (m := m ⊕ n) (n := r) (E := ℝ))) =
          Matrix.frobeniusNormedSpace :=
      NormedSpace.ext (funext fun c ↦ funext fun x ↦ hsmul_eq c x)
    have hpyth_eq := integral_norm_sum_sq_eq_sum_integral_norm_sq
      (E := Matrix (m ⊕ n) r ℝ) μ₀ hZext_m hZext_2
      (fun s p ↦ (congrArg (fun N : NormedSpace ℝ (Matrix (m ⊕ n) r ℝ) ↦
        @MeasureTheory.integral Ξ (Matrix (m ⊕ n) r ℝ) _ N _ μ₀ (Zext s p)) hns).trans
        (hZext_0 s p))
      (fun s ↦ q ^ (t - s)) t
    have hpyth_eq' :
        ∫ ω, ‖∑ s ∈ range (t + 1), (q ^ (t - s)) • Zext s (pastSamples s ω) (ω s)‖ ^ 2
            ∂iidProductMeasure μ₀ =
          ∑ s ∈ range (t + 1), (q ^ (t - s)) ^ 2 *
            ∫ ω, ‖Zext s (pastSamples s ω) (ω s)‖ ^ 2 ∂iidProductMeasure μ₀ := by
      have hcongr := congrArg (fun N : NormedSpace ℝ (Matrix (m ⊕ n) r ℝ) ↦
        ∫ ω, ‖∑ s ∈ range (t + 1), (@HSMul.hSMul ℝ (Matrix (m ⊕ n) r ℝ) (Matrix (m ⊕ n) r ℝ)
          (@instHSMul ℝ _ N.toSMul) (q ^ (t - s)) (Zext s (pastSamples s ω) (ω s)))‖ ^ 2
          ∂iidProductMeasure μ₀) hns
      exact hcongr.symm.trans hpyth_eq
    have hSeq : ∀ ω, S ω =
        ∑ s ∈ range (t + 1), (q ^ (t - s)) • Zext s (pastSamples s ω) (ω s) := fun ω ↦ by
      refine sum_congr rfl fun s hs ↦ ?_
      have hsT : s < T := by have := mem_range.1 hs; omega
      simp [Zext, hsT]
    simp_rw [hSeq]; rw [hpyth_eq', sum_mul]
    refine sum_le_sum fun s hs ↦ ?_
    have hsT : s < T := by have := mem_range.1 hs; omega
    have hstep_int :
        ∫ ω, ‖Zext s (pastSamples s ω) (ω s)‖ ^ 2 ∂iidProductMeasure μ₀ ≤ σ ^ 2 * RT ^ 2 := by
      have heqZ : (fun ω ↦ ‖Zext s (pastSamples s ω) (ω s)‖ ^ 2) =
          fun ω ↦ ‖Zpref s (pastSamples s ω) (ω s)‖ ^ 2 := by ext ω; simp [Zext, hsT]
      rw [heqZ, integral_step_iidProduct μ₀ s (Φ := fun p ξ ↦ ‖Zpref s p ξ‖ ^ 2) (hZ2 s hsT)]
      have hfib : ∀ p, ∫ ξ, ‖Zpref s p ξ‖ ^ 2 ∂μ₀ ≤ σ ^ 2 * RT ^ 2 := fun p ↦
        (nsgdm_oracle_control μ₀ hInt hUnb hIntSq hVar V₀ hT hsT p).2
      calc
        ∫ p, (∫ ξ, ‖Zpref s p ξ‖ ^ 2 ∂μ₀) ∂Measure.pi (fun _ : Fin s ↦ μ₀)
          ≤ ∫ _ : Fin s → Ξ, σ ^ 2 * RT ^ 2 ∂Measure.pi (fun _ : Fin s ↦ μ₀) :=
            integral_mono (hZ2 s hsT).integral_prod_left (integrable_const _) hfib
        _ = σ ^ 2 * RT ^ 2 := by simp
    exact mul_le_mul_of_nonneg_left hstep_int (sq_nonneg _)
  have hgeom2 : ∑ s ∈ range (t + 1), (q ^ (t - s)) ^ 2 ≤ α⁻¹ := by
    have hrev :
        ∑ s ∈ range (t + 1), (q ^ (t - s)) ^ 2 = ∑ k ∈ range (t + 1), (q ^ 2) ^ k := by
      rw [← sum_range_reflect (fun k ↦ (q ^ 2) ^ k) (t + 1)]
      refine sum_congr rfl fun s hs ↦ ?_
      have hst : s ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hs)
      have hsub : t + 1 - 1 - s = t - s := by omega
      rw [hsub, ← pow_mul, ← pow_mul, mul_comm]
    have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
    have hq2_lt : q ^ 2 < 1 := by nlinarith
    have h1q2 : 1 - q ^ 2 = α * (2 - α) := by dsimp only [q]; ring
    have h2a : 1 ≤ 2 - α := by linarith
    have hinv_le : (1 - q ^ 2)⁻¹ ≤ α⁻¹ := by rw [h1q2]; exact inv_anti₀ hα0 (by nlinarith)
    rw [hrev]; exact (geom_sum_le_inv_of_nonneg_lt_one hq2_nn hq2_lt (t + 1)).trans hinv_le
  have hEX3 : ∫ ω, X3 ω ∂iidProductMeasure μ₀ ≤ σ * RT * Real.sqrt α := by
    dsimp only [X3]; rw [integral_const_mul]
    have hcs := integral_norm_le_sqrt_integral_norm_sq μ₀ hSm.aestronglyMeasurable hS2
    have hsq_rt :
        Real.sqrt (∫ ω, ‖S ω‖ ^ 2 ∂iidProductMeasure μ₀) ≤
          Real.sqrt (α⁻¹ * (σ ^ 2 * RT ^ 2)) :=
      Real.sqrt_le_sqrt (hpyth.trans (mul_le_mul_of_nonneg_right hgeom2 (by positivity)))
    have hsimp : α * Real.sqrt (α⁻¹ * (σ ^ 2 * RT ^ 2)) = σ * RT * Real.sqrt α := by
      rw [Real.sqrt_mul (inv_nonneg.2 hα0.le), Real.sqrt_mul (sq_nonneg σ),
        Real.sqrt_sq hσ, Real.sqrt_sq hRT0, Real.sqrt_inv]
      have hα_eq : α = Real.sqrt α * Real.sqrt α := (Real.mul_self_sqrt hα0.le).symm
      conv_lhs => rw [hα_eq]
      field_simp [(Real.sqrt_pos.2 hα0).ne']
      rw [Real.sqrt_sq (Real.sqrt_nonneg α)]
    calc
      α * ∫ ω, ‖S ω‖ ∂iidProductMeasure μ₀
        ≤ α * Real.sqrt (∫ ω, ‖S ω‖ ^ 2 ∂iidProductMeasure μ₀) :=
          mul_le_mul_of_nonneg_left hcs hα0.le
      _ ≤ α * Real.sqrt (α⁻¹ * (σ ^ 2 * RT ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq_rt hα0.le
      _ = σ * RT * Real.sqrt α := hsimp
  calc
    ∫ ω,
        ‖nsgdmMomentum gradStoch V₀ T ω t -
          loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖
        ∂iidProductMeasure μ₀
      ≤ ∫ ω, ((X1 ω + X2 ω) + X3 ω) ∂iidProductMeasure μ₀ :=
        integral_mono hLhs_int ((hX1_int.add hX2_int).add hX3_int) hdom
    _ = (∫ ω, (X1 ω + X2 ω) ∂iidProductMeasure μ₀) +
          (∫ ω, X3 ω ∂iidProductMeasure μ₀) :=
        integral_add (hX1_int.add hX2_int) hX3_int
    _ = (∫ ω, X1 ω ∂iidProductMeasure μ₀) + (∫ ω, X2 ω ∂iidProductMeasure μ₀) +
          (∫ ω, X3 ω ∂iidProductMeasure μ₀) := by rw [integral_add hX1_int hX2_int]
    _ ≤ q ^ (t + 1) * ‖loraGrad gradF V₀‖ + LT * nsgdmGamma T / α +
          σ * RT * Real.sqrt α := by
        simp only [X1, X2, integral_const, probReal_univ, one_smul]; linarith

/-- Lemma 4.3 (`lem:nsgdm-tracking`, `\eqref{eq:main-tracking}`): for every horizon `T ≥ 1`,
`T⁻¹ ∑_{t < T} 𝔼‖M_t - ∇ J(V_t)‖_F ≤ ‖∇ J(V₀)‖_F / (α T) + L_T γ / α + σ R_T √α`. -/
theorem nsgdm_tracking [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {ρ σ : ℝ} (hσ : 0 ≤ σ) {f : Matrix m n ℝ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} (hf : TauCeti.HasLipschitzGrad ρ f gradF)
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ}
    (hMeas : Measurable (Function.uncurry gradStoch))
    (hInt : ∀ W, Integrable (gradStoch W) μ₀)
    (hUnb : ∀ W, ∫ ξ, gradStoch W ξ ∂μ₀ = gradF W)
    (hIntSq : ∀ W, Integrable (fun ξ ↦ ‖gradStoch W ξ - gradF W‖ ^ 2) μ₀)
    (hVar : ∀ W, ∫ ξ, ‖gradStoch W ξ - gradF W‖ ^ 2 ∂μ₀ ≤ σ ^ 2)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT : 1 ≤ T) :
    (1 / (T : ℝ)) *
        ∑ t ∈ range T,
          ∫ ω,
            ‖nsgdmMomentum gradStoch V₀ T ω t -
              loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖
            ∂iidProductMeasure μ₀ ≤
      ‖loraGrad gradF V₀‖ / (nsgdmAlpha T * T) +
        nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T * nsgdmGamma T / nsgdmAlpha T +
        σ * nsgdmRadius ‖V₀‖ T * Real.sqrt (nsgdmAlpha T) := by
  set α := nsgdmAlpha T
  set q := 1 - α
  set RT := nsgdmRadius ‖V₀‖ T
  set LT := nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T
  have hα0 : 0 < α := nsgdmAlpha_pos hT
  have hq0 : 0 ≤ q := one_sub_nsgdmAlpha_nonneg hT
  have hq1 : q < 1 := one_sub_nsgdmAlpha_lt_one hT
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.succ_le_iff.1 hT)
  have hsum_init : ∑ t ∈ range T, q ^ (t + 1) ≤ α⁻¹ := by
    have hfactor : ∑ t ∈ range T, q ^ (t + 1) = q * ∑ t ∈ range T, q ^ t := by
      rw [mul_sum]; refine sum_congr rfl fun t _ ↦ ?_; rw [pow_succ']
    have h1q : 1 - q = α := by dsimp only [q]; ring
    rw [hfactor]
    calc
      q * ∑ t ∈ range T, q ^ t ≤ 1 * α⁻¹ :=
        mul_le_mul hq1.le
          (by simpa [h1q] using geom_sum_le_inv_of_nonneg_lt_one hq0 hq1 T)
          (sum_nonneg fun _ _ ↦ pow_nonneg hq0 _) zero_le_one
      _ = α⁻¹ := one_mul _
  calc
    (1 / (T : ℝ)) *
        ∑ t ∈ range T,
          ∫ ω,
            ‖nsgdmMomentum gradStoch V₀ T ω t -
              loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖
            ∂iidProductMeasure μ₀
      ≤ (1 / (T : ℝ)) *
          ∑ t ∈ range T,
            (q ^ (t + 1) * ‖loraGrad gradF V₀‖ + LT * nsgdmGamma T / α +
              σ * RT * Real.sqrt α) := by
        gcongr with t ht
        exact nsgdm_tracking_step μ₀ hσ hf hMeas hInt hUnb hIntSq hVar V₀ hT (mem_range.1 ht)
    _ = (1 / (T : ℝ)) *
          ((∑ t ∈ range T, q ^ (t + 1)) * ‖loraGrad gradF V₀‖ +
            (T : ℝ) * (LT * nsgdmGamma T / α + σ * RT * Real.sqrt α)) := by
        simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_mul]; ring
    _ ≤ (1 / (T : ℝ)) *
          (α⁻¹ * ‖loraGrad gradF V₀‖ +
            (T : ℝ) * (LT * nsgdmGamma T / α + σ * RT * Real.sqrt α)) := by
        gcongr
    _ = ‖loraGrad gradF V₀‖ / (α * T) + LT * nsgdmGamma T / α + σ * RT * Real.sqrt α := by
        field_simp [hTpos.ne', hα0.ne']
        ring

end Tracking

/-! ### Lemma 4.4: One-Step Descent -/

section Descent

variable {m n r Ξ : Type*} [Fintype m] [Fintype n] [Fintype r]

/-- Lemma 4.4 (`lem:nsgdm-descent`, `\eqref{eq:nsgdm-descent}`): for every `T ≥ 1` and `0 ≤ t < T`,
`J(V_{t+1}) ≤ J(V_t) - γ ‖∇ J(V_t)‖_F + 2 γ ‖M_t - ∇ J(V_t)‖_F + (1 / 2) L_T γ^2`. -/
theorem nsgdm_descent {ρ : ℝ} {f : Matrix m n ℝ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} (hf : TauCeti.HasLipschitzGrad ρ f gradF)
    (gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT : 1 ≤ T) (ω : ℕ → Ξ) {t : ℕ} (ht : t < T) :
    loraObj f (nsgdmIterate gradStoch V₀ T ω (t + 1)) ≤
      loraObj f (nsgdmIterate gradStoch V₀ T ω t) -
        nsgdmGamma T * ‖loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖ +
        2 * nsgdmGamma T *
          ‖nsgdmMomentum gradStoch V₀ T ω t -
            loraGrad gradF (nsgdmIterate gradStoch V₀ T ω t)‖ +
        nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T * nsgdmGamma T ^ 2 / 2 := by
  set γ := nsgdmGamma T
  set Vt := nsgdmIterate gradStoch V₀ T ω t
  set Vt1 := nsgdmIterate gradStoch V₀ T ω (t + 1)
  set Gt := loraGrad gradF Vt
  set Mt := nsgdmMomentum gradStoch V₀ T ω t
  set Et := Mt - Gt
  have hγ0 : 0 < γ := nsgdmGamma_pos hT
  have hVt := nsgdm_norm_iterate_le gradStoch V₀ hT ω (Nat.le_of_lt ht)
  have hVt1 := nsgdm_norm_iterate_le gradStoch V₀ hT ω (Nat.succ_le_of_lt ht)
  have hquad := loraObj_le_add_inner_add_div_norm_sq_on_closedBall hf hVt hVt1
  rw [← nsgdmLocalLip_def] at hquad
  have hstep_norm := nsgdm_step_norm_le gradStoch V₀ hT ω t
  have hL0 : 0 ≤ nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T :=
    nsgdmLocalLip_nonneg hf.nonneg (norm_nonneg _) (norm_nonneg _) hT
  have hquad_term :
      nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T / 2 * ‖Vt1 - Vt‖ ^ 2 ≤
        nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T * γ ^ 2 / 2 := by
    calc
      nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T / 2 * ‖Vt1 - Vt‖ ^ 2
        ≤ nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T / 2 * γ ^ 2 := by gcongr
      _ = nsgdmLocalLip ρ ‖gradF 0‖ ‖V₀‖ T * γ ^ 2 / 2 := by ring
  have hlin : ⟪Gt, Vt1 - Vt⟫_ℝ ≤ -γ * ‖Gt‖ + 2 * γ * ‖Et‖ := by
    by_cases hM : Mt = 0
    · have hVt1_eq : Vt1 = Vt := by simp [Vt1, Vt, nsgdmIterate_succ, Mt, hM]
      have hEt_eq : ‖Et‖ = ‖Gt‖ := by simp [Et, hM]
      rw [hVt1_eq, sub_self, inner_zero_right, hEt_eq]; nlinarith [norm_nonneg Gt]
    · have hMpos : 0 < ‖Mt‖ := norm_pos_iff.2 hM
      have hdiff : Vt1 - Vt = (-(γ / ‖Mt‖)) • Mt := by
        simp [Vt1, Vt, nsgdmIterate_succ, Mt, γ, neg_smul]
      have hinner1 : ⟪Gt, Vt1 - Vt⟫_ℝ = -(γ / ‖Mt‖) * ⟪Gt, Mt⟫_ℝ := by
        rw [hdiff, real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial,
          real_inner_comm]
      have hGt_eq : Gt = Mt - Et := by dsimp only [Et]; abel
      have hinner2 : ⟪Gt, Mt⟫_ℝ = ‖Mt‖ ^ 2 - ⟪Et, Mt⟫_ℝ := by
        rw [hGt_eq, inner_sub_left, real_inner_self_eq_norm_sq]
      have hcs : ⟪Et, Mt⟫_ℝ ≤ ‖Et‖ * ‖Mt‖ := real_inner_le_norm Et Mt
      have htri : ‖Gt‖ ≤ ‖Mt‖ + ‖Et‖ := by rw [hGt_eq]; exact norm_sub_le Mt Et
      have halign : ‖Gt‖ - 2 * ‖Et‖ ≤ ⟪Gt, Mt⟫_ℝ / ‖Mt‖ := by
        rw [le_div_iff₀ hMpos]
        have h1 : (‖Gt‖ - 2 * ‖Et‖) * ‖Mt‖ ≤ (‖Mt‖ - ‖Et‖) * ‖Mt‖ :=
          mul_le_mul_of_nonneg_right (by linarith) hMpos.le
        have h2 : (‖Mt‖ - ‖Et‖) * ‖Mt‖ = ‖Mt‖ ^ 2 - ‖Et‖ * ‖Mt‖ := by ring
        linarith
      calc
        ⟪Gt, Vt1 - Vt⟫_ℝ = -γ * (⟪Gt, Mt⟫_ℝ / ‖Mt‖) := by rw [hinner1]; ring
        _ ≤ -γ * (‖Gt‖ - 2 * ‖Et‖) := by nlinarith
        _ = -γ * ‖Gt‖ + 2 * γ * ‖Et‖ := by ring
  linarith

end Descent

end Papers.arxiv_2607_21975

end
