module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdurakhmon Sadiev, Peter Richtárik, Ilyas
   Fatkhullin, "Second-order Optimization under Heavy-Tailed Noise: Hessian Clipping and Sample
   Complexity Limits", arXiv:2510.10690, https://arxiv.org/abs/2510.10690. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.HighOrder.CarmonZeroChain
public import PaperLib.Optimization.HighOrder.ZeroChain
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2510_10690.Defs
public import Papers.arxiv_2510_10690.LowerBoundsSetup

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.HasLawExists

/-!
# Lower Complexity Bounds for High-Order Optimization under `p`-BCM (`arXiv:2510.10690`)

Formalization of Section 3 (`\label{sec:lower_bounds}`, `main.tex:397-463`) and Appendix D
(`\label{app:missing_proofs_lower_bounds}`, `main.tex:1178-1225`) of:

* Abdurakhmon Sadiev, Peter Richtárik, and Ilyas Fatkhullin,
  *Second-order Optimization under Heavy-Tailed Noise: Hessian Clipping and Sample Complexity
  Limits*, `arXiv:2510.10690`.

The foundational zero-chain embedding (`lem:lower_bound_1`), Carmon zero-chain properties
(`lem:lower_bound_2`), and Bernoulli stochastic zero-chain oracle (`lem:lower_bound_3`) reside
in `Papers.arxiv_2510_10690.LowerBoundsSetup`. This module builds the rescaled objective and
oracle construction and proves the main lower complexity bound (`thm:lower_bounds`) and its
second-order specialization (`eq:lower_bound_second_order`).

## Main declarations

- **Rescaled zero-chain construction (`main.tex:1180-1217`)**:
  `rescaledCarmon`, `contDiff_rescaledCarmon`, `iteratedFDeriv_rescaledCarmon`,
  `gradient_rescaledCarmon`, `hasLipschitzIteratedFDeriv_rescaledCarmon`,
  `rescaledCarmon_subopt_le`, `rescaledNoisyOracle`, `rescaledNoisyOracle_inOracleClass`,
  `hasZeroRespectingIterates_smul_of_rescaledNoisyOracle`.
- **Main lower complexity bounds (`thm:lower_bounds`, `eq:lower_bound_second_order`,
  `main.tex:447-462, 1180-1225`)**:
  `lowerBoundRawScale`, `lowerBoundBeta`, `lowerBoundScaleFactor`, `lowerBoundScaleUpperFactor`,
  `lowerBoundConst`, `lowerBoundDimLowerConst`, `lowerBoundDimUpperConst`, `lowerBoundNu`,
  `lowerBoundProb`, `lowerBoundDim`, `lower_bound_complexity`, `lowerBoundRawScale_two`,
  `lowerBoundBeta_two`, `lower_bound_second_order`, `lower_bound_witness`.

## Source correspondence

- Rescaled function `h^★(x) = ν h(β x)` and oracle (`main.tex:1180-1196`):
  `rescaledCarmon`, `rescaledNoisyOracle`, `rescaledNoisyOracle_inOracleClass`,
  `hasZeroRespectingIterates_smul_of_rescaledNoisyOracle`.
- Theorem `\label{thm:lower_bounds}` (`main.tex:447-454, 1180-1225`):
  `lowerBoundRawScale`, `lowerBoundConst`, `lowerBoundDimLowerConst`, `lowerBoundDimUpperConst`,
  `lowerBoundDim`, `lower_bound_complexity`.
- Second-order specialization `\label{eq:lower_bound_second_order}` (`main.tex:457-462`):
  `lower_bound_second_order`.

## Formalization Notes

- In `main.tex:432`, the oracle class specification writes `p \in [1, 2)` by typographical slip;
  `thm:lower_bounds` (`main.tex:451, 1208`) divides by `p - 1` and the rest of the paper
  (`main.tex:291, 309, 317, 381, 388, 933`) uses `p \in (1, 2]`, so `lower_bound_complexity`
  and `lower_bound_second_order` take `1 < p ∧ p ≤ 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_10690

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### Rescaled Carmon Objective and Oracle Conjugation -/

section RescaledConstruction

/-- Rescaled Carmon objective `h^★(x) = ν * h_T(β • x)` (`main.tex:1180`). -/
def rescaledCarmon (T : ℕ) (ν β : ℝ) (x : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ν * Optimization.carmonZeroChain T (β • x)

theorem rescaledCarmon_def (T : ℕ) (ν β : ℝ) (x : EuclideanSpace ℝ (Fin T)) :
    rescaledCarmon T ν β x = ν * Optimization.carmonZeroChain T (β • x) := by
  unfold rescaledCarmon; rfl

/-- `rescaledCarmon T ν β` is globally `C^∞`. -/
theorem contDiff_rescaledCarmon (T : ℕ) (ν β : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rescaledCarmon T ν β) := by
  let S : EuclideanSpace ℝ (Fin T) →L[ℝ] EuclideanSpace ℝ (Fin T) :=
    β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin T))
  have hcomp : rescaledCarmon T ν β = fun x ↦ ν * Optimization.carmonZeroChain T (S x) := by
    ext x; simp [rescaledCarmon_def, S]
  rw [hcomp]
  exact (contDiff_const (c := ν)).mul
    (((Optimization.contDiff_carmonZeroChain T).comp S.contDiff).of_le
      (WithTop.coe_le_coe.mpr le_top))

/-- Exact `m`-th iterated Fréchet derivative of `rescaledCarmon T ν β`. -/
theorem iteratedFDeriv_rescaledCarmon (T m : ℕ) (ν β : ℝ) (x : EuclideanSpace ℝ (Fin T)) :
    iteratedFDeriv ℝ m (rescaledCarmon T ν β) x =
      (ν * β ^ m) • iteratedFDeriv ℝ m (Optimization.carmonZeroChain T) (β • x) := by
  let S : EuclideanSpace ℝ (Fin T) →L[ℝ] EuclideanSpace ℝ (Fin T) :=
    β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin T))
  have hcomp : rescaledCarmon T ν β = fun y ↦ ν • (Optimization.carmonZeroChain T ∘ S) y := by
    ext y; simp [rescaledCarmon_def, S, smul_eq_mul]
  have hcd : ContDiff ℝ (m : WithTop ℕ∞) (Optimization.carmonZeroChain T ∘ S) :=
    ((Optimization.contDiff_carmonZeroChain T).comp S.contDiff).of_le
      (WithTop.coe_le_coe.mpr le_top)
  rw [hcomp, iteratedFDeriv_const_smul_apply' hcd.contDiffAt,
    S.iteratedFDeriv_comp_right (Optimization.contDiff_carmonZeroChain T) x (by simp)]
  ext v
  simp only [smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply, S,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [(iteratedFDeriv ℝ m (Optimization.carmonZeroChain T) (β • x)).map_smul_univ
    (fun _ ↦ β) v, smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- Exact gradient of `rescaledCarmon T ν β`. -/
theorem gradient_rescaledCarmon (T : ℕ) (ν β : ℝ) (x : EuclideanSpace ℝ (Fin T)) :
    gradient (rescaledCarmon T ν β) x =
      (ν * β) • gradient (Optimization.carmonZeroChain T) (β • x) := by
  have hd_h : HasFDerivAt (Optimization.carmonZeroChain T)
      (innerSL ℝ (gradient (Optimization.carmonZeroChain T) (β • x))) (β • x) :=
    ((Optimization.contDiff_carmonZeroChain T).differentiable (by simp)
      (β • x)).hasGradientAt.hasFDerivAt
  have hd_s : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin T) ↦ β • y)
      (β • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin T))) x :=
    (hasFDerivAt_id x).const_smul β
  have hd : HasFDerivAt (rescaledCarmon T ν β)
      (innerSL ℝ ((ν * β) • gradient (Optimization.carmonZeroChain T) (β • x))) x := by
    have hcomp := (hd_h.comp x hd_s).const_mul ν
    convert hcomp using 1
    · ext y; simp [rescaledCarmon_def]
    · ext v
      change ⟪(ν * β) • gradient (Optimization.carmonZeroChain T) (β • x), v⟫ =
        ν * ⟪gradient (Optimization.carmonZeroChain T) (β • x), β • v⟫
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
  rw [gradient, hd.fderiv]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin T))).symm_apply_apply _

/-- `m`-th order Lipschitz smoothness of `rescaledCarmon T ν β` for `1 ≤ m`, `0 ≤ ν`, `0 ≤ β`. -/
theorem hasLipschitzIteratedFDeriv_rescaledCarmon {T m : ℕ} (hm : 1 ≤ m) {ν β : ℝ}
    (hν : 0 ≤ ν) (hβ : 0 ≤ β) :
    Optimization.HasLipschitzIteratedFDeriv (rescaledCarmon T ν β) m
      (ν * β ^ (m + 1) * Optimization.carmonLipschitz m) := by
  have hL := Optimization.hasLipschitzIteratedFDeriv_carmonZeroChain (T := T) hm
  refine ⟨mul_nonneg (mul_nonneg hν (pow_nonneg hβ _)) (Optimization.carmonLipschitz_nonneg m),
    fun x y ↦ ?_⟩
  rw [iteratedFDeriv_rescaledCarmon, iteratedFDeriv_rescaledCarmon, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hν (pow_nonneg hβ m))]
  calc ν * β ^ m * ‖iteratedFDeriv ℝ m (Optimization.carmonZeroChain T) (β • x) -
          iteratedFDeriv ℝ m (Optimization.carmonZeroChain T) (β • y)‖
      ≤ ν * β ^ m * (Optimization.carmonLipschitz m * ‖β • x - β • y‖) :=
        mul_le_mul_of_nonneg_left (hL.norm_sub_le (β • x) (β • y))
          (mul_nonneg hν (pow_nonneg hβ m))
    _ = ν * β ^ (m + 1) * Optimization.carmonLipschitz m * ‖x - y‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hβ, pow_succ]
        ring

/-- Suboptimality and lower boundedness of `rescaledCarmon T ν β` (`0 ≤ ν`). -/
theorem rescaledCarmon_subopt_le (T : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (β : ℝ) :
    let F_star := ν * ⨅ y : EuclideanSpace ℝ (Fin T), Optimization.carmonZeroChain T y
    IsLowerBoundedBy (rescaledCarmon T ν β) F_star ∧
      rescaledCarmon T ν β 0 - F_star ≤ ν * (12 * (T : ℝ)) := by
  intro F_star
  refine ⟨fun x ↦ ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (ciInf_le (Optimization.carmonZeroChain_bddBelow T) (β • x)) hν
  · rw [rescaledCarmon_def, smul_zero, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (carmon_func_subopt_le T) hν

/-- Rescaled stochastic zero-chain oracle `O^★(x, ξ)` (`main.tex:1187`). -/
def rescaledNoisyOracle (T q : ℕ) (ν β ρ : ℝ) : StochasticHighOrderOracle T q Bool where
  val x b := ν * (noisyZeroChainOracle T q ρ).val (β • x) b
  deriv r x b := (ν * β ^ (r.val + 1)) • (noisyZeroChainOracle T q ρ).deriv r (β • x) b

@[simp, grind =]
theorem rescaledNoisyOracle_val (T q : ℕ) (ν β ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin T)) (b : Bool) :
    (rescaledNoisyOracle T q ν β ρ).val x b = rescaledCarmon T ν β x := by
  unfold rescaledNoisyOracle
  dsimp only
  rw [rescaledCarmon_def, noisyZeroChainOracle_val]

@[simp, grind =]
theorem rescaledNoisyOracle_deriv (T q : ℕ) (ν β ρ : ℝ) (r : Fin q)
    (x : EuclideanSpace ℝ (Fin T)) (b : Bool) :
    (rescaledNoisyOracle T q ν β ρ).deriv r x b =
      (ν * β ^ (r.val + 1)) • (noisyZeroChainOracle T q ρ).deriv r (β • x) b := by
  unfold rescaledNoisyOracle; rfl

/-- Membership of `rescaledNoisyOracle` in `InOracleClass` whenever the scaled `p`-th central
moments lie below `(σ_seq r) ^ p`. -/
theorem rescaledNoisyOracle_inOracleClass {T q : ℕ} {ν β ρ p : ℝ} (hν : 0 ≤ ν) (hβ : 0 ≤ β)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hp₁ : 1 < p) (hp₂ : p ≤ 2) {σ_seq : Fin q → ℝ}
    (hσ : ∀ r : Fin q,
      (ν * β ^ (r.val + 1)) ^ p * (2 * (Optimization.carmonLipschitz r.val) ^ p / ρ ^ (p - 1)) ≤
        (σ_seq r) ^ p) :
    InOracleClass (bernoulliProbMeasure ρ hρ₀.le hρ₁) (rescaledCarmon T ν β) p σ_seq
      (rescaledNoisyOracle T q ν β ρ) := by
  have : IsProbabilityMeasure (bernoulliProbMeasure ρ hρ₀.le hρ₁) :=
    isProbabilityMeasure_bernoulliProbMeasure hρ₀.le hρ₁
  have hunb := noisyZeroChainOracle_unbiased T q hρ₀ hρ₁
  refine ⟨hp₁, hp₂, inferInstance, fun x ↦ ?_, fun r x ↦ ?_⟩
  · have hval : (rescaledNoisyOracle T q ν β ρ).val x = fun _ : Bool ↦ rescaledCarmon T ν β x :=
      funext fun b ↦ rescaledNoisyOracle_val T q ν β ρ x b
    rw [hval]
    exact ⟨integrable_const _, by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]⟩
  have hD := iteratedFDeriv_rescaledCarmon T (r.val + 1) ν β x
  have hmom := noisyZeroChainOracle_moment_bound T q hρ₀ hρ₁ hp₁.le r (β • x)
  have hint_deriv : Integrable ((rescaledNoisyOracle T q ν β ρ).deriv r x)
      (bernoulliProbMeasure ρ hρ₀.le hρ₁) := by
    rw [bernoulliProbMeasure_def]
    exact ProbabilityTheory.integrable_bernoulliMeasure true false ⟨ρ, hρ₀.le, hρ₁⟩ _
  have hint_mom : Integrable (fun b ↦ ‖(rescaledNoisyOracle T q ν β ρ).deriv r x b -
      iteratedFDeriv ℝ (r.val + 1) (rescaledCarmon T ν β) x‖ ^ p)
      (bernoulliProbMeasure ρ hρ₀.le hρ₁) := by
    rw [bernoulliProbMeasure_def]
    exact ProbabilityTheory.integrable_bernoulliMeasure true false ⟨ρ, hρ₀.le, hρ₁⟩ _
  refine ⟨hint_deriv, ?_, hint_mom, ?_⟩
  · have heq : (rescaledNoisyOracle T q ν β ρ).deriv r x =
        fun b ↦ (ν * β ^ (r.val + 1)) • (noisyZeroChainOracle T q ρ).deriv r (β • x) b := by
      funext b; rw [rescaledNoisyOracle_deriv]
    rw [heq, integral_smul, (hunb.2 r (β • x)).2, hD]
  · have hscale : ∀ b : Bool,
        ‖(rescaledNoisyOracle T q ν β ρ).deriv r x b -
            iteratedFDeriv ℝ (r.val + 1) (rescaledCarmon T ν β) x‖ ^ p =
          (ν * β ^ (r.val + 1)) ^ p *
            ‖(noisyZeroChainOracle T q ρ).deriv r (β • x) b -
              iteratedFDeriv ℝ (r.val + 1) (Optimization.carmonZeroChain T) (β • x)‖ ^ p := by
      intro b
      rw [rescaledNoisyOracle_deriv, hD, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hν (pow_nonneg hβ _)),
        Real.mul_rpow (mul_nonneg hν (pow_nonneg hβ _)) (norm_nonneg _)]
    simp_rw [hscale]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hmom.2
      (Real.rpow_nonneg (mul_nonneg hν (pow_nonneg hβ _)) p)).trans (hσ r)

/-- Conjugation lemma (`y_t = β • x_t`): any zero-respecting iterate sequence for
`rescaledNoisyOracle` conjugates directly to a zero-respecting sequence for `noisyZeroChainOracle`
at the exact threshold `1 / 4`. -/
theorem hasZeroRespectingIterates_smul_of_rescaledNoisyOracle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T q : ℕ} {ν β ρ : ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin T)}
    {ξ : ℕ → Ω → Bool} (hx : HasZeroRespectingIterates P (rescaledNoisyOracle T q ν β ρ) x ξ) :
    HasZeroRespectingIterates P (noisyZeroChainOracle T q ρ) (fun t ω ↦ β • x t ω) ξ := by
  filter_upwards [hx] with ω hω t i hi
  have hxi : x t ω i ≠ 0 := fun h0 ↦ hi (by simp [h0])
  obtain ⟨j, hj, r, m, s, hms, hmne⟩ := hω t i hxi
  have hmne' : (noisyZeroChainOracle T q ρ).deriv r (β • x j ω) (ξ j ω) m ≠ 0 := by
    intro h0
    apply hmne
    rw [rescaledNoisyOracle_deriv, smul_apply, h0, smul_zero]
  exact ⟨j, hj, r, m, s, hms, hmne'⟩

end RescaledConstruction

/-! ### Main Lower Complexity Bounds (`thm:lower_bounds`, `eq:lower_bound_second_order`) -/

section MainLowerBounds

/-- Nonemptiness of `Finset.univ : Finset (Fin m)` when `0 < m`. -/
theorem finUnivNonempty {m : ℕ} (hm : 0 < m) : (Finset.univ : Finset (Fin m)).Nonempty :=
  ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- Unscaled target minimum `min { min_{r ∈ {2..q}} (σ_r / σ_1)^{1/(r-1)}, min_{r' ∈ [q]}
(L_{r'} / ε)^{1/r'} }` appearing in `thm:lower_bounds` (`main.tex:451`). -/
def lowerBoundRawScale (q : ℕ) (ε : ℝ) (L_seq σ_seq : Fin q → ℝ) : ℝ :=
  if hq : q = 0 then 0
  else if hq2 : 2 ≤ q then
    min
      ((Finset.univ : Finset (Fin (q - 1))).inf' (finUnivNonempty (Nat.sub_pos_of_lt hq2))
        (fun r : Fin (q - 1) ↦
          (σ_seq ⟨r.val + 1, by omega⟩ / σ_seq ⟨0, Nat.pos_of_ne_zero hq⟩) ^
            (1 / ((r.val + 1 : ℕ) : ℝ))))
      ((Finset.univ : Finset (Fin q)).inf' (finUnivNonempty (Nat.pos_of_ne_zero hq))
        (fun r' : Fin q ↦ (L_seq r' / ε) ^ (1 / ((r'.val + 1 : ℕ) : ℝ))))
  else
    (Finset.univ : Finset (Fin q)).inf' (finUnivNonempty (Nat.pos_of_ne_zero hq))
      (fun r' : Fin q ↦ (L_seq r' / ε) ^ (1 / ((r'.val + 1 : ℕ) : ℝ)))

theorem lowerBoundRawScale_def (q : ℕ) (ε : ℝ) (L_seq σ_seq : Fin q → ℝ) :
    lowerBoundRawScale q ε L_seq σ_seq =
      if hq : q = 0 then 0
      else if hq2 : 2 ≤ q then
        min
          ((Finset.univ : Finset (Fin (q - 1))).inf' (finUnivNonempty (Nat.sub_pos_of_lt hq2))
            (fun r : Fin (q - 1) ↦
              (σ_seq ⟨r.val + 1, by omega⟩ / σ_seq ⟨0, Nat.pos_of_ne_zero hq⟩) ^
                (1 / ((r.val + 1 : ℕ) : ℝ))))
          ((Finset.univ : Finset (Fin q)).inf' (finUnivNonempty (Nat.pos_of_ne_zero hq))
            (fun r' : Fin q ↦ (L_seq r' / ε) ^ (1 / ((r'.val + 1 : ℕ) : ℝ))))
      else
        (Finset.univ : Finset (Fin q)).inf' (finUnivNonempty (Nat.pos_of_ne_zero hq))
          (fun r' : Fin q ↦ (L_seq r' / ε) ^ (1 / ((r'.val + 1 : ℕ) : ℝ))) := by
  unfold lowerBoundRawScale; rfl

/-- Scale parameter `β` (`main.tex:1216`) balancing the `q`-th order noise and smoothness
constraints. -/
def lowerBoundBeta (q : ℕ) (ε : ℝ) (L_seq σ_seq : Fin q → ℝ) : ℝ :=
  if hq : q = 0 then 0
  else if hq2 : 2 ≤ q then
    min
      ((Finset.univ : Finset (Fin (q - 1))).inf' (finUnivNonempty (Nat.sub_pos_of_lt hq2))
        (fun r : Fin (q - 1) ↦
          (23 * σ_seq ⟨r.val + 1, by omega⟩ /
            (Optimization.carmonLipschitz (r.val + 1) * σ_seq ⟨0, Nat.pos_of_ne_zero hq⟩)) ^
            (1 / ((r.val + 1 : ℕ) : ℝ))))
      ((Finset.univ : Finset (Fin q)).inf' (finUnivNonempty (Nat.pos_of_ne_zero hq))
        (fun r' : Fin q ↦
          (L_seq r' / (2 * ε * Optimization.carmonLipschitz (r'.val + 1))) ^
            (1 / ((r'.val + 1 : ℕ) : ℝ))))
  else
    (Finset.univ : Finset (Fin q)).inf' (finUnivNonempty (Nat.pos_of_ne_zero hq))
      (fun r' : Fin q ↦
        (L_seq r' / (2 * ε * Optimization.carmonLipschitz (r'.val + 1))) ^
          (1 / ((r'.val + 1 : ℕ) : ℝ)))

theorem lowerBoundBeta_def (q : ℕ) (ε : ℝ) (L_seq σ_seq : Fin q → ℝ) :
    lowerBoundBeta q ε L_seq σ_seq =
      if hq : q = 0 then 0
      else if hq2 : 2 ≤ q then
        min
          ((Finset.univ : Finset (Fin (q - 1))).inf' (finUnivNonempty (Nat.sub_pos_of_lt hq2))
            (fun r : Fin (q - 1) ↦
              (23 * σ_seq ⟨r.val + 1, by omega⟩ /
                (Optimization.carmonLipschitz (r.val + 1) * σ_seq ⟨0, Nat.pos_of_ne_zero hq⟩)) ^
                (1 / ((r.val + 1 : ℕ) : ℝ))))
          ((Finset.univ : Finset (Fin q)).inf' (finUnivNonempty (Nat.pos_of_ne_zero hq))
            (fun r' : Fin q ↦
              (L_seq r' / (2 * ε * Optimization.carmonLipschitz (r'.val + 1))) ^
                (1 / ((r'.val + 1 : ℕ) : ℝ))))
      else
        (Finset.univ : Finset (Fin q)).inf' (finUnivNonempty (Nat.pos_of_ne_zero hq))
          (fun r' : Fin q ↦
            (L_seq r' / (2 * ε * Optimization.carmonLipschitz (r'.val + 1))) ^
              (1 / ((r'.val + 1 : ℕ) : ℝ))) := by
  unfold lowerBoundBeta; rfl

/-- Scale-factor constant relating `lowerBoundBeta` below to `lowerBoundRawScale`, depending only
on `q` via `Optimization.carmonLipschitz`. -/
def lowerBoundScaleFactor (q : ℕ) : ℝ :=
  if hq : q = 0 then 0
  else if hq2 : 2 ≤ q then
    min
      ((Finset.univ : Finset (Fin (q - 1))).inf' (finUnivNonempty (Nat.sub_pos_of_lt hq2))
        (fun r : Fin (q - 1) ↦
          (23 / Optimization.carmonLipschitz (r.val + 1)) ^ (1 / ((r.val + 1 : ℕ) : ℝ))))
      ((Finset.univ : Finset (Fin q)).inf' (finUnivNonempty (Nat.pos_of_ne_zero hq))
        (fun r' : Fin q ↦
          (1 / (2 * Optimization.carmonLipschitz (r'.val + 1))) ^
            (1 / ((r'.val + 1 : ℕ) : ℝ))))
  else
    (Finset.univ : Finset (Fin q)).inf' (finUnivNonempty (Nat.pos_of_ne_zero hq))
      (fun r' : Fin q ↦
        (1 / (2 * Optimization.carmonLipschitz (r'.val + 1))) ^
          (1 / ((r'.val + 1 : ℕ) : ℝ)))

theorem lowerBoundScaleFactor_def (q : ℕ) :
    lowerBoundScaleFactor q =
      if hq : q = 0 then 0
      else if hq2 : 2 ≤ q then
        min
          ((Finset.univ : Finset (Fin (q - 1))).inf' (finUnivNonempty (Nat.sub_pos_of_lt hq2))
            (fun r : Fin (q - 1) ↦
              (23 / Optimization.carmonLipschitz (r.val + 1)) ^ (1 / ((r.val + 1 : ℕ) : ℝ))))
          ((Finset.univ : Finset (Fin q)).inf' (finUnivNonempty (Nat.pos_of_ne_zero hq))
            (fun r' : Fin q ↦
              (1 / (2 * Optimization.carmonLipschitz (r'.val + 1))) ^
                (1 / ((r'.val + 1 : ℕ) : ℝ))))
      else
        (Finset.univ : Finset (Fin q)).inf' (finUnivNonempty (Nat.pos_of_ne_zero hq))
          (fun r' : Fin q ↦
            (1 / (2 * Optimization.carmonLipschitz (r'.val + 1))) ^
              (1 / ((r'.val + 1 : ℕ) : ℝ))) := by
  unfold lowerBoundScaleFactor; rfl

/-- Upper scale-factor constant relating `lowerBoundBeta` above to `lowerBoundRawScale`,
depending only on `q` via `Optimization.carmonLipschitz`. -/
def lowerBoundScaleUpperFactor (q : ℕ) : ℝ :=
  if hq : q = 0 then 0
  else if hq2 : 2 ≤ q then
    max
      ((Finset.univ : Finset (Fin (q - 1))).sup' (finUnivNonempty (Nat.sub_pos_of_lt hq2))
        (fun r : Fin (q - 1) ↦
          (23 / Optimization.carmonLipschitz (r.val + 1)) ^ (1 / ((r.val + 1 : ℕ) : ℝ))))
      ((Finset.univ : Finset (Fin q)).sup' (finUnivNonempty (Nat.pos_of_ne_zero hq))
        (fun r' : Fin q ↦
          (1 / (2 * Optimization.carmonLipschitz (r'.val + 1))) ^
            (1 / ((r'.val + 1 : ℕ) : ℝ))))
  else
    (Finset.univ : Finset (Fin q)).sup' (finUnivNonempty (Nat.pos_of_ne_zero hq))
      (fun r' : Fin q ↦
        (1 / (2 * Optimization.carmonLipschitz (r'.val + 1))) ^
          (1 / ((r'.val + 1 : ℕ) : ℝ)))

theorem lowerBoundScaleUpperFactor_def (q : ℕ) :
    lowerBoundScaleUpperFactor q =
      if hq : q = 0 then 0
      else if hq2 : 2 ≤ q then
        max
          ((Finset.univ : Finset (Fin (q - 1))).sup' (finUnivNonempty (Nat.sub_pos_of_lt hq2))
            (fun r : Fin (q - 1) ↦
              (23 / Optimization.carmonLipschitz (r.val + 1)) ^ (1 / ((r.val + 1 : ℕ) : ℝ))))
          ((Finset.univ : Finset (Fin q)).sup' (finUnivNonempty (Nat.pos_of_ne_zero hq))
            (fun r' : Fin q ↦
              (1 / (2 * Optimization.carmonLipschitz (r'.val + 1))) ^
                (1 / ((r'.val + 1 : ℕ) : ℝ))))
      else
        (Finset.univ : Finset (Fin q)).sup' (finUnivNonempty (Nat.pos_of_ne_zero hq))
          (fun r' : Fin q ↦
            (1 / (2 * Optimization.carmonLipschitz (r'.val + 1))) ^
              (1 / ((r'.val + 1 : ℕ) : ℝ))) := by
  unfold lowerBoundScaleUpperFactor; rfl

/-- Explicit positive constant `c_q(p)` (`main.tex:1221-1222`) in `thm:lower_bounds`. -/
def lowerBoundConst (q : ℕ) (p : ℝ) : ℝ :=
  lowerBoundScaleFactor q / (96 * 2 ^ ((p + 1) / (p - 1)) * 23 ^ (p / (p - 1)))

theorem lowerBoundConst_def (q : ℕ) (p : ℝ) :
    lowerBoundConst q p =
      lowerBoundScaleFactor q / (96 * 2 ^ ((p + 1) / (p - 1)) * 23 ^ (p / (p - 1))) := by
  unfold lowerBoundConst; rfl

/-- Explicit lower constant for the `Θ(...)` dimension bound (`main.tex:453`). -/
def lowerBoundDimLowerConst (q : ℕ) : ℝ := lowerBoundScaleFactor q / 48

theorem lowerBoundDimLowerConst_def (q : ℕ) :
    lowerBoundDimLowerConst q = lowerBoundScaleFactor q / 48 := by
  unfold lowerBoundDimLowerConst; rfl

/-- Explicit upper constant for the `Θ(...)` dimension bound (`main.tex:453`). -/
def lowerBoundDimUpperConst (q : ℕ) : ℝ := lowerBoundScaleUpperFactor q / 24

theorem lowerBoundDimUpperConst_def (q : ℕ) :
    lowerBoundDimUpperConst q = lowerBoundScaleUpperFactor q / 24 := by
  unfold lowerBoundDimUpperConst; rfl

/-- Function scaling parameter `ν = 2 * ε / β` (`main.tex:1206`). -/
def lowerBoundNu (ε β : ℝ) : ℝ := 2 * ε / β

theorem lowerBoundNu_def (ε β : ℝ) : lowerBoundNu ε β = 2 * ε / β := by
  unfold lowerBoundNu; rfl

/-- Bernoulli progression probability `ρ = (ε / σ_1)^{p/(p-1)} * 2^{(p+1)/(p-1)} * 23^{p/(p-1)}`
(`main.tex:1208, 1218`). -/
def lowerBoundProb (p σ₁ ε : ℝ) : ℝ :=
  (ε / σ₁) ^ (p / (p - 1)) * 2 ^ ((p + 1) / (p - 1)) * 23 ^ (p / (p - 1))

theorem lowerBoundProb_def (p σ₁ ε : ℝ) :
    lowerBoundProb p σ₁ ε =
      (ε / σ₁) ^ (p / (p - 1)) * 2 ^ ((p + 1) / (p - 1)) * 23 ^ (p / (p - 1)) := by
  unfold lowerBoundProb; rfl

/-- Problem dimension `T = ⌊Δ * β / (24 * ε)⌋` (`main.tex:1181, 1220`). -/
def lowerBoundDim (q : ℕ) (Δ ε : ℝ) (L_seq σ_seq : Fin q → ℝ) : ℕ :=
  Nat.floor (Δ * lowerBoundBeta q ε L_seq σ_seq / (24 * ε))

theorem lowerBoundDim_def (q : ℕ) (Δ ε : ℝ) (L_seq σ_seq : Fin q → ℝ) :
    lowerBoundDim q Δ ε L_seq σ_seq =
      Nat.floor (Δ * lowerBoundBeta q ε L_seq σ_seq / (24 * ε)) := by
  unfold lowerBoundDim; rfl

private lemma lowerBoundScaleFactor_pos {q : ℕ} (hq : 1 ≤ q) :
    0 < lowerBoundScaleFactor q := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  rw [lowerBoundScaleFactor_def]
  simp only [hq0, ↓reduceDIte]
  split_ifs with hq2
  · refine lt_min ?_ ?_
    · rw [Finset.lt_inf'_iff]
      intro r _
      exact Real.rpow_pos_of_pos (div_pos (by norm_num) (carmon_func_lipschitz_pos _)) _
    · rw [Finset.lt_inf'_iff]
      intro r' _
      exact Real.rpow_pos_of_pos
        (div_pos one_pos (mul_pos two_pos (carmon_func_lipschitz_pos _))) _
  · rw [Finset.lt_inf'_iff]
    intro r' _
    exact Real.rpow_pos_of_pos
      (div_pos one_pos (mul_pos two_pos (carmon_func_lipschitz_pos _))) _

private lemma lowerBoundScaleUpperFactor_pos {q : ℕ} (hq : 1 ≤ q) :
    0 < lowerBoundScaleUpperFactor q := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  rw [lowerBoundScaleUpperFactor_def]
  simp only [hq0, ↓reduceDIte]
  split_ifs with hq2
  · refine lt_max_of_lt_left ?_
    rw [Finset.lt_sup'_iff]
    refine ⟨⟨0, Nat.sub_pos_of_lt hq2⟩, Finset.mem_univ _, ?_⟩
    exact Real.rpow_pos_of_pos (div_pos (by norm_num) (carmon_func_lipschitz_pos _)) _
  · rw [Finset.lt_sup'_iff]
    refine ⟨⟨0, Nat.pos_of_ne_zero hq0⟩, Finset.mem_univ _, ?_⟩
    exact Real.rpow_pos_of_pos
      (div_pos one_pos (mul_pos two_pos (carmon_func_lipschitz_pos _))) _

theorem lowerBoundConst_pos {q : ℕ} (hq : 1 ≤ q) (p : ℝ) : 0 < lowerBoundConst q p := by
  rw [lowerBoundConst_def]
  exact div_pos (lowerBoundScaleFactor_pos hq) (by positivity)

theorem lowerBoundDimLowerConst_pos {q : ℕ} (hq : 1 ≤ q) : 0 < lowerBoundDimLowerConst q := by
  rw [lowerBoundDimLowerConst_def]
  exact div_pos (lowerBoundScaleFactor_pos hq) (by norm_num)

theorem lowerBoundDimUpperConst_pos {q : ℕ} (hq : 1 ≤ q) : 0 < lowerBoundDimUpperConst q := by
  rw [lowerBoundDimUpperConst_def]
  exact div_pos (lowerBoundScaleUpperFactor_pos hq) (by norm_num)

private lemma lowerBoundRawScale_pos {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε)
    {L_seq σ_seq : Fin q → ℝ} (hL : ∀ r, 0 < L_seq r) (hσ : ∀ r, 0 < σ_seq r) :
    0 < lowerBoundRawScale q ε L_seq σ_seq := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  rw [lowerBoundRawScale_def]
  simp only [hq0, ↓reduceDIte]
  split_ifs with hq2
  · refine lt_min ?_ ?_
    · rw [Finset.lt_inf'_iff]; intro r _
      exact Real.rpow_pos_of_pos (div_pos (hσ _) (hσ _)) _
    · rw [Finset.lt_inf'_iff]; intro r' _
      exact Real.rpow_pos_of_pos (div_pos (hL _) hε) _
  · rw [Finset.lt_inf'_iff]; intro r' _
    exact Real.rpow_pos_of_pos (div_pos (hL _) hε) _

private lemma lowerBoundBeta_pos {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε)
    {L_seq σ_seq : Fin q → ℝ} (hL : ∀ r, 0 < L_seq r) (hσ : ∀ r, 0 < σ_seq r) :
    0 < lowerBoundBeta q ε L_seq σ_seq := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  rw [lowerBoundBeta_def]
  simp only [hq0, ↓reduceDIte]
  split_ifs with hq2
  · refine lt_min ?_ ?_
    · rw [Finset.lt_inf'_iff]; intro r _
      exact Real.rpow_pos_of_pos
        (div_pos (mul_pos (by norm_num) (hσ _))
          (mul_pos (carmon_func_lipschitz_pos _) (hσ _))) _
    · rw [Finset.lt_inf'_iff]; intro r' _
      exact Real.rpow_pos_of_pos
        (div_pos (hL _) (mul_pos (mul_pos two_pos hε) (carmon_func_lipschitz_pos _))) _
  · rw [Finset.lt_inf'_iff]; intro r' _
    exact Real.rpow_pos_of_pos
      (div_pos (hL _) (mul_pos (mul_pos two_pos hε) (carmon_func_lipschitz_pos _))) _

private lemma lowerBoundBeta_ge_scaleFactor_mul_rawScale {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε)
    {L_seq σ_seq : Fin q → ℝ} (hL : ∀ r, 0 < L_seq r) (hσ : ∀ r, 0 < σ_seq r) :
    lowerBoundScaleFactor q * lowerBoundRawScale q ε L_seq σ_seq ≤
      lowerBoundBeta q ε L_seq σ_seq := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  have hr_nn : 0 ≤ lowerBoundRawScale q ε L_seq σ_seq :=
    (lowerBoundRawScale_pos hq hε hL hσ).le
  rw [lowerBoundBeta_def]
  simp only [hq0, ↓reduceDIte]
  split_ifs with hq2
  · refine le_min ?_ ?_
    · rw [Finset.le_inf'_iff]
      intro r hr
      have hsf : lowerBoundScaleFactor q ≤
          (23 / Optimization.carmonLipschitz (r.val + 1)) ^ (1 / ((r.val + 1 : ℕ) : ℝ)) := by
        rw [lowerBoundScaleFactor_def]
        simp only [hq0, hq2, ↓reduceDIte]
        exact (min_le_left _ _).trans (Finset.inf'_le _ hr)
      have hrs : lowerBoundRawScale q ε L_seq σ_seq ≤
          (σ_seq ⟨r.val + 1, by omega⟩ / σ_seq ⟨0, Nat.pos_of_ne_zero hq0⟩) ^
            (1 / ((r.val + 1 : ℕ) : ℝ)) := by
        rw [lowerBoundRawScale_def]
        simp only [hq0, hq2, ↓reduceDIte]
        exact (min_le_left _ _).trans (Finset.inf'_le _ hr)
      have hmul := mul_le_mul hsf hrs hr_nn
        (Real.rpow_nonneg (div_pos (by norm_num) (carmon_func_lipschitz_pos _)).le _)
      refine hmul.trans_eq ?_
      rw [← Real.mul_rpow (div_pos (by norm_num) (carmon_func_lipschitz_pos _)).le
        (div_pos (hσ _) (hσ _)).le]
      congr 1; ring
    · rw [Finset.le_inf'_iff]
      intro r' hr'
      have hsf : lowerBoundScaleFactor q ≤
          (1 / (2 * Optimization.carmonLipschitz (r'.val + 1))) ^
            (1 / ((r'.val + 1 : ℕ) : ℝ)) := by
        rw [lowerBoundScaleFactor_def]
        simp only [hq0, hq2, ↓reduceDIte]
        exact (min_le_right _ _).trans (Finset.inf'_le _ hr')
      have hrs : lowerBoundRawScale q ε L_seq σ_seq ≤
          (L_seq r' / ε) ^ (1 / ((r'.val + 1 : ℕ) : ℝ)) := by
        rw [lowerBoundRawScale_def]
        simp only [hq0, hq2, ↓reduceDIte]
        exact (min_le_right _ _).trans (Finset.inf'_le _ hr')
      have hmul := mul_le_mul hsf hrs hr_nn
        (Real.rpow_nonneg
          (div_pos one_pos (mul_pos two_pos (carmon_func_lipschitz_pos _))).le _)
      refine hmul.trans_eq ?_
      rw [← Real.mul_rpow (div_pos one_pos (mul_pos two_pos (carmon_func_lipschitz_pos _))).le
        (div_pos (hL _) hε).le]
      congr 1; ring
  · rw [Finset.le_inf'_iff]
    intro r' hr'
    have hsf : lowerBoundScaleFactor q ≤
        (1 / (2 * Optimization.carmonLipschitz (r'.val + 1))) ^
          (1 / ((r'.val + 1 : ℕ) : ℝ)) := by
      rw [lowerBoundScaleFactor_def]
      simp only [hq0, hq2, ↓reduceDIte]
      exact Finset.inf'_le _ hr'
    have hrs : lowerBoundRawScale q ε L_seq σ_seq ≤
        (L_seq r' / ε) ^ (1 / ((r'.val + 1 : ℕ) : ℝ)) := by
      rw [lowerBoundRawScale_def]
      simp only [hq0, hq2, ↓reduceDIte]
      exact Finset.inf'_le _ hr'
    have hmul := mul_le_mul hsf hrs hr_nn
      (Real.rpow_nonneg (div_pos one_pos (mul_pos two_pos (carmon_func_lipschitz_pos _))).le _)
    refine hmul.trans_eq ?_
    rw [← Real.mul_rpow (div_pos one_pos (mul_pos two_pos (carmon_func_lipschitz_pos _))).le
      (div_pos (hL _) hε).le]
    congr 1; ring

private lemma lowerBoundBeta_le_scaleUpperFactor_mul_rawScale {q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    (hε : 0 < ε) {L_seq σ_seq : Fin q → ℝ} (hL : ∀ r, 0 < L_seq r) (hσ : ∀ r, 0 < σ_seq r) :
    lowerBoundBeta q ε L_seq σ_seq ≤
      lowerBoundScaleUpperFactor q * lowerBoundRawScale q ε L_seq σ_seq := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  have hup_pos : 0 < lowerBoundScaleUpperFactor q := lowerBoundScaleUpperFactor_pos hq
  rw [lowerBoundRawScale_def]
  simp only [hq0, ↓reduceDIte]
  split_ifs with hq2
  · rw [mul_min_of_nonneg _ _ hup_pos.le]
    refine le_min ?_ ?_
    · refine (div_le_iff₀' hup_pos).mp (Finset.le_inf' _ _ fun r hr ↦
        (div_le_iff₀' hup_pos).mpr ?_)
      have hβ : lowerBoundBeta q ε L_seq σ_seq ≤
          (23 * σ_seq ⟨r.val + 1, by omega⟩ /
            (Optimization.carmonLipschitz (r.val + 1) * σ_seq ⟨0, Nat.pos_of_ne_zero hq0⟩)) ^
            (1 / ((r.val + 1 : ℕ) : ℝ)) := by
        rw [lowerBoundBeta_def]
        simp only [hq0, hq2, ↓reduceDIte]
        exact (min_le_left _ _).trans (Finset.inf'_le _ hr)
      have hsf :
          (23 / Optimization.carmonLipschitz (r.val + 1)) ^ (1 / ((r.val + 1 : ℕ) : ℝ)) ≤
            lowerBoundScaleUpperFactor q := by
        rw [lowerBoundScaleUpperFactor_def]
        simp only [hq0, hq2, ↓reduceDIte]
        exact (Finset.le_sup' (f := fun s : Fin (q - 1) ↦
          (23 / Optimization.carmonLipschitz (s.val + 1)) ^ (1 / ((s.val + 1 : ℕ) : ℝ)))
          hr).trans (le_max_left _ _)
      have heq :
          (23 * σ_seq ⟨r.val + 1, by omega⟩ /
              (Optimization.carmonLipschitz (r.val + 1) * σ_seq ⟨0, Nat.pos_of_ne_zero hq0⟩)) ^
              (1 / ((r.val + 1 : ℕ) : ℝ)) =
            (23 / Optimization.carmonLipschitz (r.val + 1)) ^ (1 / ((r.val + 1 : ℕ) : ℝ)) *
              (σ_seq ⟨r.val + 1, by omega⟩ / σ_seq ⟨0, Nat.pos_of_ne_zero hq0⟩) ^
                (1 / ((r.val + 1 : ℕ) : ℝ)) := by
        rw [← Real.mul_rpow (div_pos (by norm_num) (carmon_func_lipschitz_pos _)).le
          (div_pos (hσ _) (hσ _)).le]
        congr 1; ring
      refine hβ.trans (heq ▸ mul_le_mul_of_nonneg_right hsf ?_)
      exact Real.rpow_nonneg (div_pos (hσ _) (hσ _)).le _
    · refine (div_le_iff₀' hup_pos).mp (Finset.le_inf' _ _ fun r' hr' ↦
        (div_le_iff₀' hup_pos).mpr ?_)
      have hβ : lowerBoundBeta q ε L_seq σ_seq ≤
          (L_seq r' / (2 * ε * Optimization.carmonLipschitz (r'.val + 1))) ^
            (1 / ((r'.val + 1 : ℕ) : ℝ)) := by
        rw [lowerBoundBeta_def]
        simp only [hq0, hq2, ↓reduceDIte]
        exact (min_le_right _ _).trans (Finset.inf'_le _ hr')
      have hsf :
          (1 / (2 * Optimization.carmonLipschitz (r'.val + 1))) ^ (1 / ((r'.val + 1 : ℕ) : ℝ)) ≤
            lowerBoundScaleUpperFactor q := by
        rw [lowerBoundScaleUpperFactor_def]
        simp only [hq0, hq2, ↓reduceDIte]
        exact (Finset.le_sup' (f := fun s : Fin q ↦
          (1 / (2 * Optimization.carmonLipschitz (s.val + 1))) ^ (1 / ((s.val + 1 : ℕ) : ℝ)))
          hr').trans (le_max_right _ _)
      have heq :
          (L_seq r' / (2 * ε * Optimization.carmonLipschitz (r'.val + 1))) ^
              (1 / ((r'.val + 1 : ℕ) : ℝ)) =
            (1 / (2 * Optimization.carmonLipschitz (r'.val + 1))) ^ (1 / ((r'.val + 1 : ℕ) : ℝ)) *
              (L_seq r' / ε) ^ (1 / ((r'.val + 1 : ℕ) : ℝ)) := by
        rw [← Real.mul_rpow (div_pos one_pos (mul_pos two_pos (carmon_func_lipschitz_pos _))).le
          (div_pos (hL _) hε).le]
        congr 1; ring
      refine hβ.trans (heq ▸ mul_le_mul_of_nonneg_right hsf ?_)
      exact Real.rpow_nonneg (div_pos (hL _) hε).le _
  · refine (div_le_iff₀' hup_pos).mp (Finset.le_inf' _ _ fun r' hr' ↦
      (div_le_iff₀' hup_pos).mpr ?_)
    have hβ : lowerBoundBeta q ε L_seq σ_seq ≤
        (L_seq r' / (2 * ε * Optimization.carmonLipschitz (r'.val + 1))) ^
          (1 / ((r'.val + 1 : ℕ) : ℝ)) := by
      rw [lowerBoundBeta_def]
      simp only [hq0, hq2, ↓reduceDIte]
      exact Finset.inf'_le _ hr'
    have hsf :
        (1 / (2 * Optimization.carmonLipschitz (r'.val + 1))) ^ (1 / ((r'.val + 1 : ℕ) : ℝ)) ≤
          lowerBoundScaleUpperFactor q := by
      rw [lowerBoundScaleUpperFactor_def]
      simp only [hq0, hq2, ↓reduceDIte]
      exact Finset.le_sup' (f := fun s : Fin q ↦
        (1 / (2 * Optimization.carmonLipschitz (s.val + 1))) ^ (1 / ((s.val + 1 : ℕ) : ℝ)))
        hr'
    have heq :
        (L_seq r' / (2 * ε * Optimization.carmonLipschitz (r'.val + 1))) ^
            (1 / ((r'.val + 1 : ℕ) : ℝ)) =
          (1 / (2 * Optimization.carmonLipschitz (r'.val + 1))) ^ (1 / ((r'.val + 1 : ℕ) : ℝ)) *
            (L_seq r' / ε) ^ (1 / ((r'.val + 1 : ℕ) : ℝ)) := by
      rw [← Real.mul_rpow (div_pos one_pos (mul_pos two_pos (carmon_func_lipschitz_pos _))).le
        (div_pos (hL _) hε).le]
      congr 1; ring
    refine hβ.trans (heq ▸ mul_le_mul_of_nonneg_right hsf ?_)
    exact Real.rpow_nonneg (div_pos (hL _) hε).le _

private lemma lowerBoundBeta_smooth_constraint {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε)
    {L_seq σ_seq : Fin q → ℝ} (hL : ∀ r, 0 < L_seq r) (hσ : ∀ r, 0 < σ_seq r) (r : Fin q) :
    lowerBoundNu ε (lowerBoundBeta q ε L_seq σ_seq) *
        (lowerBoundBeta q ε L_seq σ_seq) ^ (r.val + 2) *
        Optimization.carmonLipschitz (r.val + 1) ≤
      L_seq r := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  have hβ_pos := lowerBoundBeta_pos hq hε hL hσ
  have hβ_le : lowerBoundBeta q ε L_seq σ_seq ≤
      (L_seq r / (2 * ε * Optimization.carmonLipschitz (r.val + 1))) ^
        (1 / ((r.val + 1 : ℕ) : ℝ)) := by
    rw [lowerBoundBeta_def]
    simp only [hq0, ↓reduceDIte]
    split_ifs with hq2
    · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ r))
    · exact Finset.inf'_le _ (Finset.mem_univ r)
  have hpow : (lowerBoundBeta q ε L_seq σ_seq) ^ (r.val + 1) ≤
      L_seq r / (2 * ε * Optimization.carmonLipschitz (r.val + 1)) := by
    have h1 := pow_le_pow_left₀ hβ_pos.le hβ_le (r.val + 1)
    have hr1 : ((r.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← Real.rpow_natCast
        ((L_seq r / (2 * ε * Optimization.carmonLipschitz (r.val + 1))) ^
          (1 / ((r.val + 1 : ℕ) : ℝ))) (r.val + 1),
      ← Real.rpow_mul (div_pos (hL r)
        (mul_pos (mul_pos two_pos hε) (carmon_func_lipschitz_pos _))).le,
      one_div_mul_cancel hr1, Real.rpow_one] at h1
    exact h1
  have hmul : 2 * ε * Optimization.carmonLipschitz (r.val + 1) *
      (lowerBoundBeta q ε L_seq σ_seq) ^ (r.val + 1) ≤ L_seq r :=
    (le_div_iff₀' (mul_pos (mul_pos two_pos hε) (carmon_func_lipschitz_pos _))).mp hpow
  rw [lowerBoundNu_def]
  calc (2 * ε / lowerBoundBeta q ε L_seq σ_seq) *
        (lowerBoundBeta q ε L_seq σ_seq) ^ (r.val + 2) *
        Optimization.carmonLipschitz (r.val + 1)
      = 2 * ε * Optimization.carmonLipschitz (r.val + 1) *
          (lowerBoundBeta q ε L_seq σ_seq) ^ (r.val + 1) := by
        rw [pow_succ']
        field_simp [hβ_pos.ne']
    _ ≤ L_seq r := hmul

private lemma lowerBoundBeta_noise_constraint {q : ℕ} (hq : 1 ≤ q) {ε p : ℝ} (hε : 0 < ε)
    (hp₁ : 1 < p) {L_seq σ_seq : Fin q → ℝ} (hL : ∀ r, 0 < L_seq r) (hσ : ∀ r, 0 < σ_seq r)
    (r : Fin q) :
    (lowerBoundNu ε (lowerBoundBeta q ε L_seq σ_seq) *
        (lowerBoundBeta q ε L_seq σ_seq) ^ (r.val + 1)) ^ p *
        (2 * (Optimization.carmonLipschitz r.val) ^ p /
          (lowerBoundProb p (σ_seq ⟨0, hq⟩) ε) ^ (p - 1)) ≤
      (σ_seq r) ^ p := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  have hβ_pos := lowerBoundBeta_pos hq hε hL hσ
  set β := lowerBoundBeta q ε L_seq σ_seq
  set ν := lowerBoundNu ε β
  set ρ := lowerBoundProb p (σ_seq ⟨0, hq⟩) ε
  have hνβ : ν * β = 2 * ε := by
    dsimp only [ν]; rw [lowerBoundNu_def]; field_simp [hβ_pos.ne']
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]; rw [lowerBoundProb_def]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (div_pos hε (hσ _)) _)
      (Real.rpow_pos_of_pos two_pos _)) (Real.rpow_pos_of_pos (by norm_num) _)
  have hp_sub : p - 1 ≠ 0 := (sub_pos.mpr hp₁).ne'
  have hp₀ : 0 < p := by linarith
  have hρ_rpow : ρ ^ (p - 1) =
      (2 * ε) ^ p * 2 * 23 ^ p / (σ_seq ⟨0, hq⟩) ^ p := by
    dsimp only [ρ]
    rw [lowerBoundProb_def,
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (div_pos hε (hσ _)).le _)
        (Real.rpow_nonneg two_pos.le _)) (Real.rpow_nonneg (by norm_num) _),
      Real.mul_rpow (Real.rpow_nonneg (div_pos hε (hσ _)).le _)
        (Real.rpow_nonneg two_pos.le _),
      ← Real.rpow_mul (div_pos hε (hσ _)).le,
      ← Real.rpow_mul two_pos.le,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 23)]
    have he1 : p / (p - 1) * (p - 1) = p := div_mul_cancel₀ p hp_sub
    have he2 : (p + 1) / (p - 1) * (p - 1) = p + 1 := div_mul_cancel₀ (p + 1) hp_sub
    rw [he1, he2, Real.div_rpow hε.le (hσ _).le, Real.rpow_add two_pos, Real.rpow_one,
      Real.mul_rpow two_pos.le hε.le]
    ring
  have hbase_eq : (2 * ε) ^ p * (2 / ρ ^ (p - 1)) = (σ_seq ⟨0, hq⟩ / 23) ^ p := by
    rw [hρ_rpow, Real.div_rpow (hσ _).le (by norm_num)]
    have h2e : (2 * ε) ^ p ≠ 0 := (Real.rpow_pos_of_pos (mul_pos two_pos hε) p).ne'
    have h23 : (23 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
    have hσ0 : (σ_seq ⟨0, hq⟩) ^ p ≠ 0 := (Real.rpow_pos_of_pos (hσ _) p).ne'
    field_simp [h2e, h23, hσ0]
  cases hr : r.val with
  | zero =>
    have hr0 : r = ⟨0, hq⟩ := Fin.ext hr
    subst hr0
    rw [zero_add, pow_one, hνβ, Optimization.carmonLipschitz_zero]
    refine le_of_eq ?_
    calc (2 * ε) ^ p * (2 * (23 : ℝ) ^ p / ρ ^ (p - 1))
        = (2 * ε) ^ p * (2 / ρ ^ (p - 1)) * 23 ^ p := by ring
      _ = (σ_seq ⟨0, hq⟩ / 23) ^ p * 23 ^ p := by rw [hbase_eq]
      _ = (σ_seq ⟨0, hq⟩) ^ p := by
          rw [Real.div_rpow (hσ _).le (by norm_num)]
          have h23 : (23 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
          field_simp [h23]
  | succ k =>
    have hq2 : 2 ≤ q := by omega
    have hk_lt : k < q - 1 := by omega
    let r_idx : Fin (q - 1) := ⟨k, hk_lt⟩
    have hr_idx : (⟨r_idx.val + 1, by omega⟩ : Fin q) = r := Fin.ext (by dsimp [r_idx]; omega)
    have hβ_le : β ≤ (23 * σ_seq r /
        (Optimization.carmonLipschitz (k + 1) * σ_seq ⟨0, hq⟩)) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
      have h1 : β ≤ (23 * σ_seq ⟨r_idx.val + 1, by omega⟩ /
          (Optimization.carmonLipschitz (r_idx.val + 1) * σ_seq ⟨0, Nat.pos_of_ne_zero hq0⟩)) ^
            (1 / ((r_idx.val + 1 : ℕ) : ℝ)) := by
        dsimp only [β]
        rw [lowerBoundBeta_def]
        simp only [hq0, hq2, ↓reduceDIte]
        exact (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ r_idx))
      simpa [r_idx, hr_idx] using h1
    have hβ_pow : β ^ (k + 1) ≤
        23 * σ_seq r / (Optimization.carmonLipschitz (k + 1) * σ_seq ⟨0, hq⟩) := by
      have h1 := pow_le_pow_left₀ hβ_pos.le hβ_le (k + 1)
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [← Real.rpow_natCast
          ((23 * σ_seq r / (Optimization.carmonLipschitz (k + 1) * σ_seq ⟨0, hq⟩)) ^
            (1 / ((k + 1 : ℕ) : ℝ))) (k + 1),
        ← Real.rpow_mul (div_pos (mul_pos (by norm_num) (hσ r))
          (mul_pos (carmon_func_lipschitz_pos _) (hσ _))).le,
        one_div_mul_cancel hk1, Real.rpow_one] at h1
      exact h1
    have hscale_le : β ^ (k + 1) * Optimization.carmonLipschitz (k + 1) * (σ_seq ⟨0, hq⟩ / 23) ≤
        σ_seq r := by
      have hmul := (le_div_iff₀' (mul_pos (carmon_func_lipschitz_pos _) (hσ _))).mp hβ_pow
      calc β ^ (k + 1) * Optimization.carmonLipschitz (k + 1) * (σ_seq ⟨0, hq⟩ / 23)
          = (Optimization.carmonLipschitz (k + 1) * σ_seq ⟨0, hq⟩ * β ^ (k + 1)) / 23 := by ring
        _ ≤ (23 * σ_seq r) / 23 := div_le_div_of_nonneg_right hmul (by norm_num)
        _ = σ_seq r := by ring
    have hpow_le := Real.rpow_le_rpow
      (mul_nonneg (mul_nonneg (pow_nonneg hβ_pos.le _) (carmon_func_lipschitz_pos _).le)
        (div_pos (hσ _) (by norm_num)).le) hscale_le hp₀.le
    rw [Real.mul_rpow (mul_nonneg (pow_nonneg hβ_pos.le _) (carmon_func_lipschitz_pos _).le)
        (div_pos (hσ _) (by norm_num)).le,
      Real.mul_rpow (pow_nonneg hβ_pos.le _) (carmon_func_lipschitz_pos _).le,
      ← Real.rpow_natCast β (k + 1)] at hpow_le
    have hsplit : ν * β ^ (k + 1 + 1) = (2 * ε) * β ^ (k + 1) := by
      rw [pow_succ', ← mul_assoc, hνβ]
    rw [hsplit, Real.mul_rpow (mul_pos two_pos hε).le (pow_nonneg hβ_pos.le _),
      ← Real.rpow_natCast β (k + 1)]
    calc (2 * ε) ^ p * (β ^ ((k + 1 : ℕ) : ℝ)) ^ p *
          (2 * (Optimization.carmonLipschitz (k + 1)) ^ p / ρ ^ (p - 1))
        = ((β ^ ((k + 1 : ℕ) : ℝ)) ^ p * (Optimization.carmonLipschitz (k + 1)) ^ p) *
            ((2 * ε) ^ p * (2 / ρ ^ (p - 1))) := by ring
      _ = ((β ^ ((k + 1 : ℕ) : ℝ)) ^ p * (Optimization.carmonLipschitz (k + 1)) ^ p) *
            (σ_seq ⟨0, hq⟩ / 23) ^ p := by rw [hbase_eq]
      _ ≤ (σ_seq r) ^ p := hpow_le

/-- **Main Lower Complexity Bound (`\label{thm:lower_bounds}`, `main.tex:447-454, 1180-1225`)**:
For every `q ≥ 1`, `1 < p ≤ 2`, positive `Δ, ε, L_{1:q}, σ_{1:q}` satisfying the small-accuracy
and dimension conditions `lowerBoundProb p σ_1 ε ≤ 1` and
`3 ≤ lowerBoundDim q Δ ε L_{1:q} σ_{1:q}`, there exist dimension `d = lowerBoundDim ...`
(satisfying the two-sided `Θ(...)` dimension bound), objective
`F ∈ InSmoothClass q Δ L_seq F_star F`, Bernoulli distribution `ν` on `Bool`, and oracle
`O ∈ InOracleClass ν F p σ_seq O` such that any zero-respecting algorithm on ANY probability
space `(Ω, P)` with i.i.d. `ν`-draws `ξ` fails to reach `ε`-stationarity for all
`t ≤ lowerBoundConst q p * (Δ / ε) * (σ_1 / ε)^{p/(p-1)} * lowerBoundRawScale q ε L_seq σ_seq`
with probability at least `1 / 2` (and in expectation `ε ≤ 𝔼[‖∇ F(x_t)‖]`). -/
theorem lower_bound_complexity {q : ℕ} (hq : 1 ≤ q) {p Δ ε : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hΔ : 0 < Δ) (hε : 0 < ε) {L_seq σ_seq : Fin q → ℝ} (hL_pos : ∀ r : Fin q, 0 < L_seq r)
    (hσ_pos : ∀ r : Fin q, 0 < σ_seq r)
    (hρ_le : lowerBoundProb p (σ_seq ⟨0, hq⟩) ε ≤ 1)
    (hT_ge : 3 ≤ lowerBoundDim q Δ ε L_seq σ_seq) :
    let β := lowerBoundBeta q ε L_seq σ_seq
    let d := lowerBoundDim q Δ ε L_seq σ_seq
    Δ * β / (48 * ε) ≤ (d : ℝ) ∧ (d : ℝ) ≤ Δ * β / (24 * ε) ∧
      lowerBoundDimLowerConst q * (Δ / ε) * lowerBoundRawScale q ε L_seq σ_seq ≤ (d : ℝ) ∧
      (d : ℝ) ≤ lowerBoundDimUpperConst q * (Δ / ε) * lowerBoundRawScale q ε L_seq σ_seq ∧
      ∃ (F_star : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (ν : Measure Bool)
        (O : StochasticHighOrderOracle d q Bool),
        IsProbabilityMeasure ν ∧
          InSmoothClass q Δ L_seq F_star F ∧
          InOracleClass ν F p σ_seq O ∧
          ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (ξ : ℕ → Ω → Bool) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
            (∀ i : ℕ, Measurable (ξ i)) →
            iIndepFun ξ P →
            (∀ i : ℕ, Measure.map (ξ i) P = ν) →
            HasZeroRespectingIterates P O x ξ →
            ∀ t : ℕ,
              (t : ℝ) ≤ lowerBoundConst q p * (Δ / ε) *
                  (σ_seq ⟨0, hq⟩ / ε) ^ (p / (p - 1)) *
                  lowerBoundRawScale q ε L_seq σ_seq →
                1 / 2 ≤ P.real {ω : Ω | ∀ i ≤ t, ε < ‖gradient F (x i ω)‖} ∧
                  (Integrable (fun ω ↦ ‖gradient F (x t ω)‖) P →
                    ε ≤ ∫ ω, ‖gradient F (x t ω)‖ ∂P) := by
  intro β d
  have hβ_pos : 0 < β := lowerBoundBeta_pos hq hε hL_pos hσ_pos
  have hν_pos : 0 < lowerBoundNu ε β := div_pos (mul_pos two_pos hε) hβ_pos
  have hρ_pos : 0 < lowerBoundProb p (σ_seq ⟨0, hq⟩) ε := by
    rw [lowerBoundProb_def]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (div_pos hε (hσ_pos _)) _)
      (Real.rpow_pos_of_pos two_pos _)) (Real.rpow_pos_of_pos (by norm_num) _)
  set ν_scale : ℝ := lowerBoundNu ε β
  set ρ : ℝ := lowerBoundProb p (σ_seq ⟨0, hq⟩) ε
  have hd_ub : (d : ℝ) ≤ Δ * β / (24 * ε) := by
    dsimp only [d]; rw [lowerBoundDim_def]
    exact Nat.floor_le (by positivity)
  have hd_lt_add : Δ * β / (24 * ε) < (d : ℝ) + 1 := by
    dsimp only [d]; rw [lowerBoundDim_def]
    exact Nat.lt_floor_add_one _
  have hd_real3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hT_ge
  have hd_lb : Δ * β / (48 * ε) ≤ (d : ℝ) := by
    have h2 : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by linarith
    have hlt2 : Δ * β / (24 * ε) < 2 * (d : ℝ) := lt_of_lt_of_le hd_lt_add h2
    have hhalf : Δ * β / (48 * ε) = (Δ * β / (24 * ε)) / 2 := by ring
    linarith
  have hd_raw_lb :
      lowerBoundDimLowerConst q * (Δ / ε) * lowerBoundRawScale q ε L_seq σ_seq ≤ (d : ℝ) := by
    rw [lowerBoundDimLowerConst_def]
    have h1 := lowerBoundBeta_ge_scaleFactor_mul_rawScale hq hε hL_pos hσ_pos
    calc lowerBoundScaleFactor q / 48 * (Δ / ε) * lowerBoundRawScale q ε L_seq σ_seq
        = Δ * (lowerBoundScaleFactor q * lowerBoundRawScale q ε L_seq σ_seq) / (48 * ε) := by
          ring
      _ ≤ Δ * β / (48 * ε) := by gcongr
      _ ≤ (d : ℝ) := hd_lb
  have hd_raw_ub :
      (d : ℝ) ≤ lowerBoundDimUpperConst q * (Δ / ε) * lowerBoundRawScale q ε L_seq σ_seq := by
    rw [lowerBoundDimUpperConst_def]
    have h1 := lowerBoundBeta_le_scaleUpperFactor_mul_rawScale hq hε hL_pos hσ_pos
    calc (d : ℝ) ≤ Δ * β / (24 * ε) := hd_ub
      _ ≤ Δ * (lowerBoundScaleUpperFactor q * lowerBoundRawScale q ε L_seq σ_seq) / (24 * ε) := by
          gcongr
      _ = lowerBoundScaleUpperFactor q / 24 * (Δ / ε) * lowerBoundRawScale q ε L_seq σ_seq := by
          ring
  refine ⟨hd_lb, hd_ub, hd_raw_lb, hd_raw_ub, ?_⟩
  let F_star : ℝ := ν_scale * ⨅ y : EuclideanSpace ℝ (Fin d), Optimization.carmonZeroChain d y
  let F : EuclideanSpace ℝ (Fin d) → ℝ := rescaledCarmon d ν_scale β
  let ν : Measure Bool := bernoulliProbMeasure ρ hρ_pos.le hρ_le
  let O : StochasticHighOrderOracle d q Bool := rescaledNoisyOracle d q ν_scale β ρ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_bernoulliProbMeasure hρ_pos.le hρ_le
  have hsubopt := rescaledCarmon_subopt_le d hν_pos.le β
  have hF_sub : F 0 - F_star ≤ Δ := by
    refine hsubopt.2.trans ?_
    calc ν_scale * (12 * (d : ℝ))
        ≤ ν_scale * (12 * (Δ * β / (24 * ε))) := by gcongr
      _ = Δ := by dsimp only [ν_scale]; rw [lowerBoundNu_def]; field_simp; ring
  have hSmooth : InSmoothClass q Δ L_seq F_star F := by
    rw [inSmoothClass_iff]
    refine ⟨(contDiff_rescaledCarmon d ν_scale β).of_le (WithTop.coe_le_coe.mpr le_top),
      hsubopt.1, hF_sub, fun r ↦ ?_⟩
    rw [Optimization.hasLipschitzIteratedFDeriv_iff]
    have hLip := hasLipschitzIteratedFDeriv_rescaledCarmon (T := d) (m := r.val + 1)
      (by omega) hν_pos.le hβ_pos.le
    have hle := lowerBoundBeta_smooth_constraint hq hε hL_pos hσ_pos r
    exact ⟨(hL_pos r).le, fun x y ↦
      (hLip.2 x y).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩
  have hOracle : InOracleClass ν F p σ_seq O :=
    rescaledNoisyOracle_inOracleClass hν_pos.le hβ_pos.le hρ_pos hρ_le hp₁ hp₂
      (lowerBoundBeta_noise_constraint hq hε hp₁ hL_pos hσ_pos)
  refine ⟨F_star, F, ν, O, inferInstance, hSmooth, hOracle, ?_⟩
  intro Ω mΩ P hP ξ x hξ_meas hξ_indep hξ_law hx t ht
  have hy_zr : HasZeroRespectingIterates P (noisyZeroChainOracle d q ρ) (fun i ω ↦ β • x i ω) ξ :=
    hasZeroRespectingIterates_smul_of_rescaledNoisyOracle hx
  have hlog2 : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht_chain : (t : ℝ) ≤ ((d : ℝ) - Real.log (1 / (1 / 2 : ℝ))) / (2 * ρ) := by
    have h1 : Δ * β / (48 * ε) ≤ (d : ℝ) - 1 := by
      have h2 : (d : ℝ) + 1 ≤ 2 * ((d : ℝ) - 1) := by linarith
      have hlt2 : Δ * β / (24 * ε) < 2 * ((d : ℝ) - 1) := lt_of_lt_of_le hd_lt_add h2
      have hhalf : Δ * β / (48 * ε) = (Δ * β / (24 * ε)) / 2 := by ring
      linarith
    have h2 : (t : ℝ) ≤ Δ * β / (96 * ρ * ε) := by
      have hsf := lowerBoundBeta_ge_scaleFactor_mul_rawScale hq hε hL_pos hσ_pos
      have hpow_eq : (σ_seq ⟨0, hq⟩ / ε) ^ (p / (p - 1)) * (ε / σ_seq ⟨0, hq⟩) ^ (p / (p - 1)) =
          1 := by
        rw [← Real.mul_rpow (div_pos (hσ_pos _) hε).le (div_pos hε (hσ_pos _)).le,
          show (σ_seq ⟨0, hq⟩ / ε) * (ε / σ_seq ⟨0, hq⟩) = 1 by
            field_simp [hε.ne', (hσ_pos _).ne'],
          Real.one_rpow]
      have hconst_le :
          lowerBoundConst q p * (Δ / ε) * (σ_seq ⟨0, hq⟩ / ε) ^ (p / (p - 1)) *
              lowerBoundRawScale q ε L_seq σ_seq ≤
            Δ * β / (96 * ρ * ε) := by
        rw [lowerBoundConst_def]
        calc lowerBoundScaleFactor q / (96 * 2 ^ ((p + 1) / (p - 1)) * 23 ^ (p / (p - 1))) *
              (Δ / ε) * (σ_seq ⟨0, hq⟩ / ε) ^ (p / (p - 1)) *
              lowerBoundRawScale q ε L_seq σ_seq
            = Δ * (lowerBoundScaleFactor q * lowerBoundRawScale q ε L_seq σ_seq) *
                ((σ_seq ⟨0, hq⟩ / ε) ^ (p / (p - 1)) * (ε / σ_seq ⟨0, hq⟩) ^ (p / (p - 1))) /
                (96 * ρ * ε) := by
              dsimp only [ρ]; rw [lowerBoundProb_def]
              have hrpow_pos : 0 < (ε / σ_seq ⟨0, hq⟩) ^ (p / (p - 1)) :=
                Real.rpow_pos_of_pos (div_pos hε (hσ_pos _)) _
              have h2_pos : 0 < (2 : ℝ) ^ ((p + 1) / (p - 1)) := Real.rpow_pos_of_pos two_pos _
              have h23_pos : 0 < (23 : ℝ) ^ (p / (p - 1)) :=
                Real.rpow_pos_of_pos (by norm_num) _
              field_simp [hε.ne', hrpow_pos.ne', h2_pos.ne', h23_pos.ne']
          _ = Δ * (lowerBoundScaleFactor q * lowerBoundRawScale q ε L_seq σ_seq) /
                (96 * ρ * ε) := by rw [hpow_eq, mul_one]
          _ ≤ Δ * β / (96 * ρ * ε) := by gcongr
      exact ht.trans hconst_le
    have h3 : Δ * β / (96 * ρ * ε) ≤ ((d : ℝ) - 1) / (2 * ρ) := by
      have hdiv := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * ρ)
      refine le_of_eq_of_le ?_ hdiv
      ring
    have h4 : ((d : ℝ) - 1) / (2 * ρ) ≤ ((d : ℝ) - Real.log (1 / (1 / 2 : ℝ))) / (2 * ρ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact h2.trans (h3.trans h4)
  have hprob_y := arjevani_zero_chain_prog_lt (noisyZeroChainOracle d q ρ) ξ
    (fun i ω ↦ β • x i ω) hρ_pos (by norm_num : (0 : ℝ) < 1 / 2) hξ_meas hξ_indep hξ_law
    (noisyZeroChainOracle_isProbZeroChain d q hρ_pos.le hρ_le) hy_zr ht_chain
  have hνβ : ν_scale * β = 2 * ε := by
    dsimp only [ν_scale]; rw [lowerBoundNu_def]; field_simp [hβ_pos.ne']
  have hgrad_two_eps :
      {ω : Ω | ∀ i ≤ t, Optimization.vecProg 0 (β • x i ω) < d} ⊆
        {ω : Ω | ∀ i ≤ t, 2 * ε < ‖gradient F (x i ω)‖} := by
    intro ω hω i hi
    have hlt := carmon_func_grad_gt_one_of_vecProg_zero_lt (hω i hi)
    have hgrad_norm : ‖gradient F (x i ω)‖ =
        (2 * ε) * ‖gradient (Optimization.carmonZeroChain d) (β • x i ω)‖ := by
      dsimp only [F]
      rw [gradient_rescaledCarmon, norm_smul, Real.norm_of_nonneg (mul_pos hν_pos hβ_pos).le, hνβ]
    rw [hgrad_norm]
    linarith [mul_lt_mul_of_pos_left hlt (mul_pos two_pos hε)]
  have hprob_two_eps : 1 / 2 ≤ P.real {ω : Ω | ∀ i ≤ t, 2 * ε < ‖gradient F (x i ω)‖} := by
    have := hprob_y.trans (measureReal_mono hgrad_two_eps)
    linarith
  refine ⟨hprob_two_eps.trans (measureReal_mono fun ω hω i hi ↦ by linarith [hω i hi]),
    fun hint ↦ ?_⟩
  have hsub_ge : {ω : Ω | ∀ i ≤ t, 2 * ε < ‖gradient F (x i ω)‖} ⊆
      {ω : Ω | 2 * ε ≤ ‖gradient F (x t ω)‖} := fun ω hω ↦ (hω t le_rfl).le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω ↦ norm_nonneg (gradient F (x t ω))) hint (2 * ε)
  have h12 : 1 / 2 ≤ P.real {ω : Ω | 2 * ε ≤ ‖gradient F (x t ω)‖} :=
    hprob_two_eps.trans (measureReal_mono hsub_ge)
  have hmul : ε ≤ 2 * ε * P.real {ω : Ω | 2 * ε ≤ ‖gradient F (x t ω)‖} := by
    nlinarith [mul_le_mul_of_nonneg_left h12 (by linarith : 0 ≤ 2 * ε)]
  exact hmul.trans hmarkov

/-- Exact 3-term formula for `lowerBoundRawScale 2 ε ![L, L_h] ![σ, σ_h]`. -/
theorem lowerBoundRawScale_two (ε L L_h σ σ_h : ℝ) :
    lowerBoundRawScale 2 ε ![L, L_h] ![σ, σ_h] =
      min (σ_h / σ) (min (L / ε) (Real.sqrt (L_h / ε))) := by
  rw [lowerBoundRawScale_def]
  simp only [OfNat.ofNat_ne_zero, ↓reduceDIte, le_refl, Nat.reduceSub]
  have h1 :
      ((Finset.univ : Finset (Fin 1)).inf' (finUnivNonempty Nat.zero_lt_one)
          (fun r : Fin 1 ↦
            ((![σ, σ_h] : Fin 2 → ℝ) ⟨r.val + 1, by omega⟩ /
                (![σ, σ_h] : Fin 2 → ℝ) ⟨0, by omega⟩) ^
              (1 / ((r.val + 1 : ℕ) : ℝ)))) =
        σ_h / σ := by
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := Finset.univ_unique
    simp_rw [huniv]
    rw [Finset.inf'_singleton]
    simp
  have h2 :
      ((Finset.univ : Finset (Fin 2)).inf' (finUnivNonempty (by norm_num))
          (fun r' : Fin 2 ↦
            ((![L, L_h] : Fin 2 → ℝ) r' / ε) ^ (1 / ((r'.val + 1 : ℕ) : ℝ)))) =
        min (L / ε) (Real.sqrt (L_h / ε)) := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    simp_rw [huniv]
    rw [Finset.inf'_insert (Finset.singleton_nonempty 1), Finset.inf'_singleton]
    simp only [Fin.val_zero, zero_add, Nat.cast_one, div_one, Real.rpow_one,
      Matrix.cons_val_zero, Fin.val_one, Nat.reduceAdd, Nat.cast_ofNat, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [← Real.sqrt_eq_rpow]
  rw [h1, h2]

/-- Exact 3-term formula for `lowerBoundBeta 2 ε ![L, L_h] ![σ, σ_h]`. -/
theorem lowerBoundBeta_two (ε L L_h σ σ_h : ℝ) :
    lowerBoundBeta 2 ε ![L, L_h] ![σ, σ_h] =
      min (23 * σ_h / (Optimization.carmonLipschitz 1 * σ))
        (min (L / (2 * ε * Optimization.carmonLipschitz 1))
          (Real.sqrt (L_h / (2 * ε * Optimization.carmonLipschitz 2)))) := by
  rw [lowerBoundBeta_def]
  simp only [OfNat.ofNat_ne_zero, ↓reduceDIte, le_refl, Nat.reduceSub]
  have h1 :
      ((Finset.univ : Finset (Fin 1)).inf' (finUnivNonempty Nat.zero_lt_one)
          (fun r : Fin 1 ↦
            (23 * (![σ, σ_h] : Fin 2 → ℝ) ⟨r.val + 1, by omega⟩ /
              (Optimization.carmonLipschitz (r.val + 1) *
                (![σ, σ_h] : Fin 2 → ℝ) ⟨0, by omega⟩)) ^
              (1 / ((r.val + 1 : ℕ) : ℝ)))) =
        23 * σ_h / (Optimization.carmonLipschitz 1 * σ) := by
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := Finset.univ_unique
    simp_rw [huniv]
    rw [Finset.inf'_singleton]
    simp
  have h2 :
      ((Finset.univ : Finset (Fin 2)).inf' (finUnivNonempty (by norm_num))
          (fun r' : Fin 2 ↦
            ((![L, L_h] : Fin 2 → ℝ) r' /
              (2 * ε * Optimization.carmonLipschitz (r'.val + 1))) ^
              (1 / ((r'.val + 1 : ℕ) : ℝ)))) =
        min (L / (2 * ε * Optimization.carmonLipschitz 1))
          (Real.sqrt (L_h / (2 * ε * Optimization.carmonLipschitz 2))) := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    simp_rw [huniv]
    rw [Finset.inf'_insert (Finset.singleton_nonempty 1), Finset.inf'_singleton]
    simp only [Fin.val_zero, zero_add, Nat.cast_one, div_one, Real.rpow_one,
      Matrix.cons_val_zero, Fin.val_one, Nat.reduceAdd, Nat.cast_ofNat, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [← Real.sqrt_eq_rpow]
  rw [h1, h2]

/-- **Second-Order Specialization (`\label{eq:lower_bound_second_order}`, `main.tex:457-462`)**:
Specializing `lower_bound_complexity` to `q = 2`, `L_seq = ![L, L_h]`, and `σ_seq = ![σ, σ_h]`
recovers the exact 3-term minimum
`min (Δ * σ_h / ε^2 * (σ / ε)^{1/(p-1)}) (min (Δ * L * σ / ε^3 * (σ / ε)^{1/(p-1)})
(Δ * √L_h * σ / ε^{5/2} * (σ / ε)^{1/(p-1)}))`. -/
theorem lower_bound_second_order {p Δ ε L L_h σ σ_h : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hΔ : 0 < Δ) (hε : 0 < ε) (hL : 0 < L) (hLh : 0 < L_h) (hσ : 0 < σ) (hσh : 0 < σ_h)
    (hρ_le : lowerBoundProb p σ ε ≤ 1)
    (hT_ge : 3 ≤ lowerBoundDim 2 Δ ε ![L, L_h] ![σ, σ_h]) :
    let d := lowerBoundDim 2 Δ ε ![L, L_h] ![σ, σ_h]
    ∃ (F_star : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (ν : Measure Bool)
      (O : StochasticHighOrderOracle d 2 Bool),
      IsProbabilityMeasure ν ∧
        InSmoothClass 2 Δ ![L, L_h] F_star F ∧
        InOracleClass ν F p ![σ, σ_h] O ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ : ℕ → Ω → Bool) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
          (∀ i : ℕ, Measurable (ξ i)) →
          iIndepFun ξ P →
          (∀ i : ℕ, Measure.map (ξ i) P = ν) →
          HasZeroRespectingIterates P O x ξ →
          ∀ t : ℕ,
            (t : ℝ) ≤ lowerBoundConst 2 p *
                min (Δ * σ_h / ε ^ 2 * (σ / ε) ^ (1 / (p - 1)))
                  (min (Δ * L * σ / ε ^ 3 * (σ / ε) ^ (1 / (p - 1)))
                    (Δ * Real.sqrt L_h * σ / ε ^ (5 / 2 : ℝ) * (σ / ε) ^ (1 / (p - 1)))) →
              1 / 2 ≤ P.real {ω : Ω | ∀ i ≤ t, ε < ‖gradient F (x i ω)‖} ∧
                (Integrable (fun ω ↦ ‖gradient F (x t ω)‖) P →
                  ε ≤ ∫ ω, ‖gradient F (x t ω)‖ ∂P) := by
  have hL_pos : ∀ r : Fin 2, 0 < (![L, L_h] : Fin 2 → ℝ) r := fun r ↦ by
    fin_cases r <;> assumption
  have hσ_pos : ∀ r : Fin 2, 0 < (![σ, σ_h] : Fin 2 → ℝ) r := fun r ↦ by
    fin_cases r <;> assumption
  obtain ⟨_, _, _, _, F_star, F, ν, O, hν, hSmooth, hOracle, hMain⟩ :=
    lower_bound_complexity (q := 2) (by norm_num) hp₁ hp₂ hΔ hε hL_pos hσ_pos
      (by simpa using hρ_le) hT_ge
  refine ⟨F_star, F, ν, O, hν, hSmooth, hOracle, fun P hP ξ x hξm hξi hξl hx t ht ↦ ?_⟩
  have hrpow_split : (σ / ε) ^ (p / (p - 1)) = (σ / ε) * (σ / ε) ^ (1 / (p - 1)) := by
    rw [show p / (p - 1) = 1 + 1 / (p - 1) by
        field_simp [(sub_pos.mpr hp₁).ne']; ring,
      Real.rpow_add (div_pos hσ hε), Real.rpow_one]
  have heps52 : ε ^ (5 / 2 : ℝ) = ε ^ 2 * Real.sqrt ε := by
    rw [Real.sqrt_eq_rpow, show (ε ^ 2 : ℝ) = ε ^ (2 : ℝ) by norm_num, ← Real.rpow_add hε]
    congr 1; norm_num
  have hsqrt_div : Real.sqrt (L_h / ε) = Real.sqrt L_h / Real.sqrt ε :=
    Real.sqrt_div hLh.le ε
  have hscale_eq :
      (Δ / ε) * (σ / ε) ^ (p / (p - 1)) * lowerBoundRawScale 2 ε ![L, L_h] ![σ, σ_h] =
        min (Δ * σ_h / ε ^ 2 * (σ / ε) ^ (1 / (p - 1)))
          (min (Δ * L * σ / ε ^ 3 * (σ / ε) ^ (1 / (p - 1)))
            (Δ * Real.sqrt L_h * σ / ε ^ (5 / 2 : ℝ) * (σ / ε) ^ (1 / (p - 1)))) := by
    rw [lowerBoundRawScale_two, hrpow_split, hsqrt_div,
      mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
    congr 1
    · field_simp [hε.ne', hσ.ne']
    · congr 1
      · field_simp [hε.ne', hσ.ne']
      · rw [heps52]
        field_simp [hε.ne', hσ.ne', (Real.sqrt_pos.mpr hε).ne']
  have ht' : (t : ℝ) ≤ lowerBoundConst 2 p * (Δ / ε) *
      ((![σ, σ_h] : Fin 2 → ℝ) ⟨0, by norm_num⟩ / ε) ^ (p / (p - 1)) *
      lowerBoundRawScale 2 ε ![L, L_h] ![σ, σ_h] := by
    calc (t : ℝ) ≤ lowerBoundConst 2 p * _ := ht
      _ = lowerBoundConst 2 p * ((Δ / ε) * (σ / ε) ^ (p / (p - 1)) *
            lowerBoundRawScale 2 ε ![L, L_h] ![σ, σ_h]) := by rw [hscale_eq]
      _ = lowerBoundConst 2 p * (Δ / ε) *
            ((![σ, σ_h] : Fin 2 → ℝ) ⟨0, by norm_num⟩ / ε) ^ (p / (p - 1)) *
            lowerBoundRawScale 2 ε ![L, L_h] ![σ, σ_h] := by simp [mul_assoc]
  exact hMain P ξ x hξm hξi hξl hx t ht'

/-- Joint intended-domain non-vacuity witness for `lower_bound_second_order` and
`lower_bound_complexity` (`q = 2`, `p = 2`, `d ≥ 3`, concrete `ProbabilityTheory.exists_iid`
probability space and zero-respecting iterate sequence). -/
theorem lower_bound_witness :
    let L := Optimization.carmonLipschitz 1
    let L_h := Optimization.carmonLipschitz 2
    let σ_h := Optimization.carmonLipschitz 1
    let d := lowerBoundDim 2 1000 (1 / 200) ![L, L_h] ![1, σ_h]
    3 ≤ d ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (F_star : ℝ)
        (F : EuclideanSpace ℝ (Fin d) → ℝ) (ν : Measure Bool)
        (O : StochasticHighOrderOracle d 2 Bool) (ξ : ℕ → Ω → Bool)
        (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧
          InSmoothClass 2 1000 ![L, L_h] F_star F ∧
          InOracleClass ν F 2 ![1, σ_h] O ∧
          HasZeroRespectingIterates P O x ξ ∧
          (1 / 2 : ℝ) ≤ P.real {ω : Ω | ∀ i ≤ 0, (1 / 200 : ℝ) < ‖gradient F (x i ω)‖} ∧
          (1 / 200 : ℝ) ≤ ∫ ω, ‖gradient F (x 0 ω)‖ ∂P := by
  intro L L_h σ_h d
  have hL : 0 < L := carmon_func_lipschitz_pos 1
  have hLh : 0 < L_h := carmon_func_lipschitz_pos 2
  have hσh : 0 < σ_h := carmon_func_lipschitz_pos 1
  have hL' : Optimization.carmonLipschitz 1 ≠ 0 := hL.ne'
  have hLh' : Optimization.carmonLipschitz 2 ≠ 0 := hLh.ne'
  have hβ_eq : lowerBoundBeta 2 (1 / 200) ![L, L_h] ![1, σ_h] = 10 := by
    rw [lowerBoundBeta_two]
    have h1 : 23 * σ_h / (Optimization.carmonLipschitz 1 * 1) = 23 := by
      dsimp only [σ_h]; field_simp [hL']
    have h2 : L / (2 * (1 / 200 : ℝ) * Optimization.carmonLipschitz 1) = 100 := by
      dsimp only [L]; field_simp [hL']; norm_num
    have h3 : Real.sqrt (L_h / (2 * (1 / 200 : ℝ) * Optimization.carmonLipschitz 2)) = 10 := by
      dsimp only [L_h]
      rw [show Optimization.carmonLipschitz 2 /
          (2 * (1 / 200 : ℝ) * Optimization.carmonLipschitz 2) = 100 by
        field_simp [hLh']; norm_num,
        show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h1, h2, h3]
    norm_num
  have hρ : lowerBoundProb 2 1 (1 / 200) ≤ 1 := by
    rw [lowerBoundProb_def]
    norm_num
  have hT : 3 ≤ d := by
    dsimp only [d]
    rw [lowerBoundDim_def, hβ_eq]
    exact Nat.le_floor (by norm_num)
  obtain ⟨F_star, F, ν, O, hν, hSmooth, hOracle, hMain⟩ :=
    lower_bound_second_order (p := 2) (Δ := 1000) (ε := 1 / 200) (L := L) (L_h := L_h)
      (σ := 1) (σ_h := σ_h) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hL hLh (by norm_num) hσh hρ hT
  have : IsProbabilityMeasure ν := hν
  obtain ⟨Ω, mΩ, P, ξ, hξ_meas, hξ_law, hξ_indep, hP⟩ := ProbabilityTheory.exists_iid ℕ ν
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ 0
  have hx : HasZeroRespectingIterates P O x ξ := by
    refine ae_of_all P fun ω t i hi ↦ False.elim (hi (by simp [x]))
  have ht0 : ((0 : ℕ) : ℝ) ≤ lowerBoundConst 2 2 *
      min (1000 * σ_h / (1 / 200 : ℝ) ^ 2 * ((1 : ℝ) / (1 / 200)) ^ (1 / ((2 : ℝ) - 1)))
        (min (1000 * L * 1 / (1 / 200 : ℝ) ^ 3 * ((1 : ℝ) / (1 / 200)) ^ (1 / ((2 : ℝ) - 1)))
          (1000 * Real.sqrt L_h * 1 / (1 / 200 : ℝ) ^ (5 / 2 : ℝ) *
            ((1 : ℝ) / (1 / 200)) ^ (1 / ((2 : ℝ) - 1)))) := by
    rw [Nat.cast_zero]
    have hc := (lowerBoundConst_pos (q := 2) (by norm_num) 2).le
    refine mul_nonneg hc (le_min ?_ (le_min ?_ ?_)) <;> positivity
  have hres := hMain P ξ x hξ_meas hξ_indep (fun i ↦ (hξ_law i).map_eq) hx 0 ht0
  exact ⟨hT, Ω, mΩ, P, F_star, F, ν, O, ξ, x, hP, hν, hSmooth, hOracle, hx, hres.1,
    hres.2 (by dsimp only [x]; exact integrable_const _)⟩

end MainLowerBounds

end Papers.arxiv_2510_10690

end
