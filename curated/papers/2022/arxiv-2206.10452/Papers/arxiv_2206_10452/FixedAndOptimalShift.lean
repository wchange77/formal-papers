module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Peter Richtárik, "Shifted
   Compression Framework: Generalizations and Improvements", arXiv:2206.10452 (v1),
   https://arxiv.org/abs/2206.10452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2206_10452.MetaAlgorithm

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.Independence.Integration

/-!
# Fixed and Optimal Shifts (`DCGD` with Fixed Shifts and `DCGD-STAR`)

Formalization of Theorems 1 and 2 from Shulgin and Richtárik, *Shifted Compression Framework:
Generalizations and Improvements* (`arXiv:2206.10452v1`), proved under standard Lean axioms.

## Main declarations

- **Auxiliary bounds**: `strongConvex_le_isLSmooth`, `maxParam_mul_const`, `const_mul_maxParam`,
  `maxParam_div_const`, `mul_maxParam_div` (all in `Papers.arxiv_2206_10452`).
- **Theorem 1 (`DCGD` with fixed shifts)**: `dcgdFixedTraj`,
  `integral_norm_dcgdShiftStep_sub_sq_le_fixed`, `dcgdFixedShift_convergence`,
  `dcgdFixedShift_interpolation`.
- **Theorem 2 (`DCGD-STAR`)**: `dcgdStarShift`, `dcgdStarStep`, `dcgdStarTraj`,
  `memLp_dcgdStarEstimator`, `integral_dcgdStarEstimator`,
  `integral_norm_dcgdStarEstimator_sub_grad_sq_le`, `dcgdStarShift_convergence`,
  `dcgdStarShift_zero_eq`, `dcgdStarShift_zero_compressor`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2206.10452v1`):
- `\label{eq:fixed_shift}`, `\label{eq:fixed_shift_res}`
  (`arxiv.tex:343-363`, `791-850`): `dcgdFixedTraj`,
  `integral_norm_dcgdShiftStep_sub_sq_le_fixed`, `dcgdFixedShift_convergence`,
  `dcgdFixedShift_interpolation`.
- `\label{eq:opt_shift}`,
  `\label{eq:optimal_var}` (`arxiv.tex:366-385`, `852-935`): `dcgdStarShift`, `dcgdStarStep`,
  `dcgdStarTraj`, `integral_norm_dcgdStarEstimator_sub_grad_sq_le`,
  `dcgdStarShift_convergence`, `dcgdStarShift_zero_eq`, `dcgdStarShift_zero_compressor`.

## Formalization Notes

In `arxiv.tex:373` (Theorem 2), the statement prints $\mathcal{C}_i \in \mathbb{U}(\delta_i)$ as a
typographical slip for contractive $\mathcal{C}_i \in \mathbb{B}(\delta_i)$ (Table 2,
`arxiv.tex:315`, and the proof at `arxiv.tex:877`). At `arxiv.tex:849`, the Appendix proof of
Theorem 1 cites Theorem 3 instead of Theorem 1.
-/

public section

open MeasureTheory ProbabilityTheory Optimization Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2206_10452

/-! ### Auxiliary Bounds: Strong Convexity vs. Smoothness and `maxParam` Scaling -/

section Helpers

/-- On a nontrivial real Hilbert space, any $\mu$-strongly convex and $L$-smooth function satisfies
$\mu \le L$. -/
theorem strongConvex_le_isLSmooth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nontrivial H] {μ L : ℝ} {f : H → ℝ}
    (hf_sc : StrongConvexOn univ μ f) (hf_smooth : IsLSmooth L f) : μ ≤ L := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hlow := (isStronglyConvex_iff_tangent_le hf_smooth.differentiable).mp hf_sc x 0
  have hup := hf_smooth.quad_upper x 0
  have hpos : 0 < ‖x - 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hmul : μ / 2 * ‖x - 0‖ ^ 2 ≤ L / 2 * ‖x - 0‖ ^ 2 := by linarith
  linarith [le_of_mul_le_mul_right hmul hpos]

/-- Scaling `maxParam` on the right by a nonnegative scalar $c \ge 0$. -/
theorem maxParam_mul_const {n : ℕ} [NeZero n] (v : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    maxParam v * c = maxParam (fun i ↦ v i * c) := by
  refine le_antisymm ?_ ?_
  · rcases hc.eq_or_lt with rfl | hc_pos
    · simpa only [mul_zero] using maxParam_nonneg fun _ ↦ le_rfl
    · rw [← le_div_iff₀ hc_pos, maxParam_le_iff]
      exact fun i ↦ (le_div_iff₀ hc_pos).mpr (le_maxParam (fun j ↦ v j * c) i)
  · rw [maxParam_le_iff]
    exact fun i ↦ mul_le_mul_of_nonneg_right (le_maxParam v i) hc

/-- Scaling `maxParam` on the left by a nonnegative scalar $c \ge 0$. -/
theorem const_mul_maxParam {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 ≤ c) (v : Fin n → ℝ) :
    c * maxParam v = maxParam (fun i ↦ c * v i) := by
  simpa only [mul_comm] using maxParam_mul_const v hc

/-- Dividing `maxParam` by a nonnegative scalar $c \ge 0$. -/
theorem maxParam_div_const {n : ℕ} [NeZero n] (v : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    maxParam v / c = maxParam (fun i ↦ v i / c) := by
  simp only [div_eq_mul_inv]
  exact maxParam_mul_const v (inv_nonneg.mpr hc)

/-- Combined nonnegative scaling and division of `maxParam`:
$a \max_i v_i / c = \max_i (a v_i / c)$ for $a \ge 0$, $c \ge 0$. -/
theorem mul_maxParam_div {n : ℕ} [NeZero n] (v : Fin n → ℝ) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) : a * maxParam v / c = maxParam (fun i ↦ a * v i / c) := by
  rw [const_mul_maxParam ha v, maxParam_div_const _ hc]

end Helpers

/-! ### Theorem 1: `DCGD` with Fixed Shifts -/

section FixedShift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Stochastic iterate trajectory $\{x^k\}_{k \ge 0}$ of `DCGD` with fixed shifts
`h : Fin n → H` (`\label{eq:fixed_shift}`, Algorithm 1). -/
noncomputable def dcgdFixedTraj {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (γ : ℝ) (h : Fin n → H) (x₀ : H) :
    ℕ → (ℕ → ∀ i, Ξ i) → H :=
  iidTraj (fun x ξ ↦ dcgdShiftStep Q f γ h ξ x) x₀

theorem dcgdFixedTraj_def {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (γ : ℝ) (h : Fin n → H) (x₀ : H) :
    dcgdFixedTraj Q f γ h x₀ = iidTraj (fun x ξ ↦ dcgdShiftStep Q f γ h ξ x) x₀ := by rfl

@[simp, grind =]
theorem dcgdFixedTraj_zero {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (γ : ℝ) (h : Fin n → H) (x₀ : H)
    (ω' : ℕ → ∀ i, Ξ i) : dcgdFixedTraj Q f γ h x₀ 0 ω' = x₀ := by
  rw [dcgdFixedTraj_def, iidTraj_zero]

@[simp, grind =]
theorem dcgdFixedTraj_succ {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (γ : ℝ) (h : Fin n → H) (x₀ : H)
    (k : ℕ) (ω' : ℕ → ∀ i, Ξ i) :
    dcgdFixedTraj Q f γ h x₀ (k + 1) ω' =
      dcgdShiftStep Q f γ h (ω' k) (dcgdFixedTraj Q f γ h x₀ k ω') := by
  rw [dcgdFixedTraj_def, iidTraj_succ]

private lemma measurable_dcgdFixedStep {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {Q : ∀ i, Ξ i → H → H} (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i)))
    {f : Fin n → H → ℝ} {L : Fin n → ℝ}
    (hconv : ∀ i, ConvexOn ℝ univ (f i)) (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (γ : ℝ) (h : Fin n → H) :
    Measurable (Function.uncurry fun (x : H) (ξ : ∀ i, Ξ i) ↦ dcgdShiftStep Q f γ h ξ x) := by
  have heq : Function.uncurry (fun (x : H) (ξ : ∀ i, Ξ i) ↦ dcgdShiftStep Q f γ h ξ x) =
      fun p : H × (∀ i, Ξ i) ↦ p.1 - γ • ((n : ℝ)⁻¹ • ∑ i : Fin n,
        (h i + Q i (p.2 i) (gradient (f i) p.1 - h i))) := by
    ext ⟨x, ξ⟩; simp [Function.uncurry, dcgdShiftStep_apply, dcgdShiftEstimator_apply]
  rw [heq]
  refine measurable_fst.sub (Measurable.const_smul ?_ γ)
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_smul (n : ℝ)⁻¹
  have hgrad : Measurable (fun p : H × (∀ j, Ξ j) ↦ gradient (f i) p.1 - h i) :=
    (((hsmooth i).continuous_gradient (hconv i)).sub continuous_const).measurable.comp
      measurable_fst
  exact measurable_const.add
    ((hQ_meas i).comp (((measurable_pi_apply i).comp measurable_snd).prodMk hgrad))

/-- Deterministic one-step conditional expectation bound for `DCGD` with fixed shifts `h`
(`arxiv.tex:791-850`). -/
theorem integral_norm_dcgdShiftStep_sub_sq_le_fixed {n : ℕ} [NeZero n]
    {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    {Q : ∀ i, Ξ i → H → H} {ω L : Fin n → ℝ} {Lf μ γ : ℝ}
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) (ω i)) (hω : ∀ i, 0 ≤ ω i)
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i)) (hf_smooth : IsLSmooth Lf (TauCeti.finiteSumObj f))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ (Lf + 2 * maxParam (fun i ↦ L i * ω i / (n : ℝ)))⁻¹)
    (h : Fin n → H) (x : H) :
    ∫ ξ, ‖dcgdShiftStep Q f γ h ξ x - xStar‖ ^ 2 ∂(Measure.pi μP) ≤
      (1 - γ * μ) * ‖x - xStar‖ ^ 2 +
        2 * γ ^ 2 / (n : ℝ) ^ 2 * ∑ i : Fin n, ω i * ‖h i - gradient (f i) xStar‖ ^ 2 := by
  have hdf : ∀ i, Differentiable ℝ (f i) := fun i ↦ (hsmooth i).differentiable
  have hstep := integral_norm_dcgdShiftStep_sub_sq_le hQ hdf hf_sc hγ0 hxStar h x
  have hest := integral_norm_dcgdShiftEstimator_sub_opt_sq_le hQ hω hconv hsmooth hf_smooth h
    x xStar
  have hmax_eq : 2 / (n : ℝ) * maxParam (fun i ↦ ω i * L i) + Lf =
      Lf + 2 * maxParam (fun i ↦ L i * ω i / (n : ℝ)) := by
    have hdiv : maxParam (fun i ↦ ω i * L i) / (n : ℝ) =
        maxParam (fun i ↦ L i * ω i / (n : ℝ)) := by
      rw [maxParam_div_const _ (Nat.cast_nonneg n)]
      exact congrArg maxParam (funext fun i ↦ by ring)
    rw [← hdiv]; ring
  set M : ℝ := Lf + 2 * maxParam (fun i ↦ L i * ω i / (n : ℝ))
  have hM_nn : 0 ≤ M := by
    have hmax_nn := maxParam_nonneg fun i ↦
      div_nonneg (mul_nonneg (hsmooth i).nonneg (hω i)) (Nat.cast_nonneg n)
    linarith [hf_smooth.nonneg]
  have hγM : γ * M ≤ 1 :=
    (mul_le_mul_of_nonneg_right hγ hM_nn).trans (by by_cases h0 : M = 0 <;> simp [h0])
  have hbreg_nn := bregmanDivergence_nonneg_of_convexOn (TauCeti.convexOn_finiteSumObj hconv)
    (differentiable_finiteSumObj hdf) x xStar
  have hdrop : 0 ≤ 2 * γ * (1 - γ * M) * bregmanDivergence (TauCeti.finiteSumObj f) x xStar :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hγM)) hbreg_nn
  have halg : 2 * γ * bregmanDivergence (TauCeti.finiteSumObj f) x xStar -
      γ ^ 2 * (2 * M * bregmanDivergence (TauCeti.finiteSumObj f) x xStar) =
      2 * γ * (1 - γ * M) * bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by ring
  rw [hmax_eq] at hest
  have hγ2 := mul_le_mul_of_nonneg_left hest (sq_nonneg γ)
  have hγ2_exp : γ ^ 2 * (2 * M * bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        2 / (n : ℝ) ^ 2 * ∑ i : Fin n, ω i * ‖h i - gradient (f i) xStar‖ ^ 2) =
      γ ^ 2 * (2 * M * bregmanDivergence (TauCeti.finiteSumObj f) x xStar) +
        2 * γ ^ 2 / (n : ℝ) ^ 2 * ∑ i : Fin n, ω i * ‖h i - gradient (f i) xStar‖ ^ 2 := by
    ring
  linarith

/-- **Theorem 1**: convergence of `DCGD`
with fixed shifts $h_i^k \equiv h_i$ to a neighborhood of $x^\star$ at linear rate
$(1 - \gamma\mu)^k$. -/
theorem dcgdFixedShift_convergence {n : ℕ} [NeZero n] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    {Q : ∀ i, Ξ i → H → H} (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i)))
    {ω L : Fin n → ℝ} {Lf μ γ : ℝ}
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) (ω i))
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i)) (hf_smooth : IsLSmooth Lf (TauCeti.finiteSumObj f))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (hμ : 0 < μ) (hγ_pos : 0 < γ)
    (hγ : γ ≤ (Lf + 2 * maxParam (fun i ↦ L i * ω i / (n : ℝ)))⁻¹)
    (h : Fin n → H) (x₀ : H) (k : ℕ) :
    (∀ m : ℕ, Integrable (fun ω' ↦ ‖dcgdFixedTraj Q f γ h x₀ m ω' - xStar‖ ^ 2)
      (Measure.infinitePi fun _ ↦ Measure.pi μP)) ∧
    ∫ ω', ‖dcgdFixedTraj Q f γ h x₀ k ω' - xStar‖ ^ 2
        ∂(Measure.infinitePi fun _ ↦ Measure.pi μP) ≤
      (1 - γ * μ) ^ k * ‖x₀ - xStar‖ ^ 2 +
        (2 * γ / μ) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (ω i / (n : ℝ)) * ‖gradient (f i) xStar - h i‖ ^ 2) := by
  have hω : ∀ i, 0 ≤ ω i := fun i ↦ (hQ i).nonneg
  have hstep_meas := measurable_dcgdFixedStep hQ_meas hconv hsmooth γ h
  have hΦ_meas : Measurable (fun x : H ↦ ‖x - xStar‖ ^ 2) :=
    ((continuous_id.sub continuous_const).norm.pow 2).measurable
  have hstep_int : ∀ x : H,
      Integrable (fun ξ ↦ ‖dcgdShiftStep Q f γ h ξ x - xStar‖ ^ 2) (Measure.pi μP) := fun x ↦ by
    have hmem : MemLp (fun ξ ↦ dcgdShiftStep Q f γ h ξ x - xStar) 2 (Measure.pi μP) := by
      have heq : (fun ξ ↦ dcgdShiftStep Q f γ h ξ x - xStar) =
          fun ξ ↦ (x - xStar) - γ • dcgdShiftEstimator Q f h ξ x := by
        ext ξ; rw [dcgdShiftStep_apply]; abel
      rw [heq]
      exact (memLp_const (x - xStar)).sub ((memLp_dcgdShiftEstimator hQ f h x).const_smul γ)
    exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  set B : ℝ := 2 * γ ^ 2 / (n : ℝ) ^ 2 * ∑ i : Fin n, ω i * ‖h i - gradient (f i) xStar‖ ^ 2
  have htraj := integrable_and_integral_iidTraj_le hstep_meas x₀ hΦ_meas (fun _ ↦ sq_nonneg _)
    hstep_int fun x ↦ integral_norm_dcgdShiftStep_sub_sq_le_fixed hQ hω hconv hsmooth hf_smooth
      hf_sc hxStar hγ_pos.le hγ h x
  refine ⟨fun m ↦ by simpa only [← dcgdFixedTraj_def] using htraj.1 m, ?_⟩
  have hmax_nn := maxParam_nonneg fun i ↦
    div_nonneg (mul_nonneg (hsmooth i).nonneg (hω i)) (Nat.cast_nonneg n)
  set M : ℝ := Lf + 2 * maxParam (fun i ↦ L i * ω i / (n : ℝ))
  have hM_nn : 0 ≤ M := by linarith [hf_smooth.nonneg]
  have hμM : μ ≤ M := (strongConvex_le_isLSmooth hf_sc hf_smooth).trans (by linarith)
  have hM_pos : 0 < M := lt_of_lt_of_le hμ hμM
  have hγM : γ * M ≤ 1 :=
    (mul_le_mul_of_nonneg_right hγ hM_nn).trans_eq (inv_mul_cancel₀ hM_pos.ne')
  have hc1 : γ * μ ≤ 1 := (mul_le_mul_of_nonneg_left hμM hγ_pos.le).trans hγM
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω i) (sq_nonneg _))
  have htraj2 : ∀ m : ℕ,
      ∫ ω', ‖dcgdFixedTraj Q f γ h x₀ (m + 1) ω' - xStar‖ ^ 2
          ∂(Measure.infinitePi fun _ ↦ Measure.pi μP) ≤
        (1 - γ * μ) * ∫ ω', ‖dcgdFixedTraj Q f γ h x₀ m ω' - xStar‖ ^ 2
          ∂(Measure.infinitePi fun _ ↦ Measure.pi μP) + B :=
    fun m ↦ by simpa only [← dcgdFixedTraj_def] using htraj.2 m
  have hunroll := linear_recursion_unroll
    (a := fun m ↦ ∫ ω', ‖dcgdFixedTraj Q f γ h x₀ m ω' - xStar‖ ^ 2
      ∂(Measure.infinitePi fun _ ↦ Measure.pi μP)) (mul_pos hγ_pos hμ) hc1 hB_nn htraj2 k
  have hinit : ∫ ω', ‖dcgdFixedTraj Q f γ h x₀ 0 ω' - xStar‖ ^ 2
      ∂(Measure.infinitePi fun _ ↦ Measure.pi μP) = ‖x₀ - xStar‖ ^ 2 := by
    simp only [dcgdFixedTraj_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hB_eq : B / (γ * μ) =
      (2 * γ / μ) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (ω i / (n : ℝ)) * ‖gradient (f i) xStar - h i‖ ^ 2) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hsum_eq : ∑ i : Fin n, ω i * ‖h i - gradient (f i) xStar‖ ^ 2 =
        (n : ℝ) * ∑ i : Fin n, (ω i / (n : ℝ)) * ‖gradient (f i) xStar - h i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_sub_rev (h i)]; field_simp [hn_pos.ne']
    dsimp only [B]; rw [hsum_eq]; field_simp [hγ_pos.ne', hμ.ne', hn_pos.ne']
  rwa [hinit, hB_eq] at hunroll

/-- Interpolation/overparameterized corollary (`arxiv.tex:362`): if $\nabla f_i(x^\star) = 0$
for every worker $i$ and the fixed shifts vanish ($h = 0$), `DCGD` converges linearly to the exact
solution $x^\star$. -/
theorem dcgdFixedShift_interpolation {n : ℕ} [NeZero n] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    {Q : ∀ i, Ξ i → H → H} (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i)))
    {ω L : Fin n → ℝ} {Lf μ γ : ℝ}
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) (ω i))
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i)) (hf_smooth : IsLSmooth Lf (TauCeti.finiteSumObj f))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (h_interp : ∀ i, gradient (f i) xStar = 0)
    (hμ : 0 < μ) (hγ_pos : 0 < γ)
    (hγ : γ ≤ (Lf + 2 * maxParam (fun i ↦ L i * ω i / (n : ℝ)))⁻¹)
    (x₀ : H) (k : ℕ) :
    (∀ m : ℕ, Integrable (fun ω' ↦ ‖dcgdFixedTraj Q f γ 0 x₀ m ω' - xStar‖ ^ 2)
      (Measure.infinitePi fun _ ↦ Measure.pi μP)) ∧
    ∫ ω', ‖dcgdFixedTraj Q f γ 0 x₀ k ω' - xStar‖ ^ 2
        ∂(Measure.infinitePi fun _ ↦ Measure.pi μP) ≤
      (1 - γ * μ) ^ k * ‖x₀ - xStar‖ ^ 2 := by
  have hmain := dcgdFixedShift_convergence hQ_meas hQ hconv hsmooth hf_smooth hf_sc hxStar
    hμ hγ_pos hγ 0 x₀ k
  exact ⟨hmain.1, by simpa [h_interp] using hmain.2⟩

end FixedShift

/-! ### Theorem 2: `DCGD-STAR` -/

section OptimalShift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Optimal structured shift $h_i(x) = \nabla f_i(x^\star) + \mathcal{C}_i(\nabla f_i(x) -
\nabla f_i(x^\star))$ used in `DCGD-STAR`. -/
noncomputable def dcgdStarShift {n : ℕ} {ΞC : Fin n → Type*}
    (C : ∀ i, ΞC i → H → H) (f : Fin n → H → ℝ) (xStar : H) (ξC : ∀ i, ΞC i) (x : H) :
    Fin n → H :=
  fun i ↦ gradient (f i) xStar + C i (ξC i) (gradient (f i) x - gradient (f i) xStar)

theorem dcgdStarShift_def {n : ℕ} {ΞC : Fin n → Type*}
    (C : ∀ i, ΞC i → H → H) (f : Fin n → H → ℝ) (xStar : H) (ξC : ∀ i, ΞC i) (x : H) :
    dcgdStarShift C f xStar ξC x =
      fun i ↦ gradient (f i) xStar + C i (ξC i) (gradient (f i) x - gradient (f i) xStar) := by
  rfl

@[simp, grind =]
theorem dcgdStarShift_apply {n : ℕ} {ΞC : Fin n → Type*}
    (C : ∀ i, ΞC i → H → H) (f : Fin n → H → ℝ) (xStar : H) (ξC : ∀ i, ΞC i) (x : H)
    (i : Fin n) : dcgdStarShift C f xStar ξC x i =
      gradient (f i) xStar + C i (ξC i) (gradient (f i) x - gradient (f i) xStar) := by rfl

/-- One step of `DCGD-STAR` (`\label{eq:opt_shift}`, Theorem 2) with independent shift noise
`ξ.1` and unbiased gradient-compression noise `ξ.2`. -/
noncomputable def dcgdStarStep {n : ℕ} {ΞC ΞQ : Fin n → Type*}
    (Q : ∀ i, ΞQ i → H → H) (C : ∀ i, ΞC i → H → H) (f : Fin n → H → ℝ) (γ : ℝ)
    (xStar : H) (ξ : (∀ i, ΞC i) × (∀ i, ΞQ i)) (x : H) : H :=
  dcgdShiftStep Q f γ (dcgdStarShift C f xStar ξ.1 x) ξ.2 x

theorem dcgdStarStep_def {n : ℕ} {ΞC ΞQ : Fin n → Type*}
    (Q : ∀ i, ΞQ i → H → H) (C : ∀ i, ΞC i → H → H) (f : Fin n → H → ℝ) (γ : ℝ)
    (xStar : H) (ξ : (∀ i, ΞC i) × (∀ i, ΞQ i)) (x : H) :
    dcgdStarStep Q C f γ xStar ξ x =
      dcgdShiftStep Q f γ (dcgdStarShift C f xStar ξ.1 x) ξ.2 x := by rfl

@[simp, grind =]
theorem dcgdStarStep_apply {n : ℕ} {ΞC ΞQ : Fin n → Type*}
    (Q : ∀ i, ΞQ i → H → H) (C : ∀ i, ΞC i → H → H) (f : Fin n → H → ℝ) (γ : ℝ)
    (xStar : H) (ξ : (∀ i, ΞC i) × (∀ i, ΞQ i)) (x : H) :
    dcgdStarStep Q C f γ xStar ξ x =
      dcgdShiftStep Q f γ (dcgdStarShift C f xStar ξ.1 x) ξ.2 x := by rfl

/-- Stochastic iterate trajectory $\{x^k\}_{k \ge 0}$ generated by `DCGD-STAR`. -/
noncomputable def dcgdStarTraj {n : ℕ} {ΞC ΞQ : Fin n → Type*}
    (Q : ∀ i, ΞQ i → H → H) (C : ∀ i, ΞC i → H → H) (f : Fin n → H → ℝ) (γ : ℝ)
    (xStar x₀ : H) : ℕ → (ℕ → (∀ i, ΞC i) × (∀ i, ΞQ i)) → H :=
  iidTraj (fun x ξ ↦ dcgdStarStep Q C f γ xStar ξ x) x₀

theorem dcgdStarTraj_def {n : ℕ} {ΞC ΞQ : Fin n → Type*}
    (Q : ∀ i, ΞQ i → H → H) (C : ∀ i, ΞC i → H → H) (f : Fin n → H → ℝ) (γ : ℝ)
    (xStar x₀ : H) : dcgdStarTraj Q C f γ xStar x₀ =
      iidTraj (fun x ξ ↦ dcgdStarStep Q C f γ xStar ξ x) x₀ := by rfl

@[simp, grind =]
theorem dcgdStarTraj_zero {n : ℕ} {ΞC ΞQ : Fin n → Type*}
    (Q : ∀ i, ΞQ i → H → H) (C : ∀ i, ΞC i → H → H) (f : Fin n → H → ℝ) (γ : ℝ)
    (xStar x₀ : H) (ω' : ℕ → (∀ i, ΞC i) × (∀ i, ΞQ i)) :
    dcgdStarTraj Q C f γ xStar x₀ 0 ω' = x₀ := by rw [dcgdStarTraj_def, iidTraj_zero]

@[simp, grind =]
theorem dcgdStarTraj_succ {n : ℕ} {ΞC ΞQ : Fin n → Type*}
    (Q : ∀ i, ΞQ i → H → H) (C : ∀ i, ΞC i → H → H) (f : Fin n → H → ℝ) (γ : ℝ)
    (xStar x₀ : H) (k : ℕ) (ω' : ℕ → (∀ i, ΞC i) × (∀ i, ΞQ i)) :
    dcgdStarTraj Q C f γ xStar x₀ (k + 1) ω' =
      dcgdStarStep Q C f γ xStar (ω' k) (dcgdStarTraj Q C f γ xStar x₀ k ω') := by
  rw [dcgdStarTraj_def, iidTraj_succ]

section StarAnalysis

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {n : ℕ} {ΞC ΞQ : Fin n → Type*}
  [∀ i, MeasurableSpace (ΞC i)] [∀ i, MeasurableSpace (ΞQ i)]
  {νC : ∀ i, Measure (ΞC i)} {νQ : ∀ i, Measure (ΞQ i)}
  [∀ i, IsProbabilityMeasure (νC i)] [∀ i, IsProbabilityMeasure (νQ i)]

private lemma measurable_dcgdStarStep
    {Q : ∀ i, ΞQ i → H → H} {C : ∀ i, ΞC i → H → H}
    (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i)))
    (hC_meas : ∀ i, Measurable (Function.uncurry (C i)))
    {f : Fin n → H → ℝ} {L : Fin n → ℝ}
    (hconv : ∀ i, ConvexOn ℝ univ (f i)) (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (γ : ℝ) (xStar : H) :
    Measurable (Function.uncurry fun (x : H) (ξ : (∀ i, ΞC i) × (∀ i, ΞQ i)) ↦
      dcgdStarStep Q C f γ xStar ξ x) := by
  have heq : Function.uncurry (fun (x : H) (ξ : (∀ i, ΞC i) × (∀ i, ΞQ i)) ↦
        dcgdStarStep Q C f γ xStar ξ x) =
      fun p : H × ((∀ i, ΞC i) × (∀ i, ΞQ i)) ↦ p.1 - γ • ((n : ℝ)⁻¹ • ∑ i : Fin n,
        (dcgdStarShift C f xStar p.2.1 p.1 i +
          Q i (p.2.2 i) (gradient (f i) p.1 - dcgdStarShift C f xStar p.2.1 p.1 i))) := by
    ext ⟨x, ξ⟩
    simp [Function.uncurry, dcgdStarStep_apply, dcgdShiftStep_apply, dcgdShiftEstimator_apply]
  rw [heq]
  refine measurable_fst.sub (Measurable.const_smul ?_ γ)
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_smul (n : ℝ)⁻¹
  have hgrad : Measurable (fun p : H × ((∀ j, ΞC j) × (∀ j, ΞQ j)) ↦ gradient (f i) p.1) :=
    ((hsmooth i).continuous_gradient (hconv i)).measurable.comp measurable_fst
  have hshift : Measurable (fun p : H × ((∀ j, ΞC j) × (∀ j, ΞQ j)) ↦
      dcgdStarShift C f xStar p.2.1 p.1 i) :=
    measurable_const.add ((hC_meas i).comp
      (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk
        (hgrad.sub measurable_const)))
  have hq : Measurable (fun p : H × ((∀ j, ΞC j) × (∀ j, ΞQ j)) ↦
      Q i (p.2.2 i) (gradient (f i) p.1 - dcgdStarShift C f xStar p.2.1 p.1 i)) :=
    (hQ_meas i).comp (((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)).prodMk
      (hgrad.sub hshift))
  exact hshift.add hq

/-- Joint $L^2(\nu_C^{\otimes n} \otimes \nu_Q^{\otimes n})$ membership of the `DCGD-STAR`
gradient estimator at any fixed iterate $x$. -/
theorem memLp_dcgdStarEstimator {C : ∀ i, ΞC i → H → H} {Q : ∀ i, ΞQ i → H → H}
    (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i))) {δ ω : Fin n → ℝ}
    (hC : ∀ i, IsContractiveCompressor (C i) (νC i) (δ i))
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (νQ i) (ω i)) (f : Fin n → H → ℝ) (xStar x : H) :
    MemLp (fun ξ : (∀ i, ΞC i) × (∀ i, ΞQ i) ↦
        dcgdShiftEstimator Q f (dcgdStarShift C f xStar ξ.1 x) ξ.2 x)
      2 ((Measure.pi νC).prod (Measure.pi νQ)) := by
  have heq : (fun ξ : (∀ i, ΞC i) × (∀ i, ΞQ i) ↦
        dcgdShiftEstimator Q f (dcgdStarShift C f xStar ξ.1 x) ξ.2 x) =
      fun ξ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, (dcgdStarShift C f xStar ξ.1 x i +
        Q i (ξ.2 i) (gradient (f i) x - dcgdStarShift C f xStar ξ.1 x i)) :=
    funext fun ξ ↦ dcgdShiftEstimator_apply Q f (dcgdStarShift C f xStar ξ.1 x) ξ.2 x
  rw [heq]
  refine (memLp_finsetSum Finset.univ fun i _ ↦ ?_).const_smul (n : ℝ)⁻¹
  let u : H := gradient (f i) x - gradient (f i) xStar
  have hc : MemLp (fun ξC : ∀ j, ΞC j ↦ C i (ξC i) u) 2 (Measure.pi νC) :=
    ((hC i).memLp_apply u).comp_measurePreserving (measurePreserving_eval νC i)
  have hshift_pi : MemLp (fun ξC : ∀ j, ΞC j ↦ dcgdStarShift C f xStar ξC x i) 2
      (Measure.pi νC) := by
    have ha : MemLp (fun ξC : ∀ j, ΞC j ↦ gradient (f i) xStar + C i (ξC i) u) 2
        (Measure.pi νC) := (memLp_const (gradient (f i) xStar)).add hc
    exact ha
  have hq_single := (hQ i).memLp_prod_comp (hQ_meas i).stronglyMeasurable
    ((memLp_const (gradient (f i) x)).sub hshift_pi)
  have hmp : MeasurePreserving (Prod.map id (Function.eval i))
      ((Measure.pi νC).prod (Measure.pi νQ)) ((Measure.pi νC).prod (νQ i)) :=
    (MeasurePreserving.id (Measure.pi νC)).prod (measurePreserving_eval νQ i)
  exact (hshift_pi.comp_fst (Measure.pi νQ)).add (hq_single.comp_measurePreserving hmp)

/-- Unbiasedness of the `DCGD-STAR` gradient estimator on
$\nu_C^{\otimes n} \otimes \nu_Q^{\otimes n}$. -/
theorem integral_dcgdStarEstimator {C : ∀ i, ΞC i → H → H} {Q : ∀ i, ΞQ i → H → H}
    (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i))) {δ ω : Fin n → ℝ}
    (hC : ∀ i, IsContractiveCompressor (C i) (νC i) (δ i))
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (νQ i) (ω i))
    {f : Fin n → H → ℝ} (hf : ∀ i, Differentiable ℝ (f i)) (xStar x : H) :
    ∫ ξ, dcgdShiftEstimator Q f (dcgdStarShift C f xStar ξ.1 x) ξ.2 x
        ∂((Measure.pi νC).prod (Measure.pi νQ)) = gradient (TauCeti.finiteSumObj f) x := by
  have hint := (memLp_dcgdStarEstimator hQ_meas hC hQ f xStar x).integrable one_le_two
  rw [integral_prod _ hint]
  simp_rw [integral_dcgdShiftEstimator hQ hf]
  rw [integral_const, probReal_univ, one_smul]

/-- Variance bound for `DCGD-STAR` (`\label{eq:optimal_var}`, `arxiv.tex:863-886`):
$\mathbb{E}[\|g^k - \nabla f(x^k)\|^2] \le
\frac{2}{n} \max_i(\omega_i (1 - \delta_i) L_i) D_f(x^k, x^\star)$. -/
theorem integral_norm_dcgdStarEstimator_sub_grad_sq_le [NeZero n] [Nontrivial H]
    {C : ∀ i, ΞC i → H → H} {Q : ∀ i, ΞQ i → H → H}
    (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i))) {δ ω L : Fin n → ℝ}
    (hC : ∀ i, IsContractiveCompressor (C i) (νC i) (δ i))
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (νQ i) (ω i))
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i)) (xStar x : H) :
    ∫ ξ, ‖dcgdShiftEstimator Q f (dcgdStarShift C f xStar ξ.1 x) ξ.2 x -
        gradient (TauCeti.finiteSumObj f) x‖ ^ 2
        ∂((Measure.pi νC).prod (Measure.pi νQ)) ≤
      2 / (n : ℝ) * maxParam (fun i ↦ ω i * (1 - δ i) * L i) *
        bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hω : ∀ i, 0 ≤ ω i := fun i ↦ (hQ i).nonneg
  have hδ : ∀ i, δ i ≤ 1 := fun i ↦ (hC i).le_one
  have hdf : ∀ i, Differentiable ℝ (f i) := fun i ↦ (hsmooth i).differentiable
  have hmem_diff : MemLp (fun ξ : (∀ i, ΞC i) × (∀ i, ΞQ i) ↦
      dcgdShiftEstimator Q f (dcgdStarShift C f xStar ξ.1 x) ξ.2 x -
        gradient (TauCeti.finiteSumObj f) x) 2 ((Measure.pi νC).prod (Measure.pi νQ)) :=
    (memLp_dcgdStarEstimator hQ_meas hC hQ f xStar x).sub (memLp_const _)
  have hint_sq : Integrable (fun ξ : (∀ i, ΞC i) × (∀ i, ΞQ i) ↦
      ‖dcgdShiftEstimator Q f (dcgdStarShift C f xStar ξ.1 x) ξ.2 x -
        gradient (TauCeti.finiteSumObj f) x‖ ^ 2) ((Measure.pi νC).prod (Measure.pi νQ)) :=
    (memLp_two_iff_integrable_sq_norm hmem_diff.aestronglyMeasurable).mp hmem_diff
  let u : Fin n → H := fun i ↦ gradient (f i) x - gradient (f i) xStar
  have herr_int : ∀ i : Fin n,
      Integrable (fun ξC : ∀ j, ΞC j ↦ ‖C i (ξC i) (u i) - u i‖ ^ 2) (Measure.pi νC) := fun i ↦
    let hm := ((hC i).memLp_sub (u i)).comp_measurePreserving (measurePreserving_eval νC i)
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hrhs_int : Integrable (fun ξC : ∀ j, ΞC j ↦
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ω i * ‖C i (ξC i) (u i) - u i‖ ^ 2) (Measure.pi νC) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (herr_int i).const_mul (ω i)).const_mul _
  have hnorm_eq : ∀ (ξC : ∀ i, ΞC i) (i : Fin n),
      ‖gradient (f i) x - dcgdStarShift C f xStar ξC x i‖ ^ 2 = ‖C i (ξC i) (u i) - u i‖ ^ 2 :=
    fun ξC i ↦ by
      have hdiff : gradient (f i) x - dcgdStarShift C f xStar ξC x i = -(C i (ξC i) (u i) - u i) :=
        by simp only [dcgdStarShift_apply, u]; abel
      rw [hdiff, norm_neg]
  rw [integral_prod _ hint_sq]
  have hmono :
      ∫ ξC, (∫ ξQ, ‖dcgdShiftEstimator Q f (dcgdStarShift C f xStar ξC x) ξQ x -
            gradient (TauCeti.finiteSumObj f) x‖ ^ 2 ∂(Measure.pi νQ)) ∂(Measure.pi νC) ≤
        ∫ ξC, ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ω i * ‖C i (ξC i) (u i) - u i‖ ^ 2
          ∂(Measure.pi νC) := by
    refine integral_mono hint_sq.integral_prod_left hrhs_int fun ξC ↦ ?_
    simpa only [hnorm_eq ξC] using
      integral_norm_dcgdShiftEstimator_sub_grad_sq_le hQ hdf (dcgdStarShift C f xStar ξC x) x
  have hrhs_eval :
      ∫ ξC, ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ω i * ‖C i (ξC i) (u i) - u i‖ ^ 2 ∂(Measure.pi νC) =
        ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ω i * ∫ z, ‖C i z (u i) - u i‖ ^ 2 ∂(νC i) := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (herr_int i).const_mul (ω i)]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [integral_const_mul]
    exact congrArg (ω i * ·) (integral_comp_eval (f := fun z ↦ ‖C i z (u i) - u i‖ ^ 2)
      (((hC i).memLp_sub (u i)).aestronglyMeasurable.norm.pow 2))
  have hcontr :
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ω i * ∫ z, ‖C i z (u i) - u i‖ ^ 2 ∂(νC i) ≤
        ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ω i * ((1 - δ i) * ‖u i‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ((hC i).integral_norm_sub_sq_le (u i)) (hω i))
      (inv_nonneg.mpr (sq_nonneg _))
  have hbreg_sum :
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ω i * ((1 - δ i) * ‖u i‖ ^ 2) ≤
        2 / (n : ℝ) * maxParam (fun i ↦ ω i * (1 - δ i) * L i) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by
    have hpt : ∀ i : Fin n, ω i * ((1 - δ i) * ‖u i‖ ^ 2) ≤
        2 * maxParam (fun j ↦ ω j * (1 - δ j) * L j) * bregmanDivergence (f i) x xStar := by
      intro i
      have hsm := bregman_smooth_ineq (hconv i) (hsmooth i) x xStar
      have hbreg_nn := bregmanDivergence_nonneg_of_convexOn (hconv i) (hdf i) x xStar
      have hmax := le_maxParam (fun j ↦ ω j * (1 - δ j) * L j) i
      have hmul : ω i * (1 - δ i) * ‖u i‖ ^ 2 ≤
          ω i * (1 - δ i) * (2 * L i * bregmanDivergence (f i) x xStar) :=
        mul_le_mul_of_nonneg_left hsm (mul_nonneg (hω i) (sub_nonneg.mpr (hδ i)))
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i) (inv_nonneg.mpr (sq_nonneg (n : ℝ)))
    rw [← Finset.mul_sum] at hmul
    have hsum_breg : ∑ i : Fin n, bregmanDivergence (f i) x xStar =
        (n : ℝ) * bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by
      rw [bregmanDivergence_finiteSumObj hdf x xStar]; field_simp [hn_pos.ne']
    have hrhs_eq :
        ((n : ℝ) ^ 2)⁻¹ * (2 * maxParam (fun j ↦ ω j * (1 - δ j) * L j) *
            ((n : ℝ) * bregmanDivergence (TauCeti.finiteSumObj f) x xStar)) =
          2 / (n : ℝ) * maxParam (fun j ↦ ω j * (1 - δ j) * L j) *
            bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by field_simp [hn_pos.ne']
    rwa [hsum_breg, hrhs_eq] at hmul
  exact hmono.trans ((hrhs_eval ▸ hcontr).trans hbreg_sum)

private lemma integrable_and_integral_norm_dcgdStarStep_sub_sq_le [NeZero n] [Nontrivial H]
    {C : ∀ i, ΞC i → H → H} {Q : ∀ i, ΞQ i → H → H}
    (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i)))
    {δ ω L : Fin n → ℝ} {Lf μ γ : ℝ}
    (hC : ∀ i, IsContractiveCompressor (C i) (νC i) (δ i))
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (νQ i) (ω i))
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i)) (hf_smooth : IsLSmooth Lf (TauCeti.finiteSumObj f))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ (Lf + maxParam (fun i ↦ L i * ω i * (1 - δ i) / (n : ℝ)))⁻¹)
    (x : H) :
    Integrable (fun ξ ↦ ‖dcgdStarStep Q C f γ xStar ξ x - xStar‖ ^ 2)
      ((Measure.pi νC).prod (Measure.pi νQ)) ∧
    ∫ ξ, ‖dcgdStarStep Q C f γ xStar ξ x - xStar‖ ^ 2
        ∂((Measure.pi νC).prod (Measure.pi νQ)) ≤ (1 - γ * μ) * ‖x - xStar‖ ^ 2 := by
  have hdf : ∀ i, Differentiable ℝ (f i) := fun i ↦ (hsmooth i).differentiable
  have hf_diff := differentiable_finiteSumObj hdf
  have hf_conv := TauCeti.convexOn_finiteSumObj hconv
  let νStep : Measure ((∀ i, ΞC i) × (∀ i, ΞQ i)) := (Measure.pi νC).prod (Measure.pi νQ)
  have hmem_est := memLp_dcgdStarEstimator hQ_meas hC hQ f xStar x
  have hmem_step : MemLp (fun ξ ↦ dcgdStarStep Q C f γ xStar ξ x - xStar) 2 νStep := by
    have heq : (fun ξ : (∀ i, ΞC i) × (∀ i, ΞQ i) ↦ dcgdStarStep Q C f γ xStar ξ x - xStar) =
        fun ξ ↦ (x - xStar) - γ • dcgdShiftEstimator Q f (dcgdStarShift C f xStar ξ.1 x) ξ.2 x :=
      funext fun ξ ↦ by rw [dcgdStarStep_apply, dcgdShiftStep_apply]; abel
    rw [heq]; exact (memLp_const (x - xStar)).sub (hmem_est.const_smul γ)
  have hint_step : Integrable (fun ξ ↦ ‖dcgdStarStep Q C f γ xStar ξ x - xStar‖ ^ 2) νStep :=
    (memLp_two_iff_integrable_sq_norm hmem_step.aestronglyMeasurable).mp hmem_step
  refine ⟨hint_step, ?_⟩
  have hmem_est_diff : MemLp (fun ξ : (∀ i, ΞC i) × (∀ i, ΞQ i) ↦
      dcgdShiftEstimator Q f (dcgdStarShift C f xStar ξ.1 x) ξ.2 x -
        gradient (TauCeti.finiteSumObj f) xStar) 2 νStep := hmem_est.sub (memLp_const _)
  have hint_est : Integrable (fun ξ : (∀ i, ΞC i) × (∀ i, ΞQ i) ↦
      ‖dcgdShiftEstimator Q f (dcgdStarShift C f xStar ξ.1 x) ξ.2 x -
        gradient (TauCeti.finiteSumObj f) xStar‖ ^ 2) νStep :=
    (memLp_two_iff_integrable_sq_norm hmem_est_diff.aestronglyMeasurable).mp hmem_est_diff
  have hrhs_int : Integrable (fun ξC : ∀ i, ΞC i ↦
      (1 - γ * μ) * ‖x - xStar‖ ^ 2 - 2 * γ * bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        γ ^ 2 * ∫ ξQ, ‖dcgdShiftEstimator Q f (dcgdStarShift C f xStar ξC x) ξQ x -
          gradient (TauCeti.finiteSumObj f) xStar‖ ^ 2 ∂(Measure.pi νQ)) (Measure.pi νC) :=
    (integrable_const _).add (hint_est.integral_prod_left.const_mul (γ ^ 2))
  have hstep_fub :
      ∫ ξ, ‖dcgdStarStep Q C f γ xStar ξ x - xStar‖ ^ 2 ∂νStep ≤
        (1 - γ * μ) * ‖x - xStar‖ ^ 2 -
          2 * γ * bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
          γ ^ 2 * ∫ ξ, ‖dcgdShiftEstimator Q f (dcgdStarShift C f xStar ξ.1 x) ξ.2 x -
            gradient (TauCeti.finiteSumObj f) xStar‖ ^ 2 ∂νStep := by
    rw [integral_prod _ hint_step]
    have hmono := integral_mono hint_step.integral_prod_left hrhs_int fun ξC ↦
      integral_norm_dcgdShiftStep_sub_sq_le hQ hdf hf_sc hγ0 hxStar
        (dcgdStarShift C f xStar ξC x) x
    rw [integral_add (integrable_const _) (hint_est.integral_prod_left.const_mul (γ ^ 2)),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      ← integral_prod _ hint_est] at hmono
    exact hmono
  have hest_opt :
      ∫ ξ, ‖dcgdShiftEstimator Q f (dcgdStarShift C f xStar ξ.1 x) ξ.2 x -
          gradient (TauCeti.finiteSumObj f) xStar‖ ^ 2 ∂νStep ≤
        2 * (Lf + maxParam (fun i ↦ L i * ω i * (1 - δ i) / (n : ℝ))) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by
    rw [integral_norm_sub_sq_eq_variance_add hmem_est (gradient (TauCeti.finiteSumObj f) xStar),
      integral_dcgdStarEstimator hQ_meas hC hQ hdf xStar x]
    have hvar := integral_norm_dcgdStarEstimator_sub_grad_sq_le hQ_meas hC hQ hconv hsmooth xStar x
    have hgrad := bregman_smooth_ineq hf_conv hf_smooth x xStar
    have hmax_eq : maxParam (fun i ↦ ω i * (1 - δ i) * L i) / (n : ℝ) =
        maxParam (fun i ↦ L i * ω i * (1 - δ i) / (n : ℝ)) := by
      rw [maxParam_div_const _ (Nat.cast_nonneg n)]
      exact congrArg maxParam (funext fun i ↦ by ring)
    have halg : 2 / (n : ℝ) * maxParam (fun i ↦ ω i * (1 - δ i) * L i) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
          2 * Lf * bregmanDivergence (TauCeti.finiteSumObj f) x xStar =
        2 * (Lf + maxParam (fun i ↦ L i * ω i * (1 - δ i) / (n : ℝ))) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by
      rw [← hmax_eq]; ring
    linarith
  set M : ℝ := Lf + maxParam (fun i ↦ L i * ω i * (1 - δ i) / (n : ℝ))
  have hM_nn : 0 ≤ M := by
    have hmax_nn := maxParam_nonneg fun i ↦ div_nonneg (mul_nonneg (mul_nonneg (hsmooth i).nonneg
      (hQ i).nonneg) (sub_nonneg.mpr (hC i).le_one)) (Nat.cast_nonneg n)
    linarith [hf_smooth.nonneg]
  have hγM : γ * M ≤ 1 :=
    (mul_le_mul_of_nonneg_right hγ hM_nn).trans (by by_cases h0 : M = 0 <;> simp [h0])
  have hdrop : 0 ≤ 2 * γ * (1 - γ * M) * bregmanDivergence (TauCeti.finiteSumObj f) x xStar :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hγM))
      (bregmanDivergence_nonneg_of_convexOn hf_conv hf_diff x xStar)
  have halg2 : 2 * γ * bregmanDivergence (TauCeti.finiteSumObj f) x xStar -
      γ ^ 2 * (2 * M * bregmanDivergence (TauCeti.finiteSumObj f) x xStar) =
      2 * γ * (1 - γ * M) * bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by ring
  have hγ2 := mul_le_mul_of_nonneg_left hest_opt (sq_nonneg γ)
  linarith

/-- **Theorem 2**: exact linear
convergence of `DCGD-STAR` with contractive compressors $\mathcal{C}_i \in \mathbb{B}(\delta_i)$
and unbiased compressors $\mathcal{Q}_i \in \mathbb{U}(\omega_i)$. -/
theorem dcgdStarShift_convergence [NeZero n] [Nontrivial H]
    {C : ∀ i, ΞC i → H → H} {Q : ∀ i, ΞQ i → H → H}
    (hC_meas : ∀ i, Measurable (Function.uncurry (C i)))
    (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i)))
    {δ ω L : Fin n → ℝ} {Lf μ γ : ℝ}
    (hC : ∀ i, IsContractiveCompressor (C i) (νC i) (δ i))
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (νQ i) (ω i))
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i)) (hf_smooth : IsLSmooth Lf (TauCeti.finiteSumObj f))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ (Lf + maxParam (fun i ↦ L i * ω i * (1 - δ i) / (n : ℝ)))⁻¹)
    (x₀ : H) (k : ℕ) :
    (∀ m : ℕ, Integrable (fun ω' ↦ ‖dcgdStarTraj Q C f γ xStar x₀ m ω' - xStar‖ ^ 2)
      (Measure.infinitePi fun _ ↦ (Measure.pi νC).prod (Measure.pi νQ))) ∧
    ∫ ω', ‖dcgdStarTraj Q C f γ xStar x₀ k ω' - xStar‖ ^ 2
        ∂(Measure.infinitePi fun _ ↦ (Measure.pi νC).prod (Measure.pi νQ)) ≤
      (1 - γ * μ) ^ k * ‖x₀ - xStar‖ ^ 2 := by
  have hstep_meas := measurable_dcgdStarStep hQ_meas hC_meas hconv hsmooth γ xStar
  have hΦ_meas : Measurable (fun x : H ↦ ‖x - xStar‖ ^ 2) :=
    ((continuous_id.sub continuous_const).norm.pow 2).measurable
  have hstep_all := fun x ↦ integrable_and_integral_norm_dcgdStarStep_sub_sq_le hQ_meas hC hQ
    hconv hsmooth hf_smooth hf_sc hxStar hγ0 hγ x
  have htraj := integrable_and_integral_iidTraj_le hstep_meas x₀ hΦ_meas (fun _ ↦ sq_nonneg _)
    (fun x ↦ (hstep_all x).1) fun x ↦ by rw [add_zero]; exact (hstep_all x).2
  refine ⟨fun m ↦ by simpa only [← dcgdStarTraj_def] using htraj.1 m, ?_⟩
  set M : ℝ := Lf + maxParam (fun i ↦ L i * ω i * (1 - δ i) / (n : ℝ))
  have hmax_nn := maxParam_nonneg fun i ↦ div_nonneg (mul_nonneg (mul_nonneg (hsmooth i).nonneg
    (hQ i).nonneg) (sub_nonneg.mpr (hC i).le_one)) (Nat.cast_nonneg n)
  have hM_nn : 0 ≤ M := by linarith [hf_smooth.nonneg]
  have hγM : γ * M ≤ 1 :=
    (mul_le_mul_of_nonneg_right hγ hM_nn).trans (by by_cases h0 : M = 0 <;> simp [h0])
  have hμM : μ ≤ M := (strongConvex_le_isLSmooth hf_sc hf_smooth).trans (by linarith)
  have hρ : 0 ≤ 1 - γ * μ := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hμM hγ0).trans hγM)
  have hstep_hom : ∀ m : ℕ,
      ∫ ω', ‖dcgdStarTraj Q C f γ xStar x₀ (m + 1) ω' - xStar‖ ^ 2
          ∂(Measure.infinitePi fun _ ↦ (Measure.pi νC).prod (Measure.pi νQ)) ≤
        (1 - γ * μ) * ∫ ω', ‖dcgdStarTraj Q C f γ xStar x₀ m ω' - xStar‖ ^ 2
          ∂(Measure.infinitePi fun _ ↦ (Measure.pi νC).prod (Measure.pi νQ)) := fun m ↦ by
    simpa only [← dcgdStarTraj_def, add_zero] using htraj.2 m
  have hunroll := hom_linear_recursion_unroll
    (a := fun m ↦ ∫ ω', ‖dcgdStarTraj Q C f γ xStar x₀ m ω' - xStar‖ ^ 2
      ∂(Measure.infinitePi fun _ ↦ (Measure.pi νC).prod (Measure.pi νQ))) hρ hstep_hom k
  have hinit : ∫ ω', ‖dcgdStarTraj Q C f γ xStar x₀ 0 ω' - xStar‖ ^ 2
      ∂(Measure.infinitePi fun _ ↦ (Measure.pi νC).prod (Measure.pi νQ)) = ‖x₀ - xStar‖ ^ 2 := by
    simp only [dcgdStarTraj_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rwa [hinit] at hunroll

end StarAnalysis

/-- For the zero compressor $\mathcal{C}_i \equiv 0$, `dcgdStarShift` reduces to the exact
optimal local gradients $h_i = \nabla f_i(x^\star)$ (`arxiv.tex:384-385`). -/
theorem dcgdStarShift_zero_eq {n : ℕ} {ΞC : Fin n → Type*} (f : Fin n → H → ℝ)
    (xStar : H) (ξC : ∀ i, ΞC i) (x : H) :
    dcgdStarShift (fun (_ : Fin n) (_ : ΞC _) (_ : H) ↦ (0 : H)) f xStar ξC x =
      fun i ↦ gradient (f i) xStar := by
  ext i; simp [dcgdStarShift_apply]

/-- Zero-compressor specialization of Theorem 2 (`arxiv.tex:384-385`): when
$\mathcal{C}_i \equiv 0$ ($\delta_i = 0$), `DCGD-STAR` converges linearly under step-size
$\gamma \le (L_f + \max_i (L_i \omega_i / n))^{-1}$. -/
theorem dcgdStarShift_zero_compressor {n : ℕ} [NeZero n] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {ΞQ : Fin n → Type*} [∀ i, MeasurableSpace (ΞQ i)]
    {νQ : ∀ i, Measure (ΞQ i)} [∀ i, IsProbabilityMeasure (νQ i)]
    {Q : ∀ i, ΞQ i → H → H} (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i)))
    {ω L : Fin n → ℝ} {Lf μ γ : ℝ}
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (νQ i) (ω i))
    {f : Fin n → H → ℝ} (hconv : ∀ i, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i, IsLSmooth (L i) (f i)) (hf_smooth : IsLSmooth Lf (TauCeti.finiteSumObj f))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ (Lf + maxParam (fun i ↦ L i * ω i / (n : ℝ)))⁻¹)
    (x₀ : H) (k : ℕ) :
    (∀ m : ℕ, Integrable (fun ω' ↦
        ‖dcgdStarTraj Q (fun _ _ _ ↦ (0 : H)) f γ xStar x₀ m ω' - xStar‖ ^ 2)
      (Measure.infinitePi fun _ ↦
        (Measure.pi fun _ : Fin n ↦ Measure.dirac ()).prod (Measure.pi νQ))) ∧
    ∫ ω', ‖dcgdStarTraj Q (fun _ _ _ ↦ (0 : H)) f γ xStar x₀ k ω' - xStar‖ ^ 2
        ∂(Measure.infinitePi fun _ ↦
          (Measure.pi fun _ : Fin n ↦ Measure.dirac ()).prod (Measure.pi νQ)) ≤
      (1 - γ * μ) ^ k * ‖x₀ - xStar‖ ^ 2 := by
  have hC : ∀ _ : Fin n,
      IsContractiveCompressor (fun (_ : Unit) (_ : H) ↦ (0 : H)) (Measure.dirac ()) 0 :=
    fun _ ↦ isDetContractiveCompressor_zero.isContractiveCompressor (Measure.dirac ())
  have hC_meas : ∀ _ : Fin n, Measurable (Function.uncurry fun (_ : Unit) (_ : H) ↦ (0 : H)) :=
    fun _ ↦ measurable_const
  have hγ' : γ ≤ (Lf + maxParam (fun i ↦ L i * ω i * (1 - (0 : ℝ)) / (n : ℝ)))⁻¹ := by
    simpa only [sub_zero, mul_one] using hγ
  exact dcgdStarShift_convergence hC_meas hQ_meas hC hQ hconv hsmooth hf_smooth hf_sc hxStar
    hγ0 hγ' x₀ k

end OptimalShift

end Papers.arxiv_2206_10452
