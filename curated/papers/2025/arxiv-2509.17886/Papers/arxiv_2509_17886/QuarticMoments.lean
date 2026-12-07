module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sunder Ram Krishnan,
"Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective",
arXiv:2509.17886, https://arxiv.org/abs/2509.17886.
Original paper copyright (c) 2026 Sunder Ram Krishnan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2509_17886.QuarticFamily

import Mathlib.MeasureTheory.Group.Integral

/-!
# Order-Two Jets, Bell Remainder, Moment Recurrences, and Universal Linear Independence

Explicit $L^2(\mathrm{volume})$ jet and Bell-remainder formulas, Stein-type polynomial moment
recurrences, exact order-$2$ Gram and cross-inner-product entries, and universal linear independence
of the first two jets $(\eta_1, \eta_2)$ and raw scores $(Y_1, Y_2)$ for the general quartic
location family `quarticDensity α` ($\alpha, \theta \in \mathbb{R}$) from Section 5, Example 3
(`\label{ex:asym-quartic-aug}`, `CRB.tex:1304–1445`) of Sunder Ram Krishnan, *Improving Cramér--Rao
Bound And Its Variants: An Extrinsic Geometry Perspective*
(`CRB.tex`, `arXiv:2509.17886`).

## Main declarations

- `Papers.arxiv_2509_17886.coeFn_jetLp_quartic_one`,
  `Papers.arxiv_2509_17886.coeFn_jetLp_quartic_two`,
  `Papers.arxiv_2509_17886.coeFn_bellRemLp_quartic_two`,
  `Papers.arxiv_2509_17886.coeFn_scoreImageLp_quartic_one`,
  `Papers.arxiv_2509_17886.coeFn_scoreImageLp_quartic_two`,
  `Papers.arxiv_2509_17886.coeFn_ambientErrorLp_quartic`.
- `Papers.arxiv_2509_17886.polynomial_eq_zero_of_sum_lp_eq_zero`,
  `Papers.arxiv_2509_17886.inner_sqrtDensity_poly_quartic`,
  `Papers.arxiv_2509_17886.quarticMomentTwo`, `Papers.arxiv_2509_17886.quarticMomentTwo_pos`,
  `Papers.arxiv_2509_17886.quarticMoment_three_eq`,
  `Papers.arxiv_2509_17886.quarticMoment_four_eq`,
  `Papers.arxiv_2509_17886.integral_quartic_deg4`, `Papers.arxiv_2509_17886.rawQuarticInt`,
  `Papers.arxiv_2509_17886.rawQuarticInt_zero_odd`,
  `Papers.arxiv_2509_17886.rawQuarticInt_zero_rec`.
- `Papers.arxiv_2509_17886.inner_scoreImageLp_one_self_quartic`,
  `Papers.arxiv_2509_17886.inner_scoreImageLp_one_two_quartic`,
  `Papers.arxiv_2509_17886.inner_scoreImageLp_two_self_quartic`,
  `Papers.arxiv_2509_17886.inner_bellRemLp_two_scoreImageLp_one_quartic`,
  `Papers.arxiv_2509_17886.inner_bellRemLp_two_scoreImageLp_two_quartic`,
  `Papers.arxiv_2509_17886.inner_bellRemLp_two_self_quartic`,
  `Papers.arxiv_2509_17886.inner_jetLp_one_self_quartic`,
  `Papers.arxiv_2509_17886.inner_jetLp_one_two_quartic`,
  `Papers.arxiv_2509_17886.inner_jetLp_two_self_quartic`,
  `Papers.arxiv_2509_17886.inner_bellRemLp_two_jetLp_two_quartic`,
  `Papers.arxiv_2509_17886.inner_ambientErrorLp_scoreImageLp_one_quartic`,
  `Papers.arxiv_2509_17886.inner_ambientErrorLp_scoreImageLp_two_quartic`,
  `Papers.arxiv_2509_17886.inner_ambientErrorLp_bellRemLp_two_quartic`.
- `Papers.arxiv_2509_17886.linearIndependent_jetTuple_quartic_two`,
  `Papers.arxiv_2509_17886.linearIndependent_scoreImageTuple_quartic_two`,
  `Papers.arxiv_2509_17886.linearIndependent_scoreTuple_quartic_two`.

## Source correspondence

Source file: `CRB.tex` (`arXiv:2509.17886`):
- Section 5, Example 3 (`\label{ex:asym-quartic-aug}`, `CRB.tex:1348–1445`): all declarations above.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17886

open MeasureTheory ProbabilityTheory Combinatorics Filter Polynomial
open scoped InnerProductSpace Matrix Topology ENNReal Submodule

section QuarticJetsAndMoments

private theorem inner_lp_eq_integral_qm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Lp ℝ 2 μ} {f g : Ω → ℝ} (hu : (u : Ω → ℝ) =ᵐ[μ] f) (hv : (v : Ω → ℝ) =ᵐ[μ] g) :
    ⟪u, v⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with x hux hvx
  simp [hux, hvx, mul_comm]

/-- Almost-everywhere formula for the first jet of `quarticDensity α`:
$\eta_1(x; \theta) = s_\theta(x) \big(2 (x - \theta)^3 + \frac{3}{2} \alpha (x - \theta)^2\big)$. -/
theorem coeFn_jetLp_quartic_one (α θ : ℝ) :
    (jetLp volume (quarticDensity α) 1 θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x *
        (2 * (x - θ) ^ 3 + (3 / 2 : ℝ) * α * (x - θ) ^ 2) := by
  have hM := isRegularStatisticalModel_quartic α 2 θ
  filter_upwards [coeFn_jetLp_one hM (by decide)] with x hx
  rw [hx, rawScore_quartic_one]; ring

/-- Almost-everywhere formula for the second jet of `quarticDensity α`:
$\eta_2(x; \theta) = s_\theta(x) \big(4 (x - \theta)^6 + 6 \alpha (x - \theta)^5 +
\frac{9}{4} \alpha^2 (x - \theta)^4 - 6 (x - \theta)^2 - 3 \alpha (x - \theta)\big)$. -/
theorem coeFn_jetLp_quartic_two (α θ : ℝ) :
    (jetLp volume (quarticDensity α) 2 θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x *
        (4 * (x - θ) ^ 6 + 6 * α * (x - θ) ^ 5 + (9 / 4 : ℝ) * α ^ 2 * (x - θ) ^ 4 -
          6 * (x - θ) ^ 2 - 3 * α * (x - θ)) := by
  have hM := isRegularStatisticalModel_quartic α 2 θ
  filter_upwards [coeFn_jetLp_two hM le_rfl] with x hx
  rw [hx, rawScore_quartic_one, rawScore_quartic_two]; ring

/-- Almost-everywhere formula for the second Bell remainder $W_2$ of `quarticDensity α`:
$W_2(x; \theta) = s_\theta(x) \big(4 (x - \theta)^6 + 6 \alpha (x - \theta)^5 +
\frac{9}{4} \alpha^2 (x - \theta)^4\big)$. -/
theorem coeFn_bellRemLp_quartic_two (α θ : ℝ) :
    (bellRemLp volume (quarticDensity α) 2 θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x *
        (4 * (x - θ) ^ 6 + 6 * α * (x - θ) ^ 5 + (9 / 4 : ℝ) * α ^ 2 * (x - θ) ^ 4) := by
  have hM := isRegularStatisticalModel_quartic α 2 θ
  rw [bellRemLp_def]
  filter_upwards [Lp.coeFn_sub (jetLp volume (quarticDensity α) 2 θ)
      ((1 / 2 : ℝ) • scoreImageLp volume (quarticDensity α) 2 θ),
    Lp.coeFn_smul (1 / 2 : ℝ) (scoreImageLp volume (quarticDensity α) 2 θ),
    coeFn_jetLp_quartic_two α θ,
    coeFn_scoreImageLp (hM.memLp_scoreImageFun (by decide) le_rfl)] with x hsub hsm hj2 hs2
  rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, hj2, hs2, scoreImageFun_apply,
    rawScore_quartic_two, smul_eq_mul]
  ring

private theorem coeFn_sum_fin_lp {m : ℕ} (c : Fin m → ℝ) (v : Fin m → Lp ℝ 2 volume)
    (f : Fin m → ℝ → ℝ) (hv : ∀ i : Fin m, (v i : ℝ → ℝ) =ᵐ[volume] f i) :
    ((∑ i : Fin m, c i • v i : Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ ∑ i : Fin m, c i * f i x := by
  induction m with
  | zero =>
      filter_upwards [Lp.coeFn_zero ℝ 2 volume] with x _; simp
  | succ m ih =>
      have htail := ih (fun i ↦ c i.succ) (fun i ↦ v i.succ) (fun i ↦ f i.succ)
        (fun i ↦ hv i.succ)
      filter_upwards [Lp.coeFn_add (c 0 • v 0) (∑ i : Fin m, c i.succ • v i.succ),
        Lp.coeFn_smul (c 0) (v 0), hv 0, htail] with x hadd hsm hv0 ht
      rw [Fin.sum_univ_succ, hadd, Pi.add_apply, hsm, Pi.smul_apply, hv0, ht, smul_eq_mul,
        Fin.sum_univ_succ]

private theorem eval_fin_sum {m : ℕ} (Q : Fin m → ℝ[X]) (u : ℝ) :
    (∑ i : Fin m, Q i).eval u = ∑ i : Fin m, (Q i).eval u := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.sum_univ_succ, Polynomial.eval_add, ih, Fin.sum_univ_succ]

/-- If a finite linear combination $\sum_i c_i v_i = 0$ in $L^2(\mathrm{volume})$ where each $v_i$
equals $s_\theta(x) P_i(x - \theta)$ `volume`-a.e., then $\sum_i c_i P_i = 0$ in $\mathbb{R}[X]$. -/
theorem polynomial_eq_zero_of_sum_lp_eq_zero {α θ : ℝ} {m : ℕ}
    {c : Fin m → ℝ} {v : Fin m → Lp ℝ 2 volume} {P : Fin m → ℝ[X]}
    (hv : ∀ i : Fin m, (v i : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x * (P i).eval (x - θ))
    (h0 : ∑ i : Fin m, c i • v i = 0) :
    ∑ i : Fin m, C (c i) * P i = 0 := by
  refine polynomial_eq_zero_of_ae_mul_sqrtDensity (α := α) (θ := θ) ?_
  filter_upwards [coeFn_sum_fin_lp c v _ hv, Lp.coeFn_zero ℝ 2 volume] with x hsum hz
  have hval : ((∑ i : Fin m, c i • v i : Lp ℝ 2 volume) : ℝ → ℝ) x = 0 := by rw [h0]; exact hz
  rw [hsum] at hval
  rw [eval_fin_sum, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hval
  simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring

/-- Reduction of $L^2(\mathrm{volume})$ inner products of polynomial multiples of
`sqrtDensity (quarticDensity α) θ` to centered expectations under `quarticDensity α 0`. -/
theorem inner_sqrtDensity_poly_quartic {α θ : ℝ} {u v : Lp ℝ 2 volume} {P Q : ℝ[X]}
    (hu : (u : ℝ → ℝ) =ᵐ[volume] fun x ↦ sqrtDensity (quarticDensity α) θ x * P.eval (x - θ))
    (hv : (v : ℝ → ℝ) =ᵐ[volume] fun x ↦ sqrtDensity (quarticDensity α) θ x * Q.eval (x - θ)) :
    ⟪u, v⟫_ℝ = ∫ t : ℝ, (P.eval t * Q.eval t) * quarticDensity α 0 t := by
  rw [inner_lp_eq_integral_qm hu hv]
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun t ↦ (P.eval t * Q.eval t) * quarticDensity α 0 t) θ
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans hshift
  have hnn : 0 ≤ quarticDensity α θ x := (quarticDensity_pos α θ x).le
  simp only [sqrtDensity_apply]
  calc
    (√(quarticDensity α θ x) * P.eval (x - θ)) * (√(quarticDensity α θ x) * Q.eval (x - θ))
      = (√(quarticDensity α θ x) * √(quarticDensity α θ x)) *
          (P.eval (x - θ) * Q.eval (x - θ)) := by ring
    _ = quarticDensity α θ x * (P.eval (x - θ) * Q.eval (x - θ)) := by rw [Real.mul_self_sqrt hnn]
    _ = (P.eval (x - θ) * Q.eval (x - θ)) * quarticDensity α 0 (x - θ) := by
        simp only [quarticDensity_apply, sub_zero]; ring

/-- Centered second moment $\mu_{2, \alpha} = \int_{\mathbb{R}} u^2 f_\alpha(u; 0)\,du$ of the
quartic location family at $\theta = 0$. -/
def quarticMomentTwo (α : ℝ) : ℝ := ∫ u : ℝ, u ^ 2 * quarticDensity α 0 u

/-- Definitional equation for `quarticMomentTwo`. -/
theorem quarticMomentTwo_def (α : ℝ) :
    quarticMomentTwo α = ∫ u : ℝ, u ^ 2 * quarticDensity α 0 u := by rfl

/-- Strict positivity of `quarticMomentTwo α` for every $\alpha \in \mathbb{R}$. -/
theorem quarticMomentTwo_pos (α : ℝ) : 0 < quarticMomentTwo α := by
  rw [quarticMomentTwo_def]
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 1)
    ((by fun_prop : Continuous fun u : ℝ ↦ u ^ 2).mul (continuous_quarticDensity_x α 0))
    (integrable_pow_quarticDensity_zero α 2)
    (fun u ↦ mul_nonneg (sq_nonneg u) (quarticDensity_pos α 0 u).le) ?_
  rw [one_pow, one_mul]; exact (quarticDensity_pos α 0 1).ne'

/-- First centered moment of `quarticDensity α 0` equals `quarticMeanOffset α`. -/
theorem quarticMoment_one_eq (α : ℝ) :
    ∫ u : ℝ, u * quarticDensity α 0 u = quarticMeanOffset α := by
  simp only [quarticDensity_apply, sub_zero, ← mul_div_assoc, integral_div, quarticMeanOffset_def]

/-- Stein recurrence for the third moment:
$\int_{\mathbb{R}} u^3 f_\alpha(u; 0)\,du = -\frac{3}{4} \alpha \mu_{2, \alpha}$. -/
theorem quarticMoment_three_eq (α : ℝ) :
    ∫ u : ℝ, u ^ 3 * quarticDensity α 0 u = -(3 / 4 : ℝ) * α * quarticMomentTwo α := by
  have h := integral_eval_mul_cubic_quarticDensity_zero α 1
  simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, Polynomial.eval_zero,
    zero_mul, integral_zero] at h
  have hsplit : (fun u : ℝ ↦ (4 * u ^ 3 + 3 * α * u ^ 2) * quarticDensity α 0 u) =
      fun u ↦ 4 * (u ^ 3 * quarticDensity α 0 u) + (3 * α) * (u ^ 2 * quarticDensity α 0 u) := by
    ext u; ring
  rw [hsplit, integral_add ((integrable_pow_quarticDensity_zero α 3).const_mul 4)
    ((integrable_pow_quarticDensity_zero α 2).const_mul (3 * α)),
    integral_const_mul, integral_const_mul, ← quarticMomentTwo_def] at h
  linarith

/-- Stein recurrence for the fourth moment:
$\int_{\mathbb{R}} u^4 f_\alpha(u; 0)\,du = \frac{1}{4} + \frac{9}{16} \alpha^2 \mu_{2, \alpha}$. -/
theorem quarticMoment_four_eq (α : ℝ) :
    ∫ u : ℝ, u ^ 4 * quarticDensity α 0 u =
      (1 / 4 : ℝ) + (9 / 16 : ℝ) * α ^ 2 * quarticMomentTwo α := by
  have h := integral_eval_mul_cubic_quarticDensity_zero α X
  simp only [Polynomial.eval_X, Polynomial.derivative_X, Polynomial.eval_one, one_mul,
    integral_quarticDensity α 0] at h
  have hsplit : (fun u : ℝ ↦ u * (4 * u ^ 3 + 3 * α * u ^ 2) * quarticDensity α 0 u) =
      fun u ↦ 4 * (u ^ 4 * quarticDensity α 0 u) + (3 * α) * (u ^ 3 * quarticDensity α 0 u) := by
    ext u; ring
  rw [hsplit, integral_add ((integrable_pow_quarticDensity_zero α 4).const_mul 4)
    ((integrable_pow_quarticDensity_zero α 3).const_mul (3 * α)),
    integral_const_mul, integral_const_mul, quarticMoment_three_eq] at h
  linarith

/-- Closed-form expectation of any degree-$\le 4$ polynomial under `quarticDensity α 0` in terms of
`quarticMeanOffset α` and `quarticMomentTwo α`. -/
theorem integral_quartic_deg4 (α c0 c1 c2 c3 c4 : ℝ) :
    ∫ u : ℝ, (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4) * quarticDensity α 0 u =
      c0 + c1 * quarticMeanOffset α + c2 * quarticMomentTwo α +
        c3 * (-(3 / 4 : ℝ) * α * quarticMomentTwo α) +
        c4 * ((1 / 4 : ℝ) + (9 / 16 : ℝ) * α ^ 2 * quarticMomentTwo α) := by
  have h0 := integral_quarticDensity α 0
  have h1 := quarticMoment_one_eq α
  have h2 := (quarticMomentTwo_def α).symm
  have h3 := quarticMoment_three_eq α
  have h4 := quarticMoment_four_eq α
  let f : Fin 5 → ℝ → ℝ := ![fun u ↦ c0 * quarticDensity α 0 u,
    fun u ↦ c1 * (u * quarticDensity α 0 u), fun u ↦ c2 * (u ^ 2 * quarticDensity α 0 u),
    fun u ↦ c3 * (u ^ 3 * quarticDensity α 0 u), fun u ↦ c4 * (u ^ 4 * quarticDensity α 0 u)]
  have hf_int : ∀ i ∈ (Finset.univ : Finset (Fin 5)), Integrable (f i) volume := by
    intro i _; fin_cases i
    · simpa [f] using (integrable_pow_quarticDensity_zero α 0).const_mul c0
    · simpa [f] using (integrable_pow_quarticDensity_zero α 1).const_mul c1
    · exact (integrable_pow_quarticDensity_zero α 2).const_mul c2
    · exact (integrable_pow_quarticDensity_zero α 3).const_mul c3
    · exact (integrable_pow_quarticDensity_zero α 4).const_mul c4
  have heq : (fun u : ℝ ↦
        (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4) * quarticDensity α 0 u) =
      fun u ↦ ∑ i : Fin 5, f i u := by
    ext u; rw [Fin.sum_univ_five]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [heq, integral_finsetSum Finset.univ hf_int, Fin.sum_univ_five]
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, integral_const_mul,
    h0, h1, h2, h3, h4]
  ring

/-- Unnormalized $k$-th moment $I_k(\alpha) = \int_{\mathbb{R}} u^k \exp(-u^4 - \alpha u^3)\,du$ of
the quartic exponential weight. -/
def rawQuarticInt (α : ℝ) (k : ℕ) : ℝ := ∫ u : ℝ, u ^ k * Real.exp (-u ^ 4 - α * u ^ 3)

/-- Definitional equation for `rawQuarticInt`. -/
theorem rawQuarticInt_def (α : ℝ) (k : ℕ) :
    rawQuarticInt α k = ∫ u : ℝ, u ^ k * Real.exp (-u ^ 4 - α * u ^ 3) := by rfl

/-- At $k = 0$, `rawQuarticInt α 0` equals `quarticPartFun α`. -/
theorem rawQuarticInt_zero_eq_partFun (α : ℝ) : rawQuarticInt α 0 = quarticPartFun α := by
  simp [rawQuarticInt_def, quarticPartFun_def]

/-- Ratio identity `rawQuarticInt α 1 / rawQuarticInt α 0 = quarticMeanOffset α`. -/
theorem rawQuarticInt_one_div_zero_eq_meanOffset (α : ℝ) :
    rawQuarticInt α 1 / rawQuarticInt α 0 = quarticMeanOffset α := by
  rw [rawQuarticInt_zero_eq_partFun]; simp [rawQuarticInt_def, quarticMeanOffset_def]

/-- Ratio identity `rawQuarticInt α 2 / rawQuarticInt α 0 = quarticMomentTwo α`. -/
theorem rawQuarticInt_two_div_zero_eq_momentTwo (α : ℝ) :
    rawQuarticInt α 2 / rawQuarticInt α 0 = quarticMomentTwo α := by
  rw [rawQuarticInt_zero_eq_partFun, quarticMomentTwo_def, rawQuarticInt_def]
  simp only [quarticDensity_apply, sub_zero, ← mul_div_assoc, integral_div]

/-- Odd unnormalized moments vanish at $\alpha = 0$: `rawQuarticInt 0 k = 0` for odd `k`. -/
theorem rawQuarticInt_zero_odd {k : ℕ} (hk : Odd k) : rawQuarticInt 0 k = 0 := by
  rw [rawQuarticInt_def]
  refine integral_odd_eq_zero fun u ↦ ?_
  obtain ⟨m, rfl⟩ := hk
  have hpow : (-u) ^ (2 * m + 1) = -(u ^ (2 * m + 1)) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
  have h4 : (-u) ^ 4 = u ^ 4 := by ring
  simp only [zero_mul, sub_zero, hpow, h4, neg_mul]

/-- Symmetric-quartic moment recurrence: $4 I_{k+4}(0) = (k + 1) I_k(0)$. -/
theorem rawQuarticInt_zero_rec (k : ℕ) :
    4 * rawQuarticInt 0 (k + 4) = ((k : ℝ) + 1) * rawQuarticInt 0 k := by
  have h := integral_eval_mul_cubic_quarticDensity_zero 0 (X ^ (k + 1))
  have hlhs : (∫ u : ℝ, (X ^ (k + 1) : ℝ[X]).eval u * (4 * u ^ 3 + 3 * 0 * u ^ 2) *
        quarticDensity 0 0 u) = (4 * rawQuarticInt 0 (k + 4)) / quarticPartFun 0 := by
    rw [rawQuarticInt_def, ← integral_const_mul, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [Polynomial.eval_pow, Polynomial.eval_X, quarticDensity_apply, sub_zero, zero_mul]
    ring
  have hrhs : (∫ u : ℝ, (Polynomial.derivative (X ^ (k + 1) : ℝ[X])).eval u *
        quarticDensity 0 0 u) = (((k : ℝ) + 1) * rawQuarticInt 0 k) / quarticPartFun 0 := by
    rw [rawQuarticInt_def, ← integral_const_mul, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [Polynomial.derivative_X_pow, Nat.add_sub_cancel, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, quarticDensity_apply,
      sub_zero, zero_mul]
    push_cast; ring
  rw [hlhs, hrhs, div_eq_div_iff (quarticPartFun_pos 0).ne' (quarticPartFun_pos 0).ne'] at h
  exact mul_right_cancel₀ (quarticPartFun_pos 0).ne' h

/-- Almost-everywhere formula for the first score image $\widetilde{Y}_1$ of `quarticDensity α`. -/
theorem coeFn_scoreImageLp_quartic_one (α θ : ℝ) :
    (scoreImageLp volume (quarticDensity α) 1 θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x * (4 * (x - θ) ^ 3 + 3 * α * (x - θ) ^ 2) := by
  have hM := isRegularStatisticalModel_quartic α 2 θ
  filter_upwards [coeFn_scoreImageLp (hM.memLp_scoreImageFun le_rfl (by decide))] with x hx
  rw [hx, scoreImageFun_apply, rawScore_quartic_one]; ring

/-- Almost-everywhere formula for the second score image $\widetilde{Y}_2$ of
`quarticDensity α`. -/
theorem coeFn_scoreImageLp_quartic_two (α θ : ℝ) :
    (scoreImageLp volume (quarticDensity α) 2 θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x * (-12 * (x - θ) ^ 2 - 6 * α * (x - θ)) := by
  have hM := isRegularStatisticalModel_quartic α 2 θ
  filter_upwards [coeFn_scoreImageLp (hM.memLp_scoreImageFun (by decide) le_rfl)] with x hx
  rw [hx, scoreImageFun_apply, rawScore_quartic_two]; ring

/-- Almost-everywhere formula for the ambient estimation error $\widetilde{Z}_0$ of
`quarticLocationEst α`. -/
theorem coeFn_ambientErrorLp_quartic (α θ : ℝ) :
    (ambientErrorLp volume (quarticDensity α) (quarticLocationEst α) θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x * ((x - θ) - quarticMeanOffset α) := by
  have hM := isRegularStatisticalModel_quartic α 2 θ
  have hT := isUnbiasedRegularEstimator_quartic α θ
  filter_upwards [coeFn_ambientErrorLp (hT.memLp_ambientErrorFun hM)] with x hx
  rw [hx, ambientErrorFun_apply, quarticLocationEst_apply]; ring

/-- Fisher score-image norm $\langle \widetilde{Y}_1, \widetilde{Y}_1 \rangle =
12 \mu_{2, \alpha} + 6 \alpha \mu_\alpha$. -/
theorem inner_scoreImageLp_one_self_quartic (α θ : ℝ) :
    ⟪scoreImageLp volume (quarticDensity α) 1 θ,
      scoreImageLp volume (quarticDensity α) 1 θ⟫_ℝ =
      12 * quarticMomentTwo α + 6 * α * quarticMeanOffset α := by
  let P : ℝ[X] := 4 * X ^ 3 + C (3 * α) * X ^ 2
  have hae : (scoreImageLp volume (quarticDensity α) 1 θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x * P.eval (x - θ) := by
    filter_upwards [coeFn_scoreImageLp_quartic_one α θ] with x hx; rw [hx]; congr 1; simp [P]
  rw [inner_sqrtDensity_poly_quartic hae hae]
  have hst := integral_eval_mul_cubic_quarticDensity_zero α P
  have hlhs : (fun t : ℝ ↦ (P.eval t * P.eval t) * quarticDensity α 0 t) =
      fun t ↦ P.eval t * (4 * t ^ 3 + 3 * α * t ^ 2) * quarticDensity α 0 t := by
    ext t; congr 1; simp [P]
  have hrhs : (fun t : ℝ ↦ (Polynomial.derivative P).eval t * quarticDensity α 0 t) =
      fun t ↦ (0 + (6 * α) * t + 12 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4) * quarticDensity α 0 t := by
    ext t; congr 1; simp [P]; ring
  rw [hlhs, hst, hrhs, integral_quartic_deg4]; ring

/-- Score-image cross inner product $\langle \widetilde{Y}_1, \widetilde{Y}_2 \rangle =
-24 \mu_\alpha - 6 \alpha$. -/
theorem inner_scoreImageLp_one_two_quartic (α θ : ℝ) :
    ⟪scoreImageLp volume (quarticDensity α) 1 θ,
      scoreImageLp volume (quarticDensity α) 2 θ⟫_ℝ =
      -24 * quarticMeanOffset α - 6 * α := by
  let P1 : ℝ[X] := 4 * X ^ 3 + C (3 * α) * X ^ 2
  let P2 : ℝ[X] := C (-12) * X ^ 2 - C (6 * α) * X
  have hae1 : (scoreImageLp volume (quarticDensity α) 1 θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x * P1.eval (x - θ) := by
    filter_upwards [coeFn_scoreImageLp_quartic_one α θ] with x hx; rw [hx]; congr 1; simp [P1]
  have hae2 : (scoreImageLp volume (quarticDensity α) 2 θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x * P2.eval (x - θ) := by
    filter_upwards [coeFn_scoreImageLp_quartic_two α θ] with x hx
    rw [hx]; congr 1; simp [P2, sub_eq_add_neg]
  rw [inner_sqrtDensity_poly_quartic hae1 hae2]
  have hst := integral_eval_mul_cubic_quarticDensity_zero α P2
  have hlhs : (fun t : ℝ ↦ (P1.eval t * P2.eval t) * quarticDensity α 0 t) =
      fun t ↦ P2.eval t * (4 * t ^ 3 + 3 * α * t ^ 2) * quarticDensity α 0 t := by
    ext t; congr 1; simp [P1, P2]; ring
  have hrhs : (fun t : ℝ ↦ (Polynomial.derivative P2).eval t * quarticDensity α 0 t) =
      fun t ↦ (-6 * α + (-24) * t + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4) *
        quarticDensity α 0 t := by
    ext t; congr 1; simp [P2]; ring
  rw [hlhs, hst, hrhs, integral_quartic_deg4]; ring

/-- Second score-image squared norm $\langle \widetilde{Y}_2, \widetilde{Y}_2 \rangle =
36 + 9 \alpha^2 \mu_{2, \alpha}$. -/
theorem inner_scoreImageLp_two_self_quartic (α θ : ℝ) :
    ⟪scoreImageLp volume (quarticDensity α) 2 θ,
      scoreImageLp volume (quarticDensity α) 2 θ⟫_ℝ =
      36 + 9 * α ^ 2 * quarticMomentTwo α := by
  let P2 : ℝ[X] := C (-12) * X ^ 2 - C (6 * α) * X
  have hae2 : (scoreImageLp volume (quarticDensity α) 2 θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x * P2.eval (x - θ) := by
    filter_upwards [coeFn_scoreImageLp_quartic_two α θ] with x hx
    rw [hx]; congr 1; simp [P2, sub_eq_add_neg]
  rw [inner_sqrtDensity_poly_quartic hae2 hae2]
  have heq : (fun t : ℝ ↦ (P2.eval t * P2.eval t) * quarticDensity α 0 t) =
      fun t ↦ (0 + 0 * t + (36 * α ^ 2) * t ^ 2 + (144 * α) * t ^ 3 + 144 * t ^ 4) *
        quarticDensity α 0 t := by
    ext t; congr 1; simp [P2]; ring
  rw [heq, integral_quartic_deg4]; ring

private def quarticScorePolyOne (α : ℝ) : ℝ[X] := 4 * X ^ 3 + C (3 * α) * X ^ 2

private def quarticScorePolyTwo (α : ℝ) : ℝ[X] := C (-12) * X ^ 2 - C (6 * α) * X

private def quarticBellRemPolyTwo (α : ℝ) : ℝ[X] :=
  C (1 / 4 : ℝ) * (quarticScorePolyOne α * quarticScorePolyOne α)

private theorem coeFn_scoreImageLp_one_eval_quartic (α θ : ℝ) :
    (scoreImageLp volume (quarticDensity α) 1 θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x * (quarticScorePolyOne α).eval (x - θ) := by
  filter_upwards [coeFn_scoreImageLp_quartic_one α θ] with x hx
  rw [hx]; congr 1; simp [quarticScorePolyOne]

private theorem coeFn_scoreImageLp_two_eval_quartic (α θ : ℝ) :
    (scoreImageLp volume (quarticDensity α) 2 θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x * (quarticScorePolyTwo α).eval (x - θ) := by
  filter_upwards [coeFn_scoreImageLp_quartic_two α θ] with x hx
  rw [hx]; congr 1; simp [quarticScorePolyTwo, sub_eq_add_neg]

private theorem coeFn_bellRemLp_two_eval_quartic (α θ : ℝ) :
    (bellRemLp volume (quarticDensity α) 2 θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x * (quarticBellRemPolyTwo α).eval (x - θ) := by
  filter_upwards [coeFn_bellRemLp_quartic_two α θ] with x hx
  rw [hx]; congr 1
  simp only [quarticBellRemPolyTwo, quarticScorePolyOne, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

/-- Inner product $\langle W_2, \widetilde{Y}_1 \rangle = 12 \mu_\alpha + 3 \alpha$. -/
theorem inner_bellRemLp_two_scoreImageLp_one_quartic (α θ : ℝ) :
    ⟪bellRemLp volume (quarticDensity α) 2 θ,
      scoreImageLp volume (quarticDensity α) 1 θ⟫_ℝ =
      12 * quarticMeanOffset α + 3 * α := by
  let P1 := quarticScorePolyOne α
  let PW := quarticBellRemPolyTwo α
  rw [inner_sqrtDensity_poly_quartic (coeFn_bellRemLp_two_eval_quartic α θ)
    (coeFn_scoreImageLp_one_eval_quartic α θ)]
  have hst := integral_eval_mul_cubic_quarticDensity_zero α PW
  have hlhs : (fun t : ℝ ↦ (PW.eval t * P1.eval t) * quarticDensity α 0 t) =
      fun t ↦ PW.eval t * (4 * t ^ 3 + 3 * α * t ^ 2) * quarticDensity α 0 t := by
    ext t; congr 1; simp [P1, quarticScorePolyOne]
  let Q : ℝ[X] := C (6 : ℝ) * X ^ 2 + C (3 * α) * X
  have hrhs : (fun t : ℝ ↦ (Polynomial.derivative PW).eval t * quarticDensity α 0 t) =
      fun t ↦ Q.eval t * (4 * t ^ 3 + 3 * α * t ^ 2) * quarticDensity α 0 t := by
    ext t; congr 1; simp [PW, quarticBellRemPolyTwo, quarticScorePolyOne, Q]; ring
  have hst2 := integral_eval_mul_cubic_quarticDensity_zero α Q
  have hrhs2 : (fun t : ℝ ↦ (Polynomial.derivative Q).eval t * quarticDensity α 0 t) =
      fun t ↦ (3 * α + 12 * t + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4) * quarticDensity α 0 t := by
    ext t; congr 1; simp [Q]; ring
  rw [hlhs, hst, hrhs, hst2, hrhs2, integral_quartic_deg4]; ring

/-- Inner product $\langle W_2, \widetilde{Y}_2 \rangle =
-15 - \frac{9}{4} \alpha^2 \mu_{2, \alpha}$. -/
theorem inner_bellRemLp_two_scoreImageLp_two_quartic (α θ : ℝ) :
    ⟪bellRemLp volume (quarticDensity α) 2 θ,
      scoreImageLp volume (quarticDensity α) 2 θ⟫_ℝ =
      -15 - (9 / 4 : ℝ) * α ^ 2 * quarticMomentTwo α := by
  let P1 := quarticScorePolyOne α
  let P2 := quarticScorePolyTwo α
  let PW := quarticBellRemPolyTwo α
  rw [inner_sqrtDensity_poly_quartic (coeFn_bellRemLp_two_eval_quartic α θ)
    (coeFn_scoreImageLp_two_eval_quartic α θ)]
  let Q : ℝ[X] := C (1 / 4 : ℝ) * P1 * P2
  have hlhs : (fun t : ℝ ↦ (PW.eval t * P2.eval t) * quarticDensity α 0 t) =
      fun t ↦ Q.eval t * (4 * t ^ 3 + 3 * α * t ^ 2) * quarticDensity α 0 t := by
    ext t; congr 1
    simp [PW, P1, P2, Q, quarticBellRemPolyTwo, quarticScorePolyOne, quarticScorePolyTwo]; ring
  have hst := integral_eval_mul_cubic_quarticDensity_zero α Q
  have hrhs : (fun t : ℝ ↦ (Polynomial.derivative Q).eval t * quarticDensity α 0 t) =
      fun t ↦ (0 + 0 * t + (-(27 / 2 : ℝ) * α ^ 2) * t ^ 2 + (-60 * α) * t ^ 3 +
        (-60) * t ^ 4) * quarticDensity α 0 t := by
    ext t; congr 1
    simp [Q, P1, P2, quarticScorePolyOne, quarticScorePolyTwo]; ring
  rw [hlhs, hst, hrhs, integral_quartic_deg4]; ring

/-- Squared norm $\langle W_2, W_2 \rangle =
\frac{45}{4} + \frac{27}{16} \alpha^2 \mu_{2, \alpha}$. -/
theorem inner_bellRemLp_two_self_quartic (α θ : ℝ) :
    ⟪bellRemLp volume (quarticDensity α) 2 θ,
      bellRemLp volume (quarticDensity α) 2 θ⟫_ℝ =
      45 / 4 + (27 / 16 : ℝ) * α ^ 2 * quarticMomentTwo α := by
  let P1 := quarticScorePolyOne α
  let P2 := quarticScorePolyTwo α
  let PW := quarticBellRemPolyTwo α
  rw [inner_sqrtDensity_poly_quartic (coeFn_bellRemLp_two_eval_quartic α θ)
    (coeFn_bellRemLp_two_eval_quartic α θ)]
  let Q : ℝ[X] := C (1 / 16 : ℝ) * (P1 * (P1 * P1))
  have hlhs : (fun t : ℝ ↦ (PW.eval t * PW.eval t) * quarticDensity α 0 t) =
      fun t ↦ Q.eval t * (4 * t ^ 3 + 3 * α * t ^ 2) * quarticDensity α 0 t := by
    ext t; congr 1
    simp [PW, P1, Q, quarticBellRemPolyTwo, quarticScorePolyOne]; ring
  have hst := integral_eval_mul_cubic_quarticDensity_zero α Q
  have hrhs : (fun t : ℝ ↦ (Polynomial.derivative Q).eval t * quarticDensity α 0 t) =
      fun t ↦ (-(3 / 4 : ℝ)) * ((PW.eval t * P2.eval t) * quarticDensity α 0 t) := by
    ext t
    have hpoly_eq : (Polynomial.derivative Q).eval t =
        (-(3 / 4 : ℝ)) * (PW.eval t * P2.eval t) := by
      simp [Q, PW, P1, P2, quarticBellRemPolyTwo, quarticScorePolyOne, quarticScorePolyTwo]; ring
    rw [hpoly_eq]; ring
  have hW2 := inner_bellRemLp_two_scoreImageLp_two_quartic α θ
  rw [inner_sqrtDensity_poly_quartic (coeFn_bellRemLp_two_eval_quartic α θ)
    (coeFn_scoreImageLp_two_eval_quartic α θ)] at hW2
  rw [hlhs, hst, hrhs, integral_const_mul, hW2]; ring

/-- First jet Gram entry $\langle \eta_1, \eta_1 \rangle =
3 \mu_{2, \alpha} + \frac{3}{2} \alpha \mu_\alpha$. -/
theorem inner_jetLp_one_self_quartic (α θ : ℝ) :
    ⟪jetLp volume (quarticDensity α) 1 θ, jetLp volume (quarticDensity α) 1 θ⟫_ℝ =
      3 * quarticMomentTwo α + (3 / 2 : ℝ) * α * quarticMeanOffset α := by
  have hM := isRegularStatisticalModel_quartic α 1 θ
  rw [jetLp_one_eq_half_scoreImageLp hM le_rfl, inner_smul_left, inner_smul_right,
    inner_scoreImageLp_one_self_quartic]
  simp only [RCLike.conj_to_real]; ring

/-- Universal orthogonality $\langle \eta_1, \eta_2 \rangle = 0$ of the first two jets across the
location family `quarticDensity α`. -/
theorem inner_jetLp_one_two_quartic (α θ : ℝ) :
    ⟪jetLp volume (quarticDensity α) 1 θ, jetLp volume (quarticDensity α) 2 θ⟫_ℝ = 0 := by
  have hM := isRegularStatisticalModel_quartic α 2 θ
  rw [jetLp_one_eq_half_scoreImageLp hM (by decide), jetLp_eq_half_scoreImageLp_add_bellRemLp,
    inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left,
    real_inner_comm (bellRemLp volume (quarticDensity α) 2 θ)
      (scoreImageLp volume (quarticDensity α) 1 θ),
    inner_scoreImageLp_one_two_quartic, inner_bellRemLp_two_scoreImageLp_one_quartic]
  simp only [RCLike.conj_to_real]; ring

/-- Second jet Gram entry $\langle \eta_2, \eta_2 \rangle =
\frac{21}{4} + \frac{27}{16} \alpha^2 \mu_{2, \alpha}$. -/
theorem inner_jetLp_two_self_quartic (α θ : ℝ) :
    ⟪jetLp volume (quarticDensity α) 2 θ, jetLp volume (quarticDensity α) 2 θ⟫_ℝ =
      21 / 4 + (27 / 16 : ℝ) * α ^ 2 * quarticMomentTwo α := by
  rw [jetLp_eq_half_scoreImageLp_add_bellRemLp, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_comm (bellRemLp volume (quarticDensity α) 2 θ)
      (scoreImageLp volume (quarticDensity α) 2 θ),
    inner_scoreImageLp_two_self_quartic, inner_bellRemLp_two_scoreImageLp_two_quartic,
    inner_bellRemLp_two_self_quartic]
  simp only [RCLike.conj_to_real]; ring

/-- Inner product $\langle W_2, \eta_2 \rangle =
\frac{15}{4} + \frac{9}{16} \alpha^2 \mu_{2, \alpha}$. -/
theorem inner_bellRemLp_two_jetLp_two_quartic (α θ : ℝ) :
    ⟪bellRemLp volume (quarticDensity α) 2 θ, jetLp volume (quarticDensity α) 2 θ⟫_ℝ =
      15 / 4 + (9 / 16 : ℝ) * α ^ 2 * quarticMomentTwo α := by
  rw [jetLp_eq_half_scoreImageLp_add_bellRemLp, inner_add_right, inner_smul_right,
    inner_bellRemLp_two_scoreImageLp_two_quartic, inner_bellRemLp_two_self_quartic]
  ring

/-- Inner product $\langle \widetilde{Y}_2, \eta_2 \rangle =
3 + \frac{9}{4} \alpha^2 \mu_{2, \alpha}$. -/
theorem inner_scoreImageLp_two_jetLp_two_quartic (α θ : ℝ) :
    ⟪scoreImageLp volume (quarticDensity α) 2 θ, jetLp volume (quarticDensity α) 2 θ⟫_ℝ =
      3 + (9 / 4 : ℝ) * α ^ 2 * quarticMomentTwo α := by
  rw [jetLp_eq_half_scoreImageLp_add_bellRemLp, inner_add_right, inner_smul_right,
    real_inner_comm (bellRemLp volume (quarticDensity α) 2 θ)
      (scoreImageLp volume (quarticDensity α) 2 θ),
    inner_scoreImageLp_two_self_quartic, inner_bellRemLp_two_scoreImageLp_two_quartic]
  ring

/-- Unit correlation $\langle \widetilde{Z}_0, \widetilde{Y}_1 \rangle = 1$ for
`quarticLocationEst α`. -/
theorem inner_ambientErrorLp_scoreImageLp_one_quartic (α θ : ℝ) :
    ⟪ambientErrorLp volume (quarticDensity α) (quarticLocationEst α) θ,
      scoreImageLp volume (quarticDensity α) 1 θ⟫_ℝ = 1 := by
  have hM := isRegularStatisticalModel_quartic α 1 θ
  have hT := isUnbiasedRegularEstimator_quartic α θ
  have h := inner_ambientErrorLp_jetLp_one hM le_rfl hT
  rw [jetLp_one_eq_half_scoreImageLp hM le_rfl, inner_smul_right] at h
  linarith

/-- Cross inner product $\langle \widetilde{Z}_0, \widetilde{Y}_2 \rangle =
12 \mu_\alpha \mu_{2, \alpha} + 3 \alpha \mu_{2, \alpha} + 6 \alpha \mu_\alpha^2$. -/
theorem inner_ambientErrorLp_scoreImageLp_two_quartic (α θ : ℝ) :
    ⟪ambientErrorLp volume (quarticDensity α) (quarticLocationEst α) θ,
      scoreImageLp volume (quarticDensity α) 2 θ⟫_ℝ =
      12 * quarticMeanOffset α * quarticMomentTwo α +
        3 * α * quarticMomentTwo α + 6 * α * quarticMeanOffset α ^ 2 := by
  let PZ : ℝ[X] := X - C (quarticMeanOffset α)
  let P2 := quarticScorePolyTwo α
  have haeZ : (ambientErrorLp volume (quarticDensity α) (quarticLocationEst α) θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x * PZ.eval (x - θ) := by
    filter_upwards [coeFn_ambientErrorLp_quartic α θ] with x hx; rw [hx]; congr 1; simp [PZ]
  rw [inner_sqrtDensity_poly_quartic haeZ (coeFn_scoreImageLp_two_eval_quartic α θ)]
  have heq : (fun t : ℝ ↦ (PZ.eval t * P2.eval t) * quarticDensity α 0 t) =
      fun t ↦ (0 + (6 * α * quarticMeanOffset α) * t +
        (12 * quarticMeanOffset α - 6 * α) * t ^ 2 + (-12) * t ^ 3 + 0 * t ^ 4) *
        quarticDensity α 0 t := by
    ext t; congr 1; simp [PZ, P2, quarticScorePolyTwo]; ring
  rw [heq, integral_quartic_deg4]; ring

/-- Cross inner product $\langle \widetilde{Z}_0, W_2 \rangle =
-3 \mu_\alpha \mu_{2, \alpha} - \frac{3}{4} \alpha \mu_{2, \alpha} -
\frac{3}{2} \alpha \mu_\alpha^2$. -/
theorem inner_ambientErrorLp_bellRemLp_two_quartic (α θ : ℝ) :
    ⟪ambientErrorLp volume (quarticDensity α) (quarticLocationEst α) θ,
      bellRemLp volume (quarticDensity α) 2 θ⟫_ℝ =
      -3 * quarticMeanOffset α * quarticMomentTwo α -
        (3 / 4 : ℝ) * α * quarticMomentTwo α - (3 / 2 : ℝ) * α * quarticMeanOffset α ^ 2 := by
  let P1 := quarticScorePolyOne α
  let P2 := quarticScorePolyTwo α
  let PZ : ℝ[X] := X - C (quarticMeanOffset α)
  let PW := quarticBellRemPolyTwo α
  have haeZ : (ambientErrorLp volume (quarticDensity α) (quarticLocationEst α) θ : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x * PZ.eval (x - θ) := by
    filter_upwards [coeFn_ambientErrorLp_quartic α θ] with x hx; rw [hx]; congr 1; simp [PZ]
  rw [inner_sqrtDensity_poly_quartic haeZ (coeFn_bellRemLp_two_eval_quartic α θ)]
  let Q : ℝ[X] := C (1 / 4 : ℝ) * PZ * P1
  have hlhs : (fun t : ℝ ↦ (PZ.eval t * PW.eval t) * quarticDensity α 0 t) =
      fun t ↦ Q.eval t * (4 * t ^ 3 + 3 * α * t ^ 2) * quarticDensity α 0 t := by
    ext t; congr 1; simp [PZ, PW, P1, Q, quarticBellRemPolyTwo, quarticScorePolyOne]; ring
  have hst := integral_eval_mul_cubic_quarticDensity_zero α Q
  have hY1_zero : ∫ t : ℝ, P1.eval t * quarticDensity α 0 t = 0 := by
    have h0 := integral_eval_mul_cubic_quarticDensity_zero α 1
    have h1 : (fun u : ℝ ↦ (1 : ℝ[X]).eval u * (4 * u ^ 3 + 3 * α * u ^ 2) *
        quarticDensity α 0 u) = fun u ↦ P1.eval u * quarticDensity α 0 u := by
      ext u; congr 1; simp [P1, quarticScorePolyOne]
    rw [h1] at h0; simpa using h0
  have hrhs : (fun t : ℝ ↦ (Polynomial.derivative Q).eval t * quarticDensity α 0 t) =
      fun t ↦ (1 / 4 : ℝ) * (P1.eval t * quarticDensity α 0 t) -
        (1 / 4 : ℝ) * ((PZ.eval t * P2.eval t) * quarticDensity α 0 t) := by
    ext t
    have hpoly_eq : (Polynomial.derivative Q).eval t =
        (1 / 4 : ℝ) * P1.eval t - (1 / 4 : ℝ) * (PZ.eval t * P2.eval t) := by
      simp [Q, PZ, P1, P2, quarticScorePolyOne, quarticScorePolyTwo]; ring
    rw [hpoly_eq]; ring
  have hZ2 := inner_ambientErrorLp_scoreImageLp_two_quartic α θ
  rw [inner_sqrtDensity_poly_quartic haeZ (coeFn_scoreImageLp_two_eval_quartic α θ)] at hZ2
  have iP1 : Integrable (fun t : ℝ ↦ P1.eval t * quarticDensity α 0 t) volume := by
    simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc]
    exact integrable_finsetSum _ fun k _ ↦ (integrable_pow_quarticDensity_zero α k).const_mul _
  have iZP2 : Integrable (fun t : ℝ ↦ (PZ.eval t * P2.eval t) * quarticDensity α 0 t) volume := by
    have hmul : (fun t : ℝ ↦ (PZ.eval t * P2.eval t) * quarticDensity α 0 t) =
        fun t ↦ (PZ * P2).eval t * quarticDensity α 0 t := by ext t; simp
    rw [hmul]; simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc]
    exact integrable_finsetSum _ fun k _ ↦ (integrable_pow_quarticDensity_zero α k).const_mul _
  rw [hlhs, hst, hrhs, integral_sub (iP1.const_mul _) (iZP2.const_mul _),
    integral_const_mul, integral_const_mul, hY1_zero, hZ2]
  ring

/-- Linear independence of the first two jets $(\eta_1, \eta_2)$ in $L^2(\mathrm{volume})$ for
`quarticDensity α` at every `α θ : ℝ`. -/
theorem linearIndependent_jetTuple_quartic_two (α θ : ℝ) :
    LinearIndependent ℝ (jetTuple volume (quarticDensity α) 2 θ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let P : Fin 2 → ℝ[X] :=
    ![2 * X ^ 3 + C ((3 / 2 : ℝ) * α) * X ^ 2,
      4 * X ^ 6 + C (6 * α) * X ^ 5 + C ((9 / 4 : ℝ) * α ^ 2) * X ^ 4 -
        6 * X ^ 2 - C (3 * α) * X]
  have hv : ∀ i : Fin 2, (jetTuple volume (quarticDensity α) 2 θ i : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x * (P i).eval (x - θ) := by
    intro i; fin_cases i
    · filter_upwards [coeFn_jetLp_quartic_one α θ] with x hx; simpa [P] using hx
    · filter_upwards [coeFn_jetLp_quartic_two α θ] with x hx; simpa [P, sub_eq_add_neg] using hx
  have hP := polynomial_eq_zero_of_sum_lp_eq_zero hv hc
  rw [Fin.sum_univ_two] at hP
  have hc1 : c 1 = 0 := by
    have h6 := congrArg (fun q : ℝ[X] ↦ q.coeff 6) hP
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, mul_sub,
      Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X] at h6
    norm_num at h6; linarith
  have hc0 : c 0 = 0 := by
    have h3 := congrArg (fun q : ℝ[X] ↦ q.coeff 3) hP
    simp only [P, hc1, C_0, zero_mul, add_zero, Matrix.cons_val_zero, mul_add,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_X_pow] at h3
    norm_num at h3; linarith
  intro i; fin_cases i
  · exact hc0
  · exact hc1

/-- Linear independence of the first two score images $(\widetilde{Y}_1, \widetilde{Y}_2)$ in
$L^2(\mathrm{volume})$ for `quarticDensity α` at every `α θ : ℝ`. -/
theorem linearIndependent_scoreImageTuple_quartic_two (α θ : ℝ) :
    LinearIndependent ℝ (scoreImageTuple volume (quarticDensity α) 2 θ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let P : Fin 2 → ℝ[X] := ![4 * X ^ 3 + C (3 * α) * X ^ 2, C (-12) * X ^ 2 - C (6 * α) * X]
  have hv : ∀ i : Fin 2, (scoreImageTuple volume (quarticDensity α) 2 θ i : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ sqrtDensity (quarticDensity α) θ x * (P i).eval (x - θ) := by
    intro i; fin_cases i
    · filter_upwards [coeFn_scoreImageLp_quartic_one α θ] with x hx; simpa [P] using hx
    · filter_upwards [coeFn_scoreImageLp_quartic_two α θ] with x hx
      simpa [P, sub_eq_add_neg] using hx
  have hP := polynomial_eq_zero_of_sum_lp_eq_zero hv hc
  rw [Fin.sum_univ_two] at hP
  have hc0 : c 0 = 0 := by
    have h3 := congrArg (fun q : ℝ[X] ↦ q.coeff 3) hP
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, mul_sub,
      Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X] at h3
    norm_num at h3; linarith
  have hc1 : c 1 = 0 := by
    rw [hc0, C_0, zero_mul, zero_add] at hP
    have h2 := congrArg (fun q : ℝ[X] ↦ q.coeff 2) hP
    simp only [P, Matrix.cons_val_one, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h2
    have h2' : c 1 * (C (-12 : ℝ) * X ^ 2 - C (6 * α) * X).coeff 2 = 0 := h2
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X] at h2'
    norm_num at h2'; linarith
  intro i; fin_cases i
  · exact hc0
  · exact hc1

/-- Linear independence of the first two raw scores $(Y_1, Y_2)$ in $L^2(P_\theta)$ for
`quarticDensity α` at every `α θ : ℝ`. -/
theorem linearIndependent_scoreTuple_quartic_two (α θ : ℝ) :
    LinearIndependent ℝ (scoreTuple volume (quarticDensity α) 2 θ) := by
  have hM := isRegularStatisticalModel_quartic α 2 θ
  rw [linearIndependent_scoreTuple_iff_scoreImageTuple hM le_rfl]
  exact linearIndependent_scoreImageTuple_quartic_two α θ

end QuarticJetsAndMoments

end Papers.arxiv_2509_17886
