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

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2206_10452.MetaAlgorithm

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.Independence.Integration

/-!
# Randomized DIANA (`Rand-DIANA`)

Formalization of Randomized DIANA (`Rand-DIANA`) from Shulgin and Richtárik, *Shifted Compression
Framework: Generalizations and Improvements* (`arXiv:2206.10452v1`), proved under standard Lean
axioms: reference-point update `\label{eq:r_diana_shift}`, variance potential `randDianaSigma`,
Lyapunov function `randDianaLyapunov`, Lemma 5 (`lemma_randDiana_sigma`), Theorem 4
(`randDiana_convergence`), and the exact iteration complexity
calculation (`randDiana_complexity_eq`).

## Main declarations

- **Algorithm state, measures & Lyapunov potential**:
  `Papers.arxiv_2206_10452.randDianaRefUpdate`,
  `Papers.arxiv_2206_10452.randDianaShifts`,
  `Papers.arxiv_2206_10452.randDianaStep`,
  `Papers.arxiv_2206_10452.randDianaStepMeasure`,
  `Papers.arxiv_2206_10452.randDianaTrajMeasure`,
  `Papers.arxiv_2206_10452.randDianaTraj`,
  `Papers.arxiv_2206_10452.randDianaSigma`,
  `Papers.arxiv_2206_10452.randDianaLyapunov`.
- **Lemma 5 (`arxiv.tex:1036-1076`)**:
  `Papers.arxiv_2206_10452.integral_dcgdShiftEstimator_randDiana`,
  `Papers.arxiv_2206_10452.integral_norm_dcgdShiftEstimator_randDiana_sub_opt_sq_le`,
  `Papers.arxiv_2206_10452.integral_randDianaSigma_refUpdate_le`,
  `Papers.arxiv_2206_10452.lemma_randDiana_sigma`.
- **Theorem 4 (`\label{thm:r_diana_shift}`, `arxiv.tex:478-497`) & complexity**:
  `Papers.arxiv_2206_10452.randDiana_convergence`,
  `Papers.arxiv_2206_10452.randDiana_complexity_eq`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2206.10452v1`):
- Reference-point shift update (`\label{eq:r_diana_shift}`, `arxiv.tex:466-475`, `1020-1035`):
  `randDianaRefUpdate`, `randDianaShifts`, `randDianaStep`, `randDianaStepMeasure`,
  `randDianaTrajMeasure`, `randDianaTraj`.
- Shift variance & Lyapunov function (`arxiv.tex:490`, `1039`): `randDianaSigma`,
  `randDianaLyapunov`.
- Lemma 5 (`arxiv.tex:1036-1076`): `lemma_randDiana_sigma`.
- Theorem 4 (`\label{thm:r_diana_shift}`, `arxiv.tex:478-492`, `1075`): `randDiana_convergence`.
- Complexity calculation (`arxiv.tex:493-497`): `randDiana_complexity_eq`.

## Formalization Notes

In `arxiv.tex:493-497`, under $M = \frac{4\omega}{n p_m}$ and $p_i \equiv p = \frac{1}{\omega + 1}$
with $\gamma = \big((1 + \frac{2\omega}{n}) L_{\max} + M p L_{\max}\big)^{-1}$, the printed
complexity identity omits numerical constants $6$ and $2$, writing
$\max\{\frac{L_{\max}}{\mu}(1 + \frac{\omega}{n}), \omega + 1\}$ instead of the exact algebraic
value $\max\{\frac{L_{\max}}{\mu}(1 + \frac{6\omega}{n}), 2(\omega + 1)\}$ established in
`randDiana_complexity_eq`.
-/

public section

open MeasureTheory ProbabilityTheory Optimization Set
open scoped BigOperators ENNReal InnerProductSpace NNReal unitInterval

namespace Papers.arxiv_2206_10452

/-! ### Randomized DIANA State, Product Measures, and Lyapunov Potential -/

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Randomized DIANA reference-point update (`\label{eq:r_diana_shift}`, `arxiv.tex:466-474`):
$w_i^{k+1} = x^k$ when the Bernoulli coin `(ξ i).1` is `true`, and $w_i^k$ otherwise. -/
def randDianaRefUpdate {n : ℕ} {Ξ : Fin n → Type*} {E : Type*}
    (x : E) (w : Fin n → E) (ξ : ∀ i, Bool × Ξ i) : Fin n → E :=
  fun i ↦ if (ξ i).1 then x else w i

theorem randDianaRefUpdate_def {n : ℕ} {Ξ : Fin n → Type*} {E : Type*}
    (x : E) (w : Fin n → E) (ξ : ∀ i, Bool × Ξ i) :
    randDianaRefUpdate x w ξ = fun i ↦ if (ξ i).1 then x else w i := by rfl

@[simp, grind =]
theorem randDianaRefUpdate_apply {n : ℕ} {Ξ : Fin n → Type*} {E : Type*}
    (x : E) (w : Fin n → E) (ξ : ∀ i, Bool × Ξ i) (i : Fin n) :
    randDianaRefUpdate x w ξ i = if (ξ i).1 then x else w i := by rfl

/-- Local gradient shifts $h_i^k = \nabla f_i(w_i^k)$ for `Rand-DIANA` (`arxiv.tex:468`). -/
noncomputable def randDianaShifts {n : ℕ} (f : Fin n → H → ℝ) (w : Fin n → H) : Fin n → H :=
  fun i ↦ gradient (f i) (w i)

theorem randDianaShifts_def {n : ℕ} (f : Fin n → H → ℝ) (w : Fin n → H) :
    randDianaShifts f w = fun i ↦ gradient (f i) (w i) := by rfl

@[simp, grind =]
theorem randDianaShifts_apply {n : ℕ} (f : Fin n → H → ℝ) (w : Fin n → H) (i : Fin n) :
    randDianaShifts f w i = gradient (f i) (w i) := by rfl

/-- One Markov transition step of `Rand-DIANA` on state $(x, w) \in H \times H^n$: updates $x$
via `dcgdShiftStep` using compressors `Q i (ξ i).2` and shifts `randDianaShifts f w`, and
updates reference points $w$ via `randDianaRefUpdate`. -/
noncomputable def randDianaStep {n : ℕ} {Ξ : Fin n → Type*}
    (Q : ∀ i, Ξ i → H → H) (f : Fin n → H → ℝ) (γ : ℝ)
    (s : H × (Fin n → H)) (ξ : ∀ i, Bool × Ξ i) : H × (Fin n → H) :=
  (dcgdShiftStep (fun i r ↦ Q i r.2) f γ (randDianaShifts f s.2) ξ s.1,
    randDianaRefUpdate s.1 s.2 ξ)

theorem randDianaStep_def {n : ℕ} {Ξ : Fin n → Type*} (Q : ∀ i, Ξ i → H → H)
    (f : Fin n → H → ℝ) (γ : ℝ) (s : H × (Fin n → H)) (ξ : ∀ i, Bool × Ξ i) :
    randDianaStep Q f γ s ξ =
      (dcgdShiftStep (fun i r ↦ Q i r.2) f γ (randDianaShifts f s.2) ξ s.1,
        randDianaRefUpdate s.1 s.2 ξ) := by rfl

@[simp, grind =]
theorem randDianaStep_apply {n : ℕ} {Ξ : Fin n → Type*} (Q : ∀ i, Ξ i → H → H)
    (f : Fin n → H → ℝ) (γ : ℝ) (s : H × (Fin n → H)) (ξ : ∀ i, Bool × Ξ i) :
    randDianaStep Q f γ s ξ =
      (dcgdShiftStep (fun i r ↦ Q i r.2) f γ (randDianaShifts f s.2) ξ s.1,
        randDianaRefUpdate s.1 s.2 ξ) := by rfl

/-- Single-step product probability measure across workers $i \in [n]$ combining independent
$\mathrm{Bernoulli}(p_i)$ coins and compressor noise $\mu_i$. -/
noncomputable def randDianaStepMeasure {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] (p : Fin n → I) (μ : ∀ i, Measure (Ξ i)) :
    Measure (∀ i, Bool × Ξ i) :=
  Measure.pi fun i : Fin n ↦ (bernoulliMeasure true false (p i)).prod (μ i)

theorem randDianaStepMeasure_def {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] (p : Fin n → I) (μ : ∀ i, Measure (Ξ i)) :
    randDianaStepMeasure p μ =
      Measure.pi fun i : Fin n ↦ (bernoulliMeasure true false (p i)).prod (μ i) := by rfl

instance instIsProbabilityMeasureRandDianaStepMeasure {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] (p : Fin n → I) (μ : ∀ i, Measure (Ξ i))
    [∀ i, IsProbabilityMeasure (μ i)] : IsProbabilityMeasure (randDianaStepMeasure p μ) := by
  rw [randDianaStepMeasure_def]; infer_instance

/-- Infinite i.i.d. trajectory probability measure for `Rand-DIANA`. -/
noncomputable def randDianaTrajMeasure {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] (p : Fin n → I) (μ : ∀ i, Measure (Ξ i)) :
    Measure (ℕ → ∀ i, Bool × Ξ i) :=
  Measure.infinitePi fun _ : ℕ ↦ randDianaStepMeasure p μ

theorem randDianaTrajMeasure_def {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] (p : Fin n → I) (μ : ∀ i, Measure (Ξ i)) :
    randDianaTrajMeasure p μ =
      Measure.infinitePi fun _ : ℕ ↦ randDianaStepMeasure p μ := by rfl

instance instIsProbabilityMeasureRandDianaTrajMeasure {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] (p : Fin n → I) (μ : ∀ i, Measure (Ξ i))
    [∀ i, IsProbabilityMeasure (μ i)] : IsProbabilityMeasure (randDianaTrajMeasure p μ) := by
  rw [randDianaTrajMeasure_def]; infer_instance

/-- Full stochastic trajectory `(x^k, w^k)` of `Rand-DIANA` starting from `(x₀, w₀)`. -/
noncomputable def randDianaTraj {n : ℕ} {Ξ : Fin n → Type*} (Q : ∀ i, Ξ i → H → H)
    (f : Fin n → H → ℝ) (γ : ℝ) (s₀ : H × (Fin n → H)) :
    ℕ → (ℕ → ∀ i, Bool × Ξ i) → H × (Fin n → H) :=
  iidTraj (randDianaStep Q f γ) s₀

theorem randDianaTraj_def {n : ℕ} {Ξ : Fin n → Type*} (Q : ∀ i, Ξ i → H → H)
    (f : Fin n → H → ℝ) (γ : ℝ) (s₀ : H × (Fin n → H)) :
    randDianaTraj Q f γ s₀ = iidTraj (randDianaStep Q f γ) s₀ := by rfl

@[simp, grind =]
theorem randDianaTraj_zero {n : ℕ} {Ξ : Fin n → Type*} (Q : ∀ i, Ξ i → H → H)
    (f : Fin n → H → ℝ) (γ : ℝ) (s₀ : H × (Fin n → H)) (ω : ℕ → ∀ i, Bool × Ξ i) :
    randDianaTraj Q f γ s₀ 0 ω = s₀ :=
  iidTraj_zero (randDianaStep Q f γ) s₀ ω

@[simp, grind =]
theorem randDianaTraj_succ {n : ℕ} {Ξ : Fin n → Type*} (Q : ∀ i, Ξ i → H → H)
    (f : Fin n → H → ℝ) (γ : ℝ) (s₀ : H × (Fin n → H)) (k : ℕ) (ω : ℕ → ∀ i, Bool × Ξ i) :
    randDianaTraj Q f γ s₀ (k + 1) ω =
      randDianaStep Q f γ (randDianaTraj Q f γ s₀ k ω) (ω k) :=
  iidTraj_succ (randDianaStep Q f γ) s₀ k ω

/-- Shift variance potential $\sigma^k = \frac{1}{n} \sum_{i=1}^n \|\nabla f_i(w_i^k) -
\nabla f_i(x^\star)\|^2$ (`arxiv.tex:1039`). -/
noncomputable def randDianaSigma {n : ℕ} (f : Fin n → H → ℝ) (xStar : H) (w : Fin n → H) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) (w i) - gradient (f i) xStar‖ ^ 2

theorem randDianaSigma_def {n : ℕ} (f : Fin n → H → ℝ) (xStar : H) (w : Fin n → H) :
    randDianaSigma f xStar w =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) (w i) - gradient (f i) xStar‖ ^ 2 := by rfl

theorem randDianaSigma_nonneg {n : ℕ} (f : Fin n → H → ℝ) (xStar : H) (w : Fin n → H) :
    0 ≤ randDianaSigma f xStar w := by
  rw [randDianaSigma_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Lyapunov function $V^k = \|x^k - x^\star\|^2 + M \gamma^2 \sigma^k$ for `Rand-DIANA`
(`arxiv.tex:490`). -/
noncomputable def randDianaLyapunov {n : ℕ} (f : Fin n → H → ℝ) (M γ : ℝ) (xStar : H)
    (s : H × (Fin n → H)) : ℝ :=
  ‖s.1 - xStar‖ ^ 2 + M * γ ^ 2 * randDianaSigma f xStar s.2

theorem randDianaLyapunov_def {n : ℕ} (f : Fin n → H → ℝ) (M γ : ℝ) (xStar : H)
    (s : H × (Fin n → H)) :
    randDianaLyapunov f M γ xStar s =
      ‖s.1 - xStar‖ ^ 2 + M * γ ^ 2 * randDianaSigma f xStar s.2 := by rfl

theorem randDianaLyapunov_nonneg {n : ℕ} (f : Fin n → H → ℝ) {M : ℝ} (hM : 0 ≤ M) (γ : ℝ)
    (xStar : H) (s : H × (Fin n → H)) : 0 ≤ randDianaLyapunov f M γ xStar s := by
  rw [randDianaLyapunov_def]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg hM (sq_nonneg γ)) (randDianaSigma_nonneg f xStar s.2))

end Definitions

/-! ### Lemma 5: Unbiasedness, Expected Smoothness, and $\sigma^{k+1}$ Recursion -/

section Lemma5

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem maxParam_mul_left {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 ≤ c) (v : Fin n → ℝ) :
    maxParam (fun i ↦ c * v i) = c * maxParam v := by
  refine le_antisymm (maxParam_le_iff.mpr fun i ↦ mul_le_mul_of_nonneg_left (le_maxParam v i) hc) ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  rw [maxParam_def, hi]; exact le_maxParam (fun j ↦ c * v j) i

private theorem isUnbiasedCompressor_prod_snd {Ξ₀ Ξ₁ E : Type*}
    [MeasurableSpace Ξ₀] [MeasurableSpace Ξ₁] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Ξ₁ → E → E} {μ₀ : Measure Ξ₀} {μ₁ : Measure Ξ₁}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {ω : ℝ}
    (hQ : IsUnbiasedCompressor Q μ₁ ω) :
    IsUnbiasedCompressor (fun r : Ξ₀ × Ξ₁ ↦ Q r.2) (μ₀.prod μ₁) ω := by
  rw [isUnbiasedCompressor_iff]
  refine ⟨fun u ↦ (hQ.memLp_apply u).comp_measurePreserving measurePreserving_snd,
    fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [integral_fun_snd (fun z ↦ Q z u), probReal_univ, one_smul, hQ.integral_eq u]
  · rw [integral_fun_snd (fun z ↦ ‖Q z u - u‖ ^ 2), probReal_univ, one_smul]
    exact hQ.integral_norm_sub_sq_le u

/-- **Lemma 5(1) (`arxiv.tex:1045`)**: the `Rand-DIANA` shifted gradient estimator is unbiased:
$\mathbb{E}[g^k \mid x^k, w^k] = \nabla f(x^k)$. -/
theorem integral_dcgdShiftEstimator_randDiana {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] {μ : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Q : ∀ i, Ξ i → H → H} {ω : ℝ} (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μ i) ω)
    {f : Fin n → H → ℝ} (hf : ∀ i, Differentiable ℝ (f i))
    (p : Fin n → I) (w : Fin n → H) (x : H) :
    ∫ ξ, dcgdShiftEstimator (fun i r ↦ Q i r.2) f (randDianaShifts f w) ξ x
        ∂(randDianaStepMeasure p μ) = gradient (TauCeti.finiteSumObj f) x := by
  rw [randDianaStepMeasure_def]
  exact integral_dcgdShiftEstimator
    (fun i ↦ isUnbiasedCompressor_prod_snd (μ₀ := bernoulliMeasure true false (p i)) (hQ i))
    hf (randDianaShifts f w) x

/-- **Lemma 5(2) (`arxiv.tex:1046-1047`)**: expected smoothness bound for `Rand-DIANA`:
$\mathbb{E}[\|g^k - \nabla f(x^\star)\|^2 \mid x^k, w^k] \le
2 \left(\frac{2\omega}{n} + 1\right) L_{\max} D_f(x^k, x^\star) +
\frac{2\omega}{n} \sigma^k$. -/
theorem integral_norm_dcgdShiftEstimator_randDiana_sub_opt_sq_le {n : ℕ} [NeZero n]
    [Nontrivial H] {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
    {μ : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Q : ∀ i, Ξ i → H → H} {ω : ℝ} (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μ i) ω)
    {f : Fin n → H → ℝ} {L : Fin n → ℝ}
    (hconv : ∀ i, ConvexOn ℝ univ (f i)) (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (p : Fin n → I) (w : Fin n → H) (x xStar : H) :
    ∫ ξ, ‖dcgdShiftEstimator (fun i r ↦ Q i r.2) f (randDianaShifts f w) ξ x -
        gradient (TauCeti.finiteSumObj f) xStar‖ ^ 2 ∂(randDianaStepMeasure p μ) ≤
      2 * ((2 * ω / (n : ℝ) + 1) * maxParam L) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        (2 * ω / (n : ℝ)) * randDianaSigma f xStar w := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hω : 0 ≤ ω := (hQ 0).nonneg
  have hbase := integral_norm_dcgdShiftEstimator_sub_opt_sq_le
    (fun i ↦ isUnbiasedCompressor_prod_snd (μ₀ := bernoulliMeasure true false (p i)) (hQ i))
    (fun _ ↦ hω) hconv hsmooth (isLSmooth_finiteSumObj_maxParam hsmooth) (randDianaShifts f w)
    x xStar
  rw [← randDianaStepMeasure_def] at hbase
  have hc1 : 2 * (2 / (n : ℝ) * maxParam (fun i ↦ ω * L i) + maxParam L) =
      2 * ((2 * ω / (n : ℝ) + 1) * maxParam L) := by rw [maxParam_mul_left hω L]; ring
  have hc2 : 2 / (n : ℝ) ^ 2 *
      ∑ i : Fin n, ω * ‖randDianaShifts f w i - gradient (f i) xStar‖ ^ 2 =
      (2 * ω / (n : ℝ)) * randDianaSigma f xStar w := by
    rw [randDianaSigma_def, ← Finset.mul_sum]; simp only [randDianaShifts_apply]
    field_simp [hn_pos.ne']
  rw [hc1, hc2] at hbase; exact hbase

private theorem integrable_randDianaSigma_term_prod {Ξ₀ : Type*} [MeasurableSpace Ξ₀]
    (μ₀ : Measure Ξ₀) [IsProbabilityMeasure μ₀] (p₀ : I) (f₀ : H → ℝ) (xStar x w₀ : H) :
    Integrable (fun r : Bool × Ξ₀ ↦
      ‖gradient f₀ (if r.1 then x else w₀) - gradient f₀ xStar‖ ^ 2)
      ((bernoulliMeasure true false p₀).prod μ₀) :=
  measurePreserving_fst.integrable_comp_of_integrable (integrable_bernoulliMeasure true false p₀
    (fun b ↦ ‖gradient f₀ (if b then x else w₀) - gradient f₀ xStar‖ ^ 2))

private theorem integrable_randDianaSigma_term_pi {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] (μ : ∀ i, Measure (Ξ i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : Fin n → I) (f : Fin n → H → ℝ) (xStar x : H) (w : Fin n → H) (i : Fin n) :
    Integrable (fun ξ : ∀ j, Bool × Ξ j ↦
      ‖gradient (f i) (if (ξ i).1 then x else w i) - gradient (f i) xStar‖ ^ 2)
      (randDianaStepMeasure p μ) := by
  rw [randDianaStepMeasure_def]
  exact (measurePreserving_eval (fun j : Fin n ↦ (bernoulliMeasure true false (p j)).prod (μ j))
    i).integrable_comp_of_integrable
      (integrable_randDianaSigma_term_prod (μ i) (p i) (f i) xStar x (w i))

private theorem integrable_randDianaSigma_refUpdate {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] {μ : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μ i)]
    (p : Fin n → I) (f : Fin n → H → ℝ) (xStar x : H) (w : Fin n → H) :
    Integrable (fun ξ : ∀ i, Bool × Ξ i ↦
      randDianaSigma f xStar (randDianaRefUpdate x w ξ)) (randDianaStepMeasure p μ) := by
  simp only [randDianaSigma_def, randDianaRefUpdate_apply]
  exact (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_randDianaSigma_term_pi μ p f xStar x w i).const_mul (n : ℝ)⁻¹

/-- **Lemma 5(3) (`arxiv.tex:1048`, `1058-1073`)**: expected contraction recursion for
$\sigma^{k+1}$:
$\mathbb{E}[\sigma^{k+1} \mid x^k, w^k] \le
2 \max_i(p_i L_i) D_f(x^k, x^\star) + (1 - \min_i p_i)\sigma^k$. -/
theorem integral_randDianaSigma_refUpdate_le {n : ℕ} [NeZero n] {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] {μ : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : Fin n → H → ℝ} {L : Fin n → ℝ}
    (hconv : ∀ i, ConvexOn ℝ univ (f i)) (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (p : Fin n → I) (xStar x : H) (w : Fin n → H) :
    ∫ ξ, randDianaSigma f xStar (randDianaRefUpdate x w ξ) ∂(randDianaStepMeasure p μ) ≤
      2 * maxParam (fun i ↦ (p i : ℝ) * L i) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        (1 - minParam (fun i ↦ (p i : ℝ))) * randDianaSigma f xStar w := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hdf : ∀ i, Differentiable ℝ (f i) := fun i ↦ (hsmooth i).differentiable
  have hterm_eq : ∀ i : Fin n,
      ∫ ξ, ‖gradient (f i) (if (ξ i).1 then x else w i) - gradient (f i) xStar‖ ^ 2
          ∂(randDianaStepMeasure p μ) =
        (p i : ℝ) * ‖gradient (f i) x - gradient (f i) xStar‖ ^ 2 +
          (1 - (p i : ℝ)) * ‖gradient (f i) (w i) - gradient (f i) xStar‖ ^ 2 := fun i ↦ by
    let g : Bool → ℝ :=
      fun b ↦ ‖gradient (f i) (if b then x else w i) - gradient (f i) xStar‖ ^ 2
    have hg_prod := integrable_randDianaSigma_term_prod (μ i) (p i) (f i) xStar x (w i)
    rw [randDianaStepMeasure_def,
      integral_comp_eval (X := fun j : Fin n ↦ Bool × Ξ j)
        (f := fun r : Bool × Ξ i ↦ g r.1) hg_prod.aestronglyMeasurable,
      integral_fun_fst g, probReal_univ, one_smul, integral_bernoulliMeasure]
    simp only [g, ite_true, Bool.false_eq_true, ite_false, smul_eq_mul]
  have hpt : ∀ i : Fin n,
      (p i : ℝ) * ‖gradient (f i) x - gradient (f i) xStar‖ ^ 2 +
        (1 - (p i : ℝ)) * ‖gradient (f i) (w i) - gradient (f i) xStar‖ ^ 2 ≤
      2 * maxParam (fun j ↦ (p j : ℝ) * L j) * bregmanDivergence (f i) x xStar +
        (1 - minParam (fun j ↦ (p j : ℝ))) *
          ‖gradient (f i) (w i) - gradient (f i) xStar‖ ^ 2 := fun i ↦ by
    have hsm := bregman_smooth_ineq (hconv i) (hsmooth i) x xStar
    have hbreg_nn := bregmanDivergence_nonneg_of_convexOn (hconv i) (hdf i) x xStar
    have hmax := le_maxParam (fun j ↦ (p j : ℝ) * L j) i
    have h1a := mul_le_mul_of_nonneg_left hsm (p i).2.1
    have h2 := mul_le_mul_of_nonneg_right
      (sub_le_sub_left (minParam_le (fun j ↦ (p j : ℝ)) i) 1)
      (sq_nonneg ‖gradient (f i) (w i) - gradient (f i) xStar‖)
    nlinarith
  simp only [randDianaSigma_def, randDianaRefUpdate_apply]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_randDianaSigma_term_pi μ p f xStar x w i]
  simp_rw [hterm_eq]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((p i : ℝ) * ‖gradient (f i) x - gradient (f i) xStar‖ ^ 2 +
          (1 - (p i : ℝ)) * ‖gradient (f i) (w i) - gradient (f i) xStar‖ ^ 2)
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
          (2 * maxParam (fun j ↦ (p j : ℝ) * L j) * bregmanDivergence (f i) x xStar +
            (1 - minParam (fun j ↦ (p j : ℝ))) *
              ‖gradient (f i) (w i) - gradient (f i) xStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) (inv_nonneg.mpr hn_pos.le)
    _ = 2 * maxParam (fun j ↦ (p j : ℝ) * L j) *
          bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        (1 - minParam (fun j ↦ (p j : ℝ))) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) (w i) - gradient (f i) xStar‖ ^ 2) := by
        rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum,
          bregmanDivergence_finiteSumObj hdf x xStar]; ring

/-- **Lemma 5 (`arxiv.tex:1036-1076`)**: combined unbiasedness, expected smoothness, and
$\sigma^{k+1}$ contraction inequalities for `Rand-DIANA`. -/
theorem lemma_randDiana_sigma {n : ℕ} [NeZero n] [Nontrivial H] {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] {μ : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Q : ∀ i, Ξ i → H → H} {ω : ℝ} (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μ i) ω)
    {f : Fin n → H → ℝ} {L : Fin n → ℝ}
    (hconv : ∀ i, ConvexOn ℝ univ (f i)) (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (p : Fin n → I) (w : Fin n → H) (x xStar : H) :
    (∫ ξ, dcgdShiftEstimator (fun i r ↦ Q i r.2) f (randDianaShifts f w) ξ x
          ∂(randDianaStepMeasure p μ) = gradient (TauCeti.finiteSumObj f) x) ∧
      (∫ ξ, ‖dcgdShiftEstimator (fun i r ↦ Q i r.2) f (randDianaShifts f w) ξ x -
          gradient (TauCeti.finiteSumObj f) xStar‖ ^ 2 ∂(randDianaStepMeasure p μ) ≤
        2 * ((2 * ω / (n : ℝ) + 1) * maxParam L) *
            bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
          (2 * ω / (n : ℝ)) * randDianaSigma f xStar w) ∧
      (∫ ξ, randDianaSigma f xStar (randDianaRefUpdate x w ξ) ∂(randDianaStepMeasure p μ) ≤
        2 * maxParam (fun i ↦ (p i : ℝ) * L i) *
            bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
          (1 - minParam (fun i ↦ (p i : ℝ))) * randDianaSigma f xStar w) :=
  ⟨integral_dcgdShiftEstimator_randDiana hQ (fun i ↦ (hsmooth i).differentiable) p w x,
    integral_norm_dcgdShiftEstimator_randDiana_sub_opt_sq_le hQ hconv hsmooth p w x xStar,
    integral_randDianaSigma_refUpdate_le hconv hsmooth p xStar x w⟩

end Lemma5

/-! ### Theorem 4 and Complexity Calculation -/

section Theorem4

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem measurable_randDianaStep {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {Q : ∀ i, Ξ i → H → H} (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i)))
    {f : Fin n → H → ℝ} {L : Fin n → ℝ}
    (hconv : ∀ i, ConvexOn ℝ univ (f i)) (hsmooth : ∀ i, IsLSmooth (L i) (f i)) (γ : ℝ) :
    Measurable (Function.uncurry (randDianaStep Q f γ)) := by
  have hgrad : ∀ i : Fin n, Measurable (gradient (f i)) := fun i ↦
    ((hsmooth i).continuous_gradient (hconv i)).measurable
  have hfst : Measurable (fun q : (H × (Fin n → H)) × (∀ i, Bool × Ξ i) ↦
      dcgdShiftStep (fun i r ↦ Q i r.2) f γ (randDianaShifts f q.1.2) q.2 q.1.1) := by
    simp only [dcgdShiftStep_apply, dcgdShiftEstimator_apply, randDianaShifts_apply]
    refine (measurable_fst.comp measurable_fst).sub (Measurable.const_smul
      (Measurable.const_smul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) (n : ℝ)⁻¹) γ)
    have hw_i : Measurable (fun q : (H × (Fin n → H)) × (∀ i, Bool × Ξ i) ↦
        gradient (f i) (q.1.2 i)) :=
      (hgrad i).comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
    have hx_i : Measurable (fun q : (H × (Fin n → H)) × (∀ i, Bool × Ξ i) ↦
        gradient (f i) q.1.1) := (hgrad i).comp (measurable_fst.comp measurable_fst)
    exact hw_i.add ((hQ_meas i).comp
      ((measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)).prodMk (hx_i.sub hw_i)))
  have hsnd : Measurable (fun q : (H × (Fin n → H)) × (∀ i, Bool × Ξ i) ↦
      randDianaRefUpdate q.1.1 q.1.2 q.2) := by
    rw [measurable_pi_iff]
    refine fun i ↦ ?_
    simp only [randDianaRefUpdate_apply]
    have hset : MeasurableSet
        {q : (H × (Fin n → H)) × (∀ i, Bool × Ξ i) | (q.2 i).1 = true} :=
      (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))
        (measurableSet_singleton true)
    exact Measurable.ite hset (measurable_fst.comp measurable_fst)
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
  exact hfst.prodMk hsnd

private theorem measurable_randDianaLyapunov {n : ℕ}
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {f : Fin n → H → ℝ} {L : Fin n → ℝ}
    (hconv : ∀ i, ConvexOn ℝ univ (f i)) (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (M γ : ℝ) (xStar : H) : Measurable (randDianaLyapunov f M γ xStar) := by
  have heq : randDianaLyapunov f M γ xStar = fun s : H × (Fin n → H) ↦
      ‖s.1 - xStar‖ ^ 2 + M * γ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖gradient (f i) (s.2 i) - gradient (f i) xStar‖ ^ 2) := by
    ext s; simp only [randDianaLyapunov_def, randDianaSigma_def]
  rw [heq]
  refine ((continuous_fst.sub continuous_const).norm.pow 2).measurable.add
    (Measurable.const_mul (Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      _) _)
  exact ((((hsmooth i).continuous_gradient (hconv i)).comp
    ((continuous_apply i).comp continuous_snd)).sub continuous_const).norm.pow 2 |>.measurable

private theorem integrable_norm_randDianaStep_sub_sq {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] {μ : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Q : ∀ i, Ξ i → H → H} {ω : ℝ} (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μ i) ω)
    (f : Fin n → H → ℝ) (p : Fin n → I) (γ : ℝ) (xStar : H) (s : H × (Fin n → H)) :
    Integrable (fun ξ : ∀ i, Bool × Ξ i ↦
        ‖dcgdShiftStep (fun i r ↦ Q i r.2) f γ (randDianaShifts f s.2) ξ s.1 - xStar‖ ^ 2)
      (randDianaStepMeasure p μ) := by
  have hmem_est : MemLp (fun ξ : ∀ i, Bool × Ξ i ↦
      dcgdShiftEstimator (fun i r ↦ Q i r.2) f (randDianaShifts f s.2) ξ s.1)
      2 (randDianaStepMeasure p μ) := by
    rw [randDianaStepMeasure_def]
    exact memLp_dcgdShiftEstimator
      (fun i ↦ isUnbiasedCompressor_prod_snd (μ₀ := bernoulliMeasure true false (p i)) (hQ i))
      f (randDianaShifts f s.2) s.1
  have hmem_step : MemLp (fun ξ : ∀ i, Bool × Ξ i ↦
      dcgdShiftStep (fun i r ↦ Q i r.2) f γ (randDianaShifts f s.2) ξ s.1 - xStar)
      2 (randDianaStepMeasure p μ) := by
    have heq : (fun ξ : ∀ i, Bool × Ξ i ↦
        dcgdShiftStep (fun i r ↦ Q i r.2) f γ (randDianaShifts f s.2) ξ s.1 - xStar) =
        fun ξ ↦ (s.1 - xStar) -
          γ • dcgdShiftEstimator (fun i r ↦ Q i r.2) f (randDianaShifts f s.2) ξ s.1 := by
      ext ξ; simp only [dcgdShiftStep_apply]; abel
    rw [heq]; exact (memLp_const (s.1 - xStar)).sub (hmem_est.const_smul γ)
  exact (memLp_two_iff_integrable_sq_norm hmem_step.aestronglyMeasurable).mp hmem_step

private theorem integrable_randDianaLyapunov_step {n : ℕ} {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] {μ : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Q : ∀ i, Ξ i → H → H} {ω : ℝ} (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μ i) ω)
    (f : Fin n → H → ℝ) (p : Fin n → I) (M γ : ℝ) (xStar : H) (s : H × (Fin n → H)) :
    Integrable (fun ξ ↦ randDianaLyapunov f M γ xStar (randDianaStep Q f γ s ξ))
      (randDianaStepMeasure p μ) := by
  simp only [randDianaLyapunov_def, randDianaStep_apply]
  exact (integrable_norm_randDianaStep_sub_sq hQ f p γ xStar s).add
    ((integrable_randDianaSigma_refUpdate p f xStar s.1 s.2).const_mul (M * γ ^ 2))

/-- **Theorem 4 (`\label{thm:r_diana_shift}`, `arxiv.tex:478-492`, `1075`)**: linear convergence
of `Rand-DIANA` under convexity and $L_i$-smoothness of each $f_i$, $\mu$-strong convexity of $f$,
unbiased $\mathbb{U}(\omega)$ compressors $\mathcal{Q}_i$, update probabilities $p_i \in (0, 1]$,
Lyapunov weight $M > \frac{2\omega}{n p_m}$, and step-size
$\gamma \le \big((1 + \frac{2\omega}{n})L_{\max} + M \max_i(p_i L_i)\big)^{-1}$. -/
theorem randDiana_convergence {n : ℕ} [NeZero n] {Ξ : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ i)] {μP : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (μP i)]
    [Nontrivial H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {Q : ∀ i, Ξ i → H → H} {ω : ℝ}
    (hQ_meas : ∀ i, Measurable (Function.uncurry (Q i)))
    (hQ : ∀ i, IsUnbiasedCompressor (Q i) (μP i) ω)
    {f : Fin n → H → ℝ} {L : Fin n → ℝ} {μ γ M : ℝ}
    (hconv : ∀ i, ConvexOn ℝ univ (f i)) (hsmooth : ∀ i, IsLSmooth (L i) (f i))
    (hf_sc : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {p : Fin n → I} (hp : ∀ i, 0 < (p i : ℝ))
    (hM : 2 * ω / ((n : ℝ) * minParam (fun i ↦ (p i : ℝ))) < M)
    (hγ_nn : 0 ≤ γ)
    (hγ : γ ≤ ((1 + 2 * ω / (n : ℝ)) * maxParam L +
      M * maxParam (fun i ↦ (p i : ℝ) * L i))⁻¹)
    (x₀ : H) (w₀ : Fin n → H) (k : ℕ) :
    (∀ m : ℕ, Integrable
        (fun ω' ↦ randDianaLyapunov f M γ xStar (randDianaTraj Q f γ (x₀, w₀) m ω'))
        (randDianaTrajMeasure p μP)) ∧
      ∫ ω', randDianaLyapunov f M γ xStar (randDianaTraj Q f γ (x₀, w₀) k ω')
          ∂(randDianaTrajMeasure p μP) ≤
        (max (1 - γ * μ) (1 - minParam (fun i ↦ (p i : ℝ)) + 2 * ω / ((n : ℝ) * M))) ^ k *
          randDianaLyapunov f M γ xStar (x₀, w₀) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hω : 0 ≤ ω := (hQ 0).nonneg
  have hp_min_pos : 0 < minParam (fun i ↦ (p i : ℝ)) := minParam_pos hp
  have hp_min_le_one : minParam (fun i ↦ (p i : ℝ)) ≤ 1 :=
    (minParam_le (fun i ↦ (p i : ℝ)) 0).trans (p 0).2.2
  have hM_pos : 0 < M := lt_of_le_of_lt (by positivity) hM
  have hdf : ∀ i, Differentiable ℝ (f i) := fun i ↦ (hsmooth i).differentiable
  let A : ℝ := (2 * ω / (n : ℝ) + 1) * maxParam L
  let B : ℝ := 2 * ω / (n : ℝ)
  let θ : ℝ := minParam (fun i ↦ (p i : ℝ))
  let C : ℝ := maxParam (fun i ↦ (p i : ℝ) * L i)
  let ρ : ℝ := max (1 - γ * μ) (1 - θ + 2 * ω / ((n : ℝ) * M))
  have hAMC_nn : 0 ≤ A + M * C := add_nonneg
    (mul_nonneg (by positivity) (maxParam_nonneg fun i ↦ (hsmooth i).nonneg))
    (mul_nonneg hM_pos.le (maxParam_nonneg fun i ↦ mul_nonneg (p i).2.1 (hsmooth i).nonneg))
  have hγ_bound : γ * (A + M * C) ≤ 1 := by
    have hAMC_eq : A + M * C =
        (1 + 2 * ω / (n : ℝ)) * maxParam L + M * maxParam (fun i ↦ (p i : ℝ) * L i) := by
      dsimp only [A, C]; ring
    rw [hAMC_eq]
    rcases (hAMC_eq ▸ hAMC_nn).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact zero_le_one
    · calc γ * ((1 + 2 * ω / (n : ℝ)) * maxParam L + M * maxParam (fun i ↦ (p i : ℝ) * L i))
          ≤ ((1 + 2 * ω / (n : ℝ)) * maxParam L + M * maxParam (fun i ↦ (p i : ℝ) * L i))⁻¹ *
              ((1 + 2 * ω / (n : ℝ)) * maxParam L + M * maxParam (fun i ↦ (p i : ℝ) * L i)) :=
            mul_le_mul_of_nonneg_right hγ hpos.le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hstep_le : ∀ s : H × (Fin n → H),
      ∫ ξ, randDianaLyapunov f M γ xStar (randDianaStep Q f γ s ξ) ∂(randDianaStepMeasure p μP) ≤
        ρ * randDianaLyapunov f M γ xStar s + 0 := fun s ↦ by
    have hlyap_eq :
        ∫ ξ, randDianaLyapunov f M γ xStar (randDianaStep Q f γ s ξ)
            ∂(randDianaStepMeasure p μP) =
          (∫ ξ, ‖dcgdShiftStep (fun i r ↦ Q i r.2) f γ (randDianaShifts f s.2) ξ s.1 -
              xStar‖ ^ 2 ∂(randDianaStepMeasure p μP)) +
            M * γ ^ 2 * ∫ ξ, randDianaSigma f xStar (randDianaRefUpdate s.1 s.2 ξ)
              ∂(randDianaStepMeasure p μP) := by
      simp only [randDianaLyapunov_def, randDianaStep_apply]
      rw [integral_add (integrable_norm_randDianaStep_sub_sq hQ f p γ xStar s)
        ((integrable_randDianaSigma_refUpdate p f xStar s.1 s.2).const_mul (M * γ ^ 2)),
        integral_const_mul]
    have hR1 := integral_norm_dcgdShiftStep_sub_sq_le
      (μP := fun i ↦ (bernoulliMeasure true false (p i)).prod (μP i))
      (fun i ↦ isUnbiasedCompressor_prod_snd (μ₀ := bernoulliMeasure true false (p i)) (hQ i))
      hdf hf_sc hγ_nn hxStar (randDianaShifts f s.2) s.1
    rw [← randDianaStepMeasure_def] at hR1
    have hlem := lemma_randDiana_sigma hQ hconv hsmooth p s.2 s.1 xStar
    have hR2 := mul_le_mul_of_nonneg_left hlem.2.1 (sq_nonneg γ)
    have hstep_R :
        ∫ ξ, ‖dcgdShiftStep (fun i r ↦ Q i r.2) f γ (randDianaShifts f s.2) ξ s.1 - xStar‖ ^ 2
            ∂(randDianaStepMeasure p μP) ≤
          (1 - γ * μ) * ‖s.1 - xStar‖ ^ 2 -
            2 * γ * bregmanDivergence (TauCeti.finiteSumObj f) s.1 xStar +
            γ ^ 2 * (2 * A * bregmanDivergence (TauCeti.finiteSumObj f) s.1 xStar +
              B * randDianaSigma f xStar s.2) := by
      dsimp only [A, B]; linarith
    have hstep_S :
        ∫ ξ, randDianaSigma f xStar (randDianaRefUpdate s.1 s.2 ξ) ∂(randDianaStepMeasure p μP) ≤
          (1 - θ) * randDianaSigma f xStar s.2 +
            2 * C * bregmanDivergence (TauCeti.finiteSumObj f) s.1 xStar := by
      dsimp only [θ, C]; linarith [hlem.2.2]
    have hD_nn : 0 ≤ bregmanDivergence (TauCeti.finiteSumObj f) s.1 xStar :=
      bregmanDivergence_nonneg_of_convexOn (TauCeti.convexOn_finiteSumObj hconv)
        (differentiable_finiteSumObj hdf) s.1 xStar
    have hcomb := gorbunov_unified_sgd_one_step (sq_nonneg ‖s.1 - xStar‖)
      (randDianaSigma_nonneg f xStar s.2) hD_nn hγ_nn hM_pos hstep_R hstep_S hγ_bound
    have hBM : B / M = 2 * ω / ((n : ℝ) * M) := by dsimp only [B]; rw [div_div]
    rw [hlyap_eq, add_zero]; rw [hBM] at hcomb
    simpa only [randDianaLyapunov_def] using hcomb
  have htraj := integrable_and_integral_iidTraj_le
    (measurable_randDianaStep hQ_meas hconv hsmooth γ) (x₀, w₀)
    (measurable_randDianaLyapunov hconv hsmooth M γ xStar)
    (randDianaLyapunov_nonneg f hM_pos.le γ xStar)
    (integrable_randDianaLyapunov_step hQ f p M γ xStar) hstep_le
  refine ⟨fun m ↦ ?_, ?_⟩
  · rw [randDianaTraj_def, randDianaTrajMeasure_def]; exact htraj.1 m
  · have hρ_nn : 0 ≤ ρ :=
      (add_nonneg (sub_nonneg.mpr hp_min_le_one) (by positivity)).trans (le_max_right _ _)
    have hunroll := hom_linear_recursion_unroll
      (a := fun m ↦ ∫ ω', randDianaLyapunov f M γ xStar
        (iidTraj (randDianaStep Q f γ) (x₀, w₀) m ω')
        ∂(Measure.infinitePi fun _ : ℕ ↦ randDianaStepMeasure p μP))
      hρ_nn (fun m ↦ by simpa only [add_zero] using htraj.2 m) k
    have hinit :
        ∫ ω', randDianaLyapunov f M γ xStar (iidTraj (randDianaStep Q f γ) (x₀, w₀) 0 ω')
            ∂(Measure.infinitePi fun _ : ℕ ↦ randDianaStepMeasure p μP) =
          randDianaLyapunov f M γ xStar (x₀, w₀) := by
      simp only [iidTraj_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hinit] at hunroll; rw [randDianaTraj_def, randDianaTrajMeasure_def]; exact hunroll

/-- Exact iteration complexity calculation for `Rand-DIANA` (`arxiv.tex:493-497`) under the
parameter choice $p = (\omega + 1)^{-1}$, $M = \frac{4\omega}{n p}$, and
$\gamma = \big((1 + \frac{2\omega}{n}) L_{\max} + M p L_{\max}\big)^{-1}$. -/
theorem randDiana_complexity_eq {n : ℕ} (hn : 1 ≤ n) {ω μ Lmax : ℝ}
    (hω : 0 < ω) (hμ : 0 < μ) (hL : 0 < Lmax) :
    let p : ℝ := (ω + 1)⁻¹
    let M : ℝ := 4 * ω / ((n : ℝ) * p)
    let γ : ℝ := ((1 + 2 * ω / (n : ℝ)) * Lmax + M * (p * Lmax))⁻¹
    max ((γ * μ)⁻¹) ((p - 2 * ω / ((n : ℝ) * M))⁻¹) =
      max ((Lmax / μ) * (1 + 6 * ω / (n : ℝ))) (2 * (ω + 1)) := by
  intro p M γ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hω1 : (0 : ℝ) < ω + 1 := by linarith
  have h1 : (γ * μ)⁻¹ = (Lmax / μ) * (1 + 6 * ω / (n : ℝ)) := by
    dsimp only [γ, M, p]; field_simp [hn_pos.ne', hω1.ne', hμ.ne', hL.ne']; ring
  have h2 : (p - 2 * ω / ((n : ℝ) * M))⁻¹ = 2 * (ω + 1) := by
    dsimp only [M, p]; field_simp [hn_pos.ne', hω.ne', hω1.ne']; ring
  rw [h1, h2]

end Theorem4

end Papers.arxiv_2206_10452
