module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Achleitner, Anton Arnold, Ansgar
   Jüngel, "Hypocoercivity for Linear ODEs and Strong Stability for Runge--Kutta Methods",
   arXiv:2310.19758, https://arxiv.org/abs/2310.19758. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19758.Hypocoercivity

import PaperLib.NumericalAnalysis.LinearAlgebra.ExpTail
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Short-Time Exponential Quadratic Expansion and Dissipative Decay Rate

This module supplies the short-time propagator norm expansion machinery for Proposition 1
(`\label{prop:ODE-short}`, equation `\eqref{short-t-decay}`) of Achleitner, Arnold, and Jüngel
(`arXiv:2310.19758`):
1. Reverse implication (`isAsymptoticallyStable_of_shortTimeBound`) and uniqueness of the decay
   exponent (`shortTimeBound_exponent_unique`).
2. Taylor remainder expansion of $\mathbf{I} - (e^{t\mathbf{L}})^* e^{t\mathbf{L}}$ via
   `NormedSpace.expTail` and the binomial-Hermitian identity (`exists_exp_quadratic_expansion`).
3. Square-root linearization (`shortTimeBound_of_quadratic_bounds`) and the dissipative
   ($m_{HC} = 0$) short-time decay rate (`shortTimeBound_of_hasHCIndex_zero`).

## Main declarations

* `decayCoeff`, `decayCoeff_def`, `star_dotProduct_decayCoeff_mulVec`
* `norm_sq_toEuclideanCLM_eq_re_dotProduct`, `norm_sq_toLp_eq_re_dotProduct`,
  `abs_re_dotProduct_mulVec_le_norm`
* `exists_exp_quadratic_expansion`, `shortTimeBound_of_quadratic_bounds`,
  `shortTimeBound_of_hasHCIndex_zero`
* `isAsymptoticallyStable_of_shortTimeBound`, `shortTimeBound_exponent_unique`

## Source correspondence

* `RK-kreta_arXiv.tex` (`\section{Hypocoercive ODEs}`):
  - `\label{prop:ODE-short}`, `\eqref{short-t-decay}` -> `isAsymptoticallyStable_of_shortTimeBound`,
    `shortTimeBound_exponent_unique`, `exists_exp_quadratic_expansion`,
    `shortTimeBound_of_quadratic_bounds`, `shortTimeBound_of_hasHCIndex_zero`
-/

public section

namespace Papers.arxiv_2310_19758

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Reverse Implication and Exponent Uniqueness -/

section ReverseAndUniqueness

private lemma exp_smul_mulVec_of_eigenvector {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ}
    {μ : ℂ} {v : Fin n → ℂ} (heig : L *ᵥ v = μ • v) (t : ℝ) :
    NormedSpace.exp (t • L) *ᵥ v = Complex.exp ((t : ℂ) * μ) • v := by
  have hpow : ∀ k : ℕ, ((t • L) ^ k) *ᵥ v = ((t : ℂ) * μ) ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec,
        heig, ← IsScalarTower.algebraMap_smul ℂ t (μ • v), smul_smul, smul_smul, pow_succ',
        Complex.coe_algebraMap]
      congr 1; ring
  let φ : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ v
        map_add' := fun A B ↦ Matrix.add_mulVec A B v
        map_smul' := fun c A ↦ Matrix.smul_mulVec c A v }
  have hsum1 :
      HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • ((t : ℂ) * μ) ^ k) • v)
        (NormedSpace.exp (t • L) *ᵥ v) := by
    refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • L)).map φ φ.continuous).congr_fun
      fun k ↦ ?_
    change ((k.factorial : ℂ)⁻¹ • ((t : ℂ) * μ) ^ k) • v =
      (((k.factorial : ℂ)⁻¹ • (t • L) ^ k) *ᵥ v)
    rw [Matrix.smul_mulVec, hpow, smul_eq_mul, mul_smul]
  have hsum2 :
      HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • ((t : ℂ) * μ) ^ k) • v)
        (Complex.exp ((t : ℂ) * μ) • v) := by
    let ψ : ℂ →L[ℂ] (Fin n → ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun c ↦ c • v
          map_add' := fun a b ↦ add_smul a b v
          map_smul' := fun a b ↦ smul_eq_mul a b ▸ mul_smul a b v }
    have h0 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) * μ)).map ψ ψ.continuous
    rwa [← Complex.exp_eq_exp_ℂ] at h0
  exact hsum1.unique hsum2

/-- If $\|e^{t\mathbf{L}}\|_2 = 1 - c t^a + \mathcal{O}(t^{a+1})$ on $[0, \varepsilon)$ with
$c, \varepsilon > 0$, then every eigenvalue of $\mathbf{L}$ has negative real part. -/
theorem isAsymptoticallyStable_of_shortTimeBound {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℂ} {a c eps C : ℝ}
    (hc : 0 < c) (heps : 0 < eps) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Set.Ico (0 : ℝ) eps,
      |‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L))‖ - (1 - c * t ^ a)| ≤
        C * t ^ (a + 1)) :
    IsAsymptoticallyStable L := by
  let t : ℝ := min (eps / 2) (c / (4 * (C + 1)))
  have ht_pos : 0 < t := lt_min (half_pos heps) (div_pos hc (by linarith))
  have ht_lt_eps : t < eps := lt_of_le_of_lt (min_le_left _ _) (half_lt_self heps)
  have hta_pos : 0 < t ^ a := Real.rpow_pos_of_pos ht_pos a
  have hCt : C * t ≤ c / 2 := by
    have h1 : C * t ≤ (C + 1) * (c / (4 * (C + 1))) :=
      mul_le_mul (by linarith) (min_le_right _ _) ht_pos.le (by linarith)
    have hC1 : C + 1 ≠ 0 := by linarith
    have h2 : (C + 1) * (c / (4 * (C + 1))) = c / 4 := by field_simp
    linarith
  have hop_lt_one : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L))‖ < 1 := by
    have hbt := (abs_le.mp (hb t ⟨ht_pos.le, ht_lt_eps⟩)).2
    have hpow : t ^ (a + 1) = t ^ a * t := by rw [Real.rpow_add ht_pos, Real.rpow_one]
    have hrem : C * t ^ (a + 1) ≤ (c / 2) * t ^ a := by rw [hpow]; nlinarith
    nlinarith
  intro μ v hv heig
  let x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
  have hx_pos : 0 < ‖x‖ :=
    norm_pos_iff.mpr fun h ↦ hv (funext fun i ↦ congrFun (congrArg WithLp.ofLp h) i)
  have happ :
      Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L)) x =
        Complex.exp ((t : ℂ) * μ) • x := by
    rw [Matrix.toEuclideanCLM_toLp, exp_smul_mulVec_of_eigenvector heig t]; rfl
  have hnorm_le :
      ‖Complex.exp ((t : ℂ) * μ)‖ * ‖x‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L))‖ * ‖x‖ := by
    rw [← norm_smul, ← happ]
    exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L))).le_opNorm x
  have hexp_lt : ‖Complex.exp ((t : ℂ) * μ)‖ < 1 := by nlinarith
  rw [Complex.norm_exp, Real.exp_lt_one_iff] at hexp_lt
  have hre : ((t : ℂ) * μ).re = t * μ.re := by simp
  rw [hre] at hexp_lt
  nlinarith

/-- Uniqueness of the short-time exponent $a > 0$ in $\|e^{t\mathbf{L}}\|_2 = 1 - c t^a +
\mathcal{O}(t^{a+1})$. -/
theorem shortTimeBound_exponent_unique {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ}
    {a c eps C a' c' eps' C' : ℝ}
    (ha : 0 < a) (hc : 0 < c) (heps : 0 < eps) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Set.Ico (0 : ℝ) eps,
      |‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L))‖ - (1 - c * t ^ a)| ≤
        C * t ^ (a + 1))
    (ha' : 0 < a') (hc' : 0 < c') (heps' : 0 < eps') (hC' : 0 ≤ C')
    (hb' : ∀ t ∈ Set.Ico (0 : ℝ) eps',
      |‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L))‖ - (1 - c' * t ^ a')| ≤
        C' * t ^ (a' + 1)) :
    a = a' := by
  suffices hle : ∀ {a₁ c₁ eps₁ C₁ a₂ c₂ eps₂ C₂ : ℝ},
      0 < a₁ → 0 < c₁ → 0 < eps₁ → 0 ≤ C₁ →
      (∀ t ∈ Set.Ico (0 : ℝ) eps₁,
        |‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L))‖ - (1 - c₁ * t ^ a₁)| ≤
          C₁ * t ^ (a₁ + 1)) →
      0 < a₂ → 0 < c₂ → 0 < eps₂ → 0 ≤ C₂ →
      (∀ t ∈ Set.Ico (0 : ℝ) eps₂,
        |‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L))‖ - (1 - c₂ * t ^ a₂)| ≤
          C₂ * t ^ (a₂ + 1)) →
      a₁ ≤ a₂ from
    le_antisymm (hle ha hc heps hC hb ha' hc' heps' hC' hb')
      (hle ha' hc' heps' hC' hb' ha hc heps hC hb)
  intro a₁ c₁ eps₁ C₁ a₂ c₂ eps₂ C₂ ha₁ hc₁ heps₁ hC₁ hb₁ ha₂ hc₂ heps₂ hC₂ hb₂
  by_contra hgt
  push Not at hgt
  let δ : ℝ := min (a₁ - a₂) 1
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hgt) zero_lt_one
  let K : ℝ := c₁ + C₁ + C₂ + 1
  have hK_pos : 0 < K := by linarith
  let t₀ : ℝ := (c₂ / (2 * K)) ^ (1 / δ)
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos (div_pos hc₂ (by linarith)) _
  let t : ℝ := min (min (eps₁ / 2) (eps₂ / 2)) (min (1 / 2) (t₀ / 2))
  have ht_pos : 0 < t :=
    lt_min (lt_min (half_pos heps₁) (half_pos heps₂)) (lt_min (by norm_num) (half_pos ht₀_pos))
  have ht_le_one : t ≤ 1 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by norm_num))
  have h1 := abs_le.mp (hb₁ t ⟨ht_pos.le,
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self heps₁)⟩)
  have h2 := abs_le.mp (hb₂ t ⟨ht_pos.le,
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self heps₂)⟩)
  have hdiff : c₂ * t ^ a₂ ≤ c₁ * t ^ a₁ + C₁ * t ^ (a₁ + 1) + C₂ * t ^ (a₂ + 1) := by
    linarith [h1.1, h2.2]
  have hta₂_pos : 0 < t ^ a₂ := Real.rpow_pos_of_pos ht_pos a₂
  have hdiv1 : t ^ a₁ / t ^ a₂ = t ^ (a₁ - a₂) := (Real.rpow_sub ht_pos a₁ a₂).symm
  have hdiv2 : t ^ (a₁ + 1) / t ^ a₂ = t ^ (a₁ + 1 - a₂) := (Real.rpow_sub ht_pos (a₁ + 1) a₂).symm
  have hdiv3 : t ^ (a₂ + 1) / t ^ a₂ = t := by
    rw [Real.rpow_add ht_pos, Real.rpow_one, mul_div_cancel_left₀ _ hta₂_pos.ne']
  have hle_δ1 : t ^ (a₁ - a₂) ≤ t ^ δ :=
    Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le_one (min_le_left _ _)
  have hle_δ2 : t ^ (a₁ + 1 - a₂) ≤ t ^ δ :=
    Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le_one (le_trans (min_le_left _ _) (by linarith))
  have hle_δ3 : t ≤ t ^ δ := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (y := 1) ht_pos ht_le_one (min_le_right _ _)
  have htδ_lt : t ^ δ < c₂ / (2 * K) := by
    have ht_lt_t₀ : t < t₀ :=
      lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (half_lt_self ht₀_pos)
    have hpow := Real.rpow_lt_rpow ht_pos.le ht_lt_t₀ hδ_pos
    have ht₀δ : t₀ ^ δ = c₂ / (2 * K) := by
      dsimp only [t₀]
      rw [← Real.rpow_mul (div_pos hc₂ (by linarith)).le, one_div_mul_cancel hδ_pos.ne',
        Real.rpow_one]
    rwa [ht₀δ] at hpow
  have hbound_c₂ : c₂ ≤ K * t ^ δ := by
    have hdiv : c₂ ≤ c₁ * (t ^ a₁ / t ^ a₂) + C₁ * (t ^ (a₁ + 1) / t ^ a₂) +
        C₂ * (t ^ (a₂ + 1) / t ^ a₂) := by
      refine le_of_mul_le_mul_right ?_ hta₂_pos
      have hmul :
          (c₁ * (t ^ a₁ / t ^ a₂) + C₁ * (t ^ (a₁ + 1) / t ^ a₂) +
            C₂ * (t ^ (a₂ + 1) / t ^ a₂)) * t ^ a₂ =
          c₁ * t ^ a₁ + C₁ * t ^ (a₁ + 1) + C₂ * t ^ (a₂ + 1) := by field_simp [hta₂_pos.ne']
      linarith
    rw [hdiv1, hdiv2, hdiv3] at hdiv
    nlinarith [Real.rpow_pos_of_pos ht_pos δ]
  have hKtδ : K * t ^ δ < c₂ / 2 := by
    have h1 := mul_lt_mul_of_pos_left htδ_lt hK_pos
    have h2 : K * (c₂ / (2 * K)) = c₂ / 2 := by field_simp [hK_pos.ne']
    linarith
  linarith

end ReverseAndUniqueness

/-! ### 2. Exponential Remainder and Quadratic Form Expansion -/

section QuadraticExpansion

/-- The $\ell$-th order Hermitian dissipation coefficient matrix
$\frac{2}{\ell!} \sum_{j=0}^{\ell - 1} \binom{\ell - 1}{j} (\mathbf{L}^*)^j (-\mathbf{L}_H)
\mathbf{L}^{\ell - 1 - j}$. -/
@[expose] noncomputable def decayCoeff {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) (ℓ : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((2 : ℂ) / (ℓ.factorial : ℂ)) •
    ∑ j ∈ Finset.range ℓ,
      ((ℓ - 1).choose j : ℂ) • (Lᴴ ^ j * (-Matrix.hermitianPart L) * L ^ (ℓ - 1 - j))

/-- Definitional unfolding of `decayCoeff`. -/
theorem decayCoeff_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) (ℓ : ℕ) :
    decayCoeff L ℓ =
      ((2 : ℂ) / (ℓ.factorial : ℂ)) •
        ∑ j ∈ Finset.range ℓ,
          ((ℓ - 1).choose j : ℂ) • (Lᴴ ^ j * (-Matrix.hermitianPart L) * L ^ (ℓ - 1 - j)) :=
  rfl

/-- Sesquilinear form evaluation of `decayCoeff L ℓ`. -/
theorem star_dotProduct_decayCoeff_mulVec {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) (ℓ : ℕ)
    (u w : Fin n → ℂ) :
    star u ⬝ᵥ (decayCoeff L ℓ *ᵥ w) =
      ((2 : ℂ) / (ℓ.factorial : ℂ)) *
        ∑ j ∈ Finset.range ℓ, ((ℓ - 1).choose j : ℂ) *
          (star (L ^ j *ᵥ u) ⬝ᵥ (-Matrix.hermitianPart L *ᵥ (L ^ (ℓ - 1 - j) *ᵥ w))) := by
  simp only [decayCoeff, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum,
    smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  calc
    star u ⬝ᵥ ((Lᴴ ^ j * (-Matrix.hermitianPart L) * L ^ (ℓ - 1 - j)) *ᵥ w) =
        star u ⬝ᵥ (Lᴴ ^ j *ᵥ (-Matrix.hermitianPart L *ᵥ (L ^ (ℓ - 1 - j) *ᵥ w))) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (star u ᵥ* Lᴴ ^ j) ⬝ᵥ (-Matrix.hermitianPart L *ᵥ (L ^ (ℓ - 1 - j) *ᵥ w)) :=
      Matrix.dotProduct_mulVec _ _ _
    _ = star (L ^ j *ᵥ u) ⬝ᵥ (-Matrix.hermitianPart L *ᵥ (L ^ (ℓ - 1 - j) *ᵥ w)) := by
      rw [Matrix.star_mulVec, ← Matrix.conjTranspose_pow]

/-- Squared Euclidean operator norm action expressed as `Re ⟨u, (Mᴴ * M) u⟩`. -/
theorem norm_sq_toEuclideanCLM_eq_re_dotProduct {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M (WithLp.toLp 2 u)‖ ^ 2 =
      (star u ⬝ᵥ ((Mᴴ * M) *ᵥ u)).re := by
  rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.norm_sq_eq]
  have h1 : (∑ i : Fin n, ‖(M *ᵥ u) i‖ ^ 2) = (star (M *ᵥ u) ⬝ᵥ (M *ᵥ u)).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply, Complex.sq_norm]
    ring
  rw [h1, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- Squared Euclidean norm on `Fin n → ℂ` expressed as `Re ⟨u, u⟩`. -/
theorem norm_sq_toLp_eq_re_dotProduct {n : ℕ} (u : Fin n → ℂ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin n))‖ ^ 2 = (star u ⬝ᵥ u).re := by
  simpa using norm_sq_toEuclideanCLM_eq_re_dotProduct (1 : Matrix (Fin n) (Fin n) ℂ) u

/-- Spectral-norm bound on `|Re ⟨x, B y⟩|`. -/
theorem abs_re_dotProduct_mulVec_le_norm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) :
    |(star (WithLp.ofLp x) ⬝ᵥ (B *ᵥ WithLp.ofLp y)).re| ≤ ‖B‖ * ‖x‖ * ‖y‖ := by
  have hinner : inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) B y) =
      star (WithLp.ofLp x) ⬝ᵥ (B *ᵥ WithLp.ofLp y) := by
    rw [Matrix.toEuclideanCLM_toLp]
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  calc
    |(star (WithLp.ofLp x) ⬝ᵥ (B *ᵥ WithLp.ofLp y)).re| ≤
        ‖inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) B y)‖ := by
      rw [hinner]; exact Complex.abs_re_le_norm _
    _ ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖B‖ * ‖y‖) := by
      gcongr
      simpa [Matrix.l2_opNorm_toEuclideanCLM] using
        (Matrix.toEuclideanCLM (𝕜 := ℂ) B).le_opNorm y
    _ = ‖B‖ * ‖x‖ * ‖y‖ := by ring

private lemma norm_smul_pow_le_of_mem_Icc {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ‖(t • L) ^ k‖ ≤ ‖L‖ ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · by_cases hn : Nonempty (Fin n)
    · simp
    · have : Subsingleton (Matrix (Fin n) (Fin n) ℂ) :=
        ⟨fun A B ↦ Matrix.ext fun i _ ↦ (hn ⟨i⟩).elim⟩
      rw [pow_zero, pow_zero, Subsingleton.elim (1 : Matrix (Fin n) (Fin n) ℂ) 0, norm_zero]
      exact zero_le_one
  · have hsmul : ‖t • L‖ ≤ ‖L‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg L) ht.2
    exact le_trans (norm_pow_le' (t • L) (Nat.pos_of_ne_zero hk))
      (pow_le_pow_left₀ (norm_nonneg _) hsmul k)

/-- Order-$(2m+1)$ quadratic expansion of $\|u\|_2^2 - \|e^{t\mathbf{L}} u\|_2^2$ on
$t \in [0, 1]$ with uniform $\mathcal{O}(t^{2m+2})$ remainder. -/
theorem exists_exp_quadratic_expansion {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    ∃ C_R : ℝ, 0 ≤ C_R ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : Fin n → ℂ,
      |((star u ⬝ᵥ u).re -
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L)) (WithLp.toLp 2 u)‖ ^ 2) -
        ∑ ℓ ∈ Finset.Icc 1 (2 * m + 1), t ^ ℓ * (star u ⬝ᵥ (decayCoeff L ℓ *ᵥ u)).re| ≤
        C_R * t ^ (2 * m + 2) * (star u ⬝ᵥ u).re := by
  let N : ℕ := 2 * m + 2
  let P : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦
    ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • (t • L) ^ k
  let RE : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ NormedSpace.expTail N (t • L)
  have hdecomp : ∀ t : ℝ, NormedSpace.exp (t • L) = P t + RE t := fun t ↦ by
    have h := NormedSpace.expTail_eq_sub_sum ℂ N (t • L)
    dsimp only [RE, P]; rw [h, add_sub_cancel]
  let CE : ℝ := Real.exp ‖L‖ * (‖L‖ ^ N / (N.factorial : ℝ))
  have hCE_nonneg : 0 ≤ CE := by positivity
  have hRE_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖RE t‖ ≤ CE * t ^ N := by
    intro t ht
    let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    have h0 := NormedSpace.norm_expTail_succ_le (2 * m + 1) (t • L)
    have hsmul : ‖t • L‖ = t * ‖L‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
    have hexp : Real.exp ‖t • L‖ ≤ Real.exp ‖L‖ :=
      Real.exp_le_exp.mpr (hsmul ▸ mul_le_of_le_one_left (norm_nonneg L) ht.2)
    have hpow : ‖t • L‖ ^ N / (N.factorial : ℝ) = (‖L‖ ^ N / (N.factorial : ℝ)) * t ^ N := by
      rw [hsmul, mul_pow]; ring
    calc
      ‖RE t‖ ≤ Real.exp ‖t • L‖ * (‖t • L‖ ^ N / (N.factorial : ℝ)) := h0
      _ ≤ Real.exp ‖L‖ * ((‖L‖ ^ N / (N.factorial : ℝ)) * t ^ N) := by gcongr; exact hpow.le
      _ = CE * t ^ N := by dsimp only [CE]; ring
  let CP : ℝ := ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ * ‖L‖ ^ k
  have hCP_nonneg : 0 ≤ CP := Finset.sum_nonneg fun k _ ↦ by positivity
  have hP_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖P t‖ ≤ CP := by
    intro t ht
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_smul_pow_le_of_mem_Icc L ht k) (by positivity)
  let s : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N
  let term : ℝ → ℕ × ℕ → Matrix (Fin n) (Fin n) ℂ := fun t p ↦
    ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹ * (t : ℂ) ^ (p.1 + p.2)) • (Lᴴ ^ p.1 * L ^ p.2)
  have hPP : ∀ t : ℝ, (P t)ᴴ * P t = ∑ p ∈ s, term t p := by
    intro t
    have hP_eq : P t = ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹ * (t : ℂ) ^ k) • L ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [smul_pow, ← IsScalarTower.algebraMap_smul ℂ (t ^ k) (L ^ k), smul_smul,
          Complex.coe_algebraMap, Complex.ofReal_pow, mul_comm]
    have hPH_eq :
        (P t)ᴴ = ∑ j ∈ Finset.range N, ((j.factorial : ℂ)⁻¹ * (t : ℂ) ^ j) • Lᴴ ^ j := by
      rw [hP_eq, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_pow, star_mul', star_inv₀, star_natCast,
        star_pow, Complex.star_def, Complex.conj_ofReal]
    rw [hPH_eq, hP_eq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [term]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]; congr 1; ring
  let s₀ := s.filter (fun p ↦ p.1 + p.2 = 0)
  let s₁ := s.filter (fun p ↦ 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 2 * m + 1)
  let s₂ := s.filter (fun p ↦ 2 * m + 2 ≤ p.1 + p.2)
  have hs_split : ∀ t : ℝ, ∑ p ∈ s, term t p =
      (∑ p ∈ s₀, term t p) + (∑ p ∈ s₁, term t p) + (∑ p ∈ s₂, term t p) := by
    intro t
    rw [← Finset.sum_filter_add_sum_filter_not s (fun p ↦ p.1 + p.2 ≤ 2 * m + 1),
      ← Finset.sum_filter_add_sum_filter_not (s.filter (fun p ↦ p.1 + p.2 ≤ 2 * m + 1))
        (fun p ↦ p.1 + p.2 = 0)]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p; simp only [s₀, s, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p; simp only [s₁, s, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p; simp only [s₂, s, Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_le]
      omega
  have hs₀_val : ∀ t : ℝ, ∑ p ∈ s₀, term t p = 1 := fun t ↦ by
    have heq : s₀ = {(0, 0)} := by
      ext ⟨a, b⟩
      simp only [s₀, s, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_singleton, Prod.mk.injEq]; dsimp only [N]; omega
    rw [heq, Finset.sum_singleton]; simp [term]
  have hs₁_val : ∀ t : ℝ, ∑ p ∈ s₁, term t p =
      -∑ ℓ ∈ Finset.Icc 1 (2 * m + 1), (t ^ ℓ : ℝ) • decayCoeff L ℓ := by
    intro t
    rw [← Finset.sum_fiberwise_of_maps_to (s := s₁) (t := Finset.Icc 1 (2 * m + 1))
      (g := fun p : ℕ × ℕ ↦ p.1 + p.2)
      (fun p hp ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hp).2) (term t),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.mp hℓ
    have hbij :
        ∑ p ∈ s₁.filter (fun p ↦ p.1 + p.2 = ℓ), term t p =
          ∑ j ∈ Finset.range (ℓ + 1), term t (j, ℓ - j) := by
      refine Finset.sum_nbij (fun p : ℕ × ℕ ↦ p.1) ?_ ?_ ?_ ?_
      · intro p hp; have := Finset.mem_filter.mp hp; rw [Finset.mem_range]; omega
      · intro p₁ hp₁ p₂ hp₂ h12
        dsimp only at h12
        have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
        ext <;> omega
      · intro j hj
        have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine ⟨(j, ℓ - j), ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨?_, by dsimp only; omega⟩
        dsimp only [s₁, s, N]
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        dsimp only; omega
      · intro p hp
        have := (Finset.mem_filter.mp hp).2
        have hp_eq : p = (p.1, ℓ - p.1) := by ext <;> omega
        rw [← hp_eq]
    rw [hbij]
    have hinner :
        ∑ j ∈ Finset.range (ℓ + 1), term t (j, ℓ - j) =
          ((ℓ.factorial : ℂ)⁻¹ * (t : ℂ) ^ ℓ) •
            ∑ j ∈ Finset.range (ℓ + 1), (ℓ.choose j : ℂ) • (Lᴴ ^ j * L ^ (ℓ - j)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [term]; rw [Nat.add_sub_of_le hj', smul_smul]; congr 1
      have hch_c :
          (ℓ.choose j : ℂ) * (j.factorial : ℂ) * ((ℓ - j).factorial : ℂ) = (ℓ.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
      have h1 : (ℓ.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h3 : ((ℓ - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h4 : (ℓ.choose j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hj'))
      rw [← hch_c]; field_simp
    rw [hinner, sum_choose_conjTranspose_pow_mul_pow L hℓ1]
    ext i j
    simp only [decayCoeff, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply,
      Complex.real_smul, Complex.ofReal_pow, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_apply]; ring
  let CS₂ : ℝ := ∑ p ∈ s₂, (p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹ * ‖L‖ ^ (p.1 + p.2)
  have hCS₂_nonneg : 0 ≤ CS₂ := Finset.sum_nonneg fun p _ ↦ by positivity
  let C_R : ℝ := CS₂ + 2 * CP * CE + CE ^ 2
  have hCR_nonneg : 0 ≤ C_R := by positivity
  refine ⟨C_R, hCR_nonneg, fun t ht u ↦ ?_⟩
  let RA : Matrix (Fin n) (Fin n) ℂ :=
    (∑ p ∈ s₂, term t p) + (P t)ᴴ * RE t + (RE t)ᴴ * P t + (RE t)ᴴ * RE t
  have hA_eq :
      1 - (NormedSpace.exp (t • L))ᴴ * NormedSpace.exp (t • L) =
        (∑ ℓ ∈ Finset.Icc 1 (2 * m + 1), (t ^ ℓ : ℝ) • decayCoeff L ℓ) - RA := by
    rw [hdecomp t, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hPP t, hs_split t, hs₀_val t, hs₁_val t]
    dsimp only [RA]; abel
  have hRA_norm : ‖RA‖ ≤ C_R * t ^ N := by
    have hs₂_norm : ‖∑ p ∈ s₂, term t p‖ ≤ CS₂ * t ^ N := by
      calc
        ‖∑ p ∈ s₂, term t p‖ ≤ ∑ p ∈ s₂, ‖term t p‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ s₂,
              ((p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹ * ‖L‖ ^ (p.1 + p.2)) * t ^ N := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpN : N ≤ p.1 + p.2 := (Finset.mem_filter.mp hp).2
          dsimp only [term]
          rw [norm_smul, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast,
            Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
          have hL_pow : ‖Lᴴ ^ p.1 * L ^ p.2‖ ≤ ‖L‖ ^ (p.1 + p.2) := by
            calc ‖Lᴴ ^ p.1 * L ^ p.2‖ ≤ ‖Lᴴ ^ p.1‖ * ‖L ^ p.2‖ := Matrix.l2_opNorm_mul _ _
              _ ≤ ‖Lᴴ‖ ^ p.1 * ‖L‖ ^ p.2 :=
                mul_le_mul (by simpa using norm_smul_pow_le_of_mem_Icc Lᴴ ⟨zero_le_one, le_rfl⟩ p.1)
                  (by simpa using norm_smul_pow_le_of_mem_Icc L ⟨zero_le_one, le_rfl⟩ p.2)
                  (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
              _ = ‖L‖ ^ (p.1 + p.2) := by rw [Matrix.l2_opNorm_conjTranspose, pow_add]
          have ht_pow : t ^ (p.1 + p.2) ≤ t ^ N := pow_le_pow_of_le_one ht.1 ht.2 hpN
          calc (p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹ * t ^ (p.1 + p.2) *
                ‖Lᴴ ^ p.1 * L ^ p.2‖ ≤
              (p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹ * t ^ N * ‖L‖ ^ (p.1 + p.2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left ht_pow (by positivity)) hL_pow
                  (norm_nonneg _) (mul_nonneg (by positivity) (pow_nonneg ht.1 N))
            _ = ((p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹ * ‖L‖ ^ (p.1 + p.2)) * t ^ N := by
              ring
        _ = CS₂ * t ^ N := by rw [← Finset.sum_mul]
    have hP_t := hP_bound t ht
    have hRE_t := hRE_bound t ht
    have htN_le_one : t ^ N ≤ 1 := pow_le_one₀ ht.1 ht.2
    have h1 : ‖(P t)ᴴ * RE t‖ ≤ CP * CE * t ^ N := by
      calc ‖(P t)ᴴ * RE t‖ ≤ ‖(P t)ᴴ‖ * ‖RE t‖ := Matrix.l2_opNorm_mul _ _
        _ = ‖P t‖ * ‖RE t‖ := by rw [Matrix.l2_opNorm_conjTranspose]
        _ ≤ CP * (CE * t ^ N) := mul_le_mul hP_t hRE_t (norm_nonneg _) hCP_nonneg
        _ = CP * CE * t ^ N := by ring
    have h2 : ‖(RE t)ᴴ * P t‖ ≤ CP * CE * t ^ N := by
      calc ‖(RE t)ᴴ * P t‖ ≤ ‖(RE t)ᴴ‖ * ‖P t‖ := Matrix.l2_opNorm_mul _ _
        _ = ‖RE t‖ * ‖P t‖ := by rw [Matrix.l2_opNorm_conjTranspose]
        _ ≤ (CE * t ^ N) * CP :=
          mul_le_mul hRE_t hP_t (norm_nonneg _) (mul_nonneg hCE_nonneg (pow_nonneg ht.1 N))
        _ = CP * CE * t ^ N := by ring
    have h3 : ‖(RE t)ᴴ * RE t‖ ≤ CE ^ 2 * t ^ N := by
      calc ‖(RE t)ᴴ * RE t‖ ≤ ‖(RE t)ᴴ‖ * ‖RE t‖ := Matrix.l2_opNorm_mul _ _
        _ = ‖RE t‖ * ‖RE t‖ := by rw [Matrix.l2_opNorm_conjTranspose]
        _ ≤ (CE * t ^ N) * (CE * t ^ N) :=
          mul_le_mul hRE_t hRE_t (norm_nonneg _) (mul_nonneg hCE_nonneg (pow_nonneg ht.1 N))
        _ = (CE ^ 2 * t ^ N) * t ^ N := by ring
        _ ≤ (CE ^ 2 * t ^ N) * 1 :=
          mul_le_mul_of_nonneg_left htN_le_one (mul_nonneg (sq_nonneg CE) (pow_nonneg ht.1 N))
        _ = CE ^ 2 * t ^ N := by ring
    calc ‖RA‖ ≤ ‖(∑ p ∈ s₂, term t p) + (P t)ᴴ * RE t + (RE t)ᴴ * P t‖ + ‖(RE t)ᴴ * RE t‖ :=
          norm_add_le _ _
      _ ≤ ‖(∑ p ∈ s₂, term t p) + (P t)ᴴ * RE t‖ + ‖(RE t)ᴴ * P t‖ + ‖(RE t)ᴴ * RE t‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖∑ p ∈ s₂, term t p‖ + ‖(P t)ᴴ * RE t‖ + ‖(RE t)ᴴ * P t‖ + ‖(RE t)ᴴ * RE t‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ CS₂ * t ^ N + CP * CE * t ^ N + CP * CE * t ^ N + CE ^ 2 * t ^ N := by linarith
      _ = C_R * t ^ N := by dsimp only [C_R]; ring
  have hquad :
      ((star u ⬝ᵥ u).re -
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L)) (WithLp.toLp 2 u)‖ ^ 2) -
        ∑ ℓ ∈ Finset.Icc 1 (2 * m + 1), t ^ ℓ * (star u ⬝ᵥ (decayCoeff L ℓ *ᵥ u)).re =
      -(star u ⬝ᵥ (RA *ᵥ u)).re := by
    rw [norm_sq_toEuclideanCLM_eq_re_dotProduct, ← Complex.sub_re, ← dotProduct_sub]
    have hsub_u :
        u - ((NormedSpace.exp (t • L))ᴴ * NormedSpace.exp (t • L)) *ᵥ u =
          (1 - (NormedSpace.exp (t • L))ᴴ * NormedSpace.exp (t • L)) *ᵥ u := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hsub_u, hA_eq, Matrix.sub_mulVec, dotProduct_sub,
      Complex.sub_re, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    have hsum_eq :
        (∑ ℓ ∈ Finset.Icc 1 (2 * m + 1),
          (star u ⬝ᵥ (((t ^ ℓ : ℝ) • decayCoeff L ℓ) *ᵥ u)).re) =
        ∑ ℓ ∈ Finset.Icc 1 (2 * m + 1), t ^ ℓ * (star u ⬝ᵥ (decayCoeff L ℓ *ᵥ u)).re := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hsum_eq]; ring
  rw [hquad, abs_neg]
  have hbound := abs_re_dotProduct_mulVec_le_norm RA (WithLp.toLp 2 u) (WithLp.toLp 2 u)
  rw [WithLp.ofLp_toLp, mul_assoc, ← sq, norm_sq_toLp_eq_re_dotProduct] at hbound
  exact hbound.trans
    (mul_le_mul_of_nonneg_right hRA_norm (norm_sq_toLp_eq_re_dotProduct u ▸ sq_nonneg _))

end QuadraticExpansion

/-! ### 3. Square-Root Linearization and Dissipative (`m = 0`) Case -/

section DissipativeCase

private lemma abs_sub_one_sub_of_sq {y c₀ B s r : ℝ} (hy : 0 ≤ y) (_hc₀ : 0 ≤ c₀) (hB : 0 ≤ B)
    (hsr : s ^ 2 ≤ r) (hsmall : c₀ * s + B * r ≤ 1 / 2)
    (hsq : |y ^ 2 - (1 - c₀ * s)| ≤ B * r) :
    |y - (1 - (c₀ / 2) * s)| ≤ (4 / 3) * (B + (c₀ / 2) ^ 2) * r := by
  have hr_nn : 0 ≤ r := le_trans (sq_nonneg s) hsr
  have hcs_le : c₀ * s ≤ 1 / 2 := by nlinarith
  have hpos : 3 / 4 ≤ y + (1 - (c₀ / 2) * s) := by linarith
  have hdiff_sq :
      (y - (1 - (c₀ / 2) * s)) * (y + (1 - (c₀ / 2) * s)) =
        (y ^ 2 - (1 - c₀ * s)) - (c₀ / 2) ^ 2 * s ^ 2 := by ring
  have habs_prod :
      |y - (1 - (c₀ / 2) * s)| * (3 / 4) ≤
        |y - (1 - (c₀ / 2) * s)| * (y + (1 - (c₀ / 2) * s)) :=
    mul_le_mul_of_nonneg_left hpos (abs_nonneg _)
  have habs_eq :
      |y - (1 - (c₀ / 2) * s)| * (y + (1 - (c₀ / 2) * s)) =
        |(y ^ 2 - (1 - c₀ * s)) - (c₀ / 2) ^ 2 * s ^ 2| := by
    rw [← abs_of_nonneg (show 0 ≤ y + (1 - (c₀ / 2) * s) by linarith), ← abs_mul, hdiff_sq]
  have htri :
      |(y ^ 2 - (1 - c₀ * s)) - (c₀ / 2) ^ 2 * s ^ 2| ≤ (B + (c₀ / 2) ^ 2) * r := by
    have hnn : 0 ≤ (c₀ / 2) ^ 2 * s ^ 2 := by positivity
    have hsq_r : (c₀ / 2) ^ 2 * s ^ 2 ≤ (c₀ / 2) ^ 2 * r :=
      mul_le_mul_of_nonneg_left hsr (sq_nonneg _)
    calc |(y ^ 2 - (1 - c₀ * s)) - (c₀ / 2) ^ 2 * s ^ 2| ≤
          |y ^ 2 - (1 - c₀ * s)| + |(c₀ / 2) ^ 2 * s ^ 2| := abs_sub _ _
      _ = |y ^ 2 - (1 - c₀ * s)| + (c₀ / 2) ^ 2 * s ^ 2 := by rw [abs_of_nonneg hnn]
      _ ≤ B * r + (c₀ / 2) ^ 2 * r := by linarith
      _ = (B + (c₀ / 2) ^ 2) * r := by ring
  linarith

/-- Converts two-sided quadratic norm-squared bounds on $1 - \|e^{t\mathbf{L}} x\|_2^2$ into the
linearized spectral-norm asymptotic $\|e^{t\mathbf{L}}\|_2 = 1 - (c_0/2) t^a +
\mathcal{O}(t^{a+1})$. -/
theorem shortTimeBound_of_quadratic_bounds {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ}
    {a c₀ B eps₁ : ℝ} (ha : 1 ≤ a) (hc₀ : 0 < c₀) (hB : 0 ≤ B) (heps₁ : 0 < eps₁)
    (hlo : ∀ t ∈ Set.Ico (0 : ℝ) eps₁, ∀ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 →
      c₀ * t ^ a - B * t ^ (a + 1) ≤
        1 - ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L)) x‖ ^ 2)
    (hhi : ∀ t ∈ Set.Ico (0 : ℝ) eps₁, ∃ x₀ : EuclideanSpace ℂ (Fin n), ‖x₀‖ = 1 ∧
      1 - ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L)) x₀‖ ^ 2 ≤
        c₀ * t ^ a + B * t ^ (a + 1)) :
    ∃ c eps C : ℝ, 0 < c ∧ 0 < eps ∧ 0 ≤ C ∧
      ∀ t ∈ Set.Ico (0 : ℝ) eps,
        |‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L))‖ - (1 - c * t ^ a)| ≤
          C * t ^ (a + 1) := by
  let c : ℝ := c₀ / 2
  let M : ℝ := c₀ + B + 1
  have hM_pos : 0 < M := by linarith
  let eps : ℝ := min eps₁ (min 1 (1 / (2 * M)))
  have heps_pos : 0 < eps := lt_min heps₁ (lt_min zero_lt_one (div_pos zero_lt_one (by linarith)))
  let C : ℝ := (4 / 3) * (B + c ^ 2)
  refine ⟨c, eps, C, half_pos hc₀, heps_pos, by positivity, fun t ht ↦ ?_⟩
  have ht_eps₁ : t ∈ Set.Ico (0 : ℝ) eps₁ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have ht_le_one : t ≤ 1 := le_trans ht.2.le (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_le_M : t ≤ 1 / (2 * M) :=
    le_trans ht.2.le (le_trans (min_le_right _ _) (min_le_right _ _))
  let s : ℝ := t ^ a
  let r : ℝ := t ^ (a + 1)
  have hs_le_t : s ≤ t := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [s, Real.zero_rpow (show a ≠ 0 by linarith)]
    · simpa [s, Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (y := a) (z := 1) ht_pos ht_le_one ha
  have hs_sq_le : s ^ 2 ≤ r := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [s, r, Real.zero_rpow (show a ≠ 0 by linarith),
        Real.zero_rpow (show a + 1 ≠ 0 by linarith)]
    · have h2a : s ^ 2 = t ^ (2 * a) := by
        dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1]; ring_nf
      rw [h2a]; exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le_one (by linarith)
  have hsmall : c₀ * s + B * r ≤ 1 / 2 := by
    have hr_le_s : r ≤ s := by
      dsimp only [r, s]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [Real.zero_rpow (show a ≠ 0 by linarith), Real.zero_rpow (show a + 1 ≠ 0 by linarith)]
      · rw [Real.rpow_add ht_pos, Real.rpow_one]
        exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1 a) ht_le_one
    have hr_le_t : r ≤ t := hr_le_s.trans hs_le_t
    have hMt : M * t ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left ht_le_M hM_pos.le
      have h2 : M * (1 / (2 * M)) = 1 / 2 := by field_simp [hM_pos.ne']
      linarith
    nlinarith
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L))
  have hsq_hi : ‖T‖ ^ 2 ≤ 1 - c₀ * s + B * r := by
    have hR2 : 0 ≤ 1 - c₀ * s + B * r := by nlinarith [sq_nonneg s]
    have hT_le : ‖T‖ ≤ Real.sqrt (1 - c₀ * s + B * r) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let y : EuclideanSpace ℂ (Fin n) := (‖x‖⁻¹) • x
        have hny : ‖y‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
        have hlo_y : c₀ * s - B * r ≤ 1 - ‖T y‖ ^ 2 := hlo t ht_eps₁ y hny
        have hy_sq : ‖T y‖ ^ 2 ≤ 1 - c₀ * s + B * r := by linarith
        have hTx : ‖T x‖ = ‖T y‖ * ‖x‖ := by
          dsimp only [y]
          rw [ContinuousLinearMap.map_smul_of_tower, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnx), inv_mul_eq_div, div_mul_cancel₀ _ hnx.ne']
        rw [hTx]; exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hy_sq) hnx.le
    calc ‖T‖ ^ 2 ≤ (Real.sqrt (1 - c₀ * s + B * r)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hT_le 2
      _ = 1 - c₀ * s + B * r := Real.sq_sqrt hR2
  obtain ⟨x₀, hnx₀, hhi_x₀⟩ := hhi t ht_eps₁
  have hsq_lo : 1 - c₀ * s - B * r ≤ ‖T‖ ^ 2 := by
    have h1 : ‖T x₀‖ ^ 2 ≤ ‖T‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [hnx₀] using T.le_opNorm x₀) 2
    have hhi_T : 1 - ‖T x₀‖ ^ 2 ≤ c₀ * s + B * r := hhi_x₀
    linarith
  exact abs_sub_one_sub_of_sq (norm_nonneg T) hc₀.le hB hs_sq_le hsmall
    (abs_le.mpr ⟨by linarith [hsq_lo], by linarith [hsq_hi]⟩)

/-- Short-time decay bound $\|e^{t\mathbf{L}}\|_2 = 1 - c t + \mathcal{O}(t^2)$ in the
dissipative ($m_{HC}(\mathbf{L}) = 0$) case. -/
theorem shortTimeBound_of_hasHCIndex_zero {n : ℕ} (hn : 0 < n)
    {L : Matrix (Fin n) (Fin n) ℂ} (hm : HasHCIndex L 0) :
    ∃ c eps C : ℝ, 0 < c ∧ 0 < eps ∧ 0 ≤ C ∧
      ∀ t ∈ Set.Ico (0 : ℝ) eps,
        |‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L))‖ - (1 - c * t ^ (1 : ℝ))| ≤
          C * t ^ ((1 : ℝ) + 1) := by
  have hdiss : IsDissipative L := (isDissipative_iff_hasHCIndex_zero L).mpr hm
  have hD1_pd : (decayCoeff L 1).PosDef := by
    have hD1 : decayCoeff L 1 = (2 : ℝ) • (-Matrix.hermitianPart L) := by
      ext i j; simp [decayCoeff, Complex.real_smul]
    rw [hD1]; exact hdiss.smul (by norm_num : (0 : ℝ) < 2)
  let f : EuclideanSpace ℂ (Fin n) → ℝ := fun x ↦
    (star (WithLp.ofLp x) ⬝ᵥ (decayCoeff L 1 *ᵥ WithLp.ofLp x)).re
  have hf_cont : Continuous f := by
    dsimp only [f, dotProduct, Matrix.mulVec]; fun_prop
  have hS_ne : (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1).Nonempty :=
    ⟨WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℂ)), by simp⟩
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    (isCompact_sphere 0 1).exists_isMinOn hS_ne hf_cont.continuousOn
  have hx₀_norm : ‖x₀‖ = 1 := by simpa using hx₀_mem
  have hx₀_ne : WithLp.ofLp x₀ ≠ 0 := fun h0 ↦ by
    have : x₀ = 0 := WithLp.ofLp_injective 2 h0; simp [this] at hx₀_norm
  obtain ⟨C_R, hCR_nonneg, hexp⟩ := exists_exp_quadratic_expansion L 0
  refine shortTimeBound_of_quadratic_bounds le_rfl (hD1_pd.re_dotProduct_pos hx₀_ne)
    hCR_nonneg zero_lt_one ?_ ?_
  · intro t ht x hnx
    have hrem := abs_le.mp (hexp t ⟨ht.1, ht.2.le⟩ (WithLp.ofLp x))
    have hx_norm1 : (star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp x).re = 1 := by
      rw [← norm_sq_toLp_eq_re_dotProduct, hnx, one_pow]
    have hsum :
        (∑ ℓ ∈ Finset.Icc 1 (2 * 0 + 1),
          t ^ ℓ * (star (WithLp.ofLp x) ⬝ᵥ (decayCoeff L ℓ *ᵥ WithLp.ofLp x)).re) =
        t ^ (1 : ℝ) * f x := by simp [f]
    rw [hx_norm1, hsum, show t ^ 2 = t ^ ((1 : ℝ) + 1) by norm_cast] at hrem
    have hfx : f x₀ ≤ f x := hx₀_min (by simpa using hnx)
    change f x₀ * t ^ (1 : ℝ) - C_R * t ^ ((1 : ℝ) + 1) ≤
      1 - ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L)) (WithLp.toLp 2 x.ofLp)‖ ^ 2
    nlinarith [Real.rpow_nonneg ht.1 1]
  · intro t ht
    refine ⟨x₀, hx₀_norm, ?_⟩
    have hrem := abs_le.mp (hexp t ⟨ht.1, ht.2.le⟩ (WithLp.ofLp x₀))
    have hx_norm1 : (star (WithLp.ofLp x₀) ⬝ᵥ WithLp.ofLp x₀).re = 1 := by
      rw [← norm_sq_toLp_eq_re_dotProduct, hx₀_norm, one_pow]
    have hsum :
        (∑ ℓ ∈ Finset.Icc 1 (2 * 0 + 1),
          t ^ ℓ * (star (WithLp.ofLp x₀) ⬝ᵥ (decayCoeff L ℓ *ᵥ WithLp.ofLp x₀)).re) =
        t ^ (1 : ℝ) * f x₀ := by simp [f]
    rw [hx_norm1, hsum, show t ^ 2 = t ^ ((1 : ℝ) + 1) by norm_cast] at hrem
    change 1 - ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • L))
      (WithLp.toLp 2 x₀.ofLp)‖ ^ 2 ≤ f x₀ * t ^ (1 : ℝ) + C_R * t ^ ((1 : ℝ) + 1)
    linarith [hrem.2]

end DissipativeCase

end Papers.arxiv_2310_19758
