module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaled Hariz, Sina Ober-Blöbaum, Fernando
   Jimenez, "On Runge-Kutta convolution quadrature based fractional variational integrators",
   arXiv:2510.11082 (v1), https://arxiv.org/abs/2510.11082. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11082.GalerkinVariational
public import Papers.arxiv_2510_11082.RKCQ

/-!
# Fractional Variational Integrators with RKCQ

Formalization of Section 4.2 ("Discrete Setting Based on RKCQ") of Belgacem, Ober-Blöbaum, and
Jiménez (`arXiv:2510.11082v1`), covering:

* **Lemma 4.1 (`\label{ConvPropertiesRK1}`, `\label{AsymmetricInt:2}`)**: discrete convolution
  semigroup property `𝓙_σ^α ∘ 𝓙_σ^α = 𝓙_σ^{(2α)}` (`σ ∈ {-, +}`) from the power-series Cauchy
  product of RKCQ weights, and discrete asymmetric integration by parts.
* **Lemma 4.2 (`\label{ConvPropertiesRK2}`, `\label{AsymmetricInt:3}`)**: weighted discrete
  asymmetric integration by parts with diagonal Butcher weight matrix `B = diag(b)`.
* **Lemma 4.3 (`\label{VariationCommRK}`)**: variation commutation `δ 𝒟^α_± = 𝒟^α_± δ`.
* **Theorem 4.2 (`\label{thm:maintheorem}`, `\label{FinalRK}`)**: sufficiency of the discrete
  Fractional Euler–Lagrange (FDEL) equations for stationarity of the discrete restricted action
  `ℒ_d(x_d, y_d)` (`\label{DiscFracActionHORK}`), together with Algorithm 2
  (`\label{alg:FractionalAlgorithm}`), a non-vacuity witness, and a counterexample documenting
  the `b_s` vs `b_{s+1}` index typo in eq. `(42a)` (`\label{FinalRK1}`).
-/

open InnerProductSpace
open scoped RealInnerProductSpace

namespace Papers.arxiv_2510_11082

@[expose] public section

/-! ### 1. Semigroup Property and Asymmetric Integration by Parts (Lemmas 4.1 & 4.2) -/

/-- Cauchy-product semigroup condition `∑_{m=0}^n W_m^{(α)} W_{n-m}^{(α)} = W_n^{(2α)}` satisfied
by RKCQ weight sequences generated from `K^{(α)}(s) K^{(α)}(s) = K^{(2α)}(s)`. -/
def IsSemigroupConvolutionWeights {r : ℕ}
    (W_alpha W_two_alpha : ℕ → Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ∀ n : ℕ, (∑ m ∈ Finset.range (n + 1), W_alpha m * W_alpha (n - m)) = W_two_alpha n

/-- Unfolding lemma for `IsSemigroupConvolutionWeights`. -/
theorem isSemigroupConvolutionWeights_def {r : ℕ}
    (W_alpha W_two_alpha : ℕ → Matrix (Fin r) (Fin r) ℝ) :
    IsSemigroupConvolutionWeights W_alpha W_two_alpha =
      ∀ n : ℕ, (∑ m ∈ Finset.range (n + 1), W_alpha m * W_alpha (n - m)) = W_two_alpha n := rfl

section DiscreteRKCQProperties
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 4.1(1) for `σ = -` (`\label{ConvPropertiesRK1}`)**:
discrete retarded semigroup property `(𝓙^α_- (𝓙^α_- f))_k^i = (𝓙^{(2α)}_- f)_k^i`. -/
theorem rkcqRetarded_comp_eq {r : ℕ}
    {W_alpha W_two_alpha : ℕ → Matrix (Fin r) (Fin r) ℝ}
    (hW : IsSemigroupConvolutionWeights W_alpha W_two_alpha)
    (f : ℕ → Fin r → E) (k : ℕ) (i : Fin r) :
    rkcqRetarded W_alpha (rkcqRetarded W_alpha f) k i = rkcqRetarded W_two_alpha f k i := by
  simp only [rkcqRetarded_def]
  have h1 : (∑ n ∈ Finset.range (k + 1), ∑ j : Fin r,
      W_alpha n i j • ∑ m ∈ Finset.range (k - n + 1), ∑ l : Fin r,
        W_alpha m j l • f (k - n - m) l) =
      ∑ p ∈ Finset.range (k + 1), ∑ l : Fin r,
        (∑ n ∈ Finset.range (p + 1), ∑ j : Fin r, W_alpha n i j * W_alpha (p - n) j l) •
          f (k - p) l := by
    have hL : (∑ n ∈ Finset.range (k + 1), ∑ j : Fin r,
        W_alpha n i j • ∑ m ∈ Finset.range (k - n + 1), ∑ l : Fin r,
          W_alpha m j l • f (k - n - m) l) =
        ∑ nm ∈ (Finset.range (k + 1)).sigma (fun n ↦ Finset.range (k - n + 1)),
          ∑ l : Fin r, (∑ j : Fin r, W_alpha nm.1 i j * W_alpha nm.2 j l) •
            f (k - nm.1 - nm.2) l := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Finset.smul_sum, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm]
    have hR : (∑ p ∈ Finset.range (k + 1), ∑ l : Fin r,
        (∑ n ∈ Finset.range (p + 1), ∑ j : Fin r, W_alpha n i j * W_alpha (p - n) j l) •
          f (k - p) l) =
        ∑ pn ∈ (Finset.range (k + 1)).sigma (fun p ↦ Finset.range (p + 1)),
          ∑ l : Fin r, (∑ j : Fin r, W_alpha pn.2 i j * W_alpha (pn.1 - pn.2) j l) •
            f (k - pn.1) l := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Finset.sum_smul]
    rw [hL, hR]
    refine Finset.sum_bij (fun nm _ ↦ ⟨nm.1 + nm.2, nm.1⟩) ?_ ?_ ?_ ?_
    · intro nm hnm
      simp only [Finset.mem_sigma, Finset.mem_range] at hnm ⊢
      omega
    · intro nm₁ _ nm₂ _ heq
      have h1' : nm₁.1 + nm₁.2 = nm₂.1 + nm₂.2 := congrArg Sigma.fst heq
      have h2' : nm₁.1 = nm₂.1 := congrArg Sigma.snd heq
      exact Sigma.ext (by omega) (heq_of_eq (by omega))
    · intro pn hpn
      simp only [Finset.mem_sigma, Finset.mem_range] at hpn
      refine ⟨⟨pn.2, pn.1 - pn.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · exact Sigma.ext (by dsimp only; omega) HEq.rfl
    · intro nm _
      dsimp only
      rw [Nat.add_sub_cancel_left, Nat.sub_sub]
  rw [h1]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  have hWp := congrFun (congrFun (hW p) i) l
  simpa [Matrix.sum_apply, Matrix.mul_apply] using hWp

/-- **Lemma 4.1(1) for `σ = +` (`\label{ConvPropertiesRK1}`)**:
discrete advanced semigroup property `(𝓙^α_+ (𝓙^α_+ f))_k^i = (𝓙^{(2α)}_+ f)_k^i` for `k ≤ N`. -/
theorem rkcqAdvanced_comp_eq {r : ℕ}
    {W_alpha W_two_alpha : ℕ → Matrix (Fin r) (Fin r) ℝ}
    (hW : IsSemigroupConvolutionWeights W_alpha W_two_alpha)
    (N : ℕ) (f : ℕ → Fin r → E) {k : ℕ} (hk : k ≤ N) (i : Fin r) :
    rkcqAdvanced W_alpha N (rkcqAdvanced W_alpha N f) k i =
      rkcqAdvanced W_two_alpha N f k i := by
  simp only [rkcqAdvanced_def]
  have h1 : (∑ n ∈ Finset.range (N + 1 - k), ∑ j : Fin r,
      W_alpha n j i • ∑ m ∈ Finset.range (N + 1 - (k + n)), ∑ l : Fin r,
        W_alpha m l j • f (k + n + m) l) =
      ∑ p ∈ Finset.range (N + 1 - k), ∑ l : Fin r,
        (∑ n ∈ Finset.range (p + 1), ∑ j : Fin r, W_alpha (p - n) l j * W_alpha n j i) •
          f (k + p) l := by
    have hL : (∑ n ∈ Finset.range (N + 1 - k), ∑ j : Fin r,
        W_alpha n j i • ∑ m ∈ Finset.range (N + 1 - (k + n)), ∑ l : Fin r,
          W_alpha m l j • f (k + n + m) l) =
        ∑ nm ∈ (Finset.range (N + 1 - k)).sigma (fun n ↦ Finset.range (N + 1 - (k + n))),
          ∑ l : Fin r, (∑ j : Fin r, W_alpha nm.2 l j * W_alpha nm.1 j i) •
            f (k + nm.1 + nm.2) l := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Finset.smul_sum, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
    have hR : (∑ p ∈ Finset.range (N + 1 - k), ∑ l : Fin r,
        (∑ n ∈ Finset.range (p + 1), ∑ j : Fin r, W_alpha (p - n) l j * W_alpha n j i) •
          f (k + p) l) =
        ∑ pn ∈ (Finset.range (N + 1 - k)).sigma (fun p ↦ Finset.range (p + 1)),
          ∑ l : Fin r, (∑ j : Fin r, W_alpha (pn.1 - pn.2) l j * W_alpha pn.2 j i) •
            f (k + pn.1) l := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Finset.sum_smul]
    rw [hL, hR]
    refine Finset.sum_bij (fun nm _ ↦ ⟨nm.1 + nm.2, nm.1⟩) ?_ ?_ ?_ ?_
    · intro nm hnm
      simp only [Finset.mem_sigma, Finset.mem_range] at hnm ⊢
      omega
    · intro nm₁ _ nm₂ _ heq
      have h1' : nm₁.1 + nm₁.2 = nm₂.1 + nm₂.2 := congrArg Sigma.fst heq
      have h2' : nm₁.1 = nm₂.1 := congrArg Sigma.snd heq
      exact Sigma.ext (by omega) (heq_of_eq (by omega))
    · intro pn hpn
      simp only [Finset.mem_sigma, Finset.mem_range] at hpn
      refine ⟨⟨pn.2, pn.1 - pn.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · exact Sigma.ext (by dsimp only; omega) HEq.rfl
    · intro nm _
      dsimp only
      rw [Nat.add_sub_cancel_left, Nat.add_assoc]
  rw [h1]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  have hWp := congrFun (congrFun (hW p) l) i
  have hrefl : (∑ n ∈ Finset.range (p + 1), ∑ j : Fin r, W_alpha (p - n) l j * W_alpha n j i) =
      ∑ m ∈ Finset.range (p + 1), ∑ j : Fin r, W_alpha m l j * W_alpha (p - m) j i := by
    rw [← Finset.sum_range_reflect (fun m ↦ ∑ j : Fin r, W_alpha m l j * W_alpha (p - m) j i)
      (p + 1)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    have hsub : p + 1 - 1 - n = p - n := by omega
    have hsub2 : p - (p - n) = n := by omega
    rw [hsub, hsub2]
  rw [hrefl]
  simpa [Matrix.sum_apply, Matrix.mul_apply] using hWp

/-- **Lemma 4.1(2) (`\label{AsymmetricInt:2}`, eq. (32))**:
discrete asymmetric integration by parts
`∑_{k=0}^N ⟨g_k, 𝓙^α_- f_k⟩ = ∑_{k=0}^N ⟨𝓙^α_+ g_k, f_k⟩`. -/
theorem rkcq_asymmetric_ibp {r : ℕ} (W : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (N : ℕ) (f g : ℕ → Fin r → E) :
    (∑ k ∈ Finset.range (N + 1), ∑ i : Fin r, ⟪g k i, rkcqRetarded W f k i⟫_ℝ) =
      ∑ k ∈ Finset.range (N + 1), ∑ i : Fin r, ⟪rkcqAdvanced W N g k i, f k i⟫_ℝ := by
  have hL : (∑ k ∈ Finset.range (N + 1), ∑ i : Fin r, ⟪g k i, rkcqRetarded W f k i⟫_ℝ) =
      ∑ kn ∈ (Finset.range (N + 1)).sigma (fun k ↦ Finset.range (k + 1)),
        ∑ i : Fin r, ∑ j : Fin r, W kn.2 i j * ⟪g kn.1 i, f (kn.1 - kn.2) j⟫_ℝ := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [rkcqRetarded_def, inner_sum, real_inner_smul_right]
    rw [Finset.sum_comm]
  have hR : (∑ k ∈ Finset.range (N + 1), ∑ i : Fin r, ⟪rkcqAdvanced W N g k i, f k i⟫_ℝ) =
      ∑ kn ∈ (Finset.range (N + 1)).sigma (fun k ↦ Finset.range (N + 1 - k)),
        ∑ i : Fin r, ∑ j : Fin r, W kn.2 i j * ⟪g (kn.1 + kn.2) i, f kn.1 j⟫_ℝ := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [rkcqAdvanced_def, sum_inner, real_inner_smul_left]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_comm
  rw [hL, hR]
  refine Finset.sum_bij (fun kn _ ↦ ⟨kn.1 - kn.2, kn.2⟩) ?_ ?_ ?_ ?_
  · intro kn hkn
    simp only [Finset.mem_sigma, Finset.mem_range] at hkn ⊢
    omega
  · intro kn₁ hkn₁ kn₂ hkn₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hkn₁ hkn₂
    have h1' : kn₁.1 - kn₁.2 = kn₂.1 - kn₂.2 := congrArg Sigma.fst heq
    have h2' : kn₁.2 = kn₂.2 := congrArg Sigma.snd heq
    exact Sigma.ext (by omega) (heq_of_eq (by omega))
  · intro kn hkn
    simp only [Finset.mem_sigma, Finset.mem_range] at hkn
    refine ⟨⟨kn.1 + kn.2, kn.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · exact Sigma.ext (by dsimp only; omega) HEq.rfl
  · intro kn hkn
    simp only [Finset.mem_sigma, Finset.mem_range] at hkn
    dsimp only
    have hadd : kn.1 - kn.2 + kn.2 = kn.1 := Nat.sub_add_cancel (by omega)
    rw [hadd]

/-- Action of the diagonal quadrature weight matrix `B = diag(b)` on stage vectors. -/
def diagWeightMul {r : ℕ} (b : Fin r → ℝ) (f : ℕ → Fin r → E) (k : ℕ) (i : Fin r) : E :=
  b i • f k i

/-- Unfolding lemma for `diagWeightMul`. -/
theorem diagWeightMul_def {r : ℕ} (b : Fin r → ℝ) (f : ℕ → Fin r → E) (k : ℕ) (i : Fin r) :
    diagWeightMul b f k i = b i • f k i := rfl

/-- **Lemma 4.2 (`\label{ConvPropertiesRK2}`, `\label{AsymmetricInt:3}`, eq. (33))**:
weighted discrete asymmetric integration by parts
`∑_{k=0}^N ⟨g_k, 𝓙^α_- (B f)_k⟩ = ∑_{k=0}^N ⟨B 𝓙^α_+ g_k, f_k⟩`. -/
theorem rkcq_weighted_asymmetric_ibp {r : ℕ} (W : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (b : Fin r → ℝ) (N : ℕ) (f g : ℕ → Fin r → E) :
    (∑ k ∈ Finset.range (N + 1), ∑ i : Fin r, ⟪g k i, rkcqRetarded W (diagWeightMul b f) k i⟫_ℝ) =
      ∑ k ∈ Finset.range (N + 1), ∑ i : Fin r,
        ⟪diagWeightMul b (rkcqAdvanced W N g) k i, f k i⟫_ℝ := by
  rw [rkcq_asymmetric_ibp W N (diagWeightMul b f) g]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diagWeightMul_def, real_inner_smul_right, real_inner_smul_left]

/-- **Analytic RKCQ semigroup weight identity (Lemma 4.1(1) via Section 3.2)**:
for any A-stable Runge–Kutta tableau `T` with invertible `A` and `‖R(∞)‖ < 1`, `0 < R < 1`,
`0 < h`, and `α : ℝ`, the real RKCQ weights `W_n^{(α)} = rkcqFracWeightReal T α R h n` satisfy
`IsSemigroupConvolutionWeights (rkcqFracWeightReal T α R h) (rkcqFracWeightReal T (2 * α) R h)`. -/
theorem isSemigroupConvolutionWeights_rkcqFracWeightReal {r : ℕ} (T : ButcherTableau r)
    (hA : IsUnit T.matrix.det) (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {R h : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hh : 0 < h) (α : ℝ) :
    IsSemigroupConvolutionWeights (rkcqFracWeightReal T α R h)
      (rkcqFracWeightReal T (2 * α) R h) := by
  intro n
  rw [show (2 : ℝ) * α = α + α by ring]
  exact rkcqFracWeightReal_add T hA hast hinf hR0 hR1 hh α α n

/-- Retarded semigroup composition for the analytic RKCQ fractional weights
`rkcqFracWeightReal T α R h` (Lemma 4.1(1), `σ = -`). -/
theorem rkcqRetarded_fracWeightReal_comp_eq {r : ℕ} (T : ButcherTableau r)
    (hA : IsUnit T.matrix.det) (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {R h : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hh : 0 < h) (α : ℝ)
    (f : ℕ → Fin r → E) (k : ℕ) (i : Fin r) :
    rkcqRetarded (rkcqFracWeightReal T α R h)
      (rkcqRetarded (rkcqFracWeightReal T α R h) f) k i =
      rkcqRetarded (rkcqFracWeightReal T (2 * α) R h) f k i :=
  rkcqRetarded_comp_eq
    (isSemigroupConvolutionWeights_rkcqFracWeightReal T hA hast hinf hR0 hR1 hh α) f k i

/-- Advanced semigroup composition for the analytic RKCQ fractional weights
`rkcqFracWeightReal T α R h` (Lemma 4.1(1), `σ = +`). -/
theorem rkcqAdvanced_fracWeightReal_comp_eq {r : ℕ} (T : ButcherTableau r)
    (hA : IsUnit T.matrix.det) (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {R h : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hh : 0 < h) (α : ℝ)
    (N : ℕ) (f : ℕ → Fin r → E) {k : ℕ} (hk : k ≤ N) (i : Fin r) :
    rkcqAdvanced (rkcqFracWeightReal T α R h) N
      (rkcqAdvanced (rkcqFracWeightReal T α R h) N f) k i =
      rkcqAdvanced (rkcqFracWeightReal T (2 * α) R h) N f k i :=
  rkcqAdvanced_comp_eq
    (isSemigroupConvolutionWeights_rkcqFracWeightReal T hA hast hinf hR0 hR1 hh α) N f hk i

end DiscreteRKCQProperties

/-! ### 2. Discrete Restricted Action, Variation Commutation, and Theorem 4.2 -/

section DiscreteRestrictedFVI
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Modified advanced discrete fractional derivative `𝒟̃^α_+ y_k := 𝒟^α_+ (B y)_k`
(Section 4.2, eq. (35)). -/
def rkcqTildeDerivAdvanced {s : ℕ} (W : ℕ → Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)
    (b : Fin (s + 1) → ℝ) (N : ℕ) (y : ℕ → Fin (s + 1) → E) : ℕ → Fin (s + 1) → E :=
  rkcqAdvanced W N (diagWeightMul b y)

/-- Unfolding lemma for `rkcqTildeDerivAdvanced`. -/
theorem rkcqTildeDerivAdvanced_def {s : ℕ} (W : ℕ → Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)
    (b : Fin (s + 1) → ℝ) (N : ℕ) (y : ℕ → Fin (s + 1) → E) :
    rkcqTildeDerivAdvanced W b N y = rkcqAdvanced W N (diagWeightMul b y) := rfl

/-- Conservative part `ℒ_d^{con}(x_d, y_d) = ∑_{k=0}^{N-1} (L_d(x_k) + L_d(y_k))` of the discrete
restricted action (`\label{DiscFracActionHORK}`). -/
def discreteRestrictedConservativeAction {s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (N : ℕ) (x y : ℕ → Fin (s + 1) → E) : ℝ :=
  ∑ k ∈ Finset.range N, (Ld (x k) + Ld (y k))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Unfolding lemma for `discreteRestrictedConservativeAction`. -/
theorem discreteRestrictedConservativeAction_def {s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (N : ℕ) (x y : ℕ → Fin (s + 1) → E) :
    discreteRestrictedConservativeAction Ld N x y =
      ∑ k ∈ Finset.range N, (Ld (x k) + Ld (y k)) := rfl

/-- Fractional part `ℒ_d^{fra}(x_d, y_d) = -ρ h ∑_{k=0}^N ⟨𝒟̃^α_+ y_k, 𝒟^α_- x_k⟩` of the discrete
restricted action (`\label{DiscFracActionHORK}`). -/
def discreteRestrictedFractionalAction {s : ℕ}
    (W : ℕ → Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) (b : Fin (s + 1) → ℝ)
    (ρ h : ℝ) (N : ℕ) (x y : ℕ → Fin (s + 1) → E) : ℝ :=
  -ρ * h * ∑ k ∈ Finset.range (N + 1), ∑ i : Fin (s + 1),
    ⟪rkcqTildeDerivAdvanced W b N y k i, rkcqRetarded W x k i⟫_ℝ

/-- Unfolding lemma for `discreteRestrictedFractionalAction`. -/
theorem discreteRestrictedFractionalAction_def {s : ℕ}
    (W : ℕ → Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) (b : Fin (s + 1) → ℝ)
    (ρ h : ℝ) (N : ℕ) (x y : ℕ → Fin (s + 1) → E) :
    discreteRestrictedFractionalAction W b ρ h N x y =
      -ρ * h * ∑ k ∈ Finset.range (N + 1), ∑ i : Fin (s + 1),
        ⟪rkcqTildeDerivAdvanced W b N y k i, rkcqRetarded W x k i⟫_ℝ := rfl

/-- Total discrete restricted action `ℒ_d(x_d, y_d) = ℒ_d^{con}(x_d, y_d) + ℒ_d^{fra}(x_d, y_d)`
(`\label{DiscFracActionHORK}`). -/
def discreteRestrictedAction {s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (W : ℕ → Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) (b : Fin (s + 1) → ℝ)
    (ρ h : ℝ) (N : ℕ) (x y : ℕ → Fin (s + 1) → E) : ℝ :=
  discreteRestrictedConservativeAction Ld N x y +
    discreteRestrictedFractionalAction W b ρ h N x y

/-- Unfolding lemma for `discreteRestrictedAction`. -/
theorem discreteRestrictedAction_def {s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (W : ℕ → Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) (b : Fin (s + 1) → ℝ)
    (ρ h : ℝ) (N : ℕ) (x y : ℕ → Fin (s + 1) → E) :
    discreteRestrictedAction Ld W b ρ h N x y =
      discreteRestrictedConservativeAction Ld N x y +
        discreteRestrictedFractionalAction W b ρ h N x y := rfl

/-- **Lemma 4.3 (`\label{VariationCommRK}`, retarded part)**:
variation commutes with `𝒟^α_-`. -/
theorem hasDerivAt_rkcqRetarded {r : ℕ} (W : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (x δx : ℕ → Fin r → E) (k : ℕ) (i : Fin r) :
    HasDerivAt (fun ε : ℝ ↦ rkcqRetarded W (fun m j ↦ x m j + ε • δx m j) k i)
      (rkcqRetarded W δx k i) 0 := by
  have heq : (fun ε : ℝ ↦ rkcqRetarded W (fun m j ↦ x m j + ε • δx m j) k i) =
      fun ε : ℝ ↦ rkcqRetarded W x k i + ε • rkcqRetarded W δx k i := by
    ext ε
    simp only [rkcqRetarded_def, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
      mul_comm ε]
  rw [heq]
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (rkcqRetarded W δx k i)).const_add
    (rkcqRetarded W x k i)

/-- **Lemma 4.3 (`\label{VariationCommRK}`, advanced part)**:
variation commutes with `𝒟^α_+`. -/
theorem hasDerivAt_rkcqAdvanced {r : ℕ} (W : ℕ → Matrix (Fin r) (Fin r) ℝ) (N : ℕ)
    (y δy : ℕ → Fin r → E) (k : ℕ) (i : Fin r) :
    HasDerivAt (fun ε : ℝ ↦ rkcqAdvanced W N (fun m j ↦ y m j + ε • δy m j) k i)
      (rkcqAdvanced W N δy k i) 0 := by
  have heq : (fun ε : ℝ ↦ rkcqAdvanced W N (fun m j ↦ y m j + ε • δy m j) k i) =
      fun ε : ℝ ↦ rkcqAdvanced W N y k i + ε • rkcqAdvanced W N δy k i := by
    ext ε
    simp only [rkcqAdvanced_def, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
      mul_comm ε]
  rw [heq]
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (rkcqAdvanced W N δy k i)).const_add
    (rkcqAdvanced W N y k i)

variable [CompleteSpace E]

/-- Discrete Fractional Euler–Lagrange (FDEL) equations (`\label{FinalRK}`, eqs. (42a)–(42d))
for an `(s + 1)`-stage Lobatto IIIC method (`c_1 = 0`, `c_{s+1} = 1`), using the terminal weight
`b_{s+1} = b (Fin.last s)` in the main-node `x`-equation (matching Algorithm 2, line 693). -/
def IsDiscreteRestrictedEulerLagrange {s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (W2 : ℕ → Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) (b : Fin (s + 1) → ℝ)
    (ρ h : ℝ) (N : ℕ) (x y : ℕ → Fin (s + 1) → E) : Prop :=
  (∀ k ∈ Finset.Ico 1 N,
    galerkinPartialGrad Ld (x (k - 1)) (Fin.last s) + galerkinPartialGrad Ld (x k) 0 -
      (ρ * h) • (b 0 • rkcqRetarded W2 x k 0 +
        b (Fin.last s) • rkcqRetarded W2 x (k - 1) (Fin.last s)) = 0) ∧
  (∀ k ∈ Finset.range N, ∀ i : Fin (s + 1), 1 ≤ (i : ℕ) → (i : ℕ) < s →
    galerkinPartialGrad Ld (x k) i - (ρ * h * b i) • rkcqRetarded W2 x k i = 0) ∧
  (∀ k ∈ Finset.Ico 1 N,
    galerkinPartialGrad Ld (y (k - 1)) (Fin.last s) + galerkinPartialGrad Ld (y k) 0 -
      (ρ * h) • (rkcqTildeDerivAdvanced W2 b N y k 0 +
        rkcqTildeDerivAdvanced W2 b N y (k - 1) (Fin.last s)) = 0) ∧
  (∀ k ∈ Finset.range N, ∀ i : Fin (s + 1), 1 ≤ (i : ℕ) → (i : ℕ) < s →
    galerkinPartialGrad Ld (y k) i - (ρ * h) • rkcqTildeDerivAdvanced W2 b N y k i = 0)

/-- Unfolding lemma for `IsDiscreteRestrictedEulerLagrange`. -/
theorem isDiscreteRestrictedEulerLagrange_def {s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (W2 : ℕ → Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) (b : Fin (s + 1) → ℝ)
    (ρ h : ℝ) (N : ℕ) (x y : ℕ → Fin (s + 1) → E) :
    IsDiscreteRestrictedEulerLagrange Ld W2 b ρ h N x y =
      ((∀ k ∈ Finset.Ico 1 N,
        galerkinPartialGrad Ld (x (k - 1)) (Fin.last s) + galerkinPartialGrad Ld (x k) 0 -
          (ρ * h) • (b 0 • rkcqRetarded W2 x k 0 +
            b (Fin.last s) • rkcqRetarded W2 x (k - 1) (Fin.last s)) = 0) ∧
      (∀ k ∈ Finset.range N, ∀ i : Fin (s + 1), 1 ≤ (i : ℕ) → (i : ℕ) < s →
        galerkinPartialGrad Ld (x k) i - (ρ * h * b i) • rkcqRetarded W2 x k i = 0) ∧
      (∀ k ∈ Finset.Ico 1 N,
        galerkinPartialGrad Ld (y (k - 1)) (Fin.last s) + galerkinPartialGrad Ld (y k) 0 -
          (ρ * h) • (rkcqTildeDerivAdvanced W2 b N y k 0 +
            rkcqTildeDerivAdvanced W2 b N y (k - 1) (Fin.last s)) = 0) ∧
      (∀ k ∈ Finset.range N, ∀ i : Fin (s + 1), 1 ≤ (i : ℕ) → (i : ℕ) < s →
        galerkinPartialGrad Ld (y k) i - (ρ * h) • rkcqTildeDerivAdvanced W2 b N y k i = 0)) :=
  rfl

/-- **Theorem 4.2 (`\label{thm:maintheorem}`, sufficiency of the FDEL equations)**:
under the semigroup property `IsSemigroupConvolutionWeights W W2` and continuity at panel
boundaries, if `(x, y)` satisfies `IsDiscreteRestrictedEulerLagrange Ld W2 b ρ h N x y`, then
the discrete restricted action `discreteRestrictedAction Ld W b ρ h N` is stationary at `(x, y)`
under all continuous restricted variations `(x + ε δx, y + ε δx)` with fixed endpoints
`δx 0 0 = 0`, `δx (N - 1) (Fin.last s) = 0`, and `δx N = 0`. -/
theorem isStationary_discreteRestrictedAction_of_fdel {s : ℕ} (hs : 1 ≤ s)
    {Ld : (Fin (s + 1) → E) → ℝ} (hLd : ContDiff ℝ 1 Ld)
    {W W2 : ℕ → Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ}
    (hW : IsSemigroupConvolutionWeights W W2)
    (b : Fin (s + 1) → ℝ) (ρ h : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {x y : ℕ → Fin (s + 1) → E}
    (hfdel : IsDiscreteRestrictedEulerLagrange Ld W2 b ρ h N x y) :
    ∀ δx : ℕ → Fin (s + 1) → E,
      δx 0 0 = 0 →
      δx (N - 1) (Fin.last s) = 0 →
      (∀ i : Fin (s + 1), δx N i = 0) →
      (∀ k < N, δx k (Fin.last s) = δx (k + 1) 0) →
      HasDerivAt
        (fun ε : ℝ ↦ discreteRestrictedAction Ld W b ρ h N
          (fun k i ↦ x k i + ε • δx k i) (fun k i ↦ y k i + ε • δx k i)) 0 0 := by
  intro δx hδ0 hδT hδN hδcont
  -- Step 1: Derivative of the conservative part `ℒ_d^{con}` (`\eqref{eq:variation_proof}`).
  have hcon : HasDerivAt
      (fun ε : ℝ ↦ discreteRestrictedConservativeAction Ld N
        (fun k i ↦ x k i + ε • δx k i) (fun k i ↦ y k i + ε • δx k i))
      (∑ k ∈ Finset.range N, ∑ i : Fin (s + 1),
        ⟪galerkinPartialGrad Ld (x k) i + galerkinPartialGrad Ld (y k) i, δx k i⟫_ℝ) 0 := by
    have heq : (fun ε : ℝ ↦ discreteRestrictedConservativeAction Ld N
        (fun k i ↦ x k i + ε • δx k i) (fun k i ↦ y k i + ε • δx k i)) =
        fun ε : ℝ ↦ ∑ k ∈ Finset.range N,
          (Ld (fun i ↦ x k i + ε • δx k i) + Ld (fun i ↦ y k i + ε • δx k i)) := rfl
    rw [heq]
    have hpanel : ∀ (qk δqk : Fin (s + 1) → E),
        HasDerivAt (fun ε : ℝ ↦ Ld (fun i ↦ qk i + ε • δqk i))
          (∑ i : Fin (s + 1), ⟪galerkinPartialGrad Ld qk i, δqk i⟫_ℝ) 0 := by
      intro qk δqk
      have hlin : HasDerivAt (fun ε : ℝ ↦ fun i : Fin (s + 1) ↦ qk i + ε • δqk i) δqk 0 :=
        (HasDerivAt.const_add qk
          (HasDerivAt.smul_const (hasDerivAt_id' (0 : ℝ)) δqk)).congr_deriv (one_smul ℝ δqk)
      have hbase : HasFDerivAt Ld (fderiv ℝ Ld qk)
          ((fun ε : ℝ ↦ fun i : Fin (s + 1) ↦ qk i + ε • δqk i) 0) := by
        simpa using ((hLd.differentiable one_ne_zero).differentiableAt (x := qk)).hasFDerivAt
      refine (hbase.comp_hasDerivAt 0 hlin).congr_deriv ?_
      simp_rw [inner_galerkinPartialGrad_left]
      exact (sum_galerkinPartialFDeriv_eq_fderiv
        ((hLd.differentiable one_ne_zero).differentiableAt (x := qk)) δqk).symm
    have hsum : HasDerivAt
        (fun ε : ℝ ↦ ∑ k ∈ Finset.range N,
          (Ld (fun i ↦ x k i + ε • δx k i) + Ld (fun i ↦ y k i + ε • δx k i)))
        (∑ k ∈ Finset.range N,
          ((∑ i : Fin (s + 1), ⟪galerkinPartialGrad Ld (x k) i, δx k i⟫_ℝ) +
            ∑ i : Fin (s + 1), ⟪galerkinPartialGrad Ld (y k) i, δx k i⟫_ℝ)) 0 :=
      HasDerivAt.fun_sum fun k _ ↦ (hpanel (x k) (δx k)).add (hpanel (y k) (δx k))
    refine hsum.congr_deriv ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ (inner_add_left _ _ _).symm
  -- Step 2: Derivative of the fractional part `ℒ_d^{fra}` via Lemma 4.3, Lemma 4.1, Lemma 4.2.
  have hfrac_quad : HasDerivAt
      (fun ε : ℝ ↦ discreteRestrictedFractionalAction W b ρ h N
        (fun k i ↦ x k i + ε • δx k i) (fun k i ↦ y k i + ε • δx k i))
      (-ρ * h * ((∑ k ∈ Finset.range (N + 1), ∑ i : Fin (s + 1),
          ⟪rkcqTildeDerivAdvanced W b N δx k i, rkcqRetarded W x k i⟫_ℝ) +
        ∑ k ∈ Finset.range (N + 1), ∑ i : Fin (s + 1),
          ⟪rkcqTildeDerivAdvanced W b N y k i, rkcqRetarded W δx k i⟫_ℝ)) 0 := by
    have heq : (fun ε : ℝ ↦ discreteRestrictedFractionalAction W b ρ h N
        (fun k i ↦ x k i + ε • δx k i) (fun k i ↦ y k i + ε • δx k i)) =
        fun ε : ℝ ↦ -ρ * h *
          ((∑ k ∈ Finset.range (N + 1), ∑ i : Fin (s + 1),
              ⟪rkcqTildeDerivAdvanced W b N y k i, rkcqRetarded W x k i⟫_ℝ) +
            ε * ((∑ k ∈ Finset.range (N + 1), ∑ i : Fin (s + 1),
                ⟪rkcqTildeDerivAdvanced W b N y k i, rkcqRetarded W δx k i⟫_ℝ) +
              ∑ k ∈ Finset.range (N + 1), ∑ i : Fin (s + 1),
                ⟪rkcqTildeDerivAdvanced W b N δx k i, rkcqRetarded W x k i⟫_ℝ) +
            ε ^ 2 * ∑ k ∈ Finset.range (N + 1), ∑ i : Fin (s + 1),
              ⟪rkcqTildeDerivAdvanced W b N δx k i, rkcqRetarded W δx k i⟫_ℝ) := by
      ext ε
      simp only [discreteRestrictedFractionalAction_def, rkcqTildeDerivAdvanced_def]
      congr 1
      have hlin_ret : ∀ (u δu : ℕ → Fin (s + 1) → E) k i,
          rkcqRetarded W (fun m j ↦ u m j + ε • δu m j) k i =
            rkcqRetarded W u k i + ε • rkcqRetarded W δu k i := fun u δu k i ↦ by
        simp only [rkcqRetarded_def, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
          mul_comm ε]
      have hlin_adv : ∀ (u δu : ℕ → Fin (s + 1) → E) k i,
          rkcqAdvanced W N (diagWeightMul b (fun m j ↦ u m j + ε • δu m j)) k i =
            rkcqAdvanced W N (diagWeightMul b u) k i +
              ε • rkcqAdvanced W N (diagWeightMul b δu) k i := fun u δu k i ↦ by
        have hdiag : diagWeightMul b (fun m j ↦ u m j + ε • δu m j) =
            fun m j ↦ diagWeightMul b u m j + ε • diagWeightMul b δu m j := by
          ext m j; simp only [diagWeightMul_def, smul_add, smul_smul, mul_comm (b j)]
        rw [hdiag]
        simp only [rkcqAdvanced_def, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
          mul_comm ε]
      simp_rw [hlin_ret, hlin_adv, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [heq]
    set c0 := ∑ k ∈ Finset.range (N + 1), ∑ i : Fin (s + 1),
      ⟪rkcqTildeDerivAdvanced W b N y k i, rkcqRetarded W x k i⟫_ℝ
    set c1 := (∑ k ∈ Finset.range (N + 1), ∑ i : Fin (s + 1),
        ⟪rkcqTildeDerivAdvanced W b N y k i, rkcqRetarded W δx k i⟫_ℝ) +
      ∑ k ∈ Finset.range (N + 1), ∑ i : Fin (s + 1),
        ⟪rkcqTildeDerivAdvanced W b N δx k i, rkcqRetarded W x k i⟫_ℝ
    set c2 := ∑ k ∈ Finset.range (N + 1), ∑ i : Fin (s + 1),
      ⟪rkcqTildeDerivAdvanced W b N δx k i, rkcqRetarded W δx k i⟫_ℝ
    have hd1 : HasDerivAt (fun ε : ℝ ↦ c0 + ε * c1) (1 * c1) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).mul_const c1).const_add c0
    have hd2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * c2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * c2) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).mul_const c2
    have hd : HasDerivAt (fun ε : ℝ ↦ c0 + ε * c1 + ε ^ 2 * c2)
        ((∑ k ∈ Finset.range (N + 1), ∑ i : Fin (s + 1),
            ⟪rkcqTildeDerivAdvanced W b N δx k i, rkcqRetarded W x k i⟫_ℝ) +
          ∑ k ∈ Finset.range (N + 1), ∑ i : Fin (s + 1),
            ⟪rkcqTildeDerivAdvanced W b N y k i, rkcqRetarded W δx k i⟫_ℝ) 0 :=
      (hd1.add hd2).congr_deriv (by dsimp only [c1]; ring)
    simpa using hd.const_mul (-ρ * h)
  -- Step 3: Apply asymmetric IBP (Lemma 4.1(2)) and semigroup composition (Lemma 4.1(1)).
  have hibp1 : (∑ k ∈ Finset.range (N + 1), ∑ i : Fin (s + 1),
      ⟪rkcqTildeDerivAdvanced W b N δx k i, rkcqRetarded W x k i⟫_ℝ) =
      ∑ k ∈ Finset.range N, ∑ i : Fin (s + 1),
        ⟪b i • rkcqRetarded W2 x k i, δx k i⟫_ℝ := by
    have h1 := rkcq_asymmetric_ibp W N (rkcqRetarded W x) (diagWeightMul b δx)
    simp only [rkcqTildeDerivAdvanced_def]
    rw [← h1, Finset.sum_range_succ]
    have hN0 : (∑ i : Fin (s + 1),
        ⟪diagWeightMul b δx N i, rkcqRetarded W (rkcqRetarded W x) N i⟫_ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [diagWeightMul_def, hδN i, smul_zero, inner_zero_left]
    rw [hN0, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [diagWeightMul_def, rkcqRetarded_comp_eq hW, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm]
  have hibp2 : (∑ k ∈ Finset.range (N + 1), ∑ i : Fin (s + 1),
      ⟪rkcqTildeDerivAdvanced W b N y k i, rkcqRetarded W δx k i⟫_ℝ) =
      ∑ k ∈ Finset.range N, ∑ i : Fin (s + 1),
        ⟪rkcqTildeDerivAdvanced W2 b N y k i, δx k i⟫_ℝ := by
    have h2 := rkcq_asymmetric_ibp W N δx (rkcqTildeDerivAdvanced W b N y)
    rw [h2, Finset.sum_range_succ]
    have hN0 : (∑ i : Fin (s + 1),
        ⟪rkcqAdvanced W N (rkcqTildeDerivAdvanced W b N y) N i, δx N i⟫_ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hδN i, inner_zero_right]
    rw [hN0, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mem_range] at hk
    simp only [rkcqTildeDerivAdvanced_def]
    rw [rkcqAdvanced_comp_eq hW N (diagWeightMul b y) (by omega) i]
  have htot := hcon.add hfrac_quad
  refine htot.congr_deriv ?_
  rw [hibp1, hibp2]
  -- Step 4: Split each stage sum into boundary nodes `0`, `Fin.last s`, and interior `1 ≤ i < s`.
  have hsplit_stage : ∀ g : Fin (s + 1) → ℝ,
      (∑ i : Fin (s + 1), g i) =
        g 0 + g (Fin.last s) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) < s), g i := by
    intro g
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (s + 1) ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) < s) g, add_comm]
    have hpair : Finset.univ.filter (fun i : Fin (s + 1) ↦ ¬ (1 ≤ (i : ℕ) ∧ (i : ℕ) < s)) =
        {0, Fin.last s} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_last]
      have hi := i.isLt
      omega
    have hne : (0 : Fin (s + 1)) ≠ Fin.last s := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
      omega
    rw [hpair, Finset.sum_pair hne]
  have htele : ∀ A B : ℕ → ℝ,
      (∑ k ∈ Finset.range N, (A k + B k)) =
        A 0 + (∑ k ∈ Finset.Ico 1 N, (B (k - 1) + A k)) + B (N - 1) := by
    intro A B
    have h1 : (∑ k ∈ Finset.range N, A k) = A 0 + ∑ k ∈ Finset.Ico 1 N, A k := by
      have hr : Finset.range N = insert 0 (Finset.Ico 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hr, Finset.sum_insert (by simp)]
    have h2 : (∑ k ∈ Finset.range N, B k) =
        (∑ k ∈ Finset.Ico 1 N, B (k - 1)) + B (N - 1) := by
      have hr2 : Finset.range N = insert (N - 1) (Finset.range (N - 1)) := by
        rw [← Finset.range_add_one, Nat.sub_add_cancel hN]
      have hshift : (∑ m ∈ Finset.range (N - 1), B m) =
          ∑ k ∈ Finset.Ico 1 N, B (k - 1) := by
        refine Finset.sum_bij (fun m _ ↦ m + 1)
          (fun m hm ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hm ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - 1, by simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega,
            by simp only [Finset.mem_Ico] at hk; omega⟩)
          (fun _ _ ↦ by simp)
      rw [hr2, Finset.sum_insert Finset.notMem_range_self, hshift, add_comm]
    rw [Finset.sum_add_distrib, h1, h2, ← add_assoc, add_assoc (A 0), ← Finset.sum_add_distrib]
    simp only [add_comm (A _)]
  set Gx : ℕ → Fin (s + 1) → E := fun k i ↦
    galerkinPartialGrad Ld (x k) i - (ρ * h * b i) • rkcqRetarded W2 x k i
  set Gy : ℕ → Fin (s + 1) → E := fun k i ↦
    galerkinPartialGrad Ld (y k) i - (ρ * h) • rkcqTildeDerivAdvanced W2 b N y k i
  have hcomb : (∑ k ∈ Finset.range N, ∑ i : Fin (s + 1),
      ⟪galerkinPartialGrad Ld (x k) i + galerkinPartialGrad Ld (y k) i, δx k i⟫_ℝ) +
      -ρ * h * ((∑ k ∈ Finset.range N, ∑ i : Fin (s + 1),
          ⟪b i • rkcqRetarded W2 x k i, δx k i⟫_ℝ) +
        ∑ k ∈ Finset.range N, ∑ i : Fin (s + 1),
          ⟪rkcqTildeDerivAdvanced W2 b N y k i, δx k i⟫_ℝ) =
      (∑ k ∈ Finset.range N, ∑ i : Fin (s + 1), ⟪Gx k i, δx k i⟫_ℝ) +
        ∑ k ∈ Finset.range N, ∑ i : Fin (s + 1), ⟪Gy k i, δx k i⟫_ℝ := by
    simp only [Gx, Gy, inner_add_left, inner_sub_left, real_inner_smul_left,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [mul_assoc (ρ * h), ← Finset.mul_sum]
    ring
  rw [hcomb]
  have hx_zero : (∑ k ∈ Finset.range N, ∑ i : Fin (s + 1), ⟪Gx k i, δx k i⟫_ℝ) = 0 := by
    simp_rw [hsplit_stage (fun i ↦ ⟪Gx _ i, δx _ i⟫_ℝ)]
    rw [Finset.sum_add_distrib, htele (fun k ↦ ⟪Gx k 0, δx k 0⟫_ℝ)
      (fun k ↦ ⟪Gx k (Fin.last s), δx k (Fin.last s)⟫_ℝ)]
    rw [hδ0, hδT, inner_zero_right, inner_zero_right, zero_add, add_zero]
    have hmid : (∑ k ∈ Finset.Ico 1 N,
        (⟪Gx (k - 1) (Fin.last s), δx (k - 1) (Fin.last s)⟫_ℝ + ⟪Gx k 0, δx k 0⟫_ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hc : δx (k - 1) (Fin.last s) = δx k 0 := by
        simpa [Nat.sub_add_cancel hk.1] using hδcont (k - 1) (by omega)
      rw [hc, ← inner_add_left]
      have heq0 : Gx (k - 1) (Fin.last s) + Gx k 0 = 0 := by
        have h1 := hfdel.1 k (Finset.mem_Ico.mpr hk)
        calc Gx (k - 1) (Fin.last s) + Gx k 0
            = galerkinPartialGrad Ld (x (k - 1)) (Fin.last s) + galerkinPartialGrad Ld (x k) 0 -
                (ρ * h) • (b 0 • rkcqRetarded W2 x k 0 +
                  b (Fin.last s) • rkcqRetarded W2 x (k - 1) (Fin.last s)) := by
              dsimp only [Gx]; rw [smul_add, smul_smul, smul_smul]; abel
          _ = 0 := h1
      rw [heq0, inner_zero_left]
    have hint : (∑ k ∈ Finset.range N,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) < s),
          ⟪Gx k i, δx k i⟫_ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      dsimp only [Gx]
      rw [hfdel.2.1 k hk i hi.2.1 hi.2.2, inner_zero_left]
    rw [hmid, hint, add_zero]
  have hy_zero : (∑ k ∈ Finset.range N, ∑ i : Fin (s + 1), ⟪Gy k i, δx k i⟫_ℝ) = 0 := by
    simp_rw [hsplit_stage (fun i ↦ ⟪Gy _ i, δx _ i⟫_ℝ)]
    rw [Finset.sum_add_distrib, htele (fun k ↦ ⟪Gy k 0, δx k 0⟫_ℝ)
      (fun k ↦ ⟪Gy k (Fin.last s), δx k (Fin.last s)⟫_ℝ)]
    rw [hδ0, hδT, inner_zero_right, inner_zero_right, zero_add, add_zero]
    have hmid : (∑ k ∈ Finset.Ico 1 N,
        (⟪Gy (k - 1) (Fin.last s), δx (k - 1) (Fin.last s)⟫_ℝ + ⟪Gy k 0, δx k 0⟫_ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hc : δx (k - 1) (Fin.last s) = δx k 0 := by
        simpa [Nat.sub_add_cancel hk.1] using hδcont (k - 1) (by omega)
      rw [hc, ← inner_add_left]
      have heq0 : Gy (k - 1) (Fin.last s) + Gy k 0 = 0 := by
        have h1 := hfdel.2.2.1 k (Finset.mem_Ico.mpr hk)
        calc Gy (k - 1) (Fin.last s) + Gy k 0
            = galerkinPartialGrad Ld (y (k - 1)) (Fin.last s) + galerkinPartialGrad Ld (y k) 0 -
                (ρ * h) • (rkcqTildeDerivAdvanced W2 b N y k 0 +
                  rkcqTildeDerivAdvanced W2 b N y (k - 1) (Fin.last s)) := by
              dsimp only [Gy]; rw [smul_add]; abel
          _ = 0 := h1
      rw [heq0, inner_zero_left]
    have hint : (∑ k ∈ Finset.range N,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (s + 1) ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) < s),
          ⟪Gy k i, δx k i⟫_ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      dsimp only [Gy]
      rw [hfdel.2.2.2 k hk i hi.2.1 hi.2.2, inner_zero_left]
    rw [hmid, hint, add_zero]
  rw [hx_zero, hy_zero, add_zero]

/-- **Theorem 4.2 specialized to analytic RKCQ fractional-derivative weights**:
for an A-stable tableau `T : ButcherTableau (s + 1)` with invertible `A` and `‖R(∞)‖ < 1`,
`0 < R < 1`, and `0 < h`, the RKCQ weights `W = rkcqFracWeightReal T (-α) R h` and
`W2 = rkcqFracWeightReal T (-(2 * α)) R h` automatically satisfy the semigroup hypothesis via
`isSemigroupConvolutionWeights_rkcqFracWeightReal`, so any solution of the FDEL equations for
`W2` is stationary for the discrete restricted action with weights `W`. -/
theorem isStationary_discreteRestrictedAction_of_rkcq_fdel {s : ℕ} (hs : 1 ≤ s)
    (T : ButcherTableau (s + 1)) (hA : IsUnit T.matrix.det) (hast : T.IsAStable)
    (hinf : ‖T.stabilityAtInfinity‖ < 1) {R h : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hh : 0 < h)
    (α : ℝ) {Ld : (Fin (s + 1) → E) → ℝ} (hLd : ContDiff ℝ 1 Ld) (ρ : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {x y : ℕ → Fin (s + 1) → E}
    (hfdel : IsDiscreteRestrictedEulerLagrange Ld
      (rkcqFracWeightReal T (-(2 * α)) R h) T.weights ρ h N x y) :
    ∀ δx : ℕ → Fin (s + 1) → E,
      δx 0 0 = 0 →
      δx (N - 1) (Fin.last s) = 0 →
      (∀ i : Fin (s + 1), δx N i = 0) →
      (∀ k < N, δx k (Fin.last s) = δx (k + 1) 0) →
      HasDerivAt
        (fun ε : ℝ ↦ discreteRestrictedAction Ld (rkcqFracWeightReal T (-α) R h) T.weights
          ρ h N (fun k i ↦ x k i + ε • δx k i) (fun k i ↦ y k i + ε • δx k i)) 0 0 := by
  have hW : IsSemigroupConvolutionWeights (rkcqFracWeightReal T (-α) R h)
      (rkcqFracWeightReal T (-(2 * α)) R h) := by
    rw [show -(2 * α) = 2 * (-α) by ring]
    exact isSemigroupConvolutionWeights_rkcqFracWeightReal T hA hast hinf hR0 hR1 hh (-α)
  exact isStationary_discreteRestrictedAction_of_fdel hs hLd hW T.weights ρ h hN hfdel

/-- **Algorithm 2 (`\label{alg:FractionalAlgorithm}`)**: discrete FVI stepping system for `x_d`
given initial value `x_0^1 = x 0 0` and initial momentum `p_{x_0} = px0`. -/
def IsAlgorithm2Step {s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (W2 : ℕ → Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) (b : Fin (s + 1) → ℝ)
    (ρ h : ℝ) (N : ℕ) (px0 : E) (x : ℕ → Fin (s + 1) → E) : Prop :=
  (px0 = -galerkinPartialGrad Ld (x 0) 0 + (ρ * h * b 0) • rkcqRetarded W2 x 0 0 ∧
    ∀ i : Fin (s + 1), 1 ≤ (i : ℕ) → (i : ℕ) < s →
      galerkinPartialGrad Ld (x 0) i - (ρ * h * b i) • rkcqRetarded W2 x 0 i = 0) ∧
  (∀ k ∈ Finset.Ico 1 N,
    galerkinPartialGrad Ld (x (k - 1)) (Fin.last s) + galerkinPartialGrad Ld (x k) 0 -
      (ρ * h) • (b 0 • rkcqRetarded W2 x k 0 +
        b (Fin.last s) • rkcqRetarded W2 x (k - 1) (Fin.last s)) = 0) ∧
  (∀ k ∈ Finset.Ico 1 N, ∀ i : Fin (s + 1), 1 ≤ (i : ℕ) → (i : ℕ) < s →
    galerkinPartialGrad Ld (x k) i - (ρ * h * b i) • rkcqRetarded W2 x k i = 0)

/-- Unfolding lemma for `IsAlgorithm2Step`. -/
theorem isAlgorithm2Step_def {s : ℕ} (Ld : (Fin (s + 1) → E) → ℝ)
    (W2 : ℕ → Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) (b : Fin (s + 1) → ℝ)
    (ρ h : ℝ) (N : ℕ) (px0 : E) (x : ℕ → Fin (s + 1) → E) :
    IsAlgorithm2Step Ld W2 b ρ h N px0 x =
      ((px0 = -galerkinPartialGrad Ld (x 0) 0 + (ρ * h * b 0) • rkcqRetarded W2 x 0 0 ∧
        ∀ i : Fin (s + 1), 1 ≤ (i : ℕ) → (i : ℕ) < s →
          galerkinPartialGrad Ld (x 0) i - (ρ * h * b i) • rkcqRetarded W2 x 0 i = 0) ∧
      (∀ k ∈ Finset.Ico 1 N,
        galerkinPartialGrad Ld (x (k - 1)) (Fin.last s) + galerkinPartialGrad Ld (x k) 0 -
          (ρ * h) • (b 0 • rkcqRetarded W2 x k 0 +
            b (Fin.last s) • rkcqRetarded W2 x (k - 1) (Fin.last s)) = 0) ∧
      (∀ k ∈ Finset.Ico 1 N, ∀ i : Fin (s + 1), 1 ≤ (i : ℕ) → (i : ℕ) < s →
        galerkinPartialGrad Ld (x k) i - (ρ * h * b i) • rkcqRetarded W2 x k i = 0)) := rfl

end DiscreteRestrictedFVI

/-- **Non-vacuity witness for `IsDiscreteRestrictedEulerLagrange`**: on `E = ℝ` with `s = 1`,
`N = 2`, kinetic discrete Lagrangian `L_d(q_0, q_1) = (1 / 2) (q_1 - q_0)^2`, Lobatto IIIC
weights `b = (1/2, 1/2)`, `ρ = 1`, `h = 1`, first-order difference convolution weights
`W_n = [[1, -1], [0, 0]]`, nontrivial constant trajectory `x_k^i = 1`, and adjoint trajectory
`y_k^i = 0`, all four FDEL equations (`\label{FinalRK}`) hold jointly. -/
theorem exists_discreteRestrictedEulerLagrange_witness :
    ∃ (Ld : (Fin 2 → ℝ) → ℝ) (W2 : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (b : Fin 2 → ℝ) (ρ h : ℝ) (x y : ℕ → Fin 2 → ℝ),
      0 < ρ ∧ 0 < h ∧ ContDiff ℝ 1 Ld ∧ x 0 0 ≠ 0 ∧
      IsDiscreteRestrictedEulerLagrange Ld W2 b ρ h 2 x y := by
  let Ld : (Fin 2 → ℝ) → ℝ := fun q ↦ (1 / 2 : ℝ) * (q 1 - q 0) ^ 2
  let W2 : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![(1 : ℝ), -1; 0, 0]
  let b : Fin 2 → ℝ := lobattoIIIC2Tableau.weights
  let x : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1
  let y : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
  have hLd : ContDiff ℝ 1 Ld :=
    contDiff_const.mul (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).sub
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2))).pow 2)
  have hgrad_real : ∀ q i, galerkinPartialGrad Ld q i =
      deriv (fun t : ℝ ↦ Ld (Function.update q i t)) (q i) := by
    intro q i
    have h1 := inner_galerkinPartialGrad_left Ld q i (1 : ℝ)
    simpa [galerkinPartialFDeriv_apply, fderiv_eq_smul_deriv] using h1
  have hgrad0 : ∀ q : Fin 2 → ℝ, galerkinPartialGrad Ld q 0 = -(q 1 - q 0) := by
    intro q
    rw [hgrad_real]
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (q 1 - t) ^ 2) (-(q 1 - q 0)) (q 0) := by
      have hsub : HasDerivAt (fun t : ℝ ↦ q 1 - t) (-1) (q 0) := by
        simpa using (hasDerivAt_id (q 0)).const_sub (q 1)
      simpa using ((hsub.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hcomp : (fun t : ℝ ↦ Ld (Function.update q 0 t)) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * (q 1 - t) ^ 2 := by
      ext t; simp [Ld]
    rw [hcomp, hd.deriv]
  have hgrad1 : ∀ q : Fin 2 → ℝ, galerkinPartialGrad Ld q 1 = q 1 - q 0 := by
    intro q
    rw [hgrad_real]
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - q 0) ^ 2) (q 1 - q 0) (q 1) := by
      have hsub : HasDerivAt (fun t : ℝ ↦ t - q 0) 1 (q 1) := (hasDerivAt_id (q 1)).sub_const (q 0)
      simpa using ((hsub.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hcomp : (fun t : ℝ ↦ Ld (Function.update q 1 t)) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * (t - q 0) ^ 2 := by
      ext t; simp [Ld]
    rw [hcomp, hd.deriv]
  have hret0 : ∀ k, rkcqRetarded W2 x k 0 = 0 := fun k ↦ by
    simp [rkcqRetarded_def, W2, x, Fin.sum_univ_two]
  have hret1 : ∀ k, rkcqRetarded W2 x k 1 = 0 := fun k ↦ by
    simp [rkcqRetarded_def, W2, x, Fin.sum_univ_two]
  have hadv0 : ∀ k, rkcqTildeDerivAdvanced W2 b 2 y k 0 = 0 := fun k ↦ by
    simp [rkcqTildeDerivAdvanced_def, rkcqAdvanced_def, diagWeightMul_def, y]
  have hadv1 : ∀ k, rkcqTildeDerivAdvanced W2 b 2 y k 1 = 0 := fun k ↦ by
    simp [rkcqTildeDerivAdvanced_def, rkcqAdvanced_def, diagWeightMul_def, y]
  refine ⟨Ld, W2, b, 1, 1, x, y, zero_lt_one, zero_lt_one, hLd, one_ne_zero, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [Finset.mem_Ico] at hk
    have hk1 : k = 1 := by omega
    subst hk1
    simp [hgrad0, hgrad1, hret0, hret1, x]
  · intro _ i hi1 hi2
    omega
  · intro k hk
    rw [Finset.mem_Ico] at hk
    have hk1 : k = 1 := by omega
    subst hk1
    simp [hgrad0, hgrad1, hadv0, hadv1, y]
  · intro _ i hi1 hi2
    omega

/-- **Erratum counterexample for eq. `(42a)` (`\label{FinalRK1}`, line 631)**:
for 3-stage Lobatto IIIC (`s = 2`, `b = (1/6, 2/3, 1/6)`), the printed coefficient `b_s`
(index `1` in `Fin 3`, value `2/3`) differs from the terminal weight `b_{s+1}` (`Fin.last 2`,
value `1/6`) used in Algorithm 2 (line 693). On `Ld = 0`, `ρ = 1`, `h = 1`, `N = 2`, with
`rkcqRetarded W2 x 0 (Fin.last 2) = 1` and `rkcqRetarded W2 x 1 0 = 0`, the corrected eq. `(42a)`
evaluates to `-(1 / 6)` whereas the printed eq. `(42a)` with `b_s` evaluates to `-(2 / 3)`. -/
theorem fdel_printed_bs_eq_ne_corrected_bs1_for_lobatto3 :
    let b : Fin 3 → ℝ := lobattoIIIC3Tableau.weights
    let Ld : (Fin 3 → ℝ) → ℝ := fun _ ↦ 0
    let W2 : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ !![0, 0, 0; 0, 0, 0; 0, 0, 1]
    let x : ℕ → Fin 3 → ℝ := fun k _ ↦ if k = 0 then 1 else 0
    (galerkinPartialGrad Ld (x 0) (Fin.last 2) + galerkinPartialGrad Ld (x 1) 0 -
        (1 * 1) • (b 0 • rkcqRetarded W2 x 1 0 +
          b (Fin.last 2) • rkcqRetarded W2 x 0 (Fin.last 2))) ≠
      (galerkinPartialGrad Ld (x 0) (Fin.last 2) + galerkinPartialGrad Ld (x 1) 0 -
        (1 * 1) • (b 0 • rkcqRetarded W2 x 1 0 +
          b ⟨1, by omega⟩ • rkcqRetarded W2 x 0 (Fin.last 2))) := by
  intro b Ld W2 x
  have hgrad : ∀ q i, galerkinPartialGrad Ld q i = 0 := by
    intro q i
    have h1 := inner_galerkinPartialGrad_left Ld q i (1 : ℝ)
    simpa [Ld, galerkinPartialFDeriv_apply, fderiv_eq_smul_deriv] using h1
  have hret0_last : rkcqRetarded W2 x 0 (Fin.last 2) = 1 := by
    simp [rkcqRetarded_def, W2, x, Fin.sum_univ_three]
  have hret1_zero : rkcqRetarded W2 x 1 0 = 0 := by
    simp [rkcqRetarded_def, W2, x, Fin.sum_univ_three]
  rw [hgrad, hgrad, hret0_last, hret1_zero]
  simp only [b, lobattoIIIC3Tableau_weights_apply, Fin.last, Matrix.cons_val_zero, smul_eq_mul]
  norm_num

end

end Papers.arxiv_2510_11082

