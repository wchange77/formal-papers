module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Ollivier, "Which Features are Best for
   Successor Features?", arXiv:2502.10790 (v1), https://arxiv.org/abs/2502.10790. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10790.AdvantageKernel
public import Papers.arxiv_2502_10790.BoltzmannReturn
public import Papers.arxiv_2502_10790.RewardModels

/-!
# Regularized Successor Features, Span Optimality, and Bellman Gap Uninformativeness

Sections 2.3, 4, and Proofs (`L1423-1468, 1784-1830`) of Yann Ollivier, *Which Features are Best
for Successor Features?* (`arXiv:2502.10790v1`): regularized successor features (`def:rsf`),
their Neumann series and Bellman equation, linear-regression weights for goal-reaching and
scattered rewards, change-of-basis invariance, $L^2(\rho)$-orthonormalization, $O(1 / T^2)$
regularized optimality for rewards in the feature span, and feature-independence of expected
Bellman gaps (`prop:gap`) for both regularized and universal successor features under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2502_10790.successorFeatureMap`: discounted successor feature map
  $\psi = \Delta^{-1} \phi$.
- `Papers.arxiv_2502_10790.rsfWeight`, `Papers.arxiv_2502_10790.rsfRewardProj`,
  `Papers.arxiv_2502_10790.rsfQHat`, `Papers.arxiv_2502_10790.rsfPolicy`: linear-regression
  weights $z$, projected reward $\hat r = \Pi r$, estimated $Q$-function $\hat Q = \psi z$, and
  Boltzmann policy $\hat\pi = \mathrm{Bolt}_{\pi_0}(\hat Q)$.
- `Papers.arxiv_2502_10790.l2RhoProjector_eq_of_span_eq`,
  `Papers.arxiv_2502_10790.exists_isL2RhoOrthonormal_basis`,
  `Papers.arxiv_2502_10790.regularizedOptGap_rsfPolicy_isBigO_of_mem_span`: basis/span
  invariance, $L^2(\rho)$-orthonormalization, and $O(1 / T^2)$ span optimality.
- `Papers.arxiv_2502_10790.bellmanGap`, `Papers.arxiv_2502_10790.usfQHat`,
  `Papers.arxiv_2502_10790.gaussianReward_expected_bellmanGap_rsfQHat`,
  `Papers.arxiv_2502_10790.goalReward_expected_bellmanGap_rsfQHat`: expected squared
  $L^2(\rho)$ Bellman gap equals $\#S \times \#A - d$ independently of the features.

## Source correspondence

Corresponds to `whylowfreq.tex`, Section 2.3 (`def:rsf` at
`L581-614`, unnumbered proposition at `L619-622`, basis invariance at `L624-628`), Section 3
(`L718, L761`), Section 4 (`prop:gap` at `L777-808`), and Proofs (`L1423-1468`, `L1784-1830`).

## Formalization Notes

In `whylowfreq.tex` line 595, the vector-valued Bellman equation in `def:rsf` is misprinted as
$\psi = \phi + \gamma P_{\pi_0} \phi$; this module proves the mathematically valid fixed-point
identity $\psi = \phi + \gamma P_{\pi_0} \psi$ (`successorFeatureMap_bellman_eq`).
-/

public section

open Asymptotics Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2502_10790

section RegularizedSuccessorFeatures

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma l2RhoInner_self_eq_l2RhoNormSq (ρ f : S × A → ℝ) :
    l2RhoInner ρ f f = l2RhoNormSq ρ f := by
  simp only [l2RhoInner_def, l2RhoNormSq_def, sq, mul_assoc]

/-- Regularized successor feature map `ψ = Δ⁻¹ Φ` with columns `Q^{π₀}_{Φ_j}`. -/
noncomputable def successorFeatureMap (P : S → A → S → ℝ) (γ : ℝ) (π₀ : Matrix S A ℝ)
    {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) : Matrix (S × A) (Fin d) ℝ :=
  Matrix.of fun sa j ↦ qValue P (fun s a ↦ Φ (s, a) j) γ π₀ sa

/-- Definitional formula for `successorFeatureMap`. -/
lemma successorFeatureMap_def (P : S → A → S → ℝ) (γ : ℝ) (π₀ : Matrix S A ℝ) {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) :
    successorFeatureMap P γ π₀ Φ =
      Matrix.of fun sa j ↦ qValue P (fun s a ↦ Φ (s, a) j) γ π₀ sa := (rfl)

/-- Entrywise evaluation of `successorFeatureMap`. -/
@[simp, grind =]
lemma successorFeatureMap_apply (P : S → A → S → ℝ) (γ : ℝ) (π₀ : Matrix S A ℝ) {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) (sa : S × A) (j : Fin d) :
    successorFeatureMap P γ π₀ Φ sa j = qValue P (fun s a ↦ Φ (s, a) j) γ π₀ sa := (rfl)

/-- Matrix inverse-Laplacian representation `ψ = Δ⁻¹ Φ` for `0 ≤ γ < 1`. -/
theorem successorFeatureMap_eq_inv_laplacian_mul [DecidableEq S] [DecidableEq A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) :
    successorFeatureMap P γ π₀ Φ = (laplacian P γ π₀)⁻¹ * Φ := by
  ext sa j
  have hcol :=
    congrFun (qValue_eq_inv_laplacian_mulVec hP (fun s a ↦ Φ (s, a) j) hγ₀ hγ₁ hπ₀) sa
  rw [successorFeatureMap_apply, hcol]
  rfl

/-- Infinite-series representation `ψ(s, a) = ∑' t, γ^t (P_{π₀}^t Φ)(s, a)` for `0 ≤ γ < 1`. -/
theorem successorFeatureMap_apply_eq_tsum [DecidableEq S] [DecidableEq A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) (sa : S × A) (j : Fin d) :
    successorFeatureMap P γ π₀ Φ sa j =
      ∑' t : ℕ, γ ^ t * (((stateActionTransition P π₀) ^ t) *ᵥ fun x ↦ Φ x j) sa := by
  rw [successorFeatureMap_apply]
  exact qValue_eq_tsum hP (fun s a ↦ Φ (s, a) j) hγ₀ hγ₁ hπ₀ sa

/-- Matrix Laplacian identity `Δ ψ = Φ` for `0 ≤ γ < 1`. -/
theorem laplacian_mul_successorFeatureMap [DecidableEq S] [DecidableEq A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) :
    laplacian P γ π₀ * successorFeatureMap P γ π₀ Φ = Φ := by
  ext sa j
  have hq := congrFun (qValue_bellman_eq hP (fun s a ↦ Φ (s, a) j) hγ₀ hγ₁ hπ₀) sa
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Function.uncurry] using hq

/-- Vector-valued Bellman equation `ψ = Φ + γ • (P_{π₀} * ψ)` for `0 ≤ γ < 1`. -/
theorem successorFeatureMap_bellman_eq {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) :
    successorFeatureMap P γ π₀ Φ =
      Φ + γ • (stateActionTransition P π₀ * successorFeatureMap P γ π₀ Φ) := by
  classical
  have hlap := laplacian_mul_successorFeatureMap hP hγ₀ hγ₁ hπ₀ Φ
  rw [laplacian_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] at hlap
  exact eq_add_of_sub_eq hlap

/-- Action of `successorFeatureMap P γ π₀ Φ` on a weight vector `z` gives `Q^{π₀}_{Φ z}`. -/
theorem successorFeatureMap_mulVec {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (z : Fin d → ℝ) :
    successorFeatureMap P γ π₀ Φ *ᵥ z = qValue P (Function.curry (Φ *ᵥ z)) γ π₀ := by
  classical
  rw [successorFeatureMap_eq_inv_laplacian_mul hP hγ₀ hγ₁ hπ₀ Φ,
    ← Matrix.mulVec_mulVec, qValue_eq_inv_laplacian_mulVec hP _ hγ₀ hγ₁ hπ₀,
    Function.uncurry_curry]

/-- Right-linearity `ψ(Φ * B) = ψ(Φ) * B` under change of feature coordinates `B`. -/
theorem successorFeatureMap_mul {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {d₁ d₂ : ℕ} (Φ : Matrix (S × A) (Fin d₁) ℝ) (B : Matrix (Fin d₁) (Fin d₂) ℝ) :
    successorFeatureMap P γ π₀ (Φ * B) = successorFeatureMap P γ π₀ Φ * B := by
  classical
  rw [successorFeatureMap_eq_inv_laplacian_mul hP hγ₀ hγ₁ hπ₀ (Φ * B),
    successorFeatureMap_eq_inv_laplacian_mul hP hγ₀ hγ₁ hπ₀ Φ, Matrix.mul_assoc]

section RSFDefinitions

variable [DecidableEq S] [DecidableEq A]

/-- Task representation weight vector `z = C⁻¹ Φᵀ diag(ρ) r` in `L²(ρ)` linear regression. -/
noncomputable def rsfWeight (ρ : S × A → ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ)
    (r : S → A → ℝ) : Fin d → ℝ :=
  (featureGram ρ Φ)⁻¹ *ᵥ (Φᵀ *ᵥ (diagRho ρ *ᵥ Function.uncurry r))

/-- Definitional formula for `rsfWeight`. -/
lemma rsfWeight_def (ρ : S × A → ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) :
    rsfWeight ρ Φ r = (featureGram ρ Φ)⁻¹ *ᵥ (Φᵀ *ᵥ (diagRho ρ *ᵥ Function.uncurry r)) :=
  (rfl)

/-- Coordinate evaluation of `rsfWeight`. -/
@[simp, grind =]
lemma rsfWeight_apply (ρ : S × A → ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ)
    (j : Fin d) :
    rsfWeight ρ Φ r j =
      ((featureGram ρ Φ)⁻¹ *ᵥ (Φᵀ *ᵥ (diagRho ρ *ᵥ Function.uncurry r))) j := (rfl)

private lemma transpose_mulVec_diagRho_mulVec_apply (ρ : S × A → ℝ) {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) (v : S × A → ℝ) (j : Fin d) :
    (Φᵀ *ᵥ (diagRho ρ *ᵥ v)) j = l2RhoInner ρ v (fun sa ↦ Φ sa j) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, diagRho_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, l2RhoInner_def]
  refine Finset.sum_congr rfl fun sa _ ↦ by ring

/-- Inner-product expression `z = C⁻¹ (⟨r, Φ_j⟩_{L²(ρ)})_j` for `rsfWeight`. -/
theorem rsfWeight_eq_inv_mulVec_l2RhoInner (ρ : S × A → ℝ) {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) :
    rsfWeight ρ Φ r =
      (featureGram ρ Φ)⁻¹ *ᵥ
        fun j : Fin d ↦ l2RhoInner ρ (Function.uncurry r) (fun sa ↦ Φ sa j) := by
  rw [rsfWeight_def]
  congr 1
  ext j
  exact transpose_mulVec_diagRho_mulVec_apply ρ Φ (Function.uncurry r) j

/-- For `L²(ρ)`-orthonormal features, `z_j = ⟨r, Φ_j⟩_{L²(ρ)}`. -/
theorem rsfWeight_of_orthonormal {ρ : S × A → ℝ} {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hΦ : IsL2RhoOrthonormal ρ Φ) (r : S → A → ℝ) (j : Fin d) :
    rsfWeight ρ Φ r j = l2RhoInner ρ (Function.uncurry r) (fun sa ↦ Φ sa j) := by
  rw [rsfWeight_eq_inv_mulVec_l2RhoInner, (isL2RhoOrthonormal_iff ρ Φ).mp hΦ,
    Matrix.inv_eq_right_inv (Matrix.one_mul 1), Matrix.one_mulVec]

/-- For a goal-reaching reward at `saStar`, `z = C⁻¹ Φ(saStar, ·)`. -/
theorem rsfWeight_goalReward {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0) {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) (saStar : S × A) :
    rsfWeight ρ Φ (Function.curry (goalReward ρ saStar)) =
      (featureGram ρ Φ)⁻¹ *ᵥ fun j ↦ Φ saStar j := by
  rw [rsfWeight_eq_inv_mulVec_l2RhoInner]
  congr 1
  ext j
  rw [Function.uncurry_curry, l2RhoInner_goalReward hρ saStar]

/-- For an `n`-point scattered reward, `z = C⁻¹ ∑ k, w_k Φ(pts k, ·)`. -/
theorem rsfWeight_scatteredTupleReward {ρ : S × A → ℝ} (hρ : ∀ sa, ρ sa ≠ 0) {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) {n : ℕ} (pts : Fin n → S × A) (ws : Fin n → ℝ) :
    rsfWeight ρ Φ (Function.curry (scatteredTupleReward ρ pts ws)) =
      (featureGram ρ Φ)⁻¹ *ᵥ ∑ k : Fin n, ws k • fun j ↦ Φ (pts k) j := by
  rw [rsfWeight_eq_inv_mulVec_l2RhoInner]
  congr 1
  ext j
  rw [Function.uncurry_curry, l2RhoInner_scatteredTupleReward hρ pts ws]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Projected reward `r̂ = Φ z` obtained by linear regression of `r` onto `Φ` in `L²(ρ)`. -/
noncomputable def rsfRewardProj (ρ : S × A → ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ)
    (r : S → A → ℝ) : S × A → ℝ :=
  Φ *ᵥ rsfWeight ρ Φ r

/-- Definitional formula for `rsfRewardProj`. -/
lemma rsfRewardProj_def (ρ : S × A → ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ)
    (r : S → A → ℝ) :
    rsfRewardProj ρ Φ r = Φ *ᵥ rsfWeight ρ Φ r := (rfl)

/-- Pointwise evaluation of `rsfRewardProj`. -/
@[simp, grind =]
lemma rsfRewardProj_apply (ρ : S × A → ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ)
    (r : S → A → ℝ) (sa : S × A) :
    rsfRewardProj ρ Φ r sa = (Φ *ᵥ rsfWeight ρ Φ r) sa := (rfl)

/-- Matrix projector formula `r̂ = Π r` for `rsfRewardProj`. -/
theorem rsfRewardProj_eq_l2RhoProjector_mulVec (ρ : S × A → ℝ) {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) :
    rsfRewardProj ρ Φ r = l2RhoProjector ρ Φ *ᵥ Function.uncurry r := by
  rw [rsfRewardProj_def, rsfWeight_def, l2RhoProjector_def]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- RSF estimated `Q`-function `Q̂ = ψ z` of `π₀` for reward `r`. -/
noncomputable def rsfQHat (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ : ℝ) (π₀ : Matrix S A ℝ)
    {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) : S × A → ℝ :=
  successorFeatureMap P γ π₀ Φ *ᵥ rsfWeight ρ Φ r

/-- Definitional formula for `rsfQHat`. -/
lemma rsfQHat_def (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ : ℝ) (π₀ : Matrix S A ℝ)
    {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) :
    rsfQHat P ρ γ π₀ Φ r = successorFeatureMap P γ π₀ Φ *ᵥ rsfWeight ρ Φ r := (rfl)

/-- Pointwise evaluation of `rsfQHat`. -/
@[simp, grind =]
lemma rsfQHat_apply (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ : ℝ) (π₀ : Matrix S A ℝ)
    {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) (sa : S × A) :
    rsfQHat P ρ γ π₀ Φ r sa = (successorFeatureMap P γ π₀ Φ *ᵥ rsfWeight ρ Φ r) sa := (rfl)

/-- Inner-product expression `Q̂(s, a) = zᵀ ψ(s, a)` for `rsfQHat`. -/
theorem rsfQHat_apply_eq_dotProduct (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ : ℝ)
    (π₀ : Matrix S A ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) (sa : S × A) :
    rsfQHat P ρ γ π₀ Φ r sa =
      rsfWeight ρ Φ r ⬝ᵥ fun j ↦ successorFeatureMap P γ π₀ Φ sa j := by
  rw [rsfQHat_apply, Matrix.mulVec, dotProduct_comm]

/-- Identification `Q̂ = Q^{π₀}_{Π r}` of the RSF estimate with the `Q`-function of the projected
reward `Π r`. -/
theorem rsfQHat_eq_qValue_proj {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ρ : S × A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) :
    rsfQHat P ρ γ π₀ Φ r =
      qValue P (Function.curry (l2RhoProjector ρ Φ *ᵥ Function.uncurry r)) γ π₀ := by
  rw [rsfQHat_def, successorFeatureMap_mulVec hP hγ₀ hγ₁ hπ₀, ← rsfRewardProj_def,
    rsfRewardProj_eq_l2RhoProjector_mulVec]

/-- Error decomposition `Q̂ - Q^{π₀}_r = Q^{π₀}_{(Π - I) r}` for `0 ≤ γ < 1`. -/
theorem rsfQHat_sub_qValue_eq {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ρ : S × A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) :
    rsfQHat P ρ γ π₀ Φ r - qValue P r γ π₀ =
      qValue P (Function.curry ((l2RhoProjector ρ Φ - 1) *ᵥ Function.uncurry r)) γ π₀ := by
  rw [rsfQHat_eq_qValue_proj hP ρ hγ₀ hγ₁ hπ₀ Φ r,
    qValue_eq_inv_laplacian_mulVec hP _ hγ₀ hγ₁ hπ₀,
    qValue_eq_inv_laplacian_mulVec hP r hγ₀ hγ₁ hπ₀,
    qValue_eq_inv_laplacian_mulVec hP _ hγ₀ hγ₁ hπ₀]
  simp only [Function.uncurry_curry, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]

/-- Boltzmann policy `π̂ = Bolt_{π₀, T}(Q̂)` produced by regularized successor features. -/
noncomputable def rsfPolicy (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ T : ℝ)
    (π₀ : Matrix S A ℝ) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) :
    Matrix S A ℝ :=
  boltzmannPolicy π₀ T (rsfQHat P ρ γ π₀ Φ r)

/-- Definitional formula for `rsfPolicy`. -/
lemma rsfPolicy_def (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ T : ℝ) (π₀ : Matrix S A ℝ)
    {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) :
    rsfPolicy P ρ γ T π₀ Φ r = boltzmannPolicy π₀ T (rsfQHat P ρ γ π₀ Φ r) := (rfl)

/-- Entrywise evaluation of `rsfPolicy`. -/
@[simp, grind =]
lemma rsfPolicy_apply (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ T : ℝ) (π₀ : Matrix S A ℝ)
    {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) (s : S) (a : A) :
    rsfPolicy P ρ γ T π₀ Φ r s a =
      boltzmannPolicy π₀ T (rsfQHat P ρ γ π₀ Φ r) s a := (rfl)

/-- `rsfPolicy` is row-stochastic whenever `π₀` is row-stochastic. -/
theorem isStochasticMatrix_rsfPolicy (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ T : ℝ)
    {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) :
    IsStochasticMatrix (rsfPolicy P ρ γ T π₀ Φ r) :=
  isStochasticMatrix_boltzmannPolicy hπ₀ T _

end RSFDefinitions

end RegularizedSuccessorFeatures

section BasisInvarianceAndSpanOptimality

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- Invertible right change of basis `Φ ↦ Φ * B` preserves `l2RhoProjector`. -/
theorem l2RhoProjector_mul {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j))
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsUnit B) :
    l2RhoProjector ρ (Φ * B) = l2RhoProjector ρ Φ := by
  have hG : IsUnit (featureGram ρ Φ) := isUnit_featureGram hρ hli
  have hdetG : IsUnit (featureGram ρ Φ).det := (Matrix.isUnit_iff_isUnit_det _).mp hG
  have hdetB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have hdetBT : IsUnit Bᵀ.det := by rw [Matrix.det_transpose]; exact hdetB
  have hgram : featureGram ρ (Φ * B) = Bᵀ * featureGram ρ Φ * B := by
    simp only [featureGram_def, Matrix.transpose_mul, Matrix.mul_assoc]
  have hinv : (featureGram ρ (Φ * B))⁻¹ = B⁻¹ * (featureGram ρ Φ)⁻¹ * (Bᵀ)⁻¹ := by
    rw [hgram]
    refine Matrix.inv_eq_right_inv ?_
    calc (Bᵀ * featureGram ρ Φ * B) * (B⁻¹ * (featureGram ρ Φ)⁻¹ * (Bᵀ)⁻¹)
        = Bᵀ * featureGram ρ Φ * (B * B⁻¹) * (featureGram ρ Φ)⁻¹ * (Bᵀ)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = Bᵀ * (featureGram ρ Φ * (featureGram ρ Φ)⁻¹) * (Bᵀ)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hdetB, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Bᵀ * (Bᵀ)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hdetG, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ hdetBT
  rw [l2RhoProjector_def, l2RhoProjector_def, hinv, Matrix.transpose_mul]
  calc (Φ * B) * (B⁻¹ * (featureGram ρ Φ)⁻¹ * (Bᵀ)⁻¹) * (Bᵀ * Φᵀ) * diagRho ρ
      = Φ * (B * B⁻¹) * (featureGram ρ Φ)⁻¹ * ((Bᵀ)⁻¹ * Bᵀ) * Φᵀ * diagRho ρ := by
          simp only [Matrix.mul_assoc]
    _ = Φ * (featureGram ρ Φ)⁻¹ * Φᵀ * diagRho ρ := by
          rw [Matrix.mul_nonsing_inv _ hdetB, Matrix.nonsing_inv_mul _ hdetBT, Matrix.mul_one,
            Matrix.mul_one]

/-- Invertible right change of basis `Φ ↦ Φ * B` preserves `rsfQHat`. -/
theorem rsfQHat_mul {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j))
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsUnit B) (r : S → A → ℝ) :
    rsfQHat P ρ γ π₀ (Φ * B) r = rsfQHat P ρ γ π₀ Φ r := by
  rw [rsfQHat_eq_qValue_proj hP ρ hγ₀ hγ₁ hπ₀ (Φ * B) r,
    rsfQHat_eq_qValue_proj hP ρ hγ₀ hγ₁ hπ₀ Φ r, l2RhoProjector_mul hρ hli hB]

/-- Invertible right change of basis `Φ ↦ Φ * B` preserves `rsfPolicy`. -/
theorem rsfPolicy_mul {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (T : ℝ) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j))
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsUnit B) (r : S → A → ℝ) :
    rsfPolicy P ρ γ T π₀ (Φ * B) r = rsfPolicy P ρ γ T π₀ Φ r := by
  rw [rsfPolicy_def, rsfPolicy_def, rsfQHat_mul hP hρ hγ₀ hγ₁ hπ₀ hli hB r]

omit [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] in
private lemma mulVec_eq_sum_col {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (w : Fin d → ℝ) :
    Φ *ᵥ w = ∑ j : Fin d, w j • fun sa : S × A ↦ Φ sa j := by
  ext sa
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- `l2RhoProjector ρ Φ *ᵥ v` lies in the column span of `Φ`. -/
theorem l2RhoProjector_mulVec_mem_span (ρ : S × A → ℝ) {d : ℕ}
    (Φ : Matrix (S × A) (Fin d) ℝ) (v : S × A → ℝ) :
    l2RhoProjector ρ Φ *ᵥ v ∈
      Submodule.span ℝ (Set.range fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j) := by
  rw [l2RhoProjector_def]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [mulVec_eq_sum_col]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨j, rfl⟩

/-- `v - l2RhoProjector ρ Φ *ᵥ v` is `L²(ρ)`-orthogonal to the column span of `Φ`. -/
theorem l2RhoInner_sub_l2RhoProjector_eq_zero {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j))
    (v : S × A → ℝ) {u : S × A → ℝ}
    (hu : u ∈ Submodule.span ℝ (Set.range fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) :
    l2RhoInner ρ u (v - l2RhoProjector ρ Φ *ᵥ v) = 0 := by
  have hdetG : IsUnit (featureGram ρ Φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_featureGram hρ hli)
  have hcol : ∀ j : Fin d,
      l2RhoInner ρ (fun sa ↦ Φ sa j) (v - l2RhoProjector ρ Φ *ᵥ v) = 0 := fun j ↦ by
    have hproj : Φᵀ *ᵥ (diagRho ρ *ᵥ (l2RhoProjector ρ Φ *ᵥ v)) = Φᵀ *ᵥ (diagRho ρ *ᵥ v) := by
      rw [l2RhoProjector_def]
      calc Φᵀ *ᵥ (diagRho ρ *ᵥ ((Φ * (featureGram ρ Φ)⁻¹ * Φᵀ * diagRho ρ) *ᵥ v))
          = ((Φᵀ * diagRho ρ * Φ) * (featureGram ρ Φ)⁻¹) *ᵥ (Φᵀ *ᵥ (diagRho ρ *ᵥ v)) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (featureGram ρ Φ * (featureGram ρ Φ)⁻¹) *ᵥ (Φᵀ *ᵥ (diagRho ρ *ᵥ v)) := by
              rw [← featureGram_def]
        _ = Φᵀ *ᵥ (diagRho ρ *ᵥ v) := by
              rw [Matrix.mul_nonsing_inv _ hdetG, Matrix.one_mulVec]
    have hj := congrFun hproj j
    rw [transpose_mulVec_diagRho_mulVec_apply, transpose_mulVec_diagRho_mulVec_apply,
      l2RhoInner_comm ρ (l2RhoProjector ρ Φ *ᵥ v), l2RhoInner_comm ρ v] at hj
    rw [l2RhoInner_sub_right, hj, sub_self]
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩
    exact hcol j
  | zero => exact l2RhoInner_zero_left ρ _
  | add x y _ _ hx hy => rw [l2RhoInner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [l2RhoInner_smul_left, hx, mul_zero]

private lemma eq_l2RhoProjector_mulVec_of_mem_span {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa)
    {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j))
    {v p : S × A → ℝ}
    (hp_mem : p ∈ Submodule.span ℝ (Set.range fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j))
    (hp_orth : ∀ u ∈ Submodule.span ℝ (Set.range fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j),
      l2RhoInner ρ u (v - p) = 0) :
    p = l2RhoProjector ρ Φ *ᵥ v := by
  let q := l2RhoProjector ρ Φ *ᵥ v
  have hpq : p - q ∈ Submodule.span ℝ (Set.range fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j) :=
    Submodule.sub_mem _ hp_mem (l2RhoProjector_mulVec_mem_span ρ Φ v)
  have h1 : l2RhoInner ρ (p - q) (v - q) = 0 :=
    l2RhoInner_sub_l2RhoProjector_eq_zero hρ hli v hpq
  have h2 : l2RhoInner ρ (p - q) (v - p) = 0 := hp_orth (p - q) hpq
  have hnorm : l2RhoNormSq ρ (p - q) = 0 := by
    rw [← l2RhoInner_self_eq_l2RhoNormSq]
    calc l2RhoInner ρ (p - q) (p - q)
        = l2RhoInner ρ (p - q) ((v - q) - (v - p)) := by congr 1; ext sa; simp
      _ = 0 := by rw [l2RhoInner_sub_right, h1, h2, sub_zero]
  exact sub_eq_zero.mp ((l2RhoNormSq_eq_zero_iff hρ).mp hnorm)

/-- Any vector in the column span of `Φ` is fixed by `l2RhoProjector ρ Φ`. -/
theorem l2RhoProjector_mulVec_eq_self_of_mem_span {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa)
    {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j))
    {v : S × A → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.range fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) :
    l2RhoProjector ρ Φ *ᵥ v = v :=
  (eq_l2RhoProjector_mulVec_of_mem_span hρ hli hv fun u _ ↦ by
    rw [sub_self, l2RhoInner_zero_right]).symm

/-- Span invariance of `l2RhoProjector`: equal column spans yield identical projectors. -/
theorem l2RhoProjector_eq_of_span_eq {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {d₁ d₂ : ℕ}
    {Φ₁ : Matrix (S × A) (Fin d₁) ℝ} {Φ₂ : Matrix (S × A) (Fin d₂) ℝ}
    (hli₁ : LinearIndependent ℝ (fun j : Fin d₁ ↦ fun sa : S × A ↦ Φ₁ sa j))
    (hli₂ : LinearIndependent ℝ (fun j : Fin d₂ ↦ fun sa : S × A ↦ Φ₂ sa j))
    (hspan : Submodule.span ℝ (Set.range fun j : Fin d₁ ↦ fun sa : S × A ↦ Φ₁ sa j) =
      Submodule.span ℝ (Set.range fun j : Fin d₂ ↦ fun sa : S × A ↦ Φ₂ sa j)) :
    l2RhoProjector ρ Φ₁ = l2RhoProjector ρ Φ₂ := by
  ext i j
  have hcol : l2RhoProjector ρ Φ₂ *ᵥ (Pi.single j 1) =
      l2RhoProjector ρ Φ₁ *ᵥ (Pi.single j 1) := by
    refine eq_l2RhoProjector_mulVec_of_mem_span hρ hli₁ ?_ fun u hu ↦ ?_
    · rw [hspan]; exact l2RhoProjector_mulVec_mem_span ρ Φ₂ _
    · rw [hspan] at hu; exact l2RhoInner_sub_l2RhoProjector_eq_zero hρ hli₂ _ hu
  have hi := congrFun hcol i
  simpa [Matrix.mulVec_single_one] using hi.symm

/-- Span invariance of `rsfQHat` for `0 ≤ γ < 1`. -/
theorem rsfQHat_eq_of_span_eq {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {d₁ d₂ : ℕ}
    {Φ₁ : Matrix (S × A) (Fin d₁) ℝ} {Φ₂ : Matrix (S × A) (Fin d₂) ℝ}
    (hli₁ : LinearIndependent ℝ (fun j : Fin d₁ ↦ fun sa : S × A ↦ Φ₁ sa j))
    (hli₂ : LinearIndependent ℝ (fun j : Fin d₂ ↦ fun sa : S × A ↦ Φ₂ sa j))
    (hspan : Submodule.span ℝ (Set.range fun j : Fin d₁ ↦ fun sa : S × A ↦ Φ₁ sa j) =
      Submodule.span ℝ (Set.range fun j : Fin d₂ ↦ fun sa : S × A ↦ Φ₂ sa j))
    (r : S → A → ℝ) :
    rsfQHat P ρ γ π₀ Φ₁ r = rsfQHat P ρ γ π₀ Φ₂ r := by
  rw [rsfQHat_eq_qValue_proj hP ρ hγ₀ hγ₁ hπ₀ Φ₁ r,
    rsfQHat_eq_qValue_proj hP ρ hγ₀ hγ₁ hπ₀ Φ₂ r,
    l2RhoProjector_eq_of_span_eq hρ hli₁ hli₂ hspan]

/-- Span invariance of `rsfPolicy` for `0 ≤ γ < 1`. -/
theorem rsfPolicy_eq_of_span_eq {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (T : ℝ) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {d₁ d₂ : ℕ}
    {Φ₁ : Matrix (S × A) (Fin d₁) ℝ} {Φ₂ : Matrix (S × A) (Fin d₂) ℝ}
    (hli₁ : LinearIndependent ℝ (fun j : Fin d₁ ↦ fun sa : S × A ↦ Φ₁ sa j))
    (hli₂ : LinearIndependent ℝ (fun j : Fin d₂ ↦ fun sa : S × A ↦ Φ₂ sa j))
    (hspan : Submodule.span ℝ (Set.range fun j : Fin d₁ ↦ fun sa : S × A ↦ Φ₁ sa j) =
      Submodule.span ℝ (Set.range fun j : Fin d₂ ↦ fun sa : S × A ↦ Φ₂ sa j))
    (r : S → A → ℝ) :
    rsfPolicy P ρ γ T π₀ Φ₁ r = rsfPolicy P ρ γ T π₀ Φ₂ r := by
  rw [rsfPolicy_def, rsfPolicy_def, rsfQHat_eq_of_span_eq hP hρ hγ₀ hγ₁ hπ₀ hli₁ hli₂ hspan r]

/-- Existence of an `L²(ρ)`-orthonormal change of basis `Φ_orth = Φ * B` preserving
`l2RhoProjector`, `rsfQHat`, and `rsfPolicy`. -/
theorem exists_isL2RhoOrthonormal_basis {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) :
    ∃ (Φ_orth : Matrix (S × A) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
      IsUnit B ∧ Φ_orth = Φ * B ∧ IsL2RhoOrthonormal ρ Φ_orth ∧
        l2RhoProjector ρ Φ_orth = l2RhoProjector ρ Φ := by
  have hG : (featureGram ρ Φ).PosDef := featureGram_posDef hρ hli
  let hGherm : (featureGram ρ Φ).IsHermitian := hG.isHermitian
  let U : Matrix (Fin d) (Fin d) ℝ := (hGherm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let lam : Fin d → ℝ := hGherm.eigenvalues
  have hlam : ∀ i : Fin d, 0 < lam i := fun i ↦ hG.eigenvalues_pos i
  let DinvSqrt : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (lam i))⁻¹
  let Dsqrt : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (lam i)
  let B : Matrix (Fin d) (Fin d) ℝ := U * DinvSqrt * Uᵀ
  have hstar_U : star U = Uᵀ := by ext i j; simp
  have hUTU : Uᵀ * U = 1 := by
    simpa [U, hstar_U] using Matrix.UnitaryGroup.star_mul_self hGherm.eigenvectorUnitary
  have hUUT : U * Uᵀ = 1 := by
    have hmul : (hGherm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
        star (hGherm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hGherm.eigenvectorUnitary.prop
    simpa [U, hstar_U] using hmul
  have hunit_U : IsUnit U := ⟨⟨U, Uᵀ, hUUT, hUTU⟩, rfl⟩
  have hunit_UT : IsUnit Uᵀ := ⟨⟨Uᵀ, U, hUTU, hUUT⟩, rfl⟩
  have hDinv_mul_D : DinvSqrt * Dsqrt = 1 := by
    ext i j
    simp only [DinvSqrt, Dsqrt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs with hij
    · exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam i)).ne'
    · rfl
  have hD_mul_Dinv : Dsqrt * DinvSqrt = 1 := by
    ext i j
    simp only [DinvSqrt, Dsqrt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs with hij
    · exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam i)).ne'
    · rfl
  have hunit_Dinv : IsUnit DinvSqrt := ⟨⟨DinvSqrt, Dsqrt, hDinv_mul_D, hD_mul_Dinv⟩, rfl⟩
  have hB : IsUnit B := (hunit_U.mul hunit_Dinv).mul hunit_UT
  have hBT : Bᵀ = B := by
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, DinvSqrt,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hspec : featureGram ρ Φ = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hGherm.spectral_theorem
    simpa [U, lam, hstar_U, Unitary.conjStarAlgAut_apply] using hs
  have hD_prod : DinvSqrt * Matrix.diagonal lam * DinvSqrt = 1 := by
    ext i j
    simp only [DinvSqrt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · have hs : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
        Real.mul_self_sqrt (hlam i).le
      have hne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr (hlam i)).ne'
      calc (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹
          = (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i) * Real.sqrt (lam i)) *
              (Real.sqrt (lam i))⁻¹ := by rw [hs]
        _ = 1 := by field_simp [hne]
    · rfl
  have horth : IsL2RhoOrthonormal ρ (Φ * B) := by
    rw [isL2RhoOrthonormal_iff]
    calc featureGram ρ (Φ * B) = Bᵀ * featureGram ρ Φ * B := by
          simp only [featureGram_def, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (U * DinvSqrt * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) * (U * DinvSqrt * Uᵀ) := by
          rw [hBT, hspec]
      _ = U * DinvSqrt * (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) * DinvSqrt * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (DinvSqrt * Matrix.diagonal lam * DinvSqrt) * Uᵀ := by
          rw [hUTU, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hD_prod, Matrix.mul_one]
      _ = 1 := hUUT
  exact ⟨Φ * B, B, hB, rfl, horth, l2RhoProjector_mul hρ hli hB⟩

/-- Specialization of `exists_isL2RhoOrthonormal_basis` giving an `L²(ρ)`-orthonormalized basis
with the same `rsfPolicy`. -/
theorem exists_isL2RhoOrthonormal_rsfPolicy_eq {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (T : ℝ) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) (r : S → A → ℝ) :
    ∃ (Φ_orth : Matrix (S × A) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
      IsUnit B ∧ Φ_orth = Φ * B ∧ IsL2RhoOrthonormal ρ Φ_orth ∧
        rsfPolicy P ρ γ T π₀ Φ_orth r = rsfPolicy P ρ γ T π₀ Φ r := by
  obtain ⟨Φ_orth, B, hB, rfl, horth, _⟩ := exists_isL2RhoOrthonormal_basis hρ hli
  exact ⟨Φ * B, B, hB, rfl, horth, rsfPolicy_mul hP hρ hγ₀ hγ₁ T hπ₀ hli hB r⟩

/-- If `r` lies in the column span of `Φ`, `rsfRewardProj ρ Φ r` equals `r`. -/
theorem rsfRewardProj_eq_of_mem_span {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j))
    {r : S → A → ℝ}
    (hr : Function.uncurry r ∈
      Submodule.span ℝ (Set.range fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) :
    rsfRewardProj ρ Φ r = Function.uncurry r := by
  rw [rsfRewardProj_eq_l2RhoProjector_mulVec]
  exact l2RhoProjector_mulVec_eq_self_of_mem_span hρ hli hr

/-- If `r` lies in the column span of `Φ`, `rsfQHat` equals the exact `Q`-function `Q^{π₀}_r`. -/
theorem rsfQHat_eq_qValue_of_mem_span {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀) {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j))
    {r : S → A → ℝ}
    (hr : Function.uncurry r ∈
      Submodule.span ℝ (Set.range fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) :
    rsfQHat P ρ γ π₀ Φ r = qValue P r γ π₀ := by
  rw [rsfQHat_eq_qValue_proj hP ρ hγ₀ hγ₁ hπ₀ Φ r,
    l2RhoProjector_mulVec_eq_self_of_mem_span hρ hli hr, Function.curry_uncurry]

/-- If `r` lies in the column span of `Φ`, `rsfPolicy` equals `Bolt_{π₀, T}(Q^{π₀}_r)`. -/
theorem rsfPolicy_eq_boltzmann_qValue_of_mem_span {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (T : ℝ) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j))
    {r : S → A → ℝ}
    (hr : Function.uncurry r ∈
      Submodule.span ℝ (Set.range fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) :
    rsfPolicy P ρ γ T π₀ Φ r = boltzmannPolicy π₀ T (qValue P r γ π₀) := by
  rw [rsfPolicy_def, rsfQHat_eq_qValue_of_mem_span hP hρ hγ₀ hγ₁ hπ₀ hli hr]

/-- **Span Optimality Proposition (`L619-622`)**: if `r` lies in the linear span of linearly
independent features `Φ`, then `rsfPolicy` is regularized-optimal up to `O(1 / T²)` as
`T → ∞`. -/
theorem regularizedOptGap_rsfPolicy_isBigO_of_mem_span {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {ρ : S × A → ℝ} (hρ : IsProbDist ρ) (hρ_pos : ∀ sa, 0 < ρ sa)
    (hstat : IsStationaryMeasure (stateActionTransition P π₀) ρ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j))
    {r : S → A → ℝ}
    (hr : Function.uncurry r ∈
      Submodule.span ℝ (Set.range fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) :
    (fun T : ℝ ↦
      sSup {G : ℝ | ∃ π, IsStochasticMatrix π ∧ G = regularizedReturn P ρ π₀ γ T r π} -
        regularizedReturn P ρ π₀ γ T r (rsfPolicy P ρ γ T π₀ Φ r))
      =O[atTop] (fun T : ℝ ↦ 1 / T ^ 2) := by
  have hpol : ∀ T : ℝ, rsfPolicy P ρ γ T π₀ Φ r = boltzmannPolicy π₀ T (qValue P r γ π₀) :=
    fun T ↦ rsfPolicy_eq_boltzmann_qValue_of_mem_span hP hρ_pos hγ₀ hγ₁ T hπ₀ hli hr
  simpa only [hpol] using
    regularizedOptGap_boltzmannPolicy_qValue_isBigO hP hπ₀ hρ hρ_pos hstat hγ₀ hγ₁ r

end BasisInvarianceAndSpanOptimality

section BellmanGapUninformativeness

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Bellman gap `q - r - γ • (P_π *ᵥ q)` of a candidate `Q`-function `q` under policy `π`. -/
def bellmanGap (P : S → A → S → ℝ) (γ : ℝ) (π : Matrix S A ℝ) (q : S × A → ℝ)
    (r : S → A → ℝ) : S × A → ℝ :=
  q - Function.uncurry r - γ • (stateActionTransition P π *ᵥ q)

/-- Definitional formula for `bellmanGap`. -/
lemma bellmanGap_def (P : S → A → S → ℝ) (γ : ℝ) (π : Matrix S A ℝ) (q : S × A → ℝ)
    (r : S → A → ℝ) :
    bellmanGap P γ π q r = q - Function.uncurry r - γ • (stateActionTransition P π *ᵥ q) := (rfl)

/-- Pointwise evaluation of `bellmanGap`. -/
@[simp, grind =]
lemma bellmanGap_apply (P : S → A → S → ℝ) (γ : ℝ) (π : Matrix S A ℝ) (q : S × A → ℝ)
    (r : S → A → ℝ) (sa : S × A) :
    bellmanGap P γ π q r sa =
      q sa - r sa.1 sa.2 - γ * (stateActionTransition P π *ᵥ q) sa := (rfl)

/-- Laplacian form `bellmanGap P γ π q r = Δ *ᵥ q - r`. -/
theorem bellmanGap_eq_laplacian_mulVec_sub [DecidableEq S] [DecidableEq A]
    (P : S → A → S → ℝ) (γ : ℝ) (π : Matrix S A ℝ) (q : S × A → ℝ) (r : S → A → ℝ) :
    bellmanGap P γ π q r = laplacian P γ π *ᵥ q - Function.uncurry r := by
  rw [bellmanGap_def, laplacian_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  exact sub_right_comm q (Function.uncurry r) _

section BellmanGapProps

variable [DecidableEq S] [DecidableEq A]

/-- RSF Bellman gap equals the negative orthogonal projection residual `(Π - I) r`. -/
theorem bellmanGap_rsfQHat_eq {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ρ : S × A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) :
    bellmanGap P γ π₀ (rsfQHat P ρ γ π₀ Φ r) r =
      (l2RhoProjector ρ Φ - 1) *ᵥ Function.uncurry r := by
  rw [bellmanGap_eq_laplacian_mulVec_sub, rsfQHat_eq_qValue_proj hP ρ hγ₀ hγ₁ hπ₀ Φ r,
    qValue_bellman_eq hP _ hγ₀ hγ₁ hπ₀, Function.uncurry_curry, Matrix.sub_mulVec,
    Matrix.one_mulVec]

/-- Squared `L²(ρ)` Bellman gap norm of `rsfQHat` equals `‖(I - Π) r‖²_{L²(ρ)}`. -/
theorem l2RhoNormSq_bellmanGap_rsfQHat_eq {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ρ : S × A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π₀ : Matrix S A ℝ}
    (hπ₀ : IsStochasticMatrix π₀) {d : ℕ} (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) :
    l2RhoNormSq ρ (bellmanGap P γ π₀ (rsfQHat P ρ γ π₀ Φ r) r) =
      l2RhoNormSq ρ ((1 - l2RhoProjector ρ Φ) *ᵥ Function.uncurry r) := by
  rw [bellmanGap_rsfQHat_eq hP ρ hγ₀ hγ₁ hπ₀ Φ r]
  have hneg : (l2RhoProjector ρ Φ - 1) *ᵥ Function.uncurry r =
      -((1 - l2RhoProjector ρ Φ) *ᵥ Function.uncurry r) := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, neg_sub]
  rw [hneg, l2RhoNormSq_def, l2RhoNormSq_def]
  simp only [Pi.neg_apply, neg_sq]

private lemma l2RhoNormSq_one_sub_l2RhoProjector_eq_sum {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa)
    {d : ℕ} {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j))
    (v : S × A → ℝ) :
    l2RhoNormSq ρ ((1 - l2RhoProjector ρ Φ) *ᵥ v) =
      ∑ i : S × A, ∑ j : S × A, (diagRho ρ * (1 - l2RhoProjector ρ Φ)) i j * (v i * v j) := by
  have hadj : (1 - l2RhoProjector ρ Φ)ᵀ * diagRho ρ =
      diagRho ρ * (1 - l2RhoProjector ρ Φ) := by
    have hp : (l2RhoProjector ρ Φ)ᵀ * diagRho ρ = diagRho ρ * l2RhoProjector ρ Φ := by
      calc (l2RhoProjector ρ Φ)ᵀ * diagRho ρ
          = diagRho ρ * (diagRhoInv ρ * (l2RhoProjector ρ Φ)ᵀ * diagRho ρ) := by
              simp only [← Matrix.mul_assoc, diagRho_mul_diagRhoInv fun sa ↦ (hρ sa).ne',
                Matrix.one_mul]
        _ = diagRho ρ * l2RhoProjector ρ Φ := by
              rw [← l2RhoAdjoint_def, l2RhoAdjoint_l2RhoProjector hρ]
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hp]
  have hidem : (1 - l2RhoProjector ρ Φ) * (1 - l2RhoProjector ρ Φ) = 1 - l2RhoProjector ρ Φ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      l2RhoProjector_mul_self hρ hli, sub_self, sub_zero]
  have hmat : (1 - l2RhoProjector ρ Φ)ᵀ * diagRho ρ * (1 - l2RhoProjector ρ Φ) =
      diagRho ρ * (1 - l2RhoProjector ρ Φ) := by
    rw [hadj, Matrix.mul_assoc, hidem]
  rw [← l2RhoInner_self_eq_l2RhoNormSq]
  have hquad : ((1 - l2RhoProjector ρ Φ) *ᵥ v) ⬝ᵥ
        (diagRho ρ *ᵥ ((1 - l2RhoProjector ρ Φ) *ᵥ v)) =
      v ⬝ᵥ (((1 - l2RhoProjector ρ Φ)ᵀ * diagRho ρ * (1 - l2RhoProjector ρ Φ)) *ᵥ v) := by
    symm
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  calc l2RhoInner ρ ((1 - l2RhoProjector ρ Φ) *ᵥ v) ((1 - l2RhoProjector ρ Φ) *ᵥ v)
      = ((1 - l2RhoProjector ρ Φ) *ᵥ v) ⬝ᵥ
          (diagRho ρ *ᵥ ((1 - l2RhoProjector ρ Φ) *ᵥ v)) :=
          l2RhoInner_eq_dotProduct_diagRho_mulVec ρ _ _
    _ = v ⬝ᵥ (((1 - l2RhoProjector ρ Φ)ᵀ * diagRho ρ * (1 - l2RhoProjector ρ Φ)) *ᵥ v) := hquad
    _ = v ⬝ᵥ ((diagRho ρ * (1 - l2RhoProjector ρ Φ)) *ᵥ v) := by rw [hmat]
    _ = ∑ i : S × A, ∑ j : S × A, (diagRho ρ * (1 - l2RhoProjector ρ Φ)) i j * (v i * v j) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integral_l2RhoNormSq_one_sub_l2RhoProjector {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j))
    (eval : Ω → S × A → ℝ)
    (hint : ∀ i j : S × A, Integrable (fun ω ↦ eval ω i * eval ω j) μ)
    (hmom : ∀ i j : S × A, ∫ ω, eval ω i * eval ω j ∂μ = diagRhoInv ρ i j) :
    ∫ ω, l2RhoNormSq ρ ((1 - l2RhoProjector ρ Φ) *ᵥ eval ω) ∂μ =
      (Fintype.card (S × A) : ℝ) - (d : ℝ) := by
  let M : Matrix (S × A) (S × A) ℝ := diagRho ρ * (1 - l2RhoProjector ρ Φ)
  have hcongr : (fun ω : Ω ↦ l2RhoNormSq ρ ((1 - l2RhoProjector ρ Φ) *ᵥ eval ω)) =
      fun ω ↦ ∑ i : S × A, ∑ j : S × A, M i j * (eval ω i * eval ω j) := by
    ext ω
    exact l2RhoNormSq_one_sub_l2RhoProjector_eq_sum hρ hli (eval ω)
  have hint_inner : ∀ i : S × A,
      Integrable (fun ω ↦ ∑ j : S × A, M i j * (eval ω i * eval ω j)) μ := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (M i j)
  rw [hcongr, integral_finsetSum Finset.univ fun i _ ↦ hint_inner i]
  have hsum_eval : ∑ i : S × A, ∫ ω, ∑ j : S × A, M i j * (eval ω i * eval ω j) ∂μ =
      ∑ i : S × A, ∑ j : S × A, M i j * diagRhoInv ρ j i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (M i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, hmom i j, show diagRhoInv ρ i j = diagRhoInv ρ j i by
      by_cases hij : i = j
      · subst hij; rfl
      · simp [diagRhoInv_apply, hij, Ne.symm hij]]
  rw [hsum_eval]
  have htr : (∑ i : S × A, ∑ j : S × A, M i j * diagRhoInv ρ j i) =
      (M * diagRhoInv ρ).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [htr]
  calc (M * diagRhoInv ρ).trace
      = (diagRhoInv ρ * M).trace := Matrix.trace_mul_comm M (diagRhoInv ρ)
    _ = ((diagRhoInv ρ * diagRho ρ) * (1 - l2RhoProjector ρ Φ)).trace := by
          simp only [M, Matrix.mul_assoc]
    _ = (1 - l2RhoProjector ρ Φ).trace := by
          rw [diagRhoInv_mul_diagRho fun sa ↦ (hρ sa).ne', Matrix.one_mul]
    _ = (Fintype.card (S × A) : ℝ) - (d : ℝ) := trace_one_sub_l2RhoProjector hρ hli

/-- **Proposition (`prop:gap`, Gaussian reward model)**: for linearly independent features `Φ`,
the expected squared `L²(ρ)` Bellman gap of `rsfQHat` under `gaussianRewardMeasure ρ` equals
`#S * #A - d`, independent of the choice of features. -/
theorem gaussianReward_expected_bellmanGap_rsfQHat {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) :
    ∫ r, l2RhoNormSq ρ
        (bellmanGap P γ π₀ (rsfQHat P ρ γ π₀ Φ (Function.curry (r : S × A → ℝ)))
          (Function.curry (r : S × A → ℝ))) ∂(gaussianRewardMeasure ρ) =
      (Fintype.card (S × A) : ℝ) - (d : ℝ) := by
  have hfun : (fun r : EuclideanSpace ℝ (S × A) ↦ l2RhoNormSq ρ
      (bellmanGap P γ π₀ (rsfQHat P ρ γ π₀ Φ (Function.curry (r : S × A → ℝ)))
        (Function.curry (r : S × A → ℝ)))) =
      fun r : EuclideanSpace ℝ (S × A) ↦
        l2RhoNormSq ρ ((1 - l2RhoProjector ρ Φ) *ᵥ (r : S × A → ℝ)) := by
    ext r
    rw [l2RhoNormSq_bellmanGap_rsfQHat_eq hP ρ hγ₀ hγ₁ hπ₀ Φ, Function.uncurry_curry]
  rw [hfun]
  exact integral_l2RhoNormSq_one_sub_l2RhoProjector hρ hli
    (fun r : EuclideanSpace ℝ (S × A) ↦ (r : S × A → ℝ))
    (fun i j ↦ integrable_mul_eval_gaussianRewardMeasure ρ i j)
    (fun i j ↦ gaussianReward_secondMoment_apply hρ i j)

/-- **Proposition (`prop:gap`, goal-reaching reward model)**: for linearly independent features `Φ`,
the expected squared `L²(ρ)` Bellman gap of `rsfQHat` under `goalRewardMeasure ρ` equals
`#S * #A - d`, independent of the choice of features. -/
theorem goalReward_expected_bellmanGap_rsfQHat {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π₀ : Matrix S A ℝ} (hπ₀ : IsStochasticMatrix π₀)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {d : ℕ}
    {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) :
    ∫ r, l2RhoNormSq ρ
        (bellmanGap P γ π₀ (rsfQHat P ρ γ π₀ Φ (Function.curry r)) (Function.curry r))
        ∂(goalRewardMeasure ρ) =
      (Fintype.card (S × A) : ℝ) - (d : ℝ) := by
  have hfun : (fun r : S × A → ℝ ↦ l2RhoNormSq ρ
      (bellmanGap P γ π₀ (rsfQHat P ρ γ π₀ Φ (Function.curry r)) (Function.curry r))) =
      fun r ↦ l2RhoNormSq ρ ((1 - l2RhoProjector ρ Φ) *ᵥ r) := by
    ext r
    rw [l2RhoNormSq_bellmanGap_rsfQHat_eq hP ρ hγ₀ hγ₁ hπ₀ Φ, Function.uncurry_curry]
  rw [hfun]
  exact integral_l2RhoNormSq_one_sub_l2RhoProjector hρ hli
    (fun r : S × A → ℝ ↦ r)
    (fun _ _ ↦ integrable_goalRewardMeasure ρ _)
    (fun i j ↦ goalReward_secondMoment_apply hρ i j)

/-- Universal successor features (USF) estimated `Q`-function using a policy family `πz`
indexed by task weight `z = rsfWeight ρ Φ r`. -/
noncomputable def usfQHat (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ : ℝ) {d : ℕ}
    (πz : (Fin d → ℝ) → Matrix S A ℝ) (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) :
    S × A → ℝ :=
  successorFeatureMap P γ (πz (rsfWeight ρ Φ r)) Φ *ᵥ rsfWeight ρ Φ r

/-- Definitional formula for `usfQHat`. -/
lemma usfQHat_def (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ : ℝ) {d : ℕ}
    (πz : (Fin d → ℝ) → Matrix S A ℝ) (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) :
    usfQHat P ρ γ πz Φ r =
      successorFeatureMap P γ (πz (rsfWeight ρ Φ r)) Φ *ᵥ rsfWeight ρ Φ r := (rfl)

/-- Pointwise evaluation of `usfQHat`. -/
@[simp, grind =]
lemma usfQHat_apply (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ : ℝ) {d : ℕ}
    (πz : (Fin d → ℝ) → Matrix S A ℝ) (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ)
    (sa : S × A) :
    usfQHat P ρ γ πz Φ r sa =
      (successorFeatureMap P γ (πz (rsfWeight ρ Φ r)) Φ *ᵥ rsfWeight ρ Φ r) sa := (rfl)

/-- `usfQHat` equals `rsfQHat` evaluated at the task-specific policy `πz (rsfWeight ρ Φ r)`. -/
lemma usfQHat_eq_rsfQHat (P : S → A → S → ℝ) (ρ : S × A → ℝ) (γ : ℝ) {d : ℕ}
    (πz : (Fin d → ℝ) → Matrix S A ℝ) (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) :
    usfQHat P ρ γ πz Φ r = rsfQHat P ρ γ (πz (rsfWeight ρ Φ r)) Φ r := (rfl)

/-- USF Bellman gap wrt `πz (rsfWeight ρ Φ r)` equals `(Π - I) r`, independent of `πz`. -/
theorem bellmanGap_usfQHat_eq {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ρ : S × A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {d : ℕ}
    {πz : (Fin d → ℝ) → Matrix S A ℝ} (hπz : ∀ z, IsStochasticMatrix (πz z))
    (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) :
    bellmanGap P γ (πz (rsfWeight ρ Φ r)) (usfQHat P ρ γ πz Φ r) r =
      (l2RhoProjector ρ Φ - 1) *ᵥ Function.uncurry r := by
  rw [usfQHat_eq_rsfQHat]
  exact bellmanGap_rsfQHat_eq hP ρ hγ₀ hγ₁ (hπz (rsfWeight ρ Φ r)) Φ r

/-- Squared `L²(ρ)` USF Bellman gap norm equals `‖(I - Π) r‖²_{L²(ρ)}`. -/
theorem l2RhoNormSq_bellmanGap_usfQHat_eq {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ρ : S × A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {d : ℕ}
    {πz : (Fin d → ℝ) → Matrix S A ℝ} (hπz : ∀ z, IsStochasticMatrix (πz z))
    (Φ : Matrix (S × A) (Fin d) ℝ) (r : S → A → ℝ) :
    l2RhoNormSq ρ (bellmanGap P γ (πz (rsfWeight ρ Φ r)) (usfQHat P ρ γ πz Φ r) r) =
      l2RhoNormSq ρ ((1 - l2RhoProjector ρ Φ) *ᵥ Function.uncurry r) := by
  rw [usfQHat_eq_rsfQHat]
  exact l2RhoNormSq_bellmanGap_rsfQHat_eq hP ρ hγ₀ hγ₁ (hπz (rsfWeight ρ Φ r)) Φ r

/-- **USF Bellman gap uninformativeness (Gaussian model)**: expected squared `L²(ρ)` Bellman
gap of `usfQHat` under `gaussianRewardMeasure ρ` equals `#S * #A - d`. -/
theorem gaussianReward_expected_bellmanGap_usfQHat {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {d : ℕ}
    {πz : (Fin d → ℝ) → Matrix S A ℝ} (hπz : ∀ z, IsStochasticMatrix (πz z))
    {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) :
    ∫ r, l2RhoNormSq ρ
        (bellmanGap P γ (πz (rsfWeight ρ Φ (Function.curry (r : S × A → ℝ))))
          (usfQHat P ρ γ πz Φ (Function.curry (r : S × A → ℝ)))
          (Function.curry (r : S × A → ℝ))) ∂(gaussianRewardMeasure ρ) =
      (Fintype.card (S × A) : ℝ) - (d : ℝ) := by
  have hfun : (fun r : EuclideanSpace ℝ (S × A) ↦ l2RhoNormSq ρ
      (bellmanGap P γ (πz (rsfWeight ρ Φ (Function.curry (r : S × A → ℝ))))
        (usfQHat P ρ γ πz Φ (Function.curry (r : S × A → ℝ)))
        (Function.curry (r : S × A → ℝ)))) =
      fun r : EuclideanSpace ℝ (S × A) ↦
        l2RhoNormSq ρ ((1 - l2RhoProjector ρ Φ) *ᵥ (r : S × A → ℝ)) := by
    ext r
    rw [l2RhoNormSq_bellmanGap_usfQHat_eq hP ρ hγ₀ hγ₁ hπz Φ, Function.uncurry_curry]
  rw [hfun]
  exact integral_l2RhoNormSq_one_sub_l2RhoProjector hρ hli
    (fun r : EuclideanSpace ℝ (S × A) ↦ (r : S × A → ℝ))
    (fun i j ↦ integrable_mul_eval_gaussianRewardMeasure ρ i j)
    (fun i j ↦ gaussianReward_secondMoment_apply hρ i j)

/-- **USF Bellman gap uninformativeness (goal-reaching model)**: expected squared `L²(ρ)` Bellman
gap of `usfQHat` under `goalRewardMeasure ρ` equals `#S * #A - d`. -/
theorem goalReward_expected_bellmanGap_usfQHat {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ρ : S × A → ℝ} (hρ : ∀ sa, 0 < ρ sa) {d : ℕ}
    {πz : (Fin d → ℝ) → Matrix S A ℝ} (hπz : ∀ z, IsStochasticMatrix (πz z))
    {Φ : Matrix (S × A) (Fin d) ℝ}
    (hli : LinearIndependent ℝ (fun j : Fin d ↦ fun sa : S × A ↦ Φ sa j)) :
    ∫ r, l2RhoNormSq ρ
        (bellmanGap P γ (πz (rsfWeight ρ Φ (Function.curry r)))
          (usfQHat P ρ γ πz Φ (Function.curry r)) (Function.curry r))
        ∂(goalRewardMeasure ρ) =
      (Fintype.card (S × A) : ℝ) - (d : ℝ) := by
  have hfun : (fun r : S × A → ℝ ↦ l2RhoNormSq ρ
      (bellmanGap P γ (πz (rsfWeight ρ Φ (Function.curry r)))
        (usfQHat P ρ γ πz Φ (Function.curry r)) (Function.curry r))) =
      fun r ↦ l2RhoNormSq ρ ((1 - l2RhoProjector ρ Φ) *ᵥ r) := by
    ext r
    rw [l2RhoNormSq_bellmanGap_usfQHat_eq hP ρ hγ₀ hγ₁ hπz Φ, Function.uncurry_curry]
  rw [hfun]
  exact integral_l2RhoNormSq_one_sub_l2RhoProjector hρ hli
    (fun r : S × A → ℝ ↦ r)
    (fun _ _ ↦ integrable_goalRewardMeasure ρ _)
    (fun i j ↦ goalReward_secondMoment_apply hρ i j)

end BellmanGapProps

end BellmanGapUninformativeness

end Papers.arxiv_2502_10790
