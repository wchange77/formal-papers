module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Fochesato, Han Wang, Antonis
   Papachristodoulou, Paul Goulart, "Synthesis of safety certificates for discrete-time
   uncertain systems via convex optimization", arXiv:2505.08559,
   https://arxiv.org/abs/2505.08559. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2505_08559.InfiniteHorizon
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import PaperLib.Optimization.SumOfSquares.SOSConvex
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import TauCeti.Analysis.Matrix.PosDef

/-!
# Safety Filters, General SOS Design, and Numerical Examples (`arXiv:2505.08559` §§4.3–5)

Formalizes safety filters (§4.3), general semi-algebraic SOS co-design and Algorithm 1 (§4.4),
and numerical examples (§5) from Fochesato–Wang–Papachristodoulou–Goulart (`arXiv:2505.08559`):

## Main declarations

- `Papers.arxiv_2505_08559.safetyFilterCost`,
  `Papers.arxiv_2505_08559.convexOn_safetyFilterCost`,
  `Papers.arxiv_2505_08559.IsSafetyFilterFeasible`,
  `Papers.arxiv_2505_08559.safetyFilterTraj_safe`,
  `Papers.arxiv_2505_08559.convex_cbfDecreaseSet`,
  `Papers.arxiv_2505_08559.concaveOn_quadCBF`,
  `Papers.arxiv_2505_08559.convex_setOf_isSafetyFilterFeasible`,
  `Papers.arxiv_2505_08559.isClosed_setOf_isSafetyFilterFeasible`,
  `Papers.arxiv_2505_08559.existsUnique_safetyFilter_minimizer`,
  `Papers.arxiv_2505_08559.optimalSafetyFilter`,
  `Papers.arxiv_2505_08559.optimalSafetyFilter_safe`,
  `Papers.arxiv_2505_08559.IsSafetyFilterLMI`,
  `Papers.arxiv_2505_08559.isSafetyFilterFeasible_iff_exists_lmi`,
  `Papers.arxiv_2505_08559.convex_setOf_isSafetyFilterLMI`.
- `Papers.arxiv_2505_08559.isSemialgebraic_sdiff_iUnion`,
  `Papers.arxiv_2505_08559.isSemialgebraic_semiAlgebraicSet`,
  `Papers.arxiv_2505_08559.isSumSq_iff_exists_fin_sum_sq`,
  `Papers.arxiv_2505_08559.isBoundedDegreeSOS_iff_gramMatrix`,
  `Papers.arxiv_2505_08559.isSumSq_iff_gramMatrix_of_totalDegree_le`,
  `Papers.arxiv_2505_08559.quadFormCBFPoly`, `Papers.arxiv_2505_08559.quadCBFPoly`,
  `Papers.arxiv_2505_08559.closedLoopNextStatePoly`,
  `Papers.arxiv_2505_08559.unitBallPoly`,
  `Papers.arxiv_2505_08559.forall_eval_nonneg_of_isSumSq_neg_quadFormCBFPoly_add_mul`,
  `Papers.arxiv_2505_08559.forall_eval_nonneg_of_isSumSq_neg_quadCBFPoly_add_mul`,
  `Papers.arxiv_2505_08559.IsGeneralSOSFeasible`,
  `Papers.arxiv_2505_08559.isRobustInfHorizonSafe_of_isGeneralSOSFeasible`,
  `Papers.arxiv_2505_08559.exists_isGeneralSOSFeasible_finOne`,
  `Papers.arxiv_2505_08559.IsAlg1InitFeasible`,
  `Papers.arxiv_2505_08559.isAlg1InitFeasible_sound`,
  `Papers.arxiv_2505_08559.convex_setOf_isAlg1InitFeasible`,
  `Papers.arxiv_2505_08559.IsAlg1Step1Feasible`,
  `Papers.arxiv_2505_08559.isAlg1Step1Feasible_sound`,
  `Papers.arxiv_2505_08559.convex_setOf_isAlg1Step1Feasible`,
  `Papers.arxiv_2505_08559.posDef_of_isSymm_isBounded_semiAlgebraicSet`,
  `Papers.arxiv_2505_08559.IsAlg1Step2Feasible`,
  `Papers.arxiv_2505_08559.isAlg1Step2Feasible_sound`,
  `Papers.arxiv_2505_08559.convex_setOf_isAlg1Step2Feasible`.
- `Papers.arxiv_2505_08559.pendulumA`, `Papers.arxiv_2505_08559.pendulumSigma_posDef`,
  `Papers.arxiv_2505_08559.mem_polytopicSafeSet_pendulumSafeCoeffs_iff`,
  `Papers.arxiv_2505_08559.doubleIntegratorA`,
  `Papers.arxiv_2505_08559.mem_polytopicSafeSet_doubleIntegratorSafeCoeffs_iff`,
  `Papers.arxiv_2505_08559.doubleIntegrator_feasible_witness`,
  `Papers.arxiv_2505_08559.doubleIntegrator_safetyFilter_feasible`.

## Source correspondence

In `sections_new/extensions.tex` (§§4.3–4.4) and
`sections_new/simulations_new.tex` (§5):
- `\label{eq:cost:filter}`, `\label{program:general}`: `safetyFilterCost`,
  `IsSafetyFilterFeasible`, `existsUnique_safetyFilter_minimizer`, `optimalSafetyFilter`,
  `optimalSafetyFilter_safe`.
- `\label{lemma:convexity}`: `convex_cbfDecreaseSet`, `concaveOn_quadCBF`,
  `convex_setOf_isSafetyFilterFeasible`.
- `\label{program:reformulated}`: `IsSafetyFilterLMI`, `isSafetyFilterFeasible_iff_exists_lmi`,
  `convex_setOf_isSafetyFilterLMI`.
- Example 2:
  `isSemialgebraic_sdiff_iUnion`, `isSumSq_iff_exists_fin_sum_sq`,
  `isBoundedDegreeSOS_iff_gramMatrix`, `isSumSq_iff_gramMatrix_of_totalDegree_le`,
  `IsGeneralSOSFeasible`, `isRobustInfHorizonSafe_of_isGeneralSOSFeasible`.
- Algorithm 1:
  `IsAlg1InitFeasible`, `isAlg1InitFeasible_sound`, `convex_setOf_isAlg1InitFeasible`,
  `IsAlg1Step1Feasible`, `isAlg1Step1Feasible_sound`, `convex_setOf_isAlg1Step1Feasible`,
  `posDef_of_isSymm_isBounded_semiAlgebraicSet`, `IsAlg1Step2Feasible`,
  `isAlg1Step2Feasible_sound`, `convex_setOf_isAlg1Step2Feasible`.
- §5 Examples 1 & 2: `pendulum*`, `doubleIntegrator*`, `doubleIntegrator_feasible_witness`,
  `doubleIntegrator_safetyFilter_feasible`.

## Formalization Notes

1. **Safety filter LMI `\label{program:reformulated}` (`extensions.tex:413-424`)**: writes
   `L + \lambda I` in the top-left block instead of `\lambda I - L`, and writes
   `\kappa = x_t^\top (A^\top \Omega^{-1} A - \beta \Omega^{-1}) x_t + (\beta - 1)` instead of
   `x_t^\top (A^\top \Omega^{-1} A - (1 - \beta) \Omega^{-1}) x_t - \beta` (`IsSafetyFilterLMI`,
   `isSafetyFilterFeasible_iff_exists_lmi`).
2. **Example 2 semialgebraicity (`extensions.tex:444`)**: writes `\bar{\mathcal{Y}} \cup (\dots)`
   for `\bar{\mathcal{Y}} \cap (\dots)` (`isSemialgebraic_sdiff_iUnion`).
3. **Algorithm 1 Step 2 (`extensions.tex:528-542`)**: leaves `\sigma_b` as a
   polynomial decision variable alongside `\Omega'` (making `(26b)` bilinear/nonconvex unless
   `\sigma_b` is held fixed) and writes `\Omega_k = \Omega_{k-1}'^{-1}` on line 542 instead of
   `\Omega_k = \Omega_k'^{-1}` (`posDef_of_isSymm_isBounded_semiAlgebraicSet`,
   `IsAlg1Step2Feasible`, `isAlg1Step2Feasible_sound`, `convex_setOf_isAlg1Step2Feasible`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2505_08559
open Matrix Set
open scoped MatrixOrder InnerProductSpace

private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) (p q : n → ℝ) : p ⬝ᵥ M *ᵥ q = q ⬝ᵥ M *ᵥ p := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

private lemma mulVec_dotProduct_eq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (N : Matrix m m ℝ) (v : n → ℝ) (y : m → ℝ) : (M *ᵥ v) ⬝ᵥ N *ᵥ y = v ⬝ᵥ (Mᵀ * N) *ᵥ y := by
  rw [← Matrix.vecMul_transpose M v, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

private lemma posSemidef_quadForm_convex {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) {u₁ u₂ : n → ℝ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    (p • u₁ + q • u₂) ⬝ᵥ Q *ᵥ (p • u₁ + q • u₂) ≤ p * (u₁ ⬝ᵥ Q *ᵥ u₁) + q * (u₂ ⬝ᵥ Q *ᵥ u₂) := by
  have hsym := dotProduct_mulVec_symm hQ.isHermitian.isSymm u₁ u₂
  have hnn : 0 ≤ (u₁ - u₂) ⬝ᵥ Q *ᵥ (u₁ - u₂) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (u₁ - u₂)
  have hdiff : (u₁ - u₂) ⬝ᵥ Q *ᵥ (u₁ - u₂) =
      u₁ ⬝ᵥ Q *ᵥ u₁ - 2 * (u₁ ⬝ᵥ Q *ᵥ u₂) + u₂ ⬝ᵥ Q *ᵥ u₂ := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsym]; ring
  have hexp : (p • u₁ + q • u₂) ⬝ᵥ Q *ᵥ (p • u₁ + q • u₂) = p ^ 2 * (u₁ ⬝ᵥ Q *ᵥ u₁) +
      2 * p * q * (u₁ ⬝ᵥ Q *ᵥ u₂) + q ^ 2 * (u₂ ⬝ᵥ Q *ᵥ u₂) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]; ring
  have hprod : 0 ≤ p * q * (u₁ ⬝ᵥ Q *ᵥ u₁ - 2 * (u₁ ⬝ᵥ Q *ᵥ u₂) + u₂ ⬝ᵥ Q *ᵥ u₂) :=
    hdiff ▸ mul_nonneg (mul_nonneg hp hq) hnn
  rw [hexp]; obtain rfl : p = 1 - q := by linarith
  nlinarith

/-! ### 1. Safety Filters -/
section SafetyFilter

section Cost
variable {ιu : Type*} [Fintype ιu]
/-- Quadratic minimal-intervention cost `(1 / 2) * ‖u - u_nom‖ ^ 2` for safety filtering. -/
def safetyFilterCost (u u_nom : EuclideanSpace ℝ ιu) : ℝ := (1 / 2 : ℝ) * ‖u - u_nom‖ ^ 2
/-- Definitional expansion of `safetyFilterCost`. -/
lemma safetyFilterCost_def (u u_nom : EuclideanSpace ℝ ιu) :
    safetyFilterCost u u_nom = (1 / 2 : ℝ) * ‖u - u_nom‖ ^ 2 := rfl
/-- `safetyFilterCost` is always nonnegative. -/
lemma safetyFilterCost_nonneg (u u_nom : EuclideanSpace ℝ ιu) : 0 ≤ safetyFilterCost u u_nom := by
  rw [safetyFilterCost_def]; positivity
/-- `safetyFilterCost u u_nom` vanishes if and only if `u = u_nom`. -/
@[simp] lemma safetyFilterCost_eq_zero_iff {u u_nom : EuclideanSpace ℝ ιu} :
    safetyFilterCost u u_nom = 0 ↔ u = u_nom := by
  rw [safetyFilterCost_def, mul_eq_zero]; simp [sub_eq_zero]
/-- `safetyFilterCost · u_nom` is globally convex on `EuclideanSpace ℝ ιu`. -/
theorem convexOn_safetyFilterCost (u_nom : EuclideanSpace ℝ ιu) :
    ConvexOn ℝ Set.univ (fun u ↦ safetyFilterCost u u_nom) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  simp only [safetyFilterCost_def, smul_eq_mul]
  have hlin : a • u₁ + b • u₂ - u_nom = a • (u₁ - u_nom) + b • (u₂ - u_nom) := by
    calc a • u₁ + b • u₂ - u_nom = a • u₁ + b • u₂ - (a + b) • u_nom := by rw [hab, one_smul]
      _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel
  have h1 : ‖a • (u₁ - u_nom) + b • (u₂ - u_nom)‖ ^ 2 = a ^ 2 * ‖u₁ - u_nom‖ ^ 2 +
      2 * a * b * ⟪u₁ - u_nom, u₂ - u_nom⟫_ℝ + b ^ 2 * ‖u₂ - u_nom‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      real_inner_smul_left, real_inner_smul_right]; ring
  have h2 : ‖u₁ - u₂‖ ^ 2 =
      ‖u₁ - u_nom‖ ^ 2 - 2 * ⟪u₁ - u_nom, u₂ - u_nom⟫_ℝ + ‖u₂ - u_nom‖ ^ 2 := by
    rw [show u₁ - u₂ = (u₁ - u_nom) - (u₂ - u_nom) by abel, norm_sub_sq_real]
  have hnn : 0 ≤ (1 / 2 : ℝ) * (a * b * ‖u₁ - u₂‖ ^ 2) := by positivity
  rw [hlin, h1]; rw [h2] at hnn; obtain rfl : a = 1 - b := by linarith
  linarith
end Cost

section FilterFeasibility
variable {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
  [Fintype ιw] [DecidableEq ιw]
/-- Robust quadratic CBF decrease feasibility predicate over unit Euclidean ball disturbances. -/
def IsSafetyFilterFeasible (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (Ω : Matrix ιx ιx ℝ) (β : ℝ) (x : EuclideanSpace ℝ ιx) (u : EuclideanSpace ℝ ιu) : Prop :=
  ∀ w ∈ unitBallSupport ιw, (1 - β) * quadCBF Ω x ≤
    quadCBF Ω (A.toEuclideanLin x + B.toEuclideanLin u + D.toEuclideanLin w)
/-- Characterization of `IsSafetyFilterFeasible`. -/
@[simp, grind =] lemma isSafetyFilterFeasible_iff {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {D : Matrix ιx ιw ℝ} {Ω : Matrix ιx ιx ℝ} {β : ℝ} {x : EuclideanSpace ℝ ιx}
    {u : EuclideanSpace ℝ ιu} : IsSafetyFilterFeasible A B D Ω β x u ↔ ∀ w ∈ unitBallSupport ιw,
      (1 - β) * quadCBF Ω x ≤
        quadCBF Ω (A.toEuclideanLin x + B.toEuclideanLin u + D.toEuclideanLin w) := Iff.rfl
/-- Any feasible safety filter `κ_f` keeps closed-loop trajectories in `𝒮` over infinite time. -/
theorem safetyFilterTraj_safe {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {Ω : Matrix ιx ιx ℝ} {β : ℝ} (hβ : β ≤ 1) {𝒮 : Set (EuclideanSpace ℝ ιx)}
    (hsub : Matrix.quadraticEllipsoid 0 Ω ⊆ 𝒮) (u_nom : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu)
    (κ_f : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu → EuclideanSpace ℝ ιu)
    (hfilt : ∀ x ∈ Matrix.quadraticEllipsoid 0 Ω,
      IsSafetyFilterFeasible A B D Ω β x (κ_f x (u_nom x))) :
    IsRobustInfHorizonSafe A B D (fun x ↦ κ_f x (u_nom x))
      (Matrix.quadraticEllipsoid 0 Ω) 𝒮 (unitBallSupport ιw) := by
  refine isRobustInfHorizonSafe_of_isRobustPositiveInvariantSet A B D _ ⟨hsub, fun x hx w hw ↦ ?_⟩
    Subset.rfl
  have hdec := hfilt x hx w hw
  rw [← setOf_nonneg_quadCBF_eq_quadraticEllipsoid Ω, Set.mem_ofPred_eq] at hx ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr hβ) hx]
/-- For fixed `x`, `w`, and `β`, `b(Ax + Bu + Dw) ≥ (1 - β) b(x)` is convex in `u` if `b` is
globally concave. -/
theorem convex_cbfDecreaseSet (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    {b : EuclideanSpace ℝ ιx → ℝ} (hb : ConcaveOn ℝ Set.univ b) (β : ℝ)
    (x : EuclideanSpace ℝ ιx) (w : EuclideanSpace ℝ ιw) : Convex ℝ {u : EuclideanSpace ℝ ιu |
      (1 - β) * b x ≤ b (A.toEuclideanLin x + B.toEuclideanLin u + D.toEuclideanLin w)} := by
  intro u₁ hu₁ u₂ hu₂ p q hp hq hpq; change (1 - β) * b x ≤ _ at hu₁ hu₂ ⊢
  have hlin : A.toEuclideanLin x + B.toEuclideanLin (p • u₁ + q • u₂) + D.toEuclideanLin w =
      p • (A.toEuclideanLin x + B.toEuclideanLin u₁ + D.toEuclideanLin w) +
        q • (A.toEuclideanLin x + B.toEuclideanLin u₂ + D.toEuclideanLin w) := by
    rw [map_add, map_smul, map_smul]; ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [congrArg (· * (A.toEuclideanLin x i + D.toEuclideanLin w i)) hpq]
  have hconc := hb.2 (mem_univ (A.toEuclideanLin x + B.toEuclideanLin u₁ + D.toEuclideanLin w))
    (mem_univ (A.toEuclideanLin x + B.toEuclideanLin u₂ + D.toEuclideanLin w)) hp hq hpq
  simp only [smul_eq_mul] at hconc
  have hid : p * ((1 - β) * b x) + q * ((1 - β) * b x) = (1 - β) * b x := by
    rw [← add_mul, hpq, one_mul]
  rw [hlin]; linarith [mul_le_mul_of_nonneg_left hu₁ hp, mul_le_mul_of_nonneg_left hu₂ hq]
/-- Whenever `Ω` is positive semidefinite, `quadCBF Ω` is globally concave. -/
theorem concaveOn_quadCBF {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosSemidef) :
    ConcaveOn ℝ Set.univ (quadCBF Ω) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [quadCBF_def, smul_eq_mul]
  change a * (1 - x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp) + b * (1 - y.ofLp ⬝ᵥ Ω⁻¹ *ᵥ y.ofLp) ≤
    1 - (a • x.ofLp + b • y.ofLp) ⬝ᵥ Ω⁻¹ *ᵥ (a • x.ofLp + b • y.ofLp)
  linarith [posSemidef_quadForm_convex hΩ.inv (u₁ := x.ofLp) (u₂ := y.ofLp) ha hb hab]
/-- For positive semidefinite `Ω`, `{u | IsSafetyFilterFeasible A B D Ω β x u}` is convex. -/
theorem convex_setOf_isSafetyFilterFeasible (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (D : Matrix ιx ιw ℝ) {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosSemidef) (β : ℝ)
    (x : EuclideanSpace ℝ ιx) :
    Convex ℝ {u : EuclideanSpace ℝ ιu | IsSafetyFilterFeasible A B D Ω β x u} := by
  have heq : {u : EuclideanSpace ℝ ιu | IsSafetyFilterFeasible A B D Ω β x u} =
      ⋂ w ∈ unitBallSupport ιw, {u : EuclideanSpace ℝ ιu | (1 - β) * quadCBF Ω x ≤
        quadCBF Ω (A.toEuclideanLin x + B.toEuclideanLin u + D.toEuclideanLin w)} := by
    ext u; simp [isSafetyFilterFeasible_iff]
  rw [heq]; exact convex_iInter₂ fun w _ ↦
    convex_cbfDecreaseSet A B D (concaveOn_quadCBF hΩ) β x w

/-- For fixed `x`, `{u | IsSafetyFilterFeasible A B D Ω β x u}` is closed in
`EuclideanSpace ℝ ιu`. -/
theorem isClosed_setOf_isSafetyFilterFeasible (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (D : Matrix ιx ιw ℝ) (Ω : Matrix ιx ιx ℝ) (β : ℝ) (x : EuclideanSpace ℝ ιx) :
    IsClosed {u : EuclideanSpace ℝ ιu | IsSafetyFilterFeasible A B D Ω β x u} := by
  have heq : {u : EuclideanSpace ℝ ιu | IsSafetyFilterFeasible A B D Ω β x u} =
      ⋂ w ∈ unitBallSupport ιw, {u : EuclideanSpace ℝ ιu | (1 - β) * quadCBF Ω x ≤
        quadCBF Ω (A.toEuclideanLin x + B.toEuclideanLin u + D.toEuclideanLin w)} := by
    ext u; simp [isSafetyFilterFeasible_iff]
  rw [heq]; refine isClosed_biInter fun w _ ↦ ?_
  have hcont : Continuous (fun u : EuclideanSpace ℝ ιu ↦
      quadCBF Ω (A.toEuclideanLin x + B.toEuclideanLin u + D.toEuclideanLin w)) := by
    simp_rw [quadCBF_eq_one_sub_inner]
    have hmap : Continuous (fun u : EuclideanSpace ℝ ιu ↦
        A.toEuclideanLin x + B.toEuclideanLin u + D.toEuclideanLin w) :=
      (continuous_const.add B.toEuclideanLin.continuous_of_finiteDimensional).add continuous_const
    exact continuous_const.sub
      (hmap.inner (Ω⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp hmap))
  exact isClosed_le continuous_const hcont

/-- **Existence and uniqueness of the safety-filter minimizer**: whenever `Ω.PosSemidef` and
`{u | IsSafetyFilterFeasible A B D Ω β x u}` is nonempty, there is a unique feasible input `u_opt`
minimizing `safetyFilterCost · u_nom`. -/
theorem existsUnique_safetyFilter_minimizer (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (D : Matrix ιx ιw ℝ) {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosSemidef) (β : ℝ)
    (x : EuclideanSpace ℝ ιx) (u_nom : EuclideanSpace ℝ ιu)
    (hne : ∃ u₀, IsSafetyFilterFeasible A B D Ω β x u₀) :
    ∃! u_opt : EuclideanSpace ℝ ιu, IsSafetyFilterFeasible A B D Ω β x u_opt ∧
      ∀ u, IsSafetyFilterFeasible A B D Ω β x u →
        safetyFilterCost u_opt u_nom ≤ safetyFilterCost u u_nom := by
  let K : Set (EuclideanSpace ℝ ιu) := {u | IsSafetyFilterFeasible A B D Ω β x u}
  have hconv : Convex ℝ K := convex_setOf_isSafetyFilterFeasible A B D hΩ β x
  have hcomp : IsComplete K := (isClosed_setOf_isSafetyFilterFeasible A B D Ω β x).isComplete
  have hKne : K.Nonempty := hne
  have hbdd : BddBelow (Set.range fun w : K ↦ ‖u_nom - w.1‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; positivity⟩
  obtain ⟨u_opt, hu_optK, hu_opt⟩ := exists_norm_eq_iInf_of_complete_convex hKne hcomp hconv u_nom
  refine ⟨u_opt, ⟨hu_optK, fun u huK ↦ ?_⟩, fun u' ⟨hu'K, hu'⟩ ↦ ?_⟩
  · have hle : ‖u_opt - u_nom‖ ≤ ‖u - u_nom‖ := by
      simpa only [norm_sub_rev, hu_opt] using ciInf_le hbdd ⟨u, huK⟩
    rw [safetyFilterCost_def, safetyFilterCost_def]
    nlinarith [norm_nonneg (u_opt - u_nom), norm_nonneg (u - u_nom)]
  · have hnorm_le : ∀ w ∈ K, ‖u_nom - u'‖ ≤ ‖u_nom - w‖ := fun w hw ↦ by
      have hc := hu' w hw
      rw [safetyFilterCost_def, safetyFilterCost_def] at hc
      have hsq : ‖u_nom - u'‖ ^ 2 ≤ ‖u_nom - w‖ ^ 2 := by
        simpa only [norm_sub_rev] using (by linarith : ‖u' - u_nom‖ ^ 2 ≤ ‖w - u_nom‖ ^ 2)
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have : Nonempty K := ⟨⟨u', hu'K⟩⟩
    have hu'inf : ‖u_nom - u'‖ = ⨅ w : K, ‖u_nom - w.1‖ :=
      le_antisymm (le_ciInf fun w ↦ hnorm_le w.1 w.2) (ciInf_le hbdd ⟨u', hu'K⟩)
    have h1 := (norm_eq_iInf_iff_real_inner_le_zero hconv hu_optK).mp hu_opt u' hu'K
    have h2 := (norm_eq_iInf_iff_real_inner_le_zero hconv hu'K).mp hu'inf u_opt hu_optK
    have hdiff : ⟪u' - u_opt, u' - u_opt⟫_ℝ ≤ 0 := by
      have hsum : ⟪u_nom - u_opt, u' - u_opt⟫_ℝ + ⟪u_nom - u', u_opt - u'⟫_ℝ ≤ 0 :=
        add_nonpos h1 h2
      have hid : ⟪u_nom - u_opt, u' - u_opt⟫_ℝ + ⟪u_nom - u', u_opt - u'⟫_ℝ =
          ⟪u' - u_opt, u' - u_opt⟫_ℝ := by
        rw [show u_opt - u' = -(u' - u_opt) by abel, inner_neg_right, ← sub_eq_add_neg,
          ← inner_sub_left]
        congr 1; abel
      rwa [hid] at hsum
    rw [real_inner_self_nonpos] at hdiff
    exact sub_eq_zero.mp hdiff

/-- **Optimal safety filter**: selects the unique minimal-intervention feasible input when the
safety-filter constraint set is nonempty, falling back to `u_nom` otherwise. -/
noncomputable def optimalSafetyFilter (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (Ω : Matrix ιx ιx ℝ) (β : ℝ) (x : EuclideanSpace ℝ ιx) (u_nom : EuclideanSpace ℝ ιu) :
    EuclideanSpace ℝ ιu := by
  classical
  exact if h : Ω.PosSemidef ∧ ∃ u₀, IsSafetyFilterFeasible A B D Ω β x u₀ then
    Classical.choose (existsUnique_safetyFilter_minimizer A B D h.1 β x u_nom h.2).exists
  else u_nom

/-- When `Ω.PosSemidef` and a feasible input exists at `x`, `optimalSafetyFilter` is feasible and
minimizes `safetyFilterCost · u_nom` among all feasible inputs. -/
theorem optimalSafetyFilter_spec {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosSemidef) (β : ℝ) (x : EuclideanSpace ℝ ιx)
    (u_nom : EuclideanSpace ℝ ιu) (hne : ∃ u₀, IsSafetyFilterFeasible A B D Ω β x u₀) :
    IsSafetyFilterFeasible A B D Ω β x (optimalSafetyFilter A B D Ω β x u_nom) ∧
      ∀ u, IsSafetyFilterFeasible A B D Ω β x u →
        safetyFilterCost (optimalSafetyFilter A B D Ω β x u_nom) u_nom ≤
          safetyFilterCost u u_nom := by
  classical
  have hcond : (Ω.PosSemidef ∧ ∃ u₀, IsSafetyFilterFeasible A B D Ω β x u₀) = True :=
    eq_true ⟨hΩ, hne⟩
  simpa only [optimalSafetyFilter, hcond, ↓reduceDIte] using
    Classical.choose_spec (existsUnique_safetyFilter_minimizer A B D hΩ β x u_nom hne).exists

/-- Uniqueness characterization of `optimalSafetyFilter`: any feasible minimizer equals
`optimalSafetyFilter`. -/
theorem optimalSafetyFilter_eq {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosSemidef) (β : ℝ) (x : EuclideanSpace ℝ ιx)
    (u_nom u : EuclideanSpace ℝ ιu) (hu : IsSafetyFilterFeasible A B D Ω β x u)
    (hmin : ∀ v, IsSafetyFilterFeasible A B D Ω β x v →
      safetyFilterCost u u_nom ≤ safetyFilterCost v u_nom) :
    u = optimalSafetyFilter A B D Ω β x u_nom :=
  (existsUnique_safetyFilter_minimizer A B D hΩ β x u_nom ⟨u, hu⟩).unique ⟨hu, hmin⟩
    (optimalSafetyFilter_spec hΩ β x u_nom ⟨u, hu⟩)

/-- **Infinite-horizon safety of the optimal safety filter**: if `Ω.PosSemidef`, `β ≤ 1`,
`Matrix.quadraticEllipsoid 0 Ω ⊆ 𝒮`, and a safe CBF-decreasing controller exists on the ellipsoid
(for instance via `isGlobalCBFDecay_of_infHorizonInvarianceLMI`), then filtering any nominal
controller `u_nom` via `optimalSafetyFilter` certifies `IsRobustInfHorizonSafe`. -/
theorem optimalSafetyFilter_safe {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosSemidef) {β : ℝ} (hβ : β ≤ 1) {𝒮 : Set (EuclideanSpace ℝ ιx)}
    (hsub : Matrix.quadraticEllipsoid 0 Ω ⊆ 𝒮) (u_nom : EuclideanSpace ℝ ιx → EuclideanSpace ℝ ιu)
    (hne : ∀ x ∈ Matrix.quadraticEllipsoid 0 Ω, ∃ u₀, IsSafetyFilterFeasible A B D Ω β x u₀) :
    IsRobustInfHorizonSafe A B D (fun x ↦ optimalSafetyFilter A B D Ω β x (u_nom x))
      (Matrix.quadraticEllipsoid 0 Ω) 𝒮 (unitBallSupport ιw) :=
  safetyFilterTraj_safe hβ hsub u_nom (optimalSafetyFilter A B D Ω β) fun x hx ↦
    (optimalSafetyFilter_spec hΩ β x (u_nom x) (hne x hx)).1
end FilterFeasibility

section FilterLMI
variable {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιw]
/-- Linear matrix inequality feasibility predicate for the safety-filter SDP in `(u, lam, gam)`.
-/
def IsSafetyFilterLMI (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (Ω : Matrix ιx ιx ℝ) (β : ℝ) (x : EuclideanSpace ℝ ιx) (u : EuclideanSpace ℝ ιu)
    (lam gam : ℝ) : Prop :=
  0 ≤ lam ∧ 0 ≤ gam ∧
    u.ofLp ⬝ᵥ (Bᵀ * Ω⁻¹ * B) *ᵥ u.ofLp + 2 * (((Bᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)) ⬝ᵥ u.ofLp) +
      (x.ofLp ⬝ᵥ (Aᵀ * Ω⁻¹ * A - (1 - β) • Ω⁻¹) *ᵥ x.ofLp - β) + gam ≤ 0 ∧
    0 ≤ Matrix.fromBlocks (lam • 1 - Dᵀ * Ω⁻¹ * D)
      (Matrix.replicateCol Unit ((Dᵀ * Ω⁻¹ * B) *ᵥ u.ofLp + (Dᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)))
      (Matrix.replicateRow Unit ((Dᵀ * Ω⁻¹ * B) *ᵥ u.ofLp + (Dᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)))
      (Matrix.of fun _ _ ↦ gam - lam)
/-- Characterization of `IsSafetyFilterLMI`. -/
@[simp, grind =] lemma isSafetyFilterLMI_iff {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {D : Matrix ιx ιw ℝ} {Ω : Matrix ιx ιx ℝ} {β : ℝ} {x : EuclideanSpace ℝ ιx}
    {u : EuclideanSpace ℝ ιu} {lam gam : ℝ} :
    IsSafetyFilterLMI A B D Ω β x u lam gam ↔ 0 ≤ lam ∧ 0 ≤ gam ∧
      u.ofLp ⬝ᵥ (Bᵀ * Ω⁻¹ * B) *ᵥ u.ofLp + 2 * (((Bᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)) ⬝ᵥ u.ofLp) +
        (x.ofLp ⬝ᵥ (Aᵀ * Ω⁻¹ * A - (1 - β) • Ω⁻¹) *ᵥ x.ofLp - β) + gam ≤ 0 ∧
      0 ≤ Matrix.fromBlocks (lam • 1 - Dᵀ * Ω⁻¹ * D)
        (Matrix.replicateCol Unit ((Dᵀ * Ω⁻¹ * B) *ᵥ u.ofLp + (Dᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)))
        (Matrix.replicateRow Unit ((Dᵀ * Ω⁻¹ * B) *ᵥ u.ofLp + (Dᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)))
        (Matrix.of fun _ _ ↦ gam - lam) := Iff.rfl

omit [DecidableEq ιw] in
private lemma safetyFilter_quad_expand [Fintype ιw] {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef)
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ) (β : ℝ)
    (x : ιx → ℝ) (u : ιu → ℝ) (w : ιw → ℝ) : let z := A *ᵥ x + B *ᵥ u + D *ᵥ w
    (z ⬝ᵥ Ω⁻¹ *ᵥ z - 1) + (1 - β) * (1 - x ⬝ᵥ Ω⁻¹ *ᵥ x) =
      Matrix.inhomogQuad (Dᵀ * Ω⁻¹ * D) ((Dᵀ * Ω⁻¹ * B) *ᵥ u + (Dᵀ * Ω⁻¹) *ᵥ (A *ᵥ x))
        (u ⬝ᵥ (Bᵀ * Ω⁻¹ * B) *ᵥ u + 2 * (((Bᵀ * Ω⁻¹) *ᵥ (A *ᵥ x)) ⬝ᵥ u) +
          (x ⬝ᵥ (Aᵀ * Ω⁻¹ * A - (1 - β) • Ω⁻¹) *ᵥ x - β)) w := by
  have hsym := dotProduct_mulVec_symm hΩ.inv.isHermitian.isSymm
  have hAB : (A *ᵥ x) ⬝ᵥ Ω⁻¹ *ᵥ (B *ᵥ u) = ((Bᵀ * Ω⁻¹) *ᵥ (A *ᵥ x)) ⬝ᵥ u := by
    rw [hsym, mulVec_dotProduct_eq, dotProduct_comm]
  have hAD : (A *ᵥ x) ⬝ᵥ Ω⁻¹ *ᵥ (D *ᵥ w) = ((Dᵀ * Ω⁻¹) *ᵥ (A *ᵥ x)) ⬝ᵥ w := by
    rw [hsym, mulVec_dotProduct_eq, dotProduct_comm]
  have hBD : (B *ᵥ u) ⬝ᵥ Ω⁻¹ *ᵥ (D *ᵥ w) = ((Dᵀ * Ω⁻¹ * B) *ᵥ u) ⬝ᵥ w := by
    rw [hsym, mulVec_dotProduct_eq, Matrix.mulVec_mulVec, dotProduct_comm]
  have hBB : (B *ᵥ u) ⬝ᵥ Ω⁻¹ *ᵥ (B *ᵥ u) = u ⬝ᵥ (Bᵀ * Ω⁻¹ * B) *ᵥ u := by
    rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
  have hDD : (D *ᵥ w) ⬝ᵥ Ω⁻¹ *ᵥ (D *ᵥ w) = w ⬝ᵥ (Dᵀ * Ω⁻¹ * D) *ᵥ w := by
    rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
  have hAA : (A *ᵥ x) ⬝ᵥ Ω⁻¹ *ᵥ (A *ᵥ x) = x ⬝ᵥ (Aᵀ * Ω⁻¹ * A) *ᵥ x := by
    rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
  simp only [Matrix.inhomogQuad_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    dotProduct_add, add_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hsym (B *ᵥ u) (A *ᵥ x), hsym (D *ᵥ w) (A *ᵥ x), hsym (D *ᵥ w) (B *ᵥ u),
    hAB, hAD, hBD, hBB, hDD, hAA]; ring

private lemma fromBlocks_filter_quad_eq {n : Type*} [Fintype n] (M : Matrix n n ℝ) (v : n → ℝ)
    (c : ℝ) (y : n → ℝ) (t : ℝ) : (y ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ Matrix.fromBlocks M
      (Matrix.replicateCol Unit v) (Matrix.replicateRow Unit v) (Matrix.of fun _ _ ↦ c) *ᵥ
      (y ⊕ᵥ fun _ : Unit ↦ t) = y ⬝ᵥ M *ᵥ y + 2 * t * (v ⬝ᵥ y) + c * t ^ 2 := by
  rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]; simp only [Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  have h1 : (Matrix.replicateCol Unit v) *ᵥ (fun _ : Unit ↦ t) = t • v := by
    ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  have h2 : (Matrix.replicateRow Unit v) *ᵥ y = fun _ ↦ v ⬝ᵥ y := by
    ext ⟨⟩; simp [Matrix.mulVec, dotProduct]
  have h3 : (Matrix.of fun (_ : Unit) (_ : Unit) ↦ c) *ᵥ (fun _ : Unit ↦ t) = fun _ ↦ c * t := by
    ext ⟨⟩; simp [Matrix.mulVec, dotProduct]
  rw [h1, h2, h3, dotProduct_add, dotProduct_smul, dotProduct_comm y v, smul_eq_mul]
  simp only [dotProduct, Fintype.sum_unique, Pi.add_apply]; ring

private lemma filter_sumElim_quad {n : Type*} [Fintype n] [DecidableEq n] (L : Matrix n n ℝ)
    (v : n → ℝ) (c lam : ℝ) (y : n → ℝ) (t : ℝ) : (y ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ
      (Matrix.homogQuadMatrix L v c - lam • Matrix.homogQuadMatrix (1 : Matrix n n ℝ) 0 (-1)) *ᵥ
      (y ⊕ᵥ fun _ : Unit ↦ t) =
      y ⬝ᵥ L *ᵥ y + 2 * t * (v ⬝ᵥ y) + c * t ^ 2 - lam * (y ⬝ᵥ y - t ^ 2) := by
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec, Matrix.one_mulVec, zero_dotProduct,
    mul_zero, add_zero]; ring

/-- **Exact S-lemma reformulation of the safety filter**: when `Ω.PosDef`,
`IsSafetyFilterFeasible` is equivalent to existence of nonnegative `lam, gam` satisfying
`IsSafetyFilterLMI`. -/
theorem isSafetyFilterFeasible_iff_exists_lmi [DecidableEq ιu] [Fintype ιw]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {Ω : Matrix ιx ιx ℝ}
    (hΩ : Ω.PosDef) (β : ℝ) (x : EuclideanSpace ℝ ιx) (u : EuclideanSpace ℝ ιu) :
    IsSafetyFilterFeasible A B D Ω β x u ↔
      ∃ lam gam : ℝ, IsSafetyFilterLMI A B D Ω β x u lam gam := by
  let Q := Bᵀ * Ω⁻¹ * B; let a := (Bᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)
  let L := Dᵀ * Ω⁻¹ * D; let v : ιw → ℝ := (Dᵀ * Ω⁻¹ * B) *ᵥ u.ofLp + (Dᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)
  let κ := x.ofLp ⬝ᵥ (Aᵀ * Ω⁻¹ * A - (1 - β) • Ω⁻¹) *ᵥ x.ofLp - β
  let c₀ : ℝ := u.ofLp ⬝ᵥ Q *ᵥ u.ofLp + 2 * (a ⬝ᵥ u.ofLp) + κ
  have hL : L.IsSymm := by
    simp [L, Matrix.IsSymm, Matrix.transpose_mul, hΩ.inv.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hI : (1 : Matrix ιw ιw ℝ).IsSymm := isHermitian_one.isSymm
  have hstep1 : IsSafetyFilterFeasible A B D Ω β x u ↔ ∀ w : ιw → ℝ,
      Matrix.inhomogQuad (1 : Matrix ιw ιw ℝ) 0 (-1) w ≤ 0 → Matrix.inhomogQuad L v c₀ w ≤ 0 := by
    rw [isSafetyFilterFeasible_iff]; refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
    · have hdec := h (WithLp.toLp 2 w)
        (by rw [mem_unitBallSupport_iff]; simpa [Matrix.inhomogQuad_apply] using hw)
      have hsub := safetyFilter_quad_expand hΩ A B D β x.ofLp u.ofLp w
      simp only [quadCBF_def] at hdec; change (1 - β) * (1 - x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp) ≤
        1 - (A *ᵥ x.ofLp + B *ᵥ u.ofLp + D *ᵥ w) ⬝ᵥ Ω⁻¹ *ᵥ
          (A *ᵥ x.ofLp + B *ᵥ u.ofLp + D *ᵥ w) at hdec; linarith
    · rw [mem_unitBallSupport_iff] at hw
      have hq := h w.ofLp (by simpa [Matrix.inhomogQuad_apply] using hw)
      have hsub := safetyFilter_quad_expand hΩ A B D β x.ofLp u.ofLp w.ofLp
      simp only [quadCBF_def]; change (1 - β) * (1 - x.ofLp ⬝ᵥ Ω⁻¹ *ᵥ x.ofLp) ≤
        1 - (A *ᵥ x.ofLp + B *ᵥ u.ofLp + D *ᵥ w.ofLp) ⬝ᵥ Ω⁻¹ *ᵥ
          (A *ᵥ x.ofLp + B *ᵥ u.ofLp + D *ᵥ w.ofLp); linarith
  rw [hstep1, Matrix.sLemma_inhomog_lmi_iff hL hI ⟨0, by simp⟩]
  have hsymm : ∀ (lam gam : ℝ), (Matrix.fromBlocks (lam • 1 - L) (Matrix.replicateCol Unit v)
      (Matrix.replicateRow Unit v) (Matrix.of fun _ _ ↦ gam - lam)).IsSymm := fun lam gam ↦ by
    ext (i | _) (j | _) <;> simp [hL.apply, Matrix.one_apply, eq_comm]
  constructor
  · rintro ⟨lam, hlam, hLMI⟩; refine ⟨lam, -c₀, hlam, ?_, ?_, ?_⟩
    · have h0 := (Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos.mp hLMI).2
        ((0 : ιw → ℝ) ⊕ᵥ fun _ : Unit ↦ 1)
      rw [filter_sumElim_quad] at h0; simp at h0; linarith
    · dsimp [c₀, Q, a, κ]; linarith
    · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr (hsymm lam (-c₀)), fun z ↦ ?_⟩
      have hz : z = (z ∘ Sum.inl) ⊕ᵥ fun _ : Unit ↦ z (Sum.inr ()) := by ext (i | ⟨⟩) <;> rfl
      rw [hz, star_trivial, fromBlocks_filter_quad_eq]
      have h0 := (Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos.mp hLMI).2
        ((-(z ∘ Sum.inl)) ⊕ᵥ fun _ : Unit ↦ z (Sum.inr ()))
      rw [filter_sumElim_quad] at h0
      simp only [dotProduct_neg, neg_dotProduct, Matrix.mulVec_neg, neg_neg] at h0
      have hsub : (z ∘ Sum.inl) ⬝ᵥ (lam • 1 - Dᵀ * Ω⁻¹ * D) *ᵥ (z ∘ Sum.inl) +
            2 * z (Sum.inr ()) * (((Dᵀ * Ω⁻¹ * B) *ᵥ u.ofLp + (Dᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)) ⬝ᵥ
              (z ∘ Sum.inl)) + (-c₀ - lam) * z (Sum.inr ()) ^ 2 =
          -((z ∘ Sum.inl) ⬝ᵥ L *ᵥ (z ∘ Sum.inl) + 2 * z (Sum.inr ()) * -(v ⬝ᵥ (z ∘ Sum.inl)) +
            c₀ * z (Sum.inr ()) ^ 2 -
            lam * ((z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl) - z (Sum.inr ()) ^ 2)) := by
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, Matrix.one_mulVec]; dsimp only [L, v]; ring
      rw [hsub]; exact neg_nonneg.mpr h0
  · rintro ⟨lam, gam, hlam, -, hc, hpsd⟩
    refine ⟨lam, hlam, Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos.mpr
      ⟨(hL.homogQuadMatrix v c₀).sub ((hI.homogQuadMatrix 0 (-1)).smul lam), fun z ↦ ?_⟩⟩
    have hz : z = (z ∘ Sum.inl) ⊕ᵥ fun _ : Unit ↦ z (Sum.inr ()) := by ext (i | ⟨⟩) <;> rfl
    rw [hz, filter_sumElim_quad]
    have hnn := (Matrix.LE.le.posSemidef hpsd).dotProduct_mulVec_nonneg
      ((-(z ∘ Sum.inl)) ⊕ᵥ fun _ : Unit ↦ z (Sum.inr ()))
    rw [star_trivial, fromBlocks_filter_quad_eq] at hnn
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, Matrix.one_mulVec] at hnn
    simp only [dotProduct_neg, neg_dotProduct, Matrix.mulVec_neg, neg_neg] at hnn
    have hsq : (c₀ + gam) * z (Sum.inr ()) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by dsimp [c₀, Q, a, κ] at hc ⊢; linarith) (sq_nonneg _)
    have hsplit : (z ∘ Sum.inl) ⬝ᵥ L *ᵥ (z ∘ Sum.inl) + 2 * z (Sum.inr ()) * (v ⬝ᵥ (z ∘ Sum.inl))
          + c₀ * z (Sum.inr ()) ^ 2 - lam * ((z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl) - z (Sum.inr ()) ^ 2)
        = -(lam * ((z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl)) - (z ∘ Sum.inl) ⬝ᵥ (Dᵀ * Ω⁻¹ * D) *ᵥ
            (z ∘ Sum.inl) + 2 * z (Sum.inr ()) * -(((Dᵀ * Ω⁻¹ * B) *ᵥ u.ofLp +
            (Dᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)) ⬝ᵥ (z ∘ Sum.inl)) + (gam - lam) * z (Sum.inr ()) ^ 2) +
          (c₀ + gam) * z (Sum.inr ()) ^ 2 := by dsimp only [L, v]; ring
    rw [hsplit]; exact add_nonpos (neg_nonpos.mpr hnn) hsq

/-- For `Ω.PosDef`, fixed `x`, and `β`, the `IsSafetyFilterLMI` feasible set in `(u, lam, gam)`
is convex. -/
theorem convex_setOf_isSafetyFilterLMI (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (D : Matrix ιx ιw ℝ) {Ω : Matrix ιx ιx ℝ} (hΩ : Ω.PosDef) (β : ℝ) (x : EuclideanSpace ℝ ιx) :
    Convex ℝ {p : EuclideanSpace ℝ ιu × ℝ × ℝ |
      IsSafetyFilterLMI A B D Ω β x p.1 p.2.1 p.2.2} := by
  rintro ⟨u₁, lam₁, gam₁⟩ ⟨hlam₁, hgam₁, hq₁, hM₁⟩
    ⟨u₂, lam₂, gam₂⟩ ⟨hlam₂, hgam₂, hq₂, hM₂⟩ p q hp hq hpq
  let Q := Bᵀ * Ω⁻¹ * B; let a := (Bᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)
  let κ := x.ofLp ⬝ᵥ (Aᵀ * Ω⁻¹ * A - (1 - β) • Ω⁻¹) *ᵥ x.ofLp - β
  change IsSafetyFilterLMI A B D Ω β x (p • u₁ + q • u₂) (p * lam₁ + q * lam₂) (p * gam₁ + q * gam₂)
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · have hQ : Q.PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hΩ.inv.posSemidef.conjTranspose_mul_mul_same B
    have hconv := posSemidef_quadForm_convex hQ hp hq hpq (u₁ := u₁.ofLp) (u₂ := u₂.ofLp)
    have hlin : a ⬝ᵥ (p • u₁.ofLp + q • u₂.ofLp) = p * (a ⬝ᵥ u₁.ofLp) + q * (a ⬝ᵥ u₂.ofLp) := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hq₁' : u₁.ofLp ⬝ᵥ Q *ᵥ u₁.ofLp + 2 * (a ⬝ᵥ u₁.ofLp) + κ + gam₁ ≤ 0 := hq₁
    have hq₂' : u₂.ofLp ⬝ᵥ Q *ᵥ u₂.ofLp + 2 * (a ⬝ᵥ u₂.ofLp) + κ + gam₂ ≤ 0 := hq₂
    have hsum := add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp hq₁')
      (mul_nonpos_of_nonneg_of_nonpos hq hq₂')
    change (p • u₁.ofLp + q • u₂.ofLp) ⬝ᵥ Q *ᵥ (p • u₁.ofLp + q • u₂.ofLp) +
        2 * (a ⬝ᵥ (p • u₁.ofLp + q • u₂.ofLp)) + κ + (p * gam₁ + q * gam₂) ≤ 0
    rw [hlin]
    calc (p • u₁.ofLp + q • u₂.ofLp) ⬝ᵥ Q *ᵥ (p • u₁.ofLp + q • u₂.ofLp) +
          2 * (p * (a ⬝ᵥ u₁.ofLp) + q * (a ⬝ᵥ u₂.ofLp)) + κ + (p * gam₁ + q * gam₂)
        ≤ p * (u₁.ofLp ⬝ᵥ Q *ᵥ u₁.ofLp) + q * (u₂.ofLp ⬝ᵥ Q *ᵥ u₂.ofLp) +
            2 * (p * (a ⬝ᵥ u₁.ofLp) + q * (a ⬝ᵥ u₂.ofLp)) + (p + q) * κ +
            (p * gam₁ + q * gam₂) := by rw [hpq, one_mul]; linarith
      _ = _ := by ring
      _ ≤ 0 := hsum
  · let blk (u' : EuclideanSpace ℝ ιu) (lam' gam' : ℝ) := Matrix.fromBlocks
      (lam' • 1 - Dᵀ * Ω⁻¹ * D)
      (Matrix.replicateCol Unit ((Dᵀ * Ω⁻¹ * B) *ᵥ u'.ofLp + (Dᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)))
      (Matrix.replicateRow Unit ((Dᵀ * Ω⁻¹ * B) *ᵥ u'.ofLp + (Dᵀ * Ω⁻¹) *ᵥ (A *ᵥ x.ofLp)))
      (Matrix.of fun _ _ ↦ gam' - lam')
    have ha : ∀ t : ℝ, t = (p + q) * t := fun t ↦ by rw [hpq, one_mul]
    have hM_eq : blk (p • u₁ + q • u₂) (p * lam₁ + q * lam₂) (p * gam₁ + q * gam₂) =
        p • blk u₁ lam₁ gam₁ + q • blk u₂ lam₂ gam₂ := by
      ext (i | _) (j | _) <;> simp [blk, Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
      · linarith [ha ((Dᵀ * Ω⁻¹ * D) i j)]
      · linarith [ha (((Dᵀ * Ω⁻¹ * A) *ᵥ x.ofLp) i)]
      · linarith [ha (((Dᵀ * Ω⁻¹ * A) *ᵥ x.ofLp) j)]
      · ring
    change 0 ≤ blk (p • u₁ + q • u₂) (p * lam₁ + q * lam₂) (p * gam₁ + q * gam₂)
    rw [hM_eq, Matrix.nonneg_iff_posSemidef]
    exact (hM₁.posSemidef.smul hp).add (hM₂.posSemidef.smul hq)
end FilterLMI
end SafetyFilter

/-! ### 2. General Safety Specifications and SOS Design -/
section GeneralSafetyAndSOS

/-- Obstacle-avoidance sets `Ybar \ ⋃ i, 𝒪 i` formed from finitely many semialgebraic sets are
semialgebraic. -/
theorem isSemialgebraic_sdiff_iUnion {ιx ι : Type*} [Finite ι] {Ybar : Set (ιx → ℝ)}
    (hY : TauCeti.IsSemialgebraic Ybar) {𝒪 : ι → Set (ιx → ℝ)}
    (hO : ∀ i, TauCeti.IsSemialgebraic (𝒪 i)) : TauCeti.IsSemialgebraic (Ybar \ ⋃ i, 𝒪 i) :=
  hY.sdiff (TauCeti.IsSemialgebraic.iUnion hO)

/-- Every `semiAlgebraicSet s` pulls back under `WithLp.equiv 2` to `TauCeti.IsSemialgebraic`. -/
theorem isSemialgebraic_semiAlgebraicSet {ιx : Type*} {q : ℕ} (s : Fin q → MvPolynomial ιx ℝ) :
    TauCeti.IsSemialgebraic ((WithLp.equiv 2 (ιx → ℝ)).symm ⁻¹' semiAlgebraicSet s) := by
  have heq : (WithLp.equiv 2 (ιx → ℝ)).symm ⁻¹' semiAlgebraicSet s =
      ⋂ j : Fin q, {x : ιx → ℝ | 0 ≤ MvPolynomial.eval x (s j)} := by
    ext x; simp [mem_semiAlgebraicSet_iff]
  rw [heq]; exact TauCeti.IsSemialgebraic.iInter fun j ↦ TauCeti.isSemialgebraic_eval_nonneg (s j)

/-- `IsSumSq p` holds if and only if `p` is a finite sum of squares `∑ i, f i ^ 2`. -/
theorem isSumSq_iff_exists_fin_sum_sq {ιx : Type*} (p : MvPolynomial ιx ℝ) :
    IsSumSq p ↔ ∃ (k : ℕ) (f : Fin k → MvPolynomial ιx ℝ), p = ∑ i, f i ^ 2 :=
  ⟨fun hp ↦ let ⟨_, k, f, _, h⟩ :=
      Optimization.SumOfSquares.isSumSq_iff_exists_isBoundedDegreeSOS.mp hp; ⟨k, f, h⟩,
    fun ⟨_, f, h⟩ ↦ h ▸ IsSumSq.sum_sq Finset.univ f⟩

/-- `IsBoundedDegreeSOS d p` holds iff `p` is the Gram polynomial of a PSD matrix `M`. -/
theorem isBoundedDegreeSOS_iff_gramMatrix {ιx : Type*} [Fintype ιx] (d : ℕ)
    (p : MvPolynomial ιx ℝ) : Optimization.SumOfSquares.IsBoundedDegreeSOS d p ↔
      ∃ M : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex ιx d)
          (Optimization.SumOfSquares.BoundedDegreeIndex ιx d) ℝ,
        M.PosSemidef ∧ Optimization.SumOfSquares.gramPoly M = p :=
  Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_posSemidef

/-- A polynomial of total degree `≤ 2 * d` is a sum of squares iff it is the Gram polynomial of a
PSD matrix in the degree-`≤ d` monomial basis. -/
theorem isSumSq_iff_gramMatrix_of_totalDegree_le {ιx : Type*} [Fintype ιx] {d : ℕ}
    {p : MvPolynomial ιx ℝ} (hdeg : p.totalDegree ≤ 2 * d) : IsSumSq p ↔
      ∃ M : Matrix (Optimization.SumOfSquares.BoundedDegreeIndex ιx d)
          (Optimization.SumOfSquares.BoundedDegreeIndex ιx d) ℝ,
        M.PosSemidef ∧ Optimization.SumOfSquares.gramPoly M = p := by
  rw [← Optimization.SumOfSquares.isBoundedDegreeSOS_iff_exists_posSemidef,
    Optimization.SumOfSquares.isBoundedDegreeSOS_iff_isSumSq_and_totalDegree_le,
    and_iff_left hdeg]

/-- Polynomial quadratic form `1 - xᵀ P x` in `MvPolynomial ιx ℝ`. -/
def quadFormCBFPoly {ιx : Type*} [Fintype ιx] (P : Matrix ιx ιx ℝ) : MvPolynomial ιx ℝ :=
  1 - ∑ i : ιx, ∑ j : ιx, MvPolynomial.C (P i j) * MvPolynomial.X i * MvPolynomial.X j
/-- Definitional formula for `quadFormCBFPoly`. -/
lemma quadFormCBFPoly_def {ιx : Type*} [Fintype ιx] (P : Matrix ιx ιx ℝ) : quadFormCBFPoly P =
    1 - ∑ i : ιx, ∑ j : ιx, MvPolynomial.C (P i j) * MvPolynomial.X i * MvPolynomial.X j := rfl
/-- Pointwise evaluation formula for `quadFormCBFPoly`. -/
@[simp, grind =] lemma eval_quadFormCBFPoly {ιx : Type*} [Fintype ιx] (P : Matrix ιx ιx ℝ)
    (x : ιx → ℝ) : MvPolynomial.eval x (quadFormCBFPoly P) = 1 - x ⬝ᵥ P *ᵥ x := by
  simp only [quadFormCBFPoly_def, map_sub, map_one, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, dotProduct, Matrix.mulVec, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Quadratic CBF polynomial `1 - xᵀ Ω⁻¹ x` representing `quadCBF Ω`. -/
def quadCBFPoly {ιx : Type*} [Fintype ιx] [DecidableEq ιx] (Ω : Matrix ιx ιx ℝ) :
    MvPolynomial ιx ℝ := quadFormCBFPoly Ω⁻¹
/-- Definitional formula for `quadCBFPoly`. -/
lemma quadCBFPoly_def {ιx : Type*} [Fintype ιx] [DecidableEq ιx] (Ω : Matrix ιx ιx ℝ) :
    quadCBFPoly Ω = 1 - ∑ i : ιx, ∑ j : ιx,
      MvPolynomial.C (Ω⁻¹ i j) * MvPolynomial.X i * MvPolynomial.X j := rfl
/-- Identification `quadCBFPoly Ω = quadFormCBFPoly Ω⁻¹`. -/
lemma quadCBFPoly_eq_quadFormCBFPoly {ιx : Type*} [Fintype ιx] [DecidableEq ιx]
    (Ω : Matrix ιx ιx ℝ) : quadCBFPoly Ω = quadFormCBFPoly Ω⁻¹ := rfl
/-- Pointwise evaluation of `quadCBFPoly Ω` recovers `quadCBF Ω`. -/
@[simp, grind =] lemma eval_quadCBFPoly {ιx : Type*} [Fintype ιx] [DecidableEq ιx]
    (Ω : Matrix ιx ιx ℝ) (x : EuclideanSpace ℝ ιx) :
    MvPolynomial.eval x.ofLp (quadCBFPoly Ω) = quadCBF Ω x := by
  rw [quadCBFPoly_eq_quadFormCBFPoly, eval_quadFormCBFPoly, quadCBF_def]

/-- Coordinate polynomial map `(x, w) ↦ (A + B K) x + D w` in `MvPolynomial (ιx ⊕ ιw) ℝ`. -/
def closedLoopNextStatePoly {ιx ιu ιw : Type*} [Fintype ιx] [Fintype ιu] [Fintype ιw]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ) (K : Matrix ιu ιx ℝ) :
    ιx → MvPolynomial (ιx ⊕ ιw) ℝ := fun i ↦
  ∑ j : ιx, MvPolynomial.C ((A + B * K) i j) * MvPolynomial.X (Sum.inl j) +
  ∑ k : ιw, MvPolynomial.C (D i k) * MvPolynomial.X (Sum.inr k)
/-- Definitional formula for `closedLoopNextStatePoly`. -/
lemma closedLoopNextStatePoly_def {ιx ιu ιw : Type*} [Fintype ιx] [Fintype ιu] [Fintype ιw]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ) (K : Matrix ιu ιx ℝ) :
    closedLoopNextStatePoly A B D K = fun i ↦
      ∑ j : ιx, MvPolynomial.C ((A + B * K) i j) * MvPolynomial.X (Sum.inl j) +
      ∑ k : ιw, MvPolynomial.C (D i k) * MvPolynomial.X (Sum.inr k) := rfl
/-- Evaluation of `closedLoopNextStatePoly` at `(x, w)` gives `(A + B K) *ᵥ x + D *ᵥ w`. -/
@[simp, grind =] lemma eval_closedLoopNextStatePoly {ιx ιu ιw : Type*} [Fintype ιx] [Fintype ιu]
    [Fintype ιw] (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (K : Matrix ιu ιx ℝ) (x : ιx → ℝ) (w : ιw → ℝ) (i : ιx) :
    MvPolynomial.eval (Sum.elim x w) (closedLoopNextStatePoly A B D K i) =
      ((A + B * K) *ᵥ x + D *ᵥ w) i := by
  simp [closedLoopNextStatePoly_def, Matrix.mulVec, dotProduct]

/-- Polynomial `1 - wᵀ w` cutting out the unit ball in `MvPolynomial (ιx ⊕ ιw) ℝ`. -/
def unitBallPoly (ιx ιw : Type*) [Fintype ιw] : MvPolynomial (ιx ⊕ ιw) ℝ :=
  1 - ∑ k : ιw, MvPolynomial.X (Sum.inr k) ^ 2
/-- Definitional formula for `unitBallPoly`. -/
lemma unitBallPoly_def (ιx ιw : Type*) [Fintype ιw] :
    unitBallPoly ιx ιw = 1 - ∑ k : ιw, MvPolynomial.X (Sum.inr k) ^ 2 := rfl
/-- Evaluation of `unitBallPoly` at `(x, w)` gives `1 - w ⬝ᵥ w`. -/
@[simp, grind =] lemma eval_unitBallPoly {ιx ιw : Type*} [Fintype ιw] (x : ιx → ℝ) (w : ιw → ℝ) :
    MvPolynomial.eval (Sum.elim x w) (unitBallPoly ιx ιw) = 1 - w ⬝ᵥ w := by
  simp [unitBallPoly_def, dotProduct, sq]

private lemma eval_bind₁ {σ τ R : Type*} [CommSemiring R] (f : σ → MvPolynomial τ R) (g : τ → R)
    (p : MvPolynomial σ R) : MvPolynomial.eval g (MvPolynomial.bind₁ f p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval g (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

private noncomputable def rayScaleHom {ιx : Type*} (x : ιx → ℝ) :
    MvPolynomial ιx ℝ →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval fun i ↦ Polynomial.C (x i) * Polynomial.X

private lemma eval_rayScaleHom {ιx : Type*} (x : ιx → ℝ) (q : MvPolynomial ιx ℝ) (t : ℝ) :
    (rayScaleHom x q).eval t = MvPolynomial.eval (t • x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [rayScaleHom]
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, MvPolynomial.eval_X]
    dsimp only [rayScaleHom]
    rw [MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Pi.smul_apply, smul_eq_mul]; ring

private lemma rayScaleHom_quadFormCBFPoly {ιx : Type*} [Fintype ιx] (P : Matrix ιx ιx ℝ)
    (x : ιx → ℝ) :
    rayScaleHom x (quadFormCBFPoly P) = 1 - Polynomial.C (x ⬝ᵥ P *ᵥ x) * Polynomial.X ^ 2 := by
  dsimp only [rayScaleHom]
  simp only [quadFormCBFPoly_def, map_sub, map_one, map_sum, map_mul, MvPolynomial.aeval_C,
    Polynomial.algebraMap_eq, MvPolynomial.aeval_X]
  congr 1
  have hterm : ∑ i : ιx, ∑ j : ιx, Polynomial.C (P i j) * (Polynomial.C (x i) * Polynomial.X) *
        (Polynomial.C (x j) * Polynomial.X) =
      ∑ i : ιx, ∑ j : ιx, Polynomial.C (x i * (P i j * x j)) * Polynomial.X ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.C_mul]; ring
  rw [hterm]; simp_rw [← Finset.sum_mul]; congr 1
  simp only [← map_sum, dotProduct, Matrix.mulVec, Finset.mul_sum]

private lemma deriv_eval_one_eq_zero_of_nonneg (P : Polynomial ℝ) (h0 : P.eval 1 = 0)
    (hnn : ∀ t : ℝ, 0 ≤ P.eval t) : (Polynomial.derivative P).eval 1 = 0 := by
  have hmin : IsLocalMin (fun t ↦ P.eval t) 1 :=
    Filter.Eventually.of_forall fun t ↦ show P.eval 1 ≤ P.eval t by rw [h0]; exact hnn t
  exact hmin.hasDerivAt_eq_zero (P.hasDerivAt 1)

/-- **Ellipsoidal SOS containment criterion**: if `σ_s` and `-quadFormCBFPoly P + σ_s * s` are
sums of squares, then `0 ≤ s(x)` whenever `0 ≤ 1 - xᵀ P x`. -/
theorem forall_eval_nonneg_of_isSumSq_neg_quadFormCBFPoly_add_mul {ιx : Type*} [Fintype ιx]
    {P : Matrix ιx ιx ℝ} {σ_s s : MvPolynomial ιx ℝ} (hσ : IsSumSq σ_s)
    (hsos : IsSumSq (-quadFormCBFPoly P + σ_s * s)) {x : ιx → ℝ} (hx : 0 ≤ 1 - x ⬝ᵥ P *ᵥ x) :
    0 ≤ MvPolynomial.eval x s := by
  have hneg := MvPolynomial.isSumSq_eval_nonneg hsos x
  simp only [map_add, map_neg, map_mul, eval_quadFormCBFPoly] at hneg
  have hσnn : 0 ≤ MvPolynomial.eval x σ_s := MvPolynomial.isSumSq_eval_nonneg hσ x
  by_cases hσpos : 0 < MvPolynomial.eval x σ_s
  · exact nonneg_of_mul_nonneg_right (by linarith) hσpos
  · have hσ0 : MvPolynomial.eval x σ_s = 0 := le_antisymm (not_lt.mp hσpos) hσnn
    have heq : 1 - x ⬝ᵥ P *ᵥ x = 0 := by rw [hσ0, zero_mul] at hneg; linarith
    exfalso; let Q : Polynomial ℝ := rayScaleHom x (-quadFormCBFPoly P + σ_s * s)
    have hQ_one : Q.eval 1 = 0 := by
      dsimp [Q]; rw [eval_rayScaleHom, one_smul]; simp [heq, hσ0]
    have hQ_deriv := deriv_eval_one_eq_zero_of_nonneg Q hQ_one fun t ↦ by
      dsimp [Q]; rw [eval_rayScaleHom]; exact MvPolynomial.isSumSq_eval_nonneg hsos _
    have hσ_one : (rayScaleHom x σ_s).eval 1 = 0 := by rw [eval_rayScaleHom, one_smul, hσ0]
    have hσ_deriv := deriv_eval_one_eq_zero_of_nonneg (rayScaleHom x σ_s) hσ_one fun t ↦ by
      rw [eval_rayScaleHom]; exact MvPolynomial.isSumSq_eval_nonneg hσ _
    have hQ_eq : Q = (Polynomial.X ^ 2 - 1) + rayScaleHom x σ_s * rayScaleHom x s := by
      dsimp [Q]; rw [map_add, map_neg, map_mul, rayScaleHom_quadFormCBFPoly,
        show x ⬝ᵥ P *ᵥ x = 1 by linarith, Polynomial.C_1, one_mul]; ring
    rw [hQ_eq, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.derivative_mul] at hQ_deriv
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, hσ_one, hσ_deriv] at hQ_deriv
    norm_num at hQ_deriv

/-- Euclidean-space specialization of the ellipsoidal SOS containment criterion for
`quadCBFPoly`. -/
theorem forall_eval_nonneg_of_isSumSq_neg_quadCBFPoly_add_mul {ιx : Type*} [Fintype ιx]
    [DecidableEq ιx] {Ω : Matrix ιx ιx ℝ} {σ_s s : MvPolynomial ιx ℝ} (hσ : IsSumSq σ_s)
    (hsos : IsSumSq (-quadCBFPoly Ω + σ_s * s)) {x : EuclideanSpace ℝ ιx}
    (hx : 0 ≤ quadCBF Ω x) : 0 ≤ MvPolynomial.eval x.ofLp s :=
  forall_eval_nonneg_of_isSumSq_neg_quadFormCBFPoly_add_mul hσ hsos
    (by rw [← quadCBF_def]; exact hx)

private lemma semiAlgebraicSet_subset_quadForm {ιx : Type*} [Fintype ιx] {p : ℕ}
    {P : Matrix ιx ιx ℝ} {r σ_r : Fin p → MvPolynomial ιx ℝ} (hσr : ∀ j, IsSumSq (σ_r j))
    (hrSOS : IsSumSq (quadFormCBFPoly P - ∑ j, σ_r j * r j)) {x : EuclideanSpace ℝ ιx}
    (hx : x ∈ semiAlgebraicSet r) : 0 ≤ 1 - x.ofLp ⬝ᵥ P *ᵥ x.ofLp := by
  rw [mem_semiAlgebraicSet_iff] at hx; rw [← eval_quadFormCBFPoly]
  have hs := MvPolynomial.isSumSq_eval_nonneg hrSOS x.ofLp
  simp only [map_sub, map_sum, map_mul] at hs
  have hsum : 0 ≤ ∑ j : Fin p, MvPolynomial.eval x.ofLp (σ_r j) *
      MvPolynomial.eval x.ofLp (r j) := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (MvPolynomial.isSumSq_eval_nonneg (hσr j) x.ofLp) (hx j)
  linarith

section GeneralSOSProgram
variable {ιx ιu ιw : Type*} [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιw]

/-- Nonconvex sum-of-squares CBF/controller co-design feasibility predicate for general
semi-algebraic initial and safe sets. -/
def IsGeneralSOSFeasible {p q : ℕ} (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (r : Fin p → MvPolynomial ιx ℝ) (s : Fin q → MvPolynomial ιx ℝ) (Ω : Matrix ιx ιx ℝ)
    (Y : Matrix ιu ιx ℝ) (σ_b σ_w : MvPolynomial ιx ℝ) (σ_r : Fin p → MvPolynomial ιx ℝ)
    (σ_s : Fin q → MvPolynomial ιx ℝ) : Prop :=
  Ω.PosDef ∧ IsSumSq σ_b ∧ IsSumSq σ_w ∧ (∀ j, IsSumSq (σ_r j)) ∧ (∀ j, IsSumSq (σ_s j)) ∧
    IsSumSq (MvPolynomial.bind₁ (closedLoopNextStatePoly A B D (Y * Ω⁻¹)) (quadCBFPoly Ω) -
      MvPolynomial.rename Sum.inl σ_b * MvPolynomial.rename Sum.inl (quadCBFPoly Ω) -
      MvPolynomial.rename Sum.inl σ_w * unitBallPoly ιx ιw) ∧
    IsSumSq (quadCBFPoly Ω - ∑ j, σ_r j * r j) ∧ ∀ j, IsSumSq (-quadCBFPoly Ω + σ_s j * s j)
/-- Characterization of `IsGeneralSOSFeasible`. -/
@[simp, grind =] lemma isGeneralSOSFeasible_iff {p q : ℕ} {A : Matrix ιx ιx ℝ}
    {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {r : Fin p → MvPolynomial ιx ℝ}
    {s : Fin q → MvPolynomial ιx ℝ} {Ω : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ}
    {σ_b σ_w : MvPolynomial ιx ℝ} {σ_r : Fin p → MvPolynomial ιx ℝ}
    {σ_s : Fin q → MvPolynomial ιx ℝ} : IsGeneralSOSFeasible A B D r s Ω Y σ_b σ_w σ_r σ_s ↔
      Ω.PosDef ∧ IsSumSq σ_b ∧ IsSumSq σ_w ∧ (∀ j, IsSumSq (σ_r j)) ∧ (∀ j, IsSumSq (σ_s j)) ∧
        IsSumSq (MvPolynomial.bind₁ (closedLoopNextStatePoly A B D (Y * Ω⁻¹)) (quadCBFPoly Ω) -
          MvPolynomial.rename Sum.inl σ_b * MvPolynomial.rename Sum.inl (quadCBFPoly Ω) -
          MvPolynomial.rename Sum.inl σ_w * unitBallPoly ιx ιw) ∧
        IsSumSq (quadCBFPoly Ω - ∑ j, σ_r j * r j) ∧
        ∀ j, IsSumSq (-quadCBFPoly Ω + σ_s j * s j) := Iff.rfl

/-- **Soundness of the general SOS co-design program**: any feasible solution certifies
infinite-horizon safety from `semiAlgebraicSet r` into `semiAlgebraicSet s`. -/
theorem isRobustInfHorizonSafe_of_isGeneralSOSFeasible [DecidableEq ιu] [DecidableEq ιw]
    {p q : ℕ} {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {r : Fin p → MvPolynomial ιx ℝ} {s : Fin q → MvPolynomial ιx ℝ} {Ω : Matrix ιx ιx ℝ}
    {Y : Matrix ιu ιx ℝ} {σ_b σ_w : MvPolynomial ιx ℝ} {σ_r : Fin p → MvPolynomial ιx ℝ}
    {σ_s : Fin q → MvPolynomial ιx ℝ}
    (hFeas : IsGeneralSOSFeasible A B D r s Ω Y σ_b σ_w σ_r σ_s) :
    IsRobustInfHorizonSafe A B D (linearFeedback Ω Y)
      (semiAlgebraicSet r) (semiAlgebraicSet s) (unitBallSupport ιw) := by
  obtain ⟨_, hσb, hσw, hσr, hσs, hinvSOS, hinitSOS, hsafeSOS⟩ := hFeas
  have hI : semiAlgebraicSet r ⊆ Matrix.quadraticEllipsoid 0 Ω := fun x hx ↦ by
    rw [← setOf_nonneg_quadCBF_eq_quadraticEllipsoid Ω, Set.mem_ofPred_eq, quadCBF_def]
    exact semiAlgebraicSet_subset_quadForm hσr hinitSOS hx
  have hS : Matrix.quadraticEllipsoid 0 Ω ⊆ semiAlgebraicSet s := fun x hx j ↦ by
    rw [← setOf_nonneg_quadCBF_eq_quadraticEllipsoid Ω, Set.mem_ofPred_eq] at hx
    exact forall_eval_nonneg_of_isSumSq_neg_quadCBFPoly_add_mul (hσs j) (hsafeSOS j) hx
  have hstep : IsRobustInvariantStep A B D (linearFeedback Ω Y) Ω := by
    intro x hx w hw
    rw [← setOf_nonneg_quadCBF_eq_quadraticEllipsoid Ω, Set.mem_ofPred_eq] at hx ⊢
    rw [mem_unitBallSupport_iff] at hw
    have hxy := MvPolynomial.isSumSq_eval_nonneg hinvSOS (Sum.elim x.ofLp w.ofLp)
    have hnext : (fun i ↦ MvPolynomial.eval (Sum.elim x.ofLp w.ofLp)
          (closedLoopNextStatePoly A B D (Y * Ω⁻¹) i)) =
        (A.toEuclideanLin x + B.toEuclideanLin (linearFeedback Ω Y x) +
          D.toEuclideanLin w).ofLp := by
      ext i; rw [eval_closedLoopNextStatePoly]; simp [Matrix.add_mulVec, Matrix.mulVec_mulVec]
    rw [map_sub, map_sub, eval_bind₁, hnext, eval_quadCBFPoly, map_mul, map_mul,
      MvPolynomial.eval_rename, MvPolynomial.eval_rename, MvPolynomial.eval_rename,
      eval_unitBallPoly] at hxy
    have hcomp : (Sum.elim x.ofLp w.ofLp ∘ Sum.inl) = x.ofLp := rfl
    rw [hcomp, eval_quadCBFPoly] at hxy
    have h1 := mul_nonneg (MvPolynomial.isSumSq_eval_nonneg hσb x.ofLp) hx
    have h2 := mul_nonneg (MvPolynomial.isSumSq_eval_nonneg hσw x.ofLp) (sub_nonneg.mpr hw)
    linarith
  exact isRobustInfHorizonSafe_of_isRobustPositiveInvariantSet A B D (linearFeedback Ω Y)
    ((isRobustInvariantStep_iff_isRobustPositiveInvariantSet hS).mp hstep) hI

/-- Non-vacuity witness on `Fin 1`: `IsGeneralSOSFeasible` is jointly inhabited. -/
theorem exists_isGeneralSOSFeasible_finOne :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0; let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let D : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let r : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 1 - MvPolynomial.X 0 ^ 2
    let s : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 1 - MvPolynomial.X 0 ^ 2
    ∃ (Ω Y : Matrix (Fin 1) (Fin 1) ℝ) (σ_b σ_w : MvPolynomial (Fin 1) ℝ)
        (σ_r σ_s : Fin 1 → MvPolynomial (Fin 1) ℝ),
      IsGeneralSOSFeasible A B D r s Ω Y σ_b σ_w σ_r σ_s := by
  intro A B D r s
  refine ⟨1, 0, 0, MvPolynomial.C (1 / 4 : ℝ), fun _ ↦ 1, fun _ ↦ 1, Matrix.PosDef.one,
    IsSumSq.zero, ?_, fun _ ↦ IsSumSq.one, fun _ ↦ IsSumSq.one, ?_, ?_, fun _ ↦ ?_⟩
  · rw [show (MvPolynomial.C (1 / 4 : ℝ) : MvPolynomial (Fin 1) ℝ) =
        MvPolynomial.C (1 / 2 : ℝ) ^ 2 by rw [← map_pow]; norm_num]; exact (IsSquare.sq _).isSumSq
  · have hpoly : MvPolynomial.bind₁ (closedLoopNextStatePoly A B D (0 * (1 : Matrix (Fin 1)
          (Fin 1) ℝ)⁻¹)) (quadCBFPoly 1) -
        MvPolynomial.rename Sum.inl (0 : MvPolynomial (Fin 1) ℝ) *
          MvPolynomial.rename Sum.inl (quadCBFPoly 1) -
        MvPolynomial.rename Sum.inl (MvPolynomial.C (1 / 4 : ℝ)) * unitBallPoly (Fin 1) (Fin 1) =
        MvPolynomial.C (Real.sqrt (3 / 4)) ^ 2 := by
      rw [← map_pow, Real.sq_sqrt (by norm_num)]
      simp only [quadCBFPoly_eq_quadFormCBFPoly, quadFormCBFPoly_def, closedLoopNextStatePoly_def,
        unitBallPoly_def, inv_one, Fin.sum_univ_one, zero_add, A, B, D, Matrix.add_apply,
        Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, map_zero,
        zero_mul, sub_zero, MvPolynomial.rename_C, map_sub, map_one, map_mul,
        MvPolynomial.bind₁_X_right]
      have h14 : (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) ^ 2 =
          MvPolynomial.C (1 / 4 : ℝ) := by rw [← map_pow]; norm_num
      have h34 : (1 : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) - MvPolynomial.C (1 / 4 : ℝ) =
          MvPolynomial.C (3 / 4 : ℝ) := by rw [← map_one MvPolynomial.C, ← map_sub]; norm_num
      ring_nf; rw [h14, ← h34]; ring
    rw [hpoly]; exact (IsSquare.sq _).isSumSq
  · rw [show quadCBFPoly (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        ∑ j : Fin 1, (1 : MvPolynomial (Fin 1) ℝ) * r j = 0 by simp [quadCBFPoly_def, r]; ring]
    exact IsSumSq.zero
  · rw [show -quadCBFPoly (1 : Matrix (Fin 1) (Fin 1) ℝ) +
        (1 : MvPolynomial (Fin 1) ℝ) * s 0 = 0 by simp [quadCBFPoly_def, s]; ring]
    exact IsSumSq.zero
end GeneralSOSProgram

section Algorithm1
variable {ιx ιu ιw : Type*} [Fintype ιx] [Fintype ιu]

/-- Feasibility predicate for the initialization SDP of the iterative SOS algorithm. -/
def IsAlg1InitFeasible [DecidableEq ιx] [DecidableEq ιw] {p : ℕ} (A : Matrix ιx ιx ℝ)
    (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ) (r : Fin p → MvPolynomial ιx ℝ) (β lam : ℝ)
    (Ω R : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ) (σ_r : Fin p → MvPolynomial ιx ℝ) : Prop :=
  Ω.PosDef ∧ R.PosDef ∧ (∀ j, IsSumSq (σ_r j)) ∧ infHorizonInvarianceLMI A B D β lam Ω Y ≤ 0 ∧
    0 ≤ Matrix.fromBlocks R 1 1 Ω ∧ IsSumSq (quadFormCBFPoly R - ∑ j, σ_r j * r j)
/-- Characterization of `IsAlg1InitFeasible`. -/
@[simp, grind =] lemma isAlg1InitFeasible_iff [DecidableEq ιx] [DecidableEq ιw] {p : ℕ}
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {r : Fin p → MvPolynomial ιx ℝ}
    {β lam : ℝ} {Ω R : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ} {σ_r : Fin p → MvPolynomial ιx ℝ} :
    IsAlg1InitFeasible A B D r β lam Ω R Y σ_r ↔
      Ω.PosDef ∧ R.PosDef ∧ (∀ j, IsSumSq (σ_r j)) ∧
        infHorizonInvarianceLMI A B D β lam Ω Y ≤ 0 ∧ 0 ≤ Matrix.fromBlocks R 1 1 Ω ∧
        IsSumSq (quadFormCBFPoly R - ∑ j, σ_r j * r j) := Iff.rfl

/-- Soundness of the iterative SOS initialization SDP. -/
theorem isAlg1InitFeasible_sound [DecidableEq ιx] [DecidableEq ιu] [Fintype ιw] [DecidableEq ιw]
    {p : ℕ} {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {r : Fin p → MvPolynomial ιx ℝ} {β lam : ℝ} (hβ : 0 ≤ β) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    {Ω R : Matrix ιx ιx ℝ} {Y : Matrix ιu ιx ℝ} {σ_r : Fin p → MvPolynomial ιx ℝ}
    (hInit : IsAlg1InitFeasible A B D r β lam Ω R Y σ_r) :
    IsRobustInvariantStep A B D (linearFeedback Ω Y) Ω ∧
      semiAlgebraicSet r ⊆ Matrix.quadraticEllipsoid 0 Ω := by
  obtain ⟨hΩ, -, hσr, hLMI, hRΩ, hrSOS⟩ := hInit
  exact ⟨isRobustInvariantStep_of_infHorizonInvarianceLMI hΩ hLMI hβ hlam₀ hlam₁,
    Set.Subset.trans (fun x hx ↦ by
      rw [mem_ellipsoidalInitSet_iff]; exact semiAlgebraicSet_subset_quadForm hσr hrSOS hx)
      (ellipsoidalInitSet_zero_subset_quadraticEllipsoid_of_fromBlocks_nonneg hRΩ)⟩

private lemma quadFormCBFPoly_convex_comb (Ω₁ Ω₂ : Matrix ιx ιx ℝ) {a b : ℝ} (hab : a + b = 1) :
    quadFormCBFPoly (a • Ω₁ + b • Ω₂) = a • quadFormCBFPoly Ω₁ + b • quadFormCBFPoly Ω₂ := by
  have hone : (1 : MvPolynomial ιx ℝ) = MvPolynomial.C a + MvPolynomial.C b := by
    rw [← map_add, hab, map_one]
  simp only [quadFormCBFPoly_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    MvPolynomial.smul_eq_C_mul, map_add, map_mul, add_mul, mul_sub, mul_one,
    Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc]
  conv_lhs => rw [hone]
  ring

/-- For fixed `(β, lam)`, the initialization SDP constraint set is jointly convex in
`(Ω, R, Y, σ_r)`. -/
theorem convex_setOf_isAlg1InitFeasible [DecidableEq ιx] [DecidableEq ιw] {p : ℕ}
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ)
    (r : Fin p → MvPolynomial ιx ℝ) (β lam : ℝ) :
    Convex ℝ {v : Matrix ιx ιx ℝ × Matrix ιx ιx ℝ × Matrix ιu ιx ℝ ×
        (Fin p → MvPolynomial ιx ℝ) |
      IsAlg1InitFeasible A B D r β lam v.1 v.2.1 v.2.2.1 v.2.2.2} := by
  rintro ⟨Ω₁, R₁, Y₁, σ_r1⟩ ⟨hΩ₁, hR₁, hσr1, hLMI₁, hRΩ₁, hrSOS₁⟩
    ⟨Ω₂, R₂, Y₂, σ_r2⟩ ⟨hΩ₂, hR₂, hσr2, hLMI₂, hRΩ₂, hrSOS₂⟩ a b ha hb hab
  have hconeX := Optimization.SumOfSquares.convex_setOf_isSumSq ιx
  have hquad_aff := quadFormCBFPoly_convex_comb R₁ R₂ hab
  change IsAlg1InitFeasible A B D r β lam (a • Ω₁ + b • Ω₂) (a • R₁ + b • R₂)
    (a • Y₁ + b • Y₂) (a • σ_r1 + b • σ_r2)
  obtain rfl : a = 1 - b := by linarith
  refine ⟨TauCeti.convex_setOfPred_posDef hΩ₁ hΩ₂ ha hb hab,
    TauCeti.convex_setOfPred_posDef hR₁ hR₂ ha hb hab,
    fun j ↦ hconeX (hσr1 j) (hσr2 j) ha hb hab, ?_, ?_, ?_⟩
  · rw [show infHorizonInvarianceLMI A B D β lam ((1 - b) • Ω₁ + b • Ω₂)
          ((1 - b) • Y₁ + b • Y₂) =
        (1 - b) • infHorizonInvarianceLMI A B D β lam Ω₁ Y₁ +
          b • infHorizonInvarianceLMI A B D β lam Ω₂ Y₂ by
      ext ((i | i) | i) ((j | j) | j) <;> simp [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.transpose_add, Matrix.transpose_smul]; all_goals ring]
    exact Matrix.one_sub_smul_add_smul_le_zero hLMI₁ hLMI₂ ⟨hb, by linarith⟩
  · rw [show Matrix.fromBlocks ((1 - b) • R₁ + b • R₂) 1 1 ((1 - b) • Ω₁ + b • Ω₂) =
        (1 - b) • Matrix.fromBlocks R₁ 1 1 Ω₁ + b • Matrix.fromBlocks R₂ 1 1 Ω₂ by
      ext (i | i) (j | j) <;>
        simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; all_goals ring,
      Matrix.nonneg_iff_posSemidef]
    exact (hRΩ₁.posSemidef.smul ha).add (hRΩ₂.posSemidef.smul hb)
  · have hcomb : quadFormCBFPoly ((1 - b) • R₁ + b • R₂) -
          ∑ j, ((1 - b) • σ_r1 + b • σ_r2) j * r j =
        (1 - b) • (quadFormCBFPoly R₁ - ∑ j, σ_r1 j * r j) +
        b • (quadFormCBFPoly R₂ - ∑ j, σ_r2 j * r j) := by
      rw [hquad_aff]; simp only [Pi.add_apply, Pi.smul_apply, MvPolynomial.smul_eq_C_mul, add_mul,
        Finset.sum_add_distrib, mul_sub, Finset.mul_sum]; ring
    rw [hcomb]; exact hconeX hrSOS₁ hrSOS₂ ha hb hab

/-- Feasibility predicate for the controller-update subproblem of the iterative SOS algorithm. -/
def IsAlg1Step1Feasible [DecidableEq ιw] (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (D : Matrix ιx ιw ℝ) (β lam : ℝ) (Ω_prev : Matrix ιx ιx ℝ) (Y : Matrix ιu ιx ℝ) : Prop :=
  infHorizonInvarianceLMI A B D β lam Ω_prev Y ≤ 0
/-- Characterization of `IsAlg1Step1Feasible`. -/
@[simp, grind =] lemma isAlg1Step1Feasible_iff [DecidableEq ιw] {A : Matrix ιx ιx ℝ}
    {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {β lam : ℝ} {Ω_prev : Matrix ιx ιx ℝ}
    {Y : Matrix ιu ιx ℝ} : IsAlg1Step1Feasible A B D β lam Ω_prev Y ↔
      infHorizonInvarianceLMI A B D β lam Ω_prev Y ≤ 0 := Iff.rfl

/-- Soundness of the controller-update subproblem. -/
theorem isAlg1Step1Feasible_sound [DecidableEq ιx] [DecidableEq ιu] [Fintype ιw] [DecidableEq ιw]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {β lam : ℝ}
    {Ω_prev : Matrix ιx ιx ℝ} (hΩ : Ω_prev.PosDef) (hβ : 0 ≤ β) (hlam₀ : 0 ≤ lam)
    (hlam₁ : lam ≤ 1) {Y : Matrix ιu ιx ℝ} (h1 : IsAlg1Step1Feasible A B D β lam Ω_prev Y) :
    IsRobustInvariantStep A B D (linearFeedback Ω_prev Y) Ω_prev :=
  isRobustInvariantStep_of_infHorizonInvarianceLMI hΩ h1 hβ hlam₀ hlam₁

/-- For fixed `Ω_prev`, the controller-update LMI constraint set in `Y` is convex. -/
theorem convex_setOf_isAlg1Step1Feasible [DecidableEq ιw] (A : Matrix ιx ιx ℝ)
    (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ) (β lam : ℝ) (Ω_prev : Matrix ιx ιx ℝ) :
    Convex ℝ {Y : Matrix ιu ιx ℝ | IsAlg1Step1Feasible A B D β lam Ω_prev Y} := by
  intro Y₁ h₁ Y₂ h₂ a b ha hb hab
  change infHorizonInvarianceLMI A B D β lam Ω_prev (a • Y₁ + b • Y₂) ≤ 0
  obtain rfl : a = 1 - b := by linarith
  have hlin : infHorizonInvarianceLMI A B D β lam Ω_prev ((1 - b) • Y₁ + b • Y₂) =
      (1 - b) • infHorizonInvarianceLMI A B D β lam Ω_prev Y₁ +
        b • infHorizonInvarianceLMI A B D β lam Ω_prev Y₂ := by
    ext ((i | i) | i) ((j | j) | j) <;>
      simp [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.transpose_add, Matrix.transpose_smul] <;> ring
  rw [hlin]; exact Matrix.one_sub_smul_add_smul_le_zero h₁ h₂ ⟨hb, by linarith⟩

/-- Under the standing compactness assumption on the safe set `semiAlgebraicSet s`, any symmetric
matrix `Ω'` satisfying the SOS safe-set containment condition is automatically positive definite.
-/
theorem posDef_of_isSymm_isBounded_semiAlgebraicSet {q : ℕ}
    {s : Fin q → MvPolynomial ιx ℝ} {Ω' : Matrix ιx ιx ℝ} {σ_s : Fin q → MvPolynomial ιx ℝ}
    (hΩsym : Ω'.IsSymm) (hbdd : Bornology.IsBounded (semiAlgebraicSet s))
    (hσs : ∀ j, IsSumSq (σ_s j))
    (hsafe : ∀ j, IsSumSq (-quadFormCBFPoly Ω' + σ_s j * s j)) :
    Ω'.PosDef := by
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hΩsym, fun v hv ↦ ?_⟩
  by_contra! hle
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hquad : ∀ t : ℝ, (t • v) ⬝ᵥ Ω' *ᵥ (t • v) = t ^ 2 * (v ⬝ᵥ Ω' *ᵥ v) := fun t ↦ by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  have hmem : ∀ t : ℝ, WithLp.toLp 2 (t • v) ∈ semiAlgebraicSet s := fun t j ↦
    forall_eval_nonneg_of_isSumSq_neg_quadFormCBFPoly_add_mul (hσs j) (hsafe j) (by
      rw [hquad]; simp only [star_trivial] at hle; nlinarith [sq_nonneg t])
  let x : EuclideanSpace ℝ ιx := WithLp.toLp 2 v
  have hx0 : x ≠ 0 := fun hx ↦ hv (congrArg WithLp.ofLp hx)
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let t : ℝ := (|R| + 1) / ‖x‖
  have ht_nonneg : 0 ≤ t := div_nonneg (by positivity) hnx.le
  have hnorm_le : ‖t • x‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (hmem t)
  rw [norm_smul, Real.norm_of_nonneg ht_nonneg, div_mul_cancel₀ _ hnx.ne'] at hnorm_le
  linarith [le_abs_self R]

/-- Feasibility predicate for the CBF-update subproblem under fixed feedback `K`. -/
def IsAlg1Step2Feasible [Fintype ιw] {p q : ℕ} (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (D : Matrix ιx ιw ℝ) (r : Fin p → MvPolynomial ιx ℝ) (s : Fin q → MvPolynomial ιx ℝ)
    (K : Matrix ιu ιx ℝ) (Ω' : Matrix ιx ιx ℝ) (σ_b σ_w : MvPolynomial ιx ℝ)
    (σ_r : Fin p → MvPolynomial ιx ℝ) (σ_s : Fin q → MvPolynomial ιx ℝ) : Prop :=
  Ω'.PosDef ∧ IsSumSq σ_b ∧ IsSumSq σ_w ∧ (∀ j, IsSumSq (σ_r j)) ∧ (∀ j, IsSumSq (σ_s j)) ∧
    IsSumSq (MvPolynomial.bind₁ (closedLoopNextStatePoly A B D K) (quadFormCBFPoly Ω') -
      MvPolynomial.rename Sum.inl σ_b * MvPolynomial.rename Sum.inl (quadFormCBFPoly Ω') -
      MvPolynomial.rename Sum.inl σ_w * unitBallPoly ιx ιw) ∧
    IsSumSq (quadFormCBFPoly Ω' - ∑ j, σ_r j * r j) ∧
    ∀ j, IsSumSq (-quadFormCBFPoly Ω' + σ_s j * s j)
/-- Characterization of `IsAlg1Step2Feasible`. -/
@[simp, grind =] lemma isAlg1Step2Feasible_iff [Fintype ιw] {p q : ℕ} {A : Matrix ιx ιx ℝ}
    {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ} {r : Fin p → MvPolynomial ιx ℝ}
    {s : Fin q → MvPolynomial ιx ℝ} {K : Matrix ιu ιx ℝ} {Ω' : Matrix ιx ιx ℝ}
    {σ_b σ_w : MvPolynomial ιx ℝ} {σ_r : Fin p → MvPolynomial ιx ℝ}
    {σ_s : Fin q → MvPolynomial ιx ℝ} : IsAlg1Step2Feasible A B D r s K Ω' σ_b σ_w σ_r σ_s ↔
      Ω'.PosDef ∧ IsSumSq σ_b ∧ IsSumSq σ_w ∧ (∀ j, IsSumSq (σ_r j)) ∧ (∀ j, IsSumSq (σ_s j)) ∧
        IsSumSq (MvPolynomial.bind₁ (closedLoopNextStatePoly A B D K) (quadFormCBFPoly Ω') -
          MvPolynomial.rename Sum.inl σ_b * MvPolynomial.rename Sum.inl (quadFormCBFPoly Ω') -
          MvPolynomial.rename Sum.inl σ_w * unitBallPoly ιx ιw) ∧
        IsSumSq (quadFormCBFPoly Ω' - ∑ j, σ_r j * r j) ∧
        ∀ j, IsSumSq (-quadFormCBFPoly Ω' + σ_s j * s j) := Iff.rfl

/-- Soundness of the CBF-update subproblem: `Ω_k = Ω'⁻¹` and `Y_k = (Y_prev * Ω_prev⁻¹) * Ω_k`
satisfy `IsGeneralSOSFeasible` and certify `IsRobustInfHorizonSafe`. -/
theorem isAlg1Step2Feasible_sound [DecidableEq ιx] [DecidableEq ιu] [Fintype ιw] [DecidableEq ιw]
    {p q : ℕ} {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {D : Matrix ιx ιw ℝ}
    {r : Fin p → MvPolynomial ιx ℝ} {s : Fin q → MvPolynomial ιx ℝ} (Ω_prev : Matrix ιx ιx ℝ)
    (Y_prev : Matrix ιu ιx ℝ) {Ω' : Matrix ιx ιx ℝ} {σ_b σ_w : MvPolynomial ιx ℝ}
    {σ_r : Fin p → MvPolynomial ιx ℝ} {σ_s : Fin q → MvPolynomial ιx ℝ}
    (h2 : IsAlg1Step2Feasible A B D r s (Y_prev * Ω_prev⁻¹) Ω' σ_b σ_w σ_r σ_s) :
    let Ω_k := Ω'⁻¹; let Y_k := Y_prev * Ω_prev⁻¹ * Ω_k
    IsGeneralSOSFeasible A B D r s Ω_k Y_k σ_b σ_w σ_r σ_s ∧
      linearFeedback Ω_k Y_k = linearFeedback Ω_prev Y_prev ∧
      IsRobustInfHorizonSafe A B D (linearFeedback Ω_prev Y_prev)
        (semiAlgebraicSet r) (semiAlgebraicSet s) (unitBallSupport ιw) := by
  obtain ⟨hΩ', hσb, hσw, hσr, hσs, hinv, hinit, hsafe⟩ := h2
  let _ : Invertible Ω' := hΩ'.isUnit.invertible
  have hinv_eq : (Ω'⁻¹)⁻¹ = Ω' := Matrix.inv_inv_of_invertible Ω'
  have hK_eq : (Y_prev * Ω_prev⁻¹ * Ω'⁻¹) * (Ω'⁻¹)⁻¹ = Y_prev * Ω_prev⁻¹ := by
    rw [hinv_eq, Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  have hpoly_eq : quadCBFPoly Ω'⁻¹ = quadFormCBFPoly Ω' := by
    rw [quadCBFPoly_eq_quadFormCBFPoly, hinv_eq]
  have hGen : IsGeneralSOSFeasible A B D r s Ω'⁻¹ (Y_prev * Ω_prev⁻¹ * Ω'⁻¹) σ_b σ_w σ_r σ_s :=
    ⟨hΩ'.inv, hσb, hσw, hσr, hσs, by rwa [hK_eq, hpoly_eq], by rwa [hpoly_eq],
      by rwa [hpoly_eq]⟩
  have hfb : linearFeedback Ω'⁻¹ (Y_prev * Ω_prev⁻¹ * Ω'⁻¹) = linearFeedback Ω_prev Y_prev := by
    funext x; rw [linearFeedback_def, linearFeedback_def, hK_eq]
  exact ⟨hGen, hfb, hfb ▸ isRobustInfHorizonSafe_of_isGeneralSOSFeasible hGen⟩

/-- For fixed `σ_b`, the CBF-update constraint set is jointly convex in `(Ω', σ_w, σ_r, σ_s)`. -/
theorem convex_setOf_isAlg1Step2Feasible [Fintype ιw] {p q : ℕ} (A : Matrix ιx ιx ℝ)
    (B : Matrix ιx ιu ℝ) (D : Matrix ιx ιw ℝ) (r : Fin p → MvPolynomial ιx ℝ)
    (s : Fin q → MvPolynomial ιx ℝ) (K : Matrix ιu ιx ℝ) (σ_b : MvPolynomial ιx ℝ) :
    Convex ℝ {v : Matrix ιx ιx ℝ × MvPolynomial ιx ℝ ×
        (Fin p → MvPolynomial ιx ℝ) × (Fin q → MvPolynomial ιx ℝ) |
      IsAlg1Step2Feasible A B D r s K v.1 σ_b v.2.1 v.2.2.1 v.2.2.2} := by
  rintro ⟨Ω₁, σ_w1, σ_r1, σ_s1⟩ ⟨hΩ₁, hσb, hσw1, hσr1, hσs1, hinv1, hinit1, hsafe1⟩
    ⟨Ω₂, σ_w2, σ_r2, σ_s2⟩ ⟨hΩ₂, _, hσw2, hσr2, hσs2, hinv2, hinit2, hsafe2⟩ a b ha hb hab
  have hcone := Optimization.SumOfSquares.convex_setOf_isSumSq (ιx ⊕ ιw)
  have hconeX := Optimization.SumOfSquares.convex_setOf_isSumSq ιx
  have hquad_aff := quadFormCBFPoly_convex_comb Ω₁ Ω₂ hab
  change IsAlg1Step2Feasible A B D r s K (a • Ω₁ + b • Ω₂) σ_b (a • σ_w1 + b • σ_w2)
    (a • σ_r1 + b • σ_r2) (a • σ_s1 + b • σ_s2)
  refine ⟨TauCeti.convex_setOfPred_posDef hΩ₁ hΩ₂ ha hb hab, hσb, hconeX hσw1 hσw2 ha hb hab,
    fun j ↦ hconeX (hσr1 j) (hσr2 j) ha hb hab, fun j ↦ hconeX (hσs1 j) (hσs2 j) ha hb hab,
    ?_, ?_, fun j ↦ ?_⟩
  · have hcomb : MvPolynomial.bind₁ (closedLoopNextStatePoly A B D K)
          (quadFormCBFPoly (a • Ω₁ + b • Ω₂)) -
        MvPolynomial.rename Sum.inl σ_b *
          MvPolynomial.rename Sum.inl (quadFormCBFPoly (a • Ω₁ + b • Ω₂)) -
        MvPolynomial.rename Sum.inl (a • σ_w1 + b • σ_w2) * unitBallPoly ιx ιw =
        a • (MvPolynomial.bind₁ (closedLoopNextStatePoly A B D K) (quadFormCBFPoly Ω₁) -
          MvPolynomial.rename Sum.inl σ_b * MvPolynomial.rename Sum.inl (quadFormCBFPoly Ω₁) -
          MvPolynomial.rename Sum.inl σ_w1 * unitBallPoly ιx ιw) +
        b • (MvPolynomial.bind₁ (closedLoopNextStatePoly A B D K) (quadFormCBFPoly Ω₂) -
          MvPolynomial.rename Sum.inl σ_b * MvPolynomial.rename Sum.inl (quadFormCBFPoly Ω₂) -
          MvPolynomial.rename Sum.inl σ_w2 * unitBallPoly ιx ιw) := by
      rw [hquad_aff, map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_add,
        map_smul, map_smul]; simp only [MvPolynomial.smul_eq_C_mul]; ring
    rw [hcomb]; exact hcone hinv1 hinv2 ha hb hab
  · have hcomb : quadFormCBFPoly (a • Ω₁ + b • Ω₂) - ∑ j, (a • σ_r1 + b • σ_r2) j * r j =
        a • (quadFormCBFPoly Ω₁ - ∑ j, σ_r1 j * r j) +
        b • (quadFormCBFPoly Ω₂ - ∑ j, σ_r2 j * r j) := by
      rw [hquad_aff]; simp only [Pi.add_apply, Pi.smul_apply, MvPolynomial.smul_eq_C_mul, mul_sub,
        add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]; ring
    rw [hcomb]; exact hconeX hinit1 hinit2 ha hb hab
  · have hcomb : -quadFormCBFPoly (a • Ω₁ + b • Ω₂) + (a • σ_s1 + b • σ_s2) j * s j =
        a • (-quadFormCBFPoly Ω₁ + σ_s1 j * s j) + b • (-quadFormCBFPoly Ω₂ + σ_s2 j * s j) := by
      rw [hquad_aff]; simp only [Pi.add_apply, Pi.smul_apply, MvPolynomial.smul_eq_C_mul]; ring
    rw [hcomb]; exact hconeX (hsafe1 j) (hsafe2 j) ha hb hab
end Algorithm1
end GeneralSafetyAndSOS

/-! ### 3. Numerical Examples and SDP Non-Vacuity -/
section NumericalExamples
/-- Inverted pendulum linearized state matrix. -/
def pendulumA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, (1 / 100 : ℝ)], ![(1 / 100 : ℝ), 1]]
/-- Inverted pendulum control input matrix. -/
def pendulumB : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![(1 / 100 : ℝ)]]
/-- Inverted pendulum disturbance input matrix. -/
def pendulumD : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- Inverted pendulum diagonal disturbance covariance `diag(0.0075^2, 0.05^2)`. -/
def pendulumSigma : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(3 / 400 : ℝ) ^ 2, (1 / 20 : ℝ) ^ 2]
/-- Inverted pendulum polytopic safe-set coefficients for `[-π/6, π/6] × [-π/6, π/6]`. -/
def pendulumSafeCoeffs : Fin 4 → Fin 2 → ℝ := ![Pi.single 0 (-(6 / Real.pi)),
  Pi.single 0 (6 / Real.pi), Pi.single 1 (-(6 / Real.pi)), Pi.single 1 (6 / Real.pi)]
/-- Inverted pendulum horizon length `100`. -/
def pendulumT : ℕ := 100
/-- Inverted pendulum CBF decay parameter `0.8`. -/
def pendulumBeta : ℝ := 4 / 5
/-- Inverted pendulum drift offset `0`. -/
def pendulumDelta : ℝ := 0
/-- Definitional equality for `pendulumA`. -/
theorem pendulumA_def :
    pendulumA = Matrix.of ![![1, (1 / 100 : ℝ)], ![(1 / 100 : ℝ), 1]] := rfl
/-- Definitional equality for `pendulumB`. -/
theorem pendulumB_def : pendulumB = Matrix.of ![![0], ![(1 / 100 : ℝ)]] := rfl
/-- Definitional equality for `pendulumD`. -/
theorem pendulumD_def : pendulumD = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
/-- Definitional equality for `pendulumSigma`. -/
theorem pendulumSigma_def :
    pendulumSigma = Matrix.diagonal ![(3 / 400 : ℝ) ^ 2, (1 / 20 : ℝ) ^ 2] := rfl
/-- Definitional equality for `pendulumSafeCoeffs`. -/
theorem pendulumSafeCoeffs_def : pendulumSafeCoeffs = ![Pi.single 0 (-(6 / Real.pi)),
    Pi.single 0 (6 / Real.pi), Pi.single 1 (-(6 / Real.pi)), Pi.single 1 (6 / Real.pi)] := rfl
/-- Definitional equality for `pendulumBeta`. -/
theorem pendulumBeta_def : pendulumBeta = 4 / 5 := rfl
/-- Definitional equality for `pendulumDelta`. -/
theorem pendulumDelta_def : pendulumDelta = 0 := rfl
/-- `pendulumSigma` is positive definite. -/
theorem pendulumSigma_posDef : pendulumSigma.PosDef := by
  rw [pendulumSigma, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
/-- `polytopicSafeSet pendulumSafeCoeffs` equals `[-π/6, π/6] × [-π/6, π/6]`. -/
theorem mem_polytopicSafeSet_pendulumSafeCoeffs_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ polytopicSafeSet pendulumSafeCoeffs ↔
      |x.ofLp 0| ≤ Real.pi / 6 ∧ |x.ofLp 1| ≤ Real.pi / 6 := by
  rw [mem_polytopicSafeSet_iff, abs_le, abs_le]
  have hm : ∀ u : ℝ, (6 / Real.pi) * u ≤ 1 ↔ u ≤ Real.pi / 6 := fun u ↦ by
    rw [← le_div_iff₀' (div_pos (by norm_num) Real.pi_pos), one_div_div]
  refine ⟨fun h ↦ ?_, fun ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ j ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp [pendulumSafeCoeffs, dotProduct, Fin.sum_univ_two] at h0 h1 h2 h3
    exact ⟨⟨by linarith [(hm (-x.ofLp 0)).mp (by linarith)], (hm (x.ofLp 0)).mp (by linarith)⟩,
      ⟨by linarith [(hm (-x.ofLp 1)).mp (by linarith)], (hm (x.ofLp 1)).mp (by linarith)⟩⟩
  · fin_cases j <;> simp [pendulumSafeCoeffs, dotProduct, Fin.sum_univ_two]
    · linarith [(hm (x.ofLp 0)).mpr h0u]
    · linarith [(hm (-x.ofLp 0)).mpr (by linarith)]
    · linarith [(hm (x.ofLp 1)).mpr h1u]
    · linarith [(hm (-x.ofLp 1)).mpr (by linarith)]

/-- Double-integrator state matrix. -/
def doubleIntegratorA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 10 : ℝ), (13 / 20 : ℝ)], ![0, (51 / 50 : ℝ)]]
/-- Double-integrator control input matrix. -/
def doubleIntegratorB : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)], ![(1 / 2 : ℝ)]]
/-- Double-integrator disturbance input matrix `0.01 • I₂`. -/
def doubleIntegratorD : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • 1
/-- Double-integrator polytopic safe-set coefficients for `[-2, 2] × [-2, 2]`. -/
def doubleIntegratorSafeCoeffs : Fin 4 → Fin 2 → ℝ := ![Pi.single 0 (-(1 / 2 : ℝ)),
  Pi.single 0 (1 / 2 : ℝ), Pi.single 1 (-(1 / 2 : ℝ)), Pi.single 1 (1 / 2 : ℝ)]
/-- Double-integrator nominal feedback controller `u_nom(x) = [0, 50] x`. -/
def doubleIntegratorUNom (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![50 * x.ofLp 1]
/-- Double-integrator CBF decay rate `0.4`. -/
def doubleIntegratorBeta : ℝ := 2 / 5
/-- Double-integrator S-procedure multiplier `0.05`. -/
def doubleIntegratorLam : ℝ := 1 / 20
/-- `polytopicSafeSet doubleIntegratorSafeCoeffs` equals `[-2, 2] × [-2, 2]`. -/
theorem mem_polytopicSafeSet_doubleIntegratorSafeCoeffs_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ polytopicSafeSet doubleIntegratorSafeCoeffs ↔ |x.ofLp 0| ≤ 2 ∧ |x.ofLp 1| ≤ 2 := by
  rw [mem_polytopicSafeSet_iff, abs_le, abs_le]
  refine ⟨fun h ↦ ?_, fun ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ j ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp [doubleIntegratorSafeCoeffs, dotProduct, Fin.sum_univ_two] at h0 h1 h2 h3
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · fin_cases j <;> simp [doubleIntegratorSafeCoeffs, dotProduct, Fin.sum_univ_two] <;> linarith

/-- **Double-integrator infinite-horizon feasibility witness**: `Ω = 4 • 1`, `Y = [[-4/5, -34/5]]`,
`R = 1` satisfies `IsInfHorizonFeasible` and certifies `IsRobustInfHorizonSafe` on `[-2, 2]²`
under unit-ball disturbances. -/
theorem doubleIntegrator_feasible_witness :
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
    let Y : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![-(4 / 5 : ℝ), -(34 / 5 : ℝ)]]
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    IsInfHorizonFeasible doubleIntegratorA doubleIntegratorB doubleIntegratorD R
        doubleIntegratorSafeCoeffs doubleIntegratorBeta doubleIntegratorLam Ω Y ∧
      IsRobustInfHorizonSafe doubleIntegratorA doubleIntegratorB doubleIntegratorD
        (linearFeedback Ω Y) (ellipsoidalInitSet R 0)
        (polytopicSafeSet doubleIntegratorSafeCoeffs) (unitBallSupport (Fin 2)) := by
  intro Ω Y R; have hΩ : Ω.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hFeas : IsInfHorizonFeasible doubleIntegratorA doubleIntegratorB doubleIntegratorD R
      doubleIntegratorSafeCoeffs doubleIntegratorBeta doubleIntegratorLam Ω Y := by
    refine ⟨hΩ, ?_, ?_, fun j ↦ ?_⟩
    · rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
      refine ⟨infHorizonInvarianceLMI_isSymm doubleIntegratorA doubleIntegratorB doubleIntegratorD
          doubleIntegratorBeta doubleIntegratorLam (hΩ.isHermitian.isSymm) Y, fun v ↦ ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
        infHorizonInvarianceLMI_inl_inl_inl_inl, infHorizonInvarianceLMI_inl_inl_inl_inr,
        infHorizonInvarianceLMI_inl_inr_inl_inl, infHorizonInvarianceLMI_inl_inr_inl_inr,
        infHorizonInvarianceLMI_inl_inl_inr, infHorizonInvarianceLMI_inl_inr_inr,
        infHorizonInvarianceLMI_inr_inl_inl, infHorizonInvarianceLMI_inr_inl_inr,
        infHorizonInvarianceLMI_inr_inr, doubleIntegratorA, doubleIntegratorB, doubleIntegratorD,
        doubleIntegratorBeta, doubleIntegratorLam, Ω, Y, Matrix.add_apply, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply,
        Fin.sum_univ_one]; norm_num
      nlinarith [sq_nonneg (v (.inl (.inr 0)) - (1 / 5 : ℝ) * v (.inr 0)),
        sq_nonneg (v (.inl (.inr 1)) - (1 / 5 : ℝ) * v (.inr 1)),
        sq_nonneg (v (.inl (.inl 0)) + (2 / 11 : ℝ) * v (.inr 1)),
        sq_nonneg (v (.inl (.inl 1)) + (4 / 11 : ℝ) * v (.inr 0) - (17 / 55 : ℝ) * v (.inr 1)),
        sq_nonneg (v (.inr 0) + v (.inr 1)), sq_nonneg (v (.inr 0)), sq_nonneg (v (.inr 1))]
    · rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by ext (i | i) (j | j) <;>
          simp [R, Ω, Matrix.one_apply, eq_comm]), fun v ↦ ?_⟩
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, R, Ω, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; norm_num
      nlinarith [sq_nonneg (v (.inl 0) + v (.inr 0)), sq_nonneg (v (.inl 1) + v (.inr 1)),
        sq_nonneg (v (.inr 0)), sq_nonneg (v (.inr 1))]
    · fin_cases j <;> simp [doubleIntegratorSafeCoeffs, Ω, dotProduct, Fin.sum_univ_two] <;>
        norm_num
  exact ⟨hFeas, (convex_design_infHorizon_robust (by norm_num [doubleIntegratorBeta])
    (by norm_num [doubleIntegratorLam]) (by norm_num [doubleIntegratorLam]) hFeas).2.2.2⟩

/-- At every state `x`, `linearFeedback ((4 : ℝ) • 1) [[-4/5, -34/5]] x` for the double
integrator is feasible for both `IsSafetyFilterFeasible` and `IsSafetyFilterLMI`. -/
theorem doubleIntegrator_safetyFilter_feasible (x : EuclideanSpace ℝ (Fin 2)) :
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
    let Y : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![-(4 / 5 : ℝ), -(34 / 5 : ℝ)]]
    let u := linearFeedback Ω Y x
    IsSafetyFilterFeasible doubleIntegratorA doubleIntegratorB doubleIntegratorD Ω
        doubleIntegratorBeta x u ∧
      ∃ lam gam : ℝ, IsSafetyFilterLMI doubleIntegratorA doubleIntegratorB doubleIntegratorD
        Ω doubleIntegratorBeta x u lam gam := by
  intro Ω Y u; obtain ⟨hFeas, -⟩ := doubleIntegrator_feasible_witness
  have hdec := isGlobalCBFDecay_of_infHorizonInvarianceLMI hFeas.1 hFeas.2.1
    (by norm_num [doubleIntegratorLam]) (by norm_num [doubleIntegratorLam, doubleIntegratorBeta])
  have hsff : IsSafetyFilterFeasible doubleIntegratorA doubleIntegratorB doubleIntegratorD Ω
      doubleIntegratorBeta x u := fun w hw ↦ by have h1 := hdec x w hw; linarith
  exact ⟨hsff, (isSafetyFilterFeasible_iff_exists_lmi hFeas.1 doubleIntegratorBeta x u).mp hsff⟩
end NumericalExamples
end Papers.arxiv_2505_08559
end
