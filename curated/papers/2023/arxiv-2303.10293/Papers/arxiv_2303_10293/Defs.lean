module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Panagiotis Tsiotras,
   "Covariance Steering for Systems Subject to Unknown Parameters", arXiv:2303.10293 (v1),
   https://arxiv.org/abs/2303.10293. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.Stochastic.MomentChance.MeanCovariance
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Basic

/-!
# Definitions for Covariance Steering Subject to Unknown Parameters

Core mathematical structures, stochastic dynamics, affine feedback policies, chance constraints,
quadratic running costs, and stochastic feasibility for finite-horizon optimal covariance steering
with time-invariant parametric uncertainties and additive noise.

## Main declarations

- `Papers.arxiv_2303_10293.LinearParametricDynamics`,
  `Papers.arxiv_2303_10293.LinearParametricDynamics.realizedA`,
  `Papers.arxiv_2303_10293.LinearParametricDynamics.realizedB`,
  `Papers.arxiv_2303_10293.LinearParametricDynamics.realizedD`,
  `Papers.arxiv_2303_10293.LinearParametricDynamics.openLoopStep`: discrete-time linear system
  with nominal matrices $(\bar{A}, \bar{B}, \bar{D})$ and parametric perturbations
  $(\tilde{A}_j, \tilde{B}_j, \tilde{D}_j)_{j=1}^{n_p}$.
- `Papers.arxiv_2303_10293.AffineParametricDynamics`,
  `Papers.arxiv_2303_10293.AffineParametricDynamics.toAugmentedLinear`,
  `Papers.arxiv_2303_10293.AffineParametricDynamics.toAugmentedLinear_openLoopStep`:
  discrete-time affine parametric dynamics with constant drift $\bar{d} \in \mathbb{R}^{n_x}$ and
  its exact homogeneous-coordinate embedding into `LinearParametricDynamics`.
- `Papers.arxiv_2303_10293.AffineFeedbackPolicy`,
  `Papers.arxiv_2303_10293.PolicyVec`,
  `Papers.arxiv_2303_10293.policyEquivEuclidean`: affine state-feedback policy
  $u_k = L_k x_k + v_k$ and its canonical Euclidean coordinate representation.
- `Papers.arxiv_2303_10293.LinearChanceConstraints`,
  `Papers.arxiv_2303_10293.QuadraticStageCost`,
  `Papers.arxiv_2303_10293.CovarianceSteeringProblem`,
  `Papers.arxiv_2303_10293.CovarianceSteeringProblem.IsRegular`: linear chance constraints,
  quadratic stage cost weights, and boundary mean/covariance problem formulation.
- `Papers.arxiv_2303_10293.StochasticSteeringEnsemble`,
  `Papers.arxiv_2303_10293.IsWellPosedEnsemble`,
  `Papers.arxiv_2303_10293.openLoopState`,
  `Papers.arxiv_2303_10293.closedLoopState`,
  `Papers.arxiv_2303_10293.closedLoopControl`,
  `Papers.arxiv_2303_10293.stochasticCost`,
  `Papers.arxiv_2303_10293.IsStochasticFeasible`: probability space, mutually independent
  random variables $(x_0, w, p)$, expected quadratic cost, and stochastic feasibility.

## Source correspondence

Formalizes `single_column.tex` (`arXiv:2303.10293v1`):
- Equations (1)–(3): `LinearParametricDynamics`, `realizedA`,
  `realizedB`, `realizedD`, `openLoopStep`, `openLoopState`.
- Equations (6)–(9) and Problem (10): `LinearChanceConstraints`,
  `QuadraticStageCost`, `CovarianceSteeringProblem`, `stochasticCost`, `IsStochasticFeasible`.
- Equations (11)–(12): `AffineFeedbackPolicy`, `closedLoopState`,
  `closedLoopControl`.
- Equation (26): `AffineParametricDynamics`, `AffineParametricDynamics.toAugmentedLinear`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for source discrepancies in Section 3.2
and Appendix C).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2303_10293

/-! ### 1. Linear Parametric Dynamics and Open-Loop Trajectories -/

/-- Discrete-time linear system subject to constant unknown parameters $p_1, \dots, p_{n_p}$
entering multiplicatively in state, input, and disturbance matrices alongside nominal matrices
$(\bar{A}, \bar{B}, \bar{D})$. -/
@[ext]
structure LinearParametricDynamics (nx nu nw np : ℕ) where
  /-- Nominal state transition matrix $\bar{A} \in \mathbb{R}^{n_x \times n_x}$. -/
  aBar : Matrix (Fin nx) (Fin nx) ℝ
  /-- Nominal input matrix $\bar{B} \in \mathbb{R}^{n_x \times n_u}$. -/
  bBar : Matrix (Fin nx) (Fin nu) ℝ
  /-- Nominal disturbance matrix $\bar{D} \in \mathbb{R}^{n_x \times n_w}$. -/
  dBar : Matrix (Fin nx) (Fin nw) ℝ
  /-- Parametric state sensitivity matrices $\tilde{A}_j \in \mathbb{R}^{n_x \times n_x}$. -/
  aTilde : Fin np → Matrix (Fin nx) (Fin nx) ℝ
  /-- Parametric input sensitivity matrices $\tilde{B}_j \in \mathbb{R}^{n_x \times n_u}$. -/
  bTilde : Fin np → Matrix (Fin nx) (Fin nu) ℝ
  /-- Parametric disturbance sensitivity matrices $\tilde{D}_j \in \mathbb{R}^{n_x \times n_w}$. -/
  dTilde : Fin np → Matrix (Fin nx) (Fin nw) ℝ

namespace LinearParametricDynamics

variable {nx nu nw np : ℕ}

/-- Realized state transition matrix $A(p) = \bar{A} + \sum_{j=1}^{n_p} p_j \tilde{A}_j$. -/
def realizedA (dyn : LinearParametricDynamics nx nu nw np) (p : Fin np → ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  dyn.aBar + ∑ j : Fin np, p j • dyn.aTilde j

/-- Definitional unfolding of `realizedA`. -/
theorem realizedA_def (dyn : LinearParametricDynamics nx nu nw np) (p : Fin np → ℝ) :
    dyn.realizedA p = dyn.aBar + ∑ j : Fin np, p j • dyn.aTilde j := by rfl

/-- Realized input matrix $B(p) = \bar{B} + \sum_{j=1}^{n_p} p_j \tilde{B}_j$. -/
def realizedB (dyn : LinearParametricDynamics nx nu nw np) (p : Fin np → ℝ) :
    Matrix (Fin nx) (Fin nu) ℝ :=
  dyn.bBar + ∑ j : Fin np, p j • dyn.bTilde j

/-- Definitional unfolding of `realizedB`. -/
theorem realizedB_def (dyn : LinearParametricDynamics nx nu nw np) (p : Fin np → ℝ) :
    dyn.realizedB p = dyn.bBar + ∑ j : Fin np, p j • dyn.bTilde j := by rfl

/-- Realized disturbance matrix $D(p) = \bar{D} + \sum_{j=1}^{n_p} p_j \tilde{D}_j$. -/
def realizedD (dyn : LinearParametricDynamics nx nu nw np) (p : Fin np → ℝ) :
    Matrix (Fin nx) (Fin nw) ℝ :=
  dyn.dBar + ∑ j : Fin np, p j • dyn.dTilde j

/-- Definitional unfolding of `realizedD`. -/
theorem realizedD_def (dyn : LinearParametricDynamics nx nu nw np) (p : Fin np → ℝ) :
    dyn.realizedD p = dyn.dBar + ∑ j : Fin np, p j • dyn.dTilde j := by rfl

@[simp, grind =]
theorem realizedA_zero (dyn : LinearParametricDynamics nx nu nw np) :
    dyn.realizedA 0 = dyn.aBar := by
  rw [dyn.realizedA_def]; simp

@[simp, grind =]
theorem realizedB_zero (dyn : LinearParametricDynamics nx nu nw np) :
    dyn.realizedB 0 = dyn.bBar := by
  rw [dyn.realizedB_def]; simp

@[simp, grind =]
theorem realizedD_zero (dyn : LinearParametricDynamics nx nu nw np) :
    dyn.realizedD 0 = dyn.dBar := by
  rw [dyn.realizedD_def]; simp

/-- Single-step open-loop state transition $x_{k+1} = A(p) x_k + B(p) u_k + D(p) w_k$. -/
def openLoopStep (dyn : LinearParametricDynamics nx nu nw np) (p : Fin np → ℝ)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (w : Fin nw → ℝ) : Fin nx → ℝ :=
  dyn.realizedA p *ᵥ x + dyn.realizedB p *ᵥ u + dyn.realizedD p *ᵥ w

/-- Definitional unfolding of `openLoopStep`. -/
theorem openLoopStep_def (dyn : LinearParametricDynamics nx nu nw np) (p : Fin np → ℝ)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (w : Fin nw → ℝ) :
    dyn.openLoopStep p x u w =
      dyn.realizedA p *ᵥ x + dyn.realizedB p *ᵥ u + dyn.realizedD p *ᵥ w := by rfl

end LinearParametricDynamics

/-- Discrete-time affine parametric dynamics extending `LinearParametricDynamics` with a constant
drift vector $\bar{d} \in \mathbb{R}^{n_x}$. -/
@[ext]
structure AffineParametricDynamics (nx nu nw np : ℕ) extends
    LinearParametricDynamics nx nu nw np where
  /-- Constant affine drift term $\bar{d} \in \mathbb{R}^{n_x}$. -/
  dConst : Fin nx → ℝ

namespace AffineParametricDynamics

variable {nx nu nw np : ℕ}

/-- Single-step affine open-loop transition
$x_{k+1} = A(p) x_k + B(p) u_k + D(p) w_k + \bar{d}$. -/
def openLoopStep (dyn : AffineParametricDynamics nx nu nw np) (p : Fin np → ℝ)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (w : Fin nw → ℝ) : Fin nx → ℝ :=
  dyn.toLinearParametricDynamics.openLoopStep p x u w + dyn.dConst

/-- Definitional unfolding of `AffineParametricDynamics.openLoopStep`. -/
theorem openLoopStep_def (dyn : AffineParametricDynamics nx nu nw np) (p : Fin np → ℝ)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (w : Fin nw → ℝ) :
    dyn.openLoopStep p x u w =
      dyn.toLinearParametricDynamics.openLoopStep p x u w + dyn.dConst := by rfl

/-- Embeds `AffineParametricDynamics nx nu nw np` into `LinearParametricDynamics (nx + 1) nu nw np`
via homogeneous state augmentation $\tilde{x}_k = [x_k^\top, 1]^\top$. -/
def toAugmentedLinear (dyn : AffineParametricDynamics nx nu nw np) :
    LinearParametricDynamics (nx + 1) nu nw np where
  aBar := Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
      (fun i₀ ↦ Fin.lastCases (dyn.dConst i₀) (fun j₀ ↦ dyn.aBar i₀ j₀) j) i
  bBar := Matrix.of fun i j ↦ Fin.lastCases 0 (fun i₀ ↦ dyn.bBar i₀ j) i
  dBar := Matrix.of fun i j ↦ Fin.lastCases 0 (fun i₀ ↦ dyn.dBar i₀ j) i
  aTilde r := Matrix.of fun i j ↦
    Fin.lastCases 0 (fun i₀ ↦ Fin.lastCases 0 (fun j₀ ↦ dyn.aTilde r i₀ j₀) j) i
  bTilde r := Matrix.of fun i j ↦ Fin.lastCases 0 (fun i₀ ↦ dyn.bTilde r i₀ j) i
  dTilde r := Matrix.of fun i j ↦ Fin.lastCases 0 (fun i₀ ↦ dyn.dTilde r i₀ j) i

/-- Homogeneous state augmentation commutes identically with `openLoopStep`: stepping `[x, 1]`
under `dyn.toAugmentedLinear` produces `[dyn.openLoopStep p x u w, 1]`. -/
theorem toAugmentedLinear_openLoopStep (dyn : AffineParametricDynamics nx nu nw np)
    (p : Fin np → ℝ) (x : Fin nx → ℝ) (u : Fin nu → ℝ) (w : Fin nw → ℝ) :
    dyn.toAugmentedLinear.openLoopStep p (Fin.snoc x (1 : ℝ)) u w =
      Fin.snoc (dyn.openLoopStep p x u w) (1 : ℝ) := by
  ext i
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · simp [toAugmentedLinear, LinearParametricDynamics.openLoopStep_def,
      LinearParametricDynamics.realizedA_def, LinearParametricDynamics.realizedB_def,
      LinearParametricDynamics.realizedD_def, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
      Matrix.sum_apply]
  · simp only [Fin.snoc_castSucc, openLoopStep_def, LinearParametricDynamics.openLoopStep_def,
      LinearParametricDynamics.realizedA_def, LinearParametricDynamics.realizedB_def,
      LinearParametricDynamics.realizedD_def, toAugmentedLinear, Pi.add_apply, Matrix.add_mulVec,
      Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have ha : (Matrix.of (fun a b : Fin (nx + 1) ↦
        Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) b)
          (fun a₀ ↦ Fin.lastCases (dyn.dConst a₀) (fun b₀ ↦ dyn.aBar a₀ b₀) b) a) *ᵥ
          Fin.snoc x (1 : ℝ)) i₀.castSucc = (dyn.aBar *ᵥ x) i₀ + dyn.dConst i₀ := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    have haT : ∀ r : Fin np, (Matrix.of (fun a b : Fin (nx + 1) ↦
        Fin.lastCases (0 : ℝ) (fun a₀ ↦ Fin.lastCases 0 (fun b₀ ↦ dyn.aTilde r a₀ b₀) b) a) *ᵥ
          Fin.snoc x (1 : ℝ)) i₀.castSucc = (dyn.aTilde r *ᵥ x) i₀ := fun r ↦ by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    have hb : (Matrix.of (fun a b ↦ Fin.lastCases (0 : ℝ) (fun a₀ ↦ dyn.bBar a₀ b) a) *ᵥ u)
        i₀.castSucc = (dyn.bBar *ᵥ u) i₀ := by simp [Matrix.mulVec, dotProduct]
    have hbT : ∀ r : Fin np, (Matrix.of (fun a b ↦
        Fin.lastCases (0 : ℝ) (fun a₀ ↦ dyn.bTilde r a₀ b) a) *ᵥ u) i₀.castSucc =
          (dyn.bTilde r *ᵥ u) i₀ := fun r ↦ by simp [Matrix.mulVec, dotProduct]
    have hd : (Matrix.of (fun a b ↦ Fin.lastCases (0 : ℝ) (fun a₀ ↦ dyn.dBar a₀ b) a) *ᵥ w)
        i₀.castSucc = (dyn.dBar *ᵥ w) i₀ := by simp [Matrix.mulVec, dotProduct]
    have hdT : ∀ r : Fin np, (Matrix.of (fun a b ↦
        Fin.lastCases (0 : ℝ) (fun a₀ ↦ dyn.dTilde r a₀ b) a) *ᵥ w) i₀.castSucc =
          (dyn.dTilde r *ᵥ w) i₀ := fun r ↦ by simp [Matrix.mulVec, dotProduct]
    simp only [ha, haT, hb, hbT, hd, hdT]
    ring

end AffineParametricDynamics

/-! ### 2. Affine State-Feedback Policies and Euclidean Coordinate Space -/

/-- Time-varying affine state-feedback policy $u_k = L_k x_k + v_k$ over horizon $N$. -/
@[ext]
structure AffineFeedbackPolicy (N nx nu : ℕ) where
  /-- Feedback gain matrices $L_k \in \mathbb{R}^{n_u \times n_x}$ for $k = 0, \dots, N-1$. -/
  gain : Fin N → Matrix (Fin nu) (Fin nx) ℝ
  /-- Feedforward control vectors $v_k \in \mathbb{R}^{n_u}$ for $k = 0, \dots, N-1$. -/
  feedforward : Fin N → (Fin nu → ℝ)

namespace AffineFeedbackPolicy

variable {N nx nu : ℕ}

/-- Fieldwise extensionality for `AffineFeedbackPolicy`. -/
theorem ext_fields {p q : AffineFeedbackPolicy N nx nu}
    (hg : p.gain = q.gain) (hf : p.feedforward = q.feedforward) : p = q := by
  cases p; cases q; subst hg hf; rfl

/-- Evaluates the affine control law $u_k(x) = L_k x + v_k$ at stage $k$. -/
def eval (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) (x : Fin nx → ℝ) : Fin nu → ℝ :=
  pol.gain k *ᵥ x + pol.feedforward k

/-- Definitional unfolding of `AffineFeedbackPolicy.eval`. -/
theorem eval_def (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) (x : Fin nx → ℝ) :
    pol.eval k x = pol.gain k *ᵥ x + pol.feedforward k := by rfl

@[simp, grind =]
theorem eval_apply (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) (x : Fin nx → ℝ)
    (i : Fin nu) :
    pol.eval k x i = (pol.gain k *ᵥ x) i + pol.feedforward k i := by rfl

instance : Zero (AffineFeedbackPolicy N nx nu) := ⟨⟨0, 0⟩⟩
instance : Add (AffineFeedbackPolicy N nx nu) :=
  ⟨fun p q ↦ ⟨p.gain + q.gain, p.feedforward + q.feedforward⟩⟩
instance : Sub (AffineFeedbackPolicy N nx nu) :=
  ⟨fun p q ↦ ⟨p.gain - q.gain, p.feedforward - q.feedforward⟩⟩
instance : Neg (AffineFeedbackPolicy N nx nu) :=
  ⟨fun p ↦ ⟨-p.gain, -p.feedforward⟩⟩
instance : SMul ℝ (AffineFeedbackPolicy N nx nu) :=
  ⟨fun c p ↦ ⟨c • p.gain, c • p.feedforward⟩⟩

@[simp] theorem zero_gain : (0 : AffineFeedbackPolicy N nx nu).gain = 0 := by rfl
@[simp] theorem zero_feedforward : (0 : AffineFeedbackPolicy N nx nu).feedforward = 0 := by rfl
@[simp] theorem add_gain (p q : AffineFeedbackPolicy N nx nu) :
    (p + q).gain = p.gain + q.gain := by rfl
@[simp] theorem add_feedforward (p q : AffineFeedbackPolicy N nx nu) :
    (p + q).feedforward = p.feedforward + q.feedforward := by rfl
@[simp] theorem sub_gain (p q : AffineFeedbackPolicy N nx nu) :
    (p - q).gain = p.gain - q.gain := by rfl
@[simp] theorem sub_feedforward (p q : AffineFeedbackPolicy N nx nu) :
    (p - q).feedforward = p.feedforward - q.feedforward := by rfl
@[simp] theorem neg_gain (p : AffineFeedbackPolicy N nx nu) : (-p).gain = -p.gain := by rfl
@[simp] theorem neg_feedforward (p : AffineFeedbackPolicy N nx nu) :
    (-p).feedforward = -p.feedforward := by rfl
@[simp] theorem smul_gain (c : ℝ) (p : AffineFeedbackPolicy N nx nu) :
    (c • p).gain = c • p.gain := by rfl
@[simp] theorem smul_feedforward (c : ℝ) (p : AffineFeedbackPolicy N nx nu) :
    (c • p).feedforward = c • p.feedforward := by rfl

instance : AddCommGroup (AffineFeedbackPolicy N nx nu) where
  add_assoc _ _ _ := ext_fields (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext_fields (zero_add _) (zero_add _)
  add_zero _ := ext_fields (add_zero _) (add_zero _)
  neg_add_cancel _ := ext_fields (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ext_fields (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := ext_fields (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul n p := ⟨n • p.gain, n • p.feedforward⟩
  nsmul_zero _ := ext_fields (zero_smul _ _) (zero_smul _ _)
  nsmul_succ _ _ := ext_fields (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul z p := ⟨z • p.gain, z • p.feedforward⟩
  zsmul_zero' _ := ext_fields (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n p :=
    ext_fields (SubNegMonoid.zsmul_succ' n p.gain) (SubNegMonoid.zsmul_succ' n p.feedforward)
  zsmul_neg' n p :=
    ext_fields (SubNegMonoid.zsmul_neg' n p.gain) (SubNegMonoid.zsmul_neg' n p.feedforward)

instance : Module ℝ (AffineFeedbackPolicy N nx nu) where
  one_smul _ := ext_fields (one_smul ℝ _) (one_smul ℝ _)
  mul_smul _ _ _ := ext_fields (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ext_fields (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ext_fields (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext_fields (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext_fields (zero_smul _ _) (zero_smul _ _)

end AffineFeedbackPolicy

/-- Flat coordinate index type for decision variables
$(L_0, \dots, L_{N-1}; v_0, \dots, v_{N-1})$. -/
abbrev PolicyCoord (N nx nu : ℕ) : Type :=
  Fin N × ((Fin nu × Fin nx) ⊕ Fin nu)

/-- Canonical finite-dimensional real inner product space for affine feedback policies. -/
abbrev PolicyVec (N nx nu : ℕ) : Type :=
  EuclideanSpace ℝ (PolicyCoord N nx nu)

/-- Linear equivalence identifying `AffineFeedbackPolicy N nx nu` with `PolicyVec N nx nu`. -/
def policyEquivEuclidean (N nx nu : ℕ) :
    AffineFeedbackPolicy N nx nu ≃ₗ[ℝ] PolicyVec N nx nu where
  toFun pol := (WithLp.equiv 2 (PolicyCoord N nx nu → ℝ)).symm fun idx ↦
    match idx.2 with
    | Sum.inl (i, j) => pol.gain idx.1 i j
    | Sum.inr i => pol.feedforward idx.1 i
  invFun z :=
    { gain := fun k i j ↦ z (k, Sum.inl (i, j))
      feedforward := fun k i ↦ z (k, Sum.inr i) }
  left_inv pol := by ext k i j <;> rfl
  right_inv z := by ext ⟨k, s⟩; rcases s with ⟨i, j⟩ | i <;> rfl
  map_add' p q := by ext ⟨k, s⟩; rcases s with ⟨i, j⟩ | i <;> simp
  map_smul' c p := by ext ⟨k, s⟩; rcases s with ⟨i, j⟩ | i <;> simp

@[simp, grind =]
theorem policyEquivEuclidean_apply_gain (N nx nu : ℕ) (pol : AffineFeedbackPolicy N nx nu)
    (k : Fin N) (i : Fin nu) (j : Fin nx) :
    policyEquivEuclidean N nx nu pol (k, Sum.inl (i, j)) = pol.gain k i j := by rfl

@[simp, grind =]
theorem policyEquivEuclidean_apply_feedforward (N nx nu : ℕ) (pol : AffineFeedbackPolicy N nx nu)
    (k : Fin N) (i : Fin nu) :
    policyEquivEuclidean N nx nu pol (k, Sum.inr i) = pol.feedforward k i := by rfl

@[simp, grind =]
theorem policyEquivEuclidean_symm_gain (N nx nu : ℕ) (z : PolicyVec N nx nu) (k : Fin N) :
    ((policyEquivEuclidean N nx nu).symm z).gain k = fun i j ↦ z (k, Sum.inl (i, j)) := by rfl

@[simp, grind =]
theorem policyEquivEuclidean_symm_feedforward (N nx nu : ℕ) (z : PolicyVec N nx nu) (k : Fin N) :
    ((policyEquivEuclidean N nx nu).symm z).feedforward k = fun i ↦ z (k, Sum.inr i) := by rfl

/-! ### 3. Chance Constraints, Quadratic Cost, and Covariance Steering Problem -/

/-- Linear halfspace chance constraints
$\Pr(\alpha_{x, i_x}^\top x_k \le \beta_{x, i_x}) \ge 1 - \delta_{x, i_x}$ and
$\Pr(\alpha_{u, i_u}^\top u_k \le \beta_{u, i_u}) \ge 1 - \delta_{u, i_u}$. -/
@[ext]
structure LinearChanceConstraints (nx nu Nx Nu : ℕ) where
  /-- State halfspace normal vectors $\alpha_{x, i_x} \in \mathbb{R}^{n_x}$. -/
  alphaX : Fin Nx → (Fin nx → ℝ)
  /-- State halfspace offsets $\beta_{x, i_x} \ge 0$. -/
  betaX : Fin Nx → ℝ
  /-- State violation probability tolerances $\delta_{x, i_x} \in (0, 1]$. -/
  deltaX : Fin Nx → ℝ
  /-- Control halfspace normal vectors $\alpha_{u, i_u} \in \mathbb{R}^{n_u}$. -/
  alphaU : Fin Nu → (Fin nu → ℝ)
  /-- Control halfspace offsets $\beta_{u, i_u} \ge 0$. -/
  betaU : Fin Nu → ℝ
  /-- Control violation probability tolerances $\delta_{u, i_u} \in (0, 1]$. -/
  deltaU : Fin Nu → ℝ

/-- Quadratic stage cost weights $\ell(x, u) = x^\top Q x + u^\top R u$. -/
@[ext]
structure QuadraticStageCost (nx nu : ℕ) where
  /-- State weight matrix $Q \in \mathbb{R}^{n_x \times n_x}$. -/
  stateWeight : Matrix (Fin nx) (Fin nx) ℝ
  /-- Control weight matrix $R \in \mathbb{R}^{n_u \times n_u}$. -/
  controlWeight : Matrix (Fin nu) (Fin nu) ℝ

/-- Problem instance for finite-time optimal covariance steering over horizon $N$. -/
@[ext]
structure CovarianceSteeringProblem (N nx nu nw np Nx Nu : ℕ) where
  /-- Linear parametric dynamics. -/
  dyn : LinearParametricDynamics nx nu nw np
  /-- Initial state mean $\mu_0 \in \mathbb{R}^{n_x}$. -/
  mu0 : Fin nx → ℝ
  /-- Initial state covariance $\Sigma_0 \in \mathbb{R}^{n_x \times n_x}$. -/
  sigma0 : Matrix (Fin nx) (Fin nx) ℝ
  /-- Target terminal state mean $\mu_F \in \mathbb{R}^{n_x}$. -/
  muF : Fin nx → ℝ
  /-- Target terminal state covariance $\Sigma_F \in \mathbb{R}^{n_x \times n_x}$. -/
  sigmaF : Matrix (Fin nx) (Fin nx) ℝ
  /-- Quadratic running cost weights $(Q, R)$. -/
  cost : QuadraticStageCost nx nu
  /-- State and input linear chance constraint parameters. -/
  chance : LinearChanceConstraints nx nu Nx Nu

/-- Standing regularity assumptions on a covariance steering problem:
$\Sigma_0 \succeq 0$, $\Sigma_F \succ 0$, $Q \succeq 0$, $R \succ 0$, $\beta \ge 0$, and
$\delta \in (0, 1]$. -/
def CovarianceSteeringProblem.IsRegular {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu) : Prop :=
  cs.sigma0.PosSemidef ∧ cs.sigmaF.PosDef ∧
  cs.cost.stateWeight.PosSemidef ∧ cs.cost.controlWeight.PosDef ∧
  (∀ ix, 0 ≤ cs.chance.betaX ix) ∧ (∀ iu, 0 ≤ cs.chance.betaU iu) ∧
  (∀ ix, cs.chance.deltaX ix ∈ Set.Ioc 0 1) ∧ (∀ iu, cs.chance.deltaU iu ∈ Set.Ioc 0 1)

/-- Definitional unfolding of `CovarianceSteeringProblem.IsRegular`. -/
theorem CovarianceSteeringProblem.isRegular_def {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu) :
    cs.IsRegular = (cs.sigma0.PosSemidef ∧ cs.sigmaF.PosDef ∧
      cs.cost.stateWeight.PosSemidef ∧ cs.cost.controlWeight.PosDef ∧
      (∀ ix, 0 ≤ cs.chance.betaX ix) ∧ (∀ iu, 0 ≤ cs.chance.betaU iu) ∧
      (∀ ix, cs.chance.deltaX ix ∈ Set.Ioc 0 1) ∧
      (∀ iu, cs.chance.deltaU iu ∈ Set.Ioc 0 1)) := by rfl

@[grind =]
theorem CovarianceSteeringProblem.isRegular_iff {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu) :
    cs.IsRegular ↔ cs.sigma0.PosSemidef ∧ cs.sigmaF.PosDef ∧
      cs.cost.stateWeight.PosSemidef ∧ cs.cost.controlWeight.PosDef ∧
      (∀ ix, 0 ≤ cs.chance.betaX ix) ∧ (∀ iu, 0 ≤ cs.chance.betaU iu) ∧
      (∀ ix, cs.chance.deltaX ix ∈ Set.Ioc 0 1) ∧
      (∀ iu, cs.chance.deltaU iu ∈ Set.Ioc 0 1) := by rw [cs.isRegular_def]

/-! ### 4. Stochastic Probability Space, Well-Posedness, and Stochastic Feasibility -/

/-- Underlying probability space carrying the initial state $x_0$, additive noise process
$(w_k)_{k=0}^{N-1}$, and constant unknown parameters $(p_j)_{j=1}^{n_p}$. -/
@[ext]
structure StochasticSteeringEnsemble (Ω : Type*) [MeasurableSpace Ω] (N nx nw np : ℕ) where
  /-- Probability measure on $\Omega$. -/
  prob : Measure Ω
  /-- Initial state random vector $x_0 : \Omega \to \mathbb{R}^{n_x}$. -/
  x0 : Ω → Fin nx → ℝ
  /-- Additive noise sequence $w_k : \Omega \to \mathbb{R}^{n_w}$ for $k = 0, \dots, N-1$. -/
  w : Fin N → Ω → Fin nw → ℝ
  /-- Time-invariant unknown parameter vector $p_j : \Omega \to \mathbb{R}$ for
  $j = 1, \dots, n_p$. -/
  p : Fin np → Ω → ℝ

/-- Codomain family indexing all primitive random variables $(x_0, (w_k), (p_j))$ for mutual
independence. -/
@[expose] def EnsembleComponentType (nx nw : ℕ) {N np : ℕ} : Unit ⊕ Fin N ⊕ Fin np → Type
  | Sum.inl () => Fin nx → ℝ
  | Sum.inr (Sum.inl _) => Fin nw → ℝ
  | Sum.inr (Sum.inr _) => ℝ

/-- Scoped `MeasurableSpace` instance on `EnsembleComponentType`. -/
scoped instance instMeasurableSpaceEnsembleComponentType (nx nw N np : ℕ)
    (idx : Unit ⊕ Fin N ⊕ Fin np) :
    MeasurableSpace (EnsembleComponentType nx nw idx) :=
  match idx with
  | Sum.inl () => inferInstanceAs (MeasurableSpace (Fin nx → ℝ))
  | Sum.inr (Sum.inl _) => inferInstanceAs (MeasurableSpace (Fin nw → ℝ))
  | Sum.inr (Sum.inr _) => inferInstanceAs (MeasurableSpace ℝ)

/-- Indexed family of primitive random variables $(x_0, (w_k), (p_j))$ on $\Omega$. -/
def ensembleRandomFamily {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) :
    ∀ idx : Unit ⊕ Fin N ⊕ Fin np, Ω → EnsembleComponentType nx nw idx
  | Sum.inl () => ens.x0
  | Sum.inr (Sum.inl k) => ens.w k
  | Sum.inr (Sum.inr j) => ens.p j

/-- Definitional unfolding of `ensembleRandomFamily`. -/
theorem ensembleRandomFamily_def {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) :
    ensembleRandomFamily ens = fun idx : Unit ⊕ Fin N ⊕ Fin np ↦ match idx with
      | Sum.inl () => ens.x0
      | Sum.inr (Sum.inl k) => ens.w k
      | Sum.inr (Sum.inr j) => ens.p j := by rfl

/-- Standing probabilistic assumptions on $(x_0, (w_k), (p_j))$:
probability measure, measurability, second moments for $x_0$ and $w_k$, all finite moments for
$p_j$, $\mathbb{E}[x_0] = \mu_0$, $\mathrm{Cov}(x_0) = \Sigma_0$, $\mathbb{E}[w_k] = 0$,
$\mathrm{Cov}(w_k) = I_{n_w}$, $\mathbb{E}[p_j] = 0$, and mutual independence. -/
def IsWellPosedEnsemble {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (mu0 : Fin nx → ℝ) (sigma0 : Matrix (Fin nx) (Fin nx) ℝ) : Prop :=
  IsProbabilityMeasure ens.prob ∧ Measurable ens.x0 ∧ (∀ k, Measurable (ens.w k)) ∧
  (∀ j, Measurable (ens.p j)) ∧ (∀ i, MemLp (fun ω ↦ ens.x0 ω i) 2 ens.prob) ∧
  (∀ k i, MemLp (fun ω ↦ ens.w k ω i) 2 ens.prob) ∧
  (∀ j (m : ℕ), MemLp (fun ω ↦ ens.p j ω) m ens.prob) ∧
  ProbabilityTheory.vecMean ens.prob ens.x0 = mu0 ∧
  ProbabilityTheory.vecCov ens.prob ens.x0 = sigma0 ∧
  (∀ k, ProbabilityTheory.vecMean ens.prob (ens.w k) = 0) ∧
  (∀ k, ProbabilityTheory.vecCov ens.prob (ens.w k) = 1) ∧
  (∀ j, (∫ ω, ens.p j ω ∂ens.prob) = 0) ∧
  ProbabilityTheory.iIndepFun (ensembleRandomFamily ens) ens.prob

/-- Definitional unfolding of `IsWellPosedEnsemble`. -/
theorem isWellPosedEnsemble_def {Ω : Type*} [MeasurableSpace Ω] {N nx nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (mu0 : Fin nx → ℝ) (sigma0 : Matrix (Fin nx) (Fin nx) ℝ) :
    IsWellPosedEnsemble ens mu0 sigma0 = (IsProbabilityMeasure ens.prob ∧ Measurable ens.x0 ∧
      (∀ k, Measurable (ens.w k)) ∧ (∀ j, Measurable (ens.p j)) ∧
      (∀ i, MemLp (fun ω ↦ ens.x0 ω i) 2 ens.prob) ∧
      (∀ k i, MemLp (fun ω ↦ ens.w k ω i) 2 ens.prob) ∧
      (∀ j (m : ℕ), MemLp (fun ω ↦ ens.p j ω) m ens.prob) ∧
      ProbabilityTheory.vecMean ens.prob ens.x0 = mu0 ∧
      ProbabilityTheory.vecCov ens.prob ens.x0 = sigma0 ∧
      (∀ k, ProbabilityTheory.vecMean ens.prob (ens.w k) = 0) ∧
      (∀ k, ProbabilityTheory.vecCov ens.prob (ens.w k) = 1) ∧
      (∀ j, (∫ ω, ens.p j ω ∂ens.prob) = 0) ∧
      ProbabilityTheory.iIndepFun (ensembleRandomFamily ens) ens.prob) := by rfl

/-- Open-loop stochastic state trajectory $(x_k)_{k=0}^N$ generated by control process $u$. -/
def openLoopState {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (u : Fin N → Ω → Fin nu → ℝ) : Fin (N + 1) → Ω → Fin nx → ℝ :=
  Fin.induction ens.x0
    (fun k xPrev ω ↦ dyn.openLoopStep (fun j ↦ ens.p j ω) (xPrev ω) (u k ω) (ens.w k ω))

@[simp, grind =]
theorem openLoopState_zero {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (u : Fin N → Ω → Fin nu → ℝ) :
    openLoopState dyn ens u 0 = ens.x0 :=
  show Fin.induction ens.x0
      (fun k xPrev ω ↦ dyn.openLoopStep (fun j ↦ ens.p j ω) (xPrev ω) (u k ω) (ens.w k ω)) 0 =
      ens.x0 by simp

@[simp, grind =]
theorem openLoopState_succ {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (u : Fin N → Ω → Fin nu → ℝ) (k : Fin N) (ω : Ω) :
    openLoopState dyn ens u k.succ ω =
      dyn.openLoopStep (fun j ↦ ens.p j ω)
        (openLoopState dyn ens u k.castSucc ω) (u k ω) (ens.w k ω) :=
  show Fin.induction ens.x0
      (fun k xPrev ω ↦
        dyn.openLoopStep (fun j ↦ ens.p j ω) (xPrev ω) (u k ω) (ens.w k ω)) k.succ ω =
      dyn.openLoopStep (fun j ↦ ens.p j ω)
        (openLoopState dyn ens u k.castSucc ω) (u k ω) (ens.w k ω) by simp [openLoopState]

/-- Closed-loop stochastic state trajectory $(x_k)_{k=0}^N$ under affine feedback policy `pol`. -/
def closedLoopState {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (pol : AffineFeedbackPolicy N nx nu) : Fin (N + 1) → Ω → Fin nx → ℝ :=
  Fin.induction ens.x0
    (fun k xPrev ω ↦
      dyn.openLoopStep (fun j ↦ ens.p j ω) (xPrev ω) (pol.eval k (xPrev ω)) (ens.w k ω))

@[simp, grind =]
theorem closedLoopState_zero {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (pol : AffineFeedbackPolicy N nx nu) :
    closedLoopState dyn ens pol 0 = ens.x0 :=
  show Fin.induction ens.x0
      (fun k xPrev ω ↦
        dyn.openLoopStep (fun j ↦ ens.p j ω) (xPrev ω) (pol.eval k (xPrev ω)) (ens.w k ω)) 0 =
      ens.x0 by simp

@[simp, grind =]
theorem closedLoopState_succ {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) (ω : Ω) :
    closedLoopState dyn ens pol k.succ ω =
      dyn.openLoopStep (fun j ↦ ens.p j ω) (closedLoopState dyn ens pol k.castSucc ω)
        (pol.eval k (closedLoopState dyn ens pol k.castSucc ω)) (ens.w k ω) :=
  show Fin.induction ens.x0
      (fun k xPrev ω ↦
        dyn.openLoopStep (fun j ↦ ens.p j ω) (xPrev ω) (pol.eval k (xPrev ω)) (ens.w k ω))
      k.succ ω =
      dyn.openLoopStep (fun j ↦ ens.p j ω) (closedLoopState dyn ens pol k.castSucc ω)
        (pol.eval k (closedLoopState dyn ens pol k.castSucc ω)) (ens.w k ω) by
    simp [closedLoopState]

/-- Closed-loop stochastic control process $u_k(\omega) = L_k x_k(\omega) + v_k$. -/
def closedLoopControl {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) (ω : Ω) : Fin nu → ℝ :=
  pol.eval k (closedLoopState dyn ens pol k.castSucc ω)

/-- Definitional unfolding of `closedLoopControl`. -/
theorem closedLoopControl_def {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (pol : AffineFeedbackPolicy N nx nu) (k : Fin N) (ω : Ω) :
    closedLoopControl dyn ens pol k ω =
      pol.eval k (closedLoopState dyn ens pol k.castSucc ω) := by rfl

/-- Open-loop rollout driven by `closedLoopControl` coincides with `closedLoopState`. -/
theorem openLoopState_closedLoopControl {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (dyn : LinearParametricDynamics nx nu nw np)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (pol : AffineFeedbackPolicy N nx nu) :
    openLoopState dyn ens (closedLoopControl dyn ens pol) = closedLoopState dyn ens pol := by
  funext k
  refine Fin.induction (by simp [openLoopState_zero dyn, closedLoopState_zero dyn ens pol])
    (fun j ih ↦ ?_) k
  ext ω i
  simp [ih, closedLoopControl_def, openLoopState_succ dyn, closedLoopState_succ dyn ens pol]

/-- Expected finite-horizon quadratic cost
$J = \mathbb{E}\left[\sum_{k=0}^{N-1} \left(x_k^\top Q x_k + u_k^\top R u_k\right)\right]$. -/
noncomputable def stochasticCost {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (cost : QuadraticStageCost nx nu)
    (x : Fin (N + 1) → Ω → Fin nx → ℝ) (u : Fin N → Ω → Fin nu → ℝ) : ℝ :=
  ∑ k : Fin N, ∫ ω,
    (x k.castSucc ω ⬝ᵥ (cost.stateWeight *ᵥ x k.castSucc ω) +
      u k ω ⬝ᵥ (cost.controlWeight *ᵥ u k ω)) ∂ens.prob

/-- Definitional unfolding of `stochasticCost`. -/
theorem stochasticCost_def {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np : ℕ}
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (cost : QuadraticStageCost nx nu)
    (x : Fin (N + 1) → Ω → Fin nx → ℝ) (u : Fin N → Ω → Fin nu → ℝ) :
    stochasticCost ens cost x u = ∑ k : Fin N, ∫ ω,
      (x k.castSucc ω ⬝ᵥ (cost.stateWeight *ᵥ x k.castSucc ω) +
        u k ω ⬝ᵥ (cost.controlWeight *ᵥ u k ω)) ∂ens.prob := by rfl

/-- Feasibility of a control process `u` for the stochastic covariance steering problem:
exact dynamics, state/input halfspace chance constraints, and terminal mean/covariance equality. -/
def IsStochasticFeasible {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np)
    (u : Fin N → Ω → Fin nu → ℝ) : Prop :=
  let x := openLoopState cs.dyn ens u
  (∀ (ix : Fin Nx) (k : Fin N),
    1 - cs.chance.deltaX ix ≤
      ens.prob.real {ω | cs.chance.alphaX ix ⬝ᵥ x k.castSucc ω ≤ cs.chance.betaX ix}) ∧
  (∀ (iu : Fin Nu) (k : Fin N),
    1 - cs.chance.deltaU iu ≤
      ens.prob.real {ω | cs.chance.alphaU iu ⬝ᵥ u k ω ≤ cs.chance.betaU iu}) ∧
  ProbabilityTheory.vecMean ens.prob (x (Fin.last N)) = cs.muF ∧
  ProbabilityTheory.vecCov ens.prob (x (Fin.last N)) = cs.sigmaF

/-- Definitional unfolding of `IsStochasticFeasible`. -/
theorem isStochasticFeasible_def {Ω : Type*} [MeasurableSpace Ω] {N nx nu nw np Nx Nu : ℕ}
    (cs : CovarianceSteeringProblem N nx nu nw np Nx Nu)
    (ens : StochasticSteeringEnsemble Ω N nx nw np) (u : Fin N → Ω → Fin nu → ℝ) :
    IsStochasticFeasible cs ens u =
      ((∀ (ix : Fin Nx) (k : Fin N),
        1 - cs.chance.deltaX ix ≤
          ens.prob.real {ω | cs.chance.alphaX ix ⬝ᵥ
            openLoopState cs.dyn ens u k.castSucc ω ≤ cs.chance.betaX ix}) ∧
      (∀ (iu : Fin Nu) (k : Fin N),
        1 - cs.chance.deltaU iu ≤
          ens.prob.real {ω | cs.chance.alphaU iu ⬝ᵥ u k ω ≤ cs.chance.betaU iu}) ∧
      ProbabilityTheory.vecMean ens.prob (openLoopState cs.dyn ens u (Fin.last N)) = cs.muF ∧
      ProbabilityTheory.vecCov ens.prob (openLoopState cs.dyn ens u (Fin.last N)) =
        cs.sigmaF) := by rfl

end Papers.arxiv_2303_10293
