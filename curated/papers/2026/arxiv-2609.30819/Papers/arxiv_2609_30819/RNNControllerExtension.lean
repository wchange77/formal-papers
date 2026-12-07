module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangyi Wang, Jiaxu Liu, Song Chen, Chao
   Xu, Shengze Cai, "Learning Provable Neural Network Observer for Uncertain Dynamical Systems",
   arXiv:2609.30819 (v2), https://arxiv.org/abs/2609.30819. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_30819.LMICertificate
public import Papers.arxiv_2609_30819.ObserverSystem

/-!
# Extension to LMI-Certified Recurrent Neural Network Controllers

Formalization of the Appendix `apd-controller-extension` recurrent neural network (RNN)
controller extension—including the coupled partially observed discrete-time plant and dynamic RNN
feedback interconnection (Eqs. (32)–(33)), the exact algebraic sector loop transformation into a
centered Lur'e system (Eq. (34)), the sequentially convex robust LMI certificate and closed-loop
exponential stability along uncertain trajectories (Eqs. (35)–(38)), and the Stage I point-guided
controller training loss consequence (Eqs. (39)–(41))—from `arXiv:2609.30819v2` (*Learning
Provable Neural Network Observer for Uncertain Dynamical Systems* by Zhangyi Wang, Jiaxu Liu,
Song Chen, Chao Xu, and Shengze Cai).

## Main declarations

- `DiscreteLTIPlant`, `RNNController`, `rnnPlantNext`, `rnnHiddenNext`: coupled discrete-time
  partially observed plant and dynamic RNN output-feedback controller (Eqs. (32)–(33)).
- `TransformedLureSystem`, `loopTransformCalA`, `loopTransformCalB`, `loopTransformCalC`,
  `loopTransformRNNController_eq`, `sector_loopTransform_iff`: exact sector loop transformation
  equivalence for the plant–RNN feedback interconnection (Eq. (34)).
- `UncertainLureSystem`, `rnnRobustLMI_R`, `rnnRobustLMI_Gamma`, `rnnRobustLMI_Sigma`,
  `rnnRobustLMI`, `rnnRobustLMI_lyapunov_step`, `rnnRobustLMI_trajectory_exp_decay`:
  robust LMI one-step Lyapunov contraction `ζ_{k+1}ᵀ P ζ_{k+1} ≤ ρ² ζ_kᵀ P ζ_k` and global
  exponential decay along uncertain trajectories (Eqs. (35)–(38)).
- `ctrlLyapunovResidual`, `ctrlPointLoss`, `ctrlPointLoss_zero_violation_implies_strict_decay`,
  `ctrlStageTwoProjectionLoss`, `two_sub_mul_inv_self`:
  Stage I controller Lyapunov residual `F_ctrl(ζ, θ̃)`, strict one-step decrease from zero
  empirical violation, and Stage II projection objective (Eqs. (39)–(41)).

## Source correspondence

- `main.tex`, Appendix `apd-controller-extension` (Eqs. (32)–(41)).

## Formalization Notes

None in this module; see `Papers/arxiv-2609.30819/README.md` (`#formalization-notes`) for the
disturbance-and-margin condition relating `Θ_LMI` and `Θ_point` in Remark 3.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2609_30819

private lemma dotProduct_sum_elim_ctrl {α β : Type*} [Fintype α] [Fintype β]
    (a c : α → ℝ) (b d : β → ℝ) :
    dotProduct (Sum.elim a b) (Sum.elim c d) = dotProduct a c + dotProduct b d := by
  simp [dotProduct, Fintype.sum_sum_type]

/-! ### 1. Coupled Discrete-Time Plant and Dynamic RNN Feedback Interconnection -/

section RNNControllerExtension

/-- Partially observed discrete-time LTI plant `x_{k+1} = A_G x_k + B_G u_k`, `y_k = C_G x_k`
(Equation (32) of Appendix `apd-controller-extension`). -/
@[ext]
structure DiscreteLTIPlant (nX nU nY : ℕ) where
  /-- Plant state transition matrix `A_G ∈ ℝ^{n_x × n_x}`. -/
  AG : Matrix (Fin nX) (Fin nX) ℝ
  /-- Plant control input matrix `B_G ∈ ℝ^{n_x × n_u}`. -/
  BG : Matrix (Fin nX) (Fin nU) ℝ
  /-- Plant measurement matrix `C_G ∈ ℝ^{n_y × n_x}`. -/
  CG : Matrix (Fin nY) (Fin nX) ℝ

/-- Dynamic recurrent neural network (RNN) output-feedback controller with hidden state `ξ_k` and
elementwise activation `φ` (Equation (33) of Appendix `apd-controller-extension`). -/
@[ext]
structure RNNController (nXi nU nY nPhi : ℕ) where
  /-- Controller hidden state matrix `A_K ∈ ℝ^{n_ξ × n_ξ}`. -/
  AK : Matrix (Fin nXi) (Fin nXi) ℝ
  /-- Controller activation-to-hidden matrix `B_{K1} ∈ ℝ^{n_ξ × n_φ}`. -/
  BK1 : Matrix (Fin nXi) (Fin nPhi) ℝ
  /-- Controller measurement-to-hidden matrix `B_{K2} ∈ ℝ^{n_ξ × n_y}`. -/
  BK2 : Matrix (Fin nXi) (Fin nY) ℝ
  /-- Controller hidden-to-control matrix `C_{K1} ∈ ℝ^{n_u × n_ξ}`. -/
  CK1 : Matrix (Fin nU) (Fin nXi) ℝ
  /-- Controller activation-to-control matrix `D_{K1} ∈ ℝ^{n_u × n_φ}`. -/
  DK1 : Matrix (Fin nU) (Fin nPhi) ℝ
  /-- Controller measurement-to-control matrix `D_{K2} ∈ ℝ^{n_u × n_y}`. -/
  DK2 : Matrix (Fin nU) (Fin nY) ℝ
  /-- Controller hidden-to-preactivation matrix `C_{K2} ∈ ℝ^{n_φ × n_ξ}`. -/
  CK2 : Matrix (Fin nPhi) (Fin nXi) ℝ
  /-- Controller measurement-to-preactivation matrix `D_{K3} ∈ ℝ^{n_φ × n_y}`. -/
  DK3 : Matrix (Fin nPhi) (Fin nY) ℝ
  /-- Scalar activation function `φ : ℝ → ℝ`. -/
  phi : ℝ → ℝ

/-- Coupled discrete-time plant state update `x_{k+1}` under the dynamic RNN controller (33). -/
def rnnPlantNext {nX nU nY nXi nPhi : ℕ}
    (plant : DiscreteLTIPlant nX nU nY) (ctrl : RNNController nXi nU nY nPhi)
    (x : Fin nX → ℝ) (ξ : Fin nXi → ℝ) : Fin nX → ℝ :=
  let y := plant.CG *ᵥ x
  let v := ctrl.CK2 *ᵥ ξ + ctrl.DK3 *ᵥ y
  let w := fun i ↦ ctrl.phi (v i)
  let u := ctrl.CK1 *ᵥ ξ + ctrl.DK1 *ᵥ w + ctrl.DK2 *ᵥ y
  plant.AG *ᵥ x + plant.BG *ᵥ u

/-- Coupled discrete-time RNN controller hidden state update `ξ_{k+1}` (33). -/
def rnnHiddenNext {nX nU nY nXi nPhi : ℕ}
    (plant : DiscreteLTIPlant nX nU nY) (ctrl : RNNController nXi nU nY nPhi)
    (x : Fin nX → ℝ) (ξ : Fin nXi → ℝ) : Fin nXi → ℝ :=
  let y := plant.CG *ᵥ x
  let v := ctrl.CK2 *ᵥ ξ + ctrl.DK3 *ᵥ y
  let w := fun i ↦ ctrl.phi (v i)
  ctrl.AK *ᵥ ξ + ctrl.BK1 *ᵥ w + ctrl.BK2 *ᵥ y

/-- Loop-transformed discrete-time Lur'e closed-loop system
`ζ_{k+1} = A(θ̃) ζ_k + B(θ̃) z_k`, `v_k = C(θ̃) ζ_k + D(θ̃) z_k`, `z_k = φ̃(v_k)`
(Equation (34) of Appendix `apd-controller-extension`). -/
@[ext]
structure TransformedLureSystem (nZeta nV : ℕ) where
  /-- Transformed closed-loop state matrix `A(θ̃) ∈ ℝ^{n_ζ × n_ζ}`. -/
  calA : Matrix (Fin nZeta) (Fin nZeta) ℝ
  /-- Transformed closed-loop activation input matrix `B(θ̃) ∈ ℝ^{n_ζ × n_v}`. -/
  calB : Matrix (Fin nZeta) (Fin nV) ℝ
  /-- Transformed closed-loop output matrix `C(θ̃) ∈ ℝ^{n_v × n_ζ}`. -/
  calC : Matrix (Fin nV) (Fin nZeta) ℝ
  /-- Transformed closed-loop feedthrough matrix `D(θ̃) ∈ ℝ^{n_v × n_v}`. -/
  calD : Matrix (Fin nV) (Fin nV) ℝ
  /-- Loop-transformed scalar activation `φ̃(v) = φ(v) - c_φ v`. -/
  phiTilde : ℝ → ℝ

/-- Closed-loop state matrix `A(θ̃)` induced by shifting the RNN activation sector by `c_φ`. -/
def loopTransformCalA {nX nU nY nXi nPhi : ℕ}
    (plant : DiscreteLTIPlant nX nU nY) (ctrl : RNNController nXi nU nY nPhi) (cPhi : ℝ) :
    Matrix (Fin nX ⊕ Fin nXi) (Fin nX ⊕ Fin nXi) ℝ :=
  let Acl0 : Matrix (Fin nX ⊕ Fin nXi) (Fin nX ⊕ Fin nXi) ℝ :=
    Matrix.fromBlocks (plant.AG + plant.BG * ctrl.DK2 * plant.CG)
      (plant.BG * ctrl.CK1) (ctrl.BK2 * plant.CG) ctrl.AK
  let Bcl0 : Matrix (Fin nX ⊕ Fin nXi) (Fin nPhi) ℝ :=
    Matrix.of (Sum.elim (fun i j ↦ (plant.BG * ctrl.DK1) i j) (fun i j ↦ ctrl.BK1 i j))
  let Ccl0 : Matrix (Fin nPhi) (Fin nX ⊕ Fin nXi) ℝ :=
    Matrix.of fun i ↦ Sum.elim ((ctrl.DK3 * plant.CG) i) (ctrl.CK2 i)
  Acl0 + cPhi • (Bcl0 * Ccl0)

/-- Closed-loop activation input matrix `B(θ̃)` of the loop-transformed interconnection. -/
def loopTransformCalB {nX nU nY nXi nPhi : ℕ}
    (plant : DiscreteLTIPlant nX nU nY) (ctrl : RNNController nXi nU nY nPhi) :
    Matrix (Fin nX ⊕ Fin nXi) (Fin nPhi) ℝ :=
  Matrix.of (Sum.elim (fun i j ↦ (plant.BG * ctrl.DK1) i j) (fun i j ↦ ctrl.BK1 i j))

/-- Closed-loop pre-activation output matrix `C(θ̃)` of the loop-transformed interconnection. -/
def loopTransformCalC {nX nU nY nXi nPhi : ℕ}
    (plant : DiscreteLTIPlant nX nU nY) (ctrl : RNNController nXi nU nY nPhi) :
    Matrix (Fin nPhi) (Fin nX ⊕ Fin nXi) ℝ :=
  Matrix.of fun i ↦ Sum.elim ((ctrl.DK3 * plant.CG) i) (ctrl.CK2 i)

/-- **Exact algebraic loop-transformation identity (Equation (34) of Appendix
`apd-controller-extension`)**: for any sector center `c_φ : ℝ`, with `φ̃(v) = φ(v) - c_φ v`,
the coupled plant–RNN closed-loop update `[x_{k+1}, ξ_{k+1}]ᵀ` equals
`A(θ̃) [x_k, ξ_k]ᵀ + B(θ̃) φ̃(C(θ̃) [x_k, ξ_k]ᵀ)`. -/
theorem loopTransformRNNController_eq {nX nU nY nXi nPhi : ℕ}
    (plant : DiscreteLTIPlant nX nU nY) (ctrl : RNNController nXi nU nY nPhi)
    (cPhi : ℝ) (x : Fin nX → ℝ) (ξ : Fin nXi → ℝ) :
    let ζ := Sum.elim x ξ
    let v := loopTransformCalC plant ctrl *ᵥ ζ
    let z := fun i ↦ ctrl.phi (v i) - cPhi * v i
    Sum.elim (rnnPlantNext plant ctrl x ξ) (rnnHiddenNext plant ctrl x ξ) =
      loopTransformCalA plant ctrl cPhi *ᵥ ζ + loopTransformCalB plant ctrl *ᵥ z := by
  intro ζ v z
  have hv : v = ctrl.CK2 *ᵥ ξ + ctrl.DK3 *ᵥ (plant.CG *ᵥ x) := by
    rw [Matrix.mulVec_mulVec]
    ext i
    simp only [v, loopTransformCalC, ζ, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_comm]
    rfl
  ext idx
  rcases idx with i | i
  · simp only [Sum.elim_inl, rnnPlantNext, Pi.add_apply, loopTransformCalA, loopTransformCalB,
      Matrix.add_mulVec, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
    have hmul_x : ((plant.AG + plant.BG * ctrl.DK2 * plant.CG) *ᵥ x +
        (plant.BG * ctrl.CK1) *ᵥ ξ) i =
        (plant.AG *ᵥ x) i + (plant.BG *ᵥ (ctrl.CK1 *ᵥ ξ)) i +
          (plant.BG *ᵥ (ctrl.DK2 *ᵥ (plant.CG *ᵥ x))) i := by
      simp only [Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
      ring
    have hB_left : ∀ u : Fin nPhi → ℝ,
        (Matrix.of (Sum.elim (fun r c ↦ (plant.BG * ctrl.DK1) r c)
          (fun r c ↦ ctrl.BK1 r c)) *ᵥ u) (Sum.inl i) =
        (plant.BG *ᵥ (ctrl.DK1 *ᵥ u)) i := fun u ↦ by
      change ((plant.BG * ctrl.DK1) *ᵥ u) i = (plant.BG *ᵥ (ctrl.DK1 *ᵥ u)) i
      rw [Matrix.mulVec_mulVec]
    have hfrom : ((Matrix.fromBlocks (plant.AG + plant.BG * ctrl.DK2 * plant.CG)
          (plant.BG * ctrl.CK1) (ctrl.BK2 * plant.CG) ctrl.AK) *ᵥ ζ) (Sum.inl i) =
        ((plant.AG + plant.BG * ctrl.DK2 * plant.CG) *ᵥ x + (plant.BG * ctrl.CK1) *ᵥ ξ) i := by
      simp [ζ, Matrix.fromBlocks_mulVec]
    change (plant.AG *ᵥ x + plant.BG *ᵥ (ctrl.CK1 *ᵥ ξ +
        ctrl.DK1 *ᵥ (fun j ↦ ctrl.phi ((ctrl.CK2 *ᵥ ξ + ctrl.DK3 *ᵥ (plant.CG *ᵥ x)) j)) +
        ctrl.DK2 *ᵥ (plant.CG *ᵥ x))) i =
      ((Matrix.fromBlocks (plant.AG + plant.BG * ctrl.DK2 * plant.CG)
          (plant.BG * ctrl.CK1) (ctrl.BK2 * plant.CG) ctrl.AK) *ᵥ ζ) (Sum.inl i) +
        cPhi * (Matrix.of (Sum.elim (fun r c ↦ (plant.BG * ctrl.DK1) r c)
          (fun r c ↦ ctrl.BK1 r c)) *ᵥ v) (Sum.inl i) +
        (Matrix.of (Sum.elim (fun r c ↦ (plant.BG * ctrl.DK1) r c)
          (fun r c ↦ ctrl.BK1 r c)) *ᵥ z) (Sum.inl i)
    rw [hfrom, hmul_x, hB_left v, hB_left z, ← hv]
    have hw_split : (fun j ↦ ctrl.phi (v j)) = cPhi • v + z := by
      ext j; simp [z]
    rw [hw_split]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Sum.elim_inr, rnnHiddenNext, Pi.add_apply, loopTransformCalA, loopTransformCalB,
      Matrix.add_mulVec, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
    have hB_right : ∀ u : Fin nPhi → ℝ,
        (Matrix.of (Sum.elim (fun r c ↦ (plant.BG * ctrl.DK1) r c)
          (fun r c ↦ ctrl.BK1 r c)) *ᵥ u) (Sum.inr i) =
        (ctrl.BK1 *ᵥ u) i := fun _ ↦ rfl
    have hfrom : ((Matrix.fromBlocks (plant.AG + plant.BG * ctrl.DK2 * plant.CG)
          (plant.BG * ctrl.CK1) (ctrl.BK2 * plant.CG) ctrl.AK) *ᵥ ζ) (Sum.inr i) =
        ((ctrl.BK2 * plant.CG) *ᵥ x + ctrl.AK *ᵥ ξ) i := by
      simp [ζ, Matrix.fromBlocks_mulVec]
    change (ctrl.AK *ᵥ ξ +
        ctrl.BK1 *ᵥ (fun j ↦ ctrl.phi ((ctrl.CK2 *ᵥ ξ + ctrl.DK3 *ᵥ (plant.CG *ᵥ x)) j)) +
        ctrl.BK2 *ᵥ (plant.CG *ᵥ x)) i =
      ((Matrix.fromBlocks (plant.AG + plant.BG * ctrl.DK2 * plant.CG)
          (plant.BG * ctrl.CK1) (ctrl.BK2 * plant.CG) ctrl.AK) *ᵥ ζ) (Sum.inr i) +
        cPhi * (Matrix.of (Sum.elim (fun r c ↦ (plant.BG * ctrl.DK1) r c)
          (fun r c ↦ ctrl.BK1 r c)) *ᵥ v) (Sum.inr i) +
        (Matrix.of (Sum.elim (fun r c ↦ (plant.BG * ctrl.DK1) r c)
          (fun r c ↦ ctrl.BK1 r c)) *ᵥ z) (Sum.inr i)
    rw [hfrom, hB_right v, hB_right z, ← hv, ← Matrix.mulVec_mulVec]
    have hw_split : (fun j ↦ ctrl.phi (v j)) = cPhi • v + z := by
      ext j; simp [z]
    rw [hw_split]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Sector equivalence under loop transformation: `φ(v)` lies in sector `[a, b]` if and only
if the centered nonlinearity `φ̃(v) = φ(v) - ((a + b) / 2) v` satisfies
`φ̃(v)^2 ≤ (((b - a) / 2) v)^2`. -/
theorem sector_loopTransform_iff (a b v y : ℝ) :
    0 ≤ (y - a * v) * (b * v - y) ↔
      (y - ((a + b) / 2) * v) ^ 2 ≤ (((b - a) / 2) * v) ^ 2 := by
  have hid : (y - a * v) * (b * v - y) =
      (((b - a) / 2) * v) ^ 2 - (y - ((a + b) / 2) * v) ^ 2 := by ring
  rw [hid, sub_nonneg]

/-- Uncertain discrete-time Lur'e closed-loop system with IQC filter output `r_k`
(Equation (35) of Appendix `apd-controller-extension`). -/
@[ext]
structure UncertainLureSystem (nZeta nQ nV nR : ℕ) where
  /-- Nominal closed-loop state matrix `A ∈ ℝ^{n_ζ × n_ζ}`. -/
  calA : Matrix (Fin nZeta) (Fin nZeta) ℝ
  /-- Uncertainty-to-state matrix `B_1 ∈ ℝ^{n_ζ × n_q}`. -/
  calB1 : Matrix (Fin nZeta) (Fin nQ) ℝ
  /-- Nonlinearity-to-state matrix `B_2 ∈ ℝ^{n_ζ × n_v}`. -/
  calB2 : Matrix (Fin nZeta) (Fin nV) ℝ
  /-- State-to-preactivation matrix `C_1 ∈ ℝ^{n_v × n_ζ}`. -/
  calC1 : Matrix (Fin nV) (Fin nZeta) ℝ
  /-- Uncertainty-to-preactivation matrix `D_1 ∈ ℝ^{n_v × n_q}`. -/
  calD1 : Matrix (Fin nV) (Fin nQ) ℝ
  /-- Nonlinearity-to-preactivation matrix `D_2 ∈ ℝ^{n_v × n_v}`. -/
  calD2 : Matrix (Fin nV) (Fin nV) ℝ
  /-- State-to-IQC-output matrix `C_2 ∈ ℝ^{n_r × n_ζ}`. -/
  calC2 : Matrix (Fin nR) (Fin nZeta) ℝ
  /-- Uncertainty-to-IQC-output matrix `D_3 ∈ ℝ^{n_r × n_q}`. -/
  calD3 : Matrix (Fin nR) (Fin nQ) ℝ
  /-- Nonlinearity-to-IQC-output matrix `D_4 ∈ ℝ^{n_r × n_v}`. -/
  calD4 : Matrix (Fin nR) (Fin nV) ℝ

/-- Two-block horizontal row concatenation `[M_1, M_2]` used in the robust LMI of Eq. (36). -/
def twoBlockRowMatrix {m a b : ℕ}
    (M1 : Matrix (Fin m) (Fin a) ℝ) (M2 : Matrix (Fin m) (Fin b) ℝ) :
    Matrix (Fin m) (Fin a ⊕ Fin b) ℝ :=
  Matrix.of fun i ↦ Sum.elim (M1 i) (M2 i)

theorem twoBlockRowMatrix_mulVec {m a b : ℕ}
    (M1 : Matrix (Fin m) (Fin a) ℝ) (M2 : Matrix (Fin m) (Fin b) ℝ)
    (v1 : Fin a → ℝ) (v2 : Fin b → ℝ) :
    twoBlockRowMatrix M1 M2 *ᵥ Sum.elim v1 v2 = M1 *ᵥ v1 + M2 *ᵥ v2 := by
  ext i
  simp [twoBlockRowMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Outer matrix `R` in Equation (37) of Appendix `apd-controller-extension` mapping
`[ζ_k, q_k, z_k]ᵀ` to `[ζ_k, z_k, r_k]ᵀ`. -/
def rnnRobustLMI_R {nZeta nQ nV nR : ℕ} (sys : UncertainLureSystem nZeta nQ nV nR) :
    Matrix ((Fin nZeta ⊕ Fin nV) ⊕ Fin nR) ((Fin nZeta ⊕ Fin nQ) ⊕ Fin nV) ℝ :=
  let topLeft : Matrix (Fin nZeta ⊕ Fin nV) (Fin nZeta ⊕ Fin nQ) ℝ :=
    Matrix.fromBlocks 1 0 0 0
  let topRight : Matrix (Fin nZeta ⊕ Fin nV) (Fin nV) ℝ :=
    Matrix.of (Sum.elim (fun _ _ ↦ 0) (fun i j ↦ if i = j then 1 else 0))
  let botLeft : Matrix (Fin nR) (Fin nZeta ⊕ Fin nQ) ℝ :=
    twoBlockRowMatrix sys.calC2 sys.calD3
  Matrix.fromBlocks topLeft topRight botLeft sys.calD4

theorem rnnRobustLMI_R_mulVec {nZeta nQ nV nR : ℕ} (sys : UncertainLureSystem nZeta nQ nV nR)
    (ζ : Fin nZeta → ℝ) (q : Fin nQ → ℝ) (z : Fin nV → ℝ) :
    rnnRobustLMI_R sys *ᵥ Sum.elim (Sum.elim ζ q) z =
      Sum.elim (Sum.elim ζ z) (sys.calC2 *ᵥ ζ + sys.calD3 *ᵥ q + sys.calD4 *ᵥ z) := by
  simp only [rnnRobustLMI_R, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
    add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr, twoBlockRowMatrix_mulVec]
  congr 1
  ext idx
  rcases idx with i | i <;> simp [Matrix.mulVec, dotProduct]

/-- Block-diagonal matrix `Γ` in Equation (37) of Appendix `apd-controller-extension`. -/
def rnnRobustLMI_Gamma (nZeta nV nR : ℕ) (ρ : ℝ)
    (Pbar Q1 : Matrix (Fin nZeta) (Fin nZeta) ℝ)
    (Lambar Q2 : Matrix (Fin nV) (Fin nV) ℝ)
    (M : Matrix (Fin nR) (Fin nR) ℝ) :
    Matrix ((Fin nZeta ⊕ Fin nV) ⊕ Fin nR) ((Fin nZeta ⊕ Fin nV) ⊕ Fin nR) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (ρ ^ 2 • (2 • Pbar - Pbarᵀ * Q1 * Pbar)) 0 0
      (2 • Lambar - Lambarᵀ * Q2 * Lambar))
    0 0 (-M)

/-- Definitional equality for `rnnRobustLMI_Gamma`. -/
theorem rnnRobustLMI_Gamma_def (nZeta nV nR : ℕ) (ρ : ℝ)
    (Pbar Q1 : Matrix (Fin nZeta) (Fin nZeta) ℝ)
    (Lambar Q2 : Matrix (Fin nV) (Fin nV) ℝ)
    (M : Matrix (Fin nR) (Fin nR) ℝ) :
    rnnRobustLMI_Gamma nZeta nV nR ρ Pbar Q1 Lambar Q2 M =
      Matrix.fromBlocks
        (Matrix.fromBlocks (ρ ^ 2 • (2 • Pbar - Pbarᵀ * Q1 * Pbar)) 0 0
          (2 • Lambar - Lambarᵀ * Q2 * Lambar))
        0 0 (-M) := rfl

/-- Plant–nonlinearity transition matrix `Σ = [[A, B_1, B_2], [C_1, D_1, D_2]]` in Equation
(36) of Appendix `apd-controller-extension`. -/
def rnnRobustLMI_Sigma {nZeta nQ nV nR : ℕ} (sys : UncertainLureSystem nZeta nQ nV nR) :
    Matrix (Fin nZeta ⊕ Fin nV) ((Fin nZeta ⊕ Fin nQ) ⊕ Fin nV) ℝ :=
  Matrix.fromBlocks
    (twoBlockRowMatrix sys.calA sys.calB1) sys.calB2
    (twoBlockRowMatrix sys.calC1 sys.calD1) sys.calD2

theorem rnnRobustLMI_Sigma_mulVec {nZeta nQ nV nR : ℕ}
    (sys : UncertainLureSystem nZeta nQ nV nR)
    (ζ : Fin nZeta → ℝ) (q : Fin nQ → ℝ) (z : Fin nV → ℝ) :
    rnnRobustLMI_Sigma sys *ᵥ Sum.elim (Sum.elim ζ q) z =
      Sum.elim (sys.calA *ᵥ ζ + sys.calB1 *ᵥ q + sys.calB2 *ᵥ z)
        (sys.calC1 *ᵥ ζ + sys.calD1 *ᵥ q + sys.calD2 *ᵥ z) := by
  simp only [rnnRobustLMI_Sigma, Matrix.fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, twoBlockRowMatrix_mulVec]

/-- Robust sequential LMI matrix of Equation (36) in Appendix `apd-controller-extension`. -/
def rnnRobustLMI {nZeta nQ nV nR : ℕ} (sys : UncertainLureSystem nZeta nQ nV nR) (ρ : ℝ)
    (Pbar Q1 : Matrix (Fin nZeta) (Fin nZeta) ℝ)
    (Lambar Q2 : Matrix (Fin nV) (Fin nV) ℝ)
    (M : Matrix (Fin nR) (Fin nR) ℝ) :
    Matrix (((Fin nZeta ⊕ Fin nQ) ⊕ Fin nV) ⊕ (Fin nZeta ⊕ Fin nV))
      (((Fin nZeta ⊕ Fin nQ) ⊕ Fin nV) ⊕ (Fin nZeta ⊕ Fin nV)) ℝ :=
  let R := rnnRobustLMI_R sys
  let Gamma := rnnRobustLMI_Gamma nZeta nV nR ρ Pbar Q1 Lambar Q2 M
  let Sigma := rnnRobustLMI_Sigma sys
  Matrix.fromBlocks (Rᵀ * Gamma * R) Sigmaᵀ Sigma (Matrix.fromBlocks Q1 0 0 Q2)

/-- Definitional equality for `rnnRobustLMI`. -/
theorem rnnRobustLMI_def {nZeta nQ nV nR : ℕ} (sys : UncertainLureSystem nZeta nQ nV nR) (ρ : ℝ)
    (Pbar Q1 : Matrix (Fin nZeta) (Fin nZeta) ℝ)
    (Lambar Q2 : Matrix (Fin nV) (Fin nV) ℝ)
    (M : Matrix (Fin nR) (Fin nR) ℝ) :
    rnnRobustLMI sys ρ Pbar Q1 Lambar Q2 M =
      Matrix.fromBlocks
        ((rnnRobustLMI_R sys)ᵀ *
          rnnRobustLMI_Gamma nZeta nV nR ρ Pbar Q1 Lambar Q2 M *
          rnnRobustLMI_R sys)
        (rnnRobustLMI_Sigma sys)ᵀ
        (rnnRobustLMI_Sigma sys)
        (Matrix.fromBlocks Q1 0 0 Q2) := rfl

private lemma quad_PQ_self {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hQP : Q * P = 1) (x : Fin n → ℝ) :
    dotProduct (P *ᵥ x) (Q *ᵥ (P *ᵥ x)) = dotProduct x (P *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec, dotProduct_comm]

private lemma quad_two_sub_conj_le {n : ℕ}
    {P Q : Matrix (Fin n) (Fin n) ℝ} (Pbar : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.IsHermitian) (hQP : Q * P = 1)
    (hQ_psd : ∀ u : Fin n → ℝ, 0 ≤ dotProduct u (Q *ᵥ u))
    (x : Fin n → ℝ) :
    dotProduct x ((2 • Pbar - Pbarᵀ * Q * Pbar) *ᵥ x) ≤ dotProduct x (P *ᵥ x) := by
  have hP_sym : Pᵀ = P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial P, hP.eq]
  have hQ_sym : Qᵀ = Q := by
    have h1 := congrArg Matrix.transpose hQP
    rw [Matrix.transpose_mul, Matrix.transpose_one, hP_sym] at h1
    calc Qᵀ = 1 * Qᵀ := (Matrix.one_mul _).symm
      _ = (Q * P) * Qᵀ := by rw [hQP]
      _ = Q * (P * Qᵀ) := Matrix.mul_assoc _ _ _
      _ = Q * 1 := by rw [h1]
      _ = Q := Matrix.mul_one _
  have hnonneg := hQ_psd (P *ᵥ x - Pbar *ᵥ x)
  have hterm1 : dotProduct (P *ᵥ x) (Q *ᵥ (P *ᵥ x)) = dotProduct x (P *ᵥ x) :=
    quad_PQ_self hQP x
  have hterm2 : dotProduct (P *ᵥ x) (Q *ᵥ (Pbar *ᵥ x)) = dotProduct x (Pbar *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec]
    nth_rw 1 [← hQ_sym]
    rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
  have hterm3 : dotProduct (Pbar *ᵥ x) (Q *ᵥ (P *ᵥ x)) = dotProduct x (Pbar *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec, dotProduct_comm]
  have hterm4 : dotProduct (Pbar *ᵥ x) (Q *ᵥ (Pbar *ᵥ x)) =
      dotProduct x ((Pbarᵀ * Q * Pbar) *ᵥ x) := by
    symm
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    hterm1, hterm2, hterm3, hterm4] at hnonneg
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, nsmul_eq_mul]
  norm_num
  linarith

/-- **One-step Lyapunov decrease from the robust RNN controller LMI (Appendix
`apd-controller-extension`, Equations (35)–(38))**: if `rnnRobustLMI` is positive semidefinite
(`0 ≤ Yᵀ (LMI) Y` for all `Y`) with `Q_1 P = I` and `Q_2 Λ = I`, and the step
`(ζ_k, q_k, z_k) ↦ (ζ_{k+1}, v_k, r_k)` satisfies the sector condition
`z_kᵀ Λ z_k ≤ v_kᵀ Λ v_k` and IQC condition `r_kᵀ M r_k ≥ 0`, then
`ζ_{k+1}ᵀ P ζ_{k+1} ≤ ρ² ζ_kᵀ P ζ_k`. -/
theorem rnnRobustLMI_lyapunov_step {nZeta nQ nV nR : ℕ}
    (sys : UncertainLureSystem nZeta nQ nV nR) (ρ : ℝ)
    {P Q1 : Matrix (Fin nZeta) (Fin nZeta) ℝ} (Pbar : Matrix (Fin nZeta) (Fin nZeta) ℝ)
    {Lambda Q2 : Matrix (Fin nV) (Fin nV) ℝ} (Lambar : Matrix (Fin nV) (Fin nV) ℝ)
    {M : Matrix (Fin nR) (Fin nR) ℝ}
    (hP : P.IsHermitian) (hQ1P : Q1 * P = 1)
    (hLam : Lambda.IsHermitian) (hQ2Lam : Q2 * Lambda = 1)
    (hlmi : ∀ Y, 0 ≤ dotProduct Y (rnnRobustLMI sys ρ Pbar Q1 Lambar Q2 M *ᵥ Y))
    (ζ : Fin nZeta → ℝ) (q : Fin nQ → ℝ) (z : Fin nV → ℝ)
    (hsec : dotProduct z (Lambda *ᵥ z) ≤
      dotProduct (sys.calC1 *ᵥ ζ + sys.calD1 *ᵥ q + sys.calD2 *ᵥ z)
        (Lambda *ᵥ (sys.calC1 *ᵥ ζ + sys.calD1 *ᵥ q + sys.calD2 *ᵥ z)))
    (hiqc : 0 ≤ dotProduct (sys.calC2 *ᵥ ζ + sys.calD3 *ᵥ q + sys.calD4 *ᵥ z)
      (M *ᵥ (sys.calC2 *ᵥ ζ + sys.calD3 *ᵥ q + sys.calD4 *ᵥ z))) :
    let ζNext := sys.calA *ᵥ ζ + sys.calB1 *ᵥ q + sys.calB2 *ᵥ z
    dotProduct ζNext (P *ᵥ ζNext) ≤ ρ ^ 2 * dotProduct ζ (P *ᵥ ζ) := by
  intro ζNext
  set v := sys.calC1 *ᵥ ζ + sys.calD1 *ᵥ q + sys.calD2 *ᵥ z
  set r := sys.calC2 *ᵥ ζ + sys.calD3 *ᵥ q + sys.calD4 *ᵥ z
  have hQ1_psd : ∀ u : Fin nZeta → ℝ, 0 ≤ dotProduct u (Q1 *ᵥ u) := fun u ↦ by
    have hY := hlmi (Sum.elim 0 (Sum.elim u 0))
    simpa [rnnRobustLMI, Matrix.fromBlocks_mulVec] using hY
  have hQ2_psd : ∀ u : Fin nV → ℝ, 0 ≤ dotProduct u (Q2 *ᵥ u) := fun u ↦ by
    have hY := hlmi (Sum.elim 0 (Sum.elim 0 u))
    simpa [rnnRobustLMI, Matrix.fromBlocks_mulVec] using hY
  have hP_bound : dotProduct ζ ((2 • Pbar - Pbarᵀ * Q1 * Pbar) *ᵥ ζ) ≤
      dotProduct ζ (P *ᵥ ζ) :=
    quad_two_sub_conj_le Pbar hP hQ1P hQ1_psd ζ
  have hLam_bound : dotProduct z ((2 • Lambar - Lambarᵀ * Q2 * Lambar) *ᵥ z) ≤
      dotProduct z (Lambda *ᵥ z) :=
    quad_two_sub_conj_le Lambar hLam hQ2Lam hQ2_psd z
  let X := Sum.elim (Sum.elim ζ q) z
  let W := Sum.elim (-(P *ᵥ ζNext)) (-(Lambda *ᵥ v))
  have hmain := hlmi (Sum.elim X W)
  have hR : rnnRobustLMI_R sys *ᵥ X = Sum.elim (Sum.elim ζ z) r :=
    rnnRobustLMI_R_mulVec sys ζ q z
  have hSig : rnnRobustLMI_Sigma sys *ᵥ X = Sum.elim ζNext v :=
    rnnRobustLMI_Sigma_mulVec sys ζ q z
  have hQuad1 : dotProduct X
      (((rnnRobustLMI_R sys)ᵀ * rnnRobustLMI_Gamma nZeta nV nR ρ Pbar Q1 Lambar Q2 M *
        rnnRobustLMI_R sys) *ᵥ X) =
      ρ ^ 2 * dotProduct ζ ((2 • Pbar - Pbarᵀ * Q1 * Pbar) *ᵥ ζ) +
        dotProduct z ((2 • Lambar - Lambarᵀ * Q2 * Lambar) *ᵥ z) -
        dotProduct r (M *ᵥ r) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, hR]
    simp only [rnnRobustLMI_Gamma, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
      zero_add, Matrix.neg_mulVec, Matrix.smul_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [dotProduct_sum_elim_ctrl, dotProduct_sum_elim_ctrl, dotProduct_neg, dotProduct_smul,
      smul_eq_mul]
    ring
  have hQuad2 : dotProduct W (rnnRobustLMI_Sigma sys *ᵥ X) =
      -dotProduct ζNext (P *ᵥ ζNext) - dotProduct v (Lambda *ᵥ v) := by
    rw [hSig, dotProduct_sum_elim_ctrl, neg_dotProduct, neg_dotProduct, dotProduct_comm _ ζNext,
      dotProduct_comm _ v]
    ring
  have hQuad3 : dotProduct X ((rnnRobustLMI_Sigma sys)ᵀ *ᵥ W) =
      -dotProduct ζNext (P *ᵥ ζNext) - dotProduct v (Lambda *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    exact hQuad2
  have hQuad4 : dotProduct W (Matrix.fromBlocks Q1 0 0 Q2 *ᵥ W) =
      dotProduct ζNext (P *ᵥ ζNext) + dotProduct v (Lambda *ᵥ v) := by
    dsimp only [W]
    rw [Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, Matrix.mulVec_neg, neg_zero, add_zero, zero_add,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [dotProduct_sum_elim_ctrl, neg_dotProduct, dotProduct_neg, neg_neg,
      neg_dotProduct, dotProduct_neg, neg_neg, quad_PQ_self hQ1P, quad_PQ_self hQ2Lam]
  have hExpand : dotProduct (Sum.elim X W)
      (rnnRobustLMI sys ρ Pbar Q1 Lambar Q2 M *ᵥ Sum.elim X W) =
      dotProduct X (((rnnRobustLMI_R sys)ᵀ * rnnRobustLMI_Gamma nZeta nV nR ρ Pbar Q1 Lambar Q2 M *
        rnnRobustLMI_R sys) *ᵥ X) +
      dotProduct X ((rnnRobustLMI_Sigma sys)ᵀ *ᵥ W) +
      (dotProduct W (rnnRobustLMI_Sigma sys *ᵥ X) +
        dotProduct W (Matrix.fromBlocks Q1 0 0 Q2 *ᵥ W)) := by
    simp only [rnnRobustLMI, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [dotProduct_sum_elim_ctrl, dotProduct_add, dotProduct_add]
  rw [hExpand, hQuad1, hQuad2, hQuad3, hQuad4] at hmain
  have hρ_nonneg : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hP_scaled : ρ ^ 2 * dotProduct ζ ((2 • Pbar - Pbarᵀ * Q1 * Pbar) *ᵥ ζ) ≤
      ρ ^ 2 * dotProduct ζ (P *ᵥ ζ) :=
    mul_le_mul_of_nonneg_left hP_bound hρ_nonneg
  linarith

/-- **Exponential stability along closed-loop RNN controller trajectories (Appendix
`apd-controller-extension`, Equation (38))**: under the robust LMI certificate of Equation (36),
every trajectory `(ζ_k, q_k, z_k)` satisfying the sector bound and IQC multiplier constraint
satisfies `ζ_kᵀ P ζ_k ≤ ρ^{2 k} (ζ_0ᵀ P ζ_0)` for all `k : ℕ`. -/
theorem rnnRobustLMI_trajectory_exp_decay {nZeta nQ nV nR : ℕ}
    (sys : UncertainLureSystem nZeta nQ nV nR) (ρ : ℝ)
    {P Q1 : Matrix (Fin nZeta) (Fin nZeta) ℝ} (Pbar : Matrix (Fin nZeta) (Fin nZeta) ℝ)
    {Lambda Q2 : Matrix (Fin nV) (Fin nV) ℝ} (Lambar : Matrix (Fin nV) (Fin nV) ℝ)
    {M : Matrix (Fin nR) (Fin nR) ℝ}
    (hP : P.IsHermitian) (hQ1P : Q1 * P = 1)
    (hLam : Lambda.IsHermitian) (hQ2Lam : Q2 * Lambda = 1)
    (hlmi : ∀ Y, 0 ≤ dotProduct Y (rnnRobustLMI sys ρ Pbar Q1 Lambar Q2 M *ᵥ Y))
    (ζ : ℕ → Fin nZeta → ℝ) (q : ℕ → Fin nQ → ℝ) (z : ℕ → Fin nV → ℝ)
    (hdyn : ∀ k, ζ (k + 1) = sys.calA *ᵥ ζ k + sys.calB1 *ᵥ q k + sys.calB2 *ᵥ z k)
    (hsec : ∀ k, dotProduct (z k) (Lambda *ᵥ z k) ≤
      dotProduct (sys.calC1 *ᵥ ζ k + sys.calD1 *ᵥ q k + sys.calD2 *ᵥ z k)
        (Lambda *ᵥ (sys.calC1 *ᵥ ζ k + sys.calD1 *ᵥ q k + sys.calD2 *ᵥ z k)))
    (hiqc : ∀ k, 0 ≤ dotProduct (sys.calC2 *ᵥ ζ k + sys.calD3 *ᵥ q k + sys.calD4 *ᵥ z k)
      (M *ᵥ (sys.calC2 *ᵥ ζ k + sys.calD3 *ᵥ q k + sys.calD4 *ᵥ z k))) :
    ∀ k : ℕ, dotProduct (ζ k) (P *ᵥ ζ k) ≤ (ρ ^ 2) ^ k * dotProduct (ζ 0) (P *ᵥ ζ 0) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := rnnRobustLMI_lyapunov_step sys ρ Pbar Lambar hP hQ1P hLam hQ2Lam hlmi
      (ζ k) (q k) (z k) (hsec k) (hiqc k)
    rw [← hdyn k] at hstep
    calc dotProduct (ζ (k + 1)) (P *ᵥ ζ (k + 1))
        ≤ ρ ^ 2 * dotProduct (ζ k) (P *ᵥ ζ k) := hstep
      _ ≤ ρ ^ 2 * ((ρ ^ 2) ^ k * dotProduct (ζ 0) (P *ᵥ ζ 0)) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)
      _ = (ρ ^ 2) ^ (k + 1) * dotProduct (ζ 0) (P *ᵥ ζ 0) := by ring

/-- One-step controller Lyapunov residual `F_ctrl(ζ, θ̃) = V(f_cl(ζ; θ̃)) - ρ² V(ζ)`
(Equation (39) of Appendix `apd-controller-extension`). -/
noncomputable def ctrlLyapunovResidual {nZeta : ℕ}
    (P : Matrix (Fin nZeta) (Fin nZeta) ℝ)
    (fcl : EuclideanSpace ℝ (Fin nZeta) → EuclideanSpace ℝ (Fin nZeta))
    (ρ : ℝ) (ζ : EuclideanSpace ℝ (Fin nZeta)) : ℝ :=
  quadLyapunov P (fcl ζ) - ρ ^ 2 * quadLyapunov P ζ

/-- Stage I point-guided controller training objective `L_point^ctrl(θ̃)`
(Equation (40) of Appendix `apd-controller-extension`). -/
noncomputable def ctrlPointLoss {Θ : Type*} {nZeta : ℕ}
    (P : Matrix (Fin nZeta) (Fin nZeta) ℝ)
    (fcl : Θ → EuclideanSpace ℝ (Fin nZeta) → EuclideanSpace ℝ (Fin nZeta))
    (taskLoss paramNormSq : Θ → ℝ) (ρ δCtrl α γ : ℝ) {N : ℕ}
    (samples : Fin N → EuclideanSpace ℝ (Fin nZeta)) (theta : Θ) : ℝ :=
  taskLoss theta +
    α * (((1 : ℝ) / N) *
      ∑ i : Fin N, max 0 (ctrlLyapunovResidual P (fcl theta) ρ (samples i) + δCtrl)) +
    γ * paramNormSq theta

/-- Zero sample-violation in `L_point^ctrl` implies strict one-step quadratic decrease
`V(f_cl(ζ_i; θ̃)) ≤ ρ² V(ζ_i) - δ_ctrl` at every sampled closed-loop state `ζ_i`. -/
theorem ctrlPointLoss_zero_violation_implies_strict_decay {Θ : Type*} {nZeta : ℕ}
    (P : Matrix (Fin nZeta) (Fin nZeta) ℝ)
    (fcl : Θ → EuclideanSpace ℝ (Fin nZeta) → EuclideanSpace ℝ (Fin nZeta))
    (taskLoss paramNormSq : Θ → ℝ) {ρ δCtrl α γ : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    (samples : Fin N → EuclideanSpace ℝ (Fin nZeta)) (theta : Θ)
    (hloss : ctrlPointLoss P fcl taskLoss paramNormSq ρ δCtrl α γ samples theta ≤
      taskLoss theta + γ * paramNormSq theta) :
    ∀ i : Fin N, quadLyapunov P (fcl theta (samples i)) ≤
      ρ ^ 2 * quadLyapunov P (samples i) - δCtrl := by
  rw [ctrlPointLoss] at hloss
  have hinv_pos : (0 : ℝ) < (1 : ℝ) / N := by positivity
  have hsum_nonneg : 0 ≤ ∑ i : Fin N,
      max 0 (ctrlLyapunovResidual P (fcl theta) ρ (samples i) + δCtrl) :=
    Finset.sum_nonneg fun i _ ↦ le_max_left 0 _
  have hprod_nonneg : 0 ≤ α * (((1 : ℝ) / N) *
      ∑ i : Fin N, max 0 (ctrlLyapunovResidual P (fcl theta) ρ (samples i) + δCtrl)) :=
    mul_nonneg hα.le (mul_nonneg hinv_pos.le hsum_nonneg)
  have hprod_zero : α * (((1 : ℝ) / N) *
      ∑ i : Fin N, max 0 (ctrlLyapunovResidual P (fcl theta) ρ (samples i) + δCtrl)) = 0 :=
    le_antisymm (by linarith) hprod_nonneg
  have hsum_zero : ∑ i : Fin N,
      max 0 (ctrlLyapunovResidual P (fcl theta) ρ (samples i) + δCtrl) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hprod_zero).resolve_left hα.ne')).resolve_left hinv_pos.ne'
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ le_max_left 0 _)] at hsum_zero
  intro i
  have hi : ctrlLyapunovResidual P (fcl theta) ρ (samples i) + δCtrl ≤ 0 :=
    (le_max_right 0 _).trans_eq (hsum_zero i (Finset.mem_univ i))
  rw [ctrlLyapunovResidual] at hi
  linarith

/-- Loop-transformed `TransformedLureSystem (nX + nXi) nPhi` induced by `(plant, ctrl)` and sector
center `c_φ` via `finSumFinEquiv : Fin nX ⊕ Fin nXi ≃ Fin (nX + nXi)`. -/
def loopTransformSystem {nX nU nY nXi nPhi : ℕ}
    (plant : DiscreteLTIPlant nX nU nY) (ctrl : RNNController nXi nU nY nPhi) (cPhi : ℝ) :
    TransformedLureSystem (nX + nXi) nPhi where
  calA := reindexMatrix finSumFinEquiv finSumFinEquiv (loopTransformCalA plant ctrl cPhi)
  calB := reindexMatrix finSumFinEquiv (Equiv.refl _) (loopTransformCalB plant ctrl)
  calC := reindexMatrix (Equiv.refl _) finSumFinEquiv (loopTransformCalC plant ctrl)
  calD := 0
  phiTilde := fun v ↦ ctrl.phi v - cPhi * v

/-- Exact equivalence between the coupled plant–RNN dynamics `(rnnPlantNext, rnnHiddenNext)` and
the bundled `TransformedLureSystem` state transition `loopTransformSystem`. -/
theorem loopTransformSystem_eval_eq {nX nU nY nXi nPhi : ℕ}
    (plant : DiscreteLTIPlant nX nU nY) (ctrl : RNNController nXi nU nY nPhi)
    (cPhi : ℝ) (x : Fin nX → ℝ) (ξ : Fin nXi → ℝ) :
    let sys := loopTransformSystem plant ctrl cPhi
    let ζ : Fin (nX + nXi) → ℝ := fun k ↦ Sum.elim x ξ (finSumFinEquiv.symm k)
    let v : Fin nPhi → ℝ := sys.calC *ᵥ ζ
    let z : Fin nPhi → ℝ := fun i ↦ sys.phiTilde (v i)
    (fun k ↦ Sum.elim (rnnPlantNext plant ctrl x ξ) (rnnHiddenNext plant ctrl x ξ)
      (finSumFinEquiv.symm k)) = sys.calA *ᵥ ζ + sys.calB *ᵥ z := by
  intro sys ζ v z
  have hbase := loopTransformRNNController_eq plant ctrl cPhi x ξ
  have hv_eq : v = loopTransformCalC plant ctrl *ᵥ Sum.elim x ξ := by
    simp only [v, sys, loopTransformSystem, reindexMatrix_mulVec]
    ext i
    simp [ζ]
  have hz_eq : z = fun i ↦ ctrl.phi ((loopTransformCalC plant ctrl *ᵥ Sum.elim x ξ) i) -
      cPhi * (loopTransformCalC plant ctrl *ᵥ Sum.elim x ξ) i := by
    ext i
    simp [z, sys, loopTransformSystem, hv_eq]
  ext k
  simp only [Pi.add_apply, sys, loopTransformSystem, reindexMatrix_mulVec, Equiv.refl_apply,
    ζ, hz_eq]
  have h1 : (fun j ↦ Sum.elim x ξ (finSumFinEquiv.symm (finSumFinEquiv j))) = Sum.elim x ξ := by
    ext j; simp
  rw [h1]
  exact congrFun hbase (finSumFinEquiv.symm k)

/-- Stage II LMI projection objective for the RNN controller (Equation (41) of Appendix
`apd-controller-extension`):
`‖θ̃ - θ̃_pre‖_F^2 + β_1 ‖Q_1 - P̄⁻¹‖_F^2 + β_2 ‖Q_2 - Λ̄⁻¹‖_F^2`. -/
def ctrlStageTwoProjectionLoss {nZeta nV : ℕ} (thetaDiffNormSq : ℝ) (β1 β2 : ℝ)
    (Q1 PbarInv : Matrix (Fin nZeta) (Fin nZeta) ℝ)
    (Q2 LambarInv : Matrix (Fin nV) (Fin nV) ℝ) : ℝ :=
  thetaDiffNormSq +
    β1 * (∑ i : Fin nZeta, ∑ j : Fin nZeta, (Q1 i j - PbarInv i j) ^ 2) +
    β2 * (∑ i : Fin nV, ∑ j : Fin nV, (Q2 i j - LambarInv i j) ^ 2)

/-- Fixed-point identity for the Stage II inverse update `P = Q⁻¹`: when `P` is symmetric and
`Q * P = 1`, setting `P̄ = P` gives `2 P̄ - P̄ᵀ Q P̄ = P` in Equation (37). -/
theorem two_sub_mul_inv_self {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (hQP : Q * P = 1) :
    (2 : ℝ) • P - Pᵀ * Q * P = P := by
  have hP_sym : Pᵀ = P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial P, hP.eq]
  rw [hP_sym, Matrix.mul_assoc, hQP, Matrix.mul_one, two_smul, add_sub_cancel_right]

end RNNControllerExtension

end Papers.arxiv_2609_30819
