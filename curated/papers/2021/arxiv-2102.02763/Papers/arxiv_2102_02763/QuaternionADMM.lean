module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Flamant, Sebastian Miron, David
   Brie, "A general framework for constrained convex quaternion optimization", arXiv:2102.02763
   (v1), https://arxiv.org/abs/2102.02763, DOI: https://doi.org/10.1109/TSP.2021.3137746.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02763.WidelyAffineGHR
public import PaperLib.Optimization.ADMM.Convergence
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

/-!
# Quaternion Alternating Direction Method of Multipliers (Q-ADMM)

Formalizes Sections V-A–C, V-D (saddle-point & subgradient foundations), and V-E (proximal
operator & `p`-update projection) of Flamant, Miron, and Brie (`arXiv:2102.02763v1`):

- General two-block quaternion optimization for extended-real objectives `f : QVec n → EReal`,
  `g : QVec m → EReal` with widely affine equality constraints (`eq:admmQuaternionGeneric`),
  the quaternion residual `qadmmResidual` (`eq:quaternionResidualDefinition`), and exact equality
  of the quaternion, augmented-quaternion, and augmented-real Lagrangians and augmented Lagrangians.
- Equivalence between unscaled and scaled Q-ADMM iterations
  (`eq:dualScaledQuaternionADMMq`–`eq:dualScaledQuaternionADMMqend`), and exact isomorphism
  with real-augmented ADMM (`ADMM.IsAdmmZMin` via block swap, and `ADMM.IsInexactAdmmTraj` for
  real-valued `f`).
- Saddle-point equivalence, Lyapunov energy definitions, and subproblem variational inequalities
  `qadmm_subgrad_of_isQuatAdmmXMin` and `qadmm_subgrad_of_isQuatAdmmZMin` (supporting quantitative
  and asymptotic convergence in `QuaternionADMMConvergence.lean`).
- Specialization to the splitting constraint `q - p = 0`, recovering the quaternion proximal
  operator (`eq:defQuaternionProx`) and Euclidean projection onto closed convex sets (eq. (87)).

## Main declarations

- `Papers.«arxiv-2102.02763».qadmmResidual`,
  `Papers.«arxiv-2102.02763».augRealEquiv_qadmmResidual`,
  `Papers.«arxiv-2102.02763».norm_qadmmResidual_sq`
- `Papers.«arxiv-2102.02763».qadmmLagrangian`, `Papers.«arxiv-2102.02763».qadmmAugLagrangian`,
  `Papers.«arxiv-2102.02763».augQuatAdmmAugLagrangian`,
  `Papers.«arxiv-2102.02763».qadmmAugLagrangian_eq_admmAugLagrangian`,
  `Papers.«arxiv-2102.02763».qadmmAugLagrangian_eq_augQuat`
- `Papers.«arxiv-2102.02763».IsQuatAdmmTraj`, `Papers.«arxiv-2102.02763».IsScaledQuatAdmmTraj`,
  `Papers.«arxiv-2102.02763».isQuatAdmmTraj_iff_scaled`,
  `Papers.«arxiv-2102.02763».isQuatAdmmXMin_iff_isAdmmZMin_swap`,
  `Papers.«arxiv-2102.02763».isQuatAdmmTraj_iff_isInexactAdmmTraj`
- `Papers.«arxiv-2102.02763».IsQuatAdmmSaddlePoint`,
  `Papers.«arxiv-2102.02763».qadmmLyapunovEnergy`,
  `Papers.«arxiv-2102.02763».qadmm_subgrad_of_isQuatAdmmXMin`,
  `Papers.«arxiv-2102.02763».qadmm_subgrad_of_isQuatAdmmZMin`
- `Papers.«arxiv-2102.02763».isQuatAdmmXMin_sub_iff_eq_proximalOp`,
  `Papers.«arxiv-2102.02763».isScaledQuatAdmmXMin_sub_iff_eq_proximalOp`,
  `Papers.«arxiv-2102.02763».proximalOp_charIndicator_eq_nearestPointProj`,
  `Papers.«arxiv-2102.02763».isQuatAdmmZMin_sub_charIndicator_iff_nearestPointProj`

## Source correspondence

Anchored to `quaternionConvexOptimization.tex`
(`\label{sec:quaternionADMM}`):

- Section V-A, V-B, V-C (`\label{sub:quaternionADMM}`, `eq:admmQuaternionGeneric`–
  `eq:dualScaledQuaternionADMMqend`): `qadmmResidual`, `qadmmLagrangian`, `qadmmAugLagrangian`,
  `augQuatAdmmAugLagrangian`, `qadmmAugLagrangian_eq_admmAugLagrangian`,
  `qadmmAugLagrangian_eq_augQuat`, `IsQuatAdmmTraj`, `IsScaledQuatAdmmTraj`,
  `isQuatAdmmTraj_iff_scaled`, `isQuatAdmmXMin_iff_isAdmmZMin_swap`,
  `isQuatAdmmTraj_iff_isInexactAdmmTraj`.
- Section V-D: `IsQuatAdmmSaddlePoint`, `isQuatAdmmSaddlePoint_iff_isAdmmSaddlePoint`,
  `qadmmLyapunovEnergy`, `qadmm_subgrad_of_isQuatAdmmXMin`, `qadmm_subgrad_of_isQuatAdmmZMin`.
- Section V-E (`\label{sub:specialCaseAdmm}`, `eq:quaternionADMMqProx`–`eq:defQuaternionProx`):
  `qadmmResidual_eq_sub`, `isQuatAdmmXMin_sub_iff_mem_moreauYosidaResolvent`,
  `isQuatAdmmXMin_sub_iff_eq_proximalOp`, `isScaledQuatAdmmXMin_sub_iff_eq_proximalOp`,
  `proximalOp_charIndicator_eq_nearestPointProj`,
  `isQuatAdmmZMin_sub_charIndicator_iff_nearestPointProj`.
-/

namespace Papers.arxiv_2102_02763

open Quaternion Matrix
open scoped RealInnerProductSpace NNReal

public section

/-! ### Section V-A, V-B, V-C: Quaternion residual and augmented Lagrangians -/

/-- Quaternion primal residual `r(q, p) = A₁ q + ... + B₁ p + ... - c ∈ ℍ^p`
(`eq:quaternionResidualDefinition`). -/
def qadmmResidual {p n m : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (q : QVec n) (pVec : QVec m) : QVec p :=
  WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q + widelyAffineMap B₁ B₂ B₃ B₄ pVec - c)

/-- Definitional unfolding of `qadmmResidual`. -/
theorem qadmmResidual_def {p n m : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (q : QVec n) (pVec : QVec m) :
    qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec =
      WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q + widelyAffineMap B₁ B₂ B₃ B₄ pVec - c) := by
  unfold qadmmResidual; rfl

@[simp]
theorem qadmmResidual_apply {p n m : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (q : QVec n) (pVec : QVec m) (i : Fin p) :
    qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec i =
      widelyAffineMap A₁ A₂ A₃ A₄ q i + widelyAffineMap B₁ B₂ B₃ B₄ pVec i - c i := by
  unfold qadmmResidual; rfl

/-- Augmented real representation of the quaternion residual `r(q, p)`. -/
theorem augRealEquiv_qadmmResidual {p n m : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (q : QVec n) (pVec : QVec m) :
    augRealEquiv p (qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec) =
      realAugLinOfWidely A₁ A₂ A₃ A₄ (augRealEquiv n q) +
        realAugLinOfWidely B₁ B₂ B₃ B₄ (augRealEquiv m pVec) -
        augRealEquiv p (WithLp.toLp 2 c) := by
  have hsplit : qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec =
      WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q) +
        WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ pVec) -
        WithLp.toLp 2 c := by
    ext i : 1; simp
  rw [hsplit, map_sub, map_add, realAugLinOfWidely_augRealEquiv, realAugLinOfWidely_augRealEquiv]

/-- Augmented quaternion representation of the quaternion residual `r(q, p)`. -/
theorem augQuat_qadmmResidual {p n m : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (q : QVec n) (pVec : QVec m) :
    augQuat p (qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec) =
      quatAugMatOfWidely A₁ A₂ A₃ A₄ *ᵥ augQuat n q +
        quatAugMatOfWidely B₁ B₂ B₃ B₄ *ᵥ augQuat m pVec -
        augQuat p (WithLp.toLp 2 c) := by
  have hsplit : qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec =
      WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q) +
        WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ pVec) -
        WithLp.toLp 2 c := by
    ext i : 1; simp
  rw [hsplit, map_sub, map_add, quatAugMatOfWidely_mulVec_augQuat,
    quatAugMatOfWidely_mulVec_augQuat]

/-- Squared Euclidean norm preservation between `qadmmResidual` in `QVec p` and `RVec p`. -/
theorem norm_qadmmResidual_sq {p n m : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (q : QVec n) (pVec : QVec m) :
    ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec‖ ^ 2 =
      ‖augRealEquiv p (qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec)‖ ^ 2 :=
  (conservation_norm_sq (qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec)).1

/-- Squared Euclidean norm preservation between `qadmmResidual` in `QVec p` and `augQuat p`. -/
theorem norm_qadmmResidual_sq_eq_augQuatInner {p n m : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (q : QVec n) (pVec : QVec m) :
    ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec‖ ^ 2 =
      augQuatInner (augQuat p (qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec))
        (augQuat p (qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec)) := by
  have h := conservation_norm_sq (qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec)
  exact h.1.trans h.2

/-- Ordinary quaternion Lagrangian `L_0(q, p, λ) = f(q) + g(p) + Re(λᴴ r(q, p))`. -/
noncomputable def qadmmLagrangian {p n m : ℕ}
    (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (q : QVec n) (pVec : QVec m) (lam : QVec p) : EReal :=
  f q + g pVec + (⟪lam, qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec⟫ : EReal)

/-- Definitional unfolding of `qadmmLagrangian`. -/
theorem qadmmLagrangian_def {p n m : ℕ}
    (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (q : QVec n) (pVec : QVec m) (lam : QVec p) :
    qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec lam =
      f q + g pVec + (⟪lam, qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec⟫ : EReal) := by
  unfold qadmmLagrangian; rfl

@[simp]
theorem qadmmLagrangian_zero_lam {p n m : ℕ}
    (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (q : QVec n) (pVec : QVec m) :
    qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec 0 = f q + g pVec := by
  simp [qadmmLagrangian_def]

/-- On any primally feasible pair `r(q, p) = 0`, `qadmmLagrangian` equals `f q + g p`. -/
theorem qadmmLagrangian_of_feasible {p n m : ℕ}
    (f : QVec n → EReal) (g : QVec m → EReal)
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {q : QVec n} {pVec : QVec m}
    (hfeas : qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec = 0) (lam : QVec p) :
    qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec lam = f q + g pVec := by
  simp [qadmmLagrangian_def, hfeas]

/-- Quaternion augmented Lagrangian
`L_ρ(q, p, λ) = f(q) + g(p) + Re(λᴴ r(q, p)) + (ρ / 2) ‖r(q, p)‖₂²` (eq. (76)). -/
noncomputable def qadmmAugLagrangian {p n m : ℕ}
    (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (q : QVec n) (pVec : QVec m) (lam : QVec p) : EReal :=
  qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec lam +
    (((ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `qadmmAugLagrangian`. -/
theorem qadmmAugLagrangian_def {p n m : ℕ}
    (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (q : QVec n) (pVec : QVec m) (lam : QVec p) :
    qadmmAugLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam =
      qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec lam +
        (((ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec‖ ^ 2 : ℝ) : EReal) := by
  unfold qadmmAugLagrangian; rfl

/-- Expanded formula for `qadmmAugLagrangian` grouping the real inner and penalty terms. -/
theorem qadmmAugLagrangian_eq {p n m : ℕ}
    (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (q : QVec n) (pVec : QVec m) (lam : QVec p) :
    qadmmAugLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam =
      f q + g pVec +
        ((⟪lam, qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec⟫ +
          (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec‖ ^ 2 : ℝ) : EReal) := by
  rw [qadmmAugLagrangian_def, qadmmLagrangian_def, add_assoc, ← EReal.coe_add]

@[simp]
theorem qadmmAugLagrangian_zero_penalty {p n m : ℕ}
    (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (q : QVec n) (pVec : QVec m) (lam : QVec p) :
    qadmmAugLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c 0 q pVec lam =
      qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec lam := by
  simp [qadmmAugLagrangian_def]

/-- Augmented Lagrangian in augmented quaternion variables `(q_H, p_H, λ_H)` (eq. (71)). -/
noncomputable def augQuatAdmmAugLagrangian {p n m : ℕ}
    (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ)
    (qH : Fin 4 × Fin n → ℍ) (pH : Fin 4 × Fin m → ℍ) (lamH : Fin 4 × Fin p → ℍ) : EReal :=
  let rH := quatAugMatOfWidely A₁ A₂ A₃ A₄ *ᵥ qH +
    quatAugMatOfWidely B₁ B₂ B₃ B₄ *ᵥ pH - augQuat p (WithLp.toLp 2 c)
  f (WithLp.toLp 2 fun i ↦ qH (0, i)) + g (WithLp.toLp 2 fun j ↦ pH (0, j)) +
    ((augQuatInner lamH rH + (ρ / 2) * augQuatInner rH rH : ℝ) : EReal)

/-- Definitional unfolding of `augQuatAdmmAugLagrangian`. -/
theorem augQuatAdmmAugLagrangian_def {p n m : ℕ}
    (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ)
    (qH : Fin 4 × Fin n → ℍ) (pH : Fin 4 × Fin m → ℍ) (lamH : Fin 4 × Fin p → ℍ) :
    augQuatAdmmAugLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ qH pH lamH =
      let rH := quatAugMatOfWidely A₁ A₂ A₃ A₄ *ᵥ qH +
        quatAugMatOfWidely B₁ B₂ B₃ B₄ *ᵥ pH - augQuat p (WithLp.toLp 2 c)
      f (WithLp.toLp 2 fun i ↦ qH (0, i)) + g (WithLp.toLp 2 fun j ↦ pH (0, j)) +
        ((augQuatInner lamH rH + (ρ / 2) * augQuatInner rH rH : ℝ) : EReal) := by
  unfold augQuatAdmmAugLagrangian; rfl

/-- Exact equality of the ordinary quaternion Lagrangian and the real-augmented Lagrangian. -/
theorem qadmmLagrangian_eq_admmLagrangian {p n m : ℕ}
    (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (q : QVec n) (pVec : QVec m) (lam : QVec p) :
    qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec lam =
      ADMM.admmLagrangian (fun x ↦ f ((augRealEquiv n).symm x))
        (fun y ↦ g ((augRealEquiv m).symm y))
        (realAugLinOfWidely A₁ A₂ A₃ A₄) (realAugLinOfWidely B₁ B₂ B₃ B₄)
        (augRealEquiv p (WithLp.toLp 2 c))
        (augRealEquiv n q) (augRealEquiv m pVec) (augRealEquiv p lam) := by
  rw [qadmmLagrangian_def, ADMM.admmLagrangian_def,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
    ← augRealEquiv_qadmmResidual,
    (conservation_inner_product lam (qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec)).1]

/-- Exact equality of the quaternion augmented Lagrangian (eq. (76)) and the real-augmented
augmented Lagrangian (eq. (63)). -/
theorem qadmmAugLagrangian_eq_admmAugLagrangian {p n m : ℕ}
    (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (q : QVec n) (pVec : QVec m) (lam : QVec p) :
    qadmmAugLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam =
      ADMM.admmAugLagrangian (fun x ↦ f ((augRealEquiv n).symm x))
        (fun y ↦ g ((augRealEquiv m).symm y))
        (realAugLinOfWidely A₁ A₂ A₃ A₄) (realAugLinOfWidely B₁ B₂ B₃ B₄)
        (augRealEquiv p (WithLp.toLp 2 c)) ρ
        (augRealEquiv n q) (augRealEquiv m pVec) (augRealEquiv p lam) := by
  rw [qadmmAugLagrangian_def, ADMM.admmAugLagrangian_def,
    qadmmLagrangian_eq_admmLagrangian, ← augRealEquiv_qadmmResidual,
    norm_qadmmResidual_sq]

/-- Exact equality of the quaternion augmented Lagrangian (eq. (76)) and the augmented-quaternion
augmented Lagrangian (eq. (71)). -/
theorem qadmmAugLagrangian_eq_augQuat {p n m : ℕ}
    (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (q : QVec n) (pVec : QVec m) (lam : QVec p) :
    qadmmAugLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam =
      augQuatAdmmAugLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ
        (augQuat n q) (augQuat m pVec) (augQuat p lam) := by
  rw [qadmmAugLagrangian_eq, augQuatAdmmAugLagrangian_def]
  dsimp only
  have hq0 : (WithLp.toLp 2 fun i ↦ augQuat n q (0, i)) = q := by
    ext i : 1; simp
  have hp0 : (WithLp.toLp 2 fun j ↦ augQuat m pVec (0, j)) = pVec := by
    ext j : 1; simp
  have hinner := conservation_inner_product lam (qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec)
  rw [hq0, hp0, ← augQuat_qadmmResidual, hinner.1.trans hinner.2,
    norm_qadmmResidual_sq_eq_augQuatInner]

/-! ### Section V-A, V-B, V-C: Unscaled & scaled Q-ADMM updates and real-augmented isomorphism -/

/-- Unscaled Q-ADMM `q`-subproblem minimizer predicate at `(pVec, lam)`. -/
def IsQuatAdmmXMin {p n m : ℕ} (f : QVec n → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (pVec : QVec m) (lam : QVec p) (q : QVec n) : Prop :=
  ∀ y : QVec n,
    f q +
        ((⟪lam, WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q)⟫ +
          (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec‖ ^ 2 : ℝ) : EReal) ≤
      f y +
        ((⟪lam, WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ y)⟫ +
          (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c y pVec‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `IsQuatAdmmXMin`. -/
theorem isQuatAdmmXMin_def {p n m : ℕ} (f : QVec n → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (pVec : QVec m) (lam : QVec p) (q : QVec n) :
    IsQuatAdmmXMin f A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ pVec lam q ↔
      ∀ y : QVec n,
        f q +
            ((⟪lam, WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q)⟫ +
              (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec‖ ^ 2 : ℝ) : EReal) ≤
          f y +
            ((⟪lam, WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ y)⟫ +
              (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c y pVec‖ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

@[simp]
theorem isQuatAdmmXMin_iff {p n m : ℕ} {f : QVec n → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} {pVec : QVec m} {lam : QVec p} {q : QVec n} :
    IsQuatAdmmXMin f A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ pVec lam q ↔
      ∀ y : QVec n,
        f q +
            ((⟪lam, WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q)⟫ +
              (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec‖ ^ 2 : ℝ) : EReal) ≤
          f y +
            ((⟪lam, WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ y)⟫ +
              (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c y pVec‖ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

/-- Unscaled Q-ADMM `p`-subproblem minimizer predicate at `(q, lam)`. -/
def IsQuatAdmmZMin {p n m : ℕ} (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (q : QVec n) (lam : QVec p) (pVec : QVec m) : Prop :=
  ∀ w : QVec m,
    g pVec +
        ((⟪lam, WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ pVec)⟫ +
          (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec‖ ^ 2 : ℝ) : EReal) ≤
      g w +
        ((⟪lam, WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ w)⟫ +
          (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q w‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `IsQuatAdmmZMin`. -/
theorem isQuatAdmmZMin_def {p n m : ℕ} (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (q : QVec n) (lam : QVec p) (pVec : QVec m) :
    IsQuatAdmmZMin g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q lam pVec ↔
      ∀ w : QVec m,
        g pVec +
            ((⟪lam, WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ pVec)⟫ +
              (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec‖ ^ 2 : ℝ) : EReal) ≤
          g w +
            ((⟪lam, WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ w)⟫ +
              (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q w‖ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

@[simp]
theorem isQuatAdmmZMin_iff {p n m : ℕ} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} {q : QVec n} {lam : QVec p} {pVec : QVec m} :
    IsQuatAdmmZMin g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q lam pVec ↔
      ∀ w : QVec m,
        g pVec +
            ((⟪lam, WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ pVec)⟫ +
              (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec‖ ^ 2 : ℝ) : EReal) ≤
          g w +
            ((⟪lam, WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ w)⟫ +
              (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q w‖ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

/-- Unscaled Q-ADMM dual multiplier update `λ + ρ r(q, p)` (eq. (79)). -/
noncomputable def qadmmDualUpdate {p n m : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (q : QVec n) (pVec : QVec m) (lam : QVec p) : QVec p :=
  lam + ρ • qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec

/-- Definitional unfolding of `qadmmDualUpdate`. -/
theorem qadmmDualUpdate_def {p n m : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (q : QVec n) (pVec : QVec m) (lam : QVec p) :
    qadmmDualUpdate A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam =
      lam + ρ • qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec := by
  unfold qadmmDualUpdate; rfl

/-- Unscaled Q-ADMM trajectory predicate (eqs. (77)–(79)). -/
def IsQuatAdmmTraj {p n m : ℕ} (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ)
    (q : ℕ → QVec n) (pVec : ℕ → QVec m) (lam : ℕ → QVec p) : Prop :=
  ∀ k : ℕ,
    IsQuatAdmmXMin f A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ (pVec k) (lam k) (q (k + 1)) ∧
      IsQuatAdmmZMin g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ (q (k + 1)) (lam k) (pVec (k + 1)) ∧
      lam (k + 1) =
        qadmmDualUpdate A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ (q (k + 1)) (pVec (k + 1)) (lam k)

/-- Definitional unfolding of `IsQuatAdmmTraj`. -/
theorem isQuatAdmmTraj_def {p n m : ℕ} (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ)
    (q : ℕ → QVec n) (pVec : ℕ → QVec m) (lam : ℕ → QVec p) :
    IsQuatAdmmTraj f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam ↔
      ∀ k : ℕ,
        IsQuatAdmmXMin f A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ (pVec k) (lam k) (q (k + 1)) ∧
          IsQuatAdmmZMin g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ (q (k + 1)) (lam k) (pVec (k + 1)) ∧
          lam (k + 1) =
            qadmmDualUpdate A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ (q (k + 1)) (pVec (k + 1)) (lam k) :=
  Iff.rfl

@[simp]
theorem isQuatAdmmTraj_iff {p n m : ℕ} {f : QVec n → EReal} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ}
    {q : ℕ → QVec n} {pVec : ℕ → QVec m} {lam : ℕ → QVec p} :
    IsQuatAdmmTraj f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam ↔
      ∀ k : ℕ,
        IsQuatAdmmXMin f A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ (pVec k) (lam k) (q (k + 1)) ∧
          IsQuatAdmmZMin g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ (q (k + 1)) (lam k) (pVec (k + 1)) ∧
          lam (k + 1) =
            qadmmDualUpdate A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ (q (k + 1)) (pVec (k + 1)) (lam k) :=
  Iff.rfl

/-- Scaled Q-ADMM `q`-subproblem minimizer predicate at `(pVec, u)`
(`eq:dualScaledQuaternionADMMq`). -/
def IsScaledQuatAdmmXMin {p n m : ℕ} (f : QVec n → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (pVec : QVec m) (u : QVec p) (q : QVec n) : Prop :=
  ∀ y : QVec n,
    f q + (((ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec + u‖ ^ 2 : ℝ) : EReal) ≤
      f y + (((ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c y pVec + u‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `IsScaledQuatAdmmXMin`. -/
theorem isScaledQuatAdmmXMin_def {p n m : ℕ} (f : QVec n → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (pVec : QVec m) (u : QVec p) (q : QVec n) :
    IsScaledQuatAdmmXMin f A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ pVec u q ↔
      ∀ y : QVec n,
        f q +
            (((ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec + u‖ ^ 2 : ℝ) : EReal) ≤
          f y +
            (((ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c y pVec + u‖ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

@[simp]
theorem isScaledQuatAdmmXMin_iff {p n m : ℕ} {f : QVec n → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} {pVec : QVec m} {u : QVec p} {q : QVec n} :
    IsScaledQuatAdmmXMin f A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ pVec u q ↔
      ∀ y : QVec n,
        f q +
            (((ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec + u‖ ^ 2 : ℝ) : EReal) ≤
          f y +
            (((ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c y pVec + u‖ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

/-- Scaled Q-ADMM `p`-subproblem minimizer predicate at `(q, u)` (eq. (81)). -/
def IsScaledQuatAdmmZMin {p n m : ℕ} (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (q : QVec n) (u : QVec p) (pVec : QVec m) : Prop :=
  ∀ w : QVec m,
    g pVec + (((ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec + u‖ ^ 2 : ℝ) : EReal) ≤
      g w + (((ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q w + u‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `IsScaledQuatAdmmZMin`. -/
theorem isScaledQuatAdmmZMin_def {p n m : ℕ} (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (q : QVec n) (u : QVec p) (pVec : QVec m) :
    IsScaledQuatAdmmZMin g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q u pVec ↔
      ∀ w : QVec m,
        g pVec +
            (((ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec + u‖ ^ 2 : ℝ) : EReal) ≤
          g w +
            (((ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q w + u‖ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

@[simp]
theorem isScaledQuatAdmmZMin_iff {p n m : ℕ} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} {q : QVec n} {u : QVec p} {pVec : QVec m} :
    IsScaledQuatAdmmZMin g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q u pVec ↔
      ∀ w : QVec m,
        g pVec +
            (((ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec + u‖ ^ 2 : ℝ) : EReal) ≤
          g w +
            (((ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q w + u‖ ^ 2 : ℝ) : EReal) :=
  Iff.rfl

/-- Scaled Q-ADMM dual update `u + r(q, p)` (`eq:dualScaledQuaternionADMMqend`). -/
def scaledQadmmDualUpdate {p n m : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (q : QVec n) (pVec : QVec m) (u : QVec p) : QVec p :=
  u + qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec

/-- Definitional unfolding of `scaledQadmmDualUpdate`. -/
theorem scaledQadmmDualUpdate_def {p n m : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (q : QVec n) (pVec : QVec m) (u : QVec p) :
    scaledQadmmDualUpdate A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec u =
      u + qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec := by
  unfold scaledQadmmDualUpdate; rfl

/-- Scaled Q-ADMM trajectory predicate
(`eq:dualScaledQuaternionADMMq`–`eq:dualScaledQuaternionADMMqend`). -/
def IsScaledQuatAdmmTraj {p n m : ℕ} (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ)
    (q : ℕ → QVec n) (pVec : ℕ → QVec m) (u : ℕ → QVec p) : Prop :=
  ∀ k : ℕ,
    IsScaledQuatAdmmXMin f A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ (pVec k) (u k) (q (k + 1)) ∧
      IsScaledQuatAdmmZMin g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ (q (k + 1)) (u k) (pVec (k + 1)) ∧
      u (k + 1) = scaledQadmmDualUpdate A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1)) (u k)

/-- Definitional unfolding of `IsScaledQuatAdmmTraj`. -/
theorem isScaledQuatAdmmTraj_def {p n m : ℕ} (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ)
    (q : ℕ → QVec n) (pVec : ℕ → QVec m) (u : ℕ → QVec p) :
    IsScaledQuatAdmmTraj f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec u ↔
      ∀ k : ℕ,
        IsScaledQuatAdmmXMin f A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ (pVec k) (u k) (q (k + 1)) ∧
          IsScaledQuatAdmmZMin g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ (q (k + 1)) (u k) (pVec (k + 1)) ∧
          u (k + 1) =
            scaledQadmmDualUpdate A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1)) (u k) :=
  Iff.rfl

@[simp]
theorem isScaledQuatAdmmTraj_iff {p n m : ℕ} {f : QVec n → EReal} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ}
    {q : ℕ → QVec n} {pVec : ℕ → QVec m} {u : ℕ → QVec p} :
    IsScaledQuatAdmmTraj f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec u ↔
      ∀ k : ℕ,
        IsScaledQuatAdmmXMin f A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ (pVec k) (u k) (q (k + 1)) ∧
          IsScaledQuatAdmmZMin g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ (q (k + 1)) (u k) (pVec (k + 1)) ∧
          u (k + 1) =
            scaledQadmmDualUpdate A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c (q (k + 1)) (pVec (k + 1)) (u k) :=
  Iff.rfl

private lemma scaled_quad_expand_x {p n m : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (pVec : QVec m) (u : QVec p) (y : QVec n) :
    (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c y pVec + u‖ ^ 2 =
      ⟪ρ • u, WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ y)⟫ +
        (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c y pVec‖ ^ 2 +
        (⟪ρ • u, WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ pVec) - WithLp.toLp 2 c⟫ +
          (ρ / 2) * ‖u‖ ^ 2) := by
  set r := qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c y pVec
  have hr : r = WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ y) +
      (WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ pVec) - WithLp.toLp 2 c) := by
    ext i : 1; simp [r]; abel
  rw [norm_add_sq_real r u, hr, inner_add_left,
    real_inner_smul_left, real_inner_smul_left,
    real_inner_comm u, real_inner_comm u]
  ring

private lemma scaled_quad_expand_z {p n m : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (q : QVec n) (u : QVec p) (w : QVec m) :
    (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q w + u‖ ^ 2 =
      ⟪ρ • u, WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ w)⟫ +
        (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q w‖ ^ 2 +
        (⟪ρ • u, WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q) - WithLp.toLp 2 c⟫ +
          (ρ / 2) * ‖u‖ ^ 2) := by
  set r := qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q w
  have hr : r = WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ w) +
      (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q) - WithLp.toLp 2 c) := by
    ext i : 1; simp [r]; abel
  rw [norm_add_sq_real r u, hr, inner_add_left,
    real_inner_smul_left, real_inner_smul_left,
    real_inner_comm u, real_inner_comm u]
  ring

/-- Equivalence of unscaled and scaled Q-ADMM `q`-subproblems (`eq:dualScaledQuaternionADMMq`). -/
theorem isQuatAdmmXMin_iff_scaled {p n m : ℕ} {f : QVec n → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} (hρ : ρ ≠ 0) (pVec : QVec m) (lam : QVec p) (q : QVec n) :
    IsQuatAdmmXMin f A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ pVec lam q ↔
      IsScaledQuatAdmmXMin f A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ pVec ((1 / ρ) • lam) q := by
  have hlam : ρ • ((1 / ρ) • lam) = lam := by
    rw [smul_smul, mul_one_div_cancel hρ, one_smul]
  rw [isQuatAdmmXMin_iff, isScaledQuatAdmmXMin_iff]
  refine forall_congr' fun y ↦ ?_
  rw [scaled_quad_expand_x, scaled_quad_expand_x, hlam]
  set shift : ℝ :=
    ⟪lam, WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ pVec) - WithLp.toLp 2 c⟫ +
      (ρ / 2) * ‖(1 / ρ) • lam‖ ^ 2
  have hreorg : ∀ fv : EReal, ∀ a : ℝ,
      fv + ((a + shift : ℝ) : EReal) = (fv + (a : EReal)) + (shift : EReal) := fun fv a ↦ by
    induction fv with
    | bot => simp [EReal.bot_add]
    | top => rw [EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe]
    | coe r => simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  rw [hreorg (f q), hreorg (f y)]
  constructor <;> intro h
  · exact add_le_add h le_rfl
  · have hsub := add_le_add h (le_rfl : ((-shift : ℝ) : EReal) ≤ _)
    rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
      add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at hsub

/-- Equivalence of unscaled and scaled Q-ADMM `p`-subproblems (eq. (81)). -/
theorem isQuatAdmmZMin_iff_scaled {p n m : ℕ} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} (hρ : ρ ≠ 0) (q : QVec n) (lam : QVec p) (pVec : QVec m) :
    IsQuatAdmmZMin g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q lam pVec ↔
      IsScaledQuatAdmmZMin g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q ((1 / ρ) • lam) pVec := by
  have hlam : ρ • ((1 / ρ) • lam) = lam := by
    rw [smul_smul, mul_one_div_cancel hρ, one_smul]
  rw [isQuatAdmmZMin_iff, isScaledQuatAdmmZMin_iff]
  refine forall_congr' fun w ↦ ?_
  rw [scaled_quad_expand_z, scaled_quad_expand_z, hlam]
  set shift : ℝ :=
    ⟪lam, WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ q) - WithLp.toLp 2 c⟫ +
      (ρ / 2) * ‖(1 / ρ) • lam‖ ^ 2
  have hreorg : ∀ (v : QVec m) (gv : EReal),
      gv +
          (((⟪lam, WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ v)⟫ +
            (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q v‖ ^ 2) + shift : ℝ) : EReal) =
        (gv +
          ((⟪lam, WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ v)⟫ +
            (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q v‖ ^ 2 : ℝ) : EReal)) +
        (shift : EReal) := fun v gv ↦ by
    induction gv with
    | bot => simp [EReal.bot_add]
    | top => rw [EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe]
    | coe r => simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  rw [hreorg pVec (g pVec), hreorg w (g w)]
  constructor <;> intro h
  · exact add_le_add h le_rfl
  · have hsub := add_le_add h (le_rfl : ((-shift : ℝ) : EReal) ≤ _)
    rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
      add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at hsub

/-- **Equivalence of unscaled and scaled Q-ADMM trajectories** (`u k = (1 / ρ) • lam k`,
`eq:dualScaledQuaternionADMMq`–`eq:dualScaledQuaternionADMMqend`). -/
theorem isQuatAdmmTraj_iff_scaled {p n m : ℕ} {f : QVec n → EReal} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} (hρ : ρ ≠ 0)
    {q : ℕ → QVec n} {pVec : ℕ → QVec m} {lam : ℕ → QVec p} :
    IsQuatAdmmTraj f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam ↔
      IsScaledQuatAdmmTraj f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec (fun k ↦ (1 / ρ) • lam k) := by
  rw [isQuatAdmmTraj_iff, isScaledQuatAdmmTraj_iff]
  refine forall_congr' fun k ↦ ?_
  rw [isQuatAdmmXMin_iff_scaled hρ, isQuatAdmmZMin_iff_scaled hρ]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [qadmmDualUpdate_def, scaledQadmmDualUpdate_def]
  constructor
  · intro h
    rw [h, smul_add, smul_smul, one_div_mul_cancel hρ, one_smul]
  · intro h
    have hmul := congrArg (fun v : QVec p ↦ ρ • v) h
    rw [smul_add, smul_smul, smul_smul, mul_one_div_cancel hρ, one_smul, one_smul] at hmul
    exact hmul

/-- Equivalence of extended-real `IsQuatAdmmXMin` and `ADMM.IsAdmmZMin` with swapped blocks
`(B, A)`. -/
theorem isQuatAdmmXMin_iff_isAdmmZMin_swap {p n m : ℕ} {f : QVec n → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} {pVec : QVec m} {lam : QVec p} {q : QVec n} :
    IsQuatAdmmXMin f A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ pVec lam q ↔
      ADMM.IsAdmmZMin (fun x ↦ f ((augRealEquiv n).symm x))
        (realAugLinOfWidely B₁ B₂ B₃ B₄) (realAugLinOfWidely A₁ A₂ A₃ A₄)
        (augRealEquiv p (WithLp.toLp 2 c)) ρ
        (augRealEquiv m pVec) (augRealEquiv p lam) (augRealEquiv n q) := by
  have hterm : ∀ y : QVec n,
      f ((augRealEquiv n).symm (augRealEquiv n y)) +
          ((⟪augRealEquiv p lam, realAugLinOfWidely A₁ A₂ A₃ A₄ (augRealEquiv n y)⟫ +
            (ρ / 2) *
              ‖realAugLinOfWidely B₁ B₂ B₃ B₄ (augRealEquiv m pVec) +
                realAugLinOfWidely A₁ A₂ A₃ A₄ (augRealEquiv n y) -
                augRealEquiv p (WithLp.toLp 2 c)‖ ^ 2 : ℝ) : EReal) =
        f y +
          ((⟪lam, WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ y)⟫ +
            (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c y pVec‖ ^ 2 : ℝ) : EReal) :=
    fun y ↦ by
      rw [LinearIsometryEquiv.symm_apply_apply,
        add_comm (realAugLinOfWidely B₁ B₂ B₃ B₄ (augRealEquiv m pVec)),
        ← augRealEquiv_qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c y pVec,
        realAugLinOfWidely_augRealEquiv,
        (conservation_inner_product (n := p) lam
          (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ y))).1,
        ← norm_qadmmResidual_sq]
  rw [isQuatAdmmXMin_iff, ADMM.isAdmmZMin_iff]
  constructor
  · intro h z
    have hz := h ((augRealEquiv n).symm z)
    rw [← hterm q, ← hterm ((augRealEquiv n).symm z),
      LinearIsometryEquiv.apply_symm_apply] at hz
    exact hz
  · intro h y
    have hy := h (augRealEquiv n y)
    rw [hterm q, hterm y] at hy
    exact hy

/-- Any minimizer `q` of `IsQuatAdmmXMin f ...` stays in the effective domain of `f` whenever
`f y ≠ ⊤` at some `y`. -/
theorem IsQuatAdmmXMin.ne_top_of_ne_top {p n m : ℕ} {f : QVec n → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} {pVec : QVec m} {lam : QVec p} {q y : QVec n}
    (hmin : IsQuatAdmmXMin f A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ pVec lam q)
    (hy_top : f y ≠ ⊤) : f q ≠ ⊤ := by
  have hz := (isQuatAdmmXMin_iff_isAdmmZMin_swap.mp hmin).ne_top_of_ne_top
    (w := augRealEquiv n y) (by simpa using hy_top)
  simpa using hz

/-- Any minimizer `pVec` of `IsQuatAdmmZMin g ...` stays in the effective domain of `g` whenever
`g w ≠ ⊤` at some `w`. -/
theorem IsQuatAdmmZMin.ne_top_of_ne_top {p n m : ℕ} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} {q : QVec n} {lam : QVec p} {pVec w : QVec m}
    (hmin : IsQuatAdmmZMin g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q lam pVec)
    (hw_top : g w ≠ ⊤) : g pVec ≠ ⊤ := by
  have hle := hmin w
  intro htop
  rw [htop, EReal.top_add_coe, top_le_iff] at hle
  rcases EReal.add_eq_top_iff.mp hle with h1 | h2
  · exact hw_top h1.1
  · exact EReal.coe_ne_top _ h2.2

/-- Equivalence of `IsQuatAdmmXMin` (for real-valued `f`) and `ADMM.IsAdmmXMin`. -/
theorem isQuatAdmmXMin_iff_isAdmmXMin {p n m : ℕ} {f : QVec n → ℝ}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} {pVec : QVec m} {lam : QVec p} {q : QVec n} :
    IsQuatAdmmXMin (fun u ↦ (f u : EReal)) A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ pVec lam q ↔
      ADMM.IsAdmmXMin (fun x ↦ f ((augRealEquiv n).symm x))
        (realAugLinOfWidely A₁ A₂ A₃ A₄) (realAugLinOfWidely B₁ B₂ B₃ B₄)
        (augRealEquiv p (WithLp.toLp 2 c)) ρ
        (augRealEquiv m pVec) (augRealEquiv p lam) (augRealEquiv n q) := by
  have hterm : ∀ y : QVec n,
      f ((augRealEquiv n).symm (augRealEquiv n y)) +
          ⟪augRealEquiv p lam, realAugLinOfWidely A₁ A₂ A₃ A₄ (augRealEquiv n y)⟫ +
          (ρ / 2) *
            ‖realAugLinOfWidely A₁ A₂ A₃ A₄ (augRealEquiv n y) +
              realAugLinOfWidely B₁ B₂ B₃ B₄ (augRealEquiv m pVec) -
              augRealEquiv p (WithLp.toLp 2 c)‖ ^ 2 =
        f y + ⟪lam, WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ y)⟫ +
          (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c y pVec‖ ^ 2 := fun y ↦ by
    rw [LinearIsometryEquiv.symm_apply_apply,
      ← augRealEquiv_qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c y pVec,
      realAugLinOfWidely_augRealEquiv,
      (conservation_inner_product (n := p) lam
        (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ y))).1,
      ← norm_qadmmResidual_sq]
  rw [isQuatAdmmXMin_iff, ADMM.isAdmmXMin_iff]
  constructor
  · intro h x
    have hx := h ((augRealEquiv n).symm x)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      ← add_assoc, ← add_assoc] at hx
    rw [← hterm q, ← hterm ((augRealEquiv n).symm x), LinearIsometryEquiv.apply_symm_apply] at hx
    exact hx
  · intro h y
    have hy := h (augRealEquiv n y)
    rw [hterm q, hterm y] at hy
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      ← add_assoc, ← add_assoc]
    exact hy

/-- Equivalence of `IsQuatAdmmZMin` and real-augmented `ADMM.IsAdmmZMin`. -/
theorem isQuatAdmmZMin_iff_isAdmmZMin {p n m : ℕ} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} {q : QVec n} {lam : QVec p} {pVec : QVec m} :
    IsQuatAdmmZMin g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q lam pVec ↔
      ADMM.IsAdmmZMin (fun y ↦ g ((augRealEquiv m).symm y))
        (realAugLinOfWidely A₁ A₂ A₃ A₄) (realAugLinOfWidely B₁ B₂ B₃ B₄)
        (augRealEquiv p (WithLp.toLp 2 c)) ρ
        (augRealEquiv n q) (augRealEquiv p lam) (augRealEquiv m pVec) := by
  have hterm : ∀ w : QVec m,
      g ((augRealEquiv m).symm (augRealEquiv m w)) +
          ((⟪augRealEquiv p lam, realAugLinOfWidely B₁ B₂ B₃ B₄ (augRealEquiv m w)⟫ +
            (ρ / 2) *
              ‖realAugLinOfWidely A₁ A₂ A₃ A₄ (augRealEquiv n q) +
                realAugLinOfWidely B₁ B₂ B₃ B₄ (augRealEquiv m w) -
                augRealEquiv p (WithLp.toLp 2 c)‖ ^ 2 : ℝ) : EReal) =
        g w +
          ((⟪lam, WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ w)⟫ +
            (ρ / 2) * ‖qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q w‖ ^ 2 : ℝ) : EReal) :=
    fun w ↦ by
      rw [LinearIsometryEquiv.symm_apply_apply,
        ← augRealEquiv_qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q w,
        realAugLinOfWidely_augRealEquiv,
        (conservation_inner_product (n := p) lam
          (WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ w))).1,
        ← norm_qadmmResidual_sq]
  rw [isQuatAdmmZMin_iff, ADMM.isAdmmZMin_iff]
  constructor
  · intro h z
    have hz := h ((augRealEquiv m).symm z)
    rw [← hterm pVec, ← hterm ((augRealEquiv m).symm z),
      LinearIsometryEquiv.apply_symm_apply] at hz
    exact hz
  · intro h w
    have hw := h (augRealEquiv m w)
    rw [hterm pVec, hterm w] at hw
    exact hw

/-- Augmented real image of `qadmmDualUpdate` equals `ADMM.admmDualUpdate`. -/
theorem augRealEquiv_qadmmDualUpdate {p n m : ℕ}
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (ρ : ℝ) (q : QVec n) (pVec : QVec m) (lam : QVec p) :
    augRealEquiv p (qadmmDualUpdate A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam) =
      ADMM.admmDualUpdate (realAugLinOfWidely A₁ A₂ A₃ A₄) (realAugLinOfWidely B₁ B₂ B₃ B₄)
        (augRealEquiv p (WithLp.toLp 2 c)) ρ
        (augRealEquiv n q) (augRealEquiv m pVec) (augRealEquiv p lam) := by
  rw [qadmmDualUpdate_def, ADMM.admmDualUpdate_def, map_add, map_smul, augRealEquiv_qadmmResidual]

/-- **Isomorphism between Q-ADMM trajectories (for real-valued `f`) and real-augmented ADMM
trajectories** (with zero inexactness error `e = 0`). -/
theorem isQuatAdmmTraj_iff_isInexactAdmmTraj {p n m : ℕ}
    {f : QVec n → ℝ} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ}
    {q : ℕ → QVec n} {pVec : ℕ → QVec m} {lam : ℕ → QVec p} :
    IsQuatAdmmTraj (fun u ↦ (f u : EReal)) g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q pVec lam ↔
      ADMM.IsInexactAdmmTraj (fun x ↦ f ((augRealEquiv n).symm x))
        (fun y ↦ g ((augRealEquiv m).symm y))
        (realAugLinOfWidely A₁ A₂ A₃ A₄) (realAugLinOfWidely B₁ B₂ B₃ B₄)
        (augRealEquiv p (WithLp.toLp 2 c)) ρ
        (fun k ↦ augRealEquiv n (q k))
        (fun k ↦ augRealEquiv m (pVec k))
        (fun k ↦ augRealEquiv m (pVec k))
        (fun _ ↦ 0)
        (fun k ↦ augRealEquiv p (lam k)) := by
  rw [isQuatAdmmTraj_iff, ADMM.isInexactAdmmTraj_iff]
  refine forall_congr' fun k ↦ ?_
  rw [isQuatAdmmXMin_iff_isAdmmXMin, ADMM.isInexactZUpdate_zero_err,
    isQuatAdmmZMin_iff_isAdmmZMin]
  refine and_congr Iff.rfl (and_congr ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩ ?_)
  rw [← augRealEquiv_qadmmDualUpdate]
  exact ⟨fun h ↦ congrArg (augRealEquiv p) h, fun h ↦ (augRealEquiv p).injective h⟩

/-! ### Section V-D: Convergence of Q-ADMM -/

/-- Saddle-point predicate for `qadmmLagrangian` (Section V-D, line 1215):
`L_0(q*, p*, λ) ≤ L_0(q*, p*, λ*) ≤ L_0(q, p, λ*)` for all `(q, p, λ)`. -/
def IsQuatAdmmSaddlePoint {p n m : ℕ}
    (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (qStar : QVec n) (pStar : QVec m) (lamStar : QVec p) : Prop :=
  (∀ lam : QVec p,
      qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lam ≤
        qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar) ∧
    (∀ (q : QVec n) (pVec : QVec m),
      qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar ≤
        qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec lamStar)

/-- Definitional unfolding of `IsQuatAdmmSaddlePoint`. -/
theorem isQuatAdmmSaddlePoint_def {p n m : ℕ}
    (f : QVec n → EReal) (g : QVec m → EReal)
    (A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ)
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ)
    (c : Fin p → ℍ) (qStar : QVec n) (pStar : QVec m) (lamStar : QVec p) :
    IsQuatAdmmSaddlePoint f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar ↔
      (∀ lam : QVec p,
          qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lam ≤
            qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar) ∧
        (∀ (q : QVec n) (pVec : QVec m),
          qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar ≤
            qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec lamStar) :=
  Iff.rfl

@[simp]
theorem isQuatAdmmSaddlePoint_iff {p n m : ℕ}
    {f : QVec n → EReal} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {qStar : QVec n} {pStar : QVec m} {lamStar : QVec p} :
    IsQuatAdmmSaddlePoint f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar ↔
      (∀ lam : QVec p,
          qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lam ≤
            qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar) ∧
        (∀ (q : QVec n) (pVec : QVec m),
          qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar ≤
            qadmmLagrangian f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec lamStar) :=
  Iff.rfl

/-- Equivalence between quaternion saddle points and real-augmented ADMM saddle points. -/
theorem isQuatAdmmSaddlePoint_iff_isAdmmSaddlePoint {p n m : ℕ}
    {f : QVec n → EReal} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {qStar : QVec n} {pStar : QVec m} {lamStar : QVec p} :
    IsQuatAdmmSaddlePoint f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar ↔
      ADMM.IsAdmmSaddlePoint (fun x ↦ f ((augRealEquiv n).symm x))
        (fun y ↦ g ((augRealEquiv m).symm y))
        (realAugLinOfWidely A₁ A₂ A₃ A₄) (realAugLinOfWidely B₁ B₂ B₃ B₄)
        (augRealEquiv p (WithLp.toLp 2 c))
        (augRealEquiv n qStar) (augRealEquiv m pStar) (augRealEquiv p lamStar) := by
  rw [isQuatAdmmSaddlePoint_iff, ADMM.isAdmmSaddlePoint_iff]
  refine and_congr ?_ ?_
  · constructor
    · intro h mu
      simpa [qadmmLagrangian_eq_admmLagrangian] using h ((augRealEquiv p).symm mu)
    · intro h lam
      simpa [qadmmLagrangian_eq_admmLagrangian] using h (augRealEquiv p lam)
  · constructor
    · intro h x y
      simpa [qadmmLagrangian_eq_admmLagrangian] using
        h ((augRealEquiv n).symm x) ((augRealEquiv m).symm y)
    · intro h q pVec
      simpa [qadmmLagrangian_eq_admmLagrangian] using
        h (augRealEquiv n q) (augRealEquiv m pVec)

/-- Every saddle point `(qStar, pStar, lamStar)` of a proper quaternion Lagrangian is primally
feasible (`qadmmResidual ... qStar pStar = 0`). -/
theorem IsQuatAdmmSaddlePoint.primal_feasible {p n m : ℕ}
    {f : QVec n → EReal} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {qStar : QVec n} {pStar : QVec m} {lamStar : QVec p}
    (hf_bot : ∀ q, f q ≠ ⊥) (hg_bot : ∀ pVec, g pVec ≠ ⊥)
    (hdom : ∃ q₀ p₀, f q₀ ≠ ⊤ ∧ g p₀ ≠ ⊤)
    (hsad : IsQuatAdmmSaddlePoint f g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar lamStar) :
    f qStar ≠ ⊥ ∧ f qStar ≠ ⊤ ∧ g pStar ≠ ⊥ ∧ g pStar ≠ ⊤ ∧
      qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c qStar pStar = 0 := by
  obtain ⟨q₀, p₀, hq₀, hp₀⟩ := hdom
  have hpf := (isQuatAdmmSaddlePoint_iff_isAdmmSaddlePoint.mp hsad).primal_feasible
    (fun x ↦ hf_bot _) (fun y ↦ hg_bot _)
    ⟨augRealEquiv n q₀, augRealEquiv m p₀, by simpa using hq₀, by simpa using hp₀⟩
  simp only [LinearIsometryEquiv.symm_apply_apply] at hpf
  refine ⟨hpf.1, hpf.2.1, hpf.2.2.1, hpf.2.2.2.1, ?_⟩
  apply (augRealEquiv p).injective
  rw [augRealEquiv_qadmmResidual, map_zero, sub_eq_zero]
  exact hpf.2.2.2.2

/-- Quadratic Lyapunov energy `(1 / ρ) ‖λ - λ*‖₂² + ρ ‖B(p - p*)‖₂²` for Q-ADMM. -/
noncomputable def qadmmLyapunovEnergy {p m : ℕ}
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ) (ρ : ℝ)
    (pStar : QVec m) (lamStar : QVec p) (pVec : QVec m) (lam : QVec p) : ℝ :=
  (1 / ρ) * ‖lam - lamStar‖ ^ 2 +
    ρ * ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec - pStar))‖ ^ 2

/-- Definitional unfolding of `qadmmLyapunovEnergy`. -/
theorem qadmmLyapunovEnergy_def {p m : ℕ}
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ) (ρ : ℝ)
    (pStar : QVec m) (lamStar : QVec p) (pVec : QVec m) (lam : QVec p) :
    qadmmLyapunovEnergy B₁ B₂ B₃ B₄ ρ pStar lamStar pVec lam =
      (1 / ρ) * ‖lam - lamStar‖ ^ 2 +
        ρ * ‖WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec - pStar))‖ ^ 2 := by
  unfold qadmmLyapunovEnergy; rfl

/-- Exact equality of `qadmmLyapunovEnergy` and `ADMM.admmLyapunovEnergy` on `RVec`. -/
theorem qadmmLyapunovEnergy_eq_admmLyapunovEnergy {p m : ℕ}
    (B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ) (ρ : ℝ)
    (pStar : QVec m) (lamStar : QVec p) (pVec : QVec m) (lam : QVec p) :
    qadmmLyapunovEnergy B₁ B₂ B₃ B₄ ρ pStar lamStar pVec lam =
      ADMM.admmLyapunovEnergy (realAugLinOfWidely B₁ B₂ B₃ B₄) ρ
        (augRealEquiv m pStar) (augRealEquiv p lamStar)
        (augRealEquiv m pVec) (augRealEquiv p lam) := by
  rw [qadmmLyapunovEnergy_def, ADMM.admmLyapunovEnergy_def,
    ← map_sub (augRealEquiv p), ← map_sub (augRealEquiv m),
    (conservation_norm_sq (lam - lamStar)).1,
    realAugLinOfWidely_augRealEquiv,
    (conservation_norm_sq (WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (pVec - pStar)))).1]

private lemma convex_epigraph_augReal {m : ℕ} {g : QVec m → EReal}
    (hg_conv : Convex ℝ {w : QVec m × ℝ | g w.1 ≤ (w.2 : EReal)}) :
    Convex ℝ {w : RVec m × ℝ | g ((augRealEquiv m).symm w.1) ≤ (w.2 : EReal)} := by
  intro x hx y hy a b ha hb hab
  have hx' : ((augRealEquiv m).symm x.1, x.2) ∈ {w : QVec m × ℝ | g w.1 ≤ (w.2 : EReal)} := hx
  have hy' : ((augRealEquiv m).symm y.1, y.2) ∈ {w : QVec m × ℝ | g w.1 ≤ (w.2 : EReal)} := hy
  have hcomb := hg_conv hx' hy' ha hb hab
  change g ((augRealEquiv m).symm (a • x.1 + b • y.1)) ≤ ((a * x.2 + b * y.2 : ℝ) : EReal)
  rw [map_add, map_smul, map_smul]
  exact hcomb

/-- First-order variational inequality for `IsQuatAdmmXMin` (`f : QVec n → EReal`). -/
theorem qadmm_subgrad_of_isQuatAdmmXMin {p n m : ℕ} {f : QVec n → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {w : QVec n × ℝ | f w.1 ≤ (w.2 : EReal)})
    (hf_bot : ∀ u, f u ≠ ⊥)
    {pVec : QVec m} {lam : QVec p} {q y : QVec n}
    (hmin : IsQuatAdmmXMin f A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ pVec lam q)
    (hy_top : f y ≠ ⊤) :
    (f q).toReal - (f y).toReal ≤
      ⟪lam + ρ • qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec,
        WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ (y - q))⟫ := by
  have hsub := ADMM.subgrad_of_isAdmmZMin hρ (convex_epigraph_augReal hf_conv)
    (fun x ↦ hf_bot _) (isQuatAdmmXMin_iff_isAdmmZMin_swap.mp hmin)
    (w := augRealEquiv n y) (by simpa using hy_top)
  simp only [LinearIsometryEquiv.symm_apply_apply] at hsub
  have hr : realAugLinOfWidely B₁ B₂ B₃ B₄ (augRealEquiv m pVec) +
      realAugLinOfWidely A₁ A₂ A₃ A₄ (augRealEquiv n q) - augRealEquiv p (WithLp.toLp 2 c) =
      augRealEquiv p (qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec) := by
    rw [add_comm (realAugLinOfWidely B₁ B₂ B₃ B₄ _), augRealEquiv_qadmmResidual]
  have hA : realAugLinOfWidely A₁ A₂ A₃ A₄ (augRealEquiv n y - augRealEquiv n q) =
      augRealEquiv p (WithLp.toLp 2 (widelyAffineMap A₁ A₂ A₃ A₄ (y - q))) := by
    rw [← map_sub, realAugLinOfWidely_augRealEquiv]
  rw [hr, hA, ← map_smul, ← map_add,
    ← (conservation_inner_product (n := p) _ _).1] at hsub
  exact hsub

/-- First-order variational inequality for `IsQuatAdmmZMin` (`g : QVec m → EReal`). -/
theorem qadmm_subgrad_of_isQuatAdmmZMin {p n m : ℕ} {g : QVec m → EReal}
    {A₁ A₂ A₃ A₄ : Matrix (Fin p) (Fin n) ℍ}
    {B₁ B₂ B₃ B₄ : Matrix (Fin p) (Fin m) ℍ}
    {c : Fin p → ℍ} {ρ : ℝ} (hρ : 0 < ρ)
    (hg_conv : Convex ℝ {w : QVec m × ℝ | g w.1 ≤ (w.2 : EReal)})
    (hg_bot : ∀ w, g w ≠ ⊥)
    {q : QVec n} {lam : QVec p} {pVec w : QVec m}
    (hmin : IsQuatAdmmZMin g A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c ρ q lam pVec)
    (hw_top : g w ≠ ⊤) :
    (g pVec).toReal - (g w).toReal ≤
      ⟪lam + ρ • qadmmResidual A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ c q pVec,
        WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (w - pVec))⟫ := by
  have hsub := ADMM.subgrad_of_isAdmmZMin hρ (convex_epigraph_augReal hg_conv)
    (fun y ↦ hg_bot _) (isQuatAdmmZMin_iff_isAdmmZMin.mp hmin)
    (w := augRealEquiv m w) (by simpa using hw_top)
  simp only [LinearIsometryEquiv.symm_apply_apply] at hsub
  have hB : realAugLinOfWidely B₁ B₂ B₃ B₄ (augRealEquiv m w - augRealEquiv m pVec) =
      augRealEquiv p (WithLp.toLp 2 (widelyAffineMap B₁ B₂ B₃ B₄ (w - pVec))) := by
    rw [← map_sub, realAugLinOfWidely_augRealEquiv]
  rw [← augRealEquiv_qadmmResidual, hB, ← map_smul, ← map_add,
    ← (conservation_inner_product (n := p) _ _).1] at hsub
  exact hsub

/-! ### Section V-E: Special case: proximal operator form and indicator projection -/

private lemma widelyAffineMap_one_zero {n : ℕ} (q : QVec n) :
    WithLp.toLp 2 (widelyAffineMap (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 q) = q := by
  ext i : 1
  simp [widelyAffineMap_def, Matrix.one_mulVec]

private lemma widelyAffineMap_neg_one_zero {n : ℕ} (pVec : QVec n) :
    WithLp.toLp 2 (widelyAffineMap (-1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 pVec) = -pVec := by
  ext i : 1
  simp [widelyAffineMap_def, Matrix.neg_mulVec, Matrix.one_mulVec]

/-- For `m = n`, `A₁ = 1`, `B₁ = -1`, `A₂ = A₃ = A₄ = B₂ = B₃ = B₄ = 0`, and `c = 0`, the
quaternion residual simplifies to `q - p`. -/
@[simp]
theorem qadmmResidual_eq_sub {n : ℕ} (q pVec : QVec n) :
    qadmmResidual (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 q pVec = q - pVec := by
  ext i : 1
  simp [widelyAffineMap_def, Matrix.one_mulVec, Matrix.neg_mulVec, sub_eq_add_neg]

/-- Scaled `q`-subproblem (`eq:quaternionADMMqProx`) as membership in the Moreau–Yosida resolvent
of `f : QVec n → EReal` with step size `1 / ρ`. -/
theorem isScaledQuatAdmmXMin_sub_iff_mem_moreauYosidaResolvent {n : ℕ}
    {f : QVec n → EReal} {ρ : ℝ} (hρ : 0 < ρ) (pVec u q : QVec n) :
    IsScaledQuatAdmmXMin f (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ pVec u q ↔
      q ∈ TauCeti.moreauYosidaResolvent f ⟨1 / ρ, div_nonneg zero_le_one hρ.le⟩ (pVec - u) := by
  set τ : ℝ≥0 := ⟨1 / ρ, div_nonneg zero_le_one hρ.le⟩
  have hτ : 0 < τ := Subtype.mk_lt_mk.mpr (div_pos zero_lt_one hρ)
  have hcoeff : ∀ y : QVec n,
      (ρ / 2) * ‖qadmmResidual (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 y pVec + u‖ ^ 2 =
        dist (pVec - u) y ^ 2 / (2 * (τ : ℝ)) := fun y ↦ by
    rw [qadmmResidual_eq_sub, dist_eq_norm, norm_sub_rev]
    have hdiff : y - pVec + u = y - (pVec - u) := by abel
    rw [hdiff]
    change (ρ / 2) * ‖y - (pVec - u)‖ ^ 2 = ‖y - (pVec - u)‖ ^ 2 / (2 * (1 / ρ))
    field_simp [hρ.ne']
  rw [isScaledQuatAdmmXMin_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, hcoeff q, hcoeff y]

/-- Unscaled `q`-subproblem for `q - p = 0` as membership in the Moreau–Yosida resolvent of
`f : QVec n → EReal` with step size `1 / ρ` at `p - (1 / ρ) • lam`. -/
theorem isQuatAdmmXMin_sub_iff_mem_moreauYosidaResolvent {n : ℕ}
    {f : QVec n → EReal} {ρ : ℝ} (hρ : 0 < ρ) (pVec lam q : QVec n) :
    IsQuatAdmmXMin f (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ pVec lam q ↔
      q ∈ TauCeti.moreauYosidaResolvent f
        ⟨1 / ρ, div_nonneg zero_le_one hρ.le⟩ (pVec - (1 / ρ) • lam) := by
  rw [isQuatAdmmXMin_iff_scaled hρ.ne',
    isScaledQuatAdmmXMin_sub_iff_mem_moreauYosidaResolvent hρ]

theorem convex_epigraph_charIndicator {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) :
    Convex ℝ {w : E × ℝ | VariationalAnalysis.charIndicator C w.1 ≤ (w.2 : EReal)} := by
  have heq : {w : E × ℝ | VariationalAnalysis.charIndicator C w.1 ≤ (w.2 : EReal)} =
      C ×ˢ Set.Ici (0 : ℝ) := by
    ext w
    rw [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ici]
    by_cases hw : w.1 ∈ C
    · rw [VariationalAnalysis.charIndicator_of_mem hw, EReal.coe_nonneg]
      exact ⟨fun h0 ↦ ⟨hw, h0⟩, fun h ↦ h.2⟩
    · rw [VariationalAnalysis.charIndicator_of_notMem hw]
      exact ⟨fun htop ↦ absurd (top_le_iff.mp htop) (EReal.coe_ne_top _), fun h ↦ absurd h.1 hw⟩
  rw [heq]
  exact hC.prod (convex_Ici 0)

theorem lowerSemicontinuous_charIndicator {E : Type*} [TopologicalSpace E]
    {C : Set E} (hC : IsClosed C) :
    LowerSemicontinuous (VariationalAnalysis.charIndicator C) := by
  intro x r hr
  induction r with
  | bot =>
    exact Filter.Eventually.of_forall fun _ ↦
      lt_of_lt_of_le (EReal.bot_lt_coe 0) (VariationalAnalysis.charIndicator_nonneg C _)
  | top => exact absurd hr not_top_lt
  | coe a =>
    by_cases ha : a < 0
    · exact Filter.Eventually.of_forall fun y ↦
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ha) (VariationalAnalysis.charIndicator_nonneg C y)
    · push Not at ha
      have hx : x ∉ C := fun hxC ↦ by
        rw [gt_iff_lt, VariationalAnalysis.charIndicator_of_mem hxC, ← EReal.coe_zero] at hr
        exact absurd (EReal.coe_lt_coe_iff.mp hr) (not_lt_of_ge ha)
      filter_upwards [hC.isOpen_compl.mem_nhds hx] with y hy
      rw [VariationalAnalysis.charIndicator_of_notMem hy]
      exact EReal.coe_lt_top a

/-- **Scaled Q-ADMM `q`-update as quaternion proximal operator (`eq:defQuaternionProx`)**:
for proper convex lower-semicontinuous `f : QVec n → EReal` and `0 < ρ`, `q` minimizes the scaled
`q`-subproblem iff `q = prox_{f/ρ}(p - u)`. -/
theorem isScaledQuatAdmmXMin_sub_iff_eq_proximalOp {n : ℕ}
    {f : QVec n → EReal} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ q₀, f q₀ ≠ ⊤)
    (hf_conv : Convex ℝ {w : QVec n × ℝ | f w.1 ≤ (w.2 : EReal)})
    (hlsc : LowerSemicontinuous f)
    (pVec u q : QVec n) :
    IsScaledQuatAdmmXMin f (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ pVec u q ↔
      q = VariationalAnalysis.proximalOp f
        ⟨1 / ρ, div_nonneg zero_le_one hρ.le⟩ (pVec - u) := by
  let τ : ℝ≥0 := ⟨1 / ρ, div_nonneg zero_le_one hρ.le⟩
  have hτ : 0 < τ := Subtype.mk_lt_mk.mpr (div_pos zero_lt_one hρ)
  rw [isScaledQuatAdmmXMin_sub_iff_mem_moreauYosidaResolvent hρ,
    VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent
      ⟨hf_bot, hf_dom⟩ hf_conv hlsc hτ]

/-- **Unscaled Q-ADMM `q`-update as quaternion proximal operator**:
for proper convex lower-semicontinuous `f : QVec n → EReal` and `0 < ρ`, `q` minimizes the unscaled
`q`-subproblem iff `q = prox_{f/ρ}(p - ρ⁻¹ • λ)`. -/
theorem isQuatAdmmXMin_sub_iff_eq_proximalOp {n : ℕ}
    {f : QVec n → EReal} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_dom : ∃ q₀, f q₀ ≠ ⊤)
    (hf_conv : Convex ℝ {w : QVec n × ℝ | f w.1 ≤ (w.2 : EReal)})
    (hlsc : LowerSemicontinuous f)
    (pVec lam q : QVec n) :
    IsQuatAdmmXMin f (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ pVec lam q ↔
      q = VariationalAnalysis.proximalOp f
        ⟨1 / ρ, div_nonneg zero_le_one hρ.le⟩ (pVec - (1 / ρ) • lam) := by
  rw [isQuatAdmmXMin_iff_scaled hρ.ne',
    isScaledQuatAdmmXMin_sub_iff_eq_proximalOp hρ hf_bot hf_dom hf_conv hlsc]

/-- **Indicator proximal operator as Euclidean projection onto a closed convex set (eq. (87))**:
for nonempty closed convex `C : Set (QVec n)` and `0 < τ`, `prox_{τ ι_C}(v) = Π_C(v)`. -/
theorem proximalOp_charIndicator_eq_nearestPointProj {n : ℕ}
    {C : Set (QVec n)} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {τ : ℝ≥0} (hτ : 0 < τ) (v : QVec n) :
    VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator C) τ v =
      Metric.nearestPointProj C v := by
  have hv_unp : v ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]
    exact Set.mem_univ v
  have hmem : Metric.nearestPointProj C v ∈
      TauCeti.moreauYosidaResolvent (VariationalAnalysis.charIndicator C) τ v := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, dist_eq_norm]
    have hp_mem : Metric.nearestPointProj C v ∈ C :=
      Metric.nearestPointProj_mem_of_mem_unpSet hv_unp
    by_cases hz : z ∈ C
    · rw [VariationalAnalysis.charIndicator_of_mem hp_mem,
        VariationalAnalysis.charIndicator_of_mem hz, zero_add, zero_add, EReal.coe_le_coe_iff]
      have hproj := (Metric.mem_metricProjSet_iff_norm.mp
        (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hv_unp)).2 z hz
      have hsq : ‖v - Metric.nearestPointProj C v‖ ^ 2 ≤ ‖v - z‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hproj 2
      exact div_le_div_of_nonneg_right hsq (by positivity)
    · rw [VariationalAnalysis.charIndicator_of_notMem hz, EReal.top_add_coe]
      exact le_top
  exact (VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent
    ⟨VariationalAnalysis.charIndicator_ne_bot C,
      let ⟨z₀, hz₀⟩ := hC_ne; ⟨z₀, by rw [VariationalAnalysis.charIndicator_of_mem hz₀]; simp⟩⟩
    (convex_epigraph_charIndicator hC_conv)
    (lowerSemicontinuous_charIndicator hC_closed) hτ).2 hmem |>.symm

/-- **Unscaled Q-ADMM indicator `p`-update as nearest-point projection**:
for nonempty closed convex `C : Set (QVec n)`, `g = charIndicator C`, and `0 < ρ`,
`p` solves the `p`-subproblem iff `p = Metric.nearestPointProj C (q + ρ⁻¹ • λ)`. -/
theorem isQuatAdmmZMin_sub_charIndicator_iff_nearestPointProj {n : ℕ}
    {C : Set (QVec n)} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {ρ : ℝ} (hρ : 0 < ρ) (q lam pVec : QVec n) :
    IsQuatAdmmZMin (VariationalAnalysis.charIndicator C)
        (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ q lam pVec ↔
      pVec = Metric.nearestPointProj C (q + ρ⁻¹ • lam) := by
  have hterm : ∀ w : QVec n,
      VariationalAnalysis.charIndicator C w +
          ((⟪lam, (-ContinuousLinearMap.id ℝ (QVec n)) w⟫ +
            (ρ / 2) *
              ‖(ContinuousLinearMap.id ℝ (QVec n)) q +
                (-ContinuousLinearMap.id ℝ (QVec n)) w - 0‖ ^ 2 : ℝ) : EReal) =
        VariationalAnalysis.charIndicator C w +
          ((⟪lam, WithLp.toLp 2 (widelyAffineMap (-1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 w)⟫ +
            (ρ / 2) *
              ‖qadmmResidual (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 q w‖ ^ 2 :
                ℝ) : EReal) :=
    fun w ↦ by
      rw [widelyAffineMap_neg_one_zero, qadmmResidual_eq_sub]
      simp [sub_eq_add_neg]
  have hiff := ADMM.isAdmmZMin_charIndicator_iff_nearestPointProj hC_ne hC_closed hC_conv hρ
    (ContinuousLinearMap.id ℝ (QVec n)) q lam pVec
  rw [ContinuousLinearMap.id_apply] at hiff
  rw [← hiff, isQuatAdmmZMin_iff, ADMM.isAdmmZMin_iff]
  refine forall_congr' fun w ↦ ?_
  rw [hterm pVec, hterm w]

/-- **Scaled Q-ADMM indicator `p`-update as nearest-point projection**:
for nonempty closed convex `C : Set (QVec n)`, `g = charIndicator C`, and `0 < ρ`,
`p` solves the scaled `p`-subproblem iff `p = Metric.nearestPointProj C (q + u)`. -/
theorem isScaledQuatAdmmZMin_sub_charIndicator_iff_nearestPointProj {n : ℕ}
    {C : Set (QVec n)} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {ρ : ℝ} (hρ : 0 < ρ) (q u pVec : QVec n) :
    IsScaledQuatAdmmZMin (VariationalAnalysis.charIndicator C)
        (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 ρ q u pVec ↔
      pVec = Metric.nearestPointProj C (q + u) := by
  have hu : ρ⁻¹ • (ρ • u) = u := by
    rw [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  have h1 : (1 / ρ) • (ρ • u) = u := by
    rw [smul_smul, one_div_mul_cancel hρ.ne', one_smul]
  have hiff := isQuatAdmmZMin_sub_charIndicator_iff_nearestPointProj hC_ne hC_closed hC_conv hρ
    q (ρ • u) pVec
  rw [isQuatAdmmZMin_iff_scaled hρ.ne', h1, hu] at hiff
  exact hiff

/-! ### Non-vacuity witness: infinite-horizon Q-ADMM trajectory on `QVec n` -/

/-- Infinite-horizon exact Q-ADMM trajectory witness on `QVec n` for `f q = ‖q‖ ^ 2`,
`g = VariationalAnalysis.charIndicator C` (nonempty closed convex `C : Set (QVec n)`),
`A₁ = 1`, `B₁ = -1`, `c = 0`, and `ρ = 1`. -/
theorem exists_qadmm_exact_traj (n : ℕ) {C : Set (QVec n)} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (p₀ lam₀ : QVec n) :
    ∃ (q pVec lam : ℕ → QVec n),
      pVec 0 = p₀ ∧ lam 0 = lam₀ ∧
      IsQuatAdmmTraj (fun u : QVec n ↦ ((‖u‖ ^ 2 : ℝ) : EReal))
        (VariationalAnalysis.charIndicator C)
        (1 : Matrix (Fin n) (Fin n) ℍ) 0 0 0 (-1) 0 0 0 0 1 q pVec lam := by
  obtain ⟨q, pVec, lam, hp0, hlam0, htraj⟩ :=
    ADMM.exists_hilbert_exact_admm_traj (QVec n) hC_ne hC_closed hC_conv p₀ lam₀
  refine ⟨q, pVec, lam, hp0, hlam0, fun k ↦ ?_⟩
  obtain ⟨hx, hz, hdual⟩ := htraj k
  rw [ADMM.isInexactZUpdate_zero_err] at hz
  refine ⟨?_, ?_, ?_⟩
  · rw [isQuatAdmmXMin_iff]
    intro y
    have hxy := hx y
    simp only [ContinuousLinearMap.id_apply, neg_apply, sub_eq_add_neg] at hxy
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, ← add_assoc, ← add_assoc]
    simpa [widelyAffineMap_one_zero, qadmmResidual_eq_sub, sub_eq_add_neg] using hxy
  · rw [isQuatAdmmZMin_iff]
    intro w
    have hzw := hz.1 w
    simp only [ContinuousLinearMap.id_apply, neg_apply, sub_eq_add_neg] at hzw
    simpa [widelyAffineMap_neg_one_zero, qadmmResidual_eq_sub, sub_eq_add_neg] using hzw
  · rw [qadmmDualUpdate_def, hdual, ADMM.admmDualUpdate_def]
    simp [qadmmResidual_eq_sub, sub_eq_add_neg]

end

end Papers.arxiv_2102_02763
